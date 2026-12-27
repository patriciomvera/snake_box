import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 647185) (lf 123159530176596) (lf 647185) (lf 647185)) (lf 1062946280693907596) (lf 9076798002144061571270) (lf 16980599019)) (node (lf 100615582834835) (lf 828761849185206420) (lf 1008926177527169180) (lf 3211615)) (node (lf 53330676293657) (lf 106115221553312) (lf 7047274569) (lf 1278019))) (node (node (node (lf 4630814725) (lf 16912957498) (lf 4630814725) (lf 4630814725)) (lf 127005875314855) (lf 1679501) (lf 811059)) (node (node (lf 14026940553) (lf 139653278580836) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 6510288981) (lf 140204511772910)) (node (lf 84122774184073) (lf 1107986675685277846) (lf 436900846807679008) (lf 11543830572)) (node (lf 123708011454609) (lf 55531042054213) (lf 15638012073) (lf 13087604776))) (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 101716705222823) (lf 14027432081) (lf 1859763)) (node (lf 29138736029715) (lf 11879686289) (lf 123709622493337) (lf 3178761)) (node (lf 120409073885339) (lf 833265998702641304) (lf 8634112179769926238370) (lf 15033171975)) (node (lf 55528088969251) (lf 7822338331541218279556) (lf 1941613) (lf 109962706092076))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 102816082665643) (lf 1744981) (lf 7986798679)) (node (lf 99516071190661) (lf 12148170915) (lf 16980386011) (lf 3309867)) (node (lf 4228128799) (lf 1423172670715281452) (lf 4353927054535982596166) (lf 13087473688)) (node (lf 125905424130211) (lf 3837319124235667931144) (lf 139104127590573) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 16912924726) (lf 1597573) (lf 1597573)) (lf 56627600613411) (lf 1925315) (lf 15638077617)) (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 118209782161559) (lf 1098977826827436180) (lf 69825364451415) (lf 3162479)) (node (lf 106113677910169) (lf 106115221553312) (lf 7047258153) (lf 1695900))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 909391) (lf 2056437)) (node (lf 7674638256168252833928) (lf 11215908654132681342992) (lf 5973385241) (lf 1148555360443678942)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 1859683) (lf 12214919222)) (node (lf 2886000675) (lf 46734412128261) (lf 8255283307) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 15101206673) (lf 16980549845)) (node (lf 46730922074117) (lf 12953460881) (lf 1008925627771322520) (lf 3211535)) (node (lf 981871590655615122) (lf 4501284810151336230954) (lf 486445941139456068) (lf 15436144742)) (node (lf 29140078370853) (lf 56630687899719) (lf 15906726117) (lf 117659287601196))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649251) (lf 48384216547348) (lf 17114783959)) (node (lf 117110136348821) (lf 12282388627) (lf 16980336797) (lf 3244349)) (node (lf 6375858207) (lf 69823350956087) (lf 4353927053985891008550) (lf 117657945423896)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 1957999) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 109963645616186) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 14027432133) (lf 130857454665904)) (node (node (lf 1187857) (lf 16913186902) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 5973401685) (lf 9372081034554964132026)) (node (lf 7895918115861830975622) (lf 279253416822489110) (lf 140202833862871) (lf 3252619)) (node (lf 106113677893785) (lf 680003) (lf 128108608659657) (lf 15302099044))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 1958095) (lf 2056439)) (node (lf 10134659219) (lf 106114751783081) (lf 5973286937) (lf 3162371)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 7181492323) (lf 1597575)) (node (lf 11476983971) (lf 125907840344261) (lf 16040960235) (lf 126455112319016))) (node (node (node (lf 40134926016521) (lf 15436636262) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 5704933395) (lf 16443416757)) (node (lf 86321931657363) (lf 3557187619) (lf 2056411) (lf 3326223)) (node (lf 10805813403) (lf 137451504287914) (lf 9003074085041039229124) (lf 17046757502)) (node (lf 55528894308389) (lf 127008023060679) (lf 139104127639725) (lf 16912842796))) (node (node (node (lf 86321394720901) (lf 15034081376) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 9002984002601856041108) (lf 16577650871)) (node (lf 30238247673875) (lf 33538661834773) (lf 16980385997) (lf 3178821)) (node (lf 10671579287) (lf 69823216672815) (lf 8781695141208057757862) (lf 16912678936)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 17114718443) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 117660227125306) (lf 1409359877) (lf 1409359877)) (lf 100616656707747) (lf 1679557) (lf 974899)) (node (node (lf 5435957257) (lf 16913268832) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 5973401673) (lf 69827243663423)) (node (lf 396334361072549908) (lf 531458844581478422) (lf 140202699579551) (lf 1277959)) (node (lf 123708011454621) (lf 1728707) (lf 128108608430249) (lf 94569274638376))) (node (node (node (lf 73735) (lf 16913006656) (lf 73735) (lf 73735)) (lf 468400752277372936) (lf 12396644407632502292496) (lf 2056419)) (node (lf 10403111059) (lf 97318390276241) (lf 123709622509769) (lf 3260675)) (node (lf 87421711769747) (lf 101716973658265) (lf 15369789603) (lf 1695879)) (node (lf 8338730055520019054755) (lf 125907571875973) (lf 16846282987) (lf 100067101294636))) (node (node (node (lf 79791760605864921497911300) (lf 13422420040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438613270563) (lf 14295916691) (lf 974951)) (node (lf 117110136283283) (lf 3691405331) (lf 14967070875) (lf 3162395)) (node (lf 10805813389) (lf 35738222026805) (lf 9003074083391570215076) (lf 98966247473176)) (node (lf 55528357404677) (lf 1646665) (lf 16980484301) (lf 105565196386356))) (node (node (node (lf 95118293049477) (lf 2064591) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 4353854988144777773078) (lf 8523833403)) (node (lf 47832447049751) (lf 29140413874196) (lf 14295867549) (lf 3195211)) (node (lf 1318945) (lf 1581121) (lf 1908841) (lf 12080873524)) (node (lf 125905692565637) (lf 876623) (lf 17114718383) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 1794255) (lf 16040960209)) (node (node (lf 647199) (lf 125358553464916) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 118207768879251) (lf 1098979476296319140) (lf 1826911) (lf 3244383)) (node (lf 88521357631641) (lf 12953518256) (lf 7047274537) (lf 1597596))) (node (node (node (lf 9463472261) (lf 139650460008506) (lf 9463472261) (lf 9463472261)) (lf 127005875298467) (lf 663631) (lf 679987)) (node (node (lf 11879587985) (lf 16913317990) (lf 11879587985) (lf 11879587985)) (lf 26941189365801) (lf 53332287332377) (lf 140204511772894)) (node (lf 119307280507029) (lf 9076626847213796245654) (lf 15101321433) (lf 12080021511)) (node (lf 8264866511433774596240) (lf 46734143692805) (lf 1049465172316979368) (lf 109962437656616))) (node (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 15101206729) (lf 1728691)) (node (lf 46730922074131) (lf 106114751733905) (lf 119311307448473) (lf 3211529)) (node (lf 102815008776339) (lf 864792845495894168) (lf 1876069) (lf 15033491552)) (node (lf 29140078338083) (lf 8412634141899923931268) (lf 59930565189677) (lf 11543371820))) (node (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 129204361732267) (lf 46734814781461) (lf 7986798647)) (node (lf 117108257235077) (lf 12148170899) (lf 15101288605) (lf 3211569)) (node (lf 2080595991) (lf 35738356244535) (lf 4353927054535982596134) (lf 109961363914776)) (node (lf 99517413499043) (lf 3837319128084159971336) (lf 130307497500845) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 1925339) (lf 130857723298000)) (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 118209782145171) (lf 1098979476296204436) (lf 105785658228184424664121374) (lf 3244399)) (node (lf 123705863954585) (lf 106115221553312) (lf 57731139051561) (lf 14228357204))) (node (node (node (lf 10000375941) (lf 12885549120) (lf 10000375941) (lf 10000375941)) (lf 8486322021408760414342) (lf 1712335) (lf 2007267)) (node (lf 1204243) (lf 97318524526761) (lf 6510288969) (lf 1040481)) (node (lf 7969714099905612644488) (lf 101717107974313) (lf 6913040483) (lf 12483354682)) (node (lf 3615787041520735256611) (lf 55531042021381) (lf 7449960547) (lf 117659019165736))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123428) (lf 8265082710607389065360) (lf 16980549813)) (node (lf 46732801155093) (lf 1466419) (lf 1794139) (lf 3244303)) (node (lf 981886983952629915) (lf 4501284809600976371738) (lf 486445941139456036) (lf 2064391)) (node (lf 24741763391493) (lf 98530627489893313900199942) (lf 16980484331) (lf 123156845821996))) (node (node (node (lf 110512261243017) (lf 14227767375) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 396363501956268052) (lf 17114783927)) (node (lf 7822122132367603810436) (lf 12550824099) (lf 15101239501) (lf 3309885)) (node (lf 10805829787) (lf 34638576148527) (lf 131407277777095) (lf 123155503644696)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 13503516619794991923246) (lf 125356405981236)))) (node (node (node (node (lf 1597603) (lf 12482895930) (lf 1597603) (lf 1597603)) (lf 88858040197222780681601030) (lf 1712333) (lf 129757943038128)) (node (node (lf 1140957193) (lf 139652339056726) (lf 1140957193) (lf 1140957193)) (lf 11879702699) (lf 48934106603545) (lf 16980549869)) (node (lf 1253401) (lf 531458844581576742) (lf 123710025162911) (lf 3187075)) (node (lf 123705863938201) (lf 811075) (lf 128108608659625) (lf 15436316774))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 1712209) (lf 2023651)) (node (lf 10403094675) (lf 11879702697) (lf 123709622509781) (lf 3195139)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 6913024035) (lf 13422362631)) (node (lf 12013854883) (lf 112713432342661) (lf 15906726115) (lf 16912810024))) (node (node (node (lf 40134926082057) (lf 2064451) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 6107619411) (lf 1135041811574325428)) (node (lf 99516071190675) (lf 3557187603) (lf 1794203) (lf 3178773)) (node (lf 10537361557) (lf 137451504287898) (lf 9003074085041039229092) (lf 10470227992)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 16980484325) (lf 139649520484396))) (node (node (node (lf 95117487743109) (lf 15301640271) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1761367) (lf 2056315)) (node (lf 30238650343447) (lf 33538661720085) (lf 15101173917) (lf 3211591)) (node (lf 14966579355) (lf 69823216672799) (lf 9076843046387410583718) (lf 139648178307096)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 16040943791) (lf 102266795671606)))) (node (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 15906480325) (lf 1007715)) (node (node (lf 14026940557) (lf 139653010145376) (lf 14026940557) (lf 14026940557)) (lf 16040452267) (lf 48934106505241) (lf 69826438225983)) (node (lf 396330512580509704) (lf 100617327796375) (lf 8265145767599913156766) (lf 1278087)) (node (lf 106113677861009) (lf 1859779) (lf 15638241481) (lf 98967321215016))) (node (node (node (lf 188423) (lf 139650862661696) (lf 188423) (lf 188423)) (lf 468400752277356552) (lf 14027432137) (lf 2056403)) (node (lf 14161240211) (lf 11879686313) (lf 123709622509721) (lf 3293443)) (node (lf 102815008792731) (lf 106115288604825) (lf 15772475619) (lf 14228185172)) (node (lf 1351717) (lf 125908377247941) (lf 16040943787) (lf 105564659515436))) (node (node (node (lf 84122371432581) (lf 13893173320) (lf 84122371432581) (lf 84122371432581)) (lf 58827831877675) (lf 14698602707) (lf 974935)) (node (lf 86321931657349) (lf 3959840803) (lf 14698569883) (lf 3244315)) (node (lf 10537312397) (lf 35738222026797) (lf 9003074085041038983332) (lf 100065759117336)) (node (lf 55528894275589) (lf 40136939708425) (lf 16980484269) (lf 12080144436))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 792728653582860428) (lf 4353827965996922093590) (lf 8255266875)) (node (lf 84022336846697872777953286) (lf 32988905898004) (lf 16980287645) (lf 3244363)) (node (lf 35736342749209) (lf 35738356260913) (lf 7047274597) (lf 12215091254)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 140203773485287) (lf 109963377180726))))) (node (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1925327) (lf 16040960177)) (node (node (lf 647215) (lf 126458065109076) (lf 647215) (lf 647215)) (lf 1062946280693858444) (lf 9076798002144061571222) (lf 16980598971)) (node (lf 100615985504407) (lf 1098979476296319124) (lf 53332690034775) (lf 3318163)) (node (lf 106113677910173) (lf 12953518240) (lf 57731273269289) (lf 13423050824))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 647239) (lf 549504032302579762)) (node (node (lf 14027071633) (lf 139653412798566) (lf 14027071633) (lf 14027071633)) (lf 35737416605737) (lf 5973385289) (lf 140204511707358)) (node (lf 119307280507017) (lf 1107986675685179542) (lf 15101206689) (lf 12080701492)) (node (lf 1335331) (lf 55530236715013) (lf 1925227) (lf 11274936360))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 123709085524113) (lf 9224480056518695862450)) (node (lf 46732801122323) (lf 12953460905) (lf 123709622395033) (lf 3227913)) (node (lf 120409073901723) (lf 864792845361676440) (lf 59930162520133) (lf 15301640199)) (node (lf 55528357404707) (lf 8412670172895966150788) (lf 59930162339885) (lf 13892943916))) (node (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 48933972254741) (lf 7986667575)) (node (lf 117110136316053) (lf 12550856883) (lf 16980336853) (lf 3309873)) (node (lf 4228112407) (lf 35738356211759) (lf 4353900032388126785574) (lf 13892780056)) (node (lf 125905692565667) (lf 3837319128084159954952) (lf 139104127393965) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 1053962173398220994) (lf 130857723297968)) (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 1777753) (lf 16846250171)) (node (lf 118209782210711) (lf 1499191) (lf 123710025195735) (lf 3285391)) (node (lf 123708011454623) (lf 565315) (lf 7047028777) (lf 14362574934))) (node (node (node (lf 11074117765) (lf 13893107776) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 1695943) (lf 2007251)) (node (lf 1543675923) (lf 106114751783085) (lf 53332287234073) (lf 1040449)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 7181475939) (lf 12885426183)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 7449960491) (lf 123156577386536))) (node (node (node (lf 40134925950981) (lf 15301640259) (lf 40134925950981) (lf 40134925950981)) (lf 8560081976655523119240) (lf 5839167571) (lf 16443547861)) (node (lf 46732801122309) (lf 3691421747) (lf 1827035) (lf 3260687)) (node (lf 981886983952621714) (lf 102816351084699) (lf 468429893160960036) (lf 2064519)) (node (lf 55528357437477) (lf 98531217785703672605851654) (lf 15906726061) (lf 125355869110316))) (node (node (node (lf 6198790635083801870468) (lf 14228774996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 48384216432660) (lf 16577781975)) (node (lf 7822230218758660702340) (lf 12550824083) (lf 16980386005) (lf 3211583)) (node (lf 10805829783) (lf 34638576148511) (lf 9076870068535266394310) (lf 125354526933016)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 13503584176538449985582) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 13893058618) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 15906513101) (lf 974947)) (node (node (lf 2214731785) (lf 125359358771296) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 53332287348809) (lf 139105000128748)) (node (lf 18143619768341) (lf 531458844581576726) (lf 140202833862815) (lf 3219847)) (node (lf 106113677893777) (lf 1614019) (lf 15638257865) (lf 2064540))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 468400752277372964) (lf 53331750395977) (lf 2023635)) (node (lf 12013707411) (lf 12953460911) (lf 119311441764553) (lf 3227907)) (node (lf 1270064574955216914) (lf 106115288703145) (lf 15504023779) (lf 13422878792)) (node (lf 15235080355) (lf 125908377215173) (lf 16846266603) (lf 139649252048936))) (node (node (node (lf 79790579942186610048679940) (lf 2064579) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 5839151123) (lf 2023543)) (node (lf 117108257235091) (lf 3959873587) (lf 14967070931) (lf 3211543)) (node (lf 10537361549) (lf 137451504222362) (lf 8707908163813707907236) (lf 92369177608216)) (node (lf 29140078338053) (lf 8486430125394151096454) (lf 15906676941) (lf 100067638165556))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 59927477755949) (lf 47834326425623) (lf 8523833451)) (node (lf 47832447000599) (lf 32988906012708) (lf 16980385949) (lf 3227975)) (node (lf 14966579351) (lf 96114251527134608856825886) (lf 9076870068535266164902) (lf 11275567144)) (node (lf 99517413499013) (lf 647245) (lf 17114718439) (lf 105565330604086)))) (node (node (node (node (lf 2483200005) (lf 125356808634426) (lf 2483200005) (lf 2483200005)) (lf 100617059377319) (lf 13758931085) (lf 1007699)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 5973401625) (lf 4686022498755334094910)) (node (lf 396334361072549896) (lf 828762948696850582) (lf 9371954918371161129118) (lf 11275395112)) (node (lf 123705863905425) (lf 1613893) (lf 15638241449) (lf 100066832859176))) (node (node (node (lf 319495) (lf 13423370312) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 15101206733) (lf 2056371)) (node (lf 7748434236364146507923) (lf 106114751766673) (lf 119311441666201) (lf 3326211)) (node (lf 102814874558611) (lf 864792845495992488) (lf 15504007331) (lf 14362001415)) (node (lf 24741763391523) (lf 125907840311429) (lf 15772442795) (lf 11543273516))) (node (node (node (lf 92918464454789) (lf 116561655005256) (lf 92918464454789) (lf 92918464454789)) (lf 10994736874783114616866) (lf 14430134419) (lf 974903)) (node (lf 99516339658901) (lf 12282405043) (lf 16846119067) (lf 3211559)) (node (lf 720662262378037388) (lf 33539064504365) (lf 1892455) (lf 102264782405656)) (node (lf 95119098552483) (lf 57729259986953) (lf 15906480301) (lf 13087703092))) (node (node (node (lf 918828891648401540) (lf 17047347326) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062946280693907620) (lf 4353854988144777674774) (lf 8255135803)) (node (lf 84023517438318590189256710) (lf 101716973625493) (lf 16980222109) (lf 3293515)) (node (lf 35736342700049) (lf 35738356260897) (lf 57731273498697) (lf 12483526714)) (node (lf 6641602578041397330052) (lf 1695949) (lf 140203773485231) (lf 13893025846))))) (node (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 1794243) (lf 16040927409)) (node (node (lf 9961593105864873607174) (lf 16913170516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 9076770979996205891734) (lf 17114816747)) (node (lf 118208171548823) (lf 9002839869819446395028) (lf 53332690001951) (lf 3309933)) (node (lf 123705863954589) (lf 12953452704) (lf 7047258185) (lf 1278031))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 778319) (lf 2023669)) (node (node (lf 14027202705) (lf 17047715966) (lf 14027202705) (lf 14027202705)) (lf 26941055115281) (lf 48933972287513) (lf 140204243271902)) (node (lf 101715094446217) (lf 1107986125593821334) (lf 1013431976446263456) (lf 12214255623)) (node (lf 2617548835) (lf 55531042086981) (lf 7449976939) (lf 13892911144))) (node (node (node (lf 1630343) (lf 14362894422) (lf 1630343) (lf 1630343)) (lf 128105521160357) (lf 14027399313) (lf 16980549861)) (node (lf 29138736029701) (lf 11879653521) (lf 1008925627905638600) (lf 3162383)) (node (lf 120409073868947) (lf 1531963) (lf 59930162274341) (lf 15301927012)) (node (lf 55528894275619) (lf 1630279) (lf 1639370194860736556) (lf 116559775957036))) (node (node (node (lf 110511187435657) (lf 16913072200) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 48384216547396) (lf 17114783975)) (node (lf 99516339626117) (lf 12282388643) (lf 14698586269) (lf 3178813)) (node (lf 6375596055) (lf 35738356211743) (lf 4353927054535982366758) (lf 116558433779736)) (node (lf 125906229436579) (lf 114912455614661) (lf 9298226494919463764140) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 7315497029) (lf 130857723101360)) (node (node (lf 927837191354318982) (lf 126458199326806) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 48934106603593) (lf 16846119099)) (node (lf 6715326495144419672198) (lf 34638307581975) (lf 140202833862875) (lf 3309935)) (node (lf 88521223381137) (lf 581699) (lf 15638257893) (lf 15033663584))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 1827023) (lf 2007219)) (node (lf 3025491222364862709779) (lf 11879702701) (lf 6510288921) (lf 794689)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 6778806307) (lf 12886007872)) (node (lf 11476967587) (lf 117111747322053) (lf 4501501009324950700074) (lf 125355600674856))) (node (node (node (lf 22541666230281) (lf 15302418532) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 6107603027) (lf 16443547829)) (node (lf 10182981044251920580612) (lf 3959857203) (lf 1794259) (lf 3293455)) (node (lf 88521223397517) (lf 102816283967642) (lf 486445941139210276) (lf 17046683655)) (node (lf 29139809902597) (lf 98531217821735768159698950) (lf 139104127639781) (lf 126455380754476))) (node (node (node (lf 7379382255801213173892) (lf 15033172047) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 117112149942421) (lf 16577781943)) (node (lf 1237015) (lf 1482805) (lf 15101239453) (lf 3277119)) (node (lf 14966595743) (lf 69823216705591) (lf 9076870068535266394278) (lf 126454038577176)) (node (lf 99517145063557) (lf 8560262138234951729288) (lf 16040943847) (lf 16912908340)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (lf 96218610196643) (lf 14027432077) (lf 974931)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 6510288983) (lf 2089087)) (node (lf 13745439023113) (lf 531454995955236886) (lf 140202699612375) (lf 10201653272)) (node (lf 123705863938193) (lf 1630403) (lf 15638257833) (lf 17046929534))) (node (node (node (lf 7231862348606289805445) (lf 126456722931776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468396903785332744) (lf 53331750363153) (lf 2023603)) (node (lf 14161191059) (lf 106114751766697) (lf 119311441764505) (lf 3252619)) (node (lf 1270064576834289691) (lf 106115288703129) (lf 15772459235) (lf 1105999)) (node (lf 15235113123) (lf 117111478853765) (lf 15906726059) (lf 98967589650476))) (node (node (node (lf 79791760533807327459983364) (lf 17047249022) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438747504683) (lf 14430150867) (lf 1040503)) (node (lf 99516339626131) (lf 3691405347) (lf 16846151899) (lf 3277079)) (node (lf 10805813397) (lf 1126002723126591642) (lf 9003056068993060733092) (lf 94568200896536)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 15906676909) (lf 102266661453876))) (node (node (node (lf 112711552868493) (lf 2064463) (lf 112711552868493) (lf 112711552868493)) (lf 3984712917445207425036) (lf 4353854988144777773126) (lf 8523833435)) (node (lf 47832446984211) (lf 32988906012692) (lf 16980287693) (lf 3342663)) (node (lf 999887088878043286) (lf 96114251522628260181950494) (lf 9076870067985174806694) (lf 11544002604)) (node (lf 125906229502117) (lf 745551) (lf 16040911023) (lf 12214362166)))) (node (node (node (node (lf 4630683653) (lf 126456320278586) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 1941709) (lf 811091)) (node (node (lf 11879456905) (lf 16913301604) (lf 11879456905) (lf 11879456905)) (lf 1071953480082866342) (lf 53332287332425) (lf 1148555360443678942)) (node (lf 396334361072533512) (lf 1107986675685277862) (lf 1843297) (lf 11543085063)) (node (lf 123708011454617) (lf 46734412161093) (lf 128108474212521) (lf 105564391079976))) (node (node (node (lf 581639) (lf 1597519) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 123709085556881) (lf 1859795)) (node (lf 1220629) (lf 12953460909) (lf 123709622493385) (lf 3350935)) (node (lf 120407060603027) (lf 864792845495992472) (lf 15772442787) (lf 14362402902)) (node (lf 29139809902627) (lf 125908377182341) (lf 9224444023324234498218) (lf 13087637548))) (node (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318601250) (lf 8043744303020015894674) (lf 8523800631)) (node (lf 117108525703317) (lf 12550840499) (lf 15101288661) (lf 3244331)) (node (lf 1302559) (lf 35738221977645) (lf 61029808365639) (lf 105563317338136)) (node (lf 99517145063587) (lf 3837319128084159971396) (lf 139104127590605) (lf 109963242962996))) (node (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 119311441748167) (lf 17114833147)) (node (lf 84023517546408279781031942) (lf 134702591025301) (lf 1135030266031145164) (lf 3178833)) (node (lf 53328528744465) (lf 106115288670369) (lf 57731273498665) (lf 12886179904)) (node (lf 8412490009117514285188) (lf 1679555) (lf 140203773452463) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22a643f84971101 0x22ae27484fd0819 0x8342b186210625 0x10262048014915b) (w 0x119a457c1af04de 0x88412848b18742 0x7bc00a48b38b2e 0xafc1c148b583be)) (q (w 0x65c0c3808e916f 0x65e19d838a830f 0x1af600086bf0d79 0xfec35a87110df5) (w 0x22ee1d388b98002 0x22f627084f10819 0xc5245fc8ab0f09 0xb3417b48c181de))) (q (q (w 0x231622d848a9187 0x17c442d883d117d 0x1adc35a485b8d4a 0x1b2235bc0010d6b) (w 0x404386b30e2a 0x1400781fe917f 0x231e0e6854a83ff 0xcd41c148c98a56)) (q (w 0x233603a82849197 0x9c2467c0dd0609 0x23461428281035e 0xbd2469c2cf05ed) (w 0x198c45648d583a2 0x175c0fb8552915b 0x2366106831291af 0x236e0c681a1011d)))) (q (q (q (w 0xe1a42dc85b10cd 0x6c411648dd857e 0x23860eb82f491bf 0xbd2471c0750151) (w 0x1afc36848e58392 0x1b4637b86bf810e 0x218a04ec09d0715 0x188418b48e78b3a)) (q (w 0xd4a474c6630ac6 0x1c4c36048eb8276 0x23b604380590d8e 0x23be16281890711) (w 0x181411a81bb0aa5 0x2192478c2a10c0e 0xb7c18148f38b06 0x23de22b848091eb))) (q (q (w 0x43a47cc20d0ac5 0x191247dc1710172 0x115c24348fd8d0a 0x240633f869491ff) (w 0xfec36487150df1 0x5cc0a446f9810e 0x241616286109207 0x241e3258651110d)) (q (w 0x52473c8e70f45 0x22d2407c80f0e56 0x2f245ac83d0e6a 0x35400a40bd88b2) (w 0x210e42180149213 0x242e26180d5025d 0x243632385e10d29 0x243e15d82c50f75))))) (q (q (q (q (w 0xb8c488c0d30609 0x245632583049227 0x121248bc3d10ae5 0x110c30949198cd2) (w 0x2476226846a9237 0x2424238491f8922 0x2426326863f0a72 0xc0a490c5db0d29)) (q (w 0x77c181492385c2 0x9440d68202924b 0xac4047492784a6 0xc7431b83249253) (w 0xbe2495c21d064b 0xe5c1f7492d859a 0x1a82497c015072a 0x15ec2a649318cd6))) (q (q (w 0xb9c19149338a56 0x18c41a949358432 0xf443368486926f 0x24ee2fa86a09273) (w 0xc8249ec64b0605 0x78c181493f8cd6 0xd7c3e849418c96 0x251610e808e9287)) (q (w 0x251e12881ad04a5 0x252634086830819 0x229a4a5c16b06a5 0xd5a4a6c6850d16) (w 0xdbc41d494f84ca 0x144433486a292a3 0x255600c82fa92a7 0xe024abc5d31069)))) (q (q (q (w 0xd6c4104959858a 0x257629c855292b7 0x15424afc6710641 0x9841a84961876a) (w 0x258c475808e92c7 0x197c1b7831492cb 0x6440c9883292cf 0xd2633c834892d3)) (q (w 0x2661f0809907bd 0x15224b5c44d08f1 0x15ca4b6c5a70b56 0x25be1e889390c7e) (w 0x25c61eb859907a5 0x152a4b9c7150d65 0xd6417a49758a56 0xf442434977859e))) (q (q (w 0xa5c04749798212 0xad404742978146 0x19fc49d497b8592 0x15b431c86a092fb) (w 0x17d4110856e92ff 0x260e07184709303 0x26162e485370aa1 0x182a4c3c2b3011d)) (q (w 0x41c24249898b96 0xefc2ab498b8a26 0x155a4c6c64d03e6 0x263e29a83b50b22) (w 0x33c35887130da5 0x28c04740cf8002 0x26460f9824e8da7 0x1bbe366870d0ddd)))))) (q (q (q (q (q (w 0x65a1bbc08706ee 0x5224c9c19b0586 0x16dc206499589a6 0xb941a94997883e) (w 0x266e06582fa9333 0x252634a84191291 0x26761068585046d 0x15fc4cfc20d0469)) (q (w 0x11be23783c09343 0x268e01d803d062d 0xc06180862f0615 0x15ca185c66311b1) (w 0x14d433683d10b22 0x106c01483c091b3 0x7cc12785530aae 0xb3c47249a5931a))) (q (q (w 0x26a61338282934f 0x155a4d5c35d134d 0x14dc45e49ad8772 0x26be0b8814c917b) (w 0x26c614c81b104e1 0x26ce105836b0625 0x8ea4dac07b0509 0x86418f49b78396)) (q (w 0x26ee2d086129373 0x21f434088ab0f2d 0xbe2455c67f10ae 0x32c23549bd8196) (w 0x27061998320937f 0xc82452c6591149 0xe8423649c38212 0x24761d0891c938b)))) (q (q (q (w 0x2712290c5030a41 0x187c235449f893e 0x2e44d749c58a9a 0x271e0848486935f) (w 0x119a4e4c52b0a91 0x1bec1fd49cb889a 0x273632e880a8df7 0x273e16a83630615)) (q (w 0xc224e8c58f0aa5 0xcd418149d383ee 0x2c418249d583e2 0x15424ebc3290646) (w 0x11a24ecc3b10b36 0x2c419049db889a 0xc7a4eec63d0c62 0x5cc0a649df8442))) (q (q (w 0x27860e88976829b 0x23824f1c52b0ac1 0x1b2404349e5859e 0xaf4156808e8d93) (w 0x27a61e4856493cf 0x27ae07a86650629 0xbe44f6c62308d1 0x27261d089c893df)) (q (w 0x22fa4f8c1d11259 0x27524f9c0f301e2 0x187423449d58c9e 0x27d6065811e8c3b) (w 0xf8a4fbc68d1331 0xb3418b49f9886e 0xb3c1ac82f693f7 0x27fe16f830893fb))))) (q (q (q (q (w 0x1472500c3350601 0x280e243848908b6 0x265a502c32f1255 0xe643168695099e) (w 0x18f435049978c76 0x199c2fa856c940f 0x1b1638886c49413 0x11ea505c0f10235)) (q (w 0xe742334a0d81de 0x1c4c3588000941f 0x114c28284768d63 0xb1c03482509423) (w 0x285613281b89427 0x285e0ee826504f5 0x180250cc5bb04dd 0xbda300c5350a6e))) (q (q (w 0x12a406589ed93da 0x1cae395808e9437 0x1a7a50ec5351411 0x18c4c84a1f8bea) (w 0x2886161838a9323 0x1552511c44d08f5 0x18422aac55b0c56 0x25622adc4310856)) (q (w 0x18c43524a258676 0x19405446a58d4e 0x24a616189288d4f 0xbd2513c3310709) (w 0x28ae0e48a29859a 0xfa2479c8f30f45 0x1ec2516c395072e 0x23ce479858d0b02)))) (q (q (q (w 0x1eba517c65d100d 0xfa2518c1d70392 0x104c1f44a33873a 0x3bc23c4a358832) (w 0x229632b88a4946f 0x184c20f85b10819 0x4144a24a398c22 0x15324a2c321063e)) (q (w 0xbe2231c61f08c6 0x12442334a3b83a2 0x3bc18b4a3d889a 0x290616688d4947f) (w 0x183a521c5f90d49 0xe1a522c5f10b9a 0x13343514a4782f2 0xe541e24a4989a2))) (q (q (w 0x28b65168a38878b 0xc4a51cc2bf0715 0x111c4714a4b859a 0x196c32e880091c7) (w 0x13442698352949b 0x1284248888a949f 0x294e166830a94a3 0x1daa52ac1d10f99)) (q (w 0x273252bc4a10952 0x18f41a749cd8cae 0xd56130834f86aa 0x1b324bfc5f512fd) (w 0x1bbc04346cd8e1a 0x3bc09646ef86ea 0x120c31a848894b3 0x12262fd86a08907))))))) (q (q (q (q (q (q (w 0x183231ac0cb0ee5 0x7b42aa4a5b8bd2 0x12844304a5d8bae 0x175c2aa4a5f894a) (w 0xbac50c86a094c3 0x4ec1a783530c6e 0x298e34582b512f6 0x21f2532c46308cd)) (q (w 0x299e218842f0d4a 0xd4a534c0cb1185 0x18dc1a84a6b8292 0x6ce0d9864494db) (w 0x1a82531ca63070d 0x1a342d885b714da 0x29be06589ee94db 0x29c6209841f0c1d))) (q (q (w 0x29ce3aa81d10ed9 0x1a8253ac1bb04f9 0x99c1a84a778be2 0x29ee1728a798d1a) (w 0x1caa53ec06b0265 0x11418e472b902a 0x1cac04782e50086 0x29fe08484828e57)) (q (w 0xc9a540c63d063d 0x10c02287510cd6 0x29be2548a6e9507 0x2a1620f84210501) (w 0xc82543c63d0d45 0x1fa544c671021a 0x1a9c09984210056 0x1ad436d407f80ca)))) (q (q (q (w 0x238a09ac1350002 0x1a341a846a780ce 0x1b6e13283508d6b 0x238e16082af011d) (w 0x152c545c62105f1 0x2a3e0858320951b 0x15ba548c6210a95 0x32c17b4a938c72)) (q (w 0x2a5e1d0854e952b 0x1aa254cc3a107bd 0x83411b4a9b8a06 0x1ace3598000953b) (w 0x2a7e31986270ab1 0x1aa2550c0f5062d 0x1b52551c66b0d16 0x21a4b9c00112e6))) (q (q (w 0x3d423c46cd8d9a 0xf442b64aa5889a 0x14ac2b14aa78cda 0x23ee02188fa9553) (w 0xf5250cc29b1431 0x11411543d5872e 0xf4e1cb83d28457 0x146a1ebc39707ad)) (q (w 0xe6c2a0451b885e 0xf0e1ca83c28a83 0x147222fc39908bd 0x2944454442f885e) (w 0x8b6022822c8a3b 0x8a2113c045044d 0xa6446f4229808a 0x43e021810e9153))))) (q (q (q (q (w 0x112a088c0430221 0x104037442b8856 0x1b6020806c80df 0x25021e0c3950781) (w 0x19344c7444b85c2 0xa5e218829691bf 0x235a218c4310c01 0xec07e46018c9e)) (q (w 0x3fe01d80fe81fb 0xf2a21cc4230871 0xfc1e643cb807e 0xf3e01f83ce879b) (w 0x15a02ac03900a9 0xe402c40578072 0xeb61c683ac80b3 0x17aa213c4270a15))) (q (q (w 0x10a42f6450b8852 0x85601e82148bd7 0x84a07dc03b01f5 0xb544b34213807a) (w 0x235e17289628bdb 0x25d24a0c39712e1 0x17444d449678af6 0x11be1ca846e92e3)) (q (w 0x23ba4bac5a11425 0x19b44b748ef8676 0x22f61cd88bc92df 0x2a924c7c4a913e9) (w 0xe447649a98926 0x23262bf88c891db 0x2522484c39b1211 0x12444ed4949872a)))) (q (q (q (w 0x2596172896493b7 0x27ca4d2c0091349 0x156c51649f38076 0x251619989448ab7) (w 0x24fac8dd14c5 0x1aec00046b98d72 0x1aee36580868003 0x21a363c6c7010d)) (q (w 0x1bf41fd40878d9e 0x1b2e38986d887f7 0x1b1a367c7130e11 0x1c5435946c78e26) (w 0x1b6638886f48d67 0x235cc70d0d71 0x1c1404340018e0a 0xfee38283fa810f))) (q (q (w 0x521cdc39b0029 0xffc00a4395872a 0xe661cc801487ff 0x521cbc3970029) (w 0x20fc00a4407880e 0x1bf641e80148deb 0x52382c7bf0029 0x215c00a47098f42)) (q (w 0x1c4642780148e1b 0x52389c7830029 0x211c00a471590a2 0x1e863ee80148f07) (w 0x523dfc8270029 0x1d8400a47dd8ff2 0x1fe642a80148ec3 0x103200ac84b0029)))))) (q (q (q (q (q (w 0x2420640118022 0x4e009840c8013 0xf2a206c7310819 0xe3c1e643cb871e) (w 0xf3e1c783ce879b 0xf321e5c4250795 0x10941e743cd884a 0xf5621683d4879f)) (q (w 0xf5a1e9c42d07a5 0x11445443d7885a 0xe5e02383968e63 0x103237ac7370de9) (w 0x10b44a0440d8e72 0x11be019846e885b 0x1c1237ec7350df9 0x1c7438447058e42))) (q (q (w 0x1c363a8870c8e13 0x1c4a388c7470e21 0x1d2438a47138e36 0x1c6e39f87828e2b) (w 0x1e8238ec73b1085 0x1cbc3df47218e4a 0x1cbe39487dc8e4b 0x1fe238bc7170ec1)) (q (w 0x1d0c00a47358e9a 0x1cde33289a8802b 0x175c00980090401 0x806140827b0b9a) (w 0x101a39cc0110e39 0x18cc2ba4147828e 0xb3418a45718ae2 0x1dd40e887908e77)))) (q (q (q (w 0x1e0e17583568ec3 0x23c3d0c13b069d 0x1f7632685588f7f 0x18923fcc637126d) (w 0x17405448278a5a 0xb943458350907b 0x1a3c0a38352907f 0x2294111870c9087)) (q (w 0xb4c35b48478cae 0x1a3c4cc484b85a2 0x111c054484f8282 0xbac203485180ce) (w 0x29e4008485585da 0x1ad4009485785da 0x99411448a984ca 0xc84318866f06a2))) (q (q (w 0x1caa18ec2e5063a 0x16fa395c2b90556 0x184a49bc5fb0a76 0x49c12549418892) (w 0x16243d64127849a 0x197c18949a9912a 0x28b60e6823a9427 0x1ddc528c35b0ef9)) (q (w 0x109436883ce94c7 0x81c0de82368da3 0x2a9610389f294f3 0x2aae39b85030d45) (w 0x1ce2552c20b1549 0x4438947398026 0x444074aad8026 0x4438b4aaf8026))))) (q (q (q (q (w 0x4c3824ab18026 0x1b8412e4ab38022 0x4c1cc425d8002 0x1214023845b08ba) (w 0x35c18246e18906 0xb8439a4ab585c6 0x440048724956f 0x243904ab98026)) (q (w 0x11a255dc0130022 0x443884abd88a2 0x2ace0048ab2957f 0x2ba560c7c50bb2) (w 0x8da057c45101e2 0x5fc08f4ac38096 0x245574ac5809e 0x162c1d089c4955f))) (q (q (w 0x15fc2958564958f 0xf32564c663041a 0x1532565c6bb0db2 0x7ec4d64acd8742) (w 0x24008872e935b 0x46a3fec7fd0026 0xc8c05f8acf81de 0x8e40dd8205060e)) (q (w 0x2aea568c2dd0476 0x170446347e38fc6 0xec01c811a9577 0x2b5621e861295a7) (w 0x2ab252ac1c914a9 0x20b455c4aad8012 0x8140778326905b 0x1ce600487389573)))) (q (q (q (w 0x8d429482050add 0x113c2344ad78a96 0x4c008870895b3 0x32c4fe4adb8012) (w 0x2b7e0fa830095bb 0x18923d3c7a715b5 0xb6c0e0852f08c6 0xe441c9862495b7)) (q (w 0x1b2455e86b295c3 0x2b96150823495c7 0x11ae1c8838d08d5 0x1baa573c6b30db9) (w 0xe6c32240018002 0xca418246eb8732 0x8ac14f4ae985ba 0xa7e29985648457))) (q (q (w 0x1fde57082d50fed 0x1c5a570c053046d 0x8e2575c0d701ce 0x2ac2576c2350036) (w 0x2ac63b286810d06 0x2bbe027817d023d 0x2bc616e83290605 0x2a32579c1c10a95)) (q (w 0xdc43644af583a2 0x19743ea4af786e6 0x2bee1678a9495f3 0x1f8a57ec2a1070d) (w 0x1e4257fc6810d06 0x174c3e64b018ba6 0x2c1632d896a9607 0x2afa583c5d30fd5)))))))) (q (q (q (q (q (q (q (w 0x21d42ec80130012 0x2afe153823a90eb 0x2ac243ac5d310e9 0x1a0c34087650012) (w 0x1ce643687388ecb 0x4c00480110e69 0xca418f486d90f2 0xdb418a4ab185ba)) (q (w 0x2c2e327889e9613 0x2a961898aa50629 0x2c360de82070469 0x2c3435b804b136d) (w 0x2c3e1948384936f 0x1be2588c45b0c89 0x2c4e439884d0e8a 0x2b4e569846b0df1))) (q (q (w 0xd2a579c52f15e5 0x119a0b1c16502c6 0x1cba58ac391071a 0x35c3bb4b1785c6) (w 0x7ec0fb81e70e0a 0xca416e8ae90606 0x12c6258885c9633 0x2c6258dc44f08cd)) (q (w 0x1b941544b198c9e 0xd2e1b7834a8dcb 0x2c761d581d31389 0x2c7e32781f70605) (w 0x19bc29e82230add 0x2c8e18782389643 0x1be2592c511143d 0x1a7a593c7190f02)))) (q (q (q (w 0x1592594c5f10d0e 0x3cc5844b2b8c3e 0xb544d94b0985aa 0xa3c14582349367) (w 0x39c06b871c965b 0x2cc61a18300965f 0x1802599c52d118d 0x35c38a4b358a6a)) (q (w 0xf444454b378f26 0xdac35d4b3990c2 0x128c234436b86da 0x16ae2d5862486db) (w 0x2cde3c980e7166d 0x119a59dc1fb0e09 0x89a59ec5490c3e 0x17a42b04b3f853a))) (q (q (w 0x17f62fe86a09683 0x1a345a1c66b14ed 0xb5c16c86b2968b 0xb9c174839485af) (w 0x2d2613681b8968f 0x114e22984551171 0x262a599c5c31665 0x15324c5c6430c6e)) (q (w 0x2a2e0e88a8b03a2 0xfaa5a5c2e50641 0xc40754b4d873a 0x261e163898681d7) (w 0xd4a5a7c1b104dd 0x1b6a5a8c2ed027a 0x2d4439a86db85d6 0x2d560ed82f896a7))))) (q (q (q (q (w 0xf2a5a7c299169d 0x3f25abc6b30de6 0x1ae40b28b598dae 0x28025adc3170626) (w 0x14d42b94b5d83e2 0x2d065a0869e96bf 0x2d860f781df101d 0x1a544a486390aa1)) (q (w 0x32c5454b638ba6 0x2d9634086949517 0x2a925b3c0350781 0x1582552c6230c2e) (w 0x3bc2414b698c3e 0x15340248b4c96d7 0x2db62268476969b 0x24f25b3cb670aa1))) (q (q (w 0x190c5444b6f83d2 0x8ea501c4871406 0x279c1c14b718392 0x2a1e543832096e7) (w 0x18fe31f8633138d 0x93a5bac0ad01f5 0x2dca5bbc0250062 0x5bc5434b73830a)) (q (w 0x2a4417a4a8782da 0x2d062818b4096f3 0x2dee29a85390459 0x4725bec2d7062d) (w 0x3243594b239646 0x1b225bfc11b0186 0x188c18b4b8185ae 0x3d424d83c908f6)))) (q (q (q (w 0x6ec2ab449b8cc6 0x8c6118811a9707 0x22fe1058207117d 0xbd223ec3c908f9) (w 0xaec30641a7834e 0x2e1e1e48476970b 0x1a825c4cb2b08ed 0x25825c5c5f50cce)) (q (w 0x144434f49618c9a 0x28762c78a1c971b 0xa5a5c7c6470d29 0x19ac1c28383150e) (w 0x2e4627e8aae950f 0x296a0cbc191032d 0x189c3504a5b8b42 0x2e563238b629727))) (q (q (w 0x2e5e0ae842100f9 0x26d25ccc185011d 0x13a45c849b58576 0xf1c5b64b91902a) (w 0x17bc29d856e9737 0xb1419a824a973b 0x17bc29d8aa6973f 0x2e660ca8b989743)) (q (w 0x154259ac58f1669 0x163c29a8ba38c8e 0x2e9e0e386b6974b 0x2ea617a86210a99) (w 0x4ba4bec66712f9 0x4c25d5c13302da 0x1a825d6c333020a 0x1bc41d64baf8bfe)))))) (q (q (q (q (q (w 0x199c5d74bb18d62 0x19c425b88fe975f 0x4044854bb38212 0xb4c06082f8976b) (w 0x8c418b40c183a2 0xb8c19b89108463 0x193c0f389229223 0x1a14347886c9247)) (q (w 0x14c256811e976f 0x16641e88574823f 0x5ac36944ad8cda 0x1b4e3c48aac8aeb) (w 0x93a3c4c2df06a5 0xe5a04fc24b013e 0xa41e24aad85ce 0x4b401281308053))) (q (q (w 0x143c34486a29773 0x2ef60b881109777 0x156208fc181023d 0x174c4a486950c72) (w 0x1a412949498c8e 0x2f060358252977f 0x9ba5e1c5f90d41 0x1a143c44bc58b6e)) (q (w 0x1c4406b8790978f 0x2f2e50c86a89793 0x1c32492c2e11249 0x94a5e6c1df03de) (w 0x2e45de4bcf83e6 0x2f460e186b6977b 0x2f4e3f7835d0fa1 0x11ea5eac2210645)))) (q (q (q (w 0xb9c4dc4b2b9656 0x2f5e0f582529373 0x9425ecc2b900ba 0xc7a5edc24b004e) (w 0x1141914bdd843a 0xba40884bdf8086 0x2f8e22f864497c3 0x2f225f2c68b0d41)) (q (w 0xf925e4c79101ce 0x14ac4f44be7886e 0x96c2d749e98afa 0xa5429a822c84b7) (w 0x2ddc01982530aae 0x2e62012c007004a 0x2dde1c183850562 0x23a5f4c2e517b9))) (q (q (w 0x11c1e94beb9512 0x2fb62e7869487a7 0x164c5af4bef8d02 0x190431989de96bf) (w 0x26462cf899097e3 0x8842cc8bf1122d 0x19c45de49178cde 0x2fce172831e97e3)) (q (w 0x210a5b4cb6908f5 0x210e176800f000a 0xd4c05481510291 0x1cc002802704f2) (w 0x4c008870c97eb 0x13ac0094bf790fa 0x83424d4bf989be 0x2ff62e8869497f7))))) (q (q (q (q (w 0x1b25ffc3b508e1 0x99c1ab406d8142 0x300e0f783069803 0x15f45664c0581c2) (w 0x12c5c04acd8a56 0x6c41144b81809e 0x21f40048bf6980f 0xf5602383d490fb)) (q (w 0x10b21ebc04707ad 0x1a345db442d808e 0x205640a8aae976f 0x24da3e2c7c51565) (w 0x176c58149378d0e 0x2ace06e8aea955f 0x262a575c0e9165d 0x174c5d2498b8976))) (q (q (w 0x2cbe2ca8ba09607 0x2b02423c8471399 0xfc3684ac18bb6 0x2c162488b048da3) (w 0x2d224ecc5d513b1 0x14d44e84b4985d6 0x271e33889c693a3 0x2f725c6c6691719)) (q (w 0x15f44e44ba18cd6 0x2be16c80ae8afb 0x26d24bfc66712fd 0x12f44bc49b58bba) (w 0x26464c889a492f3 0x2c9a454c2eb1151 0xe4422949a58f0e 0xe361c68bb088a7)))) (q (q (q (w 0x245a4e4c32f16ed 0x19845b44917865e 0xe461c88aa4964f 0x2e0245fc03d117d) (w 0x11ac5714aa58072 0x114023857088d7 0x14fe29f8b4895c7 0x2ba421c00b1085)) (q (w 0x19c44bc40af8186 0x37419b830492f3 0x17742e6886c9693 0x198c106831696d3) (w 0x162c5164b81859a 0x14f40ee8a14945b 0x7d439a4a1585d6 0xcc41904ba583c6))) (q (q (w 0x17542e4886c9763 0x22841b4880497ef 0x302e2e586949813 0x13f427485cb0ff9) (w 0x1ad62db86b4981b 0x1a3c607c14106a5 0x304e130827a9823 0x154a123c2470c19)) (q (w 0x1a343c14c158b92 0x1a5434087fc8f07 0x303627484fd181a 0x189c53b86ab1015) (w 0x13a427e87fd0c52 0x202427a8803181a 0x183c2dd8356981b 0x556428844702aa))))))) (q (q (q (q (q (q (w 0xd42428c68714ed 0x21c3874c1784d6 0x5fc027811c8e1f 0x2c5e1708b1682ff) (w 0x1a9260cc0790509 0x79c1844c1b8bea 0x307e0eb82fa983b 0x18323c1c26d0f05)) (q (w 0x2f0a20ac611082a 0x30c55e4c218d16 0x30960648b1c9847 0x253a613c0cb08d1) (w 0x21560a0868f10aa 0x11da4a7c36f1425 0x15942b3861f0d36 0xf2433284990616))) (q (q (w 0x27e2509c585041a 0x107c34a49f980a2 0xa042ee82009853 0x17942e880128403) (w 0x30b616689ea9857 0x22a250ac21b1429 0x34003885500f6 0x3144b98b749153)) (q (w 0x1e844714973819a 0x994454828116eb 0x30ac5b44c2f801a 0x340038855185e) (w 0x2c5406286b29857 0x188430a8312962b 0x30c628883d2985f 0x1c42a8b750401)))) (q (q (q (w 0xbbc4548265001a 0x18641884855942a 0x37418043118632 0x220c065876c8633) (w 0x23c09d8b969153 0x2856615800d000e 0x2dd619a864b1249 0x2e5e27e84e90025)) (q (w 0xc5a4a7c2d5129d 0x1b4a619c2d901e2 0x7c45cf4c3589ea 0xd7417a4b9f8b3a) (w 0x30e60eb8c37859e 0x8da61dc0ad062d 0x8344a74c3d83a2 0x28b60298a2c987f))) (q (q (w 0x21c643886ab14cd 0x192c57880eb15d1 0xff461a887894cf 0xff64388403080a) (w 0x3062201c4750ac9 0x834188440583d6 0x193c0fb89fe88eb 0x15c36286ba90e3)) (q (w 0x1b1633889c280af 0x21e616e832d0609 0xc8a4e1c1c905f5 0x18ec2454c198202) (w 0x31060d88226986b 0xc020d5c52f0355 0x11641cc4c4381c2 0x21e222cc1e703f6))))) (q (q (q (q (w 0x311e3258c4581ba 0x2fc618f8bf10649 0x274a624c8bf062d 0x7bc62149d38c9e) (w 0x313635e86f69897 0x2e0a627c3a1137d 0x32c4df82f9073a 0x1b4a5c1c6170c32)) (q (w 0x314627d84e509ee 0x1e5427c84e710d9 0x13ec3bd4c53910e 0x2abc2eb87d098ab) (w 0x102c2728c5298af 0x74430c89bc98b3 0x191262ec89f18b7 0x29c12844d789ae))) (q (q (w 0x129c6134c5f8142 0x250c41c4c618c2e 0x14d42eb896098c7 0x61e1fe818698cb) (w 0x2592047c3fd011d 0xff446d496587fa 0x22f61fe88bc91b7 0x265a4bdc3fd12f5)) (q (w 0xff4471499787fa 0x25161fe894491c7 0x4a4fac3fd13e9 0xff43df401387fa) (w 0x1b861fe86e08f7f 0x279a395c3fd0e55 0xff442b49e787fa 0x461fe801090af)))) (q (q (q (w 0x261a004c3fd0011 0xff45ca498787fa 0x2e661fe8b98972b 0x2dca501c3fd1405) (w 0xff45b14b7387fa 0x27261fe89c896c7 0x25225f5c3fd17d5 0xff45bb494987fa)) (q (w 0x15d61fe857496ef 0x2fe2615c3fd1855 0xff41004bf987fa 0x24a61fe89288403) (w 0x285242ac3fd10a9 0xff45cb4a1587fa 0x28c452a879887fb 0x319e27b882c972f))) (q (q (w 0x15ba253c4a7189d 0x6b41134c698bea 0x231628b88c498d7 0x1e5a636c1650239) (w 0x31c644d8c6f89ea 0x31ce44084f50f15 0x185c44084a71129 0x195c6308888894f)) (q (w 0x10c022832498c3 0x2a1e543893098eb 0x146463bc5f9011d 0x121a63cc6a30d42) (w 0x2c4263dc043008e 0x27641dc887d168e 0x1d443238b030a6a 0x186451d4b11965e)))))) (q (q (q (q (q (w 0x31fe357889a98fb 0x2d8a640c6571076 0x1e4a5b1c6470b1e 0x13ec3bf4c8389f6) (w 0x1e3a643c6af190b 0x321e6438c8989f6 0x1912645c6591905 0x20844a68c8d85ca)) (q (w 0x1bf2647c3591012 0x1a2c6464c918026 0x324e3578838991b 0x2822643cc871132) (w 0x316c44e4a098b2a 0xdb262dc659110a 0x1abc417836d8196 0x182a643cc870c2e))) (q (q (w 0x223264ac5f50b2a 0x2438d4c9791aa 0x325428785d90022 0x110c59089890d3e) (w 0x223c33f85950bea 0x196432a8891149a 0x13d43c94c998cb6 0x32762e986949937)) (q (w 0x328633f8c9f8c8e 0x2e3250fc67f143d 0x14e43224ca38bea 0x329e27d8796994b) (w 0x195c4538ca98cae 0x24c2655c6571112 0x2438a4cad8bf6 0x1e4a657c0110026)))) (q (q (q (w 0x32c627d865912fa 0x228c659c5f51261 0x197432c8cb11012 0x4c1ca4cb19956) (w 0xeec2068cb58022 0x32cc3ff4cb7877e 0x197432c8cb1110a 0x240fe4cb19956)) (q (w 0x1a1c33f8c5283fb 0x2c42655ccab1962 0x196c44989cd0caa 0x2c4645286571156) (w 0x11845888c6110d1 0x2282588ccab0cae 0x195c4538b1118fa 0x2022588ccab0196))) (q (q (w 0x32844514c619966 0x13a443a4c7d8cb2 0x150c32389010b9e 0x2c4432e8c7d18c2) (w 0x12a42c78b8298c3 0x18a433f86591146 0x2c446558c610c72 0x316e2308c5a9707)) (q (w 0x316c32e8cb31819 0x316e6558b111706 0x2e0c62d867f18b9 0x52588ccab1622) (w 0x2e0e00880090026 0x32ac588836d0f1d 0x31bc453436d8c2e 0x1c6a588c6570c2f))))) (q (q (q (q (w 0x316e00480110026 0x316a62ec9531121 0x223c4988bbb0bf6 0x196c32c8655149a) (w 0x196c62e84f112a6 0x317627987949263 0x19fc343868910da 0xdb61b68b111262)) (q (w 0x306a498c6871959 0xe5c47b4b118a22 0x12cc5fc80090022 0x25f43d94bf989d6) (w 0x195c3da86590f62 0xba4556436d86da 0x306e22e8644955b 0x9445ed809d00dd))) (q (q (w 0x8840898597058a 0xdb46408917065e 0x196c44988a5139a 0x2ef4193409d8cae) (w 0x245e10e808e84a3 0x2064172825106a5 0x314a128c67f06b2 0x2d7a630c46118a2)) (q (w 0xc9a5afc221155a 0x8841284c7d85ca 0x1954526888f1122 0x2242128c65b0cb2) (w 0x932640c65b12fa 0x2842ed80090406 0x145c308860d082a 0x80e63c869f058e)))) (q (q (q (w 0x80c655c6af1131 0x2e742b786390a6a 0xbbc32a82211642 0x32042cb85f515c6) (w 0x200a656c36d013a 0x19746568cb18d5e 0x32b464588a2995b 0x2d7c3224c8b8cb2)) (q (w 0x26362c98535131a 0x2e745718b210405 0x19244c685970bea 0x20e422b82210cfe) (w 0x322c41b88310fea 0x2741b682ef0caa 0x80e32e865b0cb2 0xcbc18f863d1965))) (q (q (w 0xdb432a898d8442 0x2c86606877a95c7 0x1974101809d15c6 0x196432d888e95c7) (w 0x30361628382911f 0x19744038c8b865e 0xdb41018ae30cb2 0x196c12888308407)) (q (w 0x13a427e87fc84a3 0x20bc1ac881695c7 0x32ce1ac8820995b 0x18ec33f8c8f1071) (w 0x129a647c6390c52 0x12b42b788610a6a 0x200c11085970bea 0x195464388971116))))))))) (q (q (q (q (q (q (q (q (w 0x1964101809d06da 0x2c82101c65d0cb6 0xdb404e8203131a 0x1c52253c65d0caa) (w 0x2a1a256c00b0006 0x12b4451898d8cfe 0x129c403832f1372 0x27432c865d0406)) (q (w 0x1df204ec36d0caa 0x129e3bf820386b2 0x31bc6478b2504a1 0xdb432b81130caa) (w 0x20e2543c30d013a 0x254c1284c6f9966 0xc3454388a7191e 0xdb432b81130caa))) (q (q (w 0x13d43bd4251813a 0x2a1e128809d0cba 0x944543865d1011 0xc34647895284a3) (w 0x2294447809d0caa 0x28ba543c65704a2 0x9461288a870cb2 0x2222517c4ed0139)) (q (w 0x94430c8a2f152a 0x14ec2bb4a2f8cae 0x2c946404a878bf6 0x27432a8a2f0cfe) (w 0x2c9632b88a6945f 0x2a4c5c64a2f945e 0x15bc31c8b8a9527 0x2e362fa85990caa)))) (q (q (q (w 0x321e2cb85f50ae1 0x2fe25c6cb8d07a6 0x165c2b7853b09be 0x2741b682210caa) (w 0x2745c685110bea 0x2e36517836d0442 0x10b62bb842d0add 0x196c30c8a9510fd)) (q (w 0x2a4e2cb8a9297f3 0x2fe2258c4a90961 0x19541b6809d1526 0x2e341b682210bea) (w 0x2022517c251145e 0x28bc04e865d09da 0x197454a87fe9527 0x94430c8a2f1526))) (q (q (w 0x2a4e54a8884945f 0x110c4c384df0ab5 0x12141ea810d0b42 0x12cc22b88f718f6) (w 0x223c288836d0caa 0x1974403809d114a 0x19645498a2f0cb2 0x43630c8251145e)) (q (w 0x8841978a810d45 0xc7c28a8be084a3 0x8841978251064a 0x2fac46d8a208ab7) (w 0x27243cb48db9742 0xdb408689cd0ea2 0x156c5264a218cae 0x144450f455b8caa))))) (q (q (q (q (w 0x156c28882511012 0x19741b681130caa 0x946086809d1442 0x26e431e84ad11b5) (w 0x201c288832f0d46 0x19745108251111e 0xdb404e810d0cb2 0x145c351409d8caa)) (q (w 0xe842c5854c821b 0x227c43381d104a3 0x9421b6c615110e 0x164c4c842518c2a) (w 0xccc1108324895b 0x164e033808e8ab7 0x1a9246dc6150a99 0x2f7c4a24a1f8a06))) (q (q (w 0xf4c1f38c94928b 0xf9e50e85d31606 0x1a9a50ec0a70c19 0x149a353c2c1031e) (w 0x18ec63c8443033a 0x144424183d5090a 0x10b2510c1090976 0x23c320842d8bfe)) (q (w 0x17fe1108333128a 0x21b2517c9871165 0x139c65b4a8189c6 0x2e3613389369527) (w 0x2400880130e21 0x2f7e0c7808e9743 0x4cc0838065011d 0x4438b4be1825a)))) (q (q (q (w 0x1064053842a97d7 0x2c0c553860b0c1a 0x2e125fcc5350b1e 0x4245a54b858b2e) (w 0x32560e8825098f7 0x66e0cd8189011d 0x23a659c68b16a1 0x23645538067053a)) (q (w 0x184a46cc5350b22 0x14640474cb98592 0x122634384889977 0x260a086c6890219) (w 0x32544504983877e 0x1c345a38c1a997b 0x191c45589d1006a 0x14d43a885d31606))) (q (q (w 0x32fe1af88e49837 0x306c4e881e50fa6 0x195459285d30c8e 0x196c44989cd0c32) (w 0xf020f2c6571076 0x2c0c60d8419000e 0x1ed2592c8a709da 0x2734084855b03ca)) (q (w 0x2743b9865b1126 0x1a9c4b241e58cae 0xd7c41188690fa6 0x1e5c17a897704a2) (w 0x186465488891156 0x1d4404e8773139a 0x229c32b88a103a2 0x1ed2353c6571076)))))) (q (q (q (q (q (w 0x4243538ca98ab6 0x1dcc32d8893139a 0x7960f28657013a 0x88c322847f0ae5) (w 0x163c3238c1b05ce 0x3443cb42238a6a 0x2ab4191884708ff 0x42432a83311406)) (q (w 0x1dcc32d8893139a 0x2a22191c657013a 0x2c92353c3311316 0x4c43a8865511b2) (w 0x2ee409683230d4e 0x224c0f281090662 0x195c04e87730cb6 0x28ec4504323939a))) (q (q (w 0x4b405f86190646 0xcc432d88930212 0x2743b989cd03ca 0x224c0848ca90cae) (w 0x195c04e87730cb6 0x22ac111412d939a 0x273432a812d114e 0x32f432b865b1126)) (q (w 0x12f443484b71112 0x1dcc32d8893025a 0x4246548657013a 0x1dcc32d8893139a) (w 0xc92096c657013a 0x88e198819b044a 0x224c084812d03ca 0x2743b987510cb6)))) (q (q (q (w 0x1daa096c9cd0cae 0x4b4588809d0d5e 0x27432d87690ebe 0xc8e4be877083cb) (w 0x260a353c6af1115 0x174c5fc47518c9a 0xf9c09648478bea 0x236632d889107cf)) (q (w 0x36c02d818f0255 0x315c4e8498392ca 0x262e17a88e50376 0x236465588470259) (w 0x211c5b18838908f 0x50427e8008908f 0x29ec1a98cb30e36 0x1f244e6c2e51856))) (q (q (w 0x323c1af88191122 0x7443c682f512ee 0x186432a8a4d111a 0x4b432e865b0cae) (w 0x25f40964a03908e 0x318c53d8c529477 0x2822544c80918de 0x4b41e8863f8c7e)) (q (w 0x1abc46a88949413 0x197451d8a890c32 0x2ce431f48d5908e 0x74446d83a110c2) (w 0x196c35789a9112a 0x2b8a31fc22f025a 0x1fcc2e087b9171a 0xbd44bb854b06be))))) (q (q (q (q (w 0x20142c481d10ef6 0x197430a86190c7e 0x280c42381e5025a 0x28241b6463f91aa) (w 0x280c42381e508c2 0x18fc404863f11aa 0x28243fa436d8cba 0x79432d88310cba)) (q (w 0x944414463f86da 0x744642882f0c7e 0x18fe423836d106a 0x2a0c65989830e49) (w 0x31bc63182e510aa 0xbd43fa8c8f0f2a 0x20d408481d10c7e 0x211c1b688310fea))) (q (q (w 0x196c32b86190caa 0xdb60f2812d0cba 0xdb231fc5e518b5 0x326442f484789da) (w 0x16240e888db0742 0x211c43f83e7111a 0xf9e1b6812d0cb6 0x116c27880090dc1)) (q (w 0x1ff222dc5111232 0x116c08484e109e2 0xf9c288869f0bf6 0x4b432e86550cfe) (w 0x22421f3c36d03ca 0x18ec651445b8cb6 0x116c28881091232 0xf9c1b68809025a)))) (q (q (q (w 0x20620f2c65d03ca 0xd643c687c9139a 0x196c4188a4d06be 0x236464b436d8cfe) (w 0x196c096861906da 0xc8a1b6c65b1122 0xda191c12d013a 0x24209841917ea)) (q (w 0x50402d807901b6 0xd4c5a989650276 0x1d34172883f14f6 0x31bc63187951012) (w 0x195464783231476 0xc8e096865d0cae 0x150c19186191315 0x325443043238c8e))) (q (q (w 0x225425b84bd1102 0xc8c357809d0ed6 0xc8e655836d03ca 0x20bc5b18c951069) (w 0x1d7c25e8829096e 0xc8c1b681e5013a 0x328a191c3231072 0xc8c25d87710cfe)) (q (w 0x4b404e81e506da 0xc8e640812c83cb 0xdb6004801317d5 0x4341b684fd0ea5) (w 0x27432a875b1262 0x436191812d0cba 0xcc41f3cc751319 0x173c571877a88b7))))))) (q (q (q (q (q (q (w 0x2a1a30cc6470d2a 0xf4457189371882 0x9442a587fb0b82 0x74462a87ff0ef6) (w 0x116c30c88050b12 0x197430a8655021a 0x79433f8baf045e 0xe12086c323025a)) (q (w 0xcc463a81090446 0x224404e877103ca 0x434404865b021a 0x13dc1b6410d8cba) (w 0x8842568b5e83cb 0x20c2111c62f0c82 0x32ec35142518d4e 0x28ba256c9930647))) (q (q (w 0x31d408285ff00ca 0xccc09686550ab6 0x196c3b4810d0f56 0x26402a412d813a) (w 0x156c3d9405587c2 0x27409687710212 0x2022086ca3b021a 0x43632e810d1476)) (q (w 0x43432c86af106d 0xc945e18228825b 0x2ec419882e70c7a 0x4240968655114a) (w 0x201c04e876f111e 0x156e32c810d0cba 0x18f42ad8a050959 0x4b41988bb118ea)))) (q (q (q (w 0x1dbc08488a50caa 0x196432e8807013a 0x2882096c10d111e 0x4242888483008e) (w 0x223c25d865d100e 0x229432a809d0ede 0x43432c812d112e 0x34406d871a808f)) (q (w 0x34406d8734813b 0x4b60e882fa821b 0x2742256c6850d29 0x2c0c2e983c1006a) (w 0x17fe63787ee8ab7 0x18561d08a65093d 0x1fba30cc20515c9 0x172c560463b9286))) (q (q (w 0x1a9e15282348cab 0x156e58184190ab5 0x226a370c4251595 0x20ea3b4c6af0d5a) (w 0x1da63b488330d56 0x2c123d5c0db0e41 0x384375484781de 0x192c43c485581a6)) (q (w 0xd4414c8228911f 0x238c14248a5864e 0xc9c0d8835091ab 0x174c2cd855291b3) (w 0x24c62ec87e291b7 0x1e12020c0410b25 0x236445245938792 0x24de27e887c91b3))))) (q (q (q (q (w 0x3ea4a1c18302b9 0xa6460340fb8dae 0x23562eb88d492cb 0x172c4c1c4e91705) (w 0x263634a898b9852 0x245e63a89170649 0x4a24e6c18317bd 0x23a501c065031e)) (q (w 0x36c50181290306 0x7bc38d4a0580be 0x7bc38e4a0983be 0x3743bf4a2183be) (w 0x1acc36e82129477 0x1b7610e82488427 0x92415582b9011d 0x261c4a34a8783ba))) (q (q (w 0x2b423d4a898b42 0x2ab44e3445588aa 0xb9446c49c78c86 0x2ab63268bfe91b3) (w 0x270a565c40f0719 0x166c1f449c386be 0x4ec4a14b11876a 0x2c9622b87509287)) (q (w 0x319a59cc4db08bd 0x38c1cb4b5f89ca 0x404097490b9216 0xb4c0674b6381a6) (w 0x83435340cf85a2 0x2e360fd872e8d4f 0x2f7e0fd81e70e11 0x2fae31286990ac5)))) (q (q (q (w 0x2fd63e683a10f81 0x23f22f0c5e10959 0x6ec2a648fd85be 0x15b40d68b3e8a9b) (w 0x31341e641ad8ae6 0x2fe616f8914967f 0xc425c6c1e71719 0x24525ffc03b007a)) (q (w 0x215616f868510aa 0x236a603c20d13d1 0x19b42c88535035a 0xc220d6c64707a2) (w 0x8345544c1b83ea 0x23a41e38b6a989b 0x2dae10685830ace 0xbb409e8c010021))) (q (q (w 0x319e2e5873898ab 0x3206614869509d2 0x2b7a083c1070905 0x31455e4adf81c2) (w 0x16141e48b88957b 0x172c5c14495892a 0x304e1558c129713 0x233e3258339119d)) (q (w 0x24944898c4b0e49 0x323e0668b549897 0x185264ac1d91265 0x278a64bc4a10b0e) (w 0x7a418c49e38af6 0x32663c683198672 0x25b2654c1d71451 0xce46254cbb8b0e)))))) (q (q (q (q (q (w 0xb8c06983069897 0x14602888be997b 0x11c2660c5cb10f9 0x11661da88df08b2) (w 0x244c5e68c430e19 0xc02621c339124a 0x1d9a661c0e103f6 0x16252bc4af14ae)) (q (w 0xb4c62786b30d86 0x11aa02cc62305a2 0x6c065804f037e 0x11ae2e5836c8037) (w 0xdb627e84e906d9 0x1402361c3a708d9 0x1e42044c4f949e 0x1d0c5c18c5512e2))) (q (q (w 0x313a662c6851856 0x1a146404c4f9852 0x13f4274882c9903 0x22ee0e388ba998f) (w 0x20b2664c6e906c1 0x24945594ccb8bca 0x28cc2334ab38c96 0x162e2c586149467)) (q (w 0x185616e832b16dd 0x1c12666c5bd169d 0x39c3844ccf85c6 0x1dd43cc8c2b01ae) (w 0x29c414d88d099a3 0x8ea210ca850842 0x1cd2669c0530b1a 0x184a66ac0d701ce)))) (q (q (q (w 0xbc1e045d78bae 0x24f616f893c99af 0x3366404832b0f65 0x46266dc02108d9) (w 0x79c4ae4cdd86fa 0x244c313832092bb 0x1c2266fc2dd0202 0x78e3cc81f503c6)) (q (w 0x7a40ef81ef0e09 0x19bc4ef41e383c6 0x277e0f88bde8e0b 0x2f7e3ba81ef0e25) (w 0x29ae205868d14d5 0x2fe405b80310731 0x2e1a670c8fd127a 0x1582671c44d091e))) (q (q (w 0x217a672c38f0726 0x11a2673c3d514fe 0xe9c2334ce9817e 0x33b60ef873499d7) (w 0x18e429e8c050dd5 0x3443d54c058c56 0x174c45e85508f57 0x23a677c6470b3a)) (q (w 0x2efe2d08987177e 0x261c5df821d0495 0x10641e24bbf8b42 0x3154346801099e3) (w 0x33ce27184f318ab 0x2cdc4ff81f50e2a 0x303c43647159856 0x14c11c4b37976e))))) (q (q (q (q (w 0x334666889fe99eb 0x78a0d4c1a90429 0x1e5210accd119e6 0x1c543e74cd199aa) (w 0x16c05447158f26 0x335627086d280b7 0x1b4a67bc4f50ef1 0x13c467cc6810d06)) (q (w 0x440048c9099f7 0x177e2ef87c49923 0x150248ec48f1239 0x176c25645b38b66) (w 0x22945de878899fb 0x2ae408e478985ba 0x29ec2798b36914b 0xc5267fc79505be))) (q (q (w 0xc744574d0185ae 0x101c0a4808d020a 0x31d449e80e1035e 0xcb443c835119be) (w 0xb94342864b178e 0xb4c17b431d988e 0x1941244879818a 0x2ace5598bf8915f)) (q (w 0x310258bc2dd162d 0x174c5fb42998532 0x2da62ed8b6897ef 0x315a620c46118b1) (w 0x199c2444c578a86 0x2d2e3358b4a8913 0x17fa62cc66b18f9 0x193c4ae45ff86f2)))) (q (q (q (w 0x295e28f8a5692bb 0x17823d5c0dd0f55 0x11c52545e18c8e 0x1cee023873a9497) (w 0x3232632c58f18c9 0xcc463d4c7d8cd6 0x88e31b822298f7 0x23f2646c68506a5)) (q (w 0xcb45b148fd8c96 0x27a633089e896c7 0x23aa46dc64711b5 0xfc3704d0385ca) (w 0x338e3308ce28dc3 0x27ea66fc32d19bd 0xccc4a249fb808e 0x2a1e0068a86928b))) (q (q (w 0x3132603c665180d 0xc502457f8afe 0x313627d8c80940b 0x31e2012c1f30049) (w 0x192c42a4c798cd6 0x1166326845890ab 0x1252640c64b19c1 0x18cc60244958cc2)) (q (w 0x6e01c801a980b 0x31ea02cc03900b1 0xb7c58f4c7b8ce2 0x25163358944963f) (w 0x2a5a2bfc6630afd 0xce46024a978b0e 0x2c560668b14980b 0x11b25b5c66316d5)))))))) (q (q (q (q (q (q (q (w 0x129c3bc43a98752 0x33864928712894f 0x3416323864b0fd5 0xc02467c2df119d) (w 0x4c3754b6196c2 0x2ec59c4d078012 0x2ce625c83d48177 0x18541958b4f0649)) (q (w 0x257e195895e8c2b 0x31d401880b30811 0x18541818305124a 0xd445e3864b0656) (w 0x150230ac68505be 0x1baa2a0c5bd036e 0x249463a810b0062 0x257c3388303060a))) (q (q (w 0x19bc5ea410b8656 0x88419345bd8656 0xf42b2495f8cde 0x7bc676403f807e) (w 0x33b61d08a3c97ab 0x342607081fb060d 0x13e627c84e718a9 0x3ea028c04d00a1)) (q (w 0xd41ca40fb8d72 0x305629b8c14806b 0xc0418182e115d5 0x342e1d283e095d7) (w 0x184a686cba50fa1 0x82411b4d0f8bba 0x1b1c37f84389a23 0x1b1e2ea85548873)))) (q (q (q (w 0x27ca37fc2d513d5 0xc4c18a8211041e 0x185408281488423 0x337c49280e1028e) (w 0x192c5fc8bc7063a 0x51e1968c75188e 0x184218ec54d060d 0x172c66a454d8b42)) (q (w 0x1df45ef893c988f 0x233c06e8b6098eb 0xce4489892518ea 0xec436348cf8c96) (w 0x3340ea82fa8d8f 0x337e136835096c3 0x2e52689cc2b0f71 0x2d9c2a94d158b36))) (q (q (w 0x335a56acad516cf 0x256c3e84cd7883a 0x18e44ec8bb692b7 0x30063468c009a2f) (w 0x6e268cc5cb0da5 0x13d46234217842e 0x192c34286951852 0x248427a8cfa988f)) (q (w 0xb6c12c834899f7 0x202467f87d084b3 0x33fe345895285b7 0x346e3e987cb0f92) (w 0x2d3a1d4c0c90751 0x6dc3224d1d8b76 0x1a841a8845f1432 0x347e3458c1116a2))))) (q (q (q (q (w 0x1a82690c1fb0611 0x1ee43358c591a3a 0x1a92691c2df06a2 0x254c38d4d259432) (w 0x348a693c1870006 0xd4c68d8473177a 0x39c60d4d1b85be 0x348e27980129837)) (q (w 0xd0c182426d84da 0x240e26c89029a53 0x1a8c350851518ed 0x158c1ee83ca98ef) (w 0xd145a543dd8ad2 0x343a2b4c2e512be 0x146a4afc4410582 0x2082687c17309b2))) (q (q (w 0x316a695c67f0d16 0x30a434a85cb09c2 0x254c44887e70c96 0x17c45c14d2d9a56) (w 0x1a8c3508c290a2e 0x19a444c864b1a5f 0x1abc3f44d318d5e 0x316a698cd311a67)) (q (w 0x30a434a8a4f0b96 0x1f9c40c864b05be 0x34c269acd2b1122 0x34b669a8d2d1a56) (w 0x1abc44889531131 0x1e5427988989a63 0x21b462e8caa9a6b 0x34c462ec6890d0e)))) (q (q (q (w 0x254c3348d2e9a6f 0x341e0088d069a5f 0x13f43508a490be2 0x22ac3578d2e9493) (w 0x34ca697c6ad0c96 0x34bc35688ab12a6 0x192c5244d2f9a6e 0x34e62788c5a9493)) (q (w 0x29243c64d3b9776 0x1ab4541866b1156 0x34bc3f3880105ba 0x292669683631a6e) (w 0x347c696cc1b16a5 0x34ac23984610f2a 0x347e1b1882105be 0xc24668853f1a45))) (q (q (w 0x34a229fc2df1822 0x348e0d78bd519a2 0x32cc1a887310a7e 0xb7c69583790226) (w 0x347c33383631042 0x14fe65587951012 0x20241b18d2b1555 0x21b229fc53f0c4e)) (q (w 0x2eec2f88d1f89e6 0x32ac694c66b0d42 0x14fe3ca853f1a5f 0x347e34386891a3d) (w 0x1fbc3ca853f1956 0x135422f453f9492 0x8a400781b50c8a 0x1a542d88ae2836b)))))) (q (q (q (q (q (w 0x1034683445f8c96 0x311c1b1877c95c7 0x341e27a877b09ea 0x1ab4455845f0ef5) (w 0x1a8c35085030e6e 0x349222fc6ad1156 0x1ad409d83fd0a36 0x192c34a8bc706a2)) (q (w 0x172c5c843fd89d2 0x192c34a85db07fa 0x1df43258c4e87fb 0xff435688ab08c2) (w 0x117c31b8cb106c6 0x1ab445584731a0e 0xc9c19581b487fb 0x1e3a0dac2dd0642))) (q (q (w 0x211c0da445f8d5e 0x1a84281897d0bf2 0x22ac23984610d46 0xff4335864b0d5a) (w 0x6d467b8d32836b 0x34b20daca490a7e 0x333463e43fd85be 0xff45de80bb064e)) (q (w 0xb74335835106a6 0x8d40e682da8177 0xc9c66c82050b12 0x20241a98bbd0642) (w 0xff62f48a9a85b7 0x14fe40d83631005 0x1ecc21f82b91079 0x1e400d8b37011e)))) (q (q (q (w 0x99c130813b1a4e 0x1b6c5a9892d131e 0x318c1a883531966 0x32c1bc82f706fa) (w 0xd9425488770e9a 0x20840da82cd06ce 0x29a221fc80906c6 0x211e25480cb19ba)) (q (w 0x6ec00d89b50f65 0x99c496898f166e 0x60417b8c6306a2 0x32c1bc843f1132) (w 0xd9c1b284a910ee 0x3d41b18821059a 0x1e5440481b5108e 0x34c200dc7951a5e))) (q (q (w 0x6d4404884701ea 0xb942ff82f6887f 0xbbc00d82cb087e 0x34aa00dc1b50196) (w 0x6e0da801b15ba 0x331221fca690369 0x24b40dd84fd09d2 0x10fc1af878f0f96)) (q (w 0x6d406588030a7e 0x1ab400d88ab12a6 0x90c1208612887f 0x14fe1908327068a) (w 0x3bc29f862f1851 0x2e0c2ec84410232 0x1a8463c85170be2 0xbbc1bc81130d46))))) (q (q (q (q (w 0x1d0c33481b50196 0x1ab400d88ab12a6 0x101221fc6af087e 0xc8462c88d90482) (w 0x34ea202c2e50ad2 0x19ac12886a10be2 0x6d41bc8a691002 0x10fc356801b1156)) (q (w 0x13f42748c5a84a3 0x1e449681bb12e2 0x15a65a88c2b0e36 0x29ec2028c110c7d) (w 0x15a4400866b05ca 0x2d4438d811901de 0x1e343e488191856 0x10fc128835f06b2))) (q (q (w 0x32c17783790226 0x1ab400d88ab036a 0xf744be889684a3 0x1b5c37b80ff0236) (w 0xa4414686b90d7a 0x26fc1bb899b0042 0xb3416782d105a6 0x21bc17b86210c46)) (q (w 0x32c02388490e82 0x6040be817b036a 0x1ab4254825106fa 0x16ec69c40ff8036) (w 0x20645dd86a106a2 0x200416582cf0cd6 0x3fc4a98a6905ee 0x32c254825106fa)))) (q (q (q (w 0x1ab400d88ab036a 0xc9c12183448037 0x32c4ed40ff8642 0x347441f417b836a) (w 0x250463b417d8bb6 0x6042098b828303 0x1a842f8817d0a7e 0x90433582e501fe)) (q (w 0x5f65a5834518b2 0x2a0c0be84d906a5 0x5f633586a305ca 0x2b0443a89e51029) (w 0xd1412089410bb2 0xc8419380ff18ee 0x60633582ef1506 0x206a0dac2cb1529))) (q (q (w 0x6d40c0824195ba 0x3bc0be86a10be2 0x19ac351850308f2 0x22ac22680470926) (w 0x44c1bc86ad05de 0x60428782408303 0xbbc1bc811302fa 0x1a8c281847901de)) (q (w 0x124c35688ab0cd6 0x6a0c0c44d008e 0x1ab430b401b82f6 0x22ac34a417b8036) (w 0x6c0bd8c7e836b 0x13d4453401b8d5a 0x1a542748cc082f7 0x13cc54042419852))))))) (q (q (q (q (q (q (w 0x1444334869f0be2 0x348c0a983088487 0x1e541a9835116a2 0x2082128c94d05be) (w 0x34dc40482510dfe 0x6c35683790226 0xa3668f8d2884a3 0x32aa1a2ca451501)) (q (w 0x9461288795051a 0xa362ea859b0c15 0x20021bbc167084d 0x29a4404437d94d2) (w 0x34ac69443dd8fde 0x1a41f64405859e 0xf742028a94887f 0x9443ca8cab0fde))) (q (q (w 0x302c2788cd484a3 0x1ab412884f51156 0x10162e5887487bb 0x30a434a86af1711) (w 0x94427486ad1156 0x9461ee845f07ba 0x12121eecc2d1115 0x31da249c48b1672)) (q (w 0x111c4dd45698cd6 0x200c1ee87e88bff 0x18a4121879487bb 0x192c65582510c96) (w 0x189c249461784a2 0x18fe65184938c5a 0x1bfe40486471009 0x18a431385110d45)))) (q (q (q (w 0x185c699474384a2 0x2f0c04746178e86 0x185e50d86168e87 0x18bc23c8ab90ac5) (w 0x1a8428185e90c4e 0x11e631486270d46 0x20063f3864b1121 0x211e6828b0b0fdd)) (q (w 0x33da4a0caab1011 0x18a431389410c96 0x185c12889419002 0xf743258caa92e3) (w 0x25c21eec6af0036 0x94430b83dd06fa 0x8144ba879c86fb 0x14ac3fd8563025a))) (q (q (w 0x17a4403891d0af6 0x189c350897d18ee 0xbbc19f80cb0c52 0x202437f83790226) (w 0x25c41be8c2d0e52 0x293412883dd0036 0x2004128433f8c2e 0x211c128437d8c2e)) (q (w 0x15ec295847887bb 0x94432d844d0952 0xdf61ee837d067e 0xf76451864b0fd9) (w 0xf7431386291275 0x5f21bec25106fa 0x76c40c8059159e 0x2a544cd8add025a))))) (q (q (q (q (w 0x12a435683790226 0x24442280cb05de 0x1cfc314833f0ad2 0x22341be86af1116) (w 0x185c12888910c8e 0x140c51b853e80b3 0x44c5dd86a317ee 0x12a4313862f06f2)) (q (w 0x194c02c844d008e 0x11241be82ef08c2 0x18a419f874d0ad2 0x1abc0c0412d84a2) (w 0x4b419f805906fa 0x22543238898825b 0x4b63578251025a 0x1643578181067d))) (q (q (w 0x118409685430ca6 0x166128837d05de 0x4b645386af18e1 0xda02cc6ad00b2) (w 0x1e6202ec05d03d6 0x1aa20bec775042a 0x23a0c0c3510536 0x1e0c009421591d6)) (q (w 0x2f52128c15319a2 0x138c128830916a2 0x2f8a128c2df09e6 0x254c1a88c11036e) (w 0x118407380d70dd6 0x2ea0dbc74d05be 0x9b450c86a90a22 0xc141a1883f1822)))) (q (q (q (w 0x44c0db82df06f2 0x54c1ab40bb88c2 0xc141818cd1035e 0x44c05d866b0686) (w 0x11a205dc2df06f2 0x162458e8aef0722 0x2c7c1828747017e 0x11462c83431012)) (q (w 0x6c1bc81130086 0x9cc0be82df0952 0x1c5407a84748087 0x19ac3338c5b0ffa) (w 0x1bac1ff84090cd2 0x5f437a8043080e 0x9cc6158c1b19e6 0xb7c00d82510176))) (q (q (w 0x124a021c7ef1956 0x144424586a90ad6 0x27c4a0862d0c4e 0x9a409d88fb011e) (w 0x44c1a883530362 0x116021862f0e9a 0x250205dc5110c7d 0x33420a9c04319fe)) (q (w 0x2f5402182ff008a 0x144439b8890808b 0x34941a8417d8a06 0x86c0dc41b18c5e) (w 0x18ac271849304da 0x138c13641b78c5e 0x3d418882050372 0x22408781b71122)))))) (q (q (q (q (q (w 0x2f5402281b1142a 0x61c315801b0226 0x189c404817d0302 0x1163a680430c5e) (w 0x3c09e8bcb06ad 0x18bc404817d008a 0x6c2022c0430c4e 0x2d444dc81110a22)) (q (w 0x1141958b4b1a06 0x11602186270226 0x54c1958cd10601 0x1160228c2b03d2) (w 0xb6a087c6270d45 0x14443d9889f054a 0x54c1868d1b021e 0x189c31786ad0226))) (q (q (w 0x11428f80430c9e 0x33445d28b30821f 0x33cc61583790226 0x144449d87888223) (w 0x4443518c2b0226 0x10c3138045021e 0x2242021c7ef1956 0x6c4048cff185a)) (q (w 0x13cc00440458086 0xb9453d8c1116a6 0xde402c8c63008a 0x2242021ccab0086) (w 0xb5400d89eb0486 0x32ac02188211012 0x11242798344808b 0x1d3465585690582)))) (q (q (q (w 0x164021895b008a 0x3d405d878c8087 0x10c3ca404581de 0x1abc4c6404398ba) (w 0x10c455864b09ea 0xd7c3f140bb8d5a 0x13a434a86550b96 0xd7c3f4410f89fa)) (q (w 0x43a088c4f50f96 0x17c42df410f9156 0x13f42748b8304ce 0x43c31584f50bb6) (w 0x16405d86af0222 0x43e35680431156 0x117a088cc470085 0x4460888153821e))) (q (q (w 0x1ddc0bec35f0ef1 0x33dc022873a8303 0x22ac00d89210ef6 0x43c08881810d5a) (w 0x6e0a9804300b2 0xd4c0858bbd0c29 0x257a022c64b05ca 0x23c42b80b901fe)) (q (w 0x1a8c26c81731206 0x235c17283530cd6 0xde4089810f0302 0x6c17280591506) (w 0x44435680431156 0x206c1ac87e88037 0x10c02c84f50d5e 0x248205cc0bb0036))))) (q (q (q (q (w 0x1ab402188ab0c96 0x16400d80b914c6 0xde400d80b9094e 0x35c386401b80b2) (w 0x1ab40bd404381ce 0x6c3568c7f0036 0x6e00d86ad0f2e 0x92a02cc1db174d)) (q (w 0x14dc57140b983c2 0x88464340bb8c82 0x42e1748a8e81ff 0x17aa087ca9308e1) (w 0x31b2088c4290e1e 0x74411d415382c2 0xf242c0856482c3 0x66c3b4417b8cb6))) (q (q (w 0x59c39d4181833a 0x6c62ce8252830f 0x237c0f381fb072d 0xb741958c02836f) (w 0x86e4ad88388373 0x90e0fd81e70731 0x1e7a10fc21f0859 0x94641a87bb039a)) (q (w 0x9b633585971301 0x2a1a160c59d0bad 0x3dc59f42db8432 0x12442268b0508ee) (w 0x3dc1e6847a85ff 0x142437d88b90db2 0xcfe248844d05fe 0xd0e2cb866718d1)))) (q (q (q (w 0xd160658c85105d 0xc7a1bec67f0ed1 0xd545cc43918cd6 0xf760dd894886ab) (w 0x258a0f2c4e503c9 0x1fe2216c6290c5e 0x2cc1a9445f97e2 0x1a8c0b983528167)) (q (w 0x1a6431244798e86 0x1dfc2e58cc68927 0x14262c28cf489e7 0x14fe16a8b091891) (w 0xf340278b7f0de5 0x83410581690dc2 0x1cdc18b89eb040e 0x15a607a844d08f6))) (q (q (w 0x332a2b5c0cb1259 0x140c23e45d18ba2 0x17462e887ba88fb 0x17f22ebc35f183d) (w 0xebc65a45fd8d0e 0x59407e43af876e 0xf8a1dbc3170626 0x1b2421a86b3009a)) (q (w 0x121a026c9f90df2 0x1892081c45d0206 0xf8e02382cf0cf2 0x1076017841d0789) (w 0x4ba0a6c4d90299 0x4245d989351216 0x1ac25b83330ce2 0xa4407b804c886b)))))))))) (q (q (q (q (q (q (w 0x14cc2988c2f062e 0x28442b385070c42 0x8341e4849502f6 0x2582026c58d0cb6) (w 0x17bc30640f78b36 0x1754004445d8b2a 0x18f45a444958b92 0x280c4a245078c52)) (q (w 0x1856199810105d2 0xb9c10c88af1289 0x326c45146178666 0x25945f8463f912e) (w 0x1a145e38351008a 0x9ba022c2dd028e 0x1a8213cc2790526 0x2e643c946538cd2))) (q (q (w 0x32bc27e87928cb7 0x32ba34cc6830d02 0x32ba370c6830d02 0xa1c36846f98b96) (w 0x1e4c27486f88da3 0x192c34c86951852 0x2340d146999146 0x9c05441a38116)) (q (w 0x6d635681b4804f 0x1a5237dc0e10611 0x1be627484fd0df2 0x191c27e86e10d29) (w 0x22743c988a30ba6 0x2e610c80b88dc3 0x272237fc05f179d 0x1abc41b87930e92)))) (q (q (q (w 0x1c5616281968e1f 0x1ca63c986af106e 0x1e4c27d8a691109 0x1c3c40386990fda) (w 0x1c3e394876f1146 0x20da191c6690645 0x196e3a486af0cb6 0x305c14d8415195d)) (q (w 0x1be214dcc1106a2 0x228c342829b0c5e 0xa6e3578837058a 0x13f430685f3195d) (w 0x228c3e785db09d2 0x68c14d881f06ba 0x147c34c87ed0cb6 0xcec2d0870f058a))) (q (q (w 0x19520d1c6af106e 0xcec1c1429b89ca 0x1be664188a28cb7 0x1be444280cb093d) (w 0x1b84162865b0ede 0x1a643f686af106e 0x2ddc0d183868df3 0x20dc16286f910ca)) (q (w 0x68e3c987490d5e 0x1a2c317862708f1 0x23c09d8c8c88f3 0x1be416481548df3) (w 0x172c256862f182e 0x1a1427e84e9195e 0x1e4c3a481911146 0xe1a0aac6af106e))))) (q (q (q (q (w 0xd02387c2c9032a 0x2e641c2869913ee 0x554387808f0276 0x20dc3c987490346) (w 0x1be445147298d5e 0x2374394826f05d6 0x1e4c3878b990f7e 0x1ca635788370e92)) (q (w 0x213c65784fd1145 0x1e4c0d186990682 0x55439482b50706 0x8aa0aac6af106e) (w 0x17cc13582e505d6 0xad40aa868d182e 0x1abc41b81a30e52 0x221427d88a282ab))) (q (q (w 0x1fb437081d1192e 0x1ec40aa88650d32 0x23720aac7930346 0xbe4065876f0322) (w 0x221417a835d0f9e 0x744357883709f6 0x1fb40aa881f059e 0x68c3d886e10d32)) (q (w 0x8520aac7931146 0x1ba20d1c62f085a 0xcec129421580b2 0xb941a8422b80d6) (w 0x1a8a2f9c34104d7 0x2b5234cc66b0cfe 0x191c2e988bd1236 0x2af40ed88ba8dc3)))) (q (q (q (w 0x1ca64f7846d15b2 0x22aa39fc2c5070d 0x240c1a947478d5a 0x240a007c00f05d6) (w 0x28641a8834f05da 0x1a2c35086a3001e 0x5560aa863e801f 0x22aa31fc4fb0e25)) (q (w 0x189c49047498d56 0x31c5aa47698c62 0x267436882368edf 0x2a72368c05319a6) (w 0x25c11b478380a6 0xadc1a04789846a 0x1d323c9c387070a 0x1724305479d89ea))) (q (q (w 0x13a427e840c8f63 0x17c45c98900881b 0x1c34455840d0b96 0x1e7400a86ab0e9a) (w 0x5600680030016 0x1a52206c64b1201 0x54389470d8c96 0xe001800b001a)) (q (w 0x552005c68b0ca5 0x22cc0aa400d8b1e 0xf562ae83d4802b 0x5521ebc55d07ad) (w 0x14ec0aa45358a6a 0x163e2fa81548a77 0x5522b6c56d02a9 0x15bc0aa45738ae6)))))) (q (q (q (q (q (w 0x15c62b881548adf 0x8b22bbc57702a9 0x1574114422d8aba 0x17d62ae87308453) (w 0x5522cac59502a9 0x19bc0aa45918b22 0x168e2ae85a28cdf 0x5522ccc59902a9)) (q (w 0x19b40aa45978b2e 0x199e33381548cdb 0x552110c22102a9 0x17bc0aa453d8a7a) (w 0x17ee2fd81548bdf 0x5522fbc5f702a9 0x8940aa43d187a2 0x1cc649c8154844b))) (q (q (w 0x5523a6c96f02a9 0x1574479479d91be 0x1fb656b81548f9f 0x552403c97d02a9) (w 0x2c0c0aa481f9716 0x20fe4e88154906f 0x552432cb9d02a9 0x25fc0aa4885965e)) (q (w 0x225e55381549117 0x55244ecb3502a9 0x25e40aa48a3975e 0x22ce6328154915f) (w 0x55245dc55d12c9 0x28bc0aa44898912 0x237e5c28154917b 0x552111c22302a9)))) (q (q (q (w 0x157446c41ad835a 0x156e2ad815491b3 0x552475c55d19cd 0x1c140aa445988b2) (w 0x16f62de81548e0b 0x16ca479cc0502a9 0x3fc0aa45b38aba 0xd0e1a1815481ff)) (q (w 0x552136c26d02a9 0x87c0aa41b7836e 0x55622e8154843f 0x11222ec55d0a81) (w 0x140c34e40458aba 0x15dc38d848b0bd2 0xc2c4f5820501de 0xe6c1cb894f0bda))) (q (q (w 0x19e41b782d50732 0x8842b943998006 0x10fa2a0c5970cde 0x1c7221fc5a1088e) (w 0x157639a801b0c7e 0x1cbc58b866b0dd5 0x160c353463f8006 0x23ee25a84808d4f)) (q (w 0x1fce3f98d130ef5 0x2ee214fc3cb053d 0x242e4e381090662 0x89a48dc1cd152d) (w 0xc0474227852a 0x24260018908811f 0xa5a48ec00312f5 0xc47142978006))))) (q (q (q (w 0x24e600189f491c7 0xffa3dfc0030f7d 0xc20443ff8006 0x24be001892e8813) (w 0xe6a203c003080d 0xc1ca439b8006 0x24ee00189e6872b 0x261a375c0030dd5)) (q (w 0xc5a349418006 0x256e0018b9892a7 0x27224afc00316e5 0xc2ba49638006) (w 0x24a600189288aeb 0x2f8245ec0031179 0xc0cd49658006 0x215600188548337))) (w 0x116246ac00311a9 0x4598006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11695532999000167858180),(1,135),(4,128657491853445),(5,140203706212539),(6,15638241382),(7,1148553157460459676),(8,128657491853459),(9,128657491853475),(10,6789226074625289551974),(13,5704785945),(18,604184865318240770800217137285),(19,62870636617056572025176197),(20,1026937276964839561),(26,887299847174111366),(31,531481937547378695),(32,905319193217540233),(33,9371761230047985442942),(34,9334894775594703560807),(35,974901),(38,17115778057366090004492059910343041030),(40,1582208708279871308746537518120969),(42,5354813653491273922465216791248900),(43,1582206226354241226135316910358532),(44,119989614136321549866778630),(45,62870636594534725597626501),(46,59243748495756043683463301),(54,941344691298836612),(55,900803498022609028),(63,35893375083005421655375114166913409169),(67,14942214005766452543494),(71,11678236816),(76,3837319124235667931153),(78,7895936133009253769302),(79,8560118005452542083217),(87,382836206641291283),(89,1126002723126419603),(92,70126146975197199670255779),(93,75566940623002806913810636),(94,7859114700806403817619),(96,454892702174224403),(103,207993875831552096154192756740),(117,7822162666963474751634),(123,1062975421309165769),(125,1338772741642229448518014897012740),(126,10256777031044749778962),(127,1148526768912932966),(129,9076770979995400216723),(131,8191327264457341788313),(133,1108003718182658195),(134,1134996177076560021),(135,604185469781294710348062105748),(136,38085258972452033805811718),(143,3578997148809330630676),(147,70124191552762045392953493),(150,17046683713),(154,222849155601905810708910620676),(163,1139513522344337561),(166,122608030015634),(169,396351403905458184),(170,1062978718166024294),(176,3837377660034230853640),(177,4501271293853754974231),(189,463924643527991334),(190,810733699196231725),(191,3579064689608527888401),(192,9371729704300569567366),(195,427876053152079903),(203,869291496448434329),(205,106114550341785),(209,75566903472778689710784646),(211,270245118056128547),(212,10847144907794861588519),(213,3726467505962992566307),(214,76473007667795487293243494),(216,8449437544858776797320),(217,75566940623001156505100451),(218,139104597409857),(219,69218862391245859177250918),(220,9002835366219214913669),(241,815242252061605928),(242,1139539362880618520),(254,579421832369809290518511001762),(255,1026915284316102803),(256,65893098789592479042961548),(257,837755296960454709),(264,19608202219155280939571775580621897732),(265,1338772745269375909803418336673796),(266,95811097744028966372655110),(267,68310876637340193592213667),(269,1135012671697289277),(271,77078097816448050262253670),(272,100616656707686),(273,8449437548707738624102),(274,100617059360870),(275,819752450236145826),(276,783718705347706983),(277,70125113998057619821199513),(278,819750800901554279),(280,2393542227302386215730607370190868),(288,9372085537605506277502),(289,8449559144797226287238),(291,8781713130314444120229),(296,8412580083309285474341),(300,4685752250888431706147),(301,36876296268389996135145517),(302,2150098839976533167854894152990724),(309,137451504328874),(310,1148542162075721830),(316,1053939631060721826),(326,1071982619355881673),(331,131403519107230),(332,100067035119783),(333,139104127459372),(335,807172572763133256171920867363),(352,1031438675689709737),(363,14499438109751106387972),(365,55617339989819574940057736),(383,160630226750391142434515309491985634607108),(384,101167217803412),(389,463904850171019305),(392,34088551759894),(396,815246651652546713),(398,4949363559935925648426429181608004),(401,9408965495707892056198),(402,101167352037526),(415,95043462222458291947203576251559880482925205348466692),(417,1148542161136173158),(418,9334917227613417316373),(420,4685752250888431747114),(421,38387896044061079367925786),(423,12550750362),(426,58337570657900681810362502),(437,119686534117683002794442758),(438,1139539359122522136),(443,12913288357932669026327),(446,139105067073728),(454,207996898847158477818741964804),(456,1148519072331612326),(458,108312768168068),(459,109412279795844),(460,40877046982260345371783521509178679321),(461,124805442584708),(468,396363501620371461),(470,11953868503918762827780),(471,8634058128326315778182),(475,688330328327437770552456183826),(480,954875284611965060),(481,1026932878649892996),(482,1026937276964839556),(485,179226167279687),(486,179227241021511),(487,179227241136199),(488,118210990497894),(489,14362935495),(490,13423403111),(491,14362927207),(494,16980418597),(497,572011034249224245),(499,1148557006153908407),(509,14942340130748496445506),(510,1148555360442638431),(511,112710814679172),(513,292185285143130405016711774231),(514,139104127500388),(515,120407396073604),(516,129203489095812),(518,140204713017525),(522,130857454641328),(526,125358554259597),(528,8707917157816138596525),(531,12913288357932669026334),(533,1008921229187940496),(534,134702725193901),(535,1144037465621479582),(536,1144045712361414830),(538,7933059328928938008729),(540,237708971168674583382570696710),(543,905332389907341457),(549,1139511872942612643),(553,262469585527588075253608267780),(554,4353827965996116385811),(556,69218973125754596474650726),(557,1148557006153900185),(558,125359560679527),(559,74658069272249867607261336),(561,3837377677628765667349),(565,9335119974269178806296),(567,950371684984594581),(570,463904850170945558),(572,1148552607704416390),(574,67401968339036117913903126),(575,1143998427992055934),(577,999917878962077846),(580,17114685542),(585,38387748704319311962431538),(586,130307497607301),(589,3800421132487614578713),(591,454916894383218708),(595,864793395117391933),(598,139104597409979),(600,116561655046169),(619,74357940935343790536409266),(633,139104127287360),(636,959369536578232467),(643,1130509621490065561),(644,3800358068347996520473),(645,1648378493627318318),(653,1008928926708973726),(654,123159665344601),(656,1004356049123803168),(666,15369789542),(669,15772442726),(670,15235047526),(671,160626238498426985074362314996870866403332),(672,1017922379719188582),(678,1071971074013790377),(682,1062977070777794724),(685,9335151505514421616742),(686,729663412841750553),(692,160627900459416695916788569122126245863430),(693,382836208453320729),(694,9076870068534930620518),(695,9076870068534930358374),(696,1071984267951915110),(697,9076843043636752203878),(698,97318457319579),(699,9076870065234516426854),(702,486445391383535689),(703,495452590638030889),(709,30528956009983187666411556),(711,17114718310),(712,128108474212454),(713,900805694293991495),(714,15638012006),(715,15637749862),(716,128106594902118),(721,1049464070926041191),(725,4501537039771236974642),(729,1067478471247413351),(734,6752323580378127450214),(744,9335119974268372779052),(747,454899300049461268),(751,76473302901284455144849452),(752,139103590375597),(757,1648386740300103726),(758,69822948237334),(759,16040943718),(761,75564763641462789311365272),(762,100067035111527),(763,16040452198),(765,140203773485158),(766,140204243247279),(767,1062960024790573201),(768,1044961022799421613),(778,77075773269958246540673171),(779,77075773301490041740353689),(780,797228950245154852),(782,67625871384596),(794,9371630605862749773845),(797,1135006073687121981),(799,631424986902096203095028564022),(809,140204511707351),(810,139104127500332),(813,106114684625049),(819,17114783846),(822,16577650790),(823,16577388646),(844,140204712902839),(850,17114710238),(851,3800322043399536713764),(856,14351864145614343290884),(857,14499438098204019703812),(858,130307900006578),(859,14647012050793696116740),(860,14794586003383372529668),(861,14610172612439680614406),(862,15089733908562725355524),(863,15089787958356128956422),(865,454911946580926484),(866,968375087236792473),(867,1044961021390299300),(868,14462598659850004201478),(869,3186971),(870,14794640053176776130566),(871,3187055),(872,17281708413190526589696146536373886992),(873,128657491853468),(876,3252551),(877,137451504246947),(878,55617340003333672759754888),(880,9335097462319765684400),(882,14905257468874591666192),(885,75566940622974765004636292),(887,2555776748051376657561661292544006),(890,89070240825423),(892,76471457974645264393306246),(893,9002826357370357227653),(894,900808995714924616),(895,70126146975193350909665413),(898,828762948696875110),(900,756693807639068712),(902,139105000063157),(903,12953297041),(904,1026909785281298532),(905,89070912028804),(906,106114214764697),(907,729666712316706840),(909,963859390498111574),(910,954852191243370580),(912,810737003167514676),(914,864780198695960640),(916,2150185508474517041085369102270470),(917,55617340007836172875448378),(919,819744202422255670),(920,7969961829224621981798),(922,138549337931908),(923,423386199433338905),(924,1053962173800874068),(925,34088551882774),(927,12953395360),(929,9408965512749248544902),(931,16980598849),(932,16980598881),(934,70125667499472766603804774),(936,8449581680390569140357),(944,1026913084486623269),(946,1139548708125474840),(948,16980566189),(951,454892702778204165),(961,31435871668052554829561881),(964,468396903785332753),(969,7121262966551725998232),(974,1031441426146426982),(976,102815747006621),(979,1053962173263708200),(981,729669461565677620),(984,1071985919501574352),(991,842268799239692432),(994,1053962173263740972),(999,109962437927015),(1006,8707894651364685938852),(1009,1053962173263806516),(1014,40878588658308655252281199112474664996),(1017,819744746271850540),(1019,819722210310119483),(1020,16577421466),(1022,1053962173263822902),(1024,134704536404020),(1027,17114832998),(1031,837758600931737658),(1034,1053962173263855674),(1039,17114808422),(1043,4501537037571811065906),(1046,1053962173263904832),(1051,139103590449254),(1054,62870636635070970534658181),(1055,1099008066819752038),(1057,14698373267),(1059,16442490932),(1061,14647012061241271173124),(1063,120409074098333),(1064,17114775787),(1066,76473634730983857935630489),(1067,981896881503576211),(1069,1148555358832754760),(1074,1108014716520022118),(1078,138554170360012),(1080,1031427131153162388),(1082,1139541013557887076),(1084,46733271146515),(1086,1144042962843959422),(1090,129207046316134),(1093,140203303420006),(1095,1139511323186634900),(1099,8781695138458540515430),(1102,125906229502054),(1105,140204511191142),(1106,609121814252091692985545334792),(1108,8412670144302153113621),(1109,16980598910),(1110,4058752127206357917737),(1111,7933045818130055766118),(1112,454911946580967497),(1113,1031441426146500710),(1114,7379512873936181411912),(1115,12953518253),(1116,2150158270771006118228631549427716),(1117,94019519832167),(1118,6789226070776260657254),(1119,1582191373794258791636246970105860),(1120,680108419080183858),(1121,32989040254996),(1122,9408947483511157735574),(1123,3984965149814423920681),(1124,486445391383207977),(1125,106115020226729),(1126,8707655931444088512657),(1127,9334867745748587855912),(1128,71335257271255916770336908),(1129,32989308690452),(1130,1031419433430794380),(1131,1126002723462176941),(1132,75566940366272335426273383),(1133,1139536614974365860),(1134,12953428128),(1135,1071986465297473638),(1136,454896551270432813),(1137,11879686302),(1138,270245118056177705),(1139,1049448671051579432),(1140,4058752127205888016406),(1141,549710666816489904365827178568),(1142,193140408490553001469529890820),(1143,106114214781081),(1144,604186980938614244832480403494),(1145,562079488296702289474422358118),(1146,1098981125765111972),(1147,9076798002144061595846),(1148,35667370430758769427669033),(1149,74357129229059453252870342),(1150,9335160511064274591925),(1151,9076770979996407218326),(1152,140204713083116),(1153,122606016749714),(1154,1071984268623225001),(1155,16443154516),(1156,69219378967641615043338372),(1157,65289927228437015951573145),(1158,139105000005805),(1159,97318120980524),(1160,1098984424098439315),(1161,1098979476296114323),(1162,1139511872942653588),(1163,6789226070776260771984),(1164,9408839395470833500310),(1165,3984951630217771065385),(1166,12953460894),(1167,47834460618772),(1168,139105000128685),(1169,125906430894243),(1170,1098979476296245411),(1171,4706083584322330994628697533776004),(1172,106114751733918),(1173,828762948495548566),(1174,30240126828564),(1175,70125667436400930001584260),(1176,9335119983066211582004),(1177,56631627382820),(1178,9076626847213192241302),(1179,9372085528807668424830),(1180,1148524020402225309),(1181,106114751766686),(1182,1139513522411446436),(1183,1148519072331612310),(1184,11879653534),(1185,6899798442230055862412),(1186,9408663734191557648528),(1187,8560118009301034098824),(1188,16980418724),(1189,1126002723126517919),(1190,16845856894),(1191,69822948237350),(1192,9371810715761507786807),(1193,108314177724548),(1194,270245117116358661),(1195,1139541010738348096),(1196,106115221495968),(1197,106114550341789),(1198,1062977070777671843),(1199,869295894763413661),(1200,8707908163813708046537),(1201,106115154387101),(1202,534855083523274103454310801556),(1203,59380540940324),(1204,725165861937872960),(1205,4353854988144777797654),(1206,499958389490360388),(1209,14124386227962115924295612256487645190),(1211,35738087759908),(1217,9335106466768831619168),(1218,1099007517265797316),(1220,1139541563380924624),(1221,76473782561670766315937888),(1224,604184865318429923084078465157),(1225,106114214731921),(1226,86871888846994),(1227,16980271275),(1228,137451504328858),(1229,382838957232390169),(1230,3800358072196287201288),(1231,3837386668332997222436),(1232,3800484172986323378212),(1233,64874877435911),(1234,47152018080079915230937104),(1235,270248416792387625),(1236,1026943871617933408),(1237,32439150157865),(1238,73753035317191153861173381),(1239,119859250946199),(1240,128655344099495),(1241,531457195314110505),(1243,65965048824849939653355528919397318662),(1244,1107986675685204131),(1245,1062963874759049385),(1246,382835108740366361),(1247,3247009808025748152345),(1248,9076622340864785719446),(1249,292763115857453076),(1250,31435797948646748888268820),(1251,7969961814379738636420),(1253,48384350789700),(1254,783714856385847430),(1255,463906499706937385),(1257,1031423832416952468),(1258,1031430429688086697),(1259,609140250924671058331470971027),(1260,1099004218328064201),(1261,5839167508),(1262,1130504673821892755),(1263,1031423831544315944),(1264,454899300452180009),(1265,531485236082286662),(1268,463926292795432998),(1270,396363500479750164),(1271,396363500009848852),(1272,454893802491289620),(1273,1582191373794443236556237485244420),(1275,129205167120538),(1276,31435650374687562276347921),(1277,30240126844950),(1278,35738087759892),(1279,1098981125563646100),(1280,869294245227561108),(1281,55616823408919120069165201),(1282,55617007930405251917725829),(1283,140204243271859),(1284,7896021708000048857174),(1285,3246874668697624141832),(1286,5571448183400665071686),(1287,108307801612370),(1288,4353868500592994476102),(1289,38387195193896963911598121),(1291,6899875012220888047756),(1292,131403183644834),(1294,1071986469257224337),(1295,17114710111),(1296,7822234731705210650708),(1297,4353827965997123420182),(1298,106114214789273),(1299,106115154313369),(1300,32989040255012),(1301,270246217769132073),(1302,3726571092053426774041),(1304,1026913077574344741),(1305,574469467897426504574460141650),(1306,1044953874564718790),(1308,106115221528736),(1309,864790644526325824),(1310,5839167556),(1311,680108418610380838),(1312,454896551404675113),(1313,17114579119),(1315,12953452577),(1317,34088551882790),(1318,14362787959),(1319,14698373298),(1320,837755296960454701),(1321,463904850171043881),(1322,1026915276597567525),(1323,116558433886297),(1324,7969822190145161560087),(1325,1062960024790573167),(1326,1044961020786090153),(1327,123158724812885),(1328,1044961020786090148),(1330,31435797948646748888268821),(1331,626461740068109465145184551058),(1332,382838957366747161),(1333,8670811985640946892946),(1334,140203639267515),(1335,46732801245209),(1336,15973589168),(1337,8412471985915394564120),(1338,1062946280693907493),(1339,140204511772907),(1340,3837170490052855488520),(1341,129205167120557),(1342,65289410679062857581273236),(1343,8191327264457341984921),(1346,112711754424490),(1348,60755311598652198971572358),(1349,31435797935126603150729241),(1350,3984965149811403948052),(1352,486445941139071012),(1354,382838957232504857),(1355,486444290798067748),(1356,31435797948646749693878342),(1359,1112518865702125732),(1360,4353823444802960932889),(1361,1148548761762881719),(1362,1582191373794627758048966672064521),(1364,4353927054535982620710),(1365,77078245480402807456981017),(1366,8449581680390569533588),(1367,139104126533676),(1368,1107991623487627430),(1369,76471458001670711253639192),(1370,1098979476296147091),(1371,1135006623913361540),(1373,8744225120831488237609),(1374,48384216309779),(1375,3837125451857222836232),(1377,3837107435809445978117),(1378,3579064689608527872017),(1379,30528623955072462795079700),(1380,463926291654434857),(1381,269896318663066720822047588356),(1382,463926292661215268),(1384,334878394236491395816100643687565768204296),(1385,144294679174493007316924108101138809782288),(1388,50033685340180),(1389,2474746156930573076588095393259541),(1391,828761848849571973),(1392,3837251552646923583513),(1394,797194311400996900),(1395,10883876259756947587076),(1396,1098984424232886420),(1397,9002839869818506813524),(1398,468400752277372933),(1400,1098984424232886436),(1401,486445941138989091),(1402,3984965149811403989012),(1403,118479416146543790589607942),(1404,100067638698036),(1405,382838957635182617),(1406,12953321521),(1407,1139548708125704244),(1408,139104126992484),(1410,51682885672982),(1411,1139541009933041716),(1412,531457195313979417),(1414,3837170491702391414819),(1415,106115154485408),(1416,8449581680390435315910),(1417,564532698138107373520033136656),(1418,118780208786929396962467846),(1420,1031430429822328876),(1421,50033685340228),(1422,31435797948646747076198405),(1424,1490998),(1425,2109588495269298967992738181750792),(1426,8449581681490282094725),(1427,33249297426088779860983830),(1428,140204243247326),(1429,292185285143085369019565654038),(1430,499956736397221924),(1433,481942341511651369),(1437,69217681669002059599462444),(1438,3984965149813753159748),(1440,5172633493304110454576081011466310),(1441,140204511682743),(1442,140203504656567),(1445,1148520721666203798),(1446,4381515518200931344485162485579785),(1447,128654404575399),(1451,212947450041573385342862540804),(1452,14757782585029880373266),(1453,160627567726412864958653021312499385942020),(1454,1031430429688012948),(1455,1139539362880946240),(1456,382838957232463877),(1457,7969817698090406273160),(1458,139104597410027),(1459,604186074354943536047022768328),(1460,15906586797),(1461,67103352950386161659338793),(1462,4353854988144777797702),(1463,9334881263146218397865),(1464,3837161484503136673800),(1466,1139516820744904867),(1468,3984965149811873849380),(1469,1031449121452834983),(1470,973056536625205464232729034756),(1472,463901001746030614),(1473,1053965472738410592),(1475,35667112131297494145056841),(1476,9335119977568653639776),(1478,8449428540408032542774),(1479,139105000063205),(1482,16980443365),(1483,1026915284315185189),(1485,7342335617775384059989),(1487,1031430429688012966),(1488,1053967671761666148),(1489,9335115478367811158212),(1492,3837377668281373466660),(1493,7969822189595405746312),(1494,65288746528717261757423752),(1496,9076667379610442473622),(1497,968391031162069145),(1498,64382716314359581811826824),(1499,16845996219),(1500,7969822190145161576581),(1503,60755311661705892692476038),(1504,70125113957525223174865049),(1505,140204511772847),(1506,1067448780742549666),(1507,139100771754138),(1508,1026920231715643492),(1510,9371761233896812986494),(1512,982944340424173133789904551940),(1513,1135006073687089211),(1515,70124486732196270763475077),(1516,8560118007651766509701),(1517,8560118009301034123397),(1518,9076626847213796319401),(1519,6678464537692285845544),(1522,140204243271867),(1523,31435650374687562141933576),(1524,9076640358562769789097),(1525,2576158204948905274243567503949862),(1526,1139548161054695653),(1527,139104597401829),(1529,1107988325019869350),(1530,8412616112100734443564),(1531,15906676954),(1532,1139513522411446420),(1533,3800421132487614603289),(1534,1139548161054695597),(1535,4161200135),(1536,1058448728716058778),(1539,3800484190580187258921),(1540,9371972910221762240575),(1541,139105000128747),(1542,12953518249),(1543,1126020315916681373),(1545,6899870508621260685452),(1546,1099007517265797284),(1547,1126029112009703599),(1548,74355727132375418844422291),(1550,9003042531802678059156),(1552,140204242854063),(1553,48384216080403),(1554,31435797948646747076239365),(1555,396363501956145177),(1556,139105000128717),(1557,102815948365981),(1559,54429986775078),(1560,1148541615004516551),(1561,531454995149824019),(1562,9261373532570748764310),(1563,32439150157860),(1564,55529297059885),(1565,4353679326865300561939),(1566,3837377660033761067016),(1567,572013781484757033),(1568,1794261),(1569,9372044967270675587198),(1570,1098978926540333209),(1573,9002875898615861289024),(1574,1139544858693967956),(1576,16980459733),(1577,16913350740),(1578,8043699253277296402579),(1579,15906676780),(1581,1053962173935091798),(1583,8560230603689764896913),(1584,1917141),(1585,1135012670756855861),(1587,9335119974269716103252),(1589,819750800968704165),(1591,1135012671696379957),(1593,139102448779348),(1594,626453277144555715635190382632),(1597,968380035307593881),(1600,626472017155079314407454687366),(1604,139103255044192),(1605,12953510057),(1607,454910295165779973),(1608,1053962173263970376),(1609,16913006689),(1610,463926291520135173),(1611,454916894383218724),(1612,7896021710199340605526),(1614,139105000128741),(1615,16980590821),(1616,17114833125),(1618,75566940623002805772632227),(1619,139654957015166),(1620,454896551404675117),(1622,7822284280641524047925),(1625,140200283185299),(1627,1053968221517553861),(1628,1062977069368483985),(1629,499958389288804420),(1630,9002839869818506780819),(1631,292763116193030185),(1633,1031425481885556869),(1635,1139539361471373376),(1636,1783460640904921132),(1639,6678527593585029709868),(1640,138550613131413),(1641,328789163828871193),(1643,116561655931021),(1645,396363498935975941),(1647,1126029112009703587),(1648,73751264213555956528857220),(1649,463922444504834121),(1650,531485236149411907),(1652,81919522545746),(1653,454911946580967501),(1654,55531176370249),(1655,1139536614907216041),(1656,125358554259588),(1660,139105066909852),(1661,139104597319853),(1662,139104597008557),(1664,973056536625236998775969464324),(1668,73752924434039987816833157),(1669,31435797948640151952490501),(1670,1135006622973837356),(1671,123160269340827),(1672,3837386660635610472456),(1674,16980418761),(1675,1130537662258159803),(1676,1139541012484030620),(1680,9003042531802677936261),(1685,17114816570),(1690,16913113184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ca4b7c0031901 0xc5df48f38006 0x25d60018a8892e3 0xd23a1c0030e85) (w 0xc4e640358006 0xebe00183ae92f3 0x90a1aac00306a9 0xc0c042438006)) (q (w 0xc8e00183228303 0x1be223cc00308f1 0xc0d146f98006 0xbac13482168007) (w 0xa2404b80568347 0x294c0b289a1187a 0x8341668047062e 0x5b4051808e80af))) (q (q (w 0x17b2051c385052a 0x2fbc5c1416d81ea 0x85e3c784fd09d2 0x13f427486811705) (w 0xd743e5878f121a 0x25f6082808e92f7 0x414192497f940a 0x122415089a09303)) (q (w 0x191c5f64987870e 0x7444a48894931b 0x25ec17a498f8376 0x174c256881b059e) (w 0x27124bdc98f0c8e 0x297c1d089b594ca 0x15c0aa49c590c2 0xcc437c88030592)))) (q (q (q (w 0x1d044378385182e 0xde44b483d9131e 0x1a0434a862f0ed6 0x25a627e84e91706) (w 0x1f2c29582bf02a9 0x25a440d8c3907c6 0x27bc5c180cd08c6 0x25a64c784fd09d2)) (q (w 0x14b406284cb1171 0x2a345c1801f074e 0x1764579854f0a96 0x1e3c4b485c10b96) (w 0x27143a0884910de 0x22144c14969931e 0x271423284fd1266 0x263c44a822f1352))) (q (q (w 0xb3c63d881a88cb 0x206e49682f91006 0x147440d84650f1d 0x226c4c7888112d2) (w 0x1dac4bd89a9112a 0x17042564465845e 0x85e32382168a3b 0x206e1668c8f00ad)) (q (w 0x201c40d845b1005 0x22544d489c507b2 0x8bc4c78465042e 0x220444c874110de) (w 0x65c3c742178ed6 0x1dac10b87ad058a 0x218452d85ae842f 0x95429683a10a8e))))) (q (q (q (q (w 0x9f4394846d0c3a 0x22540eb87cb0bb6 0x21bc49681bb1292 0x32c16287411092) (w 0x258c3c7445b8952 0x220444c845b1006 0x263c4f7445b842e 0x1eb444084a90196)) (q (w 0x85e22d82171132 0x13a427e8a771705 0x262a22dc6950c4e 0x85c44c837d0d26) (w 0xdf43c7845b0f1e 0x20cc356889b1132 0x19ac5f24217842e 0x10d41ea8bb286fb))) (q (q (w 0x172c2f7860c886b 0x15d222dc597058a 0xe0c4cc83850562 0x85a232c32f0d0a) (w 0x1cc210bc8991912 0x165c2b84547896a 0x16be2c7869e8aeb 0x187619682dd1a11)) (q (w 0x40a349c0e11a41 0x7d437d472987a2 0x1cc60068b948df7 0x1d061c181891239) (w 0x13a45c18b8916c9 0x1fa4325878f09fa 0x116210bc899042e 0x191206cc1b701b2)))) (q (q (q (w 0x14e41cd41b78a6a 0x1e3e4ad89388ed7 0x3fc45e806b07a5 0xa5463540ff8666) (w 0x77c19a83068f5b 0x1e3c00747cb85c2 0x13c35d400f9842 0x2fca3c7c9b70472)) (q (w 0xcac18347e98cde 0xba460c432b85ba 0x206e4d8827e9007 0x2d2a419c5a11781) (w 0x218619988498202 0x23a437cbc30645 0x15fa440c2b90556 0xcc41c148958bd2))) (q (q (w 0x26741ed8ac89133 0xed426189089137 0x20844f087b28987 0x10a42b04909913e) (w 0x12645c34429884a 0x85c27a878692d3 0x166c261896092f7 0x11c2c1842892c3)) (q (w 0x16745ca88769307 0x10a24c1c9830f4a 0x11c4c188730af6 0x21cc2ce8b948853) (w 0x85a4c1c4290a56 0x26ac35587c319f6 0x1e9425688130c8e 0x21dc32385d31306)))))) (q (q (q (q (q (w 0x204e214852b10e6 0x21dc33f8c9f10e5 0x204c43d84290a56 0x21dc27d87868853) (w 0x260e252886b1027 0xe84439883710ed 0xf7c1ce881310d6 0x1094211858d1306)) (q (w 0x161c54c48138852 0x10a440388769317 0x32da4c7c6ab10f6 0xb143708cef09c2) (w 0xe84276886a8dc3 0x1b84439858707be 0x165c212842308b6 0x1e944c7821710ee))) (q (q (w 0x20aa370c4291026 0x1b864c186e10d5a 0x163c4458c310d49 0x10a42cb86e110f6) (w 0x85c40987a507b2 0xf442b946e1931e 0x1aac43d45738cda 0xb1432d4813900e)) (q (w 0x4400486f49307 0x13b410b498f8026 0x26262f7898889db 0x13844c784fd0f0d) (w 0x204c10b84431312 0x165421486e110b2 0x1e1e37088590852 0xd4c2fc800b1a1d)))) (q (q (q (w 0x290c3458bc30c6e 0x2e49c819912b6 0x85a25fc4bf042d 0x130410b41998332) (w 0x148e29182168983 0x85a27ac4f5042d 0x13bc10b41938326 0x13c6278821689df)) (q (w 0x85a275c4eb042d 0x144410b443d887a 0x143e28782168a23 0x85a28ac515042d) (w 0x110c10b45138a26 0x111622282168887 0x85a224c449042d 0x131410b45258a4a))) (q (q (w 0x12e625c8216898b 0x85a25dc4bb042d 0x67c10b44b38966 0x137e26f8216833f) (w 0x85a270c4e1042d 0x143410b44e389c6 0x6360c682168a1b 0x85a0c5c18b042d)) (q (w 0x67410b41a18342 0x85e2938216833b 0x10ba28dc51f0a35 0x147c215442f8a3e) (w 0x13fe28f84fe8857 0x1322280c51f0a01 0x147c26344c98a3e 0x147e2768c72898f))))) (q (q (q (q (w 0x602293c59d14b9 0x10ec14641818116 0x1ca625e8728851b 0x2e1a467c22f119d) (w 0xcc43a049398cc2 0x84e01e82129353 0x25a22c2c5850f05 0x198c10847838cc2)) (q (w 0xe6632f83988423 0x263a17fc66505fd 0x263a4dbcc2909c2 0x26244db868309e2) (w 0x192c40985950886 0x29fa3c3c7870fc2 0x1cc458948138a22 0x2141fa83f70106))) (q (q (w 0x21aa4c4c3f90102 0x271625289b789da 0x27141ef83a1136d 0x108c4c485870d56) (w 0x26263c38859084a 0x263e27285cb131d 0x129421284231315 0x1f84325855a8847)) (q (w 0x21ac2118b130dc2 0xfdc041878710b2 0xfe4040808507ea 0x30a44c786948847) (w 0x1b843f0864b0846 0x21ec33f878710b2 0x110c30944239312 0x17044648872884b)))) (q (q (q (w 0x24842068c9d0f86 0x192c355887b1156 0x1e9421184290fc2 0x1e1e0708a008dc3) (w 0x7bc50080e71349 0xfd404280830102 0x20ac37083f907ee 0x108c21487e10d5e)) (q (w 0x1bd455a89a48f4b 0x21404180810f4a 0x192c1fc83f707ea 0x1abc415833516ea) (w 0x108c21487e10dc2 0x1444594408192f6 0x39403640838cd2 0xfbc1f481f103f6))) (q (q (w 0x3641da879d08b2 0x21da036c591097e 0xebc1f440818102 0x12fc28683d1110a) (w 0x7c465e40858886 0xf4425c83e881b3 0xfbe28a86a4875f 0xfd61f884190051)) (q (w 0x30321fbc5f9011d 0x137432243f9866a 0x135426b442389b6 0x11664af83848853) (w 0x5e408c80ef0649 0xfbe30283ee89ab 0x289a222c44507d5 0x277453344d79352))))))) (q (q (q (q (q (q (w 0x7f217ecae905fa 0x13f43c541fd8026 0x1376356882c89b7 0x1d4a370c68118a1) (w 0x1ffa37ac78b152a 0x3427e82fd187e 0x1a0434187391156 0x1c744888685102e)) (q (w 0x1ea432381fb03ce 0x2e544a481f10dc2 0xbf461f87fa8f4b 0x2044008891109fa) (w 0x191c006859b0dfa 0x22ac34186810d0a 0x25240f381fb0dc2 0x1f0c2cd87a28f87))) (q (q (w 0x1f0e5ca894903e2 0x275a3f0cc3f0019 0x1fee59086310c7a 0x2ba458780bf09a9) (w 0x8143fd8b8d0652 0x25240dd8647046e 0x13f417e44d5894a 0x191c26a87650eb6)) (q (w 0x13562bc89490dc2 0x135448888991719 0x252445586470fc2 0xdb417e47fb8542) (w 0x2e3217ec68109ae 0xbf2415c75b1222 0x20b64a486e10c8e 0x14c119894f1056)))) (q (q (q (w 0x1fec45589490c8e 0x191c568882c8467 0x12945ca85790c62 0x1fee19487a50f86) (w 0x1f0c3fd80531059 0x20ae3f08b8c8ff7 0x244466987e10eb5 0x191c11987fb1056)) (q (w 0x22ac5ca89490376 0x1352119c7a50f86 0x1d74029800d133a 0x191c119880f1222) (w 0x79c0fd81bb0d0a 0x1f0c3d28b951292 0x135627e87748467 0x7c434186810f4e))) (q (q (w 0x1542119c2331292 0x10645d147a58b3a 0x13542ce85d30c72 0x1e9c01a87a48833) (w 0x18e432380110026 0x174c4a486830d02 0x1d2427844198832 0x1d2635584f089ab)) (q (w 0x440098035106d 0x2524341868109aa 0x30fc51387fc8f4b 0x26f43b28cf90322) (w 0x1ce440a87e3059e 0x8cc20c87a509aa 0x22ac34186810d0a 0x8ce4a481bb0dc2))))) (q (q (q (q (w 0x27ca20cc08111d9 0x20435d44d58102 0x21e04080868d77 0x1b32364c0810d91) (w 0x20435f46cd8102 0xfee04083fa8d7f 0x2bda3d2c08115a5 0x2041b547c38102)) (q (w 0x1bbe04086ee86d7 0x22fa229c08108a5 0x20455247e18102 0x14604080508ff7) (w 0x10e2108c0810421 0x20445c44398102 0x14fe040853e901f 0x13219fc081067d))) (q (q (w 0x20402b404d8102 0x206040878e80af 0x1a0c455874909b9 0x221a119c2330d02) (w 0x2f123a4c4ef09ea 0x5260a48351011a 0xe1a2d7c6670b5d 0x20ae0d0878f8592)) (q (w 0x19123d8c5ef0f61 0x27ba322c2dd0cde 0x20b606581c90952 0x172c43e84e90f2d) (w 0x1fc432586951852 0x27ba42cc8ab105a 0x1fc4065886b83a2 0x243434a88a10c96)))) (q (q (q (w 0x12a442c87d30bb6 0x13ec44448599156 0x1654042485990b2 0x115c33683d111f6) (w 0x261426f81fc810b 0x1b43ce88b313b2 0x1b629a864d076a 0xeba0fec2251561)) (q (w 0x165425c83d107ea 0x66458742258886 0xfd626c842e875f 0xcc40cf890b0d89) (w 0x1e76323855a885f 0x21ce27084f109b9 0x1a8a034c0690499 0x109243bc6690a22))) (q (q (w 0x6641c344258b42 0xa8c15384d490f7 0x16142848a790396 0x327243ec20d00a6) (w 0x6ec2c248858466 0x22e622482169167 0xfc245fc64f1109 0x225444148ed8886)) (q (w 0x18bc60b86f8912b 0x1be62e586950a02 0x243247dc5d918cd 0x684047490b9156) (w 0x238c30741a1831a 0x257e3148308921b 0x1ce222cc32908b1 0x144424044db89b6)))))) (q (q (q (q (q (w 0x262615d89ba92f7 0x24a24c5c5150d45 0xcd41c18385031a 0x2bac55a8a20931f) (w 0x23d44928278933b 0x5ac314868d069e 0xe0c1c289291296 0x67a0b5c33505be)) (q (w 0x2d3411d42798a02 0x252e355888891eb 0x23ec34a868109b5 0x1e2a47dc887120e) (w 0x23ee44388fb09d2 0x1a524d2c50f0b5d 0x26de32789a98466 0x154c306829d0861))) (q (q (w 0x1544208860a853b 0x221c357851e8863 0x189c44a86a08a3f 0x221c45587ff0d2a) (w 0x1ffe2e088890a86 0x22560eb835f1751 0x366327833901b1 0x7e010801f05f5)) (q (w 0x187412782b30459 0xce4003805f0dfe 0x203a003c1f10c9e 0x192c578461d838a) (w 0x229c3258c429377 0x17142e1861c938b 0x168422183f28c3b 0xa3c4b6811087e7)))) (q (q (q (w 0x27a42b0809902ce 0x14ac1d08ce31446 0x10c180496d8792 0xcd455a8925179a) (w 0x10c32588a68087 0x27143b9801b1076 0x329c45340438f2e 0x1dca021c0431112)) (q (w 0x24da492c80b0ad6 0x2264405493789d2 0x21642bf880b8ee6 0x262430787b50bd2) (w 0xafc0aa8d151142 0x202a44cc9370b96 0x1d3c0e8885900ae 0x345445081550af6))) (q (q (w 0x55643489370b96 0x1dcc2dd8a751379 0x1ed42d081970c1a 0x208c1678c8f02aa) (w 0x222444c84470006 0x345445082bf09f6 0x24dc2e588ab0d2a 0xb2437c400390d2)) (q (w 0x33461c81551046 0x1284205840113de 0x75c27d888909ea 0x345445080030fa6) (w 0x22ac34a864b0fe2 0x55643489370b96 0x258c16281971249 0x1f4c0eb81550f6a))))) (q (q (q (q (w 0x192c45087f10006 0x13ec44486951a2a 0x21a449b85cb1156 0xc096883a8007) (w 0x22ac32582408007 0x13ec54b888882ab 0x176c45087d303ae 0x1fc400185c10ba6)) (q (w 0x18d424f424182aa 0x75c3da890f032e 0x191c4508c9703a2 0x13ec444869509ea) (w 0x1fc4120812d1076 0xe455800302aa 0xd520aac1d31585 0x1cc142415182a2))) (q (q (w 0x50c04741d3857a 0x1aca0a1c2ed06a6 0x340418980f1040e 0x1b6414f424185ae) (w 0x3d407986bb09aa 0x73c063892c853f 0xaf621e83c0839f 0xd5619782210fd1)) (q (w 0x1d721e0c19f0711 0x18d646787531566 0x100e18b840317d5 0x2ca2d3c5a70a15) (w 0x66c1c340b3816a 0x2e5c15f8cfd085a 0x312a05ac1bb1292 0x2c1c34a442d8c96)))) (q (q (q (w 0x12b452784048db3 0x4400981488e9f 0x8bc2c8806c8293 0x253c1a8877c80db) (w 0x81414c86370c62 0xc3400685710ada 0xf4c29a85e9045e 0x1b6355806d08e6)) (q (w 0x1e742c8c4430c15 0x1e542a18b01001a 0x5141a7479d8d56 0x1b42f4879c828b) (w 0x1e76356877e80db 0x16aa3dac4ed0f29 0x1c2c2d345ab8cea 0x197419f86b7152e))) (q (q (w 0x14bc24983128b4f 0x33ac2d34493840e 0x323c06285ab0926 0x1ed43c58491089a) (w 0x1d842c489f1165a 0x1aac32e806d0f22 0x8bc16687190f02 0x1244588878a80db)) (q (w 0x11dc3c884c50886 0x187c2af852b0f0a 0xc2c34d84031426 0x1b41eb8583041a) (w 0xb3435584730cba 0x100e3da878a80db 0x2c3419f44938d56 0x16242bf8ced074e)))))))) (q (q (q (q (q (q (q (w 0x172c34a86470f22 0x138451e86d30b4a 0x1e04355865d09e2 0x1ddc49680cd0e32) (w 0xe1c15082bf016a 0x1dfc3be819f0d0a 0x8bc355836906de 0x1b63ca849300da)) (q (w 0x1e441d083a7067d 0x3341ce85a5106e 0x13844ed84670da6 0x1e04355865d09e2) (w 0x124c22684910e32 0x292c1038a530f2a 0x67c512406d80da 0x1b43ba86ab0f3a))) (q (q (w 0xcfe2628a7c80db 0x2dd43898bdf0f0d 0xcdc32589130eea 0x14be0cf83848927) (w 0x1de4355855f866e 0x3462036c79d00da 0x1a14614869509c2 0x17b43be86ab0c96)) (q (w 0x1e54036875301ea 0xf6c04a84188b4f 0x46c08c80210462 0x26fc0658a23125a) (w 0x127407a865d089a 0xdcc1b88403059a 0x3d42d387790e76 0x86355806d0ea6)))) (q (q (q (w 0x23a036c19d011d 0x25ea04ac19d0316 0x8c625984570cd2 0x1faa1edc4cd0a35) (w 0x38c38d44038b3a 0xc437e441981aa 0xb6016883c893b 0x86405c89811281)) (q (w 0x1ab441440b98666 0x251443485a789ae 0x17c05c86fd05d2 0x24fc43445ab80ca) (w 0x20a417481010d5a 0x160433ac33309ae 0x1e7650287848f0f 0x1bfc4a082b3020a))) (q (q (w 0x218c05c87870dfa 0xccc2bc85810af6 0x1e1e35688688567 0x1ed661c88111696) (w 0x20a23f4c05f17ad 0x1e1a405c4d70d5e 0x1bf41738837928a 0x23c10e8bdb1077)) (q (w 0x135c41483331282 0x4a402f883a907b 0x202c41e81050316 0x202e26b88290666) (w 0xb1c0ce84490059 0x94c4a386fd0d5e 0x49a016c065058e 0x1ed43e082bb03ba))))) (q (q (q (q (w 0x48437e88630432 0xb4405805f0b56 0x16ae19984d71052 0x127612989470939) (w 0x21a449f82cb05ed 0x4143e0835f0d5a 0x16ac24e89410576 0xccc016880b017e)) (q (w 0x93a016c4d71052 0x10a0efc21903be 0x94c16386ad128a 0xccc0ef86fd03de) (w 0x77e16e84d71052 0xb740ef8065106d 0x135c414802d0fbe 0xccc5018784805b))) (q (q (w 0x2c141fe856283bf 0x77c077810910be 0x1ab41028043128a 0x18a4328831f10ba) (w 0x196419983070c4e 0xb7426b88290566 0x10c10c839083bf 0x77c07086ad0dfa)) (q (w 0x14ac26b88290666 0xb416e822f11ce 0xccc1c84043916a 0x20a4173878703bf) (w 0xb2c17a43fd89ae 0xd7c2d3886903be 0xff437e81eb0f82 0x1f7c01681bb047e)))) (q (q (q (w 0xff626b88290086 0x12760eb835f05e9 0x169e582850310b5 0x2de42e2838d1129) (w 0x3bc2d381d706be 0x1b14190868b10be 0xb4416782d31022 0xacc199849d0596)) (q (w 0x5c26b88290e66 0x1b4099449d8cd6 0x125c42e80e31756 0x2172036c48d0922) (w 0x23ac21a85110942 0xccc246806d10be 0x4243ce406d80be 0xccc3ce44358666))) (q (q (w 0x3bc50f896a8b4f 0x26c22d3c21d0b4e 0x19ac3548aa30d0e 0x10a432488668b57) (w 0x146c27688668853 0x9fc22e85ab0852 0xdc1ce85490b82 0x41418d808f00e6)) (q (w 0x17a43e0866b0a56 0x1abc260442981c6 0x21740718429025e 0x14ac2b185e90b4e) (w 0x1b421a885f040a 0x92410e86590566 0x17c24e87c10576 0x1e1c26b88290666)))))) (q (q (q (q (q (w 0x8bc01688e70b3a 0x135c41480430fbe 0xb1c4a2402d87fa 0x1e1c021c2e70c2e) (w 0x20a41fe802d0dfa 0x19440dc402d89ae 0x38e173894480db 0xb2097c2ab0db9)) (q (w 0x80c4f6402d8cea 0x354068848d0a3e 0x6740948131017e 0x40419988490d5e) (w 0x11fc09440d180ca 0x40419980d10302 0x251409640d180ca 0x69a068c2e901a2))) (q (q (w 0x11ec14782130c46 0x35632c8b2b164e 0x17c03280e30e35 0x60625d881281c7) (w 0x135c41886ad1125 0xccc16381b0834f 0x28120d8c1f300be 0x1bfc4c882950636)) (q (w 0x6e631786410666 0x6e2101c33312fd 0x69c4a2878d0b3a 0x3443f341b18362) (w 0x6c438d80d90373 0x69c34b84d71062 0x69c33583331372 0x93c14a82028363)))) (q (q (q (w 0xbd40dd878d04a6 0x1f9c38d83d7087e 0xb7417482e704da 0x69c19986410596) (w 0xf5c110421380d6 0x84c4a28391087e 0x2382109c1a70666 0x223416e87e70596)) (q (w 0xaec3f4426d8362 0x1c6c199826d0f92 0x3fa136c2e905ce 0xa560d389450112) (w 0x2fc07085d70fcd 0xbd456680ce8557 0x211439e81130bae 0x223442f84d71062))) (q (q (w 0x28243f380cf8362 0x5c4a082530376 0xff603280890666 0x19419982c7128d) (w 0x52a214c1a7128a 0x2f432885b30846 0x67405284c70c26 0x2d8c06986150252)) (q (w 0x1c6c49381011092 0x2504032866b0666 0x2960d389450112 0x10a4052800507f9) (w 0x69c4a281b10f92 0x7a40dc40a5852a 0xae45ec82530e36 0x22403280a505b6))))) (q (q (q (q (w 0xccc109826d128a 0x69c34b84d71062 0x2f60ef81a6814b 0x32f419582ab0c7d) (w 0x224440087e70cfe 0xccc1868acd03ae 0x34e0d384d71062 0x80a0a5c6510655)) (q (w 0x1c6c3c6803700e2 0x10640a587e701a2 0x91411f80d310fe 0x135c418821d0432) (w 0xde42f81a70d2e 0x1f9c038c1d7019d 0x165c2d0801700da 0x1b605281b1111a))) (q (q (w 0xccc0d382e70721 0x1c6c20c806c819f 0x168401b8803019e 0x6c444680a50b2e) (w 0x1b619981a70cd6 0x21fc56681bb01a5 0x223401b80cf00da 0x168442f85970362)) (q (w 0x7740214037814a 0x1e402e82028087 0x1c6c3c6812f013a 0x20c419980d101c6) (w 0x1760d3869709ae 0x10c02e8c990fcd 0x200c38d405d834e 0x10c02e823f03d6)))) (q (q (q (w 0xccc05280370f92 0x80a01bc1a70cd6 0xaec199812f119a 0x14ac2a485c10f1a) (w 0xaec00a88330566 0xe740d8888d0666 0x1f240d380e3006e 0x5601b8035072a)) (q (w 0x100420d80771035 0xf0c5da83c48087 0x8fc309405d800a 0x17420d84110086) (w 0x200c4a280650572 0x1f2400a82e91092 0x6c40d3866b0666 0x40449f4015806e))) (q (q (w 0x10e0d3833305d2 0x10c01a833312e1 0x69c4a28089006e 0x1b622480a880bb) (w 0x1c60d880711119 0x17403883010fcd 0xd411080150666 0x10c1ca8033002e)) (q (w 0x28143c64015806e 0x10c1ca80150636 0x5601b8333043a 0x19ac18f8607140d) (w 0x38c01a824f0492 0x19ac19980151006 0xccc4dc8037034e 0x2f200ac1a70cd6))))))) (q (q (q (q (q (q (w 0x1f2201bc2e70432 0xd6c3f3878d0632 0x107c62d404386b2 0x7ac3c68285181e) (w 0x1f2453d872b00e6 0x1c6c17289450d16 0x2d2c082803710c2 0x20c400a80431032)) (q (w 0x1760d3833309ae 0xd7c3f388551121 0xdc021881900ba 0x20c40d3866b002a) (w 0x280a00ac4d70666 0x1dfa01bc7790f56 0x135c0848333140a 0x10e08483331256))) (q (q (w 0x135c021810b0e49 0xccc3388109126a 0x245a021c6af002a 0x12145dc8513033a) (w 0x190c02184bb138e 0x19c408483330d8a 0x6740984015802a 0x1ab43f8404380ca)) (q (w 0x2e437f872080bb 0x1de199894100e3 0x2512038c33300e1 0xccc17381e1013e) (w 0x150c40187210806 0x27619987f10cd6 0xba408080371289 0x1fc404e82190e42)))) (q (q (q (w 0x131447640378666 0x1ab401b409d80d6 0x1741f78554806f 0x4140c581290066) (w 0xccc201807100ee 0x17c00285430d5e 0x1fba019c03703e6 0x176357803789da)) (q (w 0x1a84351851507ed 0x19ac35789450c7a 0x1fa038c6ad0fe2 0x194054813302b6) (w 0x8144014077833a 0xac4f489350e42 0xae00a83330246 0x1dc0158a0d0251))) (q (q (w 0x10fc3ef848f0792 0xf5c33080a9083a 0xccc07f89410892 0x1f9422687eb08e6) (w 0x1ab43f8866b002a 0x194044803300ba 0x1763578071033a 0x404390807300d9)) (q (w 0x22416d8881033a 0x2a2036c0650666 0x4a407f84490056 0xccc26287df00da) (w 0x19ac00a87eb08e6 0x19401986ad0fe2 0x17444086af033a 0x10a015c0710112))))) (q (q (q (q (w 0x1c402e802b00da 0x352015c3330d5e 0x3bc4fe801708aa 0xc9440b8cad0e3a) (w 0x19ac4a28bf305ce 0xc3411788411112 0x11c00a84d70666 0xc9410f897c8067)) (q (w 0x11cc19989450c82 0x10e110866f002a 0xf242388a230065 0x3bc09081250932) (w 0x254c19282b3005a 0x10c401862f0c86 0xccc34b866b128a 0x17c0358047002a))) (q (q (w 0x168404e403380ca 0x17625988fe8087 0x1a5427485cf0bbd 0x13ec3e840658466) (w 0x1c632381b680db 0x12443ab842f0f91 0x1fe27a877680ef 0x27e3dd809d8d5e)) (q (w 0x15ca052c1e71675 0xa6c34a40a98b2a 0x33e27d8776817b 0xb44169801f1595) (w 0x7e17a8ba916f2 0x2f204fc09f0fa1 0x1a1c5a140d18c92 0x35648e838681a7)))) (q (q (q (w 0x1f42071c6491851 0x42e3e380ff819e 0x1f4c35581990709 0x48604f87d107ce) (w 0x1dda091c18d1239 0x28c1c141218242 0x128403b40a38642 0x42c04f848d0952)) (q (w 0xe14091838280ef 0x4963258ae88247 0x2b82097c2cf1379 0x29544f7414b8b1a) (w 0x32c197879900ee 0xca43db83310eae 0x1de085809f0242 0x315c04fc233171d))) (q (q (w 0x1de3e880770217 0x23e2090c91d10f5 0x18320adc65d0b06 0xb144c988ef07ee) (w 0xde448783828317 0x69e16c8c3a831b 0x6600c801d046d 0x17200ec2a10fd9)) (q (w 0xb84667405d8cd2 0x6de0b983f48363 0x1f42032c64700c9 0x13a43bb409d813a) (w 0xd9c18a41b98caa 0x2c5466d892c83bb 0x19520efcabd0d66 0x15ec40342038816)))))) (q (q (q (q (q (w 0x194c1ed86a48427 0x5cc28d4219811a 0x1e2414f421f89b2 0xb5c14881c1062e) (w 0xf2c37982410d66 0x8342bf8ac91866 0x6c211fc5890cba 0x192c180830301c2)) (q (w 0x6c604e87bb066e 0x12942c68bf51369 0x1f340f181bb0f82 0x192c48881b1014a) (w 0x1a52052c09d0f76 0x13f43e286810caa 0x1ddc0d8c64b09d2 0x1d5a122c7d103c7))) (q (q (w 0x243c5348777032e 0xbd2127c0ff0f8e 0x1edc16687cd07ba 0x94e03b87b9048a) (w 0x94c520824f0f31 0x9143db80770f72 0x9163e8809d0f76 0x1a0434184fd0f89)) (q (w 0x1aac4c387d2849f 0x2e5c27e87c509ea 0x1ee403287cd0f32 0x2743dd819100ee) (w 0x1edc04e87bb0e2a 0x16643a642538362 0xc8c158838684db 0x81413682110122)))) (q (q (q (w 0x1f4c4de81db0626 0x93c32e87bd0d56 0x32c4f88799059a 0x3fc0d887b70f8e) (w 0x2743dd80650f9a 0x1d5c27a80770f72 0x19a45e1426d84a6 0x6644ad86ab0fa6)) (q (w 0x93c04e87bb04da 0x228c1878aa884db 0xe1c0bc895b0232 0x194c28c85e91252) (w 0x197433482130d46 0x12a44f88799049e 0x6c43db87c70196 0x1eec03287cd01fe))) (q (q (w 0x93e03b87b9013a 0x2b6409b80af00b1 0x1ba437386cb05f2 0x1f4c1b7837306c2) (w 0x9143de871f049e 0xb3404e80650f9a 0x1edc06580770f72 0x3fc3e384a90362)) (q (w 0x164460826c80b3 0xb3432e82530eae 0x1dc3dc81b10f6e 0x265c1a8405989d2) (w 0x1dda057c6850c86 0x203a02cc7d100b2 0x71c56c8c230d86 0x169464780cb137a))))) (q (q (q (q (w 0x1ef438f84e90f8a 0x1f3403b87b9059a 0x1f4427e87d100ca 0x1f1c25e8757091a) (w 0x1663bb8059096a 0x1f4407fc1b10f6d 0xc5a02cc0590eee 0x141417f41378fc2)) (q (w 0x1f4c0dc89008363 0x1e6448781968373 0x1f14179848900ae 0x1c7c27e84e913b6) (w 0x1d5c64783d9048a 0x22ac31382cd1556 0x191c3e682130eee 0x1643e487d30372))) (q (q (w 0x1dc3dc81e30f6e 0x2743dd80cf0f8e 0x164355807e80b3 0xbac66f40598fa2) (w 0xbcc64b40778d1a 0x1943e684f5093e 0x2943db87c1048a 0x1f443bb806d0f8e)) (q (w 0x1f32036c75700b2 0x1643e08065093e 0x1b406587d10eee 0x16427d87c680b3) (w 0x1ddc07f87d10eee 0x1ddc3e884f50fa2 0x1961ae88d280b3 0x1b634282331039)))) (q (q (q (w 0x1fe27a800b1295 0x205a04ec6811319 0x274441807f1872 0x1fe27484fd0e72) (w 0x1f9432583351339 0x205a03fc82f00fe 0x1e3a052cc4d1356 0x1ce460b86f912b6)) (q (w 0x18bc27e84f509d2 0x26ac40b80a50c52 0x1fc47d87e50f52 0x16403fc4fb105e) (w 0x33e50e842a814b 0x25a207fc4430579 0x23da0cbc47b02ce 0x1ab44b641b98966))) (q (q (w 0x10e20f1c52b007e 0x32ec2e28453032e 0xfc2b0854907be 0x126429586590b0e) (w 0xa3c0e286af0792 0x161c32c852b0ac2 0x161c04c89e90792 0x325449983c90932)) (q (w 0x227c27d8790807f 0xc3cb40999106 0x65e19783e70007 0x24c2100c8e30401) (w 0xafc02c42138b96 0x93e2208612848b 0x23e4474853309a9 0x338a129c20d0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x9b633083c91682 0xdcc3e187e116f9 0x298402c42958cbe 0x1f9425780368537) (w 0xdbc1a440378952 0x25410b42ab85aa 0x88e11187048563 0xaf643684f50da5)) (q (w 0xaf416cc4f11a69 0xffc20384fe857b 0x2844a3822c85b7 0x10542158c5f0116) (w 0x7b402c408b8c22 0xbfe29e839a8143 0xe5a18ac60100b1 0xc6600980090022))) (q (q (w 0x37e22b80df021d 0xaf2087c6ad1071 0x18bc1a8431b89c6 0x1a042d885bb0d2a) (w 0x211c16f874e8647 0x8aa192c89f0fd6 0xac20f6c59f03da 0x19644f1422b8886)) (q (w 0x2b641d487a48563 0x112c02c40c98192 0x7de0fb80588657 0x10c21a4c595112d) (w 0xd6e00683598baa 0x1d4a1b3c3c90561 0x248402c439189ea 0xf0e35783908753)))) (q (q (q (w 0x1d4a1e2c36d0ea5 0x1a040f240a5814a 0x79632485db0d2a 0x79423083c30149) (w 0x27e2e9809e814b 0xf0c3af89630ea5 0x29cc4dd875883cb 0x1c3c37c43dd8376)) (q (w 0x13f4274875d0d02 0x118c3a983e306da 0x295c2c4876713de 0x1a521b6c7550722) (w 0x1d6432589bb05fa 0x14ac4b385c106da 0x1dcc06983c485fb 0x1aac3b942fd85fa))) (q (q (w 0xe443af82fd100e 0x27c3b681e507ba 0x29605283c30ebe 0x25bc0fa80b305fd) (w 0x26ec0928329008a 0x2c720f2c6850db6 0xafc21042ff819a 0x13f43b2436d8bca)) (q (w 0x11ac34a43c38ea6 0xf0e1e1864b1852 0xf0e1e184e90ea5 0xf121eec2e11839) (w 0xf162bf876d013a 0x32fc1efccfd00b1 0xf161e2877087cf 0xfbe2bf81231069))))) (q (q (q (q (w 0x64591828909a9 0x2d5a08ac117022a 0x30d21fac50915da 0x223443b86690a22) (w 0x159c07780f5078e 0x188429588a1062e 0xfde10685830cba 0x15fc12980c90131)) (q (w 0x32610688e901e6 0x1acc35f80191589 0x10aa129c6f30dee 0x2abc04886130826) (w 0xf6443e80c90b46 0xa8414482530796 0x14cc298889f07ea 0x159c01d80f501e6))) (q (q (w 0x23a4672815b0afe 0x8bc32e8c33115a 0x326257820d0b06 0xc941f782ef0681) (w 0xc341fb894f103a 0x15fc106815b045e 0x220a192c3c50192 0xc9400d8c0900ba)) (q (w 0x3bc07a83c7111a 0x22b4474857f0ace 0x8342c1865d061a 0x21b202ec3c50192) (w 0xed426f898509d6 0x13b432688670b36 0x23c431980ba8193 0x182c27884e10c26)))) (q (q (q (w 0x191c2e9859b0886 0x27c02e40bb8466 0xa8443d8794813f 0x14cc619856707ea) (w 0x221c00d883902b6 0x197404f88530e96 0x27e2c1820d078a 0xeec65b885714d5)) (q (w 0x18dc54f88dd02a2 0x20e4243805918ae 0x3bc43e85130a1a 0x22b44748b6b06d2) (w 0x8342c18c3f1042 0xf142c281bb00ba 0x229c259845710a6 0x22441ec83d50462))) (q (q (w 0x13b402e809f0192 0x21c372409f813e 0x160c07a88e8810f 0x47c04340c9841a) (w 0xa24079803b022a 0x191c2438890822b 0x1f742ac84c90c5a 0x4545f3839d153e)) (q (w 0x161443e81bb18ae 0x94c1e583d900a6 0x14cc1e383f50512 0xec07780f30a52) (w 0x33940ad8567115a 0x160c32e8c3311d2 0x27c257805d041a 0x214a02ec3c50192)))))) (q (q (q (q (q (w 0x2fda04fc7db117e 0xa5c10c40c9899a 0xe141c1819b0312 0x2e8208ac67f066e) (w 0x30a434a8a4f0d6a 0xd8c40e82df0c96 0x17433f8115106a 0x47e2c188ad0afe)) (q (w 0xd440d780310e21 0xb7c488893d17f2 0x20d440e806d066e 0x47c4508c09187e) (w 0x15fc02e830d0c96 0xe1a018c583115a 0x64405a806d95ca 0x30fc41a881d0f22))) (q (q (w 0x8bc18688a11812 0x160c456820d00ba 0x2d62bf80310fd6 0x1014164824f1741) (w 0x194c462886f0be2 0x168c026888d0cd2 0x47e33f822f10c6 0x2e841f583b319e1)) (q (w 0x17c447f844700ce 0x194c25e88c510de 0x290a033c67f0cd2 0x5460cd818907b6) (w 0xa8415f8a550469 0x47c0338151070e 0x339402e820d0b06 0xf1c47480ef0076)))) (q (q (q (w 0x160c32e820d0ace 0x2d42bf80310fd6 0x2440ef86c880cf 0x33f432484791106) (w 0xd9465f881d00b2 0x2d4033883506c6 0x197467280310fd6 0x23a40b2803b0afe)) (q (w 0x18842c188ad041a 0x15fc44f815b0a66 0x19e11986d88063 0x15fc42380310fde) (w 0x221466187348123 0x24419b89111246 0x15fc423803100ba 0x20e44ab89a88123))) (q (q (w 0x2d62bf88470122 0x236c414411f8062 0x221c507855482a3 0x252443380f70b36) (w 0x1b541db804d18ae 0x69c00c81bb0d66 0x47c46188e505ea 0x1974672805d0226)) (q (w 0x8342c188e90076 0x14cc30f86210a52 0x1e5208fc03102b6 0x20e415f83870322) (w 0x21a0c4c05900ba 0x69e11a87890512 0x69c0dd89490311 0x83447481650076))))) (q (q (q (q (w 0x6260188583115a 0x1dc32684b701bd 0x11a43eb87e50ef2 0x1f9c390894917a6) (w 0xc40ad861f00ba 0x7240dd811f04e6 0x23a405680ab0312 0x28ea03bc20d0b06)) (q (w 0xb844918309066e 0x252410d40df8c9e 0x1a4c18082df066e 0x2c920d3c64f01c2) (w 0x1f9c23487e5096e 0x56c30f805d034e 0x6ec08f82730062 0x1cd208fc1890392))) (q (q (w 0x47c03b80df1292 0x23a402e80ab015a 0x6ec2c1820d0062 0x339402e811316b6) (w 0x160c474803b0cba 0x56c2998621041a 0x20e203bc1890396 0x1dc026809102a2)) (q (w 0x197467281bb0392 0x56c29488e90076 0x160c10681890062 0x1bbc4d580b4809b) (w 0xc447481650076 0x8d414487890312 0x160c456820d009a 0x2282018c6af0d56)))) (q (q (q (w 0x121c334804d8afe 0x15a03bc457078e 0x159a00cc1d10032 0x8342c1865d00ee) (w 0x1de3558031091a 0x3bc106858311d1 0x15fc441407780ee 0x1de01884a100ee)) (q (w 0x2464448ca1110d 0x3da056c64d1109 0x229c26189190192 0x2b422b875110ce) (w 0xb3418b80ef0122 0x123402e820d0cba 0x1aac01884ab0942 0x23ec3f2409180ee))) (q (q (w 0x22145568866815b 0x2c1c4b040b581ca 0x1d4405a87ef0fbe 0x24442380ad08ae) (w 0x123402e80770a86 0x1de01884ab0942 0x2f42e088c91119 0x22ac32486951a2a)) (q (w 0x1dc43f885f1122 0x128425584970d56 0x13d43c640318062 0x13d43c840778062) (w 0x164c2b340918062 0x8342c1865d0176 0xf242b340b58062 0x24427a80b48177))))))) (q (q (q (q (q (q (w 0x1de03b80310afe 0x2461a9862f0959 0x1314221859b1465 0x124422680bb10ce) (w 0x15fc44f8b11110e 0x2ec43384c50886 0x160c32e80771122 0xf5c018805d041a)) (q (w 0x110c2cd861280ef 0x2ee018855e816b 0x4ca05eca3900b1 0xe1a064c1310162) (w 0x247402e8031033e 0x37e03b80310a26 0x110c1ea8a3f0905 0x83432e80df042e))) (q (q (w 0x67c16680770976 0x1dfa06fc05d0062 0x37c072c83909ea 0x34ac43b40df8062) (w 0x37c356812d139e 0x19a06fc03100ee 0x37c3f587ef108e 0x17405d80678afe)) (q (w 0xc2c1b189508177 0x52206fc0bb05aa 0x30a404e84d309ea 0x25344858bc7136e) (w 0xc432782df114e 0x13406f882300ce 0x1a146058872809b 0x1ab440688390c96)))) (q (q (q (w 0xc405d80df009a 0x12ec5b5404d80ce 0x1dc026851100ba 0x3d43c640318062) (w 0xa9c088404d8ea6 0xe00188a680bb 0x19e1c783930ac9 0x16201bc0370eb1)) (q (w 0x644f8407784f6 0xb3402389a3041a 0x2ee0b481868033 0x37e14782911495) (w 0x23ca088c26100b1 0xcd45fc411f8c82 0x30e0618a0a825b 0xa8c35b81530d75))) (q (q (w 0x29e40e58475054e 0x14c2c2887d0a12 0x5a41ba4149841a 0x15941e587370d36) (w 0x1bcc00d862105aa 0x2020a8c2910dda 0xc5c07984d5054e 0x72c359829102a2)) (q (w 0x54e0de820d1866 0xc442b280f50795 0x1acc3798153185e 0x83461981cb037a) (w 0xc5c16b815082a7 0x2cb4025829f08ea 0x5240a982370f12 0x160c61980310952))))) (q (q (q (q (w 0x2afa0a4c65d041a 0x7a402c4151809e 0x56e15d805882a7 0x1620b2c2b900b1) (w 0x7d402c416983f2 0x6260f58058830f 0x1620d3c5db00b1 0x173402c41af8bba)) (q (w 0x72e1428058837b 0x1620f4c27d00b1 0x1ec02c41eb8bc6 0x7d6140805880f7) (w 0x1620fcc27f00b1 0x234402c42198506 0x8c6139826e8437 0x16203ec27300f9))) (q (q (w 0x99402c424f856e 0x1e603c805884a7 0x162130c2730bcd 0xab402c426584ce) (w 0x9be157805884cf 0x162131c26300b1 0x1d402c407380e6 0x9ee46b805880eb)) (q (w 0x16213eca7b00b1 0x9cc50c427f91c6 0xa0e50b80588503 0x162142ca8500b1) (w 0x237402c42899276 0xa461398b4e851f 0x162151cb6f00b1 0x2da402c42ad8db6)))) (q (q (q (w 0xade4e98058855f 0x16215cc87100b1 0x9cc63142bb9856 0xb5e62a8058857f) (w 0x18ea185c8d500b1 0x178402c431184e6 0xd966008058864b 0x1621bac52700b1)) (q (w 0x304c02c438f89f2 0x94613982508727 0x7fa160c2c100b1 0x1e4c02c41ff84e6) (w 0xeee46f80588767 0x1621e2c89d00b1 0x2ff402c43cb8ed2 0xfae440805887b7))) (q (q (w 0x1621f7cadf00b1 0x9cc00743f58df6 0x74e0e98058801f 0x1621fbc45900b1) (w 0x9cc5e943fd921a 0xffe210805884e7 0x162201c7e900b1 0x22dc02c42018402)) (q (w 0x7b60f680588823 0x1620f2c1e500b1 0x1a041ed405986da 0x242ae871686db) (w 0x80c5af43db8022 0x10662ce8c148407 0x221a1edc01307b5 0x3aa20dc7710036)))))) (q (q (q (q (q (w 0x24f45fc80eb83fe 0x107622084fe83ff 0xf02210c7410709 0x3e40ee4423923a) (w 0x7761668b2081f3 0x552214c11103d1 0x8fe2c4823f041a 0xaa414f8b7d0dc5)) (q (w 0x1e2411a80390096 0x19740338b2d046e 0xa8a01cc583041a 0x1a52033c7a7066a) (w 0xa7e0d3864b0dc2 0xffa033c05900cd 0x19c3cf84dd02b6 0x1a0434188ab0c7a))) (q (q (w 0x69c32586950e8e 0xa8e663877e80cf 0xe643fe83f714cd 0x205400980090022) (w 0x18c408982a300b2 0x1d1c34086831156 0x69c3258695053e 0x9e405e406780ce)) (q (w 0x1641e183370a0e 0x192c34a86810d06 0xa8c033829f034e 0x192c34a86810e8e) (w 0xa1c0434067834e 0x2f621b814b19a6 0xe0a13cc1bf09a9 0xcc41c2819b04ce)))) (q (q (q (w 0xd84078800084cf 0x32c53481db0232 0xe1c1fc81790ef2 0x12a41bc87810e32) (w 0x11943bd89830ea6 0x1c1a000c24f0efa 0x1de20edc5c707f6 0xa1e0dd81d11376)) (q (w 0x26ec09284d701d5 0x3ac61b877881d7 0xa7e3c88287045e 0x99c3bc812f05f9) (w 0x1dec143829f00ce 0x1df43c88461187e 0x1334369412f845e 0xa7c069869900b2))) (q (q (w 0x4542af40598efa 0x301c07a80190ef2 0xc5c329878d009a 0x83401882d50bd2) (w 0x1e5c45580590ef6 0x15ec32c8461025e 0x632026c77d0f22 0xcec24987791872)) (q (w 0x7a202cc7750efa 0x4d40dd834b04aa 0xb543b789bd1872 0x232c3bc40d38cf2) (w 0x83c22780d3022b 0x1e5c33c894f0c4a 0xb1429587810e32 0x196458482d50eea))))) (q (q (q (q (w 0x12a43bd8c230efa 0x1e4402680590ea6 0x1e142ff886e81a7 0x276c1d0878d0796) (w 0x1de40658c3908da 0x1df4069867f081a 0x1d4c2548775058a 0x166026879100b2)) (q (w 0x1640d38c390229 0x1e443ba82c50efa 0x1343ba8c8b009a 0x172c52786d2809b) (w 0x192c16f84ad1852 0x1dea02cc04d0d0a 0xa840b889a111b2 0xc8c60b860f011e))) (q (q (w 0x140436984431056 0x1a1404886270eea 0x1704256862f149e 0x135c3bd40d392ce) (w 0x27bc06587530032 0x1e1406984f10942 0x11843ba8761159a 0x1de402687910af6)) (q (w 0x75c00040d380b2 0x1d4c0ee89bd038e 0x1de4069898308ca 0x1e44026834700b2) (w 0x150c58084ac8003 0x2026c0010c8e 0xa741254059917e 0x2c042ce82c50316)))) (q (q (q (w 0x269c0dd87750676 0x150c23086f505ea 0x42c1ae82cf0c8e 0x1de4026877d0002) (w 0x135c37a400180b2 0x1361ae82cf08c2 0x11a2000c0010f29 0x288c0b3853312e6)) (q (w 0x164c159878304da 0x19643c087190f0a 0x1e543cb866b0e8e 0x1dec00a844d0922) (w 0x43bf801b0ea6 0x5423983d70086 0x1ab43bd801b0ea6 0x262a02cc0010efe))) (q (q (w 0x143c15e40d38cd6 0x19ac2fe86a3022b 0x1045078444825f 0x1244226812f011e) (w 0x131443b878d07ae 0x1e5c069801b0ea6 0x1dfc3ca87470d5a 0x25cc17b40418002)) (q (w 0x288c0b386210a66 0x11342c9878304da 0xf5425281810f1a 0x1dd42c180410f0a) (w 0x19643c0871900b2 0x1e543a3801b0ea6 0x1ab43cb877b0cd6 0xbd202cc0010efe)))))))) (q (q (q (q (q (q (w 0x162069c1bf05a2 0x166000877f0d5e 0x4be00086af0efd 0x1e342268ce9111d) (w 0x1e141ea84a50302 0x1643bc812f0082 0x1e5400d87530ef6 0x43bf86ad0f2e)) (q (w 0x13842e582bc8083 0x1663ca864b0d2a 0x28a451583250ec1 0x273c3be80590ef2) (w 0x1dfc02087470eea 0xaf2097c7950002 0x191c0dd84e10832 0x1e54020812f1452))) (q (q (w 0x5c60d38794826b 0x109424881e30f09 0x1b4c041815b0f1a 0x19640b884e109e2) (w 0x4bc3ca86ad0f2e 0x4d43c888e10af6 0x43bf8041059a 0x40da877e8083)) (q (w 0x1e5402087790c96 0x176427086d28083 0x10602087950b96 0x102041c3390c69) (w 0x106000877f0d5e 0x1e4431381cd07bd 0x8d40dd89490d42 0x1d1c1b4837b0f2e)))) (q (q (q (w 0x8342c180410f2a 0x43bf89cf0efa 0x162097c0310bd2 0x4bc52987790d5e) (w 0x1dfc3ba87950e8e 0xcac38940598002 0xb7419683f51226 0x1dfc52884a70c96)) (q (w 0x5f41968044825f 0x2652022c75307be 0x23641a980890202 0x189c356879708f2) (w 0x1dec09782e5008a 0x1d1c00d875300b2 0x104000877f0f2a 0xe84179846c808b))) (q (q (w 0x17fc3c284a5159a 0x5f40d3815b08f2 0x11404187790082 0x191c3c88753068e) (w 0x1dfc00d86ad0f2e 0x5f41ef87950002 0x6c3a983470106 0x104000877f0f2a)) (q (w 0xfbc6704059808a 0x54c3258339197a 0x11402c8a51094e 0x6c3a987950082) (w 0x3462000c0010efe 0x16bc34a8c29099a 0x1d1c35687970083 0x19fc02040458002))))) (q (q (q (q (w 0x2dc12140598002 0x8cc4dd8ae90c8a 0x2c42de40838a6a 0x2ba40338a6701d6) (w 0x4230808305ba 0x226022877f09ae 0x69c1ff8cf90d29 0x1de2058c36d048a)) (q (w 0x2c43be8089009a 0x6a2026c0450efe 0x2d8443c825715ce 0x253c155825911ca) (w 0x43c0871906ba 0x1dd2044c2d506de 0x30943f040b787f2 0x12a458480f102a2))) (q (q (w 0x67a075c1cd0b12 0x2b1c3c2412f8d56 0x4c405f848d097a 0xa8411d80490252) (w 0x1d4c19b812f0716 0x2dc2c481cd01d6 0x1e042f6894f01de 0x1e44010878d0cae)) (q (w 0x1dec04487790e62 0x1643cb80b1009a 0x4022877f0efa 0x1ae40b18b58808b) (w 0x17b456d852d04ba 0x1c6433c83e30042 0x26f46478c390f02 0xb3c17c8463018a)))) (q (q (q (w 0x11c4d981d10b12 0x44038796809b 0x22633d882680b3 0x16402682670ef5) (w 0x7444de87531872 0x1aac270404d859e 0xffc40f86d30f2e 0x1dd412781a708b6)) (q (w 0x18a40008c39009a 0x192c3bc86470f22 0x922026c77d008a 0xccc4a2803302ca) (w 0x8141a140338442 0xcc3bd83630626 0x30e44bb87750376 0x1ab43a9879713c2))) (q (q (w 0xb3c026877f0036 0x191c3bc8791008e 0x114315862f0c96 0x31d2019c77d0002) (w 0x4b419a8b750166 0x1163ba8685068e 0x4641b080f10429 0xe1c3c8817903ae)) (q (w 0xbe40dd8949058a 0x1d4c37a84a90196 0xd1c23087810e32 0xcc0228779059a) (w 0x1dfc4c187750efe 0x207c3cb40458eea 0xcc34280010d5a 0x102022c045009b)))))) (q (q (q (q (q (w 0x432380330d0a 0x11842ad40418f22 0x843c681ad0c8e 0x8bc18680010f2e) (w 0x1063c88041008a 0x1e3202cc1b1101d 0x199c33687970042 0x165445887848163)) (q (w 0x140c23b83c71116 0x113401087970b5e 0x197401986850922 0x207a010c0010082) (w 0x2ce00080330d0a 0x19dc46385c5101d 0x2ec285869d0c36 0x1b5c1b080fd1666))) (q (q (w 0x1adc35c86e90e16 0x292c39d82070416 0x1b5c04b86cc816f 0xc3c07e8c3d046a) (w 0x240c048409783a2 0x1ca425e85c10902 0x24c3c2827707a2 0xa9c12f816100a2)) (q (w 0x1b7c37483611666 0x27ec14a82070d6e 0x2dc1b88373012e 0x74406580c50ea6) (w 0xb3452089f1191e 0x1a141a387810e32 0x2bc02285890cba 0x1ab4010878d0066)))) (q (q (q (w 0x2c402080b30f2e 0x14a455d40218002 0x192c47e869507be 0x2c405780210ef2) (w 0x402280410b12 0x7fa010c0330d0a 0x10619481e5028e 0xcc00d81470ea5)) (q (w 0x102022c0210ef6 0x1184022877f06aa 0x843bd866f0066 0x248c42a40418002) (w 0x1dfc00d8753065a 0xcc32580410106 0x4010877b0cde 0x32c3b089ee8083))) (q (q (w 0x265c3a980710952 0x1dfc1aa826b09ae 0xb940208779009a 0x1a14010877b0cde) (w 0x4ca000c0010066 0x1e52010c0e100be 0x93c0f640018002 0x10622b85468067)) (q (w 0x1e2a022c2e11949 0x1363ca80010dc2 0x13434a85cb18c1 0x1e54000878b0c92) (w 0x19a026c3af0003 0x2028c64b07be 0x3a400040678332 0x20e27a800080e3))))) (q (q (q (q (w 0x2048c64f07b9 0x25e19f80938326 0x2057c4ef0001 0x13ec000407f80fe) (w 0x2ce1af807e8163 0xc1a05bc9a50005 0x205dc64f13be 0xf2459540dd81ba)) (q (w 0x1d0c355800281c3 0xa074c63d0c6e 0x11c57c40eb8d5a 0x64c0c180e881fb) (w 0x62403b40e9831e 0x250c03bc20107d6 0x574269834d05be 0x4b603c80db01d2))) (q (q (w 0x18f43178a6d0d29 0xd3c2db8694825f 0x18f4317812f036e 0x13d427484fd0012) (w 0x3c001412f9072 0x4bc31b800f8d56 0x2c0014131825a 0x250c011812a8017)) (q (w 0x1eca011c0db02ea 0x352095c7ef16e2 0x4bc09885230046 0x302c004402381d2) (w 0x18f431784e909fa 0x4c60758022825f 0x18dc35788510229 0x1a8a011c1310046)))) (q (w 0x8c075863d0c6e 0x3a43d080d481d7 0x20e4175812d0502 0x16344cf40d581d6) (w 0x13141e988670aee 0x45631b86410976 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,156),(1,2080894),(3,70126146961678702662951015),(4,128657491853445),(5,106115422724222),(6,15638241382),(7,1107991623755374637),(8,128657491853459),(9,128657491853475),(10,100616656592982),(12,257522661737780766182893494296),(13,5704785945),(14,40878588658329509370252511807982084132),(15,257522056647681663110960414726),(16,65288783476253552574406789),(17,8228090128421606334597),(18,604184865318240770800217137285),(19,62870636617056572025176197),(20,1026937276964839561),(21,6752319071829623316532),(22,7379521881134630494280),(24,60480052191273),(25,8449514115398290841644),(26,108312969625746),(27,98966247776308),(28,2251602503416454389421705592602649),(31,31133566489232894897692717),(32,968391031363125350),(33,905332388095271008),(34,75566940623002805772656803),(35,974901),(38,106115154485344),(40,16980025388),(42,5354813653491273922465216791248900),(43,141574580498257781551788840026116446011396),(44,9683585817366372338850920081747791491992215666692),(45,62870636594534725597626501),(46,2555858464787174035735602555764742),(50,32439150157844),(51,12953329760),(52,70125113921492577663877265),(54,7121163845569622622244),(55,900803498022609028),(56,14295670933),(57,79724056453164),(58,86321394720812),(59,65893098762562632927977516),(60,86321126219820),(61,112710479093804),(62,918813498284212269),(63,139093858582573),(64,1159728594007875671700569129997916985918373894),(65,2072672),(66,968391031362732128),(67,19344621101943064459608070),(68,4353913542086423437362),(69,4827787950300406179649483396931681),(71,11678236816),(72,125906229420180),(73,10805780576),(74,95668317397088),(75,7416419872881677336672),(76,15301640276),(78,16980467941),(79,15368478772),(80,125905424130092),(81,9076667380160534036647),(82,139100503080984),(84,1017931726775959654),(86,14227767348),(87,1744992),(88,2072789),(89,1139456889307177005),(90,1062975419631140960),(91,1126020311822418016),(92,8560320675132556468377),(93,69217792390006044389163048),(94,16118532504828590916540500399706284038),(96,454892702174224403),(97,3247009793179455217672),(100,7969822190145161552008),(103,71939794175223253010284641),(104,139104999874604),(105,32988905938979),(106,76171145021660418318475397),(108,1031423831812808851),(110,12147957909),(111,61026586763311),(112,292185285143085369019766980630),(113,139104999874765),(114,12885688384),(116,98417096499353),(117,6899888514222603149377),(123,1062975421309165769),(124,4353823450300854714399),(125,1338772741642229448518014897012740),(126,12215287927),(127,954878033189175392),(129,9076770979995400216723),(131,8191327264457341788313),(133,16980418604),(134,1134996177076560021),(135,16913006719),(136,102816082649132),(138,343044174790906689120843790755703004930084),(143,8375637053915691892838),(144,106113476567136),(145,12953518176),(146,1139516820879220884),(147,70124191552762045392953493),(149,76168968220250088669552648),(150,6899888514222603149356),(151,139100234686597),(155,19607451713049867542484281890147794948),(161,1126002722857967760),(162,120409073991839),(164,255041340201673087950111580166),(165,328785315336847385),(166,122608030015634),(170,3837377653436489867269),(173,11879653420),(176,3837377660034230853640),(180,125905155432492),(181,106115422920873),(182,572004985391734809),(189,463924643527991334),(191,3579064689608527888401),(195,99516876365868),(203,1139516820879122558),(205,106114550341785),(206,88520954880096),(208,106114550341728),(209,8338770590665645785251),(211,16980484140),(213,3726467505962992566307),(215,15906480172),(217,75566940623001156505100451),(220,9076798001594171441248),(222,15906725932),(229,1062946280089681964),(231,247727119315181573),(233,8707732487688676220972),(237,4021867639112307589164),(238,12214247475),(239,973047470382584178258712215558),(241,2393581855892634962867146916962369),(244,1062946280492531756),(245,130307497500716),(250,1062946280492335148),(251,125906229436460),(252,8707655929794820931628),(254,9076667379610643980390),(257,9335119971519593709612),(264,255035597656455968619560566788),(265,1139541012483833908),(267,999917878492004448),(268,1062942981554798636),(269,71335257271255916770066476),(271,122609909063777),(272,100616656707686),(273,1031425482019905638),(274,8412683688093162455136),(275,819752450236145826),(276,783718705347706983),(277,8191327256759149731936),(278,819750800901554279),(280,1053937981793255469),(281,16980599013),(287,2089338279058619450611052665053190),(288,7971279148033941493983188487290884),(290,12953460780),(291,8781713130314444120229),(295,106114751733804),(296,8412580081103282741285),(297,102815814148140),(301,36876296268389996135145517),(304,9298226494919463764013),(305,129204361715756),(306,129205167022124),(307,106115154255916),(309,137451504328874),(311,11879702572),(313,1135006066237988909),(316,10967246628989305117305263696784785412),(317,1126002723462176812),(318,129205167120428),(319,11879563308),(320,131403116462125),(321,6899875010021461950508),(322,112711754399788),(324,106114751643692),(326,130857253314761),(327,12953321516),(328,128654337433645),(331,131403519107230),(332,100067035119783),(333,1044961020786016300),(337,139103925960768),(342,137451504164908),(343,15906586668),(344,60480052568134),(345,7379521881134630510695),(347,1031423832416747564),(348,1031427131152957484),(349,102815277228076),(350,15705260128),(351,1135012663307706413),(352,1031438675689676844),(363,8043699253276222578732),(364,1679456),(365,9298113865340857385057),(383,31435797948646747881676805),(384,101167217803412),(389,1031414485225668652),(392,1135006066506440749),(394,1044961022799421484),(396,128657491853511),(397,15704760416),(398,4949363559935925648426429181608004),(418,9334917227613417316373),(420,1071980970558169190),(423,12550750362),(426,869297544702009446),(428,9003083092240293970125),(429,9003083090590825029734),(434,1058448728715903020),(435,495452590638293065),(437,14610105065593773359110),(442,125907236102188),(443,12913288357932669026327),(446,140203705983159),(454,207996898847158477818741964804),(455,959369535504408620),(456,139098422247448),(457,6899870506421901688876),(458,108312768168068),(459,109412279795844),(461,124805442584708),(468,139105000128556),(470,11953868503918762827780),(473,7121262966550853517356),(475,688330328327437770552456183826),(477,1071986465028489260),(480,869295894964674656),(482,125906228920364),(485,16980566060),(486,179227241021511),(487,179227241136199),(488,118210990497894),(489,14362935495),(490,13423403111),(491,14362927207),(493,1053962173263577153),(499,76473560943942133564719145),(505,7969898771131109802080),(508,12953493673),(510,1071986467646193708),(511,8707917157816138596396),(513,70124486732194070666453036),(514,139104127500388),(515,120407396073604),(516,129203489095812),(520,12953518124),(522,130857454641328),(524,1099007517063979172),(525,138552693424193),(526,9298140914430640267361),(528,12953518233),(529,869295893756715104),(530,1062960024790573152),(531,12913288357932669026334),(532,8707705472689995284524),(533,941364485729419361),(534,9334917291942633218112),(542,14027432032),(545,14027399264),(548,14026940512),(559,74658069272249867607261336),(561,3837377677628765667349),(567,950371684984594581),(574,67401968339036117913903126),(586,130307497607301),(589,3800421132487614578713),(600,116561655046169),(604,119311441666144),(605,119311441272928),(607,119311307448416),(610,119310501748832),(618,163424709612943488351884935172),(619,12953510041),(621,1139539363216654420),(623,14698586208),(625,14698127456),(629,14295867488),(631,14295474272),(633,139104127287360),(634,16979828832),(639,1135026967093543009),(647,140202699612256),(648,140202699579488),(650,140202699120736),(654,139104597008493),(655,14227767361),(656,1004356049123803168),(657,14967054432),(658,14027071584),(663,106115221364832),(666,15369789542),(669,15772442726),(670,15235047526),(671,19607451722954899014019324377672318980),(672,1017922379719188582),(678,1071971074013790377),(682,1062977070777794724),(692,160627900459416695916788569122126245863430),(693,382836208453320729),(694,9076870068534930620518),(695,9076870068534930358374),(696,1071984267951915110),(698,1071965574308085862),(699,9076870065234516426854),(702,486445391383535689),(706,3800358072196287201305),(709,30528956009983187666411556),(711,17114718310),(712,1071986469257158752),(714,15638012006),(715,15637749862),(721,1049464070926041191),(744,9335119974268372779052),(757,1648386740300103726),(759,16040943718),(761,75564763641462789311365272),(762,100067035111527),(763,16040452198),(765,140203773485158),(767,1062960024790573201),(780,797228950245154852),(782,2211032737889233837254991509766148),(813,106114684625049),(819,17114783846),(822,16577650790),(823,16577388646),(850,17114710238),(851,3800322043399536713764),(856,14351864145614343290884),(857,14499438098204019703812),(858,130307900006578),(859,14647012050793696116740),(862,15089733908562725355524),(867,1044961021390299300),(871,3187055),(872,17281708413190526589696146536373886992),(885,75566940622974765004636292),(892,5132068670775950945046989255082081),(900,756693807639068712),(902,139105000063157),(904,1026909785281298532),(912,810737003167514676),(914,864780198695960640),(919,819744202422255670),(922,138549337931908),(924,1053962173800874068),(927,12953395360),(932,10536878164),(949,125909316288644),(951,454892702778204165),(961,463922444504809545),(976,102815747006621),(979,1053962173263708200),(982,819752450236145829),(984,1058473471150522470),(991,842268799239692432),(997,9002880402215488741524),(999,109962437927015),(1008,163424709428498568361369796612),(1009,1053962173263806516),(1017,819744746271850540),(1019,819722210310119483),(1020,16577421466),(1021,163424709797464981081071755273),(1023,524941587430864157750495707177),(1025,9076626847212990832787),(1031,262470491963644302907209203716),(1045,12953198688),(1046,382835108404863001),(1055,1099008066819752038),(1057,14698373267),(1059,16442490932),(1061,14647012061241271173124),(1063,120409074098333),(1074,1108014716520022118),(1077,3726638666389339316244),(1078,138554170360012),(1082,1139541013557887076),(1084,46733271146515),(1101,31133566426180300218638372),(1106,609121814252091692985545334792),(1108,8412670144302153113621),(1109,16980598910),(1111,7933045818130055766118),(1113,6087889455221636931609),(1116,999917875270656096),(1117,94019519832167),(1118,6789226070776260657254),(1119,16980418741),(1121,32989040254996),(1123,3984965149814423920681),(1124,486445391383207977),(1132,75566940366272335426273383),(1138,270245118056177705),(1146,35893375125102029574022451082675167268),(1149,14228562004),(1154,1071984268623225001),(1155,16443154516),(1156,9298185936130510692405),(1160,1098984424098439315),(1162,1139511872942653588),(1165,3984951630217771065385),(1166,12953460894),(1167,47834460618772),(1169,125906430894243),(1172,106114751733918),(1174,30240126828564),(1175,70125667436400930001584260),(1177,56631627382820),(1180,3800452665933491224649),(1184,11879653534),(1185,6899798442230055862412),(1187,8560118009301034098824),(1190,16845856894),(1191,69822948237350),(1194,270245117116358661),(1196,106115221495968),(1198,1062977070777671843),(1199,1130503024219029652),(1202,534855083523274103454310801556),(1203,59380540940324),(1210,7416419872882348507272),(1212,95668317429913),(1216,828762947891486873),(1217,12953395353),(1218,1099007517265797316),(1223,106115020169312),(1228,137451504328858),(1229,382838957232390169),(1231,3837386668332997222436),(1232,3800484172986323378212),(1237,32439150157865),(1238,73753035317191153861173381),(1239,119859250946199),(1241,531457195314110505),(1246,382835108740366361),(1248,9076622340864785719446),(1249,292763115857453076),(1253,48384350789700),(1255,463906499706937385),(1258,1031430429688086697),(1261,5839167508),(1263,1031423831544315944),(1270,396363500479750164),(1271,396363500009848852),(1272,454893802491289620),(1275,129205167120538),(1276,31435650374687562276347921),(1277,30240126844950),(1278,35738087759892),(1279,1098981125563646100),(1280,869294245227561108),(1288,4353868500592994476102),(1289,38387195193896963911598121),(1297,4353827965997123420182),(1298,106114214789273),(1300,32989040255012),(1301,270246217769132073),(1302,3726571092053426774041),(1304,1026913077574344741),(1306,1044953874564718790),(1315,12953452577),(1318,14362787959),(1324,7969822190145161560087),(1335,46732801245209),(1336,15973589168),(1343,8191327264457341984921),(1349,31435797935126603150729241),(1352,486445941139071012),(1354,382838957232504857),(1360,4353823444802960932889),(1368,1107991623487627430),(1370,1098979476296147091),(1371,1135006623913361540),(1378,3579064689608527872017),(1382,463926292661215268),(1388,50033685340180),(1396,1098984424232886420),(1400,1098984424232886436),(1401,486445941138989091),(1402,3984965149811403989012),(1405,382838957635182617),(1406,12953321521),(1407,1139548708125704244),(1412,531457195313979417),(1414,3837170491702391414819),(1415,106115154485408),(1416,8449581680390435315910),(1418,118780208786929396962467846),(1420,1031430429822328876),(1421,50033685340228),(1424,1490998),(1433,481942341511651369),(1438,3984965149813753159748),(1442,140203504656567),(1454,1031430429688012948),(1456,382838957232463877),(1457,7969817698090406273160),(1458,139104597410027),(1459,604186074354943536047022768328),(1462,4353854988144777797702),(1466,1139516820744904867),(1469,1031449121452834983),(1472,463901001746030614),(1485,7342335617775384059989),(1487,1031430429688012966),(1488,1053967671761666148),(1494,65288746528717261757423752),(1496,9076667379610442473622),(1499,16845996219),(1508,1026920231715643492),(1512,982944340424173133789904551940),(1518,9076626847213796319401),(1522,140204243271867),(1523,31435650374687562141933576),(1524,9076640358562769789097),(1529,1107988325019869350),(1531,15906676954),(1533,3800421132487614603289),(1535,4161200135),(1553,48384216080403),(1554,31435797948646747076239365),(1555,396363501956145177),(1556,139105000128717),(1561,531454995149824019),(1564,55529297059885),(1567,572013781484757033),(1568,1794261),(1570,1098978926540333209),(1577,16913350740),(1579,15906676780),(1581,1053962173935091798),(1584,1917141),(1591,1135012671696379957),(1605,12953510057),(1607,454910295165779973),(1608,1053962173263970376),(1609,16913006689),(1611,454916894383218724),(1620,454896551404675117),(1625,140200283185299),(1628,1062977069368483985),(1636,1783460640904921132),(1640,138550613131413),(1641,328789163828871193),(1643,116561655931021),(1669,31435797948640151952490501),(1670,1135006622973837356),(1672,3837386660635610472456),(1674,16980418761),(1675,1130537662258159803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc43280ef1701 0x1efc047834d0c12 0x202417582270c6e 0x1ecc16f87ef05ca) (w 0x85c05383850676 0xad407483870046 0x1fbc3d981c9022a 0x89c15080d51012)) (q (w 0x20e41c383850676 0x3a416f812d01d6 0x100427f82e505d6 0x8c43d040a78816) (w 0x29c0968121056a 0x1aac17580e9070e 0x18dc01186a30006 0xb7c172833d0c7a))) (q (q (w 0x3a441c83850676 0x3c41c402381d6 0x4b4075802309de 0x21d2007c12f0c6e) (w 0x1c9434a835f1952 0x18f431787351306 0xb943978409080e 0xbb4175800f0e42)) (q (w 0xea439a402385be 0xbac007863d0c5e 0x2a011c02305da 0xf9c39a400b8d56) (w 0xb7c31782cb0e42 0x2c39280230e12 0x2e176800f05d6 0x2c20484070579)))) (q (q (q (w 0x2e17582ed001e 0xc6c4848b451011 0xc514800109ea 0xdf4410400f8d5a) (w 0x28a417a8809059e 0x724000831b0be2 0xd7c35680030f66 0x29e28f882e8047)) (q (w 0xf6c3d383970085 0x2600980090022 0x109206ac4fd0001 0x73456640e9858a) (w 0x25425d896481d7 0x4860ec861c822b 0x16fa096c5f70c19 0x106c41c412f84c6))) (q (q (w 0x4d60c880008263 0x20a3c08310cd 0x311400041518636 0x58e274800082a7) (w 0x20b2c4e30001 0x213c0004171956a 0x5de14c85be82eb 0x96a0bec4471971)) (q (w 0xcdc21041818b86 0x62e31e895e8313 0x2802067c0cf0c15 0x1abc041418d83de) (w 0xa0c8c89f031f 0x32c03f419397ca 0x666288800280ff 0x2c444c284eb0631))))) (q (q (q (q (w 0x12fc1da84430b36 0xd420cfc64d09be 0x163c00141a98222 0x39e0738000835b) (w 0x16a0d8c5f503f1 0x23c13f8141083a 0x25e403c894302ba 0x253465981a90e6a)) (q (w 0xaec086800b0006 0x6c3b880010d5a 0x27ec393405b8a3e 0xbd201dc03b007a) (w 0xf65b0887917a2 0xca416e80a31561 0x139c17780768147 0xaec1c7873500f2))) (q (q (w 0x118462982650002 0xd7c1bc8c6f0836 0x118462982650f42 0xd7c1bc8c6f0836) (w 0x1e403b410d8002 0xd9416b813b0e6a 0xbbc200840b04ca 0x434005835f0576)) (q (w 0x2e1bc8c6f0002 0xd7c630805b0635 0x2c1bc8c6f0002 0x6c3a4400b831e) (w 0xa02dc6af0002 0x8f43d640778a1e 0x6d61988980821b 0x345a0dbc59b0d8d)))) (q (q (q (w 0xb1c2ff41bf8c52 0x7960ad82c0838f 0x1ec20f6c05b0689 0x167405c41ef801a) (w 0x7e615987ce8173 0x820ffc32f0445 0x193c02240218672 0x1e2ce8006808b)) (q (w 0x8aa100c3310a5d 0x14d41ad420b898a 0x3e633280f8841f 0x8920c0c67b0301) (w 0xa2c02e4085810a 0x38633080e080bb 0xffa10ac4a30b15 0x2ffc12042238802))) (q (q (w 0x78e33081e2844b 0x1b42115c6650ad1 0x1be4041423b8b1a 0x15e0e88056847b) (w 0xa120c66b0005 0x1a1c00142438cd2 0x92e34480028493 0xa12bc6670005)) (q (w 0x17e400142598be2 0x97628c800284b7 0xa12fc5170005 0x145400142658bf6) (w 0x9de352800284db 0xa143c6a10005 0x1a7c00142958d46 0xa7634b86908007)))))) (q (q (q (q (q (w 0x209ec13d0001 0x53c000413f827e 0x4e609c8000829f 0x209dc13b0001) (w 0x1ec00041418282 0x35e06b800080f7 0x20cac1950001 0x36c000415782ae)) (q (w 0x1e603c800081b7 0x20acc1590001 0x614000407580ea 0x60e0c18000830b) (w 0x6b2000c15d0001 0xa1a0aec5e906ce 0x6f41fe429f84b6 0xaae4a0854c8553))) (q (q (w 0x15a159c1ad050d 0x1cb43fa82cd191e 0x36c09940578fb2 0x80c34a406180c2) (w 0x80e10f82948267 0x20e215dc0af014d 0x7b60e882fb03da 0x10aa15ec5950b21)) (q (w 0x3545d0409b8136 0xb1e35580828583 0x139457f82130d29 0x6ca16bc64909ee) (w 0xa41f841b38a7a 0x654047402987d2 0x51217ec16f05e7 0x516205808d0462)))) (q (q (q (w 0xaca096c2b50259 0xb1c118c2571156 0xc4e12b8286860f 0x9244364317835a) (w 0xc6e18383170496 0x30cc3fb89b30101 0x1d14402876d103a 0xcdc3d98235039a)) (q (w 0x9741508a4d0606 0x9dc3148673129a 0x89c0af82e1050e 0x29c4122891d021a) (w 0xc1c2bc800d0636 0x2060d68257040a 0xf4c21d841f0c15 0x92c124825d0632))) (q (q (w 0x14f414382770ada 0x6b412b891d044e 0x97618c856c821b 0x95c31c824b0492) (w 0x43453882870607 0x20612b81ad0102 0x149218dc525070d 0x20430883870d56)) (q (w 0x18dc14c83508103 0x21b214cc66f0c62 0xc8e20f808302ca 0x1dc4410816d1121) (w 0xcdc19480831642 0xb7c35a832282db 0xc96091816d82da 0x972195c25b04ed))))) (q (q (q (q (w 0x97618180b704ae 0xcfe2d084431209 0xd0e3d980311011 0x2021a2c5b10645) (w 0x17241914081844e 0x227c48d8866844f 0x263c12283478f66 0x20c2e080af11f6)) (q (w 0x12c425287628697 0xd2c18d8610869b 0x6cc040431b868a 0x15bc18c84d1099e) (w 0x9740b6866d0ada 0xc6c2e4864f0a6a 0xd1420f81230652 0x4344324081931e))) (q (q (w 0x984026832504ae 0x18441228227010a 0x20c221833f0b2a 0x2da086c345083e) (w 0xd1c0de40b789a2 0x20400685970646 0x20c05788fb021a 0x232444f40818b82)) (q (w 0x48e61f8820821b 0x6e20b6c241050d 0xa0d9c1990486 0x2cf20dcc1990486) (w 0x221c2c384a50742 0x324212ec867113e 0x972130c24b0492 0xc6e04185c1015e)))) (q (q (q (w 0xc8e0d683030625 0xc963c1850304ed 0x9da113c2270635 0x148c13b431b8332) (w 0x4c008839507d2 0x17242cd84950632 0x461138443083e 0x4e041841f10d9)) (q (w 0x9da18cc9a11011 0x110c3d982ab04da 0xc4a155c2270106 0x1704155810d0b6a) (w 0x4400981bd0106 0x16c4009401182ca 0x147a008c1650022 0x26f43f740138036))) (q (q (w 0x17044648a910102 0xcfc3d981cd0b12 0x107c43685b1044e 0x5941578bf7113e) (w 0x20604180af110e 0x2140148b9b1121 0x227c22188c90b2a 0x212086c083110e)) (q (w 0x434248889112ce 0x1dc426282170a06 0x2bc03388870102 0x170419f87b3039a) (w 0x227c15780110cae 0x59443685b117ee 0x89c2218083083e 0x2060418011021e))))))) (q (q (q (q (q (q (w 0x21619881b50845 0x4364e5831b1121 0x113c228812108c5 0x12941d0846708da) (w 0xaf4433825d0b0e 0x150c429874b0102 0x59604180af110e 0x594113c5ef02a1)) (q (w 0xa651a802882cb 0x1fbc4d5826b1041 0xd0c3568839009a 0x17a42dc85bb04b2) (w 0x208212ec0830f66 0x24744d5817313ee 0x13430782170fde 0x23d20b9c08300ce))) (q (q (w 0x9ae0e68443054a 0x183c40482a1133d 0x7342bd825d02e6 0x20e40b9c0830f66) (w 0x110c295857b04d6 0x97604185a10f66 0x1ab40498199042d 0x5cc135c8390262)) (q (w 0x20c2d0825d07ae 0x9aa12ec4610886 0x3a40b9426b8106 0x97401483d704d6) (w 0x110c0b285430102 0x2022014c46102a2 0x309c0a487ef009a 0x2244074844d0f66)))) (q (q (q (w 0x131425c81310ee2 0x2042308029091a 0x20c0b288530e96 0x5ce05788868053) (w 0x5ca12ec0830052 0x5943d9886701d6 0xd4a12ec25d0106 0xab439a82ed027a)) (q (w 0x117c5f4407980f2 0xe2210ec2e5043a 0x7ac0e9426b8592 0x9c0e541d382d2) (w 0x9e039841f0826 0x1ce2b681b907a5 0x99412481770aed 0x6c15d417784ae))) (q (q (w 0xaae0cc829483d7 0x1041e789f910cd 0x17a414340419122 0x1bdc0208343187e) (w 0x1af441086370c7a 0x6ec0e089ff0612 0x214c3a5830d0ca2 0x102156c7b30b12)) (q (w 0xc3c10682250de6 0x10607a80ef10a6 0x3c402082ad046d 0x5fc02780ef01ea) (w 0x1f82020c7b30b12 0x3d411b823b1a16 0x3c602980f101e6 0x41a079c2e3156d))))) (q (q (q (q (w 0x3ca083c4bb04da 0x3ce3278641135a 0x1fba0bfc25902d9 0xb1c41c4225858e) (w 0x8ee09d8352846f 0x8ea0d4c94d0351 0x96415442ad929a 0xbbc42383048553)) (q (w 0xbb61208320858f 0xc8a051c2410145 0xc4e0d6830f882a 0x23a190c65d1541) (w 0x4da19fc3530276 0x87a027c04f0ff6 0x253413b82870486 0x23c0ca8386826f))) (q (q (w 0xb7c0d482ad0512 0x17a401881ac8353 0xab60338386843f 0x45c0274345848a) (w 0x4940ab8b0e809f 0x49644f8191106a 0x1db45ba81490f5d 0x21343a280dd1792)) (q (w 0x20d40288099060e 0x494402889f0322 0xcdc0a4876c82af 0xb845ba82c70f5e) (w 0x264183884d0e8a 0x227c0c8883500a2 0xb1e0ab8125100a 0x1d140a481890ed9)))) (q (q (q (w 0x20d40288307109a 0x1c421a3c89f0322 0xcd40c6891505c6 0x55c16383470f5e) (w 0x227c04c8125100a 0xb0204cc191106a 0x55e5b2812582c6 0x9140e58159070d)) (q (w 0x6340dd89ee831b 0x12a404c87eb1152 0x1faa0c8c8830eda 0xb06254809913de) (w 0x8f41cf81c710c5 0x2b64236881d101e 0x7544f6835d1846 0x6441608a310386))) (q (q (w 0x1d143b688a90952 0x102c20087eb109a 0x26409286810b4a 0x1aac14340999106) (w 0x260c3d780310bd2 0x1a0418384d7100a 0x2640ab8627024a 0x19240ab40998106)) (q (w 0x58c20240998132 0x63c41a40998132 0xb6a04cc89f0132 0x13fc142802704a6) (w 0x1d40008141027a 0x496033873e804f 0x55e16285970625 0x3820c7c19914fd)))))) (q (q (q (q (q (w 0xbb418f80ef040a 0x82a070c24105ca 0x9bc13f819184da 0x82e19883c0838f) (w 0xa7a11ec595061d 0x25340b64253929a 0x2412c83fc84df 0x9b403b82d90102)) (q (w 0x262628443042e 0x39400581d1001d 0xf440bb400f8132 0x6b408641778a76) (w 0x219c25283a1159a 0x87c086427f8106 0x6ec180832d1012 0x219c1d084a504fe))) (q (q (w 0x9fe06e80830132 0x85c0a8826d0551 0x1fbc13f84c50886 0x3c05780a70106) (w 0x20c3d9400f8126 0x592007c00f04ff 0xa4041886701d6 0x9fc00780990576)) (q (w 0x5961c88770801f 0x3e00780e503d6 0x6420f5c4a910d5 0x9640dc408d811a) (w 0x16b42f541918492 0xa160d683ba8373 0x81413b847d0ae9 0x11c166832101ea)))) (q (q (q (w 0xaee11085748553 0xaba160c24117b9 0x5740f183bb016e 0x24c00440b78922) (w 0x219c2c380b68013 0x1092004c22f0012 0x224205bc15b0022 0x592004c0a70012)) (q (w 0x240f1c0a70036 0x6760ce88b88013 0x6b404783d5020d 0x2dc18d819d04b6) (w 0x39400484bb0332 0x3940f18099001e 0x1fbc1888ca88013 0x190418e40b79012))) (q (q (w 0x165c2b685290c56 0xf4c01f825702ba 0x22441ec85870742 0x41c04b8866820f) (w 0x25e05b833901ba 0x2b340ae83d30575 0xf5c45e410787b2 0x219c0358043011a)) (q (w 0x224401581d7020e 0x47c2a0402b8666 0xf4c01f82211006 0xfe19983d90742) (w 0x2d8c5d689750e69 0x219c262806b0042 0xb741608095007e 0x25c12083330056))))) (q (q (q (q (w 0x264072800f1122 0x45412d810c8043 0x129405b833901ba 0xae23980150742) (w 0x84015802910cd 0x29c072800f0132 0x20c07281e30012 0x3e1a28009815e)) (q (w 0x95c1248265050d 0xa631482b28043 0x6d411482e71761 0x974007402b820a) (w 0x97404c400f8132 0x3c0928008807f 0x3e12182aa8013 0x22021cc930011))) (q (q (w 0x1abc3cf40978d5e 0x3c408e40b78012 0x52a078c58900a6 0x2a2082c053114a) (w 0x1641db8831040a 0x77c294852d0daa 0x11c4128af30a96 0xb3464b80571052)) (q (w 0x3142318467074e 0x1cb40e887f513e2 0x16243ec84a105fe 0x16410381aa8153) (w 0x9942df883104aa 0x209439681770a76 0x41e15187f51052 0x17042a286250b52)))) (q (q (q (w 0xe9c16680471156 0x27c4062846308ce 0x128417f81d10fea 0x87c1a4410d8b12) (w 0x2a202cc0591062 0x74464b8057021a 0x1a52054c5890fb2 0x284441888af0c5a)) (q (w 0x1bcc26583cd0ba2 0x14b40628b15101e 0x153c2a58af5074e 0x11c412896715e6) (w 0x1cb40e88c971052 0x16243ec84a105fe 0x45613e82a2821b 0x1514312867d03b5))) (q (q (w 0x118c2338089074e 0x11c41282cf05f2 0x162425087d903a2 0x226455875f021a) (w 0x2a404481151019 0x2a605880a68113 0x2404c80510112 0x14a402c40898086)) (q (w 0x209439688c715e6 0x1662c48b331052 0xe9c02c85c1020d 0x27c4062846308ce) (w 0x22ac3fa8057059a 0x128459982ff192e 0x9ba02bc5890fb2 0x4241014059835a)))))))) (q (q (q (q (q (q (q (w 0xb941a9805911b2 0x26ac40680570482 0x2a43ec875f1156 0x22ac279869480af) (w 0x94402b80598c96 0x10c00480990112 0x226324813280af 0xa1a083c243050d)) (q (w 0x25c02b410984b2 0x34645580d080af 0x224053410d814e 0x1443ec81d114de) (w 0x6c08640899156 0x15c02180990112 0x43606581ea8113 0x43402cc0590fb1))) (q (q (w 0x16405981ec822b 0x6c0544115822a 0x26402b8089022a 0xa8a00dc0b70086) (w 0xea402bc6270212 0x2435780431156 0x2de31381088113 0x259c2e080570d29)) (q (w 0x22ac18b81d71156 0x22404b87d90086 0x6c04b842d0132 0x75c537401b8086) (w 0x22404c80a90ebe 0x16400d80970086 0xe5200dc043012e 0x260c00d404385c2)))) (q (q (q (w 0x247415a802a80af 0x2dc3d340598712 0x6406a81630d2a 0x22ac2bd89670b82) (w 0x226590809903ae 0x1e6c0e6820d00d9 0x15ec1ec8b210112 0x1eca036c01b0132)) (q (w 0x259c17a82750632 0x1fbc04bc1dd03ae 0x162036c09900da 0x44c03682410662) (w 0x15e00d8057026a 0x66c135802b011d 0xae12d83310482 0x15e02b81890035))) (q (q (w 0xbd2015c02b02d9 0x7740eb8c970166 0x260c26b87a30f36 0x6c04c80570012) (w 0x239407580b280b3 0x135c036c1dd0112 0x6c11781130132 0xae455802a8113)) (q (w 0x1f942e080e3019d 0x1f5407588c9043e 0x168c04487df0056 0x2404c8059045e) (w 0xae455801b00ae 0x202202cc9830f65 0x219c499889b09ae 0x2640158059039a))))) (q (q (q (q (w 0x6c0c480570036 0x15e455829e8057 0x94c1c382fd0529 0x5bc14b4089929a) (w 0xa1c14a83850706 0x189c28e40a9929a 0xd743ae808912ce 0x2941628b211952)) (q (w 0xbea071c1d70eaa 0x29bc03fc0b300fe 0x2ce1bc81d701c6 0x38e34a81630425) (w 0x58c30682590fc5 0x12406140eb81aa 0x6041e3880f07da 0x14ac2f486030562))) (q (q (w 0x3ac10984cb050e 0xe741d387df0b42 0x15242be81c503b2 0x1f6c391852b12ce) (w 0xb142bd81970faa 0x38c31382d7015a 0x2c6c09040499156 0x16843ef8acd0742)) (q (w 0x1c8c2e080eb1846 0xb5c05682c50fb6 0x22402487d6815b 0xb140718627015a) (w 0xdc3ac879b1156 0x6c04c802b0166 0xac052806c806f 0x1fa024c099045e)))) (q (q (q (w 0x26402481cd021a 0x1f8a024c01b06f2 0x3540b180e3016e 0xde01b80491156) (w 0x4dc19f82690501 0x18dc3fc819506a2 0x1264a68089070e 0x247404b813b1331)) (q (w 0x20844a68049058a 0xb14024406d9872 0xdc03687ee80ff 0xde00d80090132) (w 0x1b606b80e70811 0x30a40b183f90f4d 0x22ac38685cb0c96 0x22ac38685c11192))) (q (q (w 0x25e01b801b0132 0x2b616a836b0421 0x1844219852104ed 0x2b2059c2c50b42) (w 0xfe43d940ad8d6e 0x25c01b80b78036 0x124584882081c7 0x8d42e182a100ba)) (q (w 0x15ec3a587711192 0x83401881cd0cb2 0x25c07180a31642 0x2404c802b006e) (w 0xde183802b8036 0x6b461c81931041 0x20844a682b280bb 0xac12b805c812f)))))) (q (q (q (q (q (w 0x8f202ec0370132 0x6b43d98867058a 0x3ae0c282f281c7 0x17602e80370fdd) (w 0x1ecc00d802b02ad 0x7411e4037806e 0x10ec191401d8b2a 0x4260d685950c16)) (q (w 0x45600d818900b9 0x6b42c482570039 0xa9c52380f0803b 0x28c4048a2d0542) (w 0x12bc429805d01e3 0x4543b8801d10ce 0x2640048037039a 0x76015801b060e))) (q (q (w 0x12bc42981cd01e1 0x742e0810910ce 0x2418381150ee2 0xdc02e802b0036) (w 0x964123401d8132 0x74147402b831a 0xe0a01bc01b026a 0xeca015c24f0056)) (q (w 0x224015821b02b2 0x93c0d383cb00ae 0x69c0c6402b832e 0x1ea43aa8a6f0376) (w 0x6c00e802b0f36 0x4d4147402b806e 0x29400c875a80af 0x162408681d1159a)))) (q (q (q (w 0xd040bf87e280bb 0x91406a81630706 0x6c00e805d1156 0x1ffa02ec099045e) (w 0x3540b1873902fe 0x1743f281d112ce 0xdc04c802b1156 0x35606a87e280bb)) (q (w 0x29406a810d09b5 0x10441a0802102c6 0xac117803700ba 0xae00e801b0132) (w 0x8f202ec24f0cb5 0x64052c1ad048a 0x162464b880910ce 0x1743d981d104ce))) (q (q (w 0x61404740198226 0x1ec43683b304c6 0xabc0e581e900ea 0x96c083889080bb) (w 0x65408c808f01ea 0x92c1d98179030a 0x32c4de81bb00ba 0x202416688870ee2)) (q (w 0x93c1c1832f0fde 0x35644384a10f66 0xeac167884b1991 0x744545899b137a) (w 0x643b880d50b12 0x1fbc429874b06f2 0x2404c802b110e 0x34200cc01d0036))))) (q (q (q (q (w 0xabc123402b803a 0xaa4448825f00ba 0x9dc059886707aa 0x23c0bc84af04b6) (w 0x20241d98195030a 0x93c3b88383065e 0x3104157405d8fde 0x2402e87b3050a)) (q (w 0x6401587b3006e 0xe202ec01b003a 0xc3411783430b0a 0x57c4d9804e8073) (w 0xa84144882102c2 0x11c42983830152 0x73c1a0803904ae 0x8bc1bc830d13e2))) (q (q (w 0x1dc406081d10b12 0x25342f9404f8fde 0xb3c19388211176 0x2ce12087ef0596) (w 0xbe41c681171a21 0x1d2c07780b30ede 0x1dc406081d1045e 0x12c1c640b38fde)) (q (w 0x12e17c811b05a2 0x158c0d5828b0371 0x1bc410486cf046a 0x31c17883ad071a) (w 0x1d2c00f80b30096 0x103c29580c10b12 0x1dc44b380471266 0x318200fc7ef03a2)))) (q (q (q (w 0x5e4082863d02fe 0x7c66982a1070e 0x74412084610822 0x202425787ef0ee2) (w 0x318200fc771009e 0x17400f80218042 0x7400d8009006e 0x6604c80190056)) (q (w 0x2dc00fc01d00a1 0x6243b8402b8032 0xde00d8019003e 0x30c5f384d50a7d) (w 0xe8410a80530382 0x292023cc251366 0x11c433822b047e 0x12bc2c488530e96))) (q (q (w 0xa1a023c2d50cba 0x13e686804b8316 0x21c1f283a50081 0xc240dd8cd3017a) (w 0x219c029804f05c6 0x1d2c1bc8257014a 0x26cc2578589045e 0x1c410f865d1612)) (q (w 0x2084023890711f6 0x2b2027c8090352 0x30cc0aa81c10082 0x1c4027820d0072) (w 0x1d2c1bc804711f6 0x12bc2c4822f10a6 0x6a441088090cba 0x28c4044039861a))))))) (q (q (q (q (q (q (w 0x7c01580370072 0x6c00480990032 0x18dc0c94009803a 0x6e0a7834e8033) (w 0x247200ec3350f65 0xe1c1a9801f8276 0xde15082ac8057 0x8da01cc6ab0011)) (q (w 0x162020c0090d5a 0x10602080390106 0x11e10e80eb12b1 0x75c16689bd02e5) (w 0x322c590404f8106 0x59441c87b3009e 0x1ab404c80390106 0xfa020c0410012))) (q (q (w 0xfe0208039045e 0xfe01f82250011 0x392020c32f008d 0xfc00486ad131e) (w 0x26401c825d0072 0x11e5db8078807f 0x392027c7f30e5d 0x1fba004c0090d5a)) (q (w 0x1ec02340598106 0xfe01f8344808f 0x1760c380e70611 0x2601c803f0011) (w 0xe616980c505f1 0x23c088801b03e9 0x6e0c281950512 0x6140ca81fd011d)))) (q (q (q (w 0x105c04d403f8cde 0x1ee1e2800880f3 0x2ba043c1ad0ad9 0x20e2010c0210d56) (w 0xf4c043405b80b6 0x2660ff8008810f 0x2204dc64d0011 0xec400440a58b3e)) (q (w 0x2ce3238008815b 0x2205bc64f0011 0x174c00440bd83e2 0x30e2ce80088183) (w 0x22062cc570011 0x14dc00440c7862a 0x35629c800881a3 0x22072c5550011))) (q (q (w 0x154c00440f18ab2 0x4162a8800881eb 0x22083c3bf0011 0x17540044109877a) (w 0x4461dc8008821b 0x2208ac59b0011 0x7ec004411783ce 0x4760f980088233)) (q (w 0x2208fc1e10011 0x275400441218aae 0x4de14d80088267 0x2209dcb190011) (w 0x94004414f96ba 0x5564918008804b 0x220abcbf70011 0xae40044159973e))))) (q (q (q (q (w 0x57e185800882bb 0x220b0c95d0011 0x6fc004416393be 0x5be5b3800882db) (w 0x220b9c3750011 0x7940044177851a 0x5fe24a800882f3 0x220c0c83f0011)) (q (w 0x14d4004400d801a 0x61e68a8008830b 0x2207bc0f70011 0x7bc00440d981b2) (w 0x1e00380088317 0x220c6c8bf0011 0x8cc004419386b2 0x27604e8008832f))) (q (q (w 0x2205cc0b90011 0x2d4004419b841e 0x42e0858008816b 0x220cec1f70011) (w 0xadc004409f813e 0xce0198008834f 0x22050c0a10011 0x114004416982d2)) (q (w 0x2ee05d8008808b 0x22048c0910011 0x67c00441a98832 0x6ae0db8008833f) (w 0x220dac1d30011 0x1dac00440f381e6 0x265bd8008836f 0xa0c0c0810301)))) (q (q (q (w 0x97c1e941b984be 0x33c001856d02ae 0x6b4006819b0606 0x21b2001c257030a) (w 0x72a067c1af037a 0xbe209bc13719ae 0x3920cdc2cd0392 0x27415141bd873a)) (q (w 0xc0c0dc8156813b 0x6b416284150c1a 0x38a0dcc59704ae 0xf6404340e3845e) (w 0x165c12b818501c6 0x1832043c6ab0372 0x6b400680c5048a 0x6b40bb832281c7))) (q (q (w 0x2b407241778b2a 0x38c4d58096815b 0x1aac12b87ef0f66 0xe52043c307010e) (w 0x53c0aa82e3004a 0x9619a80b70266 0x1cd204bc0b70005 0x3740aa83010232)) (q (w 0x5dc04b40e39222 0x8c464980870d56 0x8409840878d56 0x20404380e8812f) (w 0x2040744131810e 0x5dc098810e81d3 0x43c04381248263 0x6140d68072829f)))))) (q (q (q (q (q (w 0x64c181407384ae 0x1cc3148185035a 0x165c098814f00e7 0x3143094131810e) (w 0x5420a7c443048a 0x62e04384430316 0x15c20c9cafd1619 0x340c2856d0532)) (q (w 0x6fe01088868373 0x7061d180cd123d 0x3412282270c19 0x5420e2c087018a) (w 0xedc336820510ca 0x6e20e6c00d1122 0x73423983d3044e 0x3340c986b30daa))) (q (q (w 0x9cc410892d0072 0x16340e488e5137a 0x202443387b3059a 0x714443874b10a6) (w 0x3f404380670fde 0x43c0c581310042 0x1ce00680728073 0x1cc0d680110579)) (q (w 0xe604380390023 0x914039c0c5026d 0x5ba066c021001a 0xb64040807d02fa) (w 0x19c01081850002 0x3f605b818080fb 0x20ac0ab812d011d 0x1cd403e813f0272)))) (q (q (q (w 0x3f408b811919a2 0x3603d80b7001a 0x1ee19b80b701c5 0xe4043800d021d) (w 0xb8c06b81a6801b 0x1f608c83008073 0x20c043800d0021 0x5a4072400d810e)) (q (w 0x6ec06640878222 0x33c02381ca819b 0x8e40dd81c90542 0x3bc19382050296) (w 0xb940b6802a81c7 0x1940a740fd80ce 0x59406588210b2a 0x3407e81bf0fde))) (q (q (w 0x9f40a840658d56 0x72457e8cd281fb 0x21743b387a901fa 0x46a07ec0670fca) (w 0x32c2c6805301c6 0x1fbc0b288670f66 0xd540ba80fd069a 0x38e337802105ca)) (q (w 0x1ecc4d580cd1379 0x59441082cf0132 0x19407187ef110e 0x20e43558021001a) (w 0xa400140218d5a 0x84008866f02ee 0x135c0064003801a 0x8608780038006))))) (q (q (q (q (w 0x42014c3771445 0xe01080031926 0xe04148801f069d 0x101c375829d17e6) (w 0x55406b80e700da 0xca409d803f060a 0x25c16e80b70cde 0x2dc0a98003001a)) (q (w 0x25a008c00d0006 0x3400180110146 0xc05b800d02a6 0x6d40764003860e) (w 0xcfc09e8289004e 0xb9413d89990476 0x3440ab80f6801b 0x2b2008cc4118c2))) (q (q (w 0x7e05080a5035e 0x1cd2008c011110d 0x93403480630286 0xa0c1c98bb7045a) (w 0x29412780a1003e 0xd04208401f8006 0x3200fc047003e 0x33c436801b02da)) (q (w 0x118400f817504fa 0xa441ab400d8022 0xbac19f82c300d2 0x102c05280d50346) (w 0xd3a00dc1410d1e 0x24a4031824d0522 0x29400d8145080e 0x6e0a088430816)))) (q (q (q (w 0x6c08f811d080d 0x18bc35a401b9086 0x11b41ce80e50242 0x21b200fc0d10196) (w 0x1dc43f7801f0356 0x6e00d80a50942 0x1dc43f7856b1011 0x1eca00dc01b0376)) (q (w 0x214c3b888090292 0x44001801b0e96 0x7244f7401b801a 0x1dc43f787b30196) (w 0x44250801b0082 0x9cc57d400d801a 0x6e3b887ef1042 0x18341c3825b01d5))) (q (q (w 0x31412281150d56 0x3400d8010803f 0x21c1ca400d803e 0x31408a816101ca) (w 0x1741cd401b833a 0xe405b864101aa 0x8601c801a803f 0x9409986410241)) (q (w 0x4ca012c0a5017a 0x3342013c0a501e6 0x20241948ae902aa 0x8401387b30292) (w 0x2dc3a588530ee2 0x92c02240218006 0xae1bf802a804f 0x3201fc049129a))))))))) (q (q (q (q (q (q (q (w 0x99c006c0110042 0x91408a860c8023 0x441a185e9018a 0x46001800d0066) (w 0x662108019007d 0x62010c9830019 0x17a41ae88210d56 0x843d983431456)) (q (w 0x3400887ef1012 0x4600684d70006 0xbac07a80350209 0xb240a186410c5e) (w 0x253401f825b0c0a 0x42010c0190092 0x53a006c00d00f6 0x20b44434011822a))) (q (q (w 0x1ecc3b8819f0022 0x4600687ef01d2 0x58a012c0b70049 0x2dc1948af102e2) (w 0xcc01287b28067 0x17a4040860a804b 0x110c08a8b210062 0x4402680250006)) (q (w 0xb144a34011801a 0x1ac03080c9125e 0x131403380a50676 0xd0a012c00d0022) (w 0x20430585e90402 0x340088443022a 0x9e2006c0250006 0x37c49681cf158a)))) (q (q (q (w 0x214c3d983431702 0x460018809095e 0x960d0837f0851 0x1a52006c1870019) (w 0xce0cb80b30182 0x1d42fa806f0499 0x2840e5810703d2 0xb1400680c502e6)) (q (w 0x30c03940358006 0xd4006824f0142 0xd620883410186 0x96c30782230855) (w 0x2241c3819501d6 0x90400680c5048a 0x314a01ac6ab006a 0xd7451481bb0352))) (q (q (w 0x221c04d807f1042 0x1ecc0e48584807f 0x1aac3b88809007e 0x1fbc006803510ce) (w 0x1fc410403f8006 0x32c54a801104e6 0x1fbc0ee803f0ee2 0x2a2008c0350d56)) (q (w 0x253402482e50056 0x26ac3d9402b8482 0xac645803f9042 0x1aac00880350fde) (w 0x108430380208023 0x289401f80190092 0x1aac3f78057026a 0x1eca008c0330022))))) (q (q (q (q (w 0x4400cc083024a 0x20c01b812a8043 0x51c029822f0b06 0x441a28165001a) (w 0x8d2015c0210006 0x160c0e4820d006e 0x186404240358006 0x160c01a88090416)) (q (w 0xd1400180830392 0x44010802b00b2 0x5ec30f83248023 0x34409740218006) (w 0x4ba015c2611922 0x8462d80d10492 0x112421e808f0056 0x66413680c507fa))) (q (q (w 0xc42f4827700ee 0x2242015c003041a 0x83401040358106 0xd0c3d988910bd2) (w 0x2db2010c00310ce 0x9414740298052 0x3140ce82450706 0x8144a740258022)) (q (w 0x1ecc0b581591042 0x219a01bc011031a 0xfe008800d031a 0x1aac08580250245) (w 0x23ea012c003006e 0x1d2c4298149015e 0xc0b28011031a 0x9601b80250d56)))) (q (q (q (w 0x2c8201bc18d1011 0x6240084025804a 0x3a012c0250083 0x6cc66b80f10c72) (w 0x4405b800d07aa 0x31412281cb0006 0x4342378026801f 0x3d409087cb02ae)) (q (w 0x2244004822d0486 0x814045849b04b6 0x2f40618159058a 0x6343b887b3003a) (w 0x4405b800d007e 0x183a004c003004a 0x31412281cb00f2 0x76008800d033a))) (q (q (w 0x1c4459804b0021 0x2fec44882430022 0x52447d8003007e 0x17a40c6874b003a) (w 0x44177809f0062 0x440c687710006 0x64004c0250012 0x5240ce800e8033)) (q (w 0xd43a581b311f6 0xfc04f8bfb031a 0x44177800d07aa 0x9400481650006) (w 0x10400880370032 0x1cd4668807c8013 0x6340aa80b702e2 0x2600880090652)))))) (q (q (q (q (q (w 0x7c063400d80b6 0x460048838801f 0x6600480b11071 0x76004809d1071) (w 0x36058800d0ee1 0x34357801302c9 0x4e089800d803a 0xf8402a81d512a9)) (q (w 0x10c090401d8026 0x30c19c81b70176 0x3406c8007017a 0x1abc00c40078006) (w 0x240534019815e 0x2464940258032 0xbc0d8824c804f 0x3400180a100be))) (q (q (w 0xc607f8178805f 0x56c0b98027005e 0xbe00c80c50186 0x20a441882cd1425) (w 0x13143ec879f0fea 0x3400480030976 0x31408a8086806f 0x2e040498a58807f)) (q (w 0x1f643cf87f5006e 0x24001800d067a 0x182a01bc0270d5a 0x9fa020c443022a) (w 0x1040154043804e 0x2024015c0c5043e 0xbc01380370086 0x100c1ca402f8216)))) (q (q (q (w 0x56c0b983330172 0x63a01bc00d0186 0x3ea020c00d0976 0x288c43c804382ce) (w 0x11341e480d30f06 0x214c0a38891094a 0x164005827f0e96 0xfc1ea86ad0082)) (q (w 0xc3432c8735002e 0x440178037004e 0xde00180250026 0x3406281c70169) (w 0x10e0e08042807f 0xf243c18a2310f2 0x51c44884a5089a 0xf54020874b10a6))) (q (q (w 0x1ab43f7800b007e 0x9c0088037034a 0x4c017830d0cb2 0x9e0858003004a) (w 0x17c262811107e5 0x1314035892f001a 0x6440a8402f801a 0x132c0bf80e4806f)) (q (w 0xf2400e8029073a 0x1ac436080371122 0x70c01e88790e06 0xb3400b811d1452) (w 0x202439a8581094a 0xbc01d814710a6 0x8bc35682bf0cb2 0x2400180250186))))) (q (q (q (q (w 0x250404080b4802f 0x6f2017c00d011a 0x1b04265801d02ae 0x24e438186b1084e) (w 0x21e422683c901f2 0xdc0ea8891007a 0xb342c084a51452 0xec4298809028e)) (q (w 0x5c0d2811f005e 0x1ab415f822f0186 0x5e00480250006 0xde4048a2b0f65) (w 0xafc00886af002e 0x2600480270fde 0x3bc094805f0e69 0x140c1958a23012a))) (q (q (w 0x124401687830792 0xccc05c802f089a 0x1abc3568659002a 0xf60018025001a) (w 0x1abc01e80230fdd 0xcc01380090022 0x49c2fa81e88013 0xc06280a102b6)) (q (w 0xaa011c0c3001a 0x1abc3ea879b0d5a 0x8e00480230022 0xbdc16780db009d) (w 0x3400580bf1186 0x8e00880090046 0x5c404819b0f65 0x2405f80230fde)))) (q (q (q (w 0x224200bc0110d5e 0xfc1ea804113b6 0x1abc00480bf0d5a 0xc01280170022) (w 0x3844fe88208047 0xbc24881f9005a 0xc01280150666 0x270c3d94015801a)) (q (w 0x8c3f786ad002a 0x2fc00886af002e 0x5ca004c0330012 0x40a00ac0190062) (w 0x5e00684bb0486 0x5400b80211011 0x14356803f07aa 0xc00886af0012))) (q (q (w 0x132c0ab80e48043 0x1c0400e8029073a 0x75435886b30d82 0xf2417a81bb0386) (w 0x22441668581094a 0x5c4298809028e 0x30c01783d50076 0x1ab40558659045e)) (q (w 0x1fbc01b8003004a 0x1abc00480210622 0x10c51140178022 0x11341e4878301a6) (w 0x1ecc0a38891094a 0x104005874b10a6 0xfc00a83d500b2 0x2ac00286590d5a))))))) (q (q (q (q (w 0xc3400886af0012 0xc0128013002e 0x3412089c0800b 0x8d410283268017) (w 0x1ecc2c182a50392 0x1fbc35682410016 0x5c08082e9000a 0xc00680090022)) (q (w 0xf5400140058066 0x2e35380028013 0xa009c01909fd 0x6466b4003939e) (w 0x5e0c1800c802b 0x9200cc0dd0019 0x54c006401d9396 0x123400e8034801b))) (q (q (w 0x26bc00982170916 0x4028840b029a 0xa4c00b860904e2 0x8640af81cb0212) (w 0x2400a839d072a 0x31400d800f01e2 0x7c01c809102ba 0x2dc18486430c6e)) (q (w 0x6002819d0032 0x2dc1178019000d 0x2c4044007800a 0xb7c18481bb0f66) (w 0x640038001016e 0x2022000c011000a 0x43d988210006 0x2dc0068011000e)))) (w 0x33000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h64 h94 h95 h110 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z914,(R u101 Z1892 101),Z2858⟩,⟨⟨(R u7 Z306 7),Z4133,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1126 u94 94),Z2217,(R u121 Z3136 121)⟩,⟨Z522,(R Z1335 u94 94),(R u110 Z2377 110),Z3752⟩,⟨Z777,(R (R Z1653 u94 94) u95 95),(R u60 Z2655 60),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z952,(R u110 (R u101 Z1940 101) 110),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z4157,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,(R u60 Z2235 60),(R (R Z3259 u95 95) u128 128)⟩,⟨Z574,(R Z1390 u95 95),(R (R Z2457 u46 46) u176 176),Z3902⟩,⟨Z804,Z1726,(R u120 Z2692 120),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1001,(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨Z443,(R u120 Z1224 120),Z2262,Z3351⟩,⟨Z635,(R Z1444 u124 124),Z2537,Z3925⟩,⟨Z868,Z1760,Z2753,Z4005⟩⟩,⟨⟨⟨Z182,Z4107,Z182,Z182⟩,Z1051,Z2117,(R u57 Z3013 57)⟩,⟨Z480,(R u121 Z1270 121),(R u110 Z2358 110),Z3524⟩,⟨(R u7 Z713 7),(R (R Z1524 u14 14) u62 62),(R Z2615 u179 179),Z3947⟩,⟨Z894,(R Z1842 u164 164),Z2797,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4048 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,(R u101 Z1899 101),(R u120 Z2904 120)⟩,⟨⟨(R u71 Z320 71),Z4139,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),Z2221,(R u121 Z3143 121)⟩,⟨Z529,(R Z1339 u94 94),Z2394,Z3818⟩,⟨Z790,(R (R Z1657 u95 95) u128 128),(R u60 Z2662 60),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,Z966,(R u37 (R u7 Z1974 7) 37),(R u121 Z2931 121)⟩,⟨Z386,(R Z1206 u56 56),(R u60 Z2239 60),(R Z3263 u95 95)⟩,⟨Z593,Z1421,Z2488,Z3906⟩,⟨(R u1 Z823 1),Z1730,(R u37 Z2708 37),Z3990⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,Z1017,(R u120 Z2057 120),(R u121 Z2978 121)⟩,⟨Z455,(R u120 Z1228 120),(R Z2275 u124 124),Z3384⟩,⟨(R Z647 u69 69),(R Z1469 u157 157),(R (R Z2562 u58 58) u178 178),Z3930⟩,⟨Z875,Z1773,(R u120 Z2780 120),Z4009⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,Z1060,(R (R (R Z2140 u46 46) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z485,(R u121 Z1277 121),(R u110 Z2365 110),Z3601⟩,⟨(R u7 Z725 7),Z1560,(R Z2620 u179 179),Z3952⟩,⟨Z901,Z1865,Z2806,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u101 Z1932 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z334,(R Z4145 u62 62),Z334,Z334⟩,(R u7 Z1149 7),(R u60 Z2226 60),Z3155⟩,⟨Z541,(R (R Z1362 u28 28) u155 155),Z2414,Z3854⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2676,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,Z973,(R u101 (R u71 Z2000 71) 101),(R u121 Z2935 121)⟩,⟨(R u65 Z415 65),Z1213,(R u60 Z2243 60),Z3317⟩,⟨Z597,Z1426,(R u57 Z2499 57),Z3914⟩,⟨(R u65 Z849 65),Z1750,(R u101 Z2729 101),Z3994⟩⟩,⟨⟨⟨Z160,Z4094,Z160,Z160⟩,Z1021,(R u57 Z2074 57),(R u121 Z2982 121)⟩,⟨Z467,(R u57 Z1244 57),(R u110 (R u101 Z2310 101) 110),Z3390⟩,⟨(R u110 Z682 110),(R (R Z1495 u94 94) u95 95),Z2588,Z3938⟩,⟨Z879,Z1799,Z2788,(R Z4015 u62 62)⟩⟩,⟨⟨⟨Z284,Z4119,Z284,Z284⟩,(R Z1075 u69 69),Z2167,(R u121 Z3041 121)⟩,⟨Z496,Z1294,(R u110 Z2369 110),Z3632⟩,⟨(R u71 Z742 71),Z1571,Z2643,(R Z3958 u62 62)⟩,⟨Z905,Z1869,(R u120 Z2834 120),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4057,(R u1 Z37 1),(R u1 Z37 1)⟩,Z945,(R u110 (R u101 Z1936 101) 110),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z341 7),(R Z4151 u62 62),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),(R u60 Z2231 60),Z3226⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1366 u28 28) u155 155),Z2427,(R Z3897 u14 14)⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),Z2683,Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4077 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨(R u65 Z424 65),Z1220,Z2254,Z3323⟩,⟨Z626,Z1434,(R u121 Z2523 121),Z3920⟩,⟨Z859,Z1754,(R u101 Z2740 101),Z4000⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,Z1028,(R u121 Z2100 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z476,(R u57 Z1251 57),(R u101 Z2317 101),Z3441⟩,⟨(R u110 Z693 110),Z1501,Z2592,Z3942⟩,⟨Z883,Z1818,(R u120 Z2793 120),Z4019⟩⟩,⟨⟨⟨Z290,(R Z4129 u62 62),Z290,Z290⟩,Z1103,(R Z2193 u171 171),(R u57 Z3118 57)⟩,⟨Z512,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2373 110),Z3663⟩,⟨Z758,Z1606,Z2647,(R Z3962 u14 14)⟩,⟨Z909,(R u37 Z1880 37),(R u120 Z2841 120),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,Z915,(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z315 7),Z4134,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),Z2218,(R u121 Z3137 121)⟩,⟨Z523,(R Z1336 u94 94),Z2382,Z3753⟩,⟨Z785,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u60 Z2656 60),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,Z958,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),(R Z4160 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1183,Z2236,(R (R Z3260 u95 95) u128 128)⟩,⟨Z576,Z1391,(R u110 Z2462 110),Z3903⟩,⟨Z806,Z1727,(R Z2697 u124 124),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4086,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1005,(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨Z444,Z1225,Z2264,Z3352⟩,⟨Z637,(R Z1445 u124 124),Z2541,Z3926⟩,⟨Z869,Z1761,Z2760,Z4006⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,Z1053,Z2126,(R u57 Z3014 57)⟩,⟨Z481,(R u121 Z1271 121),(R u110 Z2359 110),Z3546⟩,⟨(R u7 Z716 7),Z1554,(R Z2616 u179 179),Z3948⟩,⟨Z895,(R Z1843 u164 164),Z2798,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u101 Z1901 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1139 7),Z2222,(R u121 Z3144 121)⟩,⟨Z535,(R Z1340 u94 94),Z2406,Z3821⟩,⟨Z791,(R (R Z1658 u94 94) u128 128),Z2663,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4068,(R u65 Z66 65),(R u65 Z66 65)⟩,Z967,(R u101 (R u71 Z1988 71) 101),(R u121 Z2932 121)⟩,⟨Z387,Z1209,(R u60 Z2240 60),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z594,Z1422,(R u57 Z2490 57),Z3908⟩,⟨(R Z833 u145 145),Z1732,(R u37 Z2712 37),Z3991⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,Z1018,Z2059,(R u121 Z2979 121)⟩,⟨Z456,Z1235,Z2276,Z3385⟩,⟨(R Z649 u69 69),(R Z1473 u157 157),(R (R Z2563 u58 58) u178 178),(R Z3935 u62 62)⟩,⟨Z876,Z1787,(R u120 Z2781 120),Z4010⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,Z1064,(R (R Z2141 u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z488,(R u121 Z1279 121),(R u110 Z2366 110),Z3603⟩,⟨(R u71 Z733 71),Z1564,Z2626,Z3953⟩,⟨Z902,Z1866,(R Z2829 u56 56),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4054,(R u65 Z33 65),(R u65 Z33 65)⟩,Z938,(R u110 (R u101 Z1933 101) 110),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4146,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1158 71),Z2227,(R u110 Z3201 110)⟩,⟨Z546,(R (R Z1363 u28 28) u155 155),Z2415,Z3866⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),Z2677,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,Z2011,(R u121 Z2936 121)⟩,⟨(R u65 Z418 65),(R u120 Z1215 120),Z2250,Z3319⟩,⟨Z598,Z1428,(R u57 Z2503 57),Z3915⟩,⟨(R u65 Z851 65),Z1751,(R u101 Z2732 101),(R Z3997 u62 62)⟩⟩,⟨⟨⟨Z161,(R Z4099 u62 62),Z161,Z161⟩,Z1022,(R u57 Z2076 57),(R Z2998 u124 124)⟩,⟨Z469,(R u57 Z1245 57),(R u110 (R u101 Z2311 101) 110),Z3412⟩,⟨(R u110 Z685 110),(R (R Z1496 u94 94) u95 95),Z2589,(R Z3939 u14 14)⟩,⟨Z880,Z1813,(R u120 Z2790 120),Z4016⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,Z1076,Z2170,Z3105⟩,⟨Z499,Z1305,(R u110 Z2370 110),Z3644⟩,⟨(R u71 Z746 71),Z1572,Z2644,Z3959⟩,⟨Z906,Z1870,(R u120 Z2836 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z364 71),Z4152,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1171 71),Z2232,Z3231⟩,⟨(R (R Z570 u28 28) u140 140),Z1381,Z2430,(R Z3898 u14 14)⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R u120 Z2685 120),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4078,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z996 u28 28) u148 148),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨(R u65 Z431 65),(R u120 Z1221 120),Z2256,Z3325⟩,⟨Z628,Z1437,(R u121 Z2525 121),Z3922⟩,⟨Z864,Z1755,(R u101 Z2742 101),Z4002⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,Z1032,(R u121 Z2102 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z477,(R u57 Z1253 57),(R u101 Z2320 101),Z3445⟩,⟨(R u110 Z696 110),Z1502,Z2593,Z3943⟩,⟨Z884,Z1822,(R u120 Z2794 120),Z4020⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R Z1123 u94 94),(R Z2194 u171 171),(R u57 Z3123 57)⟩,⟨Z514,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 Z2374 110),Z3665⟩,⟨Z764,Z1608,(R u60 Z2649 60),(R Z3963 u14 14)⟩,⟨Z910,(R u37 (R Z1888 u5 5) 37),Z2843,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u101 Z1896 101),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z316 7),Z4135,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1128 u94 94),Z2219,(R u121 Z3138 121)⟩,⟨Z525,(R Z1337 u94 94),Z2383,Z3756⟩,⟨Z787,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2657,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,Z961,(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z369 71),Z4161,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1193,(R u60 Z2237 60),(R (R Z3261 u95 95) u128 128)⟩,⟨Z581,(R Z1392 u95 95),(R u110 Z2476 110),Z3904⟩,⟨Z811,Z1728,Z2700,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1006,Z2055,(R u121 Z2945 121)⟩,⟨Z450,(R u120 Z1226 120),Z2267,Z3353⟩,⟨Z641,(R Z1446 u124 124),Z2547,Z3927⟩,⟨Z871,Z1763,Z2772,Z4007⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,Z1054,Z2132,(R u57 Z3015 57)⟩,⟨Z482,(R u121 Z1274 121),(R u110 Z2361 110),Z3550⟩,⟨(R u7 Z722 7),Z1558,(R Z2618 u179 179),Z3950⟩,⟨Z897,(R Z1844 u164 164),Z2799,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4141,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),Z2223,(R u121 Z3149 121)⟩,⟨Z538,Z1341,Z2409,Z3823⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u60 Z2667 60),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u101 (R u71 Z1997 71) 101),(R u121 Z2933 121)⟩,⟨(R u1 Z389 1),Z1210,Z2241,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z595,Z1423,(R u57 Z2493 57),Z3909⟩,⟨(R u65 Z840 65),Z1734,(R u37 Z2716 37),Z3992⟩⟩,⟨⟨⟨Z157,Z4091,Z157,Z157⟩,Z1019,(R u57 Z2067 57),(R u121 Z2980 121)⟩,⟨Z460,(R u57 Z1239 57),(R u110 (R u101 Z2304 101) 110),Z3386⟩,⟨(R Z651 u69 69),Z1490,(R (R Z2565 u58 58) u178 178),(R Z3936 u62 62)⟩,⟨Z877,Z1788,(R u120 Z2783 120),Z4011⟩⟩,⟨⟨⟨Z188,Z4115,Z188,Z188⟩,Z1067,(R (R (R Z2143 u46 46) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z490,(R u121 Z1280 121),(R u110 Z2367 110),Z3608⟩,⟨(R u71 Z736 71),Z1565,Z2641,Z3954⟩,⟨Z903,Z1867,(R Z2830 u56 56),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z940,(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z339 7),Z4147,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2228,(R (R Z3206 u94 94) u128 128)⟩,⟨Z547,(R (R Z1364 u28 28) u155 155),Z2418,Z3868⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R u120 Z2679 120),(R (R Z3978 u14 14) u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z992 u28 28) u148 148),Z2022,(R u121 Z2937 121)⟩,⟨(R u65 Z421 65),(R u120 Z1217 120),Z2251,Z3321⟩,⟨(R (R Z621 u5 5) u14 14),Z1431,(R u121 Z2516 121),Z3916⟩,⟨(R u65 Z853 65),Z1752,(R u101 Z2734 101),Z3998⟩⟩,⟨⟨⟨Z162,(R Z4100 u62 62),Z162,Z162⟩,Z1023,(R u57 Z2080 57),Z2999⟩,⟨Z470,(R u57 Z1248 57),(R u101 Z2313 101),Z3424⟩,⟨(R u110 Z687 110),(R (R Z1497 u94 94) u95 95),Z2590,Z3940⟩,⟨Z881,Z1814,(R u120 Z2791 120),Z4017⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z1091,Z2185,(R u57 Z3116 57)⟩,⟨Z503,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 Z2371 110),Z3645⟩,⟨(R u71 Z749 71),Z1577,Z2645,(R Z3960 u14 14)⟩,⟨Z907,(R u37 Z1873 37),(R u120 Z2837 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,Z948,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z365 71),Z4153,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),(R u60 Z2233 60),(R Z3237 u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1388 u95 95),Z2432,Z3900⟩,⟨Z802,Z1712,(R u120 Z2686 120),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨Z436,Z1222,Z2258,Z3327⟩,⟨Z631,(R Z1442 u124 124),(R u121 Z2529 121),Z3923⟩,⟨Z865,Z1757,(R u101 Z2745 101),Z4003⟩⟩,⟨⟨⟨Z179,Z4105,Z179,Z179⟩,(R Z1046 u5 5),(R u121 Z2106 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z478,(R u121 Z1265 121),(R u101 Z2322 101),Z3500⟩,⟨(R Z699 u94 94),Z1505,Z2594,Z3944⟩,⟨Z891,Z1828,(R u120 Z2795 120),Z4021⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1124 u94 94),(R Z2195 u171 171),(R u57 Z3124 57)⟩,⟨Z515,Z1328,(R u110 Z2375 110),Z3668⟩,⟨Z775,Z1609,Z2650,(R Z3964 u14 14)⟩,⟨Z911,(R u101 Z1889 101),Z2847,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,(R u101 Z1898 101),(R u120 Z2892 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4138 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2220,(R u121 Z3142 121)⟩,⟨Z526,Z1338,Z2389,Z3816⟩,⟨Z788,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u60 Z2661 60),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,Z964,(R u37 (R u7 Z1973 7) 37),(R u121 Z2930 121)⟩,⟨⟨(R u71 Z370 71),(R Z4167 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1194,Z2238,(R (R Z3262 u95 95) u128 128)⟩,⟨Z586,(R Z1393 u95 95),(R Z2486 u128 128),Z3905⟩,⟨(R u1 Z814 1),Z1729,(R u37 Z2703 37),Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4088,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1011,(R u120 Z2056 120),(R u121 Z2977 121)⟩,⟨Z454,(R u120 Z1227 120),(R Z2270 u124 124),Z3382⟩,⟨Z644,Z1447,Z2560,Z3928⟩,⟨Z873,Z1765,(R (R Z2777 u56 56) u62 62),Z4008⟩⟩,⟨⟨⟨Z185,(R Z4112 u62 62),Z185,Z185⟩,Z1058,(R (R (R Z2138 u46 46) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z483,(R u121 Z1276 121),(R u110 Z2362 110),Z3598⟩,⟨(R u7 Z723 7),Z1559,(R Z2619 u179 179),Z3951⟩,⟨Z899,Z1845,Z2804,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4142,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),Z2225,(R u121 Z3150 121)⟩,⟨Z540,Z1358,Z2411,Z3824⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),(R u120 Z2674 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u101 (R u71 Z1999 71) 101),(R u121 Z2934 121)⟩,⟨(R Z410 u137 137),(R u120 Z1212 120),(R u60 Z2242 60),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z596,Z1425,(R u57 Z2497 57),Z3910⟩,⟨(R u65 Z843 65),Z1749,(R Z2722 u181 181),Z3993⟩⟩,⟨⟨⟨Z158,Z4092,Z158,Z158⟩,Z1020,(R u57 Z2070 57),(R u121 Z2981 121)⟩,⟨(R Z462 u14 14),(R u57 Z1242 57),(R u110 (R u101 Z2307 101) 110),Z3388⟩,⟨Z680,(R (R Z1494 u94 94) u95 95),(R (R Z2567 u58 58) u178 178),Z3937⟩,⟨Z878,Z1791,Z2784,Z4012⟩⟩,⟨⟨⟨Z189,Z4118,Z189,Z189⟩,(R Z1072 u69 69),Z2152,(R u121 Z3040 121)⟩,⟨Z493,Z1288,(R u110 Z2368 110),Z3610⟩,⟨(R u71 Z740 71),Z1566,Z2642,Z3955⟩,⟨Z904,Z1868,(R u120 Z2833 120),(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,Z944,(R u101 Z1935 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),(R u60 Z2229 60),Z3211⟩,⟨Z548,(R (R Z1365 u28 28) u155 155),Z2420,Z3896⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R u120 Z2680 120),(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,(R (R Z994 u28 28) u148 148),Z2029,(R u121 Z2938 121)⟩,⟨(R u65 Z422 65),Z1219,Z2253,Z3322⟩,⟨(R (R Z623 u5 5) u14 14),Z1432,(R u121 Z2519 121),Z3919⟩,⟨(R u65 Z856 65),Z1753,(R u101 Z2736 101),Z3999⟩⟩,⟨⟨⟨Z163,Z4102,Z163,Z163⟩,Z1025,(R u121 Z2093 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z472,(R u57 Z1250 57),(R u101 Z2316 101),Z3427⟩,⟨(R u110 Z691 110),(R Z1498 u94 94),Z2591,Z3941⟩,⟨Z882,Z1817,(R u120 Z2792 120),Z4018⟩⟩,⟨⟨⟨Z289,(R Z4128 u62 62),Z289,Z289⟩,(R Z1099 u150 150),(R Z2191 u171 171),(R u57 Z3117 57)⟩,⟨Z509,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u110 Z2372 110),Z3651⟩,⟨(R Z754 u95 95),Z1579,Z2646,(R Z3961 u14 14)⟩,⟨Z908,(R u37 Z1879 37),(R u120 Z2839 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,Z950,(R u110 (R u101 Z1939 101) 110),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),(R Z4156 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1177 u95 95),Z2234,(R Z3258 u128 128)⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1389 u95 95),Z2435,Z3901⟩,⟨Z803,Z1723,Z2689,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1000,Z2052,(R u121 Z2942 121)⟩,⟨Z440,(R u120 Z1223 120),Z2260,Z3328⟩,⟨Z632,(R Z1443 u124 124),(R u121 Z2532 121),Z3924⟩,⟨Z866,Z1758,Z2748,Z4004⟩⟩,⟨⟨⟨Z181,Z4106,Z181,Z181⟩,(R Z1049 u5 5),Z2112,(R u57 Z3012 57)⟩,⟨Z479,(R u121 Z1268 121),(R u110 Z2356 110),Z3521⟩,⟨Z705,Z1511,Z2606,Z3945⟩,⟨Z892,(R Z1839 u164 164),Z2796,Z4022⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,Z2198,(R u121 Z3132 121)⟩,⟨Z519,Z1330,(R u110 Z2376 110),Z3689⟩,⟨Z776,Z1649,Z2651,(R Z3965 u14 14)⟩,⟨Z913,(R u101 Z1890 101),Z2850,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
