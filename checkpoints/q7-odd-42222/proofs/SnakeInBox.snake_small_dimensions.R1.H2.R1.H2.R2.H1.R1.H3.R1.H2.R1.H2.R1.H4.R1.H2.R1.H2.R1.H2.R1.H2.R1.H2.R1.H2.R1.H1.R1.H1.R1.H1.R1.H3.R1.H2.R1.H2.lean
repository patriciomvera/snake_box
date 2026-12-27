import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15301738596) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 7449600047) (lf 972894631594852500) (lf 3227975)) (node (lf 14027202705) (lf 855784546461073558) (lf 139103322218653) (lf 14227767303)) (node (lf 6241361941) (lf 34638576148511) (lf 7583899689) (lf 100067101294636)) (node (lf 99517413531813) (lf 972891882211819716) (lf 16980476124) (lf 13893107776))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 136903762043093) (lf 3408215)) (node (lf 14295441557) (lf 136901614280857) (lf 53332689952801) (lf 10201194520)) (node (lf 6375612447) (lf 140200551833775) (lf 1957999) (lf 100067638165556)) (node (lf 56628540203047) (lf 6241787981) (lf 3178761) (lf 2080835))) (node (node (lf 112710479126669) (lf 3557187619) (lf 136904298930329) (lf 3359083)) (node (lf 118209782210711) (lf 855786745484361882) (lf 1062975421309026468) (lf 105563585773596)) (node (lf 53328528744465) (lf 581699) (lf 13651140118577370775602) (lf 102266795671606)) (node (lf 101716168335525) (lf 1712335) (lf 3522841) (lf 15034081376))) (node (node (lf 2214731785) (lf 99517749035156) (lf 53332555767885) (lf 3187075)) (node (lf 6789122479188201341064) (lf 4362510365) (lf 6913040457) (lf 100066832859176)) (node (lf 123708011454621) (lf 15369674949) (lf 16711876792) (lf 12482797626)) (node (lf 130304007577771) (lf 6107603027) (lf 3195197) (lf 138552693194836)))) (node (node (node (node (lf 1220749) (lf 15435956326) (lf 1220749) (lf 1220749)) (lf 16040468655) (lf 12618104422856248672326) (lf 3195211)) (node (lf 1220629) (lf 136901614297269) (lf 139103053652125) (lf 16643981319)) (node (lf 86322065875085) (lf 106115691405471) (lf 68727060930667) (lf 109962706092076)) (node (lf 125906229469349) (lf 972891882211819656) (lf 17114710206) (lf 125357211287616))) (node (node (lf 11342585993) (lf 97318524526761) (lf 123709622509721) (lf 3162463)) (node (lf 117110136348821) (lf 136901614182553) (lf 1585320401323032608) (lf 123155503644696)) (node (lf 10805829787) (lf 1581121) (lf 139654017433774) (lf 109963242962996)) (node (lf 127005875314855) (lf 14832771277) (lf 3162383) (lf 117661166649416))) (node (node (lf 112711552966797) (lf 3691405331) (lf 9150593986187708924056) (lf 3457393)) (node (lf 1253401) (lf 102816283967642) (lf 1892455) (lf 13892812828)) (node (lf 87046201075363972919820304) (lf 55531042054213) (lf 15168323762) (lf 12214460470)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 3309863) (lf 1695856))) (node (node (lf 5436088337) (lf 34638307581975) (lf 68725718556749) (lf 3416479)) (node (lf 7969822190145161576584) (lf 8389140509) (lf 7584145449) (lf 11274936360)) (node (lf 123708011454609) (lf 98531217821735768159698950) (lf 8389615707) (lf 116560715481146)) (node (lf 130304007577741) (lf 14698586323) (lf 3350935) (lf 126458199326806)))) (node (node (node (node (lf 1613973) (lf 16643981424) (lf 1613973) (lf 1613973)) (lf 12819226791) (lf 118211661586583) (lf 3342673)) (node (lf 46731190542357) (lf 101717107875993) (lf 9298154428528259072156) (lf 92369177608216)) (node (lf 121506572181645) (lf 140200686117047) (lf 68726792429645) (lf 117659287601196)) (node (lf 15369347237) (lf 876623) (lf 3227907) (lf 138551351017536))) (node (node (lf 13490266249) (lf 97318390276241) (lf 123709622493385) (lf 3318163)) (node (lf 30238650343447) (lf 9150418326558640242840) (lf 1859683) (lf 136349643374616)) (node (lf 12819095703) (lf 106115691389089) (lf 1007735) (lf 117659824472116)) (node (lf 126456052433063) (lf 15906480325) (lf 3293455) (lf 136352864600136))) (node (node (lf 647215) (lf 102266796671155) (lf 14832853203) (lf 3252619)) (node (lf 1261025489527685128) (lf 8389140539) (lf 127008828350631) (lf 125354795368476)) (node (lf 106113677910169) (lf 125907840344261) (lf 7986798679) (lf 123157516910646)) (node (lf 828759099802173576) (lf 101553901283135817486237712) (lf 3506485) (lf 16913129596))) (node (node (lf 10805715085) (lf 11437512784544503578646) (lf 123709890977949) (lf 3383707)) (node (lf 120407194837147) (lf 8388976669) (lf 8121098341) (lf 123156577386536)) (node (lf 2617548835) (lf 126458200178887) (lf 2072701) (lf 126456320278586)) (node (lf 1062946280693907596) (lf 1531274456545771588) (lf 3473729) (lf 17047404630)))) (node (node (node (node (lf 188423) (lf 17047683192) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 118761685827734) (lf 3473749)) (node (lf 10537345173) (lf 106115288703129) (lf 12913153249393756454942) (lf 102264782405656)) (node (lf 990878240020267148) (lf 105015911309471) (lf 139104127393965) (lf 11543642156)) (node (lf 30239724216359) (lf 1794255) (lf 3416479) (lf 15301640259))) (node (node (lf 110512261243017) (lf 864788446912512144) (lf 119311307448473) (lf 3440993)) (node (lf 47832447049751) (lf 105015911276715) (lf 6778560549) (lf 94568469331996)) (node (lf 53330676293663) (lf 106115624206496) (lf 1007667) (lf 12080513076)) (node (lf 3288670247) (lf 663631) (lf 3375385) (lf 14228774996))) (node (node (lf 1433759) (lf 101716973740181) (lf 1810525) (lf 3449251)) (node (lf 119307280507017) (lf 3959791645) (lf 127008761233574) (lf 138548935098396)) (node (lf 106113677893785) (lf 15369576645) (lf 25233924214) (lf 136351656640566)) (node (lf 12483674283) (lf 1008921229322191048) (lf 3473719) (lf 123159530176596))) (node (node (lf 11879456905) (lf 855785096552530086) (lf 123709890928845) (lf 12080021511)) (node (lf 119859250970779) (lf 35738356244535) (lf 8120999977) (lf 136350717116456)) (node (lf 55528894275619) (lf 5436416009) (lf 16980476124) (lf 17047175226)) (node (lf 3288719399) (lf 121510599237829) (lf 3178821) (lf 136354475212896))))) (node (node (node (node (node (lf 1220745) (lf 136354743648356) (lf 1220745) (lf 1220745)) (lf 11879702699) (lf 990909030104334484) (lf 3342663)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 139103053717709) (lf 14362001415)) (node (lf 88521223397525) (lf 11732417495893935505438) (lf 8120770601) (lf 102266124582956)) (node (lf 11611218085) (lf 7969930299079227113608) (lf 2089198) (lf 116561118134336))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 119311441764505) (lf 3424599)) (node (lf 117110136316053) (lf 106115288604825) (lf 1585320401457348688) (lf 13892780056)) (node (lf 4228112407) (lf 140200551833759) (lf 62129856929839) (lf 102266661453876)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 3211529) (lf 13422420040))) (node (node (lf 112711552868493) (lf 3557187603) (lf 136903761928345) (lf 3285391)) (node (lf 100066162573463) (lf 104466155454634) (lf 125909249589412) (lf 10469531676)) (node (lf 53330676293657) (lf 680003) (lf 1859795) (lf 105565330604086)) (node (lf 92919941079177) (lf 1695943) (lf 3195163) (lf 15301640271))) (node (node (lf 3288473609) (lf 101167217803412) (lf 68725987057749) (lf 3219847)) (node (lf 7969714099905612644488) (lf 8389140533) (lf 6913040425) (lf 102265856147496)) (node (lf 106113677861009) (lf 1630279) (lf 16711876792) (lf 109963645616186)) (node (lf 95119232770189) (lf 5704933395) (lf 3244349) (lf 17047388244)))) (node (node (node (node (lf 1351821) (lf 136354877866086) (lf 1351821) (lf 1351821)) (lf 11745452199) (lf 12618104422856248672278) (lf 3244363)) (node (lf 46730922074131) (lf 106115288719529) (lf 9298167940976811344076) (lf 16912449543)) (node (lf 121506572230805) (lf 140200686117051) (lf 68727060930661) (lf 11543371820)) (node (lf 15369314469) (lf 972891882211803272) (lf 17114710206) (lf 126456722931776))) (node (node (lf 13490069641) (lf 106114751783085) (lf 136903762043081) (lf 3211615)) (node (lf 14295670933) (lf 7084382990303170461848) (lf 123709823844512) (lf 125354526933016)) (node (lf 12819112095) (lf 4362592289) (lf 7584194641) (lf 12080242740)) (node (lf 127005875364007) (lf 15906513101) (lf 3211535) (lf 123158724870216))) (node (node (lf 647185) (lf 12282405043) (lf 1794139) (lf 3482023)) (node (lf 13745439023113) (lf 4362559541) (lf 6912794663) (lf 116558702215196)) (node (lf 88521357631641) (lf 55531042086981) (lf 8121147495) (lf 13893025846)) (node (lf 828759099802173604) (lf 53331750395921) (lf 3178801) (lf 16643981391))) (node (node (lf 5436219409) (lf 65425170161687) (lf 68725718556701) (lf 3441021)) (node (lf 7969822190145161560200) (lf 3557138461) (lf 8121016393) (lf 13892911144)) (node (lf 8265006124671624773784) (lf 127008023060679) (lf 8389615675) (lf 117660227125306)) (node (lf 130303739076749) (lf 14698602707) (lf 3375425) (lf 14362214486)))) (node (node (node (node (lf 1613989) (lf 16912449648) (lf 1613989) (lf 1613989)) (lf 16040452263) (lf 118761685926086) (lf 3375445)) (node (lf 46732801155093) (lf 136901614297257) (lf 9298167940976408625308) (lf 94568200896536)) (node (lf 720662262378037388) (lf 140200686117039) (lf 139104127590605) (lf 123156845821996)) (node (lf 15369412773) (lf 12175328519692063703106) (lf 3252619) (lf 17047224384))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 136904298930389) (lf 3342687)) (node (lf 47830836387863) (lf 9150449853405433495704) (lf 15504023779) (lf 138548666662936)) (node (lf 855771900802187414) (lf 869299194036617376) (lf 974931) (lf 123157382692916)) (node (lf 1384489) (lf 15906611405) (lf 3326223) (lf 138551887888456))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 14832853147) (lf 3375481)) (node (lf 1261025489527668744) (lf 3959857197) (lf 131407143297191) (lf 126454307012636)) (node (lf 123705863954585) (lf 13758963909) (lf 7986798647) (lf 125356540198966)) (node (lf 828759099802157192) (lf 114912724066449) (lf 3522869) (lf 2080847))) (node (node (lf 11879456909) (lf 11437512780695877238806) (lf 139103053766869) (lf 10469212167)) (node (lf 120409073885339) (lf 11658900736126495326236) (lf 7584129097) (lf 125355600674856)) (node (lf 2886000675) (lf 1646665) (lf 8389615709) (lf 12483166266)) (node (lf 1062944631225090188) (lf 1531274456545771540) (lf 3506497) (lf 125359358771296)))) (node (node (node (node (lf 319495) (lf 17047715964) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 118211594469526) (lf 3490133)) (node (lf 99516339658901) (lf 136902151184565) (lf 12913148743045081579550) (lf 105563317338136)) (node (lf 990879889489035404) (lf 140200551866551) (lf 138554371768524) (lf 136350985551916)) (node (lf 56628540153895) (lf 14631420108) (lf 3449251) (lf 917571))) (node (node (lf 10537279629) (lf 1466419) (lf 136903762026649) (lf 3490145)) (node (lf 100615985504407) (lf 105015911276699) (lf 59930162274341) (lf 98966515908636)) (node (lf 35736342732825) (lf 869299194036617376) (lf 811091) (lf 136351522422836)) (node (lf 2751782921) (lf 647239) (lf 3408153) (lf 14362001487))) (node (node (lf 1695903) (lf 101716973625493) (lf 53332555817045) (lf 3473785)) (node (lf 119309428007061) (lf 8389091373) (lf 130857387475110) (lf 17046929436)) (node (lf 123705863938201) (lf 125908377247941) (lf 2040024) (lf 138550679928886)) (node (lf 1417261) (lf 941365585509941392) (lf 3506487) (lf 125358553464916))) (node (node (lf 14026940553) (lf 855785096552530070) (lf 123709890928797) (lf 12214255623)) (node (lf 1286173) (lf 35738356211759) (lf 6778593321) (lf 138549740404776)) (node (lf 29140078370853) (lf 12101424440460528091144) (lf 2072812) (lf 12885450816)) (node (lf 4228259887) (lf 121510599237781) (lf 3195205) (lf 138553498501216))))) (node (node (node (node (node (lf 1351817) (lf 138553766936676) (lf 1351817) (lf 1351817)) (lf 11879702695) (lf 990910679573102740) (lf 3424585)) (node (lf 1543675923) (lf 101717107974313) (lf 121510330736797) (lf 15033171975)) (node (lf 88521223397517) (lf 106115691405495) (lf 109412288176133265261609002) (lf 105564659515436)) (node (lf 125905692598437) (lf 936859236700815496) (lf 17114710206) (lf 117660629778496))) (node (node (lf 9740205152083120300038) (lf 91880723694654925561987088) (lf 123709622509769) (lf 3490135)) (node (lf 12147990677) (lf 136902151184553) (lf 1585320401457348640) (lf 116558433779736)) (node (lf 6375596055) (lf 7084410014100092207262) (lf 140203773452463) (lf 105565196386356)) (node (lf 100617059377319) (lf 5167947789) (lf 3227913) (lf 13893173320))) (node (node (lf 11611119757) (lf 3959873587) (lf 8265118743802991411352) (lf 3375473)) (node (lf 117658348617879) (lf 104466155454618) (lf 1062975421309026468) (lf 109961632350236)) (node (lf 53330676293649) (lf 1613893) (lf 1859763) (lf 12214362166)) (node (lf 101716168335497) (lf 1958095) (lf 3178785) (lf 15302516836))) (node (node (lf 5435957257) (lf 1499191) (lf 53332555767837) (lf 3375485)) (node (lf 7969822190145161576596) (lf 4362444829) (lf 8121098343) (lf 105564391079976)) (node (lf 123705863905425) (lf 56630687899719) (lf 16711876792) (lf 12482895930)) (node (lf 130303739125925) (lf 5839151123) (lf 3277117) (lf 123159664394326)))) (node (node (node (node (lf 1613965) (lf 138553901154406) (lf 1613965) (lf 1613965)) (lf 12819226795) (lf 12618104419007622332438) (lf 3342667)) (node (lf 46732801122323) (lf 106115288719513) (lf 8265136760400524181660) (lf 2080775)) (node (lf 121506572230797) (lf 106115691372719) (lf 68727060930637) (lf 13892943916)) (node (lf 12148121765) (lf 647245) (lf 3162371) (lf 12885819456))) (node (node (lf 11342651529) (lf 106114751783081) (lf 119311441666201) (lf 3244383)) (node (lf 1237015) (lf 9150449853405433594024) (lf 123709823778976) (lf 126454038577176)) (node (lf 10671579287) (lf 1441187619047604256) (lf 62129722499121) (lf 13893009460)) (node (lf 100067236446375) (lf 14027432077) (lf 3244303) (lf 125357748158536))) (node (node (lf 385055) (lf 12550840499) (lf 6376104027) (lf 3359091)) (node (lf 1261025489527685140) (lf 4362559533) (lf 131407143526599) (lf 117658213859356)) (node (lf 106113677910173) (lf 11953940561512800755778) (lf 8121147479) (lf 116560447045686)) (node (lf 792726454291169416) (lf 62128917192777) (lf 3375413) (lf 16644694136))) (node (node (lf 82209907429036952849055752) (lf 11437260579116744491030) (lf 123709890978005) (lf 3506557)) (node (lf 10404368998033204142098) (lf 8389042221) (lf 8121016361) (lf 116559507521576)) (node (lf 8265006124671624741008) (lf 117661570236615) (lf 8255266875) (lf 123157785346106)) (node (lf 792728653582860428) (lf 119861130461395) (lf 3408193) (lf 136353804124246)))) (node (node (node (node (lf 882795696851353736) (lf 2080880) (lf 882795696851353736) (lf 882795696851353736)) (lf 16040583343) (lf 118761685926038) (lf 3391829)) (node (lf 46732801187861) (lf 136901614297241) (lf 53332690034775) (lf 98966247473176)) (node (lf 990879889489084564) (lf 140200686117023) (lf 139104127590573) (lf 125355869110316)) (node (lf 1368103) (lf 1695949) (lf 3326211) (lf 14227767363))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 123709622493337) (lf 3375457)) (node (lf 47832447000599) (lf 1531963) (lf 15436906723) (lf 17046896664)) (node (lf 1318945) (lf 106115624272048) (lf 974899) (lf 125356405981236)) (node (lf 22542605918217) (lf 14832738445) (lf 3522833) (lf 17047289928))) (node (node (lf 1302673) (lf 1387137825643986964) (lf 14698569883) (lf 3408249)) (node (lf 88520954929289) (lf 3959857181) (lf 130857387704518) (lf 10469900316)) (node (lf 123708011454623) (lf 125908377215173) (lf 7986667575) (lf 126456051843126)) (node (lf 102816082665643) (lf 123709085556881) (lf 3359031) (lf 2080975))) (node (node (lf 14026940557) (lf 11437512784544503480342) (lf 121510733455517) (lf 11274616839)) (node (lf 102265185861787) (lf 11658900732827557789724) (lf 7584129065) (lf 126455112319016)) (node (lf 1351717) (lf 40136939708425) (lf 8389501021) (lf 136351925076026)) (node (lf 1062946280693858444) (lf 1531270608053633044) (lf 3522881) (lf 126458870415456)))) (node (node (node (lf 581639) (lf 62126769446957) (lf 123709622509781) (lf 3539285)) (node (lf 117108525703317) (lf 101716973658265) (lf 1843297) (lf 10201096216)) (node (lf 2214846487) (lf 140200551866543) (lf 130307430383788) (lf 138550008840236)) (node (lf 30239724199971) (lf 1679437) (lf 3514795) (lf 16643981379))) (node (node (lf 11611021453) (lf 3691421747) (lf 136904298930377) (lf 3514795)) (node (lf 118208171548823) (lf 105015911211163) (lf 129757741859012) (lf 100066027552796)) (node (lf 53328528777241) (lf 106115221553312) (lf 811059) (lf 138550545711156)) (node (lf 2751766537) (lf 778319) (lf 3424537) (lf 14362992726))) (node (node (lf 113261375897744) (lf 101167217918116) (lf 68725987057755) (lf 3506553)) (node (lf 119309428072601) (lf 8389091357) (lf 7584145509) (lf 94569274638376)) (node (lf 106113677893777) (lf 14295867589) (lf 2039992) (lf 17047142454)) (node (lf 97318390292645) (lf 1728595) (lf 3522871) (lf 14227996756))) (node (node (lf 11879587985) (lf 828762948696850582) (lf 139103322218701) (lf 12482723847)) (node (lf 2214830101) (lf 35738356211743) (lf 8121098313) (lf 17047027752)) (node (lf 55528894308389) (lf 119310502125765) (lf 2072796) (lf 109964048269376)) (node (lf 3154468903) (lf 990910679573217476) (lf 3342661) (lf 17047486560))))) (node (node (node (node (node (lf 1613961) (lf 17047519332) (lf 1613961) (lf 1613961)) (lf 12819243183) (lf 1761367) (lf 3162443)) (node (lf 3422724115) (lf 101717107974297) (lf 139103053717661) (lf 15301640199)) (node (lf 121506840682651) (lf 106115691405487) (lf 1941613) (lf 11543273516)) (node (lf 12148088997) (lf 972888033719779464) (lf 2089150) (lf 123158187999296))) (node (node (lf 10268844169) (lf 91882494582086001678942224) (lf 136904298930391) (lf 3539287)) (node (lf 14295474325) (lf 136902151184537) (lf 1585320401457250336) (lf 117657945423896)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 131407076245678) (lf 12080144436)) (node (lf 127005338443943) (lf 14027432133) (lf 3326217) (lf 116561655005256))) (node (node (lf 13758603405) (lf 3691405347) (lf 9150593986187843141784) (lf 3408241)) (node (lf 117659959279767) (lf 104466155389082) (lf 129757741613220) (lf 10469629980)) (node (lf 87045020344130017658339344) (lf 46734412161093) (lf 1728691) (lf 109963377180726)) (node (lf 97318121808009) (lf 1712209) (lf 3227943) (lf 917583))) (node (node (lf 3288604689) (lf 34638307680295) (lf 68725987057693) (lf 3391869)) (node (lf 7969822186296669536392) (lf 8389140525) (lf 7584145481) (lf 109962437656616)) (node (lf 123708011454617) (lf 98531217785703672605851654) (lf 8389615723) (lf 13893058618)) (node (lf 130303739125901) (lf 14430150867) (lf 3277119) (lf 125358687682646)))) (node (node (node (node (lf 1351829) (lf 17047535718) (lf 1351829) (lf 1351829)) (lf 16040452267) (lf 12618104422856248573974) (lf 3178833)) (node (lf 29139004497941) (lf 136902151184567) (lf 9298167940976811344028) (lf 85772107743256)) (node (lf 121506840682645) (lf 106115691372703) (lf 68727060930605) (lf 116559775957036)) (node (lf 125906229502117) (lf 745551) (lf 3195139) (lf 136352327729216))) (node (node (lf 13490135177) (lf 106114751766697) (lf 136903762043033) (lf 3277151)) (node (lf 30238247673875) (lf 9150449853405433594008) (lf 123709555343520) (lf 10201464856)) (node (lf 12819095707) (lf 106115691389105) (lf 13577312605488510795824) (lf 116560312827956)) (node (lf 126455515512999) (lf 14832738501) (lf 3260687) (lf 13422690376))) (node (node (lf 647199) (lf 12550856883) (lf 6376087635) (lf 3506547)) (node (lf 1261021641035644936) (lf 4362559517) (lf 131407143526567) (lf 123155772080156)) (node (lf 123705863954589) (lf 117111747322053) (lf 8121147447) (lf 117659958689846)) (node (lf 828755251310133384) (lf 62128917192721) (lf 3391797) (lf 16912449615))) (node (node (lf 9731940489) (lf 11437512784544503578662) (lf 139103322218715) (lf 3539325)) (node (lf 102815008792731) (lf 8389042205) (lf 6912811049) (lf 117659019165736)) (node (lf 8265006124671490523280) (lf 126457663258823) (lf 8255135803) (lf 125356808634426)) (node (lf 1062946280693907620) (lf 1744981) (lf 3440961) (lf 138552827412566)))) (node (node (node (node (lf 73735) (lf 138555109113976) (lf 73735) (lf 73735)) (lf 1450033) (lf 972895731106496662) (lf 3424597)) (node (lf 10182836931263069331474) (lf 106115288703145) (lf 53332690001951) (lf 100065759117336)) (node (lf 990879889489084556) (lf 105015911309487) (lf 130307497500845) (lf 126455380754476)) (node (lf 30239321546787) (lf 1794253) (lf 3350935) (lf 14362001475))) (node (node (lf 110512261177481) (lf 797232803100295312) (lf 136903762026697) (lf 3408225)) (node (lf 47832446984211) (lf 94905178124557991190806554) (lf 1876069) (lf 92369446043676)) (node (lf 35736342749209) (lf 106115624272032) (lf 1007699) (lf 126455917625396)) (node (lf 2751782949) (lf 8707854109071898083468) (lf 3326229) (lf 14227767375))) (node (node (lf 1433745) (lf 101716973740197) (lf 120960977617050) (lf 3424633)) (node (lf 119307817394327) (lf 8389091381) (lf 130857387704486) (lf 136349911810076)) (node (lf 88521223381137) (lf 14295834821) (lf 2039929) (lf 12214730806)) (node (lf 11678351531) (lf 123709085524113) (lf 3408183) (lf 117661971955796))) (node (node (lf 10805715081) (lf 105015642742935) (lf 139103053766813) (lf 11543085063)) (node (lf 119857371906203) (lf 1564735) (lf 8121000009) (lf 11275206696)) (node (lf 29139809902627) (lf 44535120437257) (lf 1711436586065690716) (lf 138550948364346)) (node (lf 1433647) (lf 1531274456545656852) (lf 3547567) (lf 15033303136)))) (node (node (node (lf 1122313) (lf 35737416572945) (lf 119311441764553) (lf 3359063)) (node (lf 12147957909) (lf 136901614280873) (lf 53332690051105) (lf 109961363914776)) (node (lf 4228128799) (lf 140200551866527) (lf 138554371571884) (lf 17047060524)) (node (lf 56628540137507) (lf 5436448837) (lf 3547567) (lf 16912449603))) (node (node (lf 95118293082253) (lf 3959857203) (lf 123709622395033) (lf 3539297)) (node (lf 118209782161559) (lf 102816351084699) (lf 129757741858980) (lf 102265050841116)) (node (lf 35736342700049) (lf 565315) (lf 679987) (lf 17047126068)) (node (lf 97318121824421) (lf 909391) (lf 3490073) (lf 15033172047))) (node (node (lf 1187857) (lf 101167217918100) (lf 68725718605909) (lf 3539321)) (node (lf 119309428007049) (lf 4362510381) (lf 8121016421) (lf 98967321215016)) (node (lf 123705863938193) (lf 15369609413) (lf 16711876792) (lf 105565599039546)) (node (lf 97318390292621) (lf 5839167571) (lf 3359035) (lf 136353669906516))) (node (node (lf 14027071633) (lf 855785096552431766) (lf 123709890863261) (lf 12885426183)) (node (lf 6241394717) (lf 34638576148527) (lf 8121098281) (lf 98967589650476)) (node (lf 55528894341157) (lf 110514274869385) (lf 16980476124) (lf 12885549120)) (node (lf 4228243495) (lf 990910679573217428) (lf 3211591) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20763a984f10ead 0x9c240fc35507f9 0x125c17e840b0a7e 0x12241cd48218172) (w 0x2d4206482388ee 0x1582413c555104b 0x58419c4829853e 0x57c0a7805c9057)) (q (w 0x20be15e81f0905b 0x172e2d486610b95 0x1954418c6690b9d 0x1644328860a9067) (w 0xc9241ac0010726 0xe6a41bc05500ae 0x185241cc46f08fa 0x2b4138483b8cd2))) (q (q (w 0x11cc241839a907b 0x17d62cf85f4907f 0x164600085930b21 0x14c2c786630b55) (w 0x19642f745938002 0x1752421c6571083 0xa7c2ae48458ce2 0x2126144855c908f)) (q (w 0x157a425c8450ca5 0x19a4333484d8876 0x21460ec81f0909f 0xfd22cec59d0c35) (w 0x5a402e4853868a 0x165c2d9485582aa 0xfc0fa459780a6 0x215e05482608b67)))) (q (q (q (w 0x168242cc0ef0589 0x14c01285a90cc2 0x1936326854090b7 0x174242ec16500b9) (w 0xc442c3485f8b3a 0x218e33485ba90c3 0xf9c20948658b9e 0x21a62cf85d290cf)) (q (w 0x21ae23f84710735 0x195a436c4b309ad 0x92c13d486f8cb2 0x17762cf85dc90e3) (w 0x2132439c6690c6d 0x18f431d48758542 0x161a43bc5f30c77 0x121c2be487985ee))) (q (q (w 0x21f641f857c90f7 0x9e413e81310189 0x22061d9851e90ff 0xe4c2d586630c11) (w 0x19c42dc488380a6 0x221e06688858baa 0x157a444c3fb0af9 0x1514261488b8842)) (q (w 0x110c21687ec911b 0xa8414e86f8911f 0xaa4151878e9123 0x110c21c87de9127) (w 0xaa414e873a912b 0x22662218564912f 0x160244dc1810e29 0x20ec32a489d8a2a))))) (q (q (q (q (w 0x22860c281cc913f 0x1e32451c5150af5 0x722452c719045e 0x229e1178181052e) (w 0x12a4439c8730c29 0x170e33185c29153 0x1362455c46507ed 0x210c19648ad86d6)) (q (w 0x22be1ef83f49087 0x12a42cdc59b0c71 0x22ce1f483fe9163 0x1dbc45ac30b0b0d) (w 0xc2c16248b7900e 0x22ee116805c9173 0x22f6103812b00b9 0x69445fc30d04fd))) (q (q (w 0x230e184805c9183 0x1612462c23d04dd 0x8f412a48c78622 0x232e1aa84c29193) (w 0x74a466c4370ac9 0x162a467c22f0302 0xdac20b48d189a6 0x234e2c387fc882f)) (q (w 0x15e246ac1a9039d 0x130a46bc3b1075e 0xdac37748d98966 0x236e2a5854d0dea) (w 0x63c46ec515097d 0x238625984bc91bf 0x1c72471c20d00b9 0x1aca472c2df05c6)))) (q (q (q (w 0x10dc2ad48e785c6 0x23ae0d2805c91d3 0x12a2476c30504f5 0xc5402e48ef88c6) (w 0x23ce19b88f18626 0x23d616f82cb0e05 0x1b6247bc54d0ab1 0x754163487d90fa)) (q (w 0x153c2ac48f980ba 0x23f6240857c91f7 0x23fe21c809d01c5 0x9ea480c2a91131) (w 0x11642be49038636 0xb2409588e2920b 0x241e09488e3858a 0x230a484c22d0669))) (q (q (w 0x8a40f648c3860e 0x232441985589217 0x93c18c827a9067 0xf142c487d4921b) (w 0x243e077805c8b13 0x3bc084890b00b9 0x242e32a85588213 0x13943c645998b32)) (q (w 0x244e29985589223 0x17248ac31b0f25 0x1f5248bc31d063e 0x21a446449198616) (w 0xb4c380491b8c3a 0x4ac469491d8e82 0xb9c38948d382a6 0xb343bb491f8ff6)))))) (q (q (q (q (q (w 0x248e18b82c29243 0x106a304c6090725 0xd5425e492586d6 0x233e14b88ce924f) (w 0x248a487c1d5121d 0xc64162492383aa 0x248c02e892981de 0x185e32c86169257)) (q (w 0x5f4401492d8cd6 0xf7c205492f8e76 0x18c030832c9263 0x5ac02a816e80c7) (w 0x105c2a184d882d7 0x2fc20b416f86d6 0x181c33085f8882f 0x82402e4607869a))) (q (q (w 0x284200420980fa 0x24d627286d49267 0xfac20949378da6 0x6a447d86bc9273) (w 0x1b4435b84b309b2 0x24dc36a84f109fe 0xdac47b86cc926f 0x24dc36a84e50da6)) (q (w 0x134e26981cc926f 0x24ee0c583610985 0x24dc36284fd0da9 0x24f625988ca926f) (w 0x17249fc3e90805 0x190c2f3494180fa 0x93412e45e78b5e 0x2516151833a9287)))) (q (q (q (w 0xe6a4a3c45301ed 0xc1416249498766 0x19c430f494b849e 0x24fe239893e8c3f) (w 0x253600c801b04e5 0x21724a7c4b31159 0x1c261415382a6 0x156a42ec18b039e)) (q (w 0x21042de4951885e 0x254e1ac84c29083 0x7624aac63d0b7d 0xbfc13749578416) (w 0x1240fa49598332 0x257606a81c892b7 0x9524afc09307e9 0xa4413d496182ea))) (q (q (w 0x152c4074963817e 0x259e01180d292cb 0x259a4b4c34507ed 0x10bc2af496b827a) (w 0x25be1a483f692db 0x3324b8c1430199 0xed40fa449f893e 0x218e431861492e7)) (q (w 0x1d72305c60b0725 0xf3425449758a9e 0x21de43b84a892ef 0x9824bcc09112d5) (w 0xa6c2ae497b831e 0x25fe28c895a92fb 0xce24c0c04903e5 0x2a412f4983846e))))) (q (q (q (q (w 0x2136153884c930b 0x17022d5c5ab00a5 0x19642de459f8b3e 0x261e31c89768b7b) (w 0x14a4c4c13d0951 0x89611285cb8b96 0x8cc4c5c22b00b9 0x2d42aa8270931b)) (q (w 0x2646056841a931f 0x264e12a853f07e5 0x23222e7c5cf0c2a 0x2bc2c9499582fa) (w 0x14dc1f949978162 0xdac49c839a9333 0x267623183f29337 0x7224cfc039070d))) (q (q (w 0x34c12a801f02ea 0x268e04980d29343 0x195a4d2c6390951 0x21ec40d48b19162) (w 0x206c1718792934f 0x121423a839a9353 0x26b616887789357 0x26be200854704c1)) (q (w 0x15f24d5c7d51355 0x1f5416786db1046 0x16662cc86669363 0x1cfa333c2ed0e3d) (w 0x20e42be49b385c2 0x19742ac49b58faa 0x20522dfc5bf0c7a 0x26e637e89b789fe)))) (q (q (q (w 0x156a4ddc23d04e5 0xa2443849bd887a 0x26fe126826090e3 0x206a4e0c97d0e7d) (w 0x130c40349c385de 0x271e17786da938b 0x1e4a306c60d0725 0xa5c13149c985d2)) (q (w 0x273610e88149397 0x98a4e7c85f07e5 0xa2c46049d1853e 0x166e2cd86229183) (w 0x227c1f84623894a 0x169632885a493a7 0x33a4eac0af019d 0x163400049d7816a))) (q (q (w 0x55c08d458d8cc2 0xc6c2c349d9807e 0x27760d4894e93b7 0x123a4efc1a904fd) (w 0x135a247c493072e 0x1032249c1a70a4a 0x14dc1f849e187be 0x1ab44ee869e93c7)) (q (w 0x279616b86e293bb 0x187c32949e78616 0x27ae478858693d3 0xf5c25749ed87ae) (w 0xc84191805c93df 0x10542a3827c93e3 0x22ee11a88ba93e7 0x1e324fac8610d35))))))) (q (q (q (q (q (q (w 0x27b425749f789fe 0xc3c186805c93db 0xebc1d4838093f3 0x10fc1b5899b13f7) (w 0x27f622884129337 0x10b41b589fb0916 0x5640b3848e93f7 0x9e405d88ea93ff)) (q (w 0xf7c1f948eb84f6 0x2446488878a9403 0x13024cdc99b13f5 0x2362260c1850966) (w 0x13c43c489fb830a 0xf7c1f883450f1a 0xfbc2b8899b0f0a 0xbb4382878108b2))) (q (q (w 0x195433486151222 0x24463a1854f0ab2 0x15dc4cdc507098d 0x14dc1a287891407) (w 0xfcc1fb81750972 0x244434d80931192 0x19a433585d30c2a 0x197c32a86590bee)) (q (w 0x153c22c85590cae 0x14dc2bb49118e86 0xf7c4e98558940b 0x281e425855893a7) (w 0x1b92504c36b0825 0x24464888a0b93ee 0x1dca506c0ad04e5 0xa8c19e4a0f8ad6)))) (q (q (q (w 0x27b621289ec9423 0x1afa509c1350671 0xc2c19c4a1590d6 0xed401f8490942f) (w 0x230c3bc4a198106 0x15342a7874e9437 0xe541cc848a943b 0x288622982c4943f)) (q (w 0x288e22980450225 0xed4089890f03e1 0x287c2478a230916 0x28941d9848a944b) (w 0x264512c48f1446 0xc2c38f4a27891e 0x28ae28385769453 0x5d429b8a2d83ea))) (q (q (w 0x22408885cf07e6 0x195c32c866b08b2 0x28be32a86690c2a 0x2894083814d11f1) (w 0x1dba47cc48f143e 0x15dc28384bb098e 0xfdc0ba8537068a 0x1d04049883307e6)) (q (w 0xb5c51788f90d32 0x1964334866b0c2a 0x11642ac86570caa 0x28962b883ef091e) (w 0xcca518c50703e9 0x28ce0ae80370562 0x123c517ca2f0ab1 0x282251ac57107de))))) (q (q (q (q (w 0x152c50e8755085a 0x114c0898a350a9e 0x20c1d4848b08a2 0x27fc1198035007e) (w 0x28d62b883ef091e 0x28de47882d71435 0x28d42b883ef143e 0x16be32185ae9473)) (q (w 0xc0e18185e700a5 0x28e42f3c9ff0671 0x190e488857107de 0xb1c0ef80990225) (w 0x13fc3714a3b81de 0x28ec51fc773147b 0xfbc50f848f00ba 0x172520c2d70ae2))) (q (q (w 0x8ac5204a439476 0x28e451a8643045e 0x15c41f7891113fe 0x15c41f785e68c87) (w 0x28d627f86dc8bcf 0x28a451a82a3066d 0x190c38c82d70e06 0xfbc176891113fe)) (q (w 0x20bc42846438ae2 0x44c229848b0766 0x574119803f145e 0x15c41f7848f00ae) (w 0xb5c478877890a3 0x287c4288a369453 0x122a51ac57107de 0x44c04184530752)))) (q (q (q (w 0x8cc01f8a33145e 0x123c2ab825302ba 0x2894519c57107de 0xac419b4a25946a) (w 0x94c5128a39845e 0x2892520ca350aae 0x28cc520814d1316 0xfbc50f848f146a)) (q (w 0x444511498b8ae2 0xebc09a81f50916 0x1b8426388ef045e 0x2074295850702ea) (w 0x17442bb825509fe 0x19a431e86370cda 0x24c1f986150c36 0x153c3ab87510d2e))) (q (q (w 0x262c29a85310a66 0x15c41f7848f08b2 0x143430383928c37 0xf842bb84bb0a12) (w 0x18541f983f70a6e 0x20cc32c86690cd6 0x23ec04986570caa 0x1c0438c86930a9e)) (q (w 0x190c30d87070e16 0xbb4488837308b2 0x10fc4ff89ee8727 0x181e1e084ae8977) (w 0x27fc30388f11435 0x15c41f784bb087e 0xe6424844bb85ae 0x1f544614395872a)))))) (q (q (q (q (q (w 0xdac20c43998616 0x186e16b87788923 0x15c41f78395146d 0xbbc16b86be872b) (w 0x12ee25d85e68c87 0x230c336c2d71429 0x15c41f789ff0c0e 0x27fc521498b887e)) (q (w 0x3ec4c5857107de 0x19b425d822b0466 0x27fc21f860701f6 0x271a303c57107de) (w 0x8cc30383950b0e 0x1d2c4f643958976 0x12ee2a78a1d12ea 0x1ae2303c70d10d5))) (q (q (w 0xe54303866d85de 0xf5c01b8a18872b 0x181c461882a8c0f 0xe024c5c47102c2) (w 0xf7c1a287bd084a 0x19a430a83f307ee 0x1a8c04985590caa 0x20aa1c0c3c10786)) (q (w 0x181c1c0898b1452 0x11c422c83ef0ae2 0x13fc375438182c2 0xac419e46078f92) (w 0x155c12983810f7b 0x181c435438182c2 0x21aa1c0c381045e 0x131c36846078e96)))) (q (q (q (w 0xd142bb85070a16 0xfcc1fb81750a6e 0x24c33586150b9e 0x1a3c36a86590cd2) (w 0x156417786570caa 0xe0622c83811317 0x12ec17781610d79 0x21ac4c544bb8a9e)) (q (w 0xe5425d83810e1a 0xbb422c89110726 0x16a433085c48703 0x51e02981470727) (w 0x280a1cac4fd0f19 0x12ee0ba8537068a 0xe041cac3950ef9 0x287c42888c29223))) (q (q (w 0x2862428c57107de 0x288c24583a9004e 0x123c51789ff144e 0x262e488857107de) (w 0x122c1d9818312b5 0x5741998a230562 0x155c129885111f2 0x15c41f7848f145e)) (q (w 0x290a4c5c9111316 0x8ac2478a1f10a2 0x15c41f789ff0466 0x1740a6833690a3) (w 0x28d415882330456 0x94c4c5822f10a2 0xfbc50f848f0aae 0x14a247c9110ae2))))) (q (q (q (q (w 0x13f43b943938726 0xe0416b848f0ec6 0x1d1c27e8756891f 0x123e247854f0702) (w 0x43e0ae810f11f1 0x1c0c382830b0bcd 0x22922f3c2ed05ae 0x140c36e485189fa)) (q (w 0x1c2433385e710a2 0x12ec1fb45e785da 0x24c41984bb933a 0x19ac30a85e70d26) (w 0x13dc32c86690e2a 0x153c47d86570caa 0x123c38087130e12 0x123e1c082ed08b2))) (q (q (w 0x27fc50b87d510d5 0x28ea2f3c57107de 0xfbc4ff805d1186 0x1f54119822b0ae2) (w 0x1b6a2f3c8b50bce 0xbbc2f38667916a 0x20ce3b38a148bcf 0xbbc488848f0bce)) (q (w 0x1e9443545e785ae 0x214617786bc8f4b 0x266c3e246078c0e 0x14dc1a283490aee) (w 0x173c1f983f702ea 0x185443586a30126 0x195432c86690cd6 0x153c22c85590cae)))) (q (q (q (w 0x266c36847a58f4a 0x18541fb83450692 0x116404985cf02ea 0x18541f985370aee) (w 0x196433480930cd6 0x195c32a868f0d8a 0x1e942a7855905de 0x11642f38381091e)) (q (w 0x20521c0c48f0c0e 0x21ac24745e7916a 0x19b417683810e1a 0x28621c0c2ed0702) (w 0x52247c1f5000a 0xea424781dd00f2 0x42c086848b075e 0x24ac5108949020e))) (q (q (w 0x287c18d82c3058a 0xfbc1c08793049e 0x93c495410d8ae2 0x123e16b875e8917) (w 0x273c12a410d821a 0x19542ac85350a66 0xce22e7c5cf0cd2 0x15c41f78305021e)) (q (w 0x181e0be8800821f 0x287c08782331255 0x19b62b883ef049e 0x186a3d2c0930b9d) (w 0xb5c3b947c58622 0xe04086866d11f3 0xa2c16b8a3c8cdb 0x43c3e283351223)))))))) (q (q (q (q (q (q (q (w 0x43e336810d0702 0x15c41f78a1f0915 0x244419b47c58466 0x1744fc87c5029a) (w 0x8ac2b883ef143e 0x434336810f0466 0x1e04435410d8702 0xc443bc410f821a)) (q (w 0xa3419e466d860a 0x20ac16b866c8f8b 0x24463b3805c8cdb 0x252618887d513f1) (w 0x21aa4c5c0bf0831 0x19b411989490b12 0x4361c0810d021e 0x434087c2ef0d81))) (q (q (w 0xecc1da81f08b13 0x19b645a89c6876b 0x190a435c0c104f5 0x43608685890cda) (w 0x1c142c4c8610e3d 0x4361768381021a 0xe6a1c0c9170f25 0x45408d80f30092)) (q (w 0x45c15e81ec8cdb 0x273c01f8380939f 0x27be0ab838093db 0x2244ffc1751191) (w 0xe0401f89d9139e 0x23ec32f85f70ba6 0x1e044f78781021a 0x45a1c0c743091e)))) (q (q (q (w 0x27be095812f008a 0x282a501c5170735 0x27be4f7805d0462 0xe0408682070f02) (w 0x285602281f48703 0x2762336c0890cd9 0x243c0f64a198132 0x286e022890f822e)) (q (w 0x95250cc10d1431 0x197c2fb85d30cda 0x286450d81750ab2 0x8f42a78781021a) (w 0x1b94249878a8cdb 0x1e4c27c84df0a8a 0x7b40c887890586 0x1740ea82c7020a))) (q (q (w 0x1e0433681570296 0x26408d466d891e 0x282a50dc10d1433 0x1f40a5805d0452) (w 0x1e0433680451436 0x1936338864c8cdb 0xe063a183810cd9 0x174c464817513d9)) (q (w 0x4342ac865f0bee 0x1a6c049854f0f02 0x6d44d086e48cdb 0x9bc4d188c9032a) (w 0x17dc2ea85c10ba6 0x153c329865f0ce2 0x4d447d8093047a 0x170617b869b0cda))))) (q (q (q (q (w 0x4342e0820713dd 0xeac04145c18f02 0x45c079839b0006 0x26722eac90f0236) (w 0x20b43c38463140a 0x1140f685d503aa 0x23240ba8a150a0e 0x19a433585d30c2a)) (q (w 0x197c32a86590bee 0x1e0408685590cae 0x195e34d80930a9e 0x5f437282310211) (w 0x1e040f08a030f12 0x2041db410981e6 0x7cc0ea805d0736 0x17dc2e988c90212))) (q (q (w 0x3c00885590cbe 0x46c08b80ef01e6 0x1b92084c54f0f02 0x280c114878902fa) (w 0xb1c09480f300ba 0x19b603e878103c2 0xd1427884c70f11 0x20b43c3846307ee)) (q (w 0x1e3433681f303aa 0x174c30a88c902ea 0x197c32a85f70cd2 0x114049854f0ab2) (w 0x195c02281090f02 0x1a6c049810d0b82 0x94c1c082af091e 0x42608787430aae)))) (q (q (q (w 0x4220f9c0451431 0x4340f94381922a 0x55c49545c1821e 0x424087824f0f02) (w 0xa022e0c48f0b82 0x3c08d465791a2 0x234601f89cf0cdb 0x123c18b831900ba)) (q (w 0x243e0848781021a 0x175650a80450ba9 0x78c1cd80f30581 0x93c2ea866d0092) (w 0xbbc360890f091e 0x78e0848781021a 0x24aa160c381091d 0xe6c1d8801500ee))) (q (q (w 0x11416280f30206 0x1e043d28175142a 0x1b04160824f03c6 0x4242e0869b05de) (w 0x1e1c0af892a8703 0x1e04127838108c6 0xbbc36081e30212 0x78416141e3891e)) (q (w 0x442458081076e 0x3cc1cd811b049e 0x4340f18045022e 0x123c08482c10f02) (w 0x122c3af42c1821e 0x1f4084878105ae 0x22f2084c1e30582 0x42408741e380fa)))))) (q (q (q (q (q (w 0x43e23185ce8213 0x1bdc0c884f10de5 0x13e40c888008583 0xfc4e782c109fe) (w 0x1dca160c8c31422 0x279c16b838189fe 0x170633885de891f 0x1541938a11091d)) (q (w 0x186a193c2c100ae 0x43419388f10582 0x16642bb42c18212 0x13fc400432788c6) (w 0xce22ccc4f9091f 0x4243e281090582 0x173e48c83388583 0xb042e782d70ecd))) (q (q (w 0x234446142c18212 0x175601481c88b9f 0xce22efc1d903d9 0x173e084810d0b9e) (w 0xc4c01f81830bbd 0x23e2c61b11e2 0x1f1419c458f8b1e 0x94c3de85cf0212)) (q (w 0x173e16081090aae 0x14dc19385071429 0x19543348615133a 0x1f0230ac1750ab2) (w 0x174c4648615095a 0x24c2ac865f0bee 0xf043a586a30a9e 0xb06160810d0b9e)))) (q (q (q (w 0xb0408483050671 0x174e27f87f68b9f 0x46c30ac00f0bbd 0xce418689f9007e) (w 0xb04084810d0b9e 0xf1446387d4861b 0xb0608482c1061a 0x4241608a17138d)) (q (w 0xc362d780528213 0x102a2d7c36b133d 0x1352205c3df016a 0xc4419d45cf86d6) (w 0xb0408486428cd3 0xb0608589468213 0x14a2351c20f03ad 0xf142934529878a))) (q (q (w 0x1ef610581b08a4f 0xf6a1ecc3c107b1 0xf1410443c18782 0xd9e00e83668413) (w 0x921b4c01d06d1 0xef424c4025802e 0x12661de849a87b7 0xf421a6c33f0699)) (q (w 0x6c0d143d18772 0x126e12789228347 0x22620b7c42b02dd 0x5c42d47c1854e) (w 0x16e02d89068f8b 0x265a410c5551041 0xa44475485b8032 0x62ca8000917b))))) (q (q (q (q (w 0x14a2cac5ad00a5 0x16c402945a98b52 0x1b62da806c80a7 0x1502282c6410a09) (w 0x19c428245418c9e 0x16b632586488a0b 0x18122d8c63d0c49 0x17dc03645b58cb2)) (q (w 0x17de330862880db 0x17822d4c6610b51 0x198c2fd45e18cc6 0x163e331858e8bf7) (w 0x1802302c6630c11 0x19442e346018ca2 0x14e31880528b8f 0x16da2d3c5e90b4d))) (q (q (w 0x17a400045b78bd2 0xd9e1a083668003 0xd9a1a0c34106d1 0xeec1a043678776) (w 0xda61e1836e8683 0xdc21b6c3c306d9 0x1554205436f8786 0xf0e364887c86e3)) (q (w 0x9c2205c7b90735 0x151c20145e9847a 0x38421180c68c13 0x3bc16340eb81d6) (w 0x1bda312c8c300ba 0x18c637986298a16 0x189611582330c49 0xb0a31ec0290105)))) (q (q (q (w 0x100a320c24f0636 0x252a324c3b30762 0x79400a464b81e6 0x146c0fa464f83ce) (w 0x2512328c3610026 0x8a402e4659845e 0xfc0f646618462 0x19c609680c68cc7)) (q (w 0x1ee63f984f90de1 0x1c0a11bc055046d 0x1afa43ec2cf05ca 0x21f643e86b9059a) (w 0x231e3c6829b0e71 0x1e4a468c5bd1349 0xa6c2af48eb8536 0x243e2be8776920f))) (q (q (w 0x1b6248ac19710b5 0x243c16c89198afa 0x24560cc89149247 0xe0a48cc2cf1231) (w 0x2464487438386d6 0x24661678776921f 0xf24441492b8db2 0xcb41108812928b)) (q (w 0x17ac17c86b30286 0x1241e04947908a 0x224256811b007e 0x1ecc05a8023019e) (w 0x1fec213843d0fde 0x1acc2ed8955128e 0x1ecc2808812928f 0x263c3f7842b132f))))))) (q (q (q (q (q (q (w 0x914359855b128e 0x10ac2ad494785f2 0x268616786d8933f 0xb3438e4947928e) (w 0x251e2be8777128e 0x16024d2c2cb0eed 0x294131811b03d6 0x99419482b3121e)) (q (w 0x7ae4a388170e76 0x1dd40f582cd0e35 0x251c3ba82cb128e 0x17862f085aa83d7) (w 0x12aa1f1c3e307e5 0x504069490f884e 0x8cc47949478042 0x29408d48f3867a))) (q (q (w 0x8cc039871d1246 0x1f4419e833711e2 0x1e4439e829b1036 0x271e28087b29247) (w 0xfca4e7c55b0856 0x2d44f3c371093e 0x16c44e787ef07be 0x175c2ed883b12aa)) (q (w 0x273c3f749ed8126 0x27b643c89ed131e 0x187c4aa859d13cd 0x2d41ef85cd0ba2) (w 0x1f8412289ec93cf 0x27b63bb88130d66 0x842ca860106cd 0xc0417f819b0046)))) (q (q (q (w 0x263c139840d019e 0x1744422861f12aa 0x2d42aa82450b9a 0xf6c2fb85c485ff) (w 0x113401081210292 0xfcc06780cd06e2 0x176c41d89550b62 0x48605a83df0bae)) (q (w 0x12cc21e836d09b1 0x6540cd880d0ab6 0x5f4402812104e6 0x2d417f825505aa) (w 0x243c3f7855507be 0x24c40d89ed0ff6 0x1ddc40b82451246 0x1f8434587cf0d66))) (q (q (w 0x158a090c1eb0afa 0x84c29441eb8856 0x9721edc4d509b2 0x254a226c2890496) (w 0x12cc25f45c58326 0x24423283f2921f 0x27b630f85b89247 0x1b3a3a5c74b0735)) (q (w 0xe6a4f7c1430276 0x280e289872d8e5a 0x25e42dd883b12dd 0x33a4bcc09108ca) (w 0xe6a502c019002e 0xa3c2ae47818f02 0xcdc187898c9433 0x287e1478a1b867a))))) (q (q (q (q (w 0xbdc512c5870fc5 0x28a61a884bc944f 0x28be1f0845b07e5 0x1d64519c8611031) (w 0x28de17b8332946b 0x206a51dc8611035 0xb2c3c84a3d8b0e 0x1ddc39e8a3b1483)) (q (w 0x63438e4a3b8eb6 0xcda521c2cd089a 0x2916144881b0622 0x28ec5228a430f21) (w 0x15f440b875b0eee 0x63413141218242 0x1bae375839a9477 0x484522c57d0df5))) (q (q (w 0x5261c981488243 0x87e10f813f0659 0xe4e38f889d100d 0x129a07fc0ff07e5) (w 0x2002523c3b9077a 0xe7c1fb4a498a2a 0x92c1594a4b8742 0x97a526c26104c6)) (q (w 0x342527c24b0506 0x182a528c019002e 0x163c2c885ab0a46 0x92c141825c8a47) (w 0x29562a7872094a7 0x24c2039c0730679 0x10942554a578a9a 0x1f263e4839a94b3)))) (q (q (q (w 0x21843a64a5b8a32 0x1f463e8839a94bb 0x1262180c30104e1 0x522fbc5f90bee) (w 0x245413845f9808a 0x13fc4094a5f84de 0x486090857d14c3 0x1b7a531c3eb0a91)) (q (w 0x1b82532c6e30596 0x2912533c54f10c2 0x1a1c44141218242 0x19ea3ccc7c30f32) (w 0xcfc1f8494d929a 0xef42514a458686 0x14342bb4a698772 0x2943674a6b88d2))) (q (q (w 0xf861f083f094db 0x29be16882d70e49 0x98a538c18f04b9 0x2c41804a73814a) (w 0x9144ac4301848a 0x1fac4a7880892b3 0xb443c14a758f5e 0x29e608f827094ef)) (q (w 0x47608e81250949 0x1d8a092c03f0235 0x1dca53dc76f129e 0x16ca53ec76f0a16) (w 0x63c4874a7f8466 0xfc41cf83d09503 0x2a0e0a184630952 0x2a064008a811011)))))) (q (q (q (q (q (w 0x12cc3d7818f12a5 0x1c62542c8011012 0x140c27c8a8505b6 0x2a1609084ff09da) (w 0x2a1e335861707ed 0x13fc544c2d70e71 0x13fc3b98121150a 0x2a1604483f48243)) (q (w 0x23ba545c00f04bd 0x15da546c3cf0282 0x1af2543c463150e 0x64c1314a8f814a) (w 0x63c4468a709523 0xfd443180ce911b 0x2a56213855a9527 0x135454bc2130359))) (q (q (w 0x6345394a9989b2 0xba439187030d7e 0x259a54dc2e305ce 0x23ca468c3cd11a2) (w 0x188c1b848f38536 0x159c2b4860c86e3 0x9242c746238aee 0x11b42554967848e)) (q (w 0x22a6454896e953b 0x23b24b7c2e10f21 0x6044a148ed849e 0x2a86147855e953f) (w 0x75a551c3150b0d 0xa7c54f4aa58416 0x1d7c4248a6e954f 0x290c165873c9553)))) (q (q (q (w 0x17c62d685f09487 0x1c8a54dc2d11535 0x1d6a555c2e305a2 0x272a556c7410ad6) (w 0x151c1ff4aaf8312 0x2ace25984d89563 0x1dca55ac7670735 0x4f40664ab78442)) (q (w 0x15f43b3883e9573 0x15f43b38838907f 0x160c10a85269073 0x16742ed4abb8b0e) (w 0x24c4f38994957b 0x10dc3b58769157f 0x1c8c27d8763133e 0xa9414d86990dc6))) (q (q (w 0x1db42ad855d054e 0x2b0650c87411072 0x5ec48785150e05 0x279c3b44ac382ea) (w 0x2b164cf84370ed6 0x1d8c563c5010ee5 0x1db412a8ac51593 0xa9c34c855b1072)) (q (w 0x2b0c50c8741047a 0xa94371829b0e46 0x2b06560876f0aba 0x24c3b484371591) (w 0x1a6437187231582 0x157415382a50536 0x20ec3104ac18ab6 0x2b16152855c9587))))) (q (q (q (q (w 0x1dc43b984e90dc6 0x25f43914ac19582 0x9cc44280ce9593 0x2b36210855a9597) (w 0x20c425989950edd 0x33c0ca85bb09b2 0x208a565c23d1596 0x1de23b3c57d0ece)) (q (w 0x8d419e482390c2 0x22a2568c15d159f 0x22a6048813d08ca 0xc4c2934ad3879a) (w 0x157256ac5870b06 0x24145004ad7854e 0x2b6e0a1832c95b3 0x23d256ec7670d7d))) (q (q (w 0x21243b787231146 0x2b7e560875f09ea 0x1474570c3b30af9 0x110c2ad4ae38af6) (w 0x2b9e431897095cb 0x1a6405a80911246 0x267c3b583df15ca 0x14043b187670d7e)) (q (w 0x2b7c3a088390eda 0x1da241ccac10ebe 0x1afa41cc839107e 0x2b043af876705c2) (w 0x1d9c42387228ecf 0x297a3b3c8390dc6 0x1dca41cc53f0a66 0xf3c4a247678ece)))) (q (q (q (w 0x24ce1ab8932907f 0x284200800701cd 0x7c10b81c881cf 0x2b0604d825e928b) (w 0x102256fc185121d 0x21cc1f84ae987be 0xcb42f8852e90e7 0x2b7e28a8ade8be3)) (q (w 0x18fa575c18104b9 0x221c2f44aed8bba 0x2bbe1e684a6910f 0x2a6a411c8230ebd) (w 0x97a578caab0512 0x2262579c24b0512 0x166c2044af58542 0x60c02285de8813))) (q (q (w 0x2bde0c281ca8bbf 0x2be6001800f039d 0x2bee1ef80931339 0x1d9c3bb8af11045) (w 0x2bf6149855c9047 0x125624b84951105 0x2a62204c4090945 0x13cc3b94aff8966)) (q (w 0x13bc3b88aff0ede 0xdcc411840706da 0x25b43b54b018366 0x1d7a580c6991602) (w 0x1ddc1538b039556 0x1a6458082a10ece 0x2c16154855c9603 0x2c0634c8b010dc6))))))))) (q (q (q (q (q (q (q (q (w 0x1a6458087c10ec5 0x1ddc57a8aaa960f 0x2c043b186990ece 0x163a580cb070ebe) (w 0x14fc2064b078116 0x1dbc27a87729613 0x66c3b884d90966 0x2d42aa8275032a)) (q (w 0x2c2e41187411602 0x26f43b68ab715b5 0x2c0458588450bd6 0x129255bcac70ec6) (w 0x1daa585c14308c6 0x1d8c55b8b0d933e 0x23a43b14ab7958e 0x13a43b84b0f958e))) (q (q (w 0x20e4413876b06d6 0x211430f863b151a 0x1d9456d85eb0be6 0x1d043b387770ec2) (w 0x2b1c3b18b011046 0x2c3c3b48ab706c6 0x1d8c4de876d0442 0x15da55bc773158e)) (q (w 0x2a0c1e885370746 0x12a42eb884f1076 0x50c23185db0c76 0xf2429586228747) (w 0x213c2cb86110746 0x176c31d84a90bae 0x1dca1d1c14308c6 0x176c31d83a3151a)))) (q (q (q (w 0x1ddc33e87610eca 0x1db417e82fb0ece 0x1d8c3a08ab7137a 0xe8e5808823158e) (w 0x167c06880b51619 0x843b98a8d0c7e 0x1db40a187670eee 0x2b1c3b18741137a)) (q (w 0xd32541cb011046 0x113c31183f10a16 0x2c2c25484990792 0x16f441d884f0c72) (w 0x18cc23181430b76 0x2b1c5868762889f 0x27845618a008c47 0x66c0cb8367160e))) (q (q (w 0x118c31180b504e6 0x1db42d589670746 0x2c045638763137a 0x180c3b087670eee) (w 0xbf417d8a830b2e 0x1d944118741156e 0x21cc47743a38cfa 0xe241c383c7068a)) (q (w 0x1dcc22780d1003e 0x1dac3b8842b06d6 0x14cc2aa855304d6 0x16ac2cb85fb0746) (w 0x1d843b284631506 0xbec3b387770cfa 0x26f43b6814305fa 0x2b1c3b18741156e))))) (q (q (q (q (w 0x1da2135cb011046 0x2b1c3b1826b11d2 0x30c098858684d7 0x5d426142fd8832) (w 0x106627487728747 0x8f457d8abd04e5 0x8f4564444f816a 0x208c3a0826b0ebe)) (q (w 0x19f60da80ce8c07 0x279c30e82550b3e 0x2d42aa899d089e 0x2b2a227c09307be) (w 0x26f43b1836d0046 0x1ddc049844f0eda 0x180c20c87710ece 0x188c05a8555080e))) (q (q (w 0x106641187411602 0x106620c8b0f0ed1 0x113e0cc81970b25 0x9ac3af84191591) (w 0x34408f898e84d7 0x106605a859f0bba 0x1ddc152829f1605 0x9ae13586e30ece)) (q (w 0x1572301c2a50679 0xa7c555426b84d6 0x8d44f546239536 0xf9c21083fe8ec3) (w 0x1d9e14f888a8ecb 0x129a411caf91395 0x262a477c06500c2 0xd643b1498b86d6)))) (q (q (q (w 0x9ac3ba84fd0986 0x28460ac8a109507 0x1dd455bc4f10ee5 0x15643ba4abd84d6) (w 0x6245394ac384d6 0xbc439186bf052e 0x2a5c2e74ac785da 0x2a0a54bc4b3129e)) (q (w 0xb9c5558703031e 0x1dbc27287710966 0x2b26135877509e2 0x2a0a565c14d00b9) (w 0x2b1c38181850966 0x1dc427f86e30ebe 0x1dd4278876f09ca 0x2b263b98ac904d6))) (q (q (w 0x1dd427e84f114f5 0x1dac3b98a7b84d6 0x1a641458741016a 0x2c0611781cb0546) (w 0x9c406882f71425 0x1d0434c823d1602 0x73414582a3003e 0x167c32988450396)) (q (w 0x1d7c1178ac30cbe 0x2ade55b876e9427 0x9ac3ba8a13030a 0x1c0c1758adc9427) (w 0x2b243bb8a1315bb 0x1dd40c48ab69427 0xa5c4114b0184d6 0x1d7c50987231602)))))) (q (q (q (q (q (w 0x442618ab69047 0x2c044e5825d0a8a 0x284e1358775052e 0x12cc25f851515b9) (w 0x5340ae891095bb 0x1c0c19982eb0d7e 0x2b740c281bf0382 0x231417b8abd0ede)) (q (w 0x6a43a08a130e46 0x21144118195034e 0x2b243bb8ac30ca6 0xe043ba41bf8ebe) (w 0x13943b941c184d6 0x70437181bf0ee2 0x2a0a0dfc26b0eea 0x13943b884b30312))) (q (q (w 0x23d20e0c26b0eea 0x1dc40e0872315be 0x9ac3ba877309ca 0x1ddc1358775147e) (w 0x1dd455b81bf1592 0x6a437141bf84d6 0x9ac3ba84ff14f6 0x1dc43b587410ee6)) (q (w 0x6fc2a5854d0a9e 0x2b2a0dfc26b0eea 0x5e42c841c182ba 0x208e14888d48703) (w 0x235629283130b09 0x27e402e80bb04fd 0x284e1518235045a 0x15da51fc3110669)))) (q (q (q (w 0x19f41394a7b9332 0x2a0e1ab89ae8cfb 0x136a55bc3c50b05 0x4a44a044db86d6) (w 0x1f34289839a9283 0x21ce43984a29587 0xb12364c6c90735 0xbbc4b74ac9849a)) (q (w 0x25404786a492df 0x72c03c81ce9597 0x2b762358a0080f3 0x396072800301d1) (w 0x1262074c12d0189 0x1d6a096c58f0c56 0xc1419a4b0190c2 0x2c2e1b583869607))) (q (q (w 0x2c363c1821d0e1d 0x2c3e3c2821d0e21 0x162a588c18713a1 0x2945884b138d46) (w 0x2c5e4a18a9a962b 0xc458cc18b03a5 0x74401b89f89637 0xb6c37f4b1d84f2)) (q (w 0xb4c38e4b1f85ae 0xe1258fcb1f0e7a 0x74a590c03106b2 0x2c8e11880290306) (w 0x742592c1850e09 0x1b020e5c1cb000a 0xec0894b2785ba 0x2cae43087529653))))) (q (q (q (q (w 0x702596c5270b09 0x2cbe19e83350626 0x150620685b10a81 0x1acc34a82e30d35) (w 0x9f409882789663 0x166e2cd840e9667 0x130c10284b30361 0xc57c801103a6)) (q (w 0xcdc11681c095f3 0xc5c13c4b35866a 0x17218bc24f034a 0x2cde2a289f910d6) (w 0x12c429d88530985 0x2cd456889f88a77 0x15140d48b1c90a7 0x2cda456c1a9115a))) (q (q (w 0x22b426c8235045a 0x1752456c1a906d6 0x93c13c45d58306 0x6a455949f9860a) (w 0xedc08380f6963b 0x7740f282c50106 0x3de01e8013000a 0x2cde3ef83e70fd9)) (q (w 0x2ae2420c8410199 0xd542004ab9816a 0x2cee0ea82c29673 0x206a59ec8631245) (w 0xe4e17182df0726 0x46a59fc7d50735 0x9ac3ba4b41808a 0x1f363e6839a8eeb)))) (q (q (q (w 0x1c62386c70d0735 0x15402d4b439492 0x2d1652d871880b7 0x28a2521c2d11485) (w 0x2bc45544a298966 0x175611885d49553 0x105a563c2db158d 0xa2c4294417885a)) (q (w 0x22b614588ac90a7 0x113a41cc3431071 0xef424a444f8036 0x20fe1dc883e892b) (w 0x27aa328c00d0ca1 0xefc29149eb956e 0x148e2a689d2877f 0x115a328c35d0ca1))) (q (q (w 0x3cc08c49d381e6 0x3444428274956f 0x2bc627d8804910b 0x16425a3c2ab0ab9) (w 0xec08d417782ee 0x3cc1624b4982ba 0x2d360ea81ec9697 0x2d3e24284750e95)) (q (w 0x2d4641d884f14f5 0x860a0802101a1 0x45a5a9c46307ed 0x8340f64b5581e6) (w 0x2d661b0860896af 0x1d4a5adca8f04c5 0xc1c1634b5d89ea 0x2d8618582c296bf))))))) (q (q (q (q (q (q (w 0x1d2a5b1c09307e5 0x97a5b2c4730906 0x2b842bd4b67849a 0x10bc221836c96d3) (w 0xd5c0538400885f 0xd3c24283fc8887 0x2dae171873e869f 0x2db640084fb0f5d)) (q (w 0x2db427a85010f59 0x1bec17186e496db 0x17c25b8c6df16df 0x239c34a45f18442) (w 0x8f44c74b738286 0x2db427986f296eb 0x2dce5b9832c96ef 0x1bea5bcc5010dbd))) (q (q (w 0x13cc3c44997932e 0x156a5bdc78d0efa 0x88436f443b8876 0xb8c3994b7d8e72) (w 0x2e06171878a96ff 0x2dae40d8b6b0f25 0x1ce25c1c485076d 0x1d0a303c6f70c0e)) (q (w 0x13d44094b8585c6 0x20125c4c805170f 0x166437b4b8b89f2 0xe0e2158382971b) (w 0x20925c7c5010e51 0x13d4402482587be 0x21a430b89929723 0x118c2bb866f0cd6)))) (q (q (q (w 0x4243fc466f8126 0x166440c49938e66 0x2e5627a86de9727 0x1e325cbc10d0f05) (w 0x2e6e3c48b9989ea 0x9b25cec5991005 0x98a136c2750a6a 0x211413642758136)) (q (w 0x1f6c04986aa973f 0x48e09180cc9743 0x2e8e37b85991021 0x1725d2c4f10df1) (w 0x2cd2599cb33062e 0x2cfa5d3cad11186 0x160c3ea4ba996d2 0x2bc13943c5878a))) (q (q (w 0xa6c12e47d58492 0x294c0078a4e9757 0x293e0548a4e94a7 0x28525d6c1811395) (w 0x5142cb4baf8306 0x2ece0c789be9763 0x2ed6125828704bd 0x142c1f8892d0aed)) (q (w 0x27c131492d8692 0x26161268984976f 0x3fa0bbc1770c15 0x3f425240ff81fa) (w 0x11408c40fd8202 0x4225dcc0a50203 0x61c5db4bbb845e 0x258e1278962977b))))) (q (q (q (q (w 0x15825dfc3450709 0xd244af45618526 0x2f0e17188169783 0x257c12a83450745) (w 0x21a429985350126 0xe8e32a883b0cbe 0xdac433c41f10cd 0x122c0c185b2978b)) (q (w 0x1d943f04bc7878a 0x120c36447658fde 0x1f425e4c48708e6 0x1f8436c848508ea) (w 0x12941d084a69797 0x1b5c24388168743 0x219412a4bcd8fbe 0x1f9c28a871090cb))) (q (q (w 0x2f461aa8404979f 0x1fb43d8894f1005 0x121c35e4bd39016 0x204a5eac75b0e9a) (w 0xb843694bd79686 0x2f6e17086cc97b3 0x2f7616f889d0e35 0x15f423e846f0f99)) (q (w 0x2f8642f825497bf 0x1eac2e8859d1339 0x24c27d82550f66 0x5f60be85330a6a) (w 0x207a5f1c3eb13a5 0x21944b54be5883e 0x2f842998b6290cb 0x21724b5c5350126)))) (q (q (q (w 0x441ff4be78966 0x120c3e643fd87fa 0x24c4b84be988e6 0x2fae1e2839a92e3) (w 0x1dd42be8a2116d2 0x1dd412785570596 0x2cfa5f6c5570596 0x1b6c5f7cb6908ee)) (q (w 0x2fb418d8bf18afa 0x155c165877505c2 0x2fce16a877497db 0x161c23b831b0d82) (w 0x1e4c5b4857d0f02 0x11bc3644bf58aae 0x15f45b488fd17ef 0xa3c5f68bf497f3))) (q (q (w 0xf14510839a97db 0x267c28087b497eb 0x1d7440a85550fe2 0x267c3624bfb8dfa) (w 0x1b4455f84fb0d9a 0x1adc36586bd0d9e 0xb54237847308ee 0x2fec45a87750736)) (q (w 0x2da42be85571146 0x3241298bed0556 0x25ac3f14bfd878a 0x5ec17586db10f6) (w 0x15f422c86fd0e3e 0x94c5f682ab116a 0xe6a5f6cbfd0192 0xb5435c839b88ee)))))) (q (q (q (q (q (w 0x2ff45f6877505a6 0xf142ab857d16d2 0x1b6417186c097db 0xd7c2634bfd92de) (w 0x1012600c19117ff 0xe2a601c0a706ba 0xb8c4cb438b87a6 0x300628b8c00980b)) (q (w 0x2fb414789db1351 0x1dd45548a40980f 0xbb43824a418aae 0x2902554c8e50f22) (w 0x301e5f6828f180e 0x187443489951389 0x443f187fd133a 0x11d42388089001e))) (q (q (w 0x15140e081170226 0x3cc16382c503aa 0xbbc36d8045167e 0x14cc37e881b0eba) (w 0x15543f749c5878a 0x15543664c098eb6 0x161c4e24c0b8d7a 0x198c15c8548938b)) (q (w 0x25ac40381750966 0x11d423887e302fa 0x3cc1f5811708b2 0x203c3f8899f167e) (w 0x154c2aa86db007e 0x206c3ae82ef00ba 0xc1c198832f0dfa 0x2fb44e2830b0612)))) (q (q (q (w 0x3241298c070556 0xed4336417d878a 0x2fea15cc04903da 0x2d743ab4307980e) (w 0x161c18343b58dc2 0xecc0078a7e860f 0xae415e81170226 0xbbc46186db007e)) (q (w 0xc2c198832f1036 0xaac5f6817d060e 0xf140648253180e 0x46c22980f882fb) (w 0x70430a80f98226 0x23c41e2803f11aa 0x206c51e832f062a 0x203406482530556))) (q (q (w 0x1b641e2875b0aa6 0x5f43ba82d705aa 0x5f66038bed0aae 0x1c7c183c2ed1035) (w 0xcc645a8774865f 0xcbc2ab871d05a6 0xcc616b83308c2b 0xaac0be832f0c2a)) (q (w 0x3241298bed180e 0x2fbc2be417d8aae 0x198e1708bf08c2b 0xa94336c7931352) (w 0xe6c2be48c382fa 0x15543c249c5878a 0x302c1708a3d8e86 0x2fc627986c497db))))) (q (q (q (q (w 0x1df25fdc6d10daa 0x2dea603c78d09e6 0x2fb44cf8bfb05c2 0x2da42be88a30736) (w 0xb8c51e439b878a 0x2e143ad4b7b9812 0xc41a98b0a970b 0x2fee28b8bfe9617)) (q (w 0x14cc29884631259 0x2e065c0880c97ff 0x8c401484d30835 0x160c18f89170186) (w 0x60c3e883eb0b0e 0x2012061c3c50192 0x60c5fd881309e6 0x243a061c7b30186))) (q (q (w 0x24b42bb87890a0e 0x25ac33581750f1a 0x24c4ce84630c2e 0xb8c3c3877d0f06) (w 0x156c4cf84210186 0x2dec2998531152a 0xe6c5c285531702 0x5f415282931186)) (q (w 0xb2c53787908187 0x94c1cd80c30eea 0x5f415282930aae 0xe6e23b870c8187) (w 0x2da416f82e10d72 0x11dc3c044d38afa 0x134c38282eb0d82 0x134e5548b690afa)))) (q (q (q (w 0x30e0be82a50186 0x11f40bec46f167d 0x20b61e2882c9187 0x122a02ec3c500b9) (w 0xf14471448b878a 0x21561e2885491c7 0x22f20a9c3c502a5 0xf1447848bd878a)) (q (w 0x245e1e2891691e3 0x78a496c3c513e1 0xf1431241e3878a 0x19861e286608c4b) (w 0x286a4c6c3c51319 0xf1447949f1878a 0x286e1e28a1e91e7 0x1d820e0c3c50381))) (q (q (w 0xf144294761878a 0x287e1e28b3490a7 0x2502509c3c51425 0xf145974941878a) (w 0x22ee1e288ba965f 0x2cca456c3c51159 0xf145d34b33878a 0x143c592890e878b)) (q (w 0x16b42974b258a0e 0x2e9e2a8874e966b 0x2fee3aa85550fd1 0x2e9e5fd8553174d) (w 0x1c3a5fdc4830f01 0xb12604c7e11146 0xc6c13dc27b01d2 0x30361a884c69817)))))))) (q (q (q (q (q (q (q (w 0x74c07981e1058d 0x2c8c00387d1122e 0x6144fd84bf06be 0x11dc375435f8966) (w 0x1572608cb69181f 0x228c38f40c38186 0x102a60ac81b1827 0x2da42be8c1788ee)) (q (w 0x1b6a60dc6cb1833 0x2fd260ec7fd0902 0x25aa60fc24f0636 0x1bf43f1871f02f6) (w 0x3086270880692d7 0x2052611c8610ea1 0x276c5204c2589ea 0x309e27d87149483))) (q (q (w 0x2062614c5570661 0x30b60618c2b936e 0x1bf2617c4f9100d 0x2d2c3e64c2d985a) (w 0x1464618c24f0636 0xb2c2c0871b0eea 0xb8436b8bcd05be 0x15543ac85710186)) (q (w 0xfbc061878f0fda 0x249c16f8bce9867 0x1f9a5e7c4b70966 0x1e145e78c3589f2) (w 0x30cc2a5854d0fd2 0xf9c5f48be4979f 0x30de27a88109867 0x30c6198c399006)))) (q (q (q (w 0x30ee6168bcf1867 0x30f66168bc5179d 0xf9c5f2848717b1 0x1ffe27c87fe97b3) (w 0x152c61e878b17b2 0x2f3e6168bcf1876 0x1bba61dc41f0825 0x1be42a688db10ce)) (q (w 0x2f72433c0c3179e 0xfbc2b882e1179a 0x13ec40148db8186 0x30c3c787b111b6) (w 0x1ea628187a891b7 0x2f3e28184ff0f5d 0xb2c3b148db91b6 0x30fe27c8788987b))) (q (q (w 0x1b8a46dc86711b5 0x13f437c4c418596 0x236c37386f70186 0x12143e6486790ce) (w 0x2f0c3c748db88ea 0x311643380c31887 0x145c1f38c1f17c9 0x23945c287ef0eee)) (q (w 0x12cc49382e30596 0x153c2a6854b1702 0x307e127854897cb 0xb8c1658b850eee) (w 0x153425987a907ce 0x152c5c08be50a9e 0x2f96537875e8f53 0x1d0c25983e7183e))))) (q (q (q (q (w 0x1ea43c8878b0f0a 0x15342a58c2d04a6 0x1ea662288670a9e 0x2e2a616c3570809) (w 0x1ea4622886705c6 0x1ea662287a9187e 0x30fe37384fd0ded 0x2dba622c2e30df5)) (q (w 0x1f323d4c8670f52 0x1b5c433c48908ee 0x2f761708bdd16df 0x30c623c2e3102e) (w 0x16744828b629893 0x312449782550ba2 0x1f7c04982e3102e 0x14cc29a86f90f1e))) (q (q (w 0x24be3d480c304a6 0x12dc2c084ff1685 0x1b2c2448c1696c7 0x13fc5a1890e982f) (w 0x116460b87a502ea 0x2faa3d2c4b716c6 0x2d8e2448b4388ee 0x1b4c38b8c17913a)) (q (w 0x152c17082df0f4a 0x1e942cc892e8f4b 0x29823d2c92f0f52 0x1e963d2892f05c6) (w 0x1adc36e8c111139 0xb8c37d82e105be 0x1bcc27886f68f53 0x24bc3d287a91823)))) (q (q (q (w 0x1b5a3d2c92f1416 0xf0a3d4c2e111fa 0x15343f5492f90f6 0x3136281877c9897) (w 0x3102481c24f1205 0x2fa42be4c418636 0x1902628c0c3189f 0x249c3ba871b03ca)) (q (w 0x12cc49e82d705da 0x315627a880298a7 0x30c40b881918a6 0x1d642a8880b1022) (w 0x314e06187ed0aaa 0x1f34601c4851805 0xb5c36b87750c96 0x1fb42aa875905de))) (q (q (w 0x314c06480c3088e 0x30c3d28c51102e 0x100405386d6888f 0x205c62a835505de) (w 0x107c61988110186 0x30ce06187df07ce 0x1ec2629c4750f99 0x111c6198c558a02)) (q (w 0x30c40880c30fbe 0x11dc17586d6888f 0x15ec4518ac30e36 0xd642634c338afa) (w 0x31662bb850718af 0x19ac12a81750a62 0x267430e861710d2 0x14d4619881708c6)))))) (q (q (q (q (q (w 0x316e04980c30a66 0x316c40184f51745 0x14044084c5b8186 0x1fe42238c5b0f62) (w 0x11cc59f44478186 0x31762be8c5b96d2 0x186e2a4824f0c35 0x205462fc4ff088d)) (q (w 0x29c5e5840298c3 0x21ec3f783e706c2 0x15e2631c54d01f6 0xb543b945798a26) (w 0x15243ab86d5049e 0x1fac1f388090966 0x153c2a6854b09fe 0x318e2238c63088e))) (q (q (w 0x2f14632c54d1869 0x31a6430875498cf 0x1e942a7854b18ce 0x1ebc303886498cf) (w 0x1b5404782530a6a 0x1ee443d8c6709fe 0x111c6318b8b088e 0x93c47c460798c2)) (q (w 0x1fac1f385490eae 0x111c2a7854d0966 0x111c2a58c5f1012 0xbbc36746078c0e) (w 0x312c5e28b6c8f73 0x1ffc223860718be 0x181e30384470a96 0x181c3d2854f14b9)))) (q (q (q (w 0x1eb2303cc61088e 0x25aa3ffc50309f2 0xfbc2be88a308b2 0x111c40d8c2f0c0e) (w 0x25ae5b1857c90cb 0x2caa52ec44714c2 0x1e94223854f09f2 0x30343da4b2b90ca)) (q (w 0x15dc2818b3f0a0e 0x1de4403866b0c96 0xb5c27c81750c2e 0x1ff40878463133a) (w 0x24c299853112ea 0x185c3358c589717 0x43c231899d02ea 0x297404985330a62))) (q (q (w 0x264a606c4470c0e 0x252c38980ef131a 0x14940e0812105da 0x1f943a884b30b9e) (w 0x3241298c0d0fea 0x153c2a6854b0186 0x2e2c194810d07de 0x1e94223860714ba)) (q (w 0x111a4c9c447179e 0x9524c9c9930b32 0x21a42cf89a3037a 0x24dc09e89230c3a) (w 0x14cc29a84b30746 0x264c22386070126 0x152c27f8808837b 0x1e946118447037a))))) (q (q (q (q (w 0x2cac43284470a9e 0x267444f8936837b 0x1ee41d1c09305de 0x111c3038993037a) (w 0x30cc40b41bd8a66 0xbac60944478186 0x181e40d88fd0db6 0x15e2432c8611439)) (q (w 0x3d422b489f88fa 0xc2c3a5846f07d6 0x21942c38311062a 0x2c042a788fd113e) (w 0xb5436c40f58a9e 0x111c07a8606913f 0x3d40618b9281eb 0x1d62223c7a5037a))) (q (q (w 0x30c303c55510c2 0x202c1b582fc9327 0x1d643d88553084a 0x1fb42c3831109f6) (w 0x30c06488031326 0x109425742fd81ea 0x215402e874707ae 0xc54189875309f6)) (q (w 0x153c43285870622 0x1e9407a844705fa 0xf9c30d40f5837a 0x1fc44b284b312ea) (w 0xbf606188190a9a 0xce43bc82330915 0x5842b882d7065e 0x6f407a87a512ea)))) (q (q (q (w 0x482223c0c31032 0x1b6c0b08447060a 0xbf43f1810d05de 0x6f43d283290192) (w 0x30c40c897501ea 0x111e23c8bea85fb 0xc4c42a84ab153a 0x1dd223cc41d0b0e)) (q (w 0x264e185861b85ae 0x1e9417e833101e9 0x287423c874c94bb 0x153c23cc5870622) (w 0x2c062c382fc953b 0xc2c18988550241 0x32454e83ef1602 0x29743d281bd05fa))) (q (q (w 0x2a740868478953b 0x6f417e80f50652 0xbf652e854f0f4a 0xbf423ccc25100d) (w 0x1ec254ec58714bb 0x1fb452c8b0189f6 0x200c3ac88550aaa 0x153c1da48558186)) (q (w 0x2a74188831310aa 0x1e940de8a5d05fa 0x1d34236844685fb 0x153c08685870622) (w 0x3d452e82fd0662 0x3d63d28329037a 0x1be437e8a670f49 0x2d2207ac0c301ea))))))) (q (q (q (q (q (q (w 0x20520dec0a7090a 0x6a44a787b509fa 0x1fc407a896512ea 0xbf606188190a9a) (w 0xcc61f3841f069d 0xd3e06184f11031 0xc441889610399 0x14d405689710b76)) (q (w 0x15f21dac09301ea 0xd3c40a444788ee 0x1b6a17ec2fd100e 0xa021a7c2d510a6) (w 0xc6c12782c501d2 0x6a416587750a6b 0x3243f685550eb2 0x30c3c782fd01ea))) (q (q (w 0x14644e987cc8f4b 0x2f3438d87750b02 0xb8416f82cb0dae 0x1e941f38853902e) (w 0x1e96061878f07de 0x202c2a88b3710a5 0x1e3c3d280c307de 0x30c3c782e30186)) (q (w 0xb2c29a876a8f4b 0x14d650e87e90352 0x152c17e80f50192 0x307a429c7a50a9a) (w 0x1d543b88bd9096a 0xf9c2a7854b101a 0x2f245e548558596 0x2f1442a496187de)))) (q (q (q (w 0x2976259893a90ab 0x299e27e84f10f59 0x2a7640084f70f5d 0x2cae18d824f0501) (w 0x1d2a533ca671539 0x1c042c0851913a6 0x1d6c3a086bd17aa 0x299a54ec3e707de)) (q (w 0x214c42a80f514ba 0x227425a48558f4a 0x1c5c3b88487183e 0x2a7442a880d0da6) (w 0x152c17082df0596 0x214c1f387a50a9e 0x214e2418bea896b 0x14d62a6854b0a69))) (q (q (w 0x1e145e284fd0ef9 0x1e942a5878b0a9a 0x12d625a878d096a 0x21561ff837d0805) (w 0x1e2225ac2e30969 0x2f143be8a5d09ee 0x153425a878b0f0a 0x12d607a87a50a96)) (q (w 0x219406186070fd9 0x46a303c4b505fa 0x7b40ea81c111b6 0x8bc0538183008a) (w 0xbb436b87750e36 0x314440b82ef05ae 0x1e9625a80c301ea 0x12d2432c1a90395))))) (q (q (q (q (w 0x15f246dc2fd10c2 0x153c46d875b16ca 0x2f9c53348db8f4a 0x3d40d48bc50516) (w 0x2d3c0e0811a953b 0x60c02281ed03aa 0x1d0438080a7045e 0x1af459bc2d705da)) (q (w 0x3d446d82ef153a 0x1e942a78607096a 0x1fb42a8880a8c0f 0x152c2a687e88aa3) (w 0x153c63445518aa2 0x1e942a582fd096a 0x8bc50b44b58c0e 0xb5c17687750e36))) (q (q (w 0x205c17786d70382 0x124c624878f1866 0x181e06180f50966 0x2f1c07985190f99) (w 0x93c24582c50462 0x1b5c38d87750636 0x3d417082df0596 0x30c3d2c2e3102e)) (q (w 0xb1c0f085808fd3 0x73c102805d01de 0x60c0188b2303a6 0x73e27987b08063) (w 0x1b5c40888670062 0x1c6c165877505c2 0x2c8c48b403185be 0x1c6c3ba8031040b)))) (q (q (q (w 0x200c07a82df0596 0xabc17188170c0e 0x1e3c3f482530192 0x1c6a018c0c305fa) (w 0xb5416986d70bbe 0xc5418588bb0eea 0xbf401888d50b0e 0x16ca018c0c301ea)) (q (w 0x1e9417e46078a32 0xc440585530eb2 0x21843c747a58186 0x202c2a987590f4a) (w 0xc617e80c30062 0x60c20582310c0d 0x93c16280f30916 0xb2c365870f0ed2))) (q (q (w 0x181e3c182e105be 0x14d62a685350f09 0xed43c684f10f11 0x190400880f8876b) (w 0x1f404081d7070a 0xa401d83b50462 0x151414080c100ba 0xdac26d84d90a4a)) (q (w 0x6a401882fd129e 0x104460f403b81ea 0x12cc55981bf1656 0x299c07a81a905fa) (w 0x14d41ca80310596 0x32407a82fd0062 0x1d7c16a86c08823 0x75c32088f50f4b)))))) (q (q (q (q (q (w 0xec02e83b50462 0x136c292894f0062 0x151414080c105fa 0x3d40d4836b09b2) (w 0x14d425a86070822 0xbf406480f50062 0x11dc244874a8077 0x30444e881c8183)) (q (w 0xb8416f86bd0e02 0xc42a7803b0e86 0x1e0c16587688077 0x147411883b489b7) (w 0x150c5b4857b0836 0xc41b5894f09b2 0xbf449680f50352 0x32401885350822))) (q (q (w 0xec18d84db01ea 0x1d021dac4b505fa 0xb7c1658701040a 0xec1da82af0e86) (w 0x3d406180c904a6 0xee018854f05fa 0x8163c182e30fc1 0x8c40c180290399)) (q (w 0xb2c47287770916 0xfc51843b585c6 0x19ac24585770462 0x5d430b875f0e0a) (w 0x118c4ce8a6f05da 0x14c41da8791021e 0x2ff407a82530a66 0x24c018854f170a)))) (q (q (q (w 0x26921dac4b5040a 0x2f943c8441185c6 0x6a41da44118822 0x153c07a803b170a) (w 0x25fc5f5403b8062 0x122c07981830462 0xc6c1dac24f058a 0x1b4c38b877109b7)) (q (w 0x2e0417082df0596 0x3d401d878b0eaa 0xc42a7854b05fa 0x1c4c26d876c8077) (w 0xb7c16586cf0ff6 0x1d443c382e105c6 0x153c17e80f50076 0xb5c3b5403b8062))) (q (q (w 0x228c40e44db8fde 0x161c185891d0a6b 0x153c17e803b10c2 0x8bc51646078062) (w 0x185c38080450cd6 0x118c4ce82ed02ea 0x181c3ad83a3021e 0x14c4430874d0126)) (q (w 0x12d417e80f50a66 0x308c018803b0a9e 0xec018854f05fa 0x18f41ea8b3e8077) (w 0x8c401f811701e6 0x1c7c3bc848b02be 0xb7c16586db183a 0xe8e24e879305c2))))) (q (q (q (w 0x12d617082cb0d7d 0xc6c47e85318f4a 0xec07a83a30b0e 0x104612984108747) (w 0xe8e1d189a913b6 0x1e3a303c9751031 0x1af23d2c0c30f52 0x153c3a182e111fa)) (q (w 0x1e961d1803b0f4a 0x1e945c2854f1885 0x1b5a061c0c30746 0xd3c3bc43a385aa) (w 0x23f416a86bc869f 0x21842c3830b0e82 0xc2c117882a8f4b 0xbbc3a087010d7a))) (q (q (w 0x1e943ad82d705da 0xc42a780f510c2 0xc6061803b05fa 0x122a01dc9d90915) (w 0x30e38f877902ae 0x1a3a07ac8e70d35 0x1e4a17ec2e112d6 0xa5417e47a58cc6)) (q (w 0x3d23d4c0310aba 0xd402e40f58062 0x19b43d48a408fd3 0x1a6c14a855c8f53) (w 0x22f23d4c7a90062 0x82b925a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008533760098310),(16,10330613552982870114321),(18,1188989886728896521),(24,7986389017),(29,66497819985342022083092628),(41,14942214005766452543494),(45,102816283893919),(46,11678236816),(49,1441187619047350281),(54,130869171668525777130979336),(57,869295893890867341),(60,828755251310133393),(96,1139532213974704182),(97,76773541779025792227295276),(114,972878685320454294),(115,7969952822024226414742),(116,117658147291287),(117,527418074038609775691406934152),(122,1135012669415153717),(123,296760788041313190440128925168626721603729),(124,6862909458232288379020),(126,1585320401456832533),(127,1531270608053346333),(128,990887036314665108),(132,435807185773673309542933856309),(134,8154023897059201384501),(135,37783396411918896077242388),(142,1585320401322631191),(144,544757697216952384430357291049),(145,10330460425648139870228),(146,8117346603139205333137),(150,235235811468300818334424907782),(163,1582186419313723367543556622385158),(164,1947304459941199242945950717706246),(169,123706736386201),(181,1008911880453062808),(183,9187518998432269516950),(187,17614096554156082120614530692296097798),(190,1144053408674324684),(209,10847144907794660253730),(222,959379433525059729),(223,1523770),(224,106114550341789),(229,101166882300070),(231,1117002666804650085),(241,12819243169),(245,136903627710648),(249,990887036516016281),(258,1135023667215499317),(260,131403519107230),(271,11806208975237504245777),(274,1582186420220897410657437207363590),(283,797232803100295327),(309,16711630906),(310,1396149973036613654),(314,828761848245624985),(317,64684541954404968146813080),(348,7563957798874498990237),(352,121506639339669),(382,1139494272970956824),(383,51343196109873635959484802685452058630),(384,11437512782895235981337),(385,193137991266184144307630505990),(387,139654888595501),(390,14794640053176776130566),(395,842274297670394025),(403,37783433413511580186583125),(407,139654889570357),(408,968391031631978653),(416,179227241136199),(422,1459221259950293061),(423,9371815286439398416437),(431,42374254104861829722685350295314342012),(435,179227241021511),(436,15436677319),(438,14362935495),(439,15436792007),(440,240188780772717486579109855257),(448,119989614136321549866778630),(449,75264155635161002522738824),(453,7969916788280210366600),(457,1144035258342580277),(458,109964048670784),(460,106115691405456),(461,9335047908976412041260),(464,1585320401457225760),(465,1116978477548396597),(474,76471568695647052173222045),(479,18777597010780121137247816918388310022),(480,114912656949392),(481,117108458356764),(482,869297544769118365),(488,12396716465226405969936),(492,123159329734856),(493,139653480726726),(496,1531274456948449348),(497,1531274456545263635),(510,120960776315090),(516,292183169190877664491053121606),(517,119860996178004),(520,138551351525429),(523,8523364151435908800665),(524,130869429954477903000576008),(535,136903761911961),(541,16711852185),(545,972894631594893469),(547,16980336797),(550,136901480063140),(551,193138595433869481400909053968),(572,17047519273),(581,842273747243344016),(583,125352446558249),(584,1040450275608436886),(585,1148544913740521641),(586,2150175607069896720337866078683142),(588,1576312102422495262),(589,102816619552941),(591,84628386469267435451236372),(602,102265050898485),(605,7708157517829964115542581627363348),(608,8707903660212067082409),(617,12886310965),(621,1135024766324490293),(642,124826092376219787239112746),(657,544986138285875268),(659,16040902830),(660,17047609518),(664,105565599793205),(666,1139510772893687862),(669,12544817384603760893972),(672,302093036513265115335368261654),(680,136354878636151),(688,136903694672041),(700,139103590645965),(708,106115154411564),(710,1751936541212688390),(711,1769950939722170374),(712,1787965338231652358),(713,193138595101796557928137883654),(714,14610172612439680614406),(715,15089787958356128956422),(716,15301812265),(717,13023932792477858709526),(718,3514709),(719,3547417),(722,3252489),(723,3350793),(724,14351918195407746891782),(725,14462598659850004201478),(726,3481969),(727,69823436044569111323549849),(728,3514711),(729,8707655931444088512657),(730,3449161),(731,3350805),(734,3449113),(735,18858582134),(736,3383611),(737,3219739),(738,125909249630389),(739,3252519),(741,11252865191024542220294),(743,1071983720075550921),(745,123153423269929),(746,828757450534731921),(750,3547447),(751,6862981524623493243037),(752,11695587048793571459078),(755,12953542768),(756,11437512784544503603222),(760,279807698323392388059248271392),(762,3547457),(763,1463722111738232862),(764,7231902889800170111112),(765,3219781),(768,3252551),(769,1121502421899878560),(770,14499618272979467206722),(771,139654621216887),(772,990909029164671124),(773,14610298737421724516418),(774,15053020595190753755202),(778,17047724189),(779,3449173),(781,102262970974261),(783,3383639),(785,1121498573139058753),(786,7121285482900595490973),(788,756673464190672936),(792,1026913082406707240),(797,3514721),(798,7674638261117061832844),(800,140200283398314),(801,102265051390005),(804,1067470223769706644),(805,986394433817075869),(806,15237560108916392214578),(807,8744639491584524714120),(808,1135024217307611309),(811,77077544292515455434113174),(812,7121298991500185829529),(816,97318390276254),(817,139654955802677),(819,106115422715932),(820,9408708773487305949344),(822,17047224373),(823,309521886043776930732528926745),(824,117659959255191),(830,51513264203524986388969750141889331220),(849,16040427691),(868,119860458913820),(885,119860459012136),(902,119860459044908),(918,119860459110452),(933,119860459126838),(944,140200686002345),(946,76171514105143635567362132),(947,1121514519010910377),(954,12483231802),(960,119860459208768),(972,564532698138107373520033136656),(978,139654956843061),(980,1121501872613417013),(988,1008892086827352117),(990,126456052408487),(992,136902688120985),(994,23576710020819458187198473),(996,14631403632),(998,136354073247864),(1000,138553096503420),(1002,11437512780695071825939),(1012,905319193217540233),(1023,125357748330537),(1038,125356540370998),(1039,8449599696438547857609),(1040,103374594995273491332653087),(1041,8523220013705361301640),(1042,103367511400512091415044121),(1043,12617964804669589348377),(1044,136903694655657),(1045,9408663734191557648528),(1046,123706736386205),(1047,71333670855769177309012108),(1048,3416373),(1049,1013431424675954716),(1050,262470492037476332791580999686),(1051,864796144299327633),(1052,767547912445664102907740626960),(1053,3416405),(1054,11437661434119002185778),(1055,2292174757820739162940200003551238),(1056,1445673074249875476),(1057,1697892797807722528),(1058,3383607),(1059,16711590057),(1060,16711606453),(1061,3088695),(1062,136903493427353),(1063,3416445),(1064,819740902477447221),(1065,139103053758677),(1066,8117526774615044055188),(1067,959366238378950813),(1068,855786745484271773),(1069,193138595433891996649931333648),(1070,1031448571831197862),(1071,2793781),(1072,17114341559),(1073,2793753),(1074,1040432681274704041),(1075,1139547059998924920),(1076,3547445),(1077,7932955736791659724959),(1078,130857387729062),(1079,3449209),(1080,1121500773102297238),(1081,29319919527918515348176964),(1082,136903493329049),(1083,1445708812874547232),(1084,2089023),(1085,16980287645),(1086,102266125385793),(1087,7896035226496384942232),(1088,138554371711148),(1089,2150158270771006118235229424582662),(1090,292172589650866774116155965448),(1091,292172589650934328110566522900),(1092,139102785282197),(1093,136903627808952),(1094,1031432079156879533),(1095,977391630326628438),(1096,833265447134494760),(1097,833258850064728128),(1098,977391630326628436),(1099,833258850064728116),(1100,136902688047257),(1101,8412530542063915925548),(1102,139103590645933),(1103,1134992876326314037),(1104,8449401514412490408072),(1105,16980418733),(1106,797230050293841964),(1107,7121258459103539544200),(1108,30528955996469640005132313),(1109,12544222866020157857812),(1110,8523364146487569604777),(1111,1531271707766587412),(1112,1697910392007295008),(1113,990912329042010260),(1114,17114341563),(1115,125357278396474),(1116,1148524020402372762),(1117,106114751733918),(1119,7121271975400382447766),(1120,869295345141883030),(1121,139654957113565),(1122,11437512784544503603238),(1123,1121498019557539892),(1124,1387138925356941332),(1125,1031448573777617060),(1126,136903493492920),(1127,869294245496037512),(1128,279803768724151291762180300820),(1129,88521357598816),(1130,140203236270255),(1131,16980222149),(1132,127008962543780),(1134,1139536614974136484),(1135,1139536614974202029),(1136,129757876101316),(1137,842270997658943632),(1138,138550008356917),(1140,16711852233),(1141,1144051206966386752),(1142,869297544769233046),(1143,1585320401456734217),(1144,140200686117008),(1145,9408960980014106779808),(1146,102266124640309),(1147,25233924183),(1148,102262970908725),(1149,25233924151),(1150,16980385949),(1151,64382716206258897103798408),(1152,136902687924377),(1153,1148520721666203798),(1154,2072669),(1155,136903694753973),(1156,869299194036609193),(1157,27918278774),(1158,842274297670262934),(1159,129757876101284),(1160,837765198806908986),(1161,25233924179),(1162,193138595433869481400573550608),(1163,140200551866512),(1164,1135009369000779805),(1165,1535757713060167700),(1167,1135030262943187009),(1168,1135009369000779821),(1169,12544222866021097381913),(1170,1040449725517078678),(1171,1062975421309165769),(1172,842273747578904733),(1173,1135009371148746817),(1174,140200551833744),(1175,139102516117532),(1176,12618104422856248696854),(1177,972894631594893465),(1178,85770027982876),(1179,206718655995932),(1180,120411020517574),(1181,125909249728681),(1182,1040457422299799716),(1183,1139531116543770772),(1184,97318457319579),(1185,102816686710948),(1186,6789163018732611969033),(1187,10330613552982870097937),(1188,106115691372688),(1189,106115422937242),(1190,1396215947962236935),(1191,1040457422434017446),(1192,16711868569),(1193,125909249630372),(1194,3514649),(1195,12483649703),(1196,11437512782895236112425),(1197,8707786537483153735837),(1198,455615133428830169469295992983),(1199,12544168821175362166809),(1200,121510330073116),(1201,7932955738440927092889),(1202,139653412757623),(1203,1769950941131726854),(1204,1531332181376016404),(1205,2072733),(1206,136903627571353),(1207,138551350435869),(1208,84628386424216047893815318),(1209,8707858611020311666852),(1210,139650191532151),(1211,12987016787981905764384),(1212,30528955996465789566951449),(1213,1031423832416952468),(1214,16711688373),(1216,8707786535833684967581),(1217,58337681342874771747242128),(1218,959369537316626589),(1219,15495773982006404784160),(1220,12986944727638283100185),(1221,8523368657784315240601),(1222,106114751766686),(1223,11437373172956055093273),(1224,118211594469399),(1225,9408708777331703873589),(1226,11363649243207575085076),(1227,138551888248956),(1228,1531291499445788692),(1229,125907236061293),(1230,12544348973407935283220),(1231,16711868617),(1232,1134992876326363195),(1233,10330559516384881221640),(1235,139652272201852),(1236,139654889734197),(1237,139652809531549),(1238,139650460000321),(1239,7969952814327443783828),(1240,139654955802683),(1241,139650056855581),(1242,17047724257),(1243,17046642729),(1244,17047027833),(1245,11437512780696078565398),(1246,16711950537),(1247,102816485245076),(1248,139654688415796),(1249,139654888595485),(1250,16980213917),(1251,1135017065582567465),(1252,139650862653469),(1253,869294245227561108),(1254,139642339205165),(1255,9298280527662651678761),(1256,1121495824360308884),(1257,990912328639144093),(1258,10330424393002091962376),(1259,10330568524683177787400),(1260,8117346601489669456017),(1261,17114292407),(1262,567041524507777975106390261784),(1263,8523251547150365302934),(1264,12618104419007823659030),(1265,1531291499445788740),(1266,837761898056687656),(1267,93393098625440303915671572),(1268,3088727),(1269,17114341520),(1270,2810137),(1271,1008892082800304153),(1272,869295895434600608),(1273,7969961814929762992278),(1274,1148518520494489624),(1275,105561236963369),(1276,869297544769233062),(1277,1040457421158719657),(1278,995415928669397190),(1279,1387199398630826004),(1280,1531274456680013844),(1281,9335119980317432512564),(1282,153933305774087),(1283,20871848054),(1284,1040450275608510665),(1285,105564391546944),(1286,11437661434118532382758),(1287,102262970998896),(1288,869291496448434329),(1289,7121267468501817540761),(1290,1062946280693858461),(1292,16711688375),(1293,1121502422369673376),(1294,117659958976631),(1295,869299194036560029),(1296,995415926924337330),(1297,8154447264016510460052),(1298,14228635732),(1299,14227767359),(1300,1062976521022054601),(1301,1711498158918287452),(1303,1531277205727518740),(1305,136352395354232),(1306,136352394838070),(1307,869295894964731967),(1308,5030515483991470279207996773105816),(1309,101167217877140),(1310,963875885588340800),(1311,1148524020201087152),(1313,1135044007576477755),(1314,186923151433795),(1315,193520556695584),(1316,1139541009463378020),(1317,1531270607986597908),(1318,74960485181075215837495444),(1319,959372835784401053),(1320,153933775577095),(1321,12953510069),(1322,819754096349077556),(1323,12618117933655130808342),(1324,1013430876867469472),(1325,1139541012483776624),(1326,127008962683049),(1327,51509978354137316664319504237193273360),(1328,138546787590185),(1329,124259512541362),(1330,837768498012233768),(1331,15302459513),(1332,193520556802127),(1333,14020088513050473832525),(1334,1008905832333312028),(1336,1031425481885761709),(1337,101167217803421),(1338,8449356444876615106632),(1339,954868682508107835),(1340,93696104699460626004828182),(1341,114860497212369227316109332),(1342,1026922978011357242),(1343,8707732492637753811089),(1344,8707678449438735253604),(1345,7969952817076222853268),(1346,1531305792627163204),(1347,37783433354953238614933524),(1348,98964436025403),(1349,101167217918117),(1350,106390084321065884673318929),(1351,819754647983407132),(1352,125906430894228),(1353,25692699239097478362071048),(1354,16711950551),(1355,8523427204579471048872),(1356,1040455772025569448),(1357,102266930438209),(1359,842274297536159913),(1360,136903694753975),(1361,17114341535),(1362,11544125607),(1363,1121499123700572329),(1364,138551351410741),(1365,102266662002753),(1366,1135009372893569078),(1367,1031430429688012948),(1368,990910679572963476),(1369,127008962560166),(1370,119860459159610),(1371,8117553783565471350924),(1372,84628386433217747979804692),(1373,2089190),(1374,12483076154),(1375,250093207596888775321025060889),(1376,828761849185149081),(1377,9335169524312118607992),(1378,16711688361),(1379,8449478082752980951085),(1380,104466155479194),(1381,954846687443263509),(1382,16711868629),(1383,869295894494970001),(1384,869295894494945425),(1385,34155881083312061513179161),(1386,17114644673),(1387,16711688345),(1388,1531362967366049812),(1389,11806353092076257017881),(1390,12544348967910376710164),(1391,1139537714687090857),(1392,16980484301),(1393,16980410540),(1394,16711753881),(1395,12581116343169574944788),(1396,12618104422856248696902),(1397,828761849185280169),(1398,2892087),(1399,12987016787982039982112),(1400,1135032458745028649),(1401,136901480063124),(1402,136902688022681),(1403,8449437544859045273766),(1404,8449437548157311680661),(1405,102763306790158905553362969),(1406,16711606441),(1407,1040457421293011112),(1408,1117002666804551721),(1409,869297544769233072),(1410,16711491737),(1411,118780098020886115820675078),(1412,12618104419006816870422),(1413,8523368657784583823529),(1414,7822284272946888998961),(1415,7896071249241727221809),(1416,136901345747092),(1417,140200484634795),(1418,136901345747101),(1419,828761848245362753),(1420,1031425481550143624),(1421,1031434827935908009),(1422,1040457421293019305),(1423,138550546104379),(1424,1031438677367636137),(1425,101166680973457),(1426,571997516237329525892201685056),(1427,864776898751234107),(1428,720662262378037393),(1429,1148520721598955670),(1430,140203169136814),(1431,1148524020201029789),(1432,1135012671294472216),(1433,56524071293059638718939280),(1434,15680241429891399680048),(1435,527420794121744440452060725301),(1436,8449581680390569533588),(1437,855786745484402861),(1438,10367507065323370291225),(1439,17047437516),(1440,990887036516016276),(1441,139103053643933),(1442,1139541012483276844),(1443,9187343339903450939544),(1445,986392784549593245),(1446,6899875013320668119180),(1447,995412627852337206),(1448,15385147566806989971476),(1449,12544348973407935168532),(1450,8117553783565672751244),(1451,7047448965910344532108),(1452,1031445275242553492),(1453,6789221573774105034780),(1454,1026920778182344745),(1455,869297544165146778),(1456,1148524020402372778),(1457,16980353181),(1459,102816686710932),(1460,2072781),(1461,139654889734324),(1462,15302459433),(1463,1139547059998621724),(1464,1135012671294603304),(1465,792357794110791564582921420848),(1466,11437373172956055117849),(1467,1026930677478465609),(1468,810740299487322164),(1469,9298122889035202355253),(1470,810740296265924657),(1471,1008905280966885441),(1473,71334482607099957166186636),(1474,1135012671427887157),(1475,138546787426345),(1476,138553766936617),(1478,125355600846960),(1479,900818889104326697),(1480,1135032458745356329),(1482,810740299487551540),(1483,66800973817955370804969525),(1484,105559894786089),(1485,125357210992681),(1486,136354743484457),(1487,1860020734655774742),(1488,8412670144302153113621),(1489,136354744041584),(1490,1116985074148745256),(1491,126458199982199),(1492,17047724250),(1493,1121502422235496612),(1494,869294245496037524),(1495,1062946280693899421),(1496,1012664271464551554390421651462),(1497,1031427131153162388),(1498,100617461899412),(1499,101167217803417),(1500,990891435434942618),(1501,3914933431841384533235083862605877),(1502,101167217844377),(1503,936859236700323909),(1504,102762421292397422382063641),(1505,1135043453592805429),(1508,139103053717532),(1509,1135028610454421532),(1511,13422764073),(1512,8449599696438547783828),(1513,74959525675627517491986504),(1515,1067421288924741676),(1517,963856087936147509),(1518,9335169519906755977269),(1519,139104865755256),(1520,1535756613347213332),(1521,990912328974688413),(1523,1040457420353380518),(1524,1139547059999383672),(1525,1786060),(1526,7896071254742171312181),(1527,139654957080733),(1528,900805694965194780),(1529,102262634881053),(1530,995407680587129010),(1531,9335065932722917834780),(1532,16980385820),(1533,9335047916675745185856),(1534,138551351279669),(1535,37783322697008994323177545),(1536,15369609389),(1537,118761551667357),(1538,1135017068534964277),(1539,109964048506944),(1540,1031440871222575148),(1541,77076917049170455246028952),(1543,9335047908976143605800),(1544,125355600846888),(1546,139653345673260),(1547,139103590260893),(1548,139102449279060),(1549,139102448680988),(1550,1144053408404865052),(1551,124258908332215),(1552,139653278392393),(1553,1148541063234584630),(1555,1026915277939769385),(1556,1148554807130169397),(1557,17047683113),(1558,990910679573143700),(1559,139653278539817),(1560,77078171504330310428106872),(1561,1139547060535492661),(1562,1026938370905522217),(1563,136347495735337),(1564,136354743648297),(1565,968391031967523014),(1566,900822184887853109),(1567,109962438058024),(1568,77076068480919862084280360),(1570,1134999469436608552),(1571,1117018609722859573),(1574,900825486711062569),(1575,139104865656952),(1577,9150580473189266333816),(1578,1117002666804650025),(1579,129757741654180),(1581,139654957080789),(1582,17047724245),(1586,1026938370905792553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c38d803b0ee9 0x1b5c433809905be 0x2f0c01886b105c2 0x2d1a3d4c7a90f1e) (w 0x25ac5f648bd84a6 0x22f44a888db96f6 0x303c35b48bd8f52 0x247623b8a5a91cf)) (q (w 0x1b924bfca2313a5 0x26963be878d0a02 0x1acc5fe82a906bd 0xd7e01884d315be) (w 0x1aac34f84f30d5d 0x134e018855d0552 0x134a50bc2a912d9 0x9ac46d899f06be))) (q (q (w 0x1ea433682e30596 0x1554353435f917a 0x55c02e44d38d2e 0x224c4b68a3c8cdb) (w 0x1ea4018835f0d36 0x154c356435f917a 0xd7c5d38a170d2e 0xd7e3d48031117a)) (q (w 0x237245ec5170f99 0xdac0e748db830a 0x14643e683eb0826 0x17e604c85f8839f) (w 0x15ec2be81cf1239 0x1c6c5ee8803039f 0xb8416f88170dae 0x154c405878f05c6)))) (q (q (q (w 0x1ea43ac85550fda 0x2fa41fe48dd86be 0x311c3c7491d87ce 0x13cc408496d86be) (w 0x10b43d8896d1006 0x1d642aa87ed11ba 0xc43d4835f0d62 0x1ea605f88ec86bf)) (q (w 0x1d4c3a38bff0e99 0x1a7c28086ae91bb 0x134c348899f12db 0x157450c82a7054a) (w 0x172269c35f0062 0x1312516c16302a2 0x742518c3610322 0x134c40c41d19426))) (q (q (w 0x296e1af88611483 0x15f2537c4d31865 0x2a7636b886790ce 0x1b5a5a4c5871481) (w 0xb4c16a871b039e 0x1d642aa87ed1006 0x1dd42698a6f14b6 0xd7c5208b490616)) (q (w 0x73c4478b00839f 0x200c19488930df2 0x1d642aa835f14de 0x134c01886b114b6) (w 0x1f7c211891c9603 0x22ec19e491d8fda 0x21a44ca86f916cb 0xd7c29983f50c3a))))) (q (q (q (q (w 0x1cc07c43f589a6 0xfd404480950dae 0x2d2418a830b11e2 0x73c44787b10692) (w 0x1d642aa8b01123a 0x28b4537880314b6 0x1ac41af8a4111aa 0x2d22039c03109a6)) (q (w 0x206403988171326 0x284a039c4d306be 0x154c51a41cf8352 0xd7c26980731016) (w 0x277a1afc4ff00e7 0xa4407243f58522 0x25d405f835f0dfa 0xc435a854d0fe2))) (q (q (w 0x13f43da40e580e6 0xc435a80e5085a 0x2054039854d0fe2 0xb7c16580c281cb) (w 0x1ad44ba82e10db6 0x1cc3c980e50062 0x28b40d588be8187 0x2fc07280c3051a)) (q (w 0xc435a854d0fe2 0x1a62061c07312ea 0xbf407a40e58596 0x2faa269c0310d36) (w 0xc6c1278a210912 0x1b34388876b113a 0xb8416f82cb0fde 0x28742a9c78505c6)))) (q (q (q (w 0x202e03980c30a9a 0x15ea447cb690e19 0xb8c25b835f17ae 0x55c071435f85be) (w 0x2aa42458099004e 0x2fc1af841117fa 0x2272071c4d31016 0x2e1435e87010182)) (q (w 0x153c07182e105be 0x262c62640e380e6 0x1cc269854f0e86 0x1ca071c80b01c6) (w 0x1ffa1afc0e318ca 0x1b423ffc0731316 0x13e43a9480b89f2 0x1cc2a787ff117f))) (q (q (w 0x38e1af80e309a6 0xb8418d88330af9 0x12aa1afc5870596 0xd7c35e80c102a6) (w 0x153c17085830a4a 0x27620a9c0c300e6 0x154c61a435f8912 0x30c039854d143a)) (q (w 0xc427f86ae89a7 0x2f3c039455380e6 0x134c0718553085a 0x11dc244878081c7) (w 0x39618d80e489a7 0x10408d45538b0e 0xbac35e40418912 0x228c2be87010182)))))) (q (q (q (q (q (w 0x1cc2a78861117e 0x38a060c0c301c6 0x130a3ffc0c310c2 0x6f435248338022) (w 0x122c0e0898d0212 0x252c24d8beb01de 0x1a6434786930c96 0xca416b82ef05da)) (q (w 0x1a5c06081bd8d66 0xc403980e30a9e 0x4345a7874c917f 0x56404c80450236) (w 0xbbc17686bd0e02 0x1cc07183290a9e 0x153c45f87ff0eb6 0x1d2a060c0c100e6))) (q (q (w 0xed434c40e388de 0xb7c165868f0d26 0xc4060869105c2 0x27d401880c301ca) (w 0x1f9a072c0c30062 0x9e42a2885d09e2 0x30437781a90522 0x1daa1dac0730a9a)) (q (w 0x1fac1da831b0596 0x30c039854d0f0a 0x10b44c543b581ca 0x2641af86ea8fff) (w 0x93c16280f30916 0xb2c35b86dd0dc6 0xfd437282e105be 0x3941da80bf0182)))) (q (q (q (w 0x30462080c286bf 0xd7e1af80c10dca 0x21762a281a910b9 0x39e05f842301cd) (w 0xb2c38185d51221 0xc8418d832305be 0xc860d482910186 0x151c20b885d14cd)) (q (w 0xd7c14881a904fa 0x39403983b5017e 0x1d2a072c0c310c2 0x16bc1c483a71272) (w 0xd7e216836b0072 0x12cc46d82df0e01 0xed627b8072874f 0x1d1c1da83a70ea5))) (q (q (w 0x1b84018869706be 0x1cc2a78a1d0182 0xc545b243a781ca 0xa8c51683b58b0e) (w 0x1b841d3874311aa 0x30c01886970182 0x396039854f01ca 0x3943f782e30f09)) (q (w 0x136a1d3c0730a9a 0xa440d483a713f2 0x153401886a70dde 0xe9e07280c100e6) (w 0x1b9414687a913c9 0xc434886fb05c6 0xa361d380e50182 0x1e3207ac0e501e9))))) (q (q (q (q (w 0x1e243be878317fe 0x39c19087870f22 0x9f42a3885d082e 0x3d405f829107ea) (w 0xa340d483a701ca 0x9fc05f81bc81cf 0x6a407383110516 0x30c0398031051a)) (q (w 0x2e12073c3a701ca 0x1cc2a780e701ca 0xbb432c870081eb 0x6f41858740837b) (w 0x12cc2498a2d05ae 0x1b84072875b01ea 0x39c01886970182 0x6f6039854f0186))) (q (q (w 0x1d6c46e8b3710a1 0x6f407a875101ca 0x1a5c06086e106be 0x153c0738a1d0062) (w 0x153c073875700e6 0x154c06140e580e6 0x2184018869b0062 0x10a44f940c38186)) (q (w 0xe9c06180bf0522 0x30e072828d0352 0x39421481531709 0x1d0c50e80310d2e) (w 0x39e039854f0186 0x12bc1d48acf0781 0x39c15181670956 0x1a5c370842906be)))) (q (q (q (w 0x30407280c3143a 0x306039854f0062 0x1cc2a584ff0de9 0x152c06088090182) (w 0xb2c3c540c380e6 0x2fc14889030ee2 0x153c3aa80c312ca 0x155c2a880310d5a)) (q (w 0x2184039854b0182 0x152c2a7875512ca 0x1cb2018c0730182 0x261a039c475090a) (w 0x1407040c18c2e 0x104439e40058256 0xb3437f40c39556 0x1b7a072c8f50e46))) (q (q (w 0xb9c37f40e7988a 0x1a0a07ac8e50e7a 0x7600c801d13c2 0x54e23280951401) (w 0x206a0b3c09f1769 0x82c0d741bd85d2 0x45213ec2810586 0xb8435c428d88ee)) (q (w 0x1bfc17286ba8643 0xe9e298872286bf 0x1dd21fac14b0225 0x27a42ac4417859e) (w 0x19b2249ca570847 0x55c07044db8296 0x52c02e45518066 0xb404c855101c2))))))) (q (q (q (q (q (q (w 0x16be31d865c8aa7 0x60c336c1a50391 0x1ab601685530452 0x2f6c398474781ca) (w 0xb3c16586ba8eab 0xf94042840c8ee3 0x10360c3826287cb 0x129a3c5c24f04f9)) (q (w 0xb3c1d347a980d6 0xfd607783f4874f 0x2fea1f6c45507d9 0x62c411480988e6) (w 0x17e60c885f890a3 0x64c130485d86b2 0x19e03387a8917f 0xa323d4c24d0a91))) (q (q (w 0x4e45d8428d81e6 0x235625988de8273 0x93446dc09f04bd 0x214e239885291bb) (w 0x402017c02f10b9 0x63413041018132 0x23960c689be90bb 0xb4417387750e36)) (q (w 0x26c1508b669223 0x24e61b68afe923b 0x2b024b2c2a104bd 0xa842af4975849a) (w 0x262e04f8a3a930f 0x113a046c08d07c5 0xb4438143e38492 0x300c5f549938e3a)))) (q (q (q (w 0x61c5ad49df87d2 0x27a61148b4c93cb 0x514196806b0951 0x217e42f83f680d7) (w 0x4024f9c1710345 0x9d2080c0f308ee 0x60413142758302 0x284e172871c93f3)) (q (w 0x247a51acb671535 0x26c36749f993f2 0xa743fd82e913f2 0x28ee2ff836693f3) (w 0x1224520c5190afd 0x1de40808b3f14af 0x1e4c16f82cb0e3e 0x296e3c982e10db6))) (q (q (w 0x26ba51dca3b13c1 0x24f24d7c3550326 0x30ac37e4a678326 0x2b0614e8bbc94df) (w 0x29be52d873f14de 0x1de40c682cd0e3d 0xa8404d891d04c6 0x2d9c1678778923b)) (q (w 0x27c48e86db0542 0x1e4c52d873f14de 0x26c4bd8c2e923b 0x1bf412682e90db6) (w 0xb9c38f873f1582 0x206c4d482d10ef2 0x26a252dc793123a 0x26c36d4a6f923a))))) (q (q (q (q (w 0x1cfc15082e9146a 0x206c52d881914de 0x159248ec793123a 0x257c34e45658552) (w 0xcfe1a1833f0f2a 0xcb21a1c969098d 0x9234ec0d3128a 0x90c5e0858f0b46)) (q (w 0x89a120c53f0482 0x288424642278b96 0x163e23b8b548487 0x90e2be8b690485) (w 0xf4401285a70c21 0x34c0328a4b06ee 0x2f8a032c3f70952 0x16fc52845a388ee))) (q (q (w 0xa1457545a78d12 0xa1412f45bf8496 0x6c44245cb8496 0xcb2308c019002e) (w 0x1e5611183cf10ee 0x89a43bc0a50d6d 0x2104196488583f2 0x27844f680ce9083)) (q (w 0x15e62448578928b 0x25a651a800f04b9 0x1bea4f6c0a50dad 0x1b62510c75b050a) (w 0x16aa51ac263014a 0xec400a4a4b827e 0x61c0c686dc94b7 0x2bae0c386b694df)))) (q (q (q (w 0x1c52580c1870df1 0x26fa59bc6d104ea 0xfc4714a8f951e 0x75411c4b49822a) (w 0x2d3e05288e48473 0x26fa5aac82d022d 0x2dee5378b6590ee 0x1cb25c0c0270105)) (q (w 0x2e2e2be8b6908de 0x11bc36482e50e19 0x2fe25c9c57d16d2 0x2da40714ba785c2) (w 0x11f452040e38afa 0x2ec45fb857c9763 0x11bc5f54bbd90fa 0x2e4a5e0c57d16d2))) (q (q (w 0x144c3864b9391fa 0x292e09b8a4a9787 0x2f1609d80911081 0x2f1e25f851717d5) (w 0x2b225e6c5170e59 0x9f6125827d01d2 0x11a623485110aed 0x1c6c3ba89ed1765)) (q (w 0x1ae2288c2e90e76 0x25d614e8975153e 0x2a7a13ac29d04e9 0x88c1964bd5850a) (w 0x2440664bd7827e 0x259c1384bd98276 0x2f76501858097b7 0x1a4246dc28711b5)))))) (q (q (q (q (q (w 0x2f963588be389fe 0x1cde39a8adf0e6d 0x6b25f6c0a516cd 0xdcc5bb41ad8416) (w 0x30e19480c28417 0x17a2462c0311189 0x3ec1d345e98062 0x24ce21c8932874f)) (q (w 0x239a494c24f1251 0xa7459b48e78766 0x4860d98120966f 0x2be2443c031110d) (w 0x4c40024af98316 0x2dde4518b92800b 0x90207bc05501ed 0xca41d34017802e))) (q (q (w 0xe9e1268a708483 0x1e52538c24f1665 0xe5c07b4145828a 0x92c537825c81ef) (w 0x13c439b4287850e 0x1cea3cac4e50e6f 0x2cce37c86b11582 0x1aea5c9c7950dfd)) (q (w 0x2b7c3684bfb8a62 0x300e537826297ff 0x26fa606c09b053a 0x2a2c12e4c0f8302) (w 0x10942484a8b850a 0xa060d482809827 0xb9c34c8bb30d25 0x2d2c5f54c2585a2)))) (q (q (q (w 0x29ca617c24f1857 0x11ec1fe4c338302 0x263a1fec43313be 0x29c08d49df9612) (w 0x30d60528bb29613 0x2d4422861f13bd 0x1eac27787f493bf 0x31065cf85ea8feb)) (q (w 0xb4417182e70a21 0x215e12688568a23 0x263a621c4ef0da5 0x22245b34c45848a) (w 0x84406288709113 0xa24125887f00b2 0x846429857c818b 0xaca438c19318ad))) (q (q (w 0x67c42d4c478302 0x312613782710342 0x1cf21f0c45f07c1 0x2bac4a14c4b85c2) (w 0x26c2064aeb8d7e 0x1a3a626c29d15d6 0x3094628c2e9014a 0x2cc619486b31662)) (q (w 0x309637d82d10dc5 0x264c490c2e71241 0x312e1748c4a9327 0xb24022820d16a9) (w 0x2d5607985471696 0x1bfa5a4cb490231 0x11345474c599682 0x124e2a6849298bf))))) (q (q (q (q (w 0x31862c286a30585 0x1a0e3cb86831105 0x162a2e9c5d30de1 0x317a3cbc2c3041e) (w 0x2d3c36d4883831a 0xb9c17488790e3e 0x318e052885c98bf 0x108e2a6842315d1)) (q (w 0x1eea632c2d10ee9 0x26b2633c3bb15d2 0x1c6a4d6cc5f10f2 0x218c50048bd917a) (w 0x1a0e3dd868290c7 0x317e28089bd0e51 0xc1db81e10105 0x11fc1ea8b410022))) (q (q (w 0xfc5a5882d0e5a 0x1aec127849b0916 0xba455580f50c82 0x47c09143b78ae2) (w 0x48e1de8c66823f 0x19840c18a5b12b5 0x18f252dc03f0052 0x10c3308baf0756)) (q (w 0x26b443c8b6a8087 0x169a4d6c3290ae2 0x1a24342854f0286 0x291c2d785588b4f) (w 0x1f2c3df854f0286 0x126457787c48d13 0xc343178a2f01a6 0x1640b680f896d7)))) (q (q (q (w 0x319e2ef804500ae 0x31a636c847f0ff5 0x319a635c20f0a4d 0x2da43964c6784b2) (w 0x31be17c875a98db 0x31c61308c4704bd 0x13b427c8a491501 0x1bcc46a86dc9493)) (q (w 0x139427f84f10dea 0x4400183848deb 0x162c293836b10ba 0x217623284a9078e) (w 0xad427f8b9314c9 0x111c6364a81859a 0x2f7e5ef87f898db 0x31ce1ea82310c79))) (q (q (w 0x2554049822116d5 0x50c2e8863b0b3a 0x10c0818a5a98eb 0x296e1c18b2c8087) (w 0x235e46b851311c1 0x21e44d689b51035 0x90c0798ba8936b 0x1cfa121c24d1592)) (q (w 0x26d412186638cc6 0x26b440d82f707de 0x21e43ae82f90ef2 0x31de28c8b3e9753) (w 0x1de2489c9131245 0xbdc4da82431362 0x21e44d6881b07de 0x1de41278bf48487)))))))) (q (q (q (q (q (q (q (w 0x1cfc165857d16d2 0x26b440d82f70486 0x1ff2121c8791752 0x92c54548c39186) (w 0x26d600f8bbe935b 0x1bdc5d4c0a50b95 0x9e618d8278977f 0x2bca062c0c5035d)) (q (w 0x271c37d41af814a 0x841f149c7937a 0x2d44c7882104da 0x2fd64cf87ee87c7) (w 0xc43904c7987c6 0x277a63dc55911f6 0xeac1e04c7d8aaa 0x161c52c84ad106e))) (q (q (w 0x8f411f8740906f 0x160c10a8324847f 0x4ae2c388370256 0x20de3d584fb0de1) (w 0x1eca52cc83b15b1 0x20ec4894c7f9826 0x244e2f7886f0bda 0x1f9a32bc6570709)) (q (w 0x32063f586ef09ea 0x2d45ec8a590b75 0x24456e4a598122 0x320e10d85aa95bb) (w 0x32162dd883b15b9 0x1fea431c8631571 0x321e3a887e514b2 0x32263ab8a590fd5)))) (q (q (q (w 0x5f2645c4c90a4d 0xf6a0bec57d1762 0xdac2158a090a86 0xf6e1f1880f0fe2) (w 0x2802504c28903d5 0x90c4204ae795ce 0x2442646c0b50286 0x52488c2e913da)) (q (w 0x25a2014c0290306 0x14043844969853e 0x63c1054c8f8e32 0x1b745b286f70dce) (w 0x9344b482e705d2 0x1b5428086c48417 0x82c6478b4f16cb 0x2a4a105c2e705d2))) (q (q (w 0x113c5cf43498692 0x26f41054a938bd6 0x2e7e16887751222 0x1dd4488899f0415) (w 0x86c3e2420b85a2 0xb9c1748b7a9923 0x1dd4488824d12d2 0x22c549496985a2)) (q (w 0xdc45738adb092e 0x118c05a8221028a 0x1c1c3858a938286 0x90c48f87110e32) (w 0x2b9e1268c6305ce 0x1b0c3638a930d99 0x90c57386cf0daa 0x63c5ae4a9385d2))))) (q (q (q (q (w 0x2a4c3808a8f0eae 0xba45cf820b12d2 0x82e168877505ce 0x9940d788830d71) (w 0xb443ba89110416 0x271a0d7c2e905ce 0x1b62105c813108e 0x220e58a8aa71426)) (q (w 0x211430f85bd18f1 0x2b6c3d985eb0bde 0x220c37d82210a02 0x1f3c121820b0ff6) (w 0x82e3ad88130f3e 0x220e0c0829f1469 0x25a640989cf0df5 0x1ecc4de8adb0ff5))) (q (q (w 0x263c42285eb0a02 0x1bec11089690fde 0x1dd416782451106 0x90c3ad820b1326) (w 0x21240d788171026 0x18320d7c1af102e 0x159c2b4837b068e 0x141c5a885770196)) (q (w 0x18042738341175e 0x19e405885950b2e 0x118c20387270e56 0x1cd2065c84f079a) (w 0x65400f88a109e6 0x86c065826d01a2 0x167c2da8b73042e 0x18dc31c88450bea)))) (q (q (q (w 0x3244bb86350c7e 0x312c17186bb01ea 0x118c0a2814301ce 0xfac20a40cb8486) (w 0x32c4cf87288417 0x1c8439c8a950e66 0x2d544e940cb85c6 0x3004396434188e2)) (q (w 0xeac23f84ac868f 0x27a441681f50a36 0x161a1bdc183008a 0xdec11885b5922e) (w 0x2dca1a3c341068e 0x21142fa8bdb1906 0xdc431a863f092e 0x50c2318977028a))) (q (q (w 0x32439483470e66 0x19e407a80c30486 0x312c35d87270e56 0x155405a82e30e72) (w 0x3446488b72868f 0x50c06485b90bd6 0x16ac0d0836686f7 0x31f41368bdb0bfe)) (q (w 0xdc424b837b108a 0x1ccc0a18463028a 0x15541a38373137a 0x39c0658731016a) (w 0x1c9c39586790486 0x32e17187210e72 0x16f41f181eb0e61 0x17ac2f788450c3e)))))) (q (q (q (q (q (w 0x1ccc2808b730e52 0x6cc11082ab18be 0xca406487210196 0x1ce4393872b0486) (w 0x280439840cb85c6 0x3dc00a8a5b0112 0xf4c1a9802b1076 0x14045b987290bda)) (q (w 0x118c02180e716fa 0xb1401f87330e5a 0x122c49483b71696 0x93c18d86410936) (w 0x1cec39c86bb0196 0x3d412180c905c6 0x32e0d780c31896 0x257c067837513c1))) (q (q (w 0x176c41d89550b62 0x2d43d985e90bae 0x1fbc3ad89bd07be 0x24c0188a9515fa) (w 0xe0446441a18e7a 0x2c410d8c750b2a 0x24c1218887015e 0x2bb457743478286)) (q (w 0x112c0b88499118a 0x18cc63a87d11192 0x86c111859710b6 0x2c4345879f0f9e) (w 0x50c0498243110e 0x2bbc0b8812c86cf 0x18ec46288c9145e 0x17cc42288311076)))) (q (q (q (w 0x2012096c5eb0bda 0xd9c5d78517068e 0x4b45b98bd7042e 0x32444380b1015e) (w 0x1a2c3cf87cf01ea 0x1cf40498c4b0db2 0x90c0d087fb0286 0x1f421b3c4070f66)) (q (w 0x24a45a582c50086 0x10e127831b0916 0x2d43f7899f06cd 0x50c021875b110e) (w 0x204c12181a10ff6 0x312c36c873d0126 0x221a021c0f50186 0x26f405a87fb0286))) (q (q (w 0xe120d0c73d0eb6 0x307c1e9835309a2 0x1f440158b2b0f16 0x2d2c16280e907da) (w 0x684127831b0916 0x10c60289690fde 0x205c39e86d90126 0x30c07a8c4b0196)) (q (w 0x90c1f780c9035e 0x18f408180288057 0x8c45d783ab0762 0x1cb4077804500ba) (w 0xb0c5a582c503aa 0x62405282608087 0x1ec440884f31006 0x200a065c73b049a))))) (q (q (q (q (w 0x20441e688a91146 0x1b5c172871b17be 0x32e01587b10196 0x32c3ba82cf1539) (w 0x219c01540cb8056 0x32c17086d70343 0x2aec26781cc8197 0x14643e68a630b06)) (q (w 0x245c11880370af6 0x1c6c0c0824d0b0e 0x1b5c167877505ca 0x6bc43187ec835f) (w 0x119438d85bf0eb2 0x1b5c5ef809105ca 0x32c015873b0342 0x6be05a88868197))) (q (q (w 0x1fb40d78c310eb1 0x1fe43e681430b46 0x24c12188fd14ae 0xb7c38d82e10dae) (w 0xac06582cb0eea 0xd4e16687748197 0xac065884718d9 0x1ce4569873486cf)) (q (w 0x1aec17286ff1146 0x211c5c587330e52 0x211c3b84371933e 0x211c1af43758eea) (w 0x1ca456986ba86bf 0x2e2c39c87350e66 0xd7e1af88a3154e 0x1aec398809110c5)))) (q (q (q (w 0x211c4de87330e42 0x15f422c89db06be 0x32c1b3837106ea 0x267c5f8435f8056) (w 0xc6c35e81af0eaa 0x228c2c386d50da2 0x1dd44b586b913de 0xb8416f82cb174e)) (q (w 0x32c1af82530126 0xfca065c02b0486 0x1be43e587591072 0x126c126885c86bf) (w 0x195c13e43678636 0xf1c1af831b06ce 0x34c2548345003e 0x20ec2de863b07ee))) (q (q (w 0x17b42f785f3108a 0xcb43d880ad0bd6 0x8842808145178a 0x9345ef881108ca) (w 0xb943ba873b0e36 0x4ec167809105c2 0x32437c81a10dae 0x686065802b0486)) (q (w 0x2d1a13ec96b0055 0xc041435f93b6 0x7940f083d9137e 0xb2448b81d703ce) (w 0x2a540b5848d08a6 0x9342bd857d16d2 0x2964640416b863a 0xc6c5bb8bf901c6))))))) (q (q (q (q (q (q (w 0x68413e858702d6 0xca41f7802b0196 0x11142ad40e38192 0xca4064816b01c6) (w 0x6842c3827d07de 0x321c36740e38056 0x1b341108c8c82d7 0x32c35b86bd0daa)) (q (w 0x2964377436784fa 0x26d406943718dc2 0x17bc41d85bd07ee 0x17c419683c70bda) (w 0xd9c64483710442 0x26fc266808902d6 0x14840eb81e50a4e 0x114c2c187a90592))) (q (q (w 0x2f044f7848d08a2 0xc7418d80e3133e 0x90c1f7824d0b0e 0x11645b480cb0ae2) (w 0x6842bd85070afa 0x3241af827d0056 0x38e0d080cb0652 0x1b540b5c4f50da1)) (q (w 0x21f416788a30d6e 0x9f401580cb0eea 0xc743cb402b81c6 0xc6c58986408197) (w 0x452071c25f0566 0x982038c11900e2 0x93405281a1830e 0x79405280e283cb)))) (q (q (q (w 0x9342ab83290192 0x38e1268c630056 0x8c431e83d50e59 0x211441e41e5808a) (w 0x8ec2a786530266 0x10c3908c7b01de 0x79448b848b00ba 0x1140c189e9105a)) (q (w 0x9f627f873883cb 0xd040f280e70056 0xac07180f50486 0x2d44296806483cb) (w 0xd0623184a91076 0xc6c48b82af1645 0x3d42ab83290192 0x85c0e5435f8056))) (q (q (w 0x17d41378b73032a 0x153c329865f108a 0x93c157872118f6 0x3241af80430476) (w 0x3d42ab82430652 0x38c0f287330056 0x72c13e80e68397 0x1752071c02b01c6)) (q (w 0x194c42288c5032a 0xabc2c38559122e 0x155c12180c9170a 0x2aa401882530056) (w 0x31ca0e5c0e30652 0x2d2c4168beb007e 0x93c18d849b0916 0x38c1948aa90396))))) (q (q (q (q (w 0x6540ba869c8397 0xabc0f2c8c51192 0x90c19480c9170a 0x2cb21afc09304a6) (w 0x93c18d849b0502 0x167c4b880ad06be 0x197c42285f510d2 0x1fec2ac81430ca6)) (q (w 0xc401585570396 0x38c17183291552 0x17d410f8a5e8397 0x1564329865f108a) (w 0x8f4018821f8486 0xac1948b850503 0x39c171879f0f9e 0x276c07182530396))) (q (q (w 0x177c10781ec81c7 0xb440df41cb808a 0x1145ab85de841f 0x13f463f880c86bf) (w 0x2b4409836789ca 0x21144c782710fde 0x153c12188fb0ca6 0x1ddc3ad82450056)) (q (w 0xada1b8c0e3041e 0x18140b980ed0ada 0x18b431585910b86 0x19c230845b0932) (w 0x50c121832d00d6 0x197c2cf8b6a80cf 0xc044c786551076 0x194c422826f03f2)))) (q (q (q (w 0x197431d854f048a 0x72c2c240ed91f6 0x5ce10b818106be 0xcb40b9821f0df5) (w 0x23ec0a1865f0bea 0x153c12283710ff6 0x1f3c3cf87770eb6 0x30c0158243041e)) (q (w 0x83a0b9c0e31326 0x16fc4c941cb81c6 0x38e07180c302e6 0x38c0b9ca610df5) (w 0x1b12071c1cb0056 0x139427e86d31826 0x9bc0ca81cc8397 0x194c42286c312ce))) (q (q (w 0x16ac00f854f126e 0x1b5410d86730d8e 0x34c06680630162 0x90c19682170b3e) (w 0xba449b865f0bea 0x13c436a42b78056 0x2245d983718da2 0x60401582b706eb)) (q (w 0xba435d82e70d72 0x2d40e586cc856f 0x72e174802b015a 0xefc52581fd0a09) (w 0x117c2ba883517b6 0x9241238a6b07e6 0x9c429c853d0a7e 0x90c36a81cb04da)))))) (q (q (q (q (q (w 0x211436386730d86 0x1954427883b0ca6 0x4dc015854f126e 0xba435e82b7027e) (w 0xb9c35c86bb06ea 0x202a09bc02b05d2 0x32415986b7074e 0x26fa09fc5570652)) (q (w 0x1b3c19683410112 0x6cc0c0813713de 0x1ae435d8243027e 0x167c2fa865505ce) (w 0x24dc32e863b0cbe 0x1b5209bc02b05d2 0x2f5435b813f89fe 0xb9c35d86b9026e))) (q (q (w 0x204c09bc02b05d2 0x72e071832917fa 0x2b405a83670fdd 0x156432f859f17b2) (w 0xac3ad854f0396 0x38c5fe81370db2 0x324403241cb8652 0x1ac25480b106ee)) (q (w 0x18ec5ec80d31156 0x1974196859f1076 0x1194489865f0caa 0x6cc0e587fb11f6) (w 0x4ec3e7802b0486 0x4dc3ad86d90122 0x5cc071832917fa 0xca45fe81370056)))) (q (q (q (w 0x1afa09bc9db01c6 0x4dc49582e905a2 0xde41e840e381c6 0x183c24c84a70742) (w 0x28bc18685a90c5e 0x2d438c87f70432 0x34c06680630162 0x17d42cf883b0c76)) (q (w 0x23ec32f86550cba 0x155c12185a70d12 0x4de07188fd0056 0x93409b80890341) (w 0x23ec32f85f5065a 0x5ce01582430eae 0x9c412482470b21 0xc3432980b1108a))) (q (q (w 0x178c2f2854f11f6 0x1c1c38582f50e02 0x87410d82230cee 0x15e43a541a18486) (w 0x23ec50e881d0b46 0xcb42f7886f0ab2 0x15c401582430342 0x38c12980fb056a)) (q (w 0x22409b832c8343 0xacc32f8b670bea 0x6843ab817311f6 0x155c12183290192) (w 0x311c4df41378056 0x318c09b417396ce 0xb7c38c4137849a 0xb7c39041a18e72))))) (q (q (q (q (w 0x4dc0d041cb8e02 0x2c403188848343 0x221c4d188c50502 0x1d5c3cd87c70126) (w 0x21140d081db0e72 0x90c2fa832d0ca6 0x31ec32f859f14a2 0x792031c02b026e)) (q (w 0x72c36e86ff0126 0x1e5436f41a18486 0x5c42c941cb89fe 0x232419f80b1015e) (w 0x72c0498887118a 0x90c1f780c90d12 0x23f40b8ca510aae 0x920e5c02b01c6))) (q (q (w 0x15ec28a875309e6 0x1d2452885a90b42 0x1d3c2d1874a83fb 0x33452b81fd0166) (w 0x72c39080931346 0x2f5c10e821b0342 0x20ec196806309fe 0x21142fa88690b3e)) (q (w 0x31ec329865f0caa 0x4dc15780e30486 0xac2ab83290192 0x1fcc2bc8bea80c7) (w 0x2ce22387f709e2 0x2ca09bc4f10fe5 0xac031814311fa 0xb9436a406381c6)))) (q (q (q (w 0x6865e080e28167 0x248c035883900c9 0x21142cf883b0c76 0x194c32f86550cba) (w 0x244c04888fb0397 0x1ae4385870108ca 0x24da0fec2430e26 0x2cc0fe42199086)) (q (w 0x244c0e540b38056 0x1f1c3fb88fb08ca 0x5cc04486d50eae 0x90c19480c90166) (w 0x684031802b0aae 0xb9410e82188167 0x2ae40588b6a8397 0x167c41d863b17b2))) (q (q (w 0x197c32a865d0436 0x24447d8145065a 0x1c2c38084651226 0x13fc33b87130d72) (w 0x16020a2c2430396 0x7320e5c51912e6 0x106c224836b0362 0x2fac1f5820b0196)) (q (w 0x2d400f87e50396 0x167c5ec80d3015a 0x1bc447d81810cbe 0x9341f786cf0ea2) (w 0x5140b9808909fe 0x38c03181a10166 0x324194802b0aae 0x2c405a8b6a8197))))))))) (q (q (q (q (q (q (q (q (w 0x167c41d863b019a 0x23ec32f86550cba 0x13fc2ab85a70d12 0x14d40d8c2230436) (w 0x5cc04482170196 0x18c0d080b3028a 0xca4015855701c6 0x23ec29a40cb8192)) (q (w 0xcb42f7886f0397 0x68405981450196 0x18c071802b0486 0xb9416f86ba8167) (w 0x32c19086fe8197 0x51617086d48197 0x68603180b30e72 0x2e2c2be82e117ed))) (q (q (w 0x18c07180cb1762 0x87c03241cd8166 0x32c0b886bc83fb 0x167c4348653108a) (w 0x86c5eb86551076 0x31ec32f85f5065a 0x6c4399420b8486 0x82c04882e10e42)) (q (w 0x31ec32f85f5065a 0x90c05981cd0342 0x2ce03180e30056 0x4ec4f78b7706e1) (w 0x38c01580630166 0x1adc2df86b880c7 0x6861278a8a8167 0x1f22031c9db00c5)))) (q (q (q (w 0x10c36f41cd8912 0x7360e6857e8087 0x82e3b982cd0e31 0x7e40338915044d) (w 0x263c138826f015e 0x1e6c16682450602 0x17d431d832d0ee6 0x197c32e88450b82)) (q (w 0x18442ac86890ca6 0x90c3ab87f70a9e 0x3ec031802b0aae 0x6fa033c0e311fa) (w 0x13f43844219859a 0x1c5c2788715129e 0x2f5c58781951892 0x17d44c7826f065a))) (q (q (w 0x914329865f108a 0x1c2c381854f11f6 0x86419487010e0e 0x6c43a0421d8486) (w 0x87c0768534843f 0xca40648c710112 0x29445eb84ff0aae 0x197c2fa832d0b3e)) (q (w 0x197431d8a470486 0x1782124c21d0396 0xbd42a782710162 0x319c5ad42818e82) (w 0x6041af42b78dc2 0xd7c52642f58de2 0x155c06480ed0112 0xa0453782b7042e))))) (q (q (q (q (w 0xbd41248a470476 0x294410b821b0b0e 0x167c31d832d17ae 0x197c32e88450bea) (w 0x86410e81cb0ca6 0xca4064806709fe 0x18c2b8802b0486 0x38c47e825301f6)) (q (w 0x2d0c44e813680cf 0x1fdc166871314ae 0x23f403381430eda 0x19e03180e30056) (w 0x1ce2076c0630ee5 0x19c076c0ed0596 0x1db416587328397 0x1dac11f898e843b))) (q (q (w 0x1cc211fc7230e82 0x8fc1658721188a 0x4ac2bf423f8486 0x5c43a0412b8902) (w 0x21a4329884501ca 0x2f5c32a883b0b3e 0x197c2fa832d0436 0x1cd20b8c24318f6)) (q (w 0x312439b424989e2 0x1c9c390854f048a 0x4ac0b882cb0e56 0x21142fa8bd7047e) (w 0x31ec53286530cbe 0x90c19481cb09fe 0x19c07280e30056 0x4ac10e417180c6)))) (q (q (q (w 0x31ec3298845047e 0xca403381710286 0x19e03180e30056 0xac5df8a490415) (w 0x4ae071806700c6 0x5c638185bf0dc5 0x1bd20e5cba90db9 0x13fc10c81cb0b7e)) (q (w 0x19c031802b0256 0x3b6076806781c6 0x3b40df82cb1501 0x18c03380e30056) (w 0xb3c2378ab480cf 0x21f45d88bbd0afa 0xcb40b8821e81db 0x1afc48984ff0122))) (q (q (w 0x76c121876d0ee6 0x13c45ff412b90fa 0x9bc42d819f0da6 0x86c2a7824504e2) (w 0x1adc1968bd70d7a 0x13fc42285f50166 0x24dc36a86530cbe 0x4ac16786c30d8e)) (q (w 0x27bc43e81db0486 0x19c071802b01da 0x9045fd402b80c6 0xca403180670056) (w 0xb9c631871e8057 0x18e015824d1036 0x1f4c3ae84e907b5 0x211428087b50f42)))))) (q (q (q (q (q (w 0x17bc2de85eb0c3e 0x20541108243065a 0xac3fe81430dfa 0x18c58a88fd1092) (w 0x1c7a031c02b1032 0x19e01582e7169e 0xac03388fd1035 0x17d44e6832c80cf)) (q (w 0x1ff40a185590cbe 0x181c121871f00ce 0x19e01580630aae 0x32403380a502e5) (w 0x19e03185570652 0x26b437e89b700c5 0x1c7a031c02b00ce 0xba440d82e502fa))) (q (q (w 0x19e01580630db6 0x13a43f88383101d 0x1fc2071c02b016a 0x38c3ae8a091402) (w 0x12a41a2801f078e 0x16f431d83f701a6 0x17b42f785f31076 0x8843da832d178a)) (q (w 0x2a9c40a86fd0a02 0x1c7c048813b0486 0x19c3fe846505ca 0x38e01580630db6) (w 0x18ec491853f03f9 0x195432e859f1076 0x181c47d81b10cbe 0x2443d087d30eba)))) (q (q (q (w 0x90c489832d08ca 0xac3fe88190276 0x3b42df89b881db 0x1c7c03380e31032) (w 0xac03186db05ca 0xb444d8881a80c7 0x18e01580630ef2 0x1f4c3468223068d)) (q (w 0x305c40388150f42 0x90c0d782df0e3e 0x23f43fe80930286 0xca44d482e10db6) (w 0x19e01580630e7e 0x168424c88ef0049 0x4b42c8858d0c5a 0x232451780d302f2))) (q (q (w 0x20c441d85bd0c76 0xcb42f685ef0be6 0x6bc05780b100ce 0x1e843468243110e) (w 0x1ff440a81430126 0x1c7c60b880711fa 0x26a417086db05be 0xac19480630e7e)) (q (w 0x1bf41498b2280cf 0x1de417086db0916 0x1c7c033875d0596 0xac031873f05be) (w 0x205460b880709ea 0xb8436d83291352 0x18c39f82df0e3e 0x167c0f240678056))))) (q (q (q (q (w 0x197c42285f510d2 0xc412185590ca6 0x1d7440c873f0126 0xca406482af0056) (w 0x2052071c06300ce 0x30741c980ed89e2 0x26a417080e30286 0x2064031873f0652)) (q (w 0x2eba071c02b00ce 0x1ff40af858f18ee 0x4ae11886db007e 0x61412a8017100d) (w 0x1bf404987a102ea 0x14540768806802f 0x17c4d180170b66 0x195441d88690462))) (q (q (w 0x20642ac865f0b3e 0x38c245803100ce 0xb2c3bc86fd0db6 0x26a417082df0e3e) (w 0xac19480630e7e 0x38c245812b0286 0x1b6c19489a90dfa 0x1de416f871f05c2)) (q (w 0xac031873f0596 0xac0338819136e 0xae1738816802f 0x61c53940638e36) (w 0x38e58a80f480cf 0x38c37d82e70db9 0x5c3ee406380c6 0x4ae0c9885681c7)))) (q (q (q (w 0x18c00b887b0fbd 0x121c58a86ec825b 0x21ec39741738afa 0x18c096817305be) (w 0x21ec387412d802e 0x18e00b8063025a 0x93c18d85791855 0x121423a8bea825b)) (q (w 0x5f6149888a82e7 0x18c0cfc2e50dad 0x67c38d41b18e36 0x1b6417386b8833f) (w 0x6fc1748a12837f 0x21e40d741bf80c6 0xa7c444855e8397 0x1b2c0f2c87d0196))) (q (q (w 0x6fc0d88063002e 0x82e172870e83fb 0x72a10cc017159a 0x1f5c423872f011e) (w 0x86409d80170e9a 0x6fc0d881fd03ca 0xb9436e41bf80c6 0x18c0df81cb8d6e)) (q (w 0x5c62787de837f 0x6c457e81be83cb 0x6fe23986ea8363 0x18e03181b10395) (w 0x13120d8c911102d 0xb8c39d41cb86c2 0x7940d8c8170362 0x15c11885de83cb))))))) (q (q (q (q (q (q (w 0xa7c0c08b1683fb 0x302a10cc0170e5e 0x81410c421b849e 0x1bb40f280630652) (w 0x7b210cc0170fc2 0x27a408c82bf1282 0x10c5a08183008a 0x30ca021c0a700e6)) (q (w 0x26843ba421d853e 0x87639e8aa7043a 0x16542e384cb0345 0x2084136824703f2) (w 0x211430f89df131e 0x50c42080cd0b72 0x1aea0d1c0b50aaa 0x1ccc1fe821f85d2))) (q (q (w 0x17c56687310346 0x1c8433c872b00ba 0x18c553831d063e 0x161c31182f703ca) (w 0x79410c8063043a 0xaf403980708347 0x1cc0c181ec80e7 0x10c48b8231007e)) (q (w 0x18c553873d043e 0x68c04481e50432 0x30c0448b108087 0x10e0f281a30086) (w 0x1ce14980c90435 0x5f40398a430ee9 0x10e0f282190086 0x1ce02286510029)))) (q (q (q (w 0x1720bec475156d 0xa4304811b00b6 0x1144f4835d090a 0x1140be8beb0306) (w 0x2ff410c8063014e 0xca420880430652 0x2ac5d940298086 0x68e17486b68087)) (q (w 0x68c0ed80fb16f5 0x39c01486fb00c6 0xa437d8c650052 0x2a9c170872e8053) (w 0x105c00b8c190d96 0x68e00b8c190d96 0x15f410cc47317d5 0x18c10881a28437))) (q (q (w 0x15f2031c1e50052 0x18c3768b69037e 0x1c3a014c0170052 0x18e00b87e105ce) (w 0x68e12282f9131d 0x4ac0dfc4f10e29 0x1c644c982e90d72 0x3d4031802905ce)) (q (w 0x7960c388568257 0x264c07a82e50db2 0x18e031812b0e3a 0x172a095ca2d1239) (w 0xb6c3af421d8152 0x87e4c987910e0a 0x92c10f831b18c1 0x886527824b18c6))))) (q (q (q (q (w 0x882111c01304c1 0xe5c28e422190f6 0x90e27a8788847f 0x1ad2123c42106d9) (w 0x2ae2136c7e3002e 0x31443f42818122 0x2d7a062c2890496 0x2aea157c1c103aa)) (q (w 0xa842ae42b78992 0xc36642828085eb 0xa02190c8630f09 0x2bec3c24281967a) (w 0xd0628b8780867f 0x1cc20dac1b513e5 0x1aea1a3c0310a9a 0x227a1afc73d05ba))) (q (q (w 0xe621afc35f0c86 0x58e19e833502c6 0x14c1b285c90369 0x7fc33e80610f8a) (w 0x95406780cd023e 0x167c5ba827313c2 0x1874422861f10d2 0x24c11e80310c26)) (q (w 0x13cc3c64053816a 0xd9e0f98aa8836b 0x2c221bac2af022d 0x2aec4074379808a) (w 0xcdc18788ba86f7 0x11944c4430f867a 0xe1605582628707 0x2c41cf85f70699)))) (q (q (q (w 0x28bc252838306ee 0x18ec06980cd1156 0x195432e859f1076 0x153c04885590cbe) (w 0x151441940b188ca 0x2d82069c26304ba 0x11742bb4377849a 0x27c13043838ad2)) (q (w 0x2e005817c8727 0xabc0ea810503e1 0xb458c439f8382 0xede15181628743) (w 0xcf419b82330731 0x40e08182ae877f 0xf4601c82a303a5 0x43c286850902ed))) (q (q (w 0x118c0468a2f16a2 0xc42ac86551076 0x28b406b88c082ef 0x118c2858a7a81af) (w 0xf660c189e887a7 0x58c19b82350731 0xeb41e043db8546 0xf0651c8338875b)) (q (w 0x22e21f1c2f70669 0x13241b443fd849a 0xdbe264836e86d3 0xdea20bc4b306f5) (w 0x13641bd441b89aa 0x112626b837a888b 0xdea22dc4c90f79 0x14941bd41a98352)))))) (q (q (q (q (q (w 0xdae1b5837a88bb 0xdea0d3c1a706f5 0x253c1bd41ab8356 0x5be0b7837a88bf) (w 0xdea230c93d06f5 0x243c1bd449b8982 0x12ce514837a894f 0xdea260ca9906f5)) (q (w 0x2a5c1bd44cb9046 0x133e470837a899b 0x2b52268c5cf06f5 0x2acc1bd44d58992) (w 0x1366492837a89af 0xdea282c8ad06f5 0x12441bd450d97ce 0x1476585837a8923))) (q (q (w 0xdea292c9fb06f5 0x21941bd452794ba 0x14d6592837a8a5b 0xdea29ec86d06f5) (w 0x73c1bd453f8ffe 0x163657f837a839f 0xdea2c9c8d506f5 0x21441bd45979272)) (q (w 0x168e46c837a8b43 0xdea2d3ca6706f5 0x2c741bd45a995be 0x16f62648c428b67) (w 0xdea2e0c4c90fe9 0x1324062437b91ae 0x13262648c6a818b 0x2e0a2e1c4370801)))) (q (q (q (w 0x3dc02e45c786ba 0x7d441781d5057e 0x3bc083898d0572 0x17261d483b3008a) (w 0x1dcc2e7c8b50f19 0x178623b87c88bbf 0xcca2f2c24d1755 0x17b61cc805d00b6)) (q (w 0x17be24184730f91 0x26322f8c5df1029 0x5461df816302a2 0xd8c1b588250fd5) (w 0xca44528b2e82c7 0x1abc0148814877f 0x155c15282a90f1a 0x8443fd45f38366))) (q (q (w 0xb4c45187128bef 0x24c0298ad88bff 0x1a143df87e51846 0x1ff435487870fb2) (w 0x1fda2fbc7fb0bee 0x1bc44cf87ab0a02 0x180456287868c03 0x17de3c38ad70bee)) (q (w 0x10bc14a82a90981 0xa5620b855b0aba 0x2712300c2df0bed 0x1b3a303c71314ae) (w 0x1804303860f85c2 0x1722fbc7fb0bee 0x9ba2a9c5530176 0x7160ca81c5146e))))) (q (q (q (q (w 0xcea300c4ff0ff1 0x17fc09b433b9292 0x1ff42c3830b0eda 0x17dc3fc87fb0fee) (w 0x1fec28c89c4826f 0x15fc5b1860e8bef 0x17dc38945ff8f0e 0x1e1c17082df0d9e)) (q (w 0x4de3fd81370bfe 0x25022fbc8610ff9 0xc144a58337045a 0x15f2182c28b1606) (w 0x61c1c245ff88e6 0x183e14b840c8c0f 0x7b2308c1370e66 0x2be43f9461d92ae))) (q (q (w 0x1ccc14b861109e2 0x1cca2fbc5f7026e 0x1fda308c137013e 0x8443ec45f78bee) (w 0x17dc3c387fb002e 0x184420645f78d52 0x17dc09b8733053a 0x188e04f88be8bef)) (q (w 0x174a316c4170a91 0x18445da45f78bee 0xcb2317c1370e66 0x20ec32f85f501fe) (w 0x6341c946338caa 0x18e60ed8ae28727 0x1ccc2fb897d0ff1 0x14192463d826e)))) (q (q (q (w 0x18bc30888dd04c6 0x85400b86a90542 0x11cc2c387d90b06 0x1ccc2be8b6917d6) (w 0x1e1c3fd87fd026e 0x162fb87f90c7a 0x1b3a09bc1b30051 0x1704378432585d2)) (q (w 0x1706423855b086e 0x105c144829f0981 0x1574210843706da 0x20da2e0c55b0b82) (w 0x211c2e087f3086e 0x2ac47245c18abe 0x1e1c16887750bef 0xa6c3c3891f000a))) (q (q (w 0x155c00285710b82 0x5c4be87868b83 0x1a8a2e0c5c10fb2 0xddc19a858503ba) (w 0x179614d85e50616 0x1c4c12682db04d5 0x1404f818d04be 0x18462e086a90542)) (q (w 0x2eda317c2f10e25 0x170435482a10c22 0x77c07783748b83 0x1c4a308c625131a) (w 0x162a31ec00505da 0xdac20944c98992 0x18be31780048b17 0xf1231fc0ef00b9)))))))) (q (q (q (q (q (q (q (w 0x247c3b68787052e 0x1c4c002857105b6 0x18bc367863d0e66 0x18062e086008c5f) (w 0x18bc378863d0e66 0x15c4031462f8fee 0x18f6168876c80c7 0x12192c3250009)) (q (w 0x215c31e465185c6 0x5c3ec86510e66 0x2dfa192c325000a 0x18bc00283250302) (w 0x1aa42b889f8864b 0x1cca192c005064a 0x452192c3250ca2 0x29b2038c07111c6))) (q (q (w 0xc943c38bad01f6 0xb5c399463d8c5e 0x18f6002863d0ca3 0x4243ec817306f1) (w 0x143178787045e 0xabc08283d882e7 0x2eb21ecc62f0382 0x1fe232bc62f14da)) (q (w 0x195c39981730c06 0x3ec31e876d07b2 0x18bc1928787045e 0xf6600287b902e7) (w 0xa5c19a830b0ff9 0x18bc11783d90e66 0x1db2192c3250f0e 0x1b3c002832505ba)))) (q (q (q (w 0x2574460417382e6 0xcea192ca2d034a 0x252419a433b8066 0x5cc30086f087b3) (w 0x180600286510fee 0x2d32301c1dd0c49 0x18be0a681c1131a 0x1ff2312c62503d9)) (q (w 0x1806300876d116a 0x174a31ec2991315 0x17045bf417382e6 0x18043c381730ff2) (w 0x11645154005800a 0x15141b08609098a 0x105c50c84c082e7 0x23a4123855a8b83))) (q (q (w 0x174e58687dc848f 0x1f4a300c0170f6d 0x2d420742b7856e 0x1dfc01487d28ca3) (w 0x1a840d98557054a 0x1f1a32bc55d0552 0x1a263d186858a02 0x1a7632b86e915ca)) (q (w 0x19f221ec43d0009 0x189c12a859f0bba 0x1eec09180b513ce 0x8f432b86e90062) (w 0x48e34e86a10126 0x48c33ec9bd0009 0x1d2447487b7133e 0x48c34486e88247))))) (q (q (q (q (w 0x48e32b855d051e 0x5c3db88e90d11 0x1a7435081230efe 0x1f1a091c6570dd2) (w 0x48c3e5865789fa 0x1a8e0c284a68d3b 0x1f2c354c4f10f8d 0x1f0a363c7c30246)) (q (w 0x16bc53446a98d52 0x144c25945af8ab2 0x11bc2d780048a27 0x116409187cb0062) (w 0x1e8c363851317d6 0x1b1e2be82b70d3a 0x12218c4310009 0x10cc002416182c2))) (q (q (w 0x109e21380048867 0x12220c4410009 0x12040024435886a 0x57e0af80048903) (w 0x120adc15b0009 0x11f4002447b88f6 0x11fe23f800488fb 0x121ebc3d70009)) (q (w 0x10fc00243d587aa 0x10962128004887f 0x12214c4290009 0x11b4002441d883a) (w 0x11be237800488db 0x12238c4710009 0x53c002415582aa 0x5a60b48004829f)))) (q (q (q (w 0x120b2c1650009 0x12b400244ab8956 0x162578004895b 0x5b2246c49d0919) (w 0xad41af416d893a 0x4ae02b812a86bf 0x19a2145c28b061d 0x6cc606430f851e)) (q (w 0x12be0d98c4c893b 0x1e32192c2a30649 0xca45dd45358a6a 0x18e0d980628cd3) (w 0x254a058c13d0161 0x1ba43cc8189082e 0x13c02584ff09e2 0xe441c7838d00a2))) (q (q (w 0x1b3e3e386c70e56 0x1cac367897d0f95 0x10dc30046c78d8e 0x1cac57a855b0d42) (w 0x1b1c3bf87cb0246 0xef41dd84228c03 0x1b4e27887c28d9f 0xfac5f587c70a26)) (q (w 0x13c02586cf0d06 0xe441c7838d00a2 0x162c34146f18c02 0x144027804b0d9e) (w 0x18041c8838f071a 0x1bc610887b70de2 0x1bc421686cf0f75 0x8443db80170d42)))))) (q (q (q (q (q (w 0x1806363877f0c02 0x180432bc6570f45 0x1a1634286e88d8f 0x1e8c34e872b108e) (w 0x5c35046018c02 0x1b1c3e546f18efe 0x157a300c2b70c02 0x109c2af46c78882)) (q (w 0x85464547078536 0x1c5e1b58c3a8e27 0x1e62399c417124d 0x13fc27886e90a4e) (w 0x12c09182b70f96 0xe3c1c68051009e 0x211c3e547378722 0x1e8c28084fd0dd2))) (q (q (w 0x1d2e39b872b0b4e 0x1f2c37484331051 0x1cac3a584e509d2 0x23a43d147378e6e) (w 0x1f0c27884f30f96 0x1f2a39bc7c70e6e 0xd5432b474b8ab6 0x1d3e05588be8caf)) (q (w 0x15143a8c1930985 0x1c2a32bc6570e9e 0x18043e7819105da 0x1a743d182b708c2) (w 0x1f1c36986570e56 0x1f2c21b874a8caf 0x166c523469d8cae 0x1dfc3a48143016a)))) (q (q (q (w 0xef41dd829b0512 0x195c3e581230e56 0x2ac57943bb8e6e 0x48c39585550e92) (w 0x1a122cdc6570f96 0x166c34184211052 0xe34028804f0096 0x48c3958391071e)) (q (w 0x1a743d186570f96 0x1a1634e86888b37 0x1cac34287670dd1 0x1a1632b87cb0246) (w 0x1f2c09188750e55 0xeec2ae46898cae 0x1a143dd86890d42 0xeee32b87cb0b36))) (q (q (w 0x1edc14d82a10de1 0x1574091872b0776 0x48c27e87ca8247 0xf5c23188728b37) (w 0x1fa41c38389068a 0x104c05e83dd00ba 0x1edc1de83b90922 0xdac30087cf0776)) (q (w 0x118c2d740bd885a 0xeec3db86010f9e 0x2f21c4c1230f96 0x117c20b84d10426) (w 0xeec36787b6817b 0x48c3e580bd0f76 0x48c36787ca817b 0x1f1a109c3bb0f6e))))) (q (q (q (q (w 0xee609187cb09fe 0x104c1f5851d17d5 0x1d242a78389084a 0x84c341836b0a0a) (w 0xe34028804f0096 0x48c3e58391071e 0x2f435080170efe 0xee437483bb0f6e)) (q (w 0x1e8c2cd87c68097 0x48c3e586a90096 0x5a4002404b856e 0x62444d404f87ae) (w 0x1a4c00b870480a3 0x48e1688698817b 0x1e3a109c4f10f19 0x11542a442b793ee))) (q (q (w 0xf7c31988f68713 0x8de02c8236871b 0x16521c7c4fd0dcd 0x12c30543918096) (w 0xeee02589148773 0x16aa17fc04b05fd 0x12c30643bd8096 0x115602586048827)) (q (w 0xc0a0a4c04b0291 0x12c22743038096 0x8960258224889f 0x4e20a3c04b028d) (w 0x12c11341398096 0x14e0258052844f 0x1e02025c04b02ed 0x25442cb417788fa)))) (q (q (q (w 0x134c2be449195ca 0x1840a445058d82 0x145417587048293 0x1c94282c5050af6) (w 0x1656219855a8a3b 0x102a2cdc441130d 0x279439045ab8912 0x18061f387168b5f)) (q (w 0x1522037c06f0391 0xc42ac41c98496 0x254455883b0caa 0x1de41d3871e8c0b) (w 0x2322305c2dd05e2 0x11b440f460d93ce 0x3cc038465787d2 0x4960ae812480e3))) (q (q (w 0x78e0f18b3b1281 0x754327807700b9 0x78c0fa81ed0762 0x2ee402280ef0816) (w 0x2940388b41031a 0x15f43f041e3849a 0x193e0e0878305c6 0xb0c327831d0fc5)) (q (w 0xdb2327c1e30e5e 0x6ba341c43d084e 0x1a9409e8acb144e 0x1a144cf87d68d0b) (w 0x306a342ca190e9a 0x1a263c1820505c2 0x1c3a34ec2d10ed1 0xca42ab82e718e2))))))) (q (q (q (w 0x1da4171872f049a 0x193c5a046a185a2 0xaf415d80f30b56 0x41c2be45ab8fc2) (w 0x4bc02285ab01f2 0xaca07cc6a10fc2 0xaec5b38261030e 0xb3416f87690e5e)) (q (w 0x155c19480f90e1e 0x4be60c87e081f3 0x1f8a2d5c76905a2 0x1a862d5864f8636) (w 0x1aa62ab832918e1 0x245c01f81570225 0x93405286a90fc6 0x8122d5c6a10b56))) (q (q (w 0xca42d5872f1832 0xb2402b81d6840b 0x15e42054205840a 0x1f843ee84f10fb6) (w 0x42c0f1870f05ce 0x102a07cc0f301f2 0x3cc17387e10082 0x81407c84db0136)) (w 0x20c057049a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098310),(2,118761215754336),(5,8080633273820824969364),(11,5704785945),(14,1540348728224423943),(16,10330613552982870114321),(18,1188989886728896521),(20,1148483880039546905),(21,1135043453592805421),(23,1031434827197554841),(24,974901),(29,66497819985342022083092628),(32,288591186260616442650255761483489922785325),(33,1031441425207042221),(37,20771641885505120832108639064814682118),(39,972888033383817312),(40,815244452360388652),(41,103064136238452171058913286),(45,102816283893919),(46,11678236816),(49,9408614189644900737049),(50,479174070493854232392143212343080071143444),(51,101167217844381),(53,106397278479194287239577617),(54,130869171668525777130979336),(55,55617081717386495296413837),(56,8117553783566880710804),(57,623986161593759264404499759240),(60,828755251310133393),(70,1531274456545533971),(88,299611716231608098855497998361),(89,6752323568275110035484),(94,864785696656367660),(96,12581188418360295628832),(97,138550948823105),(98,75263528301732462700200039),(101,98967590502465),(105,125906430894244),(107,8006756223334684565657),(113,116555749269529),(114,102266662387777),(115,1135006073418686504),(116,117658147291287),(117,527418074038609775691406934152),(118,17046642789),(122,138550546104385),(123,4219248810406530769808042983989393),(126,1585320401456832533),(127,1531270608053346333),(128,9335038892431375573145),(129,7121285480700766822549),(132,435807185773673309542933856309),(134,8154023897059201384501),(135,37783396411918896077242388),(142,1585320401322631191),(143,1261042532360593428),(144,66498742336049359281397801),(145,837753101963763736),(146,8117436682278578323601),(149,139648782508177),(150,9408979014204228296861),(151,116558769651796),(155,1148510821765619737),(156,15089873537195483340806),(159,85770027474972),(162,85769423691829),(163,158470228893074475671022075910),(164,237703832053155936910962663430),(167,88521357631584),(168,869297544769151129),(169,12544222867120810532893),(170,106113677910112),(173,88521223381088),(175,88521223315552),(176,106113677893728),(177,6937081796493077469748905346785305),(178,88520954880096),(179,12282405017),(180,106113677795424),(181,1026906484531077148),(182,7084274890716094791777),(183,9187446933139301253222),(184,6863013053661456990248),(185,940903648719181156347041259642),(187,9335047916674335113280),(190,8080633273820288024716),(207,1116987276057837633),(208,102816619602089),(209,11437373174605591011353),(211,96218610196582),(212,100616656707686),(213,100617059360870),(214,100067035119783),(215,26296424220610443245461524),(216,138555109081153),(218,105559894859840),(222,139654888693789),(223,1026915281161560108),(224,106114550341789),(226,51511499777524971953680092136319934514),(228,124258908299445),(229,1062975421309165732),(230,1139540462727831664),(231,7121267468501817434214),(232,58337460022476634477240456),(242,959369537115201693),(245,136903627710648),(249,990887036516016281),(254,837764649789399185),(260,131403519107230),(261,954857684640210973),(263,12483272769),(264,2072789),(265,105561237266496),(268,139103053717708),(269,16980287692),(270,959367338091946141),(271,138551351525548),(272,1148535015250239645),(273,108314043498644),(274,158471136067117589551607054342),(275,277313379838514095941922979846),(283,97318323159199),(284,58035339221018021035573392),(287,130307430506668),(288,102266661511197),(289,1026926275740565545),(291,16711852231),(292,1026919679208071220),(309,16711630906),(310,139652205051969),(314,815246651652546713),(316,9408681751889541742758),(317,64684541954404968146813080),(318,98964167098409),(320,29319661241974634943062041),(323,824258247879131176),(325,106115154387104),(326,9335038892430503157908),(330,136904566841446),(343,7121285480700766822554),(347,136352327270441),(348,7563957798874498990237),(352,121506639339669),(378,16711590041),(382,1139494272970956824),(383,6267479993880358082788650075193350),(384,11437512782895235981337),(385,19345137664821423367127046),(386,106115422937257),(387,139654888595501),(390,37782510923167361879220249),(391,9408960980014241022112),(395,842274297670394025),(400,35560743350078576772347899681486086164),(402,58337423097463289532391577),(403,37783433413511580186583125),(407,139654889570357),(408,968391031631978653),(413,477900472504160116484682752137),(415,6896549161611433551316247430733849),(416,8744788135112649056320),(417,102767402561860751554420756),(419,117659824758903),(420,250089580634908431006122016776),(422,1459221259950293061),(423,9371815286439398416437),(425,102262634979373),(431,138550545973307),(435,76170444067893170131902517),(436,13423403111),(437,118210990497894),(438,14362935495),(439,14362927207),(440,125354795540508),(442,66498041364285305107202188),(443,1148524020402397354),(444,990909027621011613),(445,139103590522982),(448,119989614136321549866778630),(449,1711436585126076507),(450,117110337872036),(452,124259512238235),(453,7969916788280210366600),(454,36573216159653064612380701),(455,900812292571930664),(456,1783450743219552262),(457,99517749108889),(458,109964048670784),(460,106115691405456),(461,9335047908976412041260),(463,71333744642745472147267741),(464,1031425481550143641),(465,1116978477548396597),(467,1031427131354554541),(470,114912388055181),(474,1148524020200972448),(475,869297544232247449),(476,1783483732595408962),(477,19949305350158516310171664),(478,1765436344710070278),(479,77076142272400312480170028),(480,614076597166927524317113876632),(481,117108458356764),(482,869297544769118365),(488,7416460409127688241305),(489,940937193163751233120312664084),(490,114912723607648),(491,114912455172192),(492,869295895434625168),(493,869297543762411673),(496,1531292598890307652),(497,106115221553215),(498,12618104419006816624659),(502,117661972979867),(506,6899798442230055862412),(510,1148524020402397338),(516,292183169190877664491053121606),(517,119860996178004),(518,101167217844372),(520,138551351525429),(521,1837526928123854914),(523,15369789542),(524,130869429954477903000576008),(525,130857051930726),(526,119311441764448),(529,544987237797503046),(530,119311441666144),(531,136903762042976),(532,119311441272928),(535,136903761911961),(536,119311307448416),(537,136903762026592),(538,119311307055200),(541,16711852185),(542,136903761928288),(543,119310501748832),(544,136903761535072),(545,972894631594893469),(546,124258102853734),(547,16980336797),(548,130857051668582),(550,136901480063140),(551,19949305350158516645675024),(554,1769972933713297474),(557,100067035111527),(558,140203772993638),(559,1031442525658071142),(560,1031441426146426982),(564,14020088513049668526157),(566,121510733455456),(567,139103053766752),(568,121510732996704),(572,17047519273),(573,121510330343520),(574,139103053652064),(575,121509793472608),(576,139103053258848),(581,842273747243344016),(582,8154442781860312612961),(583,125352446558249),(584,9187509973088858218598),(585,544987237797502998),(586,2150175607069896720337866078683142),(588,1576312102422495262),(589,8707894634869326946406),(590,815244451823951916),(591,84628386469267435451236372),(595,129757741351014),(597,120960775880800),(598,120960239009888),(599,815244451554738204),(601,1062975419899781222),(602,102265050898485),(605,7708157517829964115542581627363348),(608,1017922379652071526),(612,140200484626535),(613,6752269529484943753318),(614,8449577170191993077862),(615,129757741613158),(616,1071980970558169190),(617,1139532214645792832),(618,17114341479),(619,125907370295398),(620,968389382095683686),(621,95668317429913),(642,1139536612691542069),(646,1031425481080356966),(648,1117018610058854465),(649,1139536613565079654),(654,1139536612692492352),(657,544986138285875268),(658,1031432078418583654),(659,125908376952934),(660,17047609518),(662,828762948562657382),(664,105565599793205),(666,69218087483838888537800768),(669,12544817384603760893972),(670,130857252995174),(671,968384433085423718),(672,302093036513265115335368261654),(680,55616823408919120069165201),(681,55617339994323174164734096),(688,136903694672041),(690,136903694557337),(700,139103590523037),(708,106115154411564),(709,972895731106521190),(710,1031433178534183014),(711,9335038892430503157900),(712,1787965338231652358),(713,1139536611954237542),(714,16711852128),(715,8449572666042609893478),(716,15301812265),(717,136901345615968),(718,3514709),(719,3547417),(720,8449433037409784758374),(721,125907236061286),(722,3252489),(723,1031441426146566246),(724,1139536611417333862),(726,3481969),(727,6789221567169653276700),(728,3514711),(729,1031433178601300070),(730,17114292368),(731,3350805),(734,702618171617910812),(735,100617462063273),(736,9187509981886629085286),(737,9187437930890198024340),(738,125909249630389),(739,8707822583874506170508),(740,66800715568076026849501339),(741,100617462030484),(743,140200282816576),(745,954868685662224433),(746,828757450534731921),(750,3547447),(751,140195249258554),(752,1139532215451099248),(754,1148554807130677429),(755,12953542768),(756,1396149973036736534),(758,58337570707449624835506320),(759,139103053717616),(760,7516717114),(761,136901614182512),(762,3547457),(763,117110539198637),(764,8449491586404232405128),(765,3219781),(767,16980336853),(768,118211795820646),(769,7121285482900595450013),(770,4464548961735374446621),(771,117110337872041),(772,990909029164671124),(773,9371977414926337548317),(774,240186664894134611164583370772),(775,106115020169364),(776,8117436689976502100125),(778,17047724189),(779,3449173),(781,102262970974261),(782,6862981524073334734988),(783,3383639),(785,125906229543065),(786,58337570657905630082474124),(788,756673464190672936),(790,125908175700070),(791,58337570657902331346264204),(792,1026913082406707240),(793,113944394814502238073258013),(796,16980410413),(797,3514721),(798,106115020202137),(799,842268798367260816),(800,140200283398314),(801,102265051390005),(804,1067470223769706644),(805,986394433817075869),(806,15237560108916392214578),(807,954868136913854548),(808,103367511432038388318265369),(811,8449595192838920413280),(812,7121298991500185829529),(816,97318390276254),(817,139654956744769),(819,106115422715932),(820,477897147441575260404673323061),(822,55617340003333672759754888),(823,309521886043776930732528926745),(824,117659959255191),(830,16711753824),(833,136903761911904),(834,5050844938641566500247466026639389),(836,116561118134325),(846,954865383973224513),(849,1062975417752035430),(854,55617339989819574537363606),(867,136901546942560),(868,119860458913820),(885,119860459012136),(890,9334867745196685008940),(899,1121514517668733024),(902,119860459044908),(905,16040583271),(918,119860459110452),(921,1062975420436652134),(931,3772983803528665555225830755582017),(936,125909249589429),(938,963869286773473345),(944,140200686002345),(946,76171514105143635567362132),(952,98966516015163),(954,12483231802),(960,119860459208768),(978,139654956843061),(980,124258908332213),(992,136902688120985),(996,14631403632),(998,136354073247864),(1000,138553096503420),(1002,11437512780695071825939),(1012,905319193217540233),(1028,1139532216055365696),(1039,8449599696438547857609),(1043,12617964804669589348377),(1045,9408663734191557648528),(1048,3416373),(1053,3416405),(1055,2292174757820739162940200003551238),(1058,3383607),(1059,16711590057),(1060,16711606453),(1061,3088695),(1062,136903493427353),(1063,3416445),(1065,16980353237),(1066,8117526774615044055188),(1067,959369537115160733),(1068,855786745484271773),(1071,1391662868097171476),(1072,17114341559),(1073,240188176125331214833752940564),(1076,3547445),(1077,7932955736791659724959),(1080,129757741654197),(1082,136903493329049),(1083,815243901530341404),(1084,2089023),(1085,16980287645),(1086,102266125385793),(1087,7896035226496384942232),(1088,138554371711148),(1094,1031432079156879533),(1095,139102852055084),(1096,833265447134494760),(1097,833258850064728128),(1098,977391630326628436),(1099,833258850064728116),(1100,136902688047257),(1102,139103590645933),(1104,8449401514412490408072),(1105,16980418733),(1106,797230050293841964),(1107,7121258459103539544200),(1111,1531271707766587412),(1112,1697910392007295008),(1113,990912329042010260),(1114,17114341563),(1115,125357278396474),(1117,106114751733918),(1118,9150652539580336504876),(1119,125906229543060),(1120,869295345141883030),(1121,139654957080672),(1122,1396149973036736550),(1123,1121498019557539892),(1124,1387138925356941332),(1125,1031448573777617060),(1126,136903493492920),(1127,869294245496037512),(1128,279803768724151291762180300820),(1129,88521357598816),(1133,100617462104217),(1134,102816686710937),(1135,1139536614974202029),(1139,9335119975916029411356),(1140,16711852233),(1141,1144051206966386752),(1142,869297544769233046),(1144,140200686117008),(1145,9408960980014106779808),(1146,102266124640309),(1147,25233924183),(1148,102262970908725),(1149,25233924151),(1151,64382716206258897103798408),(1152,136902687924377),(1153,1148520721666203798),(1154,2072669),(1155,136903694753973),(1156,869299194036609193),(1157,27918278774),(1158,842274297670262934),(1163,140200551866512),(1164,1135009369000779805),(1165,1535757713060167700),(1166,17047224473),(1168,138550947881005),(1174,140200551833744),(1175,139102516117532),(1176,12618104422856248696854),(1177,117112082866329),(1178,85770027982876),(1179,206718655995932),(1181,125909249728681),(1183,1139531116543770772),(1184,97318457319579),(1185,102816686710948),(1186,292180146544188121310654791688),(1187,10330613552982870097937),(1188,106115691372688),(1189,106115422937242),(1190,1396215947962236935),(1193,125909249630372),(1194,3514649),(1195,12483649703),(1196,11437512782895236112425),(1197,8707786537483153735837),(1199,12544168821175362166809),(1200,121510330073116),(1201,7932955738440927092889),(1202,1121495824964198548),(1206,109961363660824),(1207,138551350435869),(1210,6899897528018926927900),(1212,30528955996465789566951449),(1213,1031423832416952468),(1214,16711688373),(1215,66196437098680154139631764),(1216,8707786535833684967581),(1217,58337681342874771747242128),(1218,959369537316626589),(1221,101167217877145),(1222,106114751766686),(1223,11437373172956055093273),(1224,118211594469399),(1226,11363649243207575085076),(1227,138551888248956),(1228,1531291499445788692),(1229,125907236061293),(1230,12544348973407935283220),(1231,16711868617),(1234,109964049055808),(1235,139652272201852),(1236,139654889734197),(1237,139652809531549),(1239,8449581680389965389972),(1241,139650056855581),(1243,17046642729),(1244,17047027833),(1245,11437512780696078565398),(1247,102816485245076),(1248,139654688415796),(1249,139654888595485),(1250,16980213917),(1252,139650862653469),(1253,869294245227561108),(1256,1121495824360308884),(1258,10330424393002091962376),(1259,10330568524683177787400),(1260,8117346601489669456017),(1261,17114292407),(1262,567041524507777975106390261784),(1264,12618104419007823659030),(1265,1531291499445788740),(1267,93393098625440303915671572),(1268,6899870508621260685452),(1269,17114341520),(1270,1116992223390400540),(1272,869295895434600608),(1274,1148518520494489624),(1278,995415928669397190),(1279,1387199398630826004),(1280,1531274456680013844),(1281,9335119980317432512564),(1282,153933305774087),(1283,20871848054),(1285,105564391546944),(1286,11437661434118532382758),(1287,102262970998896),(1288,869291496448434329),(1290,1062946280693858461),(1291,136903627448473),(1292,16711688375),(1293,1121502422369673376),(1295,869299194036560029),(1296,9297992278594801811496),(1297,8154447264016510460052),(1298,14228635732),(1302,106114550341785),(1304,1062975421309165741),(1305,136352395354232),(1309,970648358311206202707257393174),(1310,963875885588340800),(1311,1148524020201087152),(1312,139102986543277),(1314,186923151433795),(1318,74960485181075215837495444),(1321,12953510069),(1322,819754096349077556),(1323,139101979648157),(1335,99516875636776),(1336,6899911046515465175184),(1337,101167217803421),(1338,8449356444876615106632),(1339,954868682508107835),(1340,93696104699460626004828182),(1342,1026922978011357242),(1343,8707732492637753811089),(1345,7969952817076222853268),(1346,1531305792627163204),(1347,37783433354953238614933524),(1348,98964436025403),(1350,106390084321065884673318929),(1352,125906430894228),(1357,102266930438209),(1359,842274297536159913),(1360,136903694753975),(1361,17114341535),(1362,11544125607),(1363,1121499123700572329),(1364,138551351410741),(1365,102266662002753),(1366,1135009372893569078),(1367,1031430429688012948),(1368,990910679572963476),(1370,119860459159610),(1374,12483076154),(1375,250093207596888775321025060889),(1376,12148088985),(1377,9335169524312118607992),(1378,16711688361),(1379,8449478082752980951085),(1380,104466155479194),(1381,954846687443263509),(1382,16711868629),(1383,869295894494970001),(1384,869295894494945425),(1388,1531362967366049812),(1389,11806353092076257017881),(1390,12544348967910376710169),(1392,16980484301),(1393,16980410540),(1394,16711753881),(1396,12618104422856248696902),(1397,6789217056423468662812),(1400,1135032458745028649),(1401,136901480063124),(1402,136902688022681),(1403,8449437544859045273766),(1404,1031425481952796821),(1405,102763306790158905553362969),(1406,16711606441),(1408,1116992224464142376),(1410,16711491737),(1411,118780098020886115820675078),(1416,136901345747092),(1421,1031434827935908009),(1423,138550546104379),(1424,1031438677367636137),(1425,101166680973457),(1427,864776898751234107),(1428,720662262378037393),(1431,1148524020201029789),(1432,1135033010379825176),(1433,1116958681775538200),(1434,15680241429891399680048),(1435,68915450200581002192322588),(1436,8449581680390569533588),(1439,17047437516),(1440,990887036516016276),(1442,1139541012483276844),(1444,66497819962824023946248340),(1445,986392784549593245),(1448,15385147566806989971476),(1449,12544348973407935168532),(1452,1031445275242553492),(1457,16980353181),(1458,109961632096284),(1459,102816686710932),(1460,2072781),(1462,15302459433),(1463,1139547059998621724),(1464,1135012671294603304),(1468,810740299487322164),(1470,810740296265924657),(1472,7674638256168789745804),(1475,138546787426345),(1476,138553766936617),(1478,125355600846960),(1479,900818889104326697),(1480,1135032458745356329),(1481,76471199679666695801569324),(1482,810740299487551540),(1483,66800973817955370804969525),(1484,105559894786089),(1485,125357210992681),(1486,136354743484457),(1488,8412670144302153113621),(1489,136354744041584),(1490,1116985074148745256),(1494,869294245496037524),(1497,1031427131153162388),(1499,101167217803417),(1500,990891435434942618),(1505,9335119980317432447020),(1507,1031448574112932004),(1508,139103053717532),(1509,1135028610454421532),(1510,8744788135111843749940),(1511,13422764073),(1512,8449599696438547783828),(1513,74959525675627517491986504),(1518,9335083946572611223604),(1519,139104864895072),(1520,1535756613347213332),(1521,756688308403052568),(1522,1116985076766089240),(1524,1139547059999383672),(1525,1786060),(1526,102816686710941),(1527,139654957080733),(1529,102262634881053),(1530,1135044008784920662),(1533,864793395117391900),(1534,138551351279669),(1536,15369609389),(1537,828761847170957352),(1539,109964048506944),(1540,1031440871222575148),(1543,842272647731814548),(1544,125355600846888),(1546,139653345673260),(1548,139102449279060),(1550,1144053408404865052),(1551,124258908332215),(1552,139653278392393),(1554,1135009371953569832),(1555,1026915277939769385),(1556,1148554807130169397),(1558,990910679573143700),(1559,918838790139076765),(1562,1031427131153162397),(1563,136347495735337),(1564,136354743648297),(1566,900822184887853109),(1567,109962438058024),(1568,1445689568937689110),(1570,11437373172956323569689),(1573,138550545227805),(1575,139104865656952),(1576,6678405983748223410200),(1577,9150580473189266333816),(1578,1117002666804650025),(1579,129757741654180),(1580,66497561627333402022019116),(1581,139654957080789),(1582,17047724245),(1584,1148522371134931116),(1585,99517749108893),(1586,102262970974273),(1588,9298154421375527026716),(1591,9297978736455878959163),(1592,614076294640320210781328310420),(1598,15237402456538739040281),(1605,16040444007),(1607,109962705862697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9340208c630e1d 0x5540b4805c8083 0x1f6c27a87dc81f3 0x1f7c55386ed031e) (w 0x2a9c27a86ec8217 0x1f820f1c7dd0fbe 0x78c3ed88a305d2 0x42c13080a50d96)) (q (w 0x9343ef85e50f06 0xc2c17487828217 0x228c61a87e10d96 0x13c43ed41e38b0e) (w 0x42e3ee810b03c6 0x15f2020c0410d95 0x42c3f141e388de 0x8161b589fc8217))) (q (q (w 0x160a164c3970a35 0x42c34e436b9916 0x1f6c27887dc8a37 0x1a7616e86ca8b57) (w 0xa6c0c686a194e6 0x146c3c185ab0fbe 0x1a8228dc10b0ed2 0x63c08587690536)) (q (w 0x146c085876914ee 0x1a862a289528b57 0x1e0c365829714e5 0x1bb2354c2d105ba) (w 0x1da435486cf89fe 0x16ac3ef818f0216 0x1e0a28dc51b0fba 0x1f7c2ae829b059e)))) (q (q (q (w 0x1f74085876909e2 0x306436585150fb6 0x129a28dc51b0fc2 0x139437687db0302) (w 0x1f7428d84ff09e2 0x15ec16887e08b57 0x1aa608587690a36 0x1b4e11581c10d39)) (q (w 0x23cc3698b2f0d39 0x1f8435487830536 0x146c08587690af6 0x42e3f185ab0fbe) (w 0x5a44c688f10669 0x24b42c3451b82aa 0x1a760c784a68b57 0x1c3c16d8ae30fc1))) (q (q (w 0x42c57146a98216 0x55445d46d38fc2 0x55614b8335066e 0x23c445d81690679) (w 0x193c51246e7862a 0x552327c6a90ed2 0xb9402046e98616 0x42c3878587122e)) (q (w 0x10445a87828083 0xcdc02d88ba8083 0x1bc614b824d066a 0x1da432780410fc5) (w 0xb9436540418d52 0x1b2c173812e8c9f 0x4be085870f0416 0x82e08582db0e1d))))) (q (q (q (q (w 0x1f7c10585e50ed1 0x1f8c09787830082 0x82e21e85628083 0xb0a020c0410da5) (w 0x21243ef45638732 0x1aa64be87de8bcb 0x1f72369c55d0fbd 0x1f7c42386ed09d2)) (q (w 0x1c5e341858c8e17 0x211c37685010f4d 0x17aa395c7dd0fbe 0xd8c43c8adb18fa) (w 0x1f8c08585d30e9a 0x1c5c36982a10d4a 0x1e0c2f288470ab6 0x1cac4cf87d70d52))) (q (q (w 0x17ae3ef870b0082 0x65443c8c4115b5 0x1f5c05a85eb088a 0x156c38b872b133e) (w 0xa84352870b082e 0x174c3f188470da6 0x17943a686a90f06 0x174e020810b0fbe)) (q (w 0x179637684ff0fb9 0x193a2f5c4fd0f4d 0xb9c3f0840b088e 0xec438782970f06) (w 0x62425384170986 0x972085c0410216 0x1e9c08581890d42 0x174c3ee804109fa)))) (q (q (q (w 0x1062e987dd0d9e 0x102085c15f00b9 0x1e0a020c7e309aa 0xaaa020c041025e) (w 0x19a097c55d0922 0x15f440d4491852e 0x193e48283f68ba7 0xa5c076855d1031)) (q (w 0x2b0435a80170f26 0x1aa632a88fa81db 0x2062367c8c30af9 0x5c3c98ac50d52) (w 0x11ba354cac10d6a 0x116459f8a010162 0x1b4e048857d16d2 0x201c369860b1035))) (q (q (w 0x2b1440c86a91076 0x1e4c24886db052e 0x3b456086b5002e 0x316c40d40ed8eba) (w 0x1b6c62d81bc8923 0x6f607687e30152 0x303c38f82e70921 0x206a248c0ed0fc6)) (q (w 0x12443bc8c5b05a2 0x1e4c07687e3037a 0x124616885d2837b 0x1f8c4e481e50db5) (w 0x1de42be881b01da 0x6f63c981bd0922 0x181a248c18908c1 0x3b43f181bd052e)))))) (q (q (q (q (q (w 0x6f63c98a5301db 0x6f400b86070fc5 0x2b0435a80ed050a 0x206c08687e281db) (w 0x163e2c78475037b 0x2cfc24284890379 0xdd4052873f0b1e 0x26ea0dec7930226)) (q (w 0x267c3f8458f8062 0x252c3ae8abf0ba7 0x1f0435a82d50ef2 0x228c40384fb0f6a) (w 0x2da459f845308de 0x206c2be8bef0db6 0x2b1437e44539382 0x317422987e28c17))) (q (q (w 0x174a229c81b0c16 0x23242e8859d1402 0x1cfc3ae809302f6 0x1f8c2ae829b051e) (w 0x1164229871f11d2 0x114e40d860b0afa 0x19bc29c8be11331 0x13322cec4630126)) (q (w 0x1d7402987f109d2 0x3a22e9c1b30d1a 0xa3c4a588ed03d6 0x24c06489990ba6) (w 0x168a074c0170f26 0x3a4543834509d2 0x118c049859d02ea 0x13d440382d70ef2)))) (q (q (q (w 0x13a425340e98e7e 0xe7c19c41eb900e 0x172459f43398c06 0x3c089439f81e6) (w 0xabc19c8399007e 0x13d40f54339873e 0x285411786fd102a 0x13bc29e41eb8672)) (q (w 0x6cc07481ad0f6a 0x2bdc0e281d281d3 0x14a407486fd054a 0x5d431281e103aa) (w 0x20545a8859d0bae 0xc411e88190592 0x26439f81bd0d6a 0xca404480a50222))) (q (q (w 0x1f8c5f7881b08b2 0x141c1cf82af1356 0x2cfc325875d08e2 0x11444bf81eb0766) (w 0xabc0f583b3167e 0x13d437e40e9873e 0x6440c18815100e 0x2d0415781050c5e)) (q (w 0x20c02e411181d2 0xc0fa81d50756 0x45c077800f0572 0x1141ba41ad8092) (w 0x40c0d68b3f01e6 0x3a607486110222 0x17b2083c107055d 0x129c2a2845b00de))))) (q (q (q (q (w 0x3a436d406f898a 0xb5c177832f0ef2 0x6341c240e98ae2 0x3340a480ce8223) (w 0x1a603484a28293 0x12bc3478bed0d31 0x1a603484a4835b 0x51a0dec18b12a5)) (q (w 0x267403484a501fa 0x1a623186130c6a 0x1bb207ec22d1459 0x51e37186b7130a) (w 0x1dca0e2c0b50925 0x78636a87190c22 0x204a0f5c4350955 0x38c357422d85c6))) (q (q (w 0x4045a281cc81c7 0x21ec3ee80170d5e 0xb2c3b981450e32 0x1ec11c4101845a) (w 0x145c2e3898112b6 0x11400a817d17d6 0xf5c002407b86c2 0xb7c080400582ca)) (q (w 0x594469805c8203 0x73c148852c828b 0x28605087de82cb 0x73614580fd0649) (w 0x70c019894904fd 0x3820e1c1cd0522 0x28b414881c3001e 0x200a0e7c1cd1182)))) (q (q (q (w 0x7340b2818b09c2 0x308211ccaa1045b 0x35c0b288bb061e 0x62c0e780bb0472) (w 0x38206bc22d039a 0x73e14888c1145a 0x200c0b284dd1021 0x22620b2c1cd0316)) (q (w 0x28fc3da422d8522 0x59411680d70522 0x3c0e780bb1176 0x3642b040d7839a) (w 0x35e0b280d70386 0x3660d28a2d0515 0x36606c829103a1 0xa440e180d50675))) (q (q (w 0x3560e680d9038e 0x1df414889031879 0xb7c38440d981aa 0x62c26f87ac82cb) (w 0x9dc26481ec834b 0x17433085d5007a 0x1ed414880d90176 0x8a433640d9834a)) (q (w 0x71e04f85ca8387 0xb414881c301b1 0x5940e38729034a 0x3543be81c70e52) (w 0x2c6c0408b2081b3 0x696148855282cb 0x1cc436682750e21 0x71e16582cf059a))))))) (q (q (q (q (q (q (w 0xec0e6c3b317d5 0x1d540fa80991696 0xa1c330803d0306 0x20ac18d81b30e22) (w 0x1dac48180bb049e 0xa4406a8785038e 0x2374398403d8fe2 0x71c3b5803d05be)) (q (w 0xf606a82910f0a 0x243404c855100b9 0x12bc07280cb062e 0xa4405f81db05ca) (w 0x38404c86da8177 0x17401989030256 0x2fc4b18319062e 0x2fc48189b30522))) (q (q (w 0x1ab425a412b8522 0x2fc095872301ca 0x240c0b8412b8522 0x6cc05d812b01da) (w 0x2ca05dc0bf0522 0x1dc2059c1b3093a 0xb3c16680b30e8e 0xa4405f80bb056a)) (q (w 0x14c435687048167 0x2fc06a82b505a6 0x1e4a05dc0b30522 0x1c9405d875f1206) (w 0x2cc05f80d50522 0x1ce201ec03d1582 0x13ac06c40b389e2 0x2fe1d187748177)))) (q (q (q (w 0x72206cc5ab1031 0xa44591412b882e 0x92c127824082e3 0x1e3c40c81711056) (w 0x2c8c0d2417181ae 0x60c0e181710dae 0x5c637c8291005a 0x1dd20d2c4dd1005)) (q (w 0xdac40c41c385a6 0x1be401684cb00ae 0xd4c3c7402d81b2 0x5c438d86f901ae) (w 0x62c0d281a880af 0xb402b824f04f2 0x204437c88190522 0x1e3c0148818805b))) (q (q (w 0xb601686b11466 0x1bfa02bc1370e3d 0xa9c150870505c6 0x157438d871d0d26) (w 0x2da41cd40d78e36 0x135414a40d98afa 0x1c6c06b871f15c6 0x157438d41718d26)) (q (w 0xb8406c86b8834b 0x5c438280d7038f 0x1c6c0d282a10dfe 0x165438740d78d26) (w 0x1c6c06b80c9017a 0xdcc277859682e3 0x1c6a0e7c1b3080e 0x73c61341d18ab6))))) (q (q (q (q (w 0x109c21e87110e12 0xa9414786dd03a2 0x5c60d2871b02e2 0x2f0a0e8c1e31785) (w 0x78e2bd857d08ee 0x2802114cc8f0db9 0x1194388822d80a6 0x8a44748685133e)) (q (w 0x5c40648677011e 0x1c0438d81e30d72 0x1c7a0f1c0d70b12 0x25f437f422989aa) (w 0x1c6c562871b03c6 0x11cc38641e395c6 0x1c3c11cc57d16d2 0x35c06480bd0483))) (q (q (w 0x21ec35c41e383c6 0x9de474870884eb 0x35c38d80170e1e 0x35c02b86dd0a02) (w 0x9fe12384c080af 0xc2c35c82dd0e05 0x1c7c3b08335165e 0x1c6c28086dd054a)) (q (w 0x15c38281e30e3a 0x9de38d8277050f 0x1c3c145c05315f5 0x5c406b867704ee) (w 0xa6c37f828f0e02 0x15c382871b034a 0x1c4202bc1e30e3a 0xa1c3848057133e)))) (q (q (q (w 0x266a02bc7190e36 0x12ec46440d7868a 0x118c2e686130cca 0x55c06388fe82e3) (w 0xcc43864035806a 0x1a4c03182b2834b 0xc2c48b8705006a 0x261402b8557063e)) (q (w 0x21ec38e8c610442 0x2a4005824d034a 0x13dc38a400b8e3e 0x64c005870900ae) (w 0xd627887188017 0x69638e82e90d71 0x120f1c1670179 0x78c37f4005887e))) (q (q (w 0x9de05585ca83c7 0x1c6213cc2790e3d 0xa1e36e805709fe 0x1bfc0f1870f04ee) (w 0x9de125826083c7 0x15a005c00b10ad 0x23d40f142b9806a 0x6a413c42c98e0a)) (q (w 0x9e426f805684f3 0x1b7414882c9049e 0x29c40c5807884f3 0x2ea03cc2910352) (w 0x93c02b882b02ca 0x1c5403c836f0522 0xf420382c904f2 0x32a03cc71f0dba)))))) (q (q (q (q (q (w 0x2f4387825310f6 0x2aa403c81e30e0a 0x13e402b407983c6 0x4b438f407980f2) (w 0x32c03c80e50e2a 0x78c55482530e0a 0x129a03cc71f10c2 0x5d41a1405180a2)) (q (w 0x14437f88c90aea 0x197c43487150a0e 0x153c2ac86551076 0x139402b80790e02) (w 0x15c38c86dd0a16 0x14427f805680a3 0x22d438f40518e32 0x87c4ba80f48177))) (q (q (w 0x1c1417480bd0e0a 0x1c0a065c2870ae2 0x32c2b88b1f0176 0xb7456886b88177) (w 0x1ba40aa870311e2 0x32c05d871f052e 0x2d4448540bb850e 0x153c02880bb08c6)) (q (w 0x14602b80790e02 0x2ee0288089155d 0x15c05d80350e29 0x6cc0448c02806b) (w 0x14401a80bd053a 0x159c2b483b8806b 0xd601a828680a3 0x1c0c17188b50e09)))) (q (q (q (w 0x1c7c01a86ff05ae 0x15c27e8718806b 0x2b450385e88177 0x1c22065c54f01c2) (w 0x26414640bb8176 0x59615c8714825b 0x1c620f1c2cf04e9 0x2f424e82758dea)) (q (w 0x78c02b83290e1e 0x1c7415a80e510fa 0x8fc44741e385a2 0xb1a13cc57b03a2) (w 0x65455288c505ee 0xa361268622850f 0x2f40b281c70dfe 0x78c38183290482))) (q (q (w 0x5962188656817b 0xffa0d2c0bd0349 0x3d20e3c3e7083a 0x6940f187030016) (w 0x2f438e80350e1e 0x2f645a87028017 0x10020d2c0f90955 0x78e2a383570156)) (q (w 0x97453784ed0b15 0x9060f1805707ce 0x2c3828299176d 0x7460e8857a84bb) (w 0x13e2c3804f11e1 0x260a12eca6f04b9 0x16402a805b0612 0x1c5440f89af0582))))) (q (q (q (q (w 0x90414b86dd09f2 0xf9c005870500ae 0x16611c871c80ab 0xff438f424185de) (w 0x1c1412086ff00aa 0x16202ac6b90016 0x1ae402a870305ba 0x2f0c0df8b4480ab)) (q (w 0x1c742be857b08e6 0x1540f186ff05de 0x110a02ac0570d72 0x27aa02ac05507ce) (w 0x3f41ed405980be 0x8a410240fd876e 0x2b8c2be857b1786 0x7420dfc00b0e0a))) (q (q (w 0x1c0402b87150162 0xd438e41d180f2 0x15438781bf03c7 0x12dc11f848c80ab) (w 0x15ec2be81d116d2 0xd438e8425080e 0x1c3c21686930d72 0x1c7406c8055083e)) (q (w 0x15420f870f006a 0x15613a8056806b 0x36422c88630d71 0x1a4c38782790afa) (w 0x1540d9825d0156 0x1c4403c87010112 0x29bc4e54055806a 0x2a4457141bf8366)))) (q (q (q (w 0xa0435c405580aa 0x1c3c13c83df01b2 0x1a4c11c80790e02 0x2c38280550532) (w 0x2f201ac0350e22 0x2c38286b905aa 0x1c7c01a86ff01b2 0x62c230400b83c6)) (q (w 0x139427886dd0e2a 0x2c387871909fe 0x107420a400b80ae 0x2c05d403587ce) (w 0xb601687588017 0x72a02ac87b1831 0x42a02bc5430326 0x35c5a94079829e))) (q (q (w 0x19540ba883b16a2 0xc42318559021e 0x2f623781768177 0x1b8206bc5f30ab9) (w 0xa7439040d98b5e 0xd3a06cc69701b2 0x42e076873f060a 0x1b42087cbc90af9)) (q (w 0xb6c005414f89e2 0x62e219855e82ef 0x7460a78ac50dad 0xed451683131211) (w 0xc46741e38546 0x2be45574205975a 0x8a41028ae28453 0x2fc39d420590c2)))))))) (q (q (q (q (q (q (q (w 0x8a618e82c2817f 0x8e623e846f0e59 0x1cbc11fc0170d29 0x156c21b8b8e8483) (w 0x5c09b872f0dbe 0x97639c85570e4a 0x1b7a13ac5010e71 0x9d612e8275158a)) (q (w 0x1c8a13cc4d504b9 0xbdc1858271048a 0xa4656285c08503 0x2e5215cc86104b9) (w 0x1ce439a855d054a 0xa4612e829104ba 0x2d412e82810b0d 0x189c2ee87210aaa))) (q (q (w 0x1c841488363104e 0x1cc41ef82790572 0x1ca421b842b0e5e 0x1ca212ec55b04ea) (w 0x225c2ae427595ca 0x9d439c8b790aae 0x1cfc12ec25d0d2a 0x9e6231857684eb)) (q (w 0x14940c2800703a5 0x1432003c2a5045e 0x27c400541d38352 0xa46213855a8503) (w 0x1cb204bc0971401 0xb9c39242b99696 0x10fc21882408583 0xb2629386de8483)))) (q (q (q (w 0xc263e884810d91 0xc26184847d18d1 0x2f2a187c2f50d35 0x1a4218cc2d1059e) (w 0x13d4357431d8052 0xcbe0c2800a864b 0xcc635380170fad 0x1fc4403845f0f69)) (q (w 0x140c53a85988673 0xd0e00b86aa8677 0x18321a7c8e916d9 0x1e2414d82751742) (w 0x2b943f386ab002e 0x2db43ed867d133e 0x6dc401855d069e 0xd3c57280e286a7))) (q (q (w 0x231c55f87dc81c7 0x15741a7867d0d5e 0xdae27a83290f82 0x1ebc1b580e30f19) (w 0x38e1a984f509f6 0x1ebc071899f0fd5 0x38e1a984f509f6 0xdae05a80931289)) (q (w 0xd4c27a80e31021 0x10c44f087de81c7 0x141c3994353809e 0x278425087df0a5e) (w 0x16c41a9840f01a2 0x17642ed85ad12aa 0xc2c3ba824504e2 0x161c05a85550a42))))) (q (q (q (q (w 0x12dc2808bd30f62 0x112422283631022 0x6ec0718195082e 0x5da1a9c19b0372) (w 0x205c16b873b031e 0x1b5c3ef887b1196 0xef4181813d160e 0x106406880cf0042)) (q (w 0x66400d86270b3e 0x1e7420b81bb032e 0xd4c13380b50f62 0x20442808bd30f1e) (w 0x65407184b70336 0x21543248c528043 0x33c09e80890dae 0x15dc40b417781a2))) (q (q (w 0x1cea1bac45917d2 0x215404488c90326 0x16ec418884f06ea 0x1ccc465850702ee) (w 0x27841ee85370fbe 0x6ec0db8021104e 0x1ec420b844506c6 0x14045e980b50aaa)) (q (w 0x38c25b819b1022 0xecc3e64021832a 0x1ccc2188165034a 0x106402c839082cb) (w 0x278404586270b22 0x840b287df128a 0x6c05a835304ce 0xd8c0dd81970332)))) (q (q (q (w 0x105c224845d088a 0x15543d8878f0f3a 0x66c408850117a6 0x860ca80e3096e) (w 0x1a20b2c43f009d 0x1f7c1ef8ae90c3e 0x1fa41c5805c80d3 0x84358845d1546)) (q (w 0x11243e683510f1e 0x204428087b1082e 0x5de0ca819b01c6 0x19ac30b834d07e1) (w 0x17ec2b385090aee 0x1e7403483bd092a 0x225423183df0872 0x29e2034c6b10f62))) (q (q (w 0x18d42bb84a50a72 0x187c29585dd109e 0x278420486270c42 0xf7c2aa80b9092e) (w 0x16403440b988c6 0x6c0bb88950172 0x155422283630332 0x1ac40b284b717a6)) (q (w 0x205c1ce878f0042 0x1ec420b87cd0a26 0x66c0ca88110a02 0x1644028405981c6) (w 0x2d442bb83e500a3 0x1914323861f109e 0x28459c40698a5e 0x2863ef889507d2)))))) (q (q (q (q (q (w 0x14bc2bb8567107d 0x2d4430b86470cd6 0x7ca0bbc46307e6 0x1cec17786d71446) (w 0xa6444641a59766 0xb5c1f8873b068a 0x15ac2bb866b0c2e 0x5dc04481a50eea)) (q (w 0xe5c3ce85070a3e 0xf7c40885710896 0x186c39d417788c6 0xfca0d2c69d034a) (w 0x2c0d280891236 0x5dc438873b05da 0x2841ef84630172 0xc2c05f40a19022))) (q (q (w 0x2fe2be84770b0e 0x2fc14c809f1521 0x59402c80a1102e 0x1ec401086b1145a) (w 0x20443c7850117a6 0x6e40db81990036 0x14842228363096e 0x38c20b844908ba)) (q (w 0x942010c19b032a 0x11442c385490616 0x157414d84170afa 0x1ecc22f87ee80b3) (w 0x1f84359850106d6 0x6ec0cd81951026 0x1645f540a18062 0xa6c13a80a106f6)))) (q (q (q (w 0x9942ae8247054e 0x65420b844506c6 0x2444a240598336 0x28f43c286c1016a) (w 0x117c020830f088e 0x1df4123851d0f02 0x1e343c8850106f6 0xd8c0dd826500b2)) (q (w 0x66c0ca8417088a 0x133c0c7851e80b3 0xdf42ad40a18b46 0x1a6a050c5710142) (w 0x10dc217878306d6 0xe5c05082750ab6 0x2aa413a40a186c6 0xf3c1de40bf8ae2))) (q (q (w 0x2e44a28069160e 0x10dc341878308c6 0x2fc18780b50ab6 0xe7425985070682) (w 0x28f43c280a10f02 0x1dec280877d08be 0x66400d82650f1a 0xd8c0dd81b9032e)) (q (w 0x105c2248521088a 0x1a602c819b032a 0x9d2050c2d704d5 0x1a42ae829b1852) (w 0x86071802100b2 0x2ce45e883e90399 0x9940d9812e80b3 0x84194819b01c6))))) (q (q (q (q (w 0x2e600b8b3080d3 0x1a7c1be81930b45 0x10bc00b86af0a02 0x842ad82470082) (w 0x65420b844500d2 0x2a034c19b01c6 0x313c40b40bf8d3a 0x1f3423b819e825f)) (q (w 0x205c1bd857d1146 0x1a40cd80210a22 0x1a640c802181c6 0x1ad427a8295100d) (w 0x66c0348021102a 0x23342d382aa81c7 0x201c3c987b504da 0x9940d984f50a02))) (q (q (w 0x3240cd80690042 0x596010881501c6 0x135a0bbc8e900d1 0x1ed427d8807048e) (w 0x1a4010819502ee 0xeec06741778336 0x1e8407181bb128e 0x33e2e889550042)) (q (w 0x11e40ccc7170ab5 0x1f8c04988c9019e 0x6dc0cd82650366 0x5dc07180690042) (w 0x844be82748043 0xcea010c06902ca 0x8427f819b032a 0x33e238830880d3)))) (q (q (q (w 0x228c00582d30bbd 0x8427f88150202 0x38c2e2873881c7 0x66c20b802109fe) (w 0x2f3c01084ff1026 0x2c1c51d40e38042 0xb9c0054165816a 0x40439c818f02ef)) (q (w 0x2c0c78a88833f 0x105c46585df05b6 0x105c465819f102a 0x13c1be8750833f) (w 0x177c16b8739082e 0x3fc36a404f8f1a 0x4cc3e4806d01e2 0x1741ce83a50796))) (q (q (w 0x17f402f834d11e2 0x2dc5168001089e 0x58c4f086af015a 0x195424b861f1076) (w 0x108c29186530cbe 0x117402784630ab2 0x2054222844906c6 0x6ec0dc81970f1a)) (q (w 0x105c27c85030a9e 0x67c3ee83df0f36 0x6540cd80e3179e 0x8403484ff0036) (w 0x2c61a86d48003 0x278413482e70c66 0x187c3b9844506c6 0x156439c865305a2))))))) (q (q (q (q (q (q (w 0x1f741ef80010202 0x105c0718bcf033e 0x153c0dc819b032a 0x6034802109fe) (w 0x1662027c46f17d5 0x158a000c0210002 0x41431280130c12 0x704157810303aa)) (q (w 0xf42010c10702ba 0x156439d4069830a 0x13f439c406d84ea 0x38e13a873b016f) (w 0xd1c07186010e51 0x9d439d806d0a96 0x1ca429f869481ff 0x1c8439780e3002e))) (q (q (w 0x152c2a7834701fe 0x1b613a873b00da 0x1e4a07fc2710e41 0x227400541038c16) (w 0x4ce17386b2820f 0x20ec1a589e308d1 0x27743554163909e 0x1abc2788be509fa)) (q (w 0x1534353854b0aae 0x65e0c7800a830b 0x15f4237847d17d5 0x157414481988337) (w 0x69643086b4833f 0x1a620aac6e702a9 0x16fc00581a1059a 0x6de52b8c2e8343)))) (q (q (q (w 0x6860d08be30d5d 0x6e60d082cb0d29 0x2c0db82e10d1d 0x6e434c831b05be) (w 0x27d435a81a10d2a 0x228c00541a18d6a 0xbf44248694836f 0x69434d81a10d62)) (q (w 0x69627e869e8343 0x15f20dcc2b50be1 0x10439741bb8bde 0x7ce28b87c8839b) (w 0x1312123c5431265 0xea43e8405980b2 0xd54123805884a3 0x26a202cc18f0146))) (q (q (w 0x2a074c57101d2 0x7b4005415182a2 0x7560ea800a831f 0x7b645182eb0015) (w 0xcca133caa70015 0xca400588a50042 0x40420687388043 0x1e34080873884d3)) (q (w 0xabe334800a84d7 0xbf63c681e31029 0x40417e426984d2 0x9a6134809b0e72) (w 0x9a414e82a304d5 0x303c031881484d3 0x194c42281a30ee6 0x5c3ee80a90ab2))))) (q (q (q (q (w 0x20442a781010e72 0x18e13486af01ae 0x1fac031887b1025 0x1f74054847b038e) (w 0x1ce413486af002e 0x4a40b640638202 0x1f741bc8bb903fa 0x1ce413486af002e)) (q (w 0x2a0d1c78d0202 0x18c3b981a3059a 0x1e3400b87dd090e 0x1ce40f282690d5e) (w 0x1abc00b87dd0202 0x1dca031c78d04d2 0xb9c00582d1181e 0x2a43ab80631026))) (q (q (w 0x5c39c87dd050a 0x9a4357878d0202 0x2a220f2c5e70347 0x7943b981a3052e) (w 0x15f424485e08347 0x287a0d1c1a31026 0x68c3c681c10626 0x1f7410e875683cb)) (q (w 0x40400b80630e72 0x9a435781e50652 0x19e0d1806680c7 0x1e340d1802111f1) (w 0x118c03240218202 0x20ec32f859f0126 0x156432e863b0caa 0xbb401041e58062)))) (q (q (q (w 0x58418981e50fba 0x1ce4080878d0382 0x4d4031881300ce 0x1abc06b88110366) (w 0x68c1df402184d2 0x18e43d881305b6 0x68c03183c50ee5 0x404033873880c7)) (q (w 0x1e32031c0630f1a 0x18c3ee8017076a 0x68c01082690d5e 0xb3c3c64021902a) (w 0x18e3b980210daa 0xc004861d114d 0x2c4528bad0302 0x1dcc01086d505b2))) (q (q (w 0xb5439c80630652 0x18e3b980210daa 0x1f72033c8150b9e 0x68e03380170376) (w 0x2a033c10100cd 0x8436a818105e2 0x68c40982971286 0xba43c641e580c6)) (q (w 0x204c01086d503ca 0x4040dc40218346 0x8603180210e72 0x1abc0338ac10e71) (w 0x18e5c680218042 0x1bda033c08b13a9 0x3e2045c02109da 0x17145e740f98356)))))) (q (q (q (q (q (w 0x8437b8063082e 0x11dc03840638116 0x22e20b85c480e3 0x5da080c63d0015) (w 0x5c35782a11316 0x1e3403188110fba 0x25f440841779026 0x2a0bbc06302ee)) (q (w 0x60400541a38466 0x6e6118800a8303 0x2a0c8c1910015 0x60c005418d831a) (w 0x79628a800a8307 0x2a0fac1f50015 0x146400541ef83de 0x87628b800a83fb))) (q (q (w 0x2a024c0490015 0x76c0eb41f183e2 0x8be117800a83af 0x147a022c0450015) (w 0x8ac005423183b6 0x77e0ef800a8457 0x2a0eec1dd0015 0x79c00541e983d2)) (q (w 0xfe01f800a83cf 0x2a119c8a70015 0x122c00542699142 0xbf64ec800a85b3) (w 0x21f2084c1090015 0x2634005433b83b6 0xd2e32c800a868f 0x2a1a6ca7f0015)))) (q (q (q (w 0x2a7c005435391be 0xdd6479800a86d7 0x2a921c2ca1b0015 0x2c8c005438b83b6) (w 0xe5e2ea800a8723 0x2a07bc0f70015 0x3004005439b9682 0xe7e4bd800a873b)) (q (w 0x2a1d1cbb30015 0x76c554403b8076 0xeae2fc800a874b 0x2a07ac1db01e9) (w 0x76c072402f805e 0xece2df800a81cb 0x2a1d3c3a70015 0x2f1c00543b58b52))) (q (q (w 0xee65a4800a876f 0x2a021c0430015 0x1cc00543bb93d2 0xef6638800a80e7) (w 0x2a10fc1db043d 0x172400543418682 0xf160ed8880877f 0x2a1bcc3790015)) (q (w 0x164c00543c18782 0xf3e24d800a8797 0x2a1e8c5250015 0x198400543db8d46) (w 0xf9e2fb800a87cb 0x2a1f9c98b0015 0x76c11b43938726 0x1ee03d800a846f))))) (q (q (q (q (w 0x2a092c1250015 0x44400544099462 0x1036520800a8223 0xa1a207c51b0015) (w 0x76c630428783b6 0x10565e6800a83b7 0x2a003c0070015 0x7cc005406980d2)) (q (w 0x2e02c800a83e7 0xffa02cc8c70ab9 0xffe23d80a90866 0x151c111c2230809) (w 0x10cc1ff847b0152 0xba4108881a87ff 0xa8413683ff0db6 0x110413643ff91d6))) (q (q (w 0x98a20ec18b0abe 0xd24403441f831a 0xf7c3ae81cf016a 0x3e443f41cf8046) (w 0x73c1258385018a 0x1fc435a841f0112 0x157c38387e30882 0x1e4c37e87b50316)) (q (w 0x82c1ff841d01da 0x103c1ba40c587fe 0x1e22062c0c50536 0x81c0c740f98686) (w 0x13cc0bb41cf841a 0xa8421e869f07de 0x3140cb80f90ab6 0x26fa103c55d0542)))) (q (q (q (w 0x155c168877518a2 0x157415080c50d36 0x81c2ae82a10d66 0x19f40cf8b6c840f) (w 0x5c2ae829f0dca 0x19f43be419f818a 0x5c372819f09de 0x157414f80c5040e)) (q (w 0x67e16e8774818b 0x66c06285950081 0x99c1a7831c818b 0x155c43a87750086) (w 0x81c1678960840f 0x1ecc21b8c2c841b 0x176c4aa80d10046 0x8343b280b5131e))) (q (q (w 0xbe40a180290152 0x1d6c35986d9048a 0x21d410382cf021e 0x8e2ab83ef018a) (w 0xa621b80ab1859 0xf9c3ba82d10045 0x1b12011c8490aae 0x63413042078b7a)) (q (w 0x2ac0c68a82841b 0xd260118c5c8687 0xd2440d83e718c9 0x1132011c0230aae) (w 0x8c4044349831a 0xdd6304820c869f 0xa458880231349 0x4c13140298156))))))))) (q (q (q (q (q (q (q (q (w 0x2ac1ba80290536 0xd0c1b08b6c8053 0x8c1fc89070dca 0x13021a1cb110052) (w 0x10843be836d09de 0x15142a384010b86 0x8c58886e50686 0xe7c121434395e6)) (q (w 0x8c3c686e50686 0x1e42121c97d1622 0xd3c36083e7033e 0x90c05483fb120e) (w 0x8e01185570052 0xa63be85010f19 0x151414f86e512a6 0x267c190424384c2))) (q (q (w 0x1b0404889790efa 0xc862be845909a6 0x98c12184f501f1 0x1e0c58886e505ea) (w 0x1b92121c78d0046 0x65c07c8b1109ea 0x8c3c1824305ea 0xbd419242438f1a)) (q (w 0xa846014325802e 0x5c1928b110d22 0xc9601180410486 0xd0e0cb81810de5) (w 0x90c01180b90081 0x3e43ed40b9836e 0xc9401180b901f3 0x90e15083f28173)))) (q (q (q (w 0xa6c20f40b98172 0x5c59340b98172 0x1d3400b8696864b 0x27c347434f8e86) (w 0x8c02080170172 0xe1605c80a505d2 0x1aac42384f50d21 0x10400b86b3036e)) (q (w 0xe1612183850046 0x5c1c282430d5d 0xd3a121c0230082 0x1e2417a82890642) (w 0x10442386e5036e 0x90c062830f0046 0x267c3c243218aba 0x2344186877d070b))) (q (q (w 0x99c3728349069e 0xc843c883250eea 0x1e343608465027a 0x29412182f5061e) (w 0x2e404480c50aae 0x8e4be80230082 0x1060cb81e50989 0x1bda05cc0bd0af9)) (q (w 0xa2c37d40bd8042 0x31633a86ef0d22 0x90e34f80170f4d 0x99e35980170fc1) (w 0xb5c16d802304e9 0xc262378308861b 0x2ac2048545073d 0xc86024811a861f))))) (q (q (q (q (w 0x1a3a192cbfd04e9 0x1b0436d8137160a 0xaaa09bcac50aae 0x1b6c09b825309aa) (w 0x1adc47482068557 0x1b0400b86cb026e 0x1a3c155825d0536 0x105c13f42078db6)) (q (w 0xaae09b858c84bb 0xd2609b8b650d6d 0x1b342d189e713fd 0xaac1a4899f06fa) (w 0x1b0414d82750126 0x9743658199002e 0x1af434781370ab6 0x1adc36a816b040e))) (q (q (w 0x22d43214207826e 0x276c5fd425d8db2 0x1b6c103828f0512 0x15c4184857c840f) (w 0x85610a81448513 0xc92155c2e30db1 0xc9610382a70542 0xa8413a82df036d)) (q (w 0x81c15386c1064a 0x1b5409b86b702d6 0x24d436b41378aba 0x13b435b416b826e) (w 0xa740d64207852e 0x2fec1258392835b 0xfca192c6c10676 0x435b4349853a)))) (q (q (q (w 0x194c422826f0692 0x153c17c8245126e 0xcec5fd83250d7a 0xca435f81370dae) (w 0x812000c0170d1e 0xc22102c6bb052e 0x13fc36b43098ae2 0xb4c1024325826e)) (q (w 0xc9435b81d1036e 0x436086db0daa 0xa5c57540018d7e 0x193a0e8c6b7056a) (w 0x20ec0b585a3068a 0x4dc36b89370caa 0x184012420582ea 0xe040578067019a))) (q (q (w 0x13dc17985e30b4a 0x19cc10286d102fe 0x167c15a85710d86 0x21a4347809304aa) (w 0x4dc36b89370cbe 0x1b040e886bb047a 0x436080fd0002 0x13c436b40258d6e)) (q (w 0xed2030c6d5026e 0x1aec03086d105be 0x9400b868f035a 0x415a816b0d6e) (w 0xb7c45a86c0804b 0x2da422886c880c3 0x18435d87a90afa 0x6dc0b584170002)))))) (q (q (q (q (q (w 0x9427c86db0da2 0x113a012c1370dae 0x276c36d4061823a 0x601286bd0002) (w 0x22d435f40258556 0x1b04000825c80cf 0x19a012c6db004a 0x1b0400086d905b6)) (q (w 0x436c86db05ce 0x142c05f86d080cf 0x1aec0b582790a0e 0x213c2b58067004a) (w 0x1b5c36a89370caa 0x19e00086d9026e 0x13fc35b829702a9 0x1b5c45a86bf00ce))) (q (q (w 0x9435d86d5026e 0x416886d880cf 0x1aea000c0670d82 0x1afc0a78025051a) (w 0x1b0400b868f0002 0x1b5c36a86db00ce 0x8bc0344001826e 0x1b4424886c4804b)) (q (w 0x4dc36b84f109fa 0x1b2a033c0010d96 0x1b5a034c0010786 0x1ada057c137027e) (w 0x19e36a80af00ce 0x1b2c171892f17f9 0x1b0403386bb0002 0x2ac365406782d6)))) (q (q (q (w 0xc3c36540af8002 0x2bc0b940bf8002 0x87436483e90a92 0x24dc32a884f017e) (w 0x15ac20b81370dae 0x1b2c35f82db032e 0x22d432186bb0002 0x19a057c6db00ce)) (q (w 0xb6c35f80bf8cce 0xd7c1038110819b 0x436580bf0d7e 0x15c409b86d700ce) (w 0xdc403480cd015e 0x2af2000c1370dae 0x13c405e406785aa 0x1fbc622877680d3))) (q (q (w 0x13ec3da40af8d66 0x2062066c453017f 0xb94011411192fa 0x4de08887931032) (w 0x4dc00082e7134d 0x8c088879304da 0x1ed2088c0c91032 0xbd435a413789e6)) (q (w 0x1032088c8190222 0x3b44dc413f88fa 0x58400040ed8222 0x53e62e87e28223) (w 0x6da0aac0ab0779 0x4da0b0c00105ca 0x1ad209bc8150f82 0x3362b88137019a))))) (q (q (q (q (w 0x3343c9891d04d9 0x3364038c5d1032 0x4de07681ed0e7d 0x3b439f89c3019a) (w 0x3a440d40cd936e 0x3b439f861502d7 0x336066817f8002 0x6b607680e90e7d)) (q (w 0x1cfa0e8c47b0001 0x1e4a0f6c0ed02d6 0x42c37e420585be 0x1e92085c75d019a) (w 0x33437e875d01aa 0x53a066c0ed0e7e 0x33435a8793002e 0x81e2b88452819b))) (q (q (w 0x1cfc0b5810b0199 0x5443bc40cd81da 0xbac02a80008217 0x284416a800080ab) (w 0x3f43bc82d3045e 0x1a207ec0ed0e7e 0x754037425d8366 0x8bc0f281f503de)) (q (w 0xbac0ba82a30ef2 0xb84464879305aa 0x3b439f8265012a 0x206c12e8807019a) (w 0x4b43bc406f835a 0x564076873f05a6 0x9744038579167e 0x201c0db81ad1036)))) (q (q (q (w 0x8140d6881b04ba 0x1bc00081b7025b 0x197c43481ad1036 0xc412e88070ab2) (w 0x2037c0ed0e7e 0x1bc1a28605025a 0x201c0db80ed0e7e 0x1be0d6881b04ba)) (q (w 0x97440381ad1829 0x796172810e825b 0x1cfc03780550259 0x1be0d6881b01da) (w 0xe6a07ec0fd0f25 0x460e815b0132 0x1cfc07e82e105be 0x1cfc0b5806f01da))) (q (q (w 0xa1a037c9b901da 0x419c8b3f01e6 0xb4c17588af0ef2 0x130c1da8513068a) (w 0x95405d81751036 0x194c422823d0126 0x195441d865f10d2 0x334076873f11f6)) (q (w 0x139420b84ff0dfa 0x13f43da84f1100e 0x1be03786b5102a 0x11841978055060d) (w 0x201c3da806f0fc6 0x13c427284fd0dfa 0x2054076873f09fe 0x2ee0a781ec80df))))))) (q (q (q (q (q (q (w 0x1be0f6806f0d9d 0x2fc03781031031 0x20640d6881b040e 0x2fe00b879300de) (w 0x201c07481371035 0x5fc076873f017e 0xbac16a810a817f 0x1cfc15386150002)) (q (w 0x1be037881901da 0x1bc3c980ed0cc5 0x3a405f86b51036 0x1ca037c0ed0e7e) (w 0x1bc05d4073814e 0x27604e800080df 0x19c41638131018d 0x2fe101805c8177))) (q (q (w 0x4fc027c04f0af9 0x3360ad8000818f 0x1ba074c2a702a1 0x62a076c6e5063a) (w 0xa6c07640fd8536 0x11bc37540ed8aae 0x157415080ec8207 0x1bb411080008217)) (q (w 0xca400b82e90566 0x76a096c6910216 0xb6c371824d0616 0xefc19041318df6) (w 0x2d2c0e088770dd6 0xff4185824d01f6 0x19209bc37703aa 0x24456e80b107a6)))) (q (q (q (w 0x20ec32f859f08c6 0x197431d8655109e 0x3042032c13d11f6 0x403286ed0086) (w 0x1be434886e1026e 0x4944f540438216 0x12dc318857708b2 0xb7400080a90ad6)) (q (w 0x195442780430dc6 0x1b9414186e111f6 0x19608586f9025a 0xd0c048c173073d) (w 0x15ac05480650de6 0x10c37182dd0002 0x1b8447d8655109e 0x1be409686e50506))) (q (q (w 0xd344f540658216 0x153c19385070686 0x1b8c2b582830dc2 0xc9c314810b0df2) (w 0x15ac2a780650dda 0x10c37182dd0002 0x4b437282830dc2 0x1b94098810b0df2)) (q (w 0x10e03786fb025a 0x73a032c0a90001 0x75420282c30026 0x4960c183ba8153) (w 0x1e3a096c03114a9 0xb0439e41319416 0x1bc0ab85b4826f 0xf940c1818e829f))))) (q (q (q (q (w 0x56e2c2806e82a3 0x2ca20b5c58700dd 0x1bc2c389170576 0x33a0a7c099029e) (w 0x2e5c3c840cf81f6 0x80c0eb40fb8e4a 0x5fe13a873a82e7 0x1df20d6c3310f09)) (q (w 0x5c37641c18486 0x2d43a641cf8dca 0x99c3c841d78fae 0x6ae0d5844883db) (w 0x1ba0f7c87900dd 0x255c0c7420388ba 0xc0048233045e 0x2001c18d037e))) (q (q (w 0x33c000400988ea 0x6fe031826a819f 0x20e4c3e90391 0xb6c3ba420588ee) (w 0x88608d8000840f 0xe4a119c31b00dd 0xb3c000426d849a 0x1e3c13687750136)) (q (w 0x205a13cc3f30532 0x15141a9828385a2 0x9b43ba8279073e 0x9e61f982990f1e) (w 0x9e44018c371121 0x2d2c000427987e6 0xa36558820c850f 0x1dba150c5470419)))) (q (q (q (w 0x22d403742ab859a 0x78e0f1806e856b 0xaee40284f90df5 0xca4160c4f1037d) (w 0x1a2413a42f38fb6 0xca417987df0046 0xbd62c1806e85e7 0x732114c1d50451)) (q (w 0x3022179c2f305be 0xbcc0e682df05c6 0xbce41f81be839b 0x9c5c081dd0029) (w 0x1c8462c8641075e 0xbec26d805d00de 0x1241fa82f303ee 0x129439683c7024e))) (q (q (w 0xbdc1958b4b0952 0x2640a786790652 0x49e0e680170d2a 0x6e40df84ff01cd) (w 0x1141fa805d1702 0x136c2b88329078e 0x1a5455582e70132 0x40e6801705c6)) (q (w 0x21407f41dd85d2 0x280404b831b010e 0x118c03784990b0e 0x195441d8653108a) (w 0x77425180170ab2 0x1154315804d03ee 0x16dc32e863b024e 0x195441d8a450826)))))) (q (q (q (q (q (w 0xb8c0e684630ab2 0x2aac17382e90002 0x136c5c0805c809b 0xf1c10b806f0452) (w 0x53c09c84a9065a 0x1141fa804d008a 0x197c2fa8413024e 0x20ec522865d0c76)) (q (w 0x19e423185590caa 0x1a5455582e70132 0x40e6801705c6 0x13f40df404d85d2) (w 0xbc043c729010b 0x5c34a82e70652 0x58c39a82e90002 0x7342ac865508c6))) (q (q (w 0x14240df402f85c6 0x17204bc567064e 0x1cd41d58229004e 0xd140df850b00de) (w 0x25c02683e10706 0x264022802f07ea 0xb8c0008695029e 0x213c55582e905ce)) (q (w 0xca42ac86551076 0x3da017c1cd002e 0x9c15c80150752 0xb6418d803b007e) (w 0xb9c0008641049e 0xba404483451556 0x195441d899d07e2 0x4b40c2806d00de)))) (q (q (q (w 0x118c01785330062 0x3162017c1cd002e 0x1bc11484db16c6 0x5c34a814f0132) (w 0x2d8c39e403b839a 0x245c0ed404d805e 0x53c026811b02ae 0x264017873d0076)) (q (w 0x1bc0e680170d2a 0xec023872c8077 0xbc39e809900e2 0x73400b8695029e) (w 0xca416087348077 0x17448b8858808f 0x1cf401d8160809b 0xee0728047005e))) (q (q (w 0x6fa023c27d0dbd 0x1cf402383291726 0x9ba01dc03b005e 0x26417e406d85f2) (w 0x53c3b780f9009a 0x8a4083876f01f2 0x41c3b780f9029e 0x419484f116c6)) (q (w 0x6fc16f806f05c2 0x13601d82cb0652 0x32c15e81510559 0x114013875b0226) (w 0x245c18f831b09b6 0x161c114809905ee 0xb7c038c14f0aae 0x134359877700de))))) (q (q (q (q (w 0xbc00b83290596 0x73401d82e10002 0x30c038806e809b 0x5c35982e10002) (w 0xbc01d832905be 0x163c33d403b839a 0x205a00cc0190036 0x2184037401b85da)) (q (w 0x1be458089ca80e3 0xba40a78000812f 0x10cc40b40cb9556 0x99c194816d0576) (w 0x10dc15d881681cb 0x39c0c885010f66 0x4c20282530306 0x416f8267014e))) (q (q (w 0x1ea009c2e305c2 0x2ac4054407b8322 0x174092807b01ca 0x4641bc81290652) (w 0x1ee13380a7008a 0x1140c780131025 0x99c1bc807b00fa 0xb7c194841105c6)) (q (w 0x1ca009c2e10002 0xafc15e87d101ee 0x4c053804502fa 0x1ec03b807f00fa) (w 0x29c02283790232 0xca420882e304ce 0x2f2c16f82e10002 0xb84171826707de)))) (q (q (q (w 0xebc1d58b908027 0x17407980270fa2 0x136c02283f50226 0x53c04c806f0452) (w 0xca420880130002 0xb8c40982df05c2 0x1ba039c25301ce 0x1ee02e80778452)) (q (w 0x1cc17e83b901de 0x4c0a782df0132 0xca420882e10002 0x20c079825080e7) (w 0xbf40ab81b90226 0xce04c803f0066 0x245c114863f0589 0x1cc019814f00de))) (q (q (w 0xb7c19484110026 0x4e170800105c6 0x40098b630afa 0x134358401385c2) (w 0xce0e680170336 0x42bd81fd1389 0x1fe241840c80e7 0x734204821d17d5)) (q (w 0x1e400040a9802e 0x16cc203836c80f3 0x91c49d403d807a 0x3de15486c681cb) (w 0xeb207fc1cd0f05 0x8c13c411b80ea 0x49e0108ba2824b 0x1b82076c29f01d9)))))))) (q (q (q (q (q (q (w 0x10e400540d981b2 0x1b6122806c8017 0x162a094c36717f9 0x8c1de41398856) (w 0x5560118154829f 0x5920a4ca050291 0xc4403741618aaa 0x596185806e82c7)) (q (w 0x1ba0b6c32300dd 0xc54037417d8626 0x1be18f806e830b 0x2082c1050001) (w 0x3c400040ef81de 0x3ce079800081e3 0x20c7c4890001 0x12400041db890a))) (q (q (w 0x26e04d80008093 0x20acc1590001 0x574000415782ae 0x296052800082bb) (w 0x2053c0a70001 0x11400040998132 0xfe01f8000808b 0x20a6c14d0001)) (q (w 0x11c4000414b8296 0x7de23f800083bb 0x20afc15f0001 0x4640004115822a) (w 0x45e08b80008233 0x882000c1130001 0x1c4c0b541138236 0x1a84130411b85ea)))) (q (q (q (w 0x9165cc86e48453 0x61c45f82478f12 0x61c12b855c830f 0x91c1148028830f) (w 0x61e0c389d10dca 0x61c08d80110b45 0x8a642386e51736 0x61c114825b0ab9)) (q (w 0x4d406083f6830f 0x464000845903ba 0x1e34049841101e6 0x1e440c3872505de) (w 0x443c080018efa 0x168c1a283b1001a 0x61c3928505094e 0x304176832e8183))) (q (q (w 0x61c39285050f22 0x4661d2832e8183 0xfc410b8b350c31 0x4642d183450742) (w 0x1e1420d83df0a42 0x285c23183cd085e 0x1a6c07b88930aca 0x1e342ab877d0182)) (q (w 0x14143c88535082e 0x105c0de81870e4a 0x1c9428283a48183 0x1e3208cc32f030e) (w 0x304480877d09ce 0x85e0c3851c826b 0xa4c127823304f5 0x19fc203828b0e86))))) (q (q (q (q (w 0x8a634d81870e4a 0x91e079834118ad 0x1c9420882290709 0x85c3c88135030e) (w 0x34008800084a3 0x626183b7068a 0xb1417b89910bd1 0x211400085430a8a)) (q (w 0x24c08c874302e2 0x30412883690d36 0x1e44114878505da 0x61c3928411026a) (w 0x8cc1624011842e 0x1c942088011049e 0x7d2008c217030e 0xf941a087810092))) (q (q (w 0x104400880ef01e6 0x61c39282ed12de 0x4610b87910232 0xd9450085730a81) (w 0xc41ef8053016a 0x1e120b8c23d0126 0x425881710522 0x1e4434d867f0e86)) (q (w 0x61c39280b9074a 0x4640608afd0efa 0x275a000c011026a 0x19341c385b9003e) (w 0x280429d83450ae6 0xf7c029836f12be 0x8f40498031080e 0x85e0ee845682e3)))) (q (q (q (w 0x1e02128c4c70682 0x85e1288351042e 0x150c1f58341097d 0x1d0c0b88785042e) (w 0x4123843d0ac2 0x1e444b78411074a 0x4d434d80110172 0x1c9433f80c10232)) (q (w 0xfc0414001830e 0x2b62008c03707ae 0x1d0c3c2809300a6 0x240457e899f0d36) (w 0xde0c387250cfe 0x1f541e48051150d 0x8040ff852f0972 0xc408f830303f6))) (q (q (w 0x175c2ce817905ae 0x18dc54686470b76 0x24c231850b16a2 0x654056816e80a3) (w 0x1374028826f0bd2 0xa2c5a887850bae 0x1dec33f869b0126 0x142c33e84630062)) (q (w 0x43c480370f22 0x61c392823d0f1a 0xe4402e40519202 0x8cc18b878510d6) (w 0x10441d2824f0452 0x1443a182931202 0x1c9433e80370f22 0x43c48c07030e)))))) (q (q (q (q (q (w 0xb1201bc2450003 0x254a028c54907da 0x2692029c4170322 0x14141d280530002) (w 0xdc3c481870e4a 0x139c3be40018236 0x407f878d086e 0x1e2429386e4806f)) (q (w 0x10dc3be81b50052 0x601b800101fe 0x156a014c0091165 0xde15b80018002) (w 0x14e08b81df058d 0x15fa041c03f022d 0x56419e40b9831e 0x8142bf40c18546))) (q (q (w 0x47e45885588233 0x17209ac207102d 0xcf20b7c18502fa 0x13dc3d941718222) (w 0x7420bcc817100a 0x5c0e6413b8276 0x61e006822082fb 0x13c440284170379)) (q (w 0x13fc37d84fd0f66 0x4c3c8418f89ca 0x736009873c836b 0x26602280990441) (w 0x129a0efc20302b5 0xbe43c841fb8462 0xd2057c0af0eee 0xd611d8271015a)))) (q (q (q (w 0x3fc0538b590491 0xca41358c4b002e 0x2faa053c01302fe 0x312c053800903b6) (w 0x29e194801701fe 0x29c03f82190afa 0x794194801701fe 0x29c194801701fe)) (q (w 0xca4126821e814f 0x8062be81e5814e 0x18241ab84f70ec5 0x2ac5ac876f0eea) (w 0x5c07f80a7049a 0x8c0bc82d10652 0x18241ab857d0402 0x5c07f80ab16b2))) (q (q (w 0x3fa0bcc0a70652 0x5e4194801710a6 0x81e1e284c48403 0xa0a0f2c20103c9) (w 0x1dd410081e50046 0x4ea0f2c0a7049a 0xca400b80ff0286 0x50e63787768277)) (q (w 0x7e408f883f044d 0x1b4196803500d6 0x50c2b7856d0602 0x83c3bb879f015e) (w 0x4ec22c824d155a 0x2ac52681b302f2 0x197c2fa818d0aae 0x21144a6865d0c76))))) (q (q (q (q (w 0x3240f285590ca6 0x8ec194801701fe 0x1dda01ac0a70496 0x15da035c0170632) (w 0xd403582d114fa 0x9342ac8655109e 0x29c0f2817908b2 0x1d6c1688740806b)) (q (w 0x92c12680350a9e 0x3fc42981e5014e 0xd60bc8329002e 0x10400482e91231) (w 0x151401a83610152 0x3fc0538179049a 0x248201ac329002e 0x29c12680350402))) (q (q (w 0x10604d8262806b 0xb12035c18f1025 0x8145f5406d81de 0x2be2be8b69014f) (w 0x47e04d806501f1 0x1dba09dc0af1009 0x4ee09d82cf04da 0xd413084ff0685)) (q (w 0x8c401813b0d56 0x1fc10d413b9002 0x3e20bcc8050287 0xca409d8179013e) (w 0x1b6037806c813f 0x2e72037c2e9013d 0x1bca04fc6f30046 0xd4355413b891e)))) (q (q (q (w 0x1bc08f8b3704c2 0x1be194809f0302 0x27e037824d0555 0x27c194811f12c9) (w 0x5e409d880282f3 0x5e414e825e82f3 0x27e04f8329023e 0x201208fc2e700dd)) (q (w 0x27c07c811f021e 0x1be03782e50652 0x29204fc6390045 0x1bc3c4860f05e2) (w 0x3e6011809f100a 0x47e0b282db0edd 0xcdc11b820902b5 0x8c07c811f066a))) (q (q (w 0x1e2414d809f100a 0x5a4567409f80de 0x1bc08f878881f3 0x56e0d1816e823f) (w 0x57402e4169867a 0x5741a383d882f3 0x1dba0c0c281029a 0x25040a682dd1592)) (q (w 0xcd419b822b068e 0xcf20f2c06f0f12 0x1dbc0d182dd02ba 0x1e240f2816502de) (w 0x2fc2b141e580de 0xb6c3b7824d00b6 0x47c19a833700fa 0x16e0f2806f0f12)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711680064),(1,869296994811977772),(2,110511187435616),(3,9187509979136238862380),(4,121510733455388),(5,8449568162992671105068),(8,497705094764506066768378560540),(9,532533),(11,5704785945),(12,170436516552711),(13,1135043453592707117),(14,1540348728224423943),(16,1384560),(17,16711589932),(18,8449514115398290841644),(20,986407079945338908),(21,1135043453592805421),(22,136347495350312),(23,7822230203913374277697),(24,974901),(25,9335169510564934385729),(26,12013019161),(27,12885426217),(29,9298113875234784026689),(30,8449509606301105332326),(31,79724055724060),(32,828761848245592092),(33,76169152746272812272721960),(34,9462710300),(35,98967321780276),(36,112709404557340),(37,20771641885505120832108639064814682118),(38,954862085170012225),(39,16980213856),(40,8338892208197959377074),(41,544751048161878524514095431708),(42,139093858492461),(43,1062975420436734133),(44,136896714375220),(45,1026921882257956964),(46,11678236816),(48,58487999436068769153658762633324675088),(49,12147695728),(50,117110136283164),(51,102261359812637),(52,8120999976),(53,16912449657),(54,102816283877404),(55,125356473090113),(56,1581239),(57,16978903068),(59,102816284008492),(60,95668316930076),(61,842270997457535020),(63,139102516781100),(65,8117288053044708474908),(66,12885893193),(67,900825490670952500),(69,125907571744870),(70,1531274456545533971),(72,7707882690307605819771256837193772),(75,9150454354803755515944),(76,990879889219747868),(77,99516071190556),(78,117108257234972),(79,136904499961956),(80,136901680930869),(82,12147925020),(83,139103053643804),(84,8449626719125890236441),(87,2072604),(88,299611716231608098855497998361),(89,98964167499828),(91,98964167270452),(92,139104060284956),(93,963873136809689239),(94,917544),(96,869291496448401436),(97,138550948823105),(98,5111697109237527760501093981134888),(99,16979329068),(101,810746349486055489),(102,88520954478620),(103,121504357154844),(105,125906430894244),(106,106115154387097),(107,16711491696),(108,6714858065800141701144),(113,12080193588),(114,1031441426146467993),(115,1135006073418686504),(116,1121502422637944876),(117,527418074038609775691406934152),(118,1121498024188772392),(119,102815008776220),(120,120407194820636),(121,120409073868828),(122,138550545227821),(123,136900540309600),(124,869295894494847072),(125,76170481051470903827701824),(126,1121513418157105248),(127,14228652116),(128,106115020038188),(129,9335047908976143106088),(130,88521089064988),(131,139103590645804),(132,435803255473469442647319289900),(133,136901345738792),(134,8154023897059201384501),(135,16980287516),(136,106113677393948),(137,8117508754716224552988),(138,990879889287708700),(139,990879889287643164),(140,139104060399644),(141,103),(142,1585320401322631191),(144,66498742336049359281397801),(145,837753101963763736),(146,99516070953004),(147,16644866160),(148,9298149910631490461749),(149,1031439775671165030),(150,100067638714487),(151,136353737048184),(152,136352328122432),(153,1134990673343520792),(154,1135043458022441005),(155,1135012671293653037),(156,1121514518809747558),(157,125355600846948),(159,139101979017260),(161,16980287532),(162,95668317397088),(163,55617266180278545673420828),(164,5679312392854520861130242727788564),(165,88521357598748),(166,106113677910044),(167,58035154771594429953376300),(168,765704855989878828),(169,12544222867120810532893),(170,64382384263957957951291436),(171,88520954880028),(172,106113677860892),(173,106115691323436),(174,106113677795356),(175,88520417607708),(176,465523227369570182782749799034548887134214),(177,12953575607),(178,12953575611),(179,12282405017),(180,869299743792300076),(181,190),(182,12819292319),(183,12953575568),(184,869295894964207644),(185,11879669805),(187,138552693661808),(188,869290396399943708),(190,14227611673),(191,12080578612),(192,869295895433543708),(193,11342749740),(194,12953575583),(195,990900230655475740),(197,136903493353568),(198,12148056108),(199,138546787590257),(200,15369281580),(203,125906229436460),(204,9187509973088857800800),(205,2072672),(207,102262970974237),(208,139100503080984),(209,106114751537196),(210,900803496478908440),(211,96218610196582),(212,100616656707686),(213,1071980968410472550),(214,963886881375977558),(215,26296424220610443245461524),(216,138555109081153),(218,138551351017525),(219,16980418604),(220,97318121644076),(221,16980287600),(222,125909249630377),(223,12885893232),(224,954873085051469896),(225,102262634881069),(226,4464535452037144829977),(227,990910129816895584),(228,1017933926604660917),(229,1062975421309165732),(230,138550545711169),(231,954868685393428505),(232,121510329843740),(233,1031425482019905638),(234,102816082649132),(235,7896161326729886113815),(237,121510330736668),(238,121510732496924),(239,12752117862),(240,66498041319215767084171292),(241,12953395353),(243,130303604662316),(244,130304007315500),(245,990909026748538976),(246,1135023667216056444),(247,63),(248,1062946280492335148),(249,1067479020398837804),(250,1062946280089681964),(251,121509792972828),(253,9298190449625474580525),(254,139104127393836),(257,16040452198),(258,139103053766684),(259,76170776262442421956411437),(261,136902688047200),(262,99517748903980),(264,2072789),(265,105561237266496),(266,1076465325107781728),(270,130307497500716),(271,138551351525421),(272,990879888884989980),(273,8117540287061851259028),(274,158471136067117589551607054342),(278,227807264501280808414853890054),(279,106114751733804),(280,138554371571757),(281,12819325111),(284,1139532213839986740),(287,810731501515186228),(288,8006792250477536354356),(289,954873082366459969),(302,11342389349),(307,1135023664531472449),(308,8449401512213265580076),(314,16711581748),(315,100617461989524),(318,98964167098409),(319,9187496479333345984614),(323,986392784549593116),(324,16979329052),(326,8117540287061851013164),(330,136904566841446),(336,116010624647212),(343,477895938183556624260329283628),(346,1581243),(352,12885893221),(356,8449568151442496585768),(378,238),(383,6267479993880358082788650075193350),(384,11437512782895235981337),(385,19345137664821423367127046),(386,106115422937257),(388,139103052759068),(390,16711131195),(391,1062975420436488236),(403,37783433413511580186583125),(415,6896549161611433551316247430733849),(419,106114751643692),(421,7121298989300558536748),(423,954868686333870134),(437,842274297536127020),(438,14362935495),(442,8117526766917120065580),(445,139103590522982),(452,124259512238235),(453,11476983853),(454,36573216159653064612380701),(455,900812292571930664),(457,99517748944940),(458,109964048670784),(459,828755251309977644),(460,106115691405456),(462,15369609260),(463,1031423832416747564),(465,1031427131152957484),(466,138551350435885),(467,1031427131354554412),(473,100617462030380),(474,1139536611148349484),(480,614076597166927524316241395756),(485,1139536611953655852),(487,8707894634869057962028),(488,1031432078149599276),(490,114912723607648),(493,1062975417483051052),(497,106115221553215),(498,97318121750572),(499,117110539198508),(516,1062975421309165612),(517,119860996178004),(520,138551351525429),(522,8744788135111842758700),(523,15369789542),(524,130869429954477903000576008),(532,119311441272928),(536,119311307448416),(537,136903762026592),(541,16711852185),(542,136903761928288),(543,119310501748832),(548,130857051668582),(559,1031442525658071142),(560,1031441426146426982),(566,121510733455456),(567,139103053766752),(591,84628386469267435451236372),(595,129757741351014),(597,120960775880800),(598,120960239009888),(599,815244451554738204),(608,1017922379652071526),(614,8449577170191993077862),(616,1071980970558169190),(619,125907370295398),(620,968389382095683686),(648,1117018610058854465),(649,1139536613565079654),(657,544986138285875268),(659,125908376952934),(670,130857252995174),(714,16711852128),(716,15301812265),(717,136901345615968),(719,3547417),(720,8449433037409784758374),(721,125907236061286),(723,1031441426146566246),(726,3481969),(754,116559507824724),(756,1396149973036736534),(757,954873080286421076),(767,16980336853),(771,117110337872041),(774,240186664894134611164583370772),(775,106115020169364),(781,102262970974261),(783,3383639),(790,125908175700070),(796,16980410413),(797,3514721),(808,103367511432038388318265369),(830,16711753824),(885,119860459012136),(888,869299194237984937),(890,9334867745196685008940),(918,119860459110452),(921,1062975420436652134),(954,12483231802),(980,124258908332213),(998,136354073247864),(1000,138553096503420),(1028,1139532216055365696),(1053,3416405),(1058,3383607),(1059,16711590057),(1060,16711606453),(1061,3088695),(1062,136903493427353),(1063,3416445),(1071,1391662868097171476),(1082,136903493329049),(1096,833265447134494760),(1115,125357278396474),(1117,106114751733918),(1118,9150652539580336504876),(1119,125906229543060),(1122,1396149973036736550),(1128,279803768724151291762180300820),(1133,100617462104217),(1139,9335119975916029411356),(1147,25233924183),(1149,25233924151),(1164,1135009369000779805),(1168,138550947881005),(1176,12618104422856248696854),(1181,125909249728681),(1183,1139531116543770772),(1194,3514649),(1196,11437512782895236112425),(1206,109961363660824),(1207,138551350435869),(1214,16711688373),(1223,11437373172956055093273),(1226,11363649243207575085076),(1227,138551888248956),(1231,16711868617),(1265,1531291499445788740),(1270,1116992223390400540),(1280,1531274456680013844),(1281,9335119980317432512564),(1285,105564391546944),(1286,11437661434118532382758),(1287,102262970998896),(1292,16711688375),(1296,9297992278594801811496),(1314,186923151433795),(1318,74960485181075215837495444),(1321,12953510069),(1346,1531305792627163204),(1350,106390084321065884673318929),(1352,125906430894228),(1357,102266930438209),(1367,1031430429688012948),(1368,990910679572963476),(1370,119860459159610),(1375,250093207596888775321025060889),(1376,12148088985),(1377,9335169524312118607992),(1378,16711688361),(1379,8449478082752980951085),(1381,954846687443263509),(1382,16711868629),(1392,16980484301),(1400,1135032458745028649),(1402,136902688022681),(1404,1031425481952796821),(1416,136901345747092),(1432,1135033010379825176),(1433,1116958681775538200),(1448,15385147566806989971476),(1452,1031445275242553492),(1459,102816686710932),(1463,1139547059998621724),(1464,1135012671294603304),(1470,810740296265924657),(1475,138546787426345),(1476,138553766936617),(1485,125357210992681),(1490,1116985074148745256),(1511,13422764073),(1518,9335083946572611223604),(1519,139104864895072),(1521,756688308403052568),(1525,1786060),(1529,102262634881053),(1530,1135044008784920662),(1537,828761847170957352),(1551,124258908332215),(1554,1135009371953569832),(1563,136347495735337),(1564,136354743648297),(1567,109962438058024),(1573,138550545227805),(1575,139104865656952),(1578,1117002666804650025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x88203ec84b04e5 0x17205fc1db0092 0x61c1ba411f83be 0x1da0c3c06503a2) (w 0xa5c09d4077849a 0x200c037878900b6 0x18e4402405b813e 0xdac001413b80b6)) (q (w 0x1bc3c48003852e 0x16c40288010dea 0x16e09d809f1006 0x5ac0b282d50edd) (w 0x16c39a811900df 0x16c0378734813f 0x1be04f8beb0172 0x27e16a82b50ee9))) (q (q (w 0x2e602d8735015e 0x22da08cc6f30b32 0x78c08c413b85a6 0x78e049822c83bf) (w 0x1cd20a8c1d902a1 0x31e063805b0276 0x2d40f1849f0389 0x197c2cf813b8126)) (q (w 0x1d4c3ed80b111f6 0x1dbc5f583050bfe 0x2bc17582d503fa 0x46403787350d0e) (w 0x1aac063805b0172 0x79c163406f83be 0x3cc04181170732 0x16c00987348107)))) (q (q (q (w 0x1be03787890163 0x2c605882b50f11 0x201402d82d70e69 0x744255405b80de) (w 0x16c3b7406f8866 0x3bc029405b8162 0xcf40ad833680a7 0x602058c159054e)) (q (w 0x59419b40b9851e 0x80c0a240c78222 0x516152820a8233 0x1e3a0adc0130001) (w 0x56e0ad81818026 0x4942cd82e70f1d 0x1720adc15b02fe 0x1cb203bc07700da))) (q (q (w 0x8820e2c1dd03ee 0xb0402d41d9808a 0x1e3a0adc15b03bf 0x4c0bf41e58002) (w 0x12aa0fcc12503cf 0xa2440b41fd819e 0x56c009817f0b36 0x1cf2100c59903ca)) (q (w 0xa2437d42098422 0x79a0adc15b0402 0x80600b86b10046 0x82e02d8023186d) (w 0x16c27c81e503ce 0x85e0cd86b2841f 0x83e0f282e7041d 0x83c1338595102d))))) (q (q (q (q (w 0x16640ad81e50512 0x83e034805a82b7 0x4c36f810b0df2 0x56e0ad82198dca) (w 0xbd4255821502d5 0x84e10981e4842b 0x16a10dc2dd0ebd 0x5b402e42138426)) (q (w 0xbd40b580050406 0x5b60f38b9a800b 0x1cc45be81ef0719 0x3fc0ad816d05c2) (w 0x8e410a416d9736 0x10a417482e10e7a 0x5b65cd815b02da 0x2e6c0f7c2e902b5))) (q (q (w 0x56c1728124842b 0x5b62cc816d1736 0x5b400b82e9042d 0x5b65cd815b01fe) (w 0x82617480130411 0x89e173824d02a9 0x4ba114c0231021 0xf9c48c422b8046)) (q (w 0x5b40ad82090422 0x2e6c17282151736 0x4c13a416d82b6 0x5b40f786e48413) (w 0x4fc081857c83df 0x40e0b681ef0df6 0x5b437282e502b5 0x93403b41038206)))) (q (q (q (w 0x49e278812680ef 0x1ea09fc25d00b5 0x9740fc407b80da 0x57c0dc801082b7) (w 0x1a5434c824300ee 0x85c00982d109ee 0x85c10082e9002e 0x84c0ad80ff002e)) (q (w 0x3fa008c05b0206 0x4c34a40778402 0x57e173821282b7 0x57c40b859b01e9) (w 0x57c035416d8426 0x85a0afc01102da 0x3fc008801705ce 0x460cd821302be))) (q (q (w 0x3dc40b82e703f1 0x84a07bc2130206 0x1940a7415f8026 0x1ac401a82e9029f) (w 0x57c0bf80230456 0x99407b80110426 0x5fc011802c82db 0x40c0d9816d0026)) (q (w 0x3b40c5402d8426 0x4c0bf81b30056 0x84c008802d01ee 0x4600882110206) (w 0x46008813f0205 0x186a016c3b3029d 0x40e00880f7856a 0x5fc00880b1102e)))))) (q (q (q (q (q (w 0xad41868774829f 0x440a786b30d62 0x8c09286b0829f 0x5fa0a7c14f024b) (w 0x25640a441038206 0x21144aa80b50602 0x267c2e685d10fde 0x2bc404987b3132a)) (q (w 0x40c37d88170fc2 0x5fc01882b50eea 0x53c008832900b6 0x53e61c86f88293) (w 0x53a0b6c4f500b5 0x5fa0a4c1490046 0x2e43ad414f81ee 0x294c3ac40b9902e))) (q (q (w 0x52405c81030046 0x44403741038022 0x4440f5406f8022 0xf020a4c1d10022) (w 0x1bc0a482b102d2 0x1c40088111030e 0xbb4037c0110206 0x10f40fe410382fe)) (q (w 0x40c37d8af10f66 0x5fc00d80110222 0x13cc3d9401b80de 0x157c3ba843d05b6) (w 0x31e14d8177018e 0x6c06382b50269 0x1be037801100b6 0x1302063c2ed0fc1)))) (q (q (q (w 0xdb400684030a86 0x10c455882228207 0x52427181028293 0x71c11080fd0df2) (w 0x74400d806514a6 0x4402d811100de 0x1be177817e8037 0x4435980e917e5)) (q (w 0xf7c17f40e98036 0x1ecc3ba899f0fde 0x265407484fb056a 0x1a2c37d801100b6) (w 0x1d6a04ac01b012a 0x1bc3f0809500e2 0xbac0bf801b0022 0x444be801b02fe))) (q (q (w 0x25615a819e80df 0x1bc40b80e98022 0x27c0bf406f8036 0x1bc00d80fd013f) (w 0x3a400d406f8022 0x166400dc06f102e 0x3a616e86e280df 0x6e00d806f041d)) (q (w 0x1dd414b82d702fd 0x440b780f902ca 0x6c09f816b0036 0x1ecc27980d680df) (w 0x16c12e8817028a 0x46008806f0036 0x4200dc2d30eed 0x49c02d40118336))))) (q (q (q (q (w 0xdc372406f8aae 0x35e1048000806f 0x3e606b80130261 0x3e4392803b02fd) (w 0x2bd43d9403b8022 0x5dc28082e703da 0x2e9207cc10b0046 0xec01b80f909ea)) (q (w 0xee01d817700b6 0x3e6009812502fd 0x3aa07ec15700f5 0xb9c036807b004e) (w 0xba417380fd013a 0xab4061815b0196 0x1cb2013c1e70aae 0x3f416280bf01e6))) (q (q (w 0x30c04e824f0466 0x56c00980f505d2 0x9e01b803b004e 0x37c11083f90029) (w 0x76c55a401581ba 0x11400a8029051a 0xb4454d839304ae 0x10200ac0a305ce)) (q (w 0x34110818d01ba 0x28c150828d0806 0xf9c17480148053 0x9c01b803b05ce) (w 0x541138122802b 0x5601380370076 0xb9c17480650419 0xec01380150496)))) (q (q (q (w 0x21d440b4015806e 0x1acc01d8037039a 0x39c00ac599002a 0x243754027806e) (w 0xba4173802903b6 0x5437d8691004e 0x293200ac03b006e 0x1940648023031a)) (q (w 0x5c07f801302fe 0xdc02d84f905ce 0x2e2401b82e9002a 0x97c1748064804f) (w 0x4c01a86df0086 0x9c37286fb039e 0x5600880150192 0x79a013c10f01fd))) (q (q (w 0xa1a014c3ef009a 0xa45cd403b8466 0x13e409240298022 0x3fa014c05b0052) (w 0x18e400a80290286 0x8c6274029802a 0x4c0bf86390083 0x540f2801701fe)) (q (w 0x15f200ac5990052 0x862014c57b11ce 0x3e41094015802a 0x1b600487cc808b) (w 0x8402d84f10089 0xba40164045802a 0xd400980c902fe 0x54278801701fe))))))) (q (q (q (q (q (q (w 0x84109805b008a 0x9940aa402d802a 0x1cf400b80ff006a 0x324109802d0026) (w 0x2884303407b808a 0x5c07f81b300f6 0x84c009873d002a 0x24c2016c045005a)) (q (w 0x452022c11d092e 0x5fa03dc14b01e2 0xfac26c40bf82be 0x3760fc82128197) (w 0x1dc009804102fd 0x13c4109802d01ba 0x24fc5f5402d80b6 0x5401680208083))) (q (q (w 0x1de0f280f5005b 0x224404d8b671241 0x79401680150366 0x5c099809b80ee) (w 0x3760f2802d01fe 0xac0d980ed0c0d 0xb400a80dd0136 0x7b2015c07703ca)) (q (w 0x13c4015407785ce 0xae00a802100b6 0x6cc59980a51621 0x5c013409b84a6) (w 0x540f280bf0136 0xb200ac1df0056 0x56109801505ca 0x1be2013c2f1102d)))) (q (q (q (w 0xad40e1402b8216 0x2042016c01502fe 0x16600a832900b2 0xcd419e815d02dd) (w 0x2fe0b286f08137 0x3760b7814d066d 0xa5c04d82351176 0x94c02c40df8056)) (q (w 0xb6037802c80b3 0x52073c14d02f1 0x9a06fc02d01be 0xb406f802b108e) (w 0xb2013c06f0c72 0x16c01384f900b2 0x26a013c02702da 0x8bc5b7802d854a))) (q (q (w 0xb202cc0290afa 0xb637d8817045e 0x16600a802700b2 0x1ca053c0a70af9) (w 0x2fd43d94073804e 0x2c435984fb157e 0x1cc40b87e10172 0x4402d817f00b2)) (q (w 0xd1a02cc027002a 0x1ce04d81a301ba 0x18204dc22f0181 0x5bc46285e900be) (w 0x13e4034405f85ee 0x23140ca839680c3 0xd2c3ad82f702de 0x56439e80d50546))))) (q (q (q (q (w 0x16c030805880d3 0x19a02cc015013e 0x1bc02c4061856a 0x43c030805a80b3) (w 0x542ff807f0e5a 0xf8c0d74061804e 0x1d6c0b1833480cf 0xa9456687ef00ce)) (q (w 0x1bec09e808f045e 0x205c42686b3005a 0x16c0088027170e 0x164030873d002a) (w 0xc015401180de 0x9c00a806f0057 0xb4013820a805b 0x52008c01100de))) (q (q (w 0x1dca008c01101ee 0x414163402d856a 0x46037801080b3 0x440bf80b300b5) (w 0x18608086ae8023 0x54013802b0021 0xae14b8042802b 0x52021c0651805)) (q (w 0x8a4008401580de 0x16c00a84f5004e 0x76c1ae83748023 0xb74016402780ca) (w 0x5427c8010805b 0xac0a3401180b6 0x16e4f68096802b 0x19e02e81d5058d)))) (q (q (q (w 0x1bea037c2e90435 0x14c1a340298052 0x75402c81f080a7 0x5741a3839900ba) (w 0x5436f4059829a 0x440328aae802b 0x1fe27e872880bb 0xdd2015c02b0085)) (q (w 0xb22021c06506c2 0xf42047c0110b4e 0xac36f807f06aa 0x24ec00a402b8022) (w 0x105c1f7802b05b6 0x1fa00ac0110192 0xae00881d10086 0xe3a021c2b50e45))) (q (q (w 0xac16d804300ba 0x5605e8015011e 0x3a2015c2dd0085 0x7ea02ec003056a) (w 0x105c0c484c306b6 0xbc402e408f8022 0x1be200ac0150056 0x4420b80151276)) (q (w 0x440cb8090802b 0x17600883a3141e 0x1dcc048c24d117d 0x1954427805d05b6) (w 0x44032875711f6 0x246048801080bb 0xb202ec4ff00b9 0x5413e805d09fe)))))) (q (q (q (q (q (w 0x2d64013806c805b 0x9e0088065073e 0x19401380910269 0x441d1819e804f) (w 0x2d6423688bc80bb 0x1b6008839f061e 0x1ec4468808900b9 0x119c09e819708c2)) (q (w 0x1b202ec2f10022 0x81c5ac406d8156 0x1b420b826106c2 0x2ac00881930022) (w 0x5fc013881100ba 0x2a200ac015005a 0x4dc01a854907d2 0x9e00884170e4a))) (q (q (w 0x440cb80651499 0x1762938010805b 0x1b92016c0c9005a 0x1b6016808f05ce) (w 0x6cc1598b67043d 0x324032802d00da 0xacc1d3806e805b 0xbc400880c900ba)) (q (w 0x5600a8027005a 0x5600a806b102d 0x72a013c0b70e51 0x1ca2016c011082e) (w 0x11c00880e501c6 0x19600a869502fe 0x18602e8be300c1 0x18416d82b50d31)))) (q (q (q (w 0x2a4400840618d62 0x5403080a30532 0xf9c091406180ca 0x1b634d82e70d36) (w 0x2c5e78c250dc9 0x17405181250746 0x19400a806100da 0x169c008400b8022)) (q (w 0xb6c048875e812f 0x1b400580a305ce 0x2e00a806500c2 0x1bec3d98503102d) (w 0x2c39e805d012e 0x561f48c1e8017 0x1022030c0710015 0x4420b8015082a))) (q (q (w 0x2c03087250186 0x1cf4030872505ce 0x1861aa8010802b 0x42032c1890021) (w 0x12f4008406d897e 0x25e1b080108123 0x4204fc21d0021 0x64c00840a986b2)) (q (w 0x2ce26180108163 0x4205bc2690021 0x2b1c00840b99406 0x30657c8010817b) (w 0x42061cac30021 0x2f7400840d5873a 0x37e598801081bb 0x42071c5110021))))) (q (q (q (q (w 0x129c00840e58b46 0x3ae22f801081d3 0x42078c4cd0021 0x135c00840f788c2) (w 0x3f61bd801081f3 0x42069c0d30021 0x14f40084101882e 0x41628980108207)) (q (w 0x42085c1bd0021 0x1684008410f852a 0x4760db8010822b 0x4202bc0570021) (w 0x18b400841238e66 0x49e20a8010824b 0x42045c08b0021 0x74c00841338332))) (q (q (w 0x4de1e88010826b 0x42083c1070021 0x1024008413d83e6 0x50e1ed8010827f) (w 0x420a2c3cf0021 0xed40084147917a 0x52e1e580108293 0x42003c0070021)) (q (w 0x6440084025804a 0xf601e801082ab 0x420abc1fb0021 0x2c413b40118256) (w 0x38c3c740ab8156 0x4d614281348257 0x2e00580ab0029 0x404011808f04fd)))) (q (q (q (w 0x2e00582751092 0x1ca00acbcf187d 0x94c177805d0562 0xda047c00b05da) (w 0x23c005801300ba 0x2ae01180d6811f 0x2a047c571011d 0x23c035415b85da)) (q (w 0x58e15a877682bf 0x18405c800f127d 0x3e04580f70246 0x154007805d0029) (w 0x4bc0af83ef023a 0x15c0084061811e 0x49401a87248023 0xd65f583e90392))) (q (q (w 0x4c202bc07100c1 0x2c009805700ba 0x23e038818080af 0x1b7a05cc1350029) (w 0x294c0dd812589fe 0x44013412f80ba 0xd2013c0610246 0x404097802715c2)) (q (w 0x9e03080570342 0x5fc0e480c30021 0x18402b8101004e 0x15440481068023) (w 0x44009807107de 0x9fa008c06100ae 0x440808ac51432 0x174424827e804f)))))))) (q (q (q (q (q (q (q (w 0x404008802701ae 0x540aa80f68023 0x5bc08f402780ba 0x2403d8221007e) (w 0x260088159013a 0x2201ac09f0fa1 0x51c09f400985de 0xda004c1010012)) (q (w 0x2c02e800901c6 0x56c004c027102e 0x56c40b400b80d6 0x40a004c0090016) (w 0x474004400b834e 0x240078014804f 0x9c1f7805500ba 0x2b84016400f8012))) (q (q (w 0x25c05180410162 0x154004402d8022 0x3c0bf802707de 0x3c0168008801f) (w 0x7d2004c0110876 0xe64033400f801a 0x3cc041815d029a 0x8bc00781448023)) (q (w 0x194074400f8306 0xa5c060860e804f 0x654056807c805b 0x17ac07580cb11f6) (w 0x24007809f0816 0xde1768021047a 0x128428382250a5d 0x34432881450282)))) (q (q (q (w 0xd8c1bf85210832 0x2dc07c8449003e 0x75c139819503fe 0x943528021131e) (w 0x1a040d983290202 0x8bc2cf80090fae 0x9627e8020803f 0xbb4004801f0f4e)) (q (w 0x196c422861f0b5a 0x1f5c47b86530cbe 0x1cbc11e812d006e 0x7e00487e10012) (w 0xc9c06585391419 0x6540a18507024e 0x1564329884501d6 0x960128728806f))) (q (q (w 0xaba01bc73d006e 0x63c020c2ef01ce 0x40426880210406 0x56404981a480ab) (w 0x63c23182af16a2 0x15c177818e80af 0x15400785070042 0x4b42ac8655006e)) (q (w 0xde080810a801f 0x15601082ed031d 0x3e0078037004a 0x118c2918345026d) (w 0x2a02bc73d0e62 0x4ec359400b8406 0x1043f7815300d2 0x167c422800b00ae))))) (q (q (q (q (w 0x7432a883b0cbe 0x15e2ac86530c3e 0x584181819d04e5 0x176546898f016a) (w 0xccc07081730175 0x1a5415181590072 0x143c193853900ba 0x1140b280890042)) (q (w 0xdcc05e82f11402 0x94398846305b6 0x2114194873d0e4e 0x197431d86551076) (w 0x1564329861f003a 0x4b402b8055025a 0x102007c01f001e 0x1d343ad872105da))) (q (q (w 0x3e004800b001e 0x4f200ec0090bca 0x78408480590022 0x46194810d0ee6) (w 0x7e0ac80530211 0x1b8c0b280f1018a 0x2ca010c329021a 0x148c1a2802582aa)) (q (w 0x2ad2020c1010d4e 0xd1c029804900f6 0x1040ac81090442 0x224049805f01e2) (w 0xca408680210096 0x20ec046865d0c76 0x211400c82ed0022 0xbbc23182d70ca6)))) (q (q (q (w 0x291400a85590caa 0x118c2ac86551076 0x3c023812d003a 0x7c34b401180d6) (w 0x12c3a0809302ca 0xbb4177875705ae 0x1d6c39086e1021a 0x443a6867b0e8a)) (q (w 0x3e1948009001e 0x49439c803700fd 0xbac05740118e72 0x3e0078011023a) (w 0x278c1934011805a 0x1b41a2850708c6 0x22c00a40198166 0x3e008800f003b))) (q (q (w 0x4632a883b0031 0xe5200cc2d30ebd 0x282c004804d006e 0x47200fc009009a) (w 0x3c00f402185d6 0x153c0088558803f 0x3fc080834f03da 0xa7406940118012)) (q (w 0x19456080108083 0x37a008c01f001e 0x7400f4045802e 0x22c3be40118022) (w 0x9841ee8a848093 0x12bc34c824d0f52 0x13f40248017059a 0x3fc47d86551076)))))) (q (q (q (q (q (w 0x19405983450292 0x1260048101037e 0x1241a780c901b1 0x7412980090366) (w 0x1260078011003e 0x22c3be82cf0ec5 0x20ec1f883dd0f52 0x119447d865509fa)) (q (w 0x2408081bf01fe 0x12e03280e5068a 0x52402582e50e85 0x1240a582e51416) (w 0x3e008801f001e 0x460078817029e 0x4405f819f00b5 0x7e00788170366))) (q (q (w 0x1be4408808b18a9 0x7c008800f0093 0x4600788170256 0x440078b6f0b01) (w 0x30c102857c803f 0x840078011003e 0x46008800f02fe 0xb4599817d0f1d)) (q (w 0x94c00780090366 0x3c00880490022 0x340f48144801f 0x4241f280ef022e) (w 0x5bc01f8150801b 0x2c03c83c1030a 0x10a008c00f056a 0x2f200fc73d05b6)))) (q (q (q (w 0x6e00f801b056a 0x26a008c2b50022 0x4615a80110036 0x3200dc23f0e49) (w 0x4c00480ff01f6 0x1044043800b00f2 0xe9404381b5010e 0x3c01b8011010e)) (q (w 0x4606d8112801b 0x7e06681c50131 0x12aa010c00d008d 0x434205402d8222) (w 0xfe0ee81f7019e 0xb4256843f0021 0x2403982b1007e 0x4600781110652))) (q (q (w 0x3400882ed00d5 0x3ec09440118042 0x6fc27f8b708043 0x1c92006c00d0022) (w 0x1cf4006802b05d2 0xb540b187908023 0x4400682ef05c2 0xec40ab8002801b)) (q (w 0x9c08080650166 0x77405281d88007 0x19405983b117d6 0x2c03c80270202) (w 0x19405983b10462 0x1ba005c0270202 0x4041f58549049a 0x11ac29181ad17d6))))) (q (q (q (q (w 0x2cc1d883450016 0x3fc013810100ca 0x24007800d0006 0x7400680650082) (w 0x63c0314003801a 0x13a001c003001a 0xe007800301fa 0x11bc255811905e9)) (q (w 0x360fb87cc8017 0x5ac0b783d50f99 0x46256800f0006 0x12aa00ec003029d) (w 0x3c008402783ba 0xc00e88168023 0x5c412c8388803b 0x1d404081170442))) (q (q (w 0x7740b584ad02de 0x444008402b8222 0x34080800f0056 0x3c00e81010056) (w 0x25440b400d8006 0x1e3a006c00d0006 0x2f7c001800d0362 0x1c4001c00f0006)) (q (w 0x40410181aa801b 0x20ec075833e801f 0x4c434d86550352 0x7b4001804d0ab2) (w 0x2407f801b0062 0x73c3484011801a 0xec06a8bea803b 0xbb407d8121049e)))) (q (q (q (w 0x3fc00d81ed003a 0x1e401b80130012 0x6c001800f0022 0x3e004800d01fe) (w 0x3c008c0850381 0x6c1778009001a 0x2400680ff03da 0xf401c8114801f)) (q (w 0x24017801e8037 0x7639e872501ea 0x8200fc04d0261 0x7c06680130012) (w 0x6c004800d003a 0x1c92007c003001e 0x34007896f1896 0x3fc0228130801f))) (q (q (w 0x3c09a8a530012 0xc00781670006 0xb0c1c580ea801f 0x404127823300a2) (w 0x474009c0190012 0x24008800f0006 0x3c019800d0e4a 0x47400740118012)) (q (w 0xc2401380dc8033 0x1c940268241019a 0xc0268012803b 0x44006801d0032) (w 0x440028009001e 0x2c39640058006 0x24392804d0482 0x3c00282eb020a))))))) (q (q (q (q (w 0x5400c800d0022 0x1600180110036 0xc00280b90116 0x2e0548024800b) (w 0xc002808f02fd 0xd1442f8254801f 0x404074809102ea 0x5c46d86b08023)) (q (w 0x143ef800d0f1e 0xc007824b0012 0x16080800a8007 0xc00480c704e9) (w 0xc17682748017 0x24c0bd860c801b 0x1d6c35986fb0fde 0x267c002800b001a))) (q (q (w 0xc06b8ac504ea 0xc15a80a0800b 0x1ecc28080288017 0x2b1413a800b1026) (w 0x1600180d7000a 0x4ca006c10f0005 0x35c0068005158a 0x25f400140058006)) (q (w 0x3c03b8000801f 0xc00480050046 0x35a002c003021e 0x212400280031432) (w 0x1f82002c003000a 0x3e002800905de 0x1fbc01a83eb0271 0x1acc11e81e30022)))) (q (q (q (w 0x1194177868b0eb6 0x240068acb001e 0xbac001867d000a 0x360018275000a) (w 0x265c001800b04e9 0x1e0068003000e 0x9d400382eb0009 0x25f40018a190006)) (q (w 0xb9405540078006 0xc00280070002 0x1407e80a6800b 0xa6c08e827505d6) (w 0x1600180050aba 0x1574076808b12d9 0x406b80ff002e 0x24001810f000a))) (w 0x236 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h63 h64 h66 h111 h117 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4154 u120 120),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u7 Z1149 7),(R Z2167 u122 122),Z3645⟩,⟨(R u71 Z370 71),(R Z1393 u123 123),Z2371,Z3921⟩,⟨(R u30 Z671 30),Z1565,(R u52 Z2666 52),Z4000⟩,⟨Z901,(R Z1865 u116 116),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4069⟩⟩,⟨⟨Z158,Z1200,Z2252,Z3718⟩,⟨(R u66 Z481 66),Z1436,Z2444,Z3949⟩,⟨(R u7 Z714 7),Z1597,Z2806,Z4017⟩,⟨Z935,(R u37 Z1907 37),Z3351,(R Z4101 u63 63)⟩⟩,⟨⟨Z288,(R u57 Z1244 57),Z2268,Z3801⟩,⟨Z538,(R Z1494 u94 94),(R Z2590 u116 116),Z3965⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R (R u57 Z2929 57) u58 58),Z4034⟩,⟨Z998,(R u101 (R u71 Z1988 71) 101),Z3439,Z4119⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1339 u94 94) u122 122),Z2340,Z3866⟩,⟨Z593,(R u30 Z1512 30),(R u52 Z2650 52),Z3982⟩,⟨Z800,(R u66 Z1758 66),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4051⟩,⟨Z1106,(R u57 Z2070 57),Z3599,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4158 u120 120),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u71 Z1165 71),(R Z2191 u44 44),Z3663⟩,⟨Z440,Z1424,Z2375,Z3933⟩,⟨Z683,Z1582,Z2755,Z4005⟩,⟨Z905,(R Z1869 u116 116),(R (R (R Z3261 u111 111) u125 125) u128 128),Z4073⟩⟩,⟨⟨(R u66 Z179 66),Z1209,Z2256,Z3750⟩,⟨Z485,Z1440,(R (R Z2461 u44 44) u64 64),Z3953⟩,⟨(R u71 Z733 71),Z1606,(R (R Z2856 u117 117) u120 120),Z4022⟩,⟨Z952,(R u101 Z1933 101),Z3382,Z4106⟩⟩,⟨⟨Z293,(R u57 Z1251 57),Z2275,Z3829⟩,⟨Z546,(R (R Z1498 u94 94) u125 125),Z2594,Z3970⟩,⟨Z782,Z1726,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4039⟩,⟨Z1017,Z2025,Z3505,(R Z4125 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1358,Z2346,Z3875⟩,⟨Z597,(R u30 Z1516 30),(R u52 Z2654 52),Z3988⟩,⟨Z804,Z1791,(R u57 Z3111 57),Z4056⟩,⟨Z1118,(R u121 Z2096 121),Z3613,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z4162 u120 120),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u71 Z1172 71),Z2211,Z3696⟩,⟨Z453,Z1428,Z2380,Z3940⟩,⟨Z696,Z1586,Z2770,Z4009⟩,⟨(R u66 Z909 66),(R u37 Z1880 37),Z3321,Z4077⟩⟩,⟨⟨(R u66 Z183 66),Z1220,Z2260,Z3756⟩,⟨Z499,Z1444,Z2488,Z3957⟩,⟨(R u71 Z748 71),Z1638,(R u57 Z2919 57),Z4026⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1937 101),Z3388,Z4111⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1282 u73 73) u81 81),(R u101 Z2307 101),Z3854⟩,⟨(R (R Z571 u28 28) u44 44),(R u30 Z1504 30),Z2636,Z3974⟩,⟨Z790,Z1750,(R u57 Z3013 57),Z4043⟩,⟨(R Z1021 u116 116),Z2034,Z3569,Z4129⟩⟩,⟨⟨(R u71 Z362 71),(R Z1364 u28 28),Z2359,Z3881⟩,⟨Z629,(R u30 Z1520 30),(R u52 Z2658 52),Z3992⟩,⟨(R u1 Z814 1),(R (R Z1817 u67 67) u97 97),Z3158,Z4060⟩,⟨(R Z1126 u94 94),(R (R Z2138 u44 44) u58 58),Z3617,(R Z4146 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4166 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,(R (R Z2221 u111 111) u123 123),Z3712⟩,⟨(R u66 Z477 66),Z1432,(R Z2406 u63 63),Z3944⟩,⟨(R Z703 u94 94),Z1591,Z2799,(R Z4013 u120 120)⟩,⟨Z922,(R u101 Z1895 101),Z3331,Z4091⟩⟩,⟨⟨Z187,(R Z1233 u120 120),Z2264,Z3760⟩,⟨Z512,Z1484,(R u52 Z2557 52),Z3961⟩,⟨Z768,(R (R Z1656 u94 94) u128 128),(R u57 Z2925 57),(R Z4030 u120 120)⟩,⟨(R u52 Z977 52),(R u37 (R u7 Z1962 7) 37),Z3432,Z4115⟩⟩,⟨⟨(R u71 Z330 71),Z1317,Z2329,Z3861⟩,⟨Z581,(R u30 Z1508 30),(R (R Z2644 u116 116) u123 123),Z3978⟩,⟨Z796,(R u66 Z1754 66),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4047⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R Z2058 u120 120),Z3577,Z4133⟩⟩,⟨⟨(R u71 Z366 71),(R Z1389 u123 123),Z2366,Z3903⟩,⟨(R (R Z651 u69 69) u73 73),Z1554,(R u52 Z2662 52),Z3996⟩,⟨Z873,(R u52 Z1837 52),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4064 u63 63)⟩,⟨(R u7 Z1135 7),Z2154,Z3632,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4155,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u71 Z1158 71),(R Z2168 u122 122),Z3651⟩,⟨Z386,Z1421,Z2372,Z3923⟩,⟨Z679,(R Z1577 u63 63),(R u52 Z2667 52),Z4001⟩,⟨(R u66 Z902 66),Z1866,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4070⟩⟩,⟨⟨Z161,Z1202,Z2253,Z3719⟩,⟨Z482,Z1437,(R (R Z2456 u44 44) u64 64),Z3950⟩,⟨(R u7 Z722 7),Z1598,Z2810,Z4018⟩,⟨Z940,(R u37 Z1908 37),Z3352,Z4103⟩⟩,⟨⟨Z289,(R u57 Z1245 57),Z2269,Z3823⟩,⟨(R (R Z540 u67 67) u73 73),(R (R Z1495 u94 94) u125 125),(R (R Z2591 u116 116) u122 122),Z3966⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u121 Z2942 121),Z4035⟩,⟨Z999,(R u101 (R u71 Z1997 71) 101),Z3443,Z4120⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1340 u94 94) u122 122),Z2341,Z3868⟩,⟨Z594,(R u30 Z1513 30),(R u52 Z2651 52),Z3983⟩,⟨Z801,Z1765,(R (R (R Z3103 u116 116) u123 123) u128 128),Z4053⟩,⟨Z1108,(R u57 Z2074 57),Z3601,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4159,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u71 Z1167 71),(R Z2193 u44 44),Z3665⟩,⟨Z444,Z1425,Z2376,Z3935⟩,⟨Z685,Z1583,Z2764,Z4006⟩,⟨(R u66 Z906 66),(R Z1870 u116 116),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4074⟩⟩,⟨⟨(R u66 Z180 66),Z1210,Z2257,Z3752⟩,⟨(R u66 Z486 66),Z1441,(R (R Z2484 u111 111) u128 128),Z3954⟩,⟨(R u71 Z739 71),(R u30 Z1609 30),(R u52 Z2871 52),Z4023⟩,⟨Z961,(R u101 Z1934 101),Z3384,Z4107⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1265 121),Z2276,Z3830⟩,⟨Z548,(R u30 Z1501 30),(R u52 Z2604 52),Z3971⟩,⟨Z785,Z1729,(R u57 Z3001 57),Z4040⟩,⟨(R Z1018 u116 116),Z2026,Z3545,Z4126⟩⟩,⟨⟨(R u7 Z344 7),Z1360,Z2348,Z3876⟩,⟨Z598,(R u30 Z1517 30),(R u52 Z2655 52),Z3989⟩,⟨Z807,Z1799,(R u57 Z3112 57),Z4057⟩,⟨Z1121,(R u121 Z2102 121),Z3614,(R Z4143 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4163 u120 120),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u71 Z1174 71),(R (R Z2217 u111 111) u123 123),Z3707⟩,⟨Z456,Z1429,Z2381,Z3941⟩,⟨(R Z699 u94 94),Z1588,Z2796,Z4010⟩,⟨(R u66 Z910 66),(R u37 (R Z1888 u5 5) 37),Z3322,(R Z4078 u63 63)⟩⟩,⟨⟨Z184,Z1222,Z2261,Z3757⟩,⟨Z500,Z1445,(R u121 Z2516 121),Z3958⟩,⟨(R Z754 u111 111),(R Z1653 u94 94),(R u57 Z2921 57),Z4027⟩,⟨Z970,(R u101 Z1939 101),Z3390,Z4112⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1288,(R u101 Z2311 101),Z3858⟩,⟨(R (R Z572 u28 28) u44 44),(R u30 Z1505 30),Z2639,Z3975⟩,⟨Z791,(R u66 Z1751 66),(R u57 Z3014 57),Z4044⟩,⟨(R Z1022 u116 116),Z2050,Z3570,(R Z4130 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1365 u28 28),Z2361,Z3897⟩,⟨Z635,(R u30 Z1524 30),(R u52 Z2659 52),Z3993⟩,⟨(R u1 Z823 1),Z1818,(R u30 Z3168 30),(R Z4061 u120 120)⟩,⟨(R Z1127 u94 94),(R (R Z2140 u44 44) u58 58),Z3618,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4167 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1191,(R (R Z2222 u111 111) u123 123),Z3713⟩,⟨Z478,Z1433,(R Z2408 u63 63),Z3945⟩,⟨(R Z704 u94 94),Z1592,(R (R Z2800 u117 117) u120 120),Z4014⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3333,(R Z4095 u120 120)⟩⟩,⟨⟨(R u66 Z284 66),Z1235,Z2265,Z3762⟩,⟨Z525,Z1485,Z2560,Z3962⟩,⟨Z770,(R Z1657 u128 128),(R u57 Z2926 57),Z4031⟩,⟨(R u52 Z980 52),(R u37 (R u7 Z1971 7) 37),Z3433,Z4116⟩⟩,⟨⟨(R u71 Z331 71),Z1328,Z2330,Z3862⟩,⟨Z588,(R u30 Z1509 30),(R (R Z2645 u116 116) u123 123),(R Z3979 u63 63)⟩,⟨Z797,Z1755,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z4048⟩,⟨Z1076,(R Z2060 u120 120),Z3578,Z4134⟩⟩,⟨⟨(R u71 Z367 71),(R Z1390 u123 123),Z2368,Z3905⟩,⟨Z652,Z1558,(R u52 Z2663 52),Z3997⟩,⟨Z875,(R Z1840 u44 44),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4065⟩,⟨(R u7 Z1137 7),Z2156,Z3633,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4156,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u71 Z1161 71),(R Z2169 u122 122),Z3654⟩,⟨(R u1 Z389 1),Z1422,Z2373,Z3925⟩,⟨Z680,Z1580,Z2722,Z4002⟩,⟨Z903,(R Z1867 u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4071⟩⟩,⟨⟨(R Z164 u2 2),Z1203,Z2254,Z3722⟩,⟨(R u66 Z483 66),Z1438,(R (R Z2458 u44 44) u64 64),Z3951⟩,⟨(R u7 Z723 7),Z1600,Z2850,Z4019⟩,⟨Z948,(R u37 Z1912 37),Z3353,Z4104⟩⟩,⟨⟨(R u66 Z290 66),(R u57 Z1248 57),Z2271,Z3826⟩,⟨(R (R Z541 u67 67) u73 73),(R (R Z1496 u94 94) u125 125),(R Z2592 u122 122),Z3968⟩,⟨Z778,Z1712,(R u121 Z2943 121),Z4036⟩,⟨Z1004,(R u101 (R u71 Z2000 71) 101),Z3469,Z4121⟩⟩,⟨⟨(R u7 Z341 7),Z1341,Z2342,Z3873⟩,⟨Z595,(R u30 Z1514 30),(R u52 Z2652 52),Z3984⟩,⟨Z802,Z1773,(R (R (R Z3104 u116 116) u122 122) u128 128),Z4054⟩,⟨Z1109,(R u57 Z2080 57),Z3602,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4160,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u71 Z1169 71),(R Z2194 u44 44),Z3670⟩,⟨Z450,Z1426,Z2377,(R Z3937 u63 63)⟩,⟨Z687,Z1584,Z2767,Z4007⟩,⟨(R u66 Z907 66),(R u37 Z1873 37),Z3317,(R Z4075 u120 120)⟩⟩,⟨⟨(R u66 Z181 66),Z1213,Z2258,Z3753⟩,⟨Z493,Z1442,(R (R Z2485 u111 111) u128 128),Z3955⟩,⟨(R u71 Z742 71),(R (R Z1631 u28 28) u64 64),Z2875,Z4024⟩,⟨(R (R Z964 u67 67) u81 81),(R u101 Z1935 101),Z3385,Z4108⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1268 121),(R u37 Z2278 37),Z3833⟩,⟨(R (R Z569 u28 28) u44 44),(R u30 Z1502 30),Z2632,Z3972⟩,⟨Z787,(R Z1735 u2 2),(R u57 Z3002 57),Z4041⟩,⟨(R Z1019 u116 116),Z2028,Z3563,Z4127⟩⟩,⟨⟨Z360,(R Z1362 u28 28),Z2356,Z3878⟩,⟨(R Z621 u5 5),(R u30 Z1518 30),(R u52 Z2656 52),Z3990⟩,⟨Z809,(R (R Z1813 u67 67) u97 97),(R u57 Z3123 57),Z4058⟩,⟨(R Z1123 u94 94),(R (R Z2112 u73 73) u97 97),Z3615,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R (R Z4164 u63 63) u120 120),(R u66 Z87 66),(R u66 Z87 66)⟩,(R u71 Z1175 71),(R (R Z2219 u111 111) u123 123),Z3708⟩,⟨Z459,Z1430,Z2383,Z3942⟩,⟨(R Z701 u94 94),Z1589,Z2797,Z4011⟩,⟨Z917,(R u101 Z1889 101),Z3327,Z4085⟩⟩,⟨⟨Z185,Z1225,Z2262,Z3758⟩,⟨Z503,Z1447,(R (R (R Z2537 u81 81) u97 97) u117 117),(R Z3959 u63 63)⟩,⟨Z758,(R (R Z1654 u94 94) u128 128),(R u57 Z2922 57),Z4028⟩,⟨Z973,(R u101 Z1940 101),Z3399,(R Z4113 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),Z3859⟩,⟨Z577,(R u30 Z1506 30),(R (R Z2641 u116 116) u123 123),(R Z3976 u120 120)⟩,⟨Z794,Z1752,(R u57 Z3015 57),Z4045⟩,⟨Z1051,Z2052,Z3572,(R Z4131 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1366 u28 28),Z2362,Z3899⟩,⟨(R (R Z646 u69 69) u73 73),(R u30 Z1525 30),(R u52 Z2660 52),Z3994⟩,⟨Z864,Z1822,(R u30 Z3178 30),Z4062⟩,⟨(R Z1128 u94 94),(R (R Z2141 u44 44) u58 58),Z3619,Z4148⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1197,Z2250,Z3715⟩,⟨Z479,Z1434,Z2435,Z3946⟩,⟨(R u7 Z710 7),Z1594,(R (R Z2802 u117 117) u120 120),Z4015⟩,⟨Z928,Z1905,Z3337,Z4097⟩⟩,⟨⟨(R u66 Z285 66),(R u57 Z1239 57),Z2266,Z3763⟩,⟨Z526,Z1487,(R (R Z2588 u116 116) u122 122),Z3963⟩,⟨Z771,(R (R Z1658 u94 94) u128 128),(R u57 Z2927 57),Z4032⟩,⟨(R u52 Z986 52),(R u37 (R u7 Z1973 7) 37),Z3434,Z4117⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1336 u94 94) u122 122),Z2332,Z3863⟩,⟨Z591,(R u30 Z1510 30),(R u52 Z2648 52),Z3980⟩,⟨Z798,(R u66 Z1756 66),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R Z4049 u63 63)⟩,⟨Z1103,Z2064,Z3579,(R Z4136 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1391 u123 123),Z2369,Z3907⟩,⟨(R u30 Z664 30),Z1559,(R u52 Z2664 52),(R Z3998 u63 63)⟩,⟨Z879,Z1846,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4067⟩,⟨(R u7 Z1141 7),(R Z2164 u122 122),Z3641,(R Z4152 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4157 u63 63),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u71 Z1163 71),Z2170,Z3661⟩,⟨(R u1 Z395 1),Z1423,Z2374,Z3927⟩,⟨Z682,Z1581,Z2753,Z4003⟩,⟨(R u66 Z904 66),(R Z1868 u116 116),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4072⟩⟩,⟨⟨(R u66 Z178 66),Z1205,Z2255,Z3724⟩,⟨(R u66 Z484 66),Z1439,(R (R Z2460 u44 44) u64 64),Z3952⟩,⟨(R u7 Z725 7),Z1605,(R (R Z2855 u117 117) u120 120),Z4020⟩,⟨Z950,(R u101 Z1932 101),Z3359,Z4105⟩⟩,⟨⟨(R u66 Z291 66),(R u57 Z1250 57),Z2274,Z3827⟩,⟨(R (R Z545 u67 67) u73 73),(R (R Z1497 u94 94) u125 125),(R (R Z2593 u116 116) u122 122),Z3969⟩,⟨Z779,Z1723,(R u121 Z2944 121),Z4038⟩,⟨Z1008,Z2011,Z3501,(R Z4124 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z1352,Z2345,Z3874⟩,⟨Z596,(R u30 Z1515 30),(R u52 Z2653 52),Z3987⟩,⟨Z803,Z1788,(R u57 Z3110 57),Z4055⟩,⟨Z1112,(R u121 Z2093 121),Z3610,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z4161 u63 63),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u71 Z1171 71),(R Z2195 u44 44),Z3689⟩,⟨Z452,Z1427,Z2378,Z3939⟩,⟨Z691,Z1585,Z2768,Z4008⟩,⟨Z908,(R u37 Z1879 37),Z3319,Z4076⟩⟩,⟨⟨(R u66 Z182 66),Z1219,Z2259,Z3754⟩,⟨Z496,Z1443,(R (R Z2486 u111 111) u128 128),(R Z3956 u120 120)⟩,⟨(R u71 Z745 71),Z1637,(R Z2883 u64 64),Z4025⟩,⟨(R (R Z966 u67 67) u81 81),(R u101 Z1936 101),Z3386,(R Z4110 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1274 121),(R u37 Z2287 37),Z3840⟩,⟨(R (R Z570 u28 28) u44 44),(R u30 Z1503 30),Z2633,Z3973⟩,⟨Z788,Z1749,(R u57 Z3003 57),Z4042⟩,⟨(R Z1020 u116 116),Z2031,Z3564,Z4128⟩⟩,⟨⟨(R u71 Z361 71),(R Z1363 u28 28),Z2358,Z3879⟩,⟨Z628,(R u30 Z1519 30),(R u52 Z2657 52),Z3991⟩,⟨Z810,(R (R Z1814 u67 67) u97 97),(R u57 Z3124 57),Z4059⟩,⟨(R Z1124 u94 94),Z2117,Z3616,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4165,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R Z2220 u123 123),Z3710⟩,⟨(R Z461 u2 2),Z1431,Z2389,Z3943⟩,⟨(R Z702 u94 94),Z1590,Z2798,Z4012⟩,⟨Z919,(R u101 Z1891 101),Z3328,Z4087⟩⟩,⟨⟨Z186,(R Z1231 u120 120),Z2263,Z3759⟩,⟨Z509,Z1473,Z2541,Z3960⟩,⟨Z764,(R (R Z1655 u94 94) u128 128),(R u57 Z2924 57),Z4029⟩,⟨(R u52 Z974 52),Z1957,Z3420,Z4114⟩⟩,⟨⟨(R u71 Z321 71),Z1316,(R (R Z2325 u111 111) u125 125),Z3860⟩,⟨Z579,(R u30 Z1507 30),(R (R Z2642 u116 116) u123 123),Z3977⟩,⟨Z795,(R u66 Z1753 66),Z3052,(R Z4046 u120 120)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),Z2055,Z3574,Z4132⟩⟩,⟨⟨(R u71 Z365 71),Z1384,Z2365,Z3901⟩,⟨(R (R Z647 u69 69) u73 73),Z1553,(R u52 Z2661 52),(R Z3995 u120 120)⟩,⟨Z866,Z1831,(R (R Z3179 u58 58) u64 64),Z4063⟩,⟨Z1129,(R (R Z2143 u44 44) u58 58),Z3620,(R Z4149 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z1199,Z2251,Z3716⟩,⟨(R u66 Z480 66),Z1435,Z2439,Z3948⟩,⟨(R u7 Z713 7),Z1595,(R (R Z2803 u117 117) u120 120),(R Z4016 u63 63)⟩,⟨Z932,(R u37 Z1906 37),Z3339,Z4099⟩⟩,⟨⟨Z287,(R u57 Z1242 57),Z2267,Z3764⟩,⟨Z529,Z1490,(R (R Z2589 u116 116) u122 122),Z3964⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),(R Z4033 u63 63)⟩,⟨Z997,(R u37 (R u7 Z1974 7) 37),Z3437,Z4118⟩⟩,⟨⟨Z334,(R (R Z1337 u94 94) u122 122),Z2335,Z3864⟩,⟨Z592,(R u30 Z1511 30),(R u52 Z2649 52),Z3981⟩,⟨Z799,(R u66 Z1757 66),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4050⟩,⟨Z1105,(R u57 Z2067 57),Z3589,Z4137⟩⟩,⟨⟨(R u71 Z369 71),(R Z1392 u123 123),Z2370,Z3909⟩,⟨(R u30 Z668 30),Z1564,(R u52 Z2665 52),Z3999⟩,⟨Z882,Z1848,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4068⟩,⟨(R u7 Z1146 7),(R Z2166 u122 122),Z3644,Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
