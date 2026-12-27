import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2395780 : Store4 := (node (node (node (node (node (lf 286727) (lf 11879702697) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 1695903) (lf 2105505) (lf 130307833233612) (lf 3424627)) (node (lf 6107389979) (lf 1712335) (lf 2023543) (lf 131951596797976)) (node (lf 30239724199971) (lf 15101272217) (lf 3162371) (lf 15034081376))) (node (node (lf 2483200005) (lf 134152365310100) (lf 61029808365639) (lf 3227987)) (node (lf 82814444134824463330082835) (lf 14295867589) (lf 140203773452463) (lf 3506557)) (node (lf 6375858207) (lf 5839167571) (lf 16577781943) (lf 139649252048936)) (node (lf 8486322024707362447494) (lf 6510321749) (lf 3227913) (lf 136353669906516))) (node (node (lf 1630343) (lf 31339772715033) (lf 16712081637) (lf 3318163)) (node (lf 117108257235077) (lf 745551) (lf 9445818464107209818288) (lf 1105987)) (node (lf 15100813471) (lf 12544200349672429617172) (lf 8523833403) (lf 647226)) (node (lf 7181000739) (lf 69825364451415) (lf 3522841) (lf 139653278580836))) (node (node (lf 106501) (lf 11732696719070832476190) (lf 9224444023324234498218) (lf 3506535)) (node (lf 1253401) (lf 7315529805) (lf 2007219) (lf 16107233392)) (node (lf 6778298403) (lf 66526426882133) (lf 140204310257855) (lf 15033983072)) (node (lf 7449600047) (lf 123710025212113) (lf 3326251) (lf 7449600047)))) (node (node (node (lf 1335429) (lf 16174686353) (lf 15504007331) (lf 3227975)) (node (lf 5435957261) (lf 680003) (lf 69826572574827) (lf 3424633)) (node (lf 2214813717) (lf 1712209) (lf 8121147447) (lf 11274764328)) (node (lf 88859811084653856798556166) (lf 6241869907) (lf 3252619) (lf 15436734566))) (node (node (lf 10000375941) (lf 93696104730989123407855654) (lf 13208400238163494748198) (lf 3424597)) (node (lf 7748434236364146507923) (lf 15369543813) (lf 62129856716849) (lf 3408255)) (node (lf 14966579351) (lf 5839151123) (lf 1693419988264353848) (lf 12214460470)) (node (lf 10920724719606218145828) (lf 761941) (lf 3244303) (lf 15435874390))) (node (node (lf 9739988966106397196292) (lf 11585104751532957909034) (lf 16711983273) (lf 3514795)) (node (lf 1237015) (lf 1679555) (lf 974899) (lf 1695879)) (node (lf 15100813457) (lf 9003002018649834406036) (lf 208915397443676) (lf 15033172026)) (node (lf 15704899755) (lf 140202833862875) (lf 3277089) (lf 136355548954736))) (node (node (lf 385041) (lf 17114325175) (lf 893035) (lf 3244399)) (node (lf 84628054252200188107194376) (lf 14832771277) (lf 2023603) (lf 17046757502)) (node (lf 6778298373) (lf 66526426882073) (lf 9445881521099733975230) (lf 15436636262)) (node (lf 12819226795) (lf 9445746397716005191888) (lf 3408183) (lf 12819226795)))) (node (node (node (lf 1335443) (lf 3691405331) (lf 1603340847750594596) (lf 3244363)) (node (lf 5436088337) (lf 1728707) (lf 69826438291503) (lf 3539321)) (node (lf 1279072873855795220) (lf 12396644407632502292496) (lf 7986798679) (lf 13892911144)) (node (lf 127004935774371) (lf 14832853147) (lf 3350935) (lf 16644694136))) (node (node (lf 1105927) (lf 93696104730988573316399126) (lf 16711999717) (lf 3359063)) (node (lf 5704425491) (lf 12027736546106338197510) (lf 13577312605488510795824) (lf 10200743943)) (node (lf 2214846489) (lf 14698569875) (lf 1153058410315284696) (lf 123157516910646)) (node (lf 10920724719606218129416) (lf 121510666338508) (lf 3424531) (lf 125359358771296))) (node (node (lf 11342520453) (lf 34638576148527) (lf 1974441) (lf 3424613)) (node (lf 47832447000599) (lf 1925327) (lf 811091) (lf 1106006)) (node (lf 11208532131) (lf 48934106488855) (lf 25502253148) (lf 16643981370)) (node (lf 1351139265060618276) (lf 1843297) (lf 3227943) (lf 1351139265060618276))) (node (node (lf 647215) (lf 140200551833759) (lf 7584194637) (lf 3375473)) (node (lf 119307280490633) (lf 14832738445) (lf 1859795) (lf 13087473688)) (node (lf 15369314469) (lf 66526963769369) (lf 141304358969569) (lf 16644595832)) (node (lf 1450033) (lf 9445746397715736690848) (lf 3391803) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 1466515) (lf 15906676901) (lf 3178833)) (node (lf 7674638256168252833928) (lf 46734412128261) (lf 140203907735783) (lf 3391869)) (node (lf 4228128799) (lf 16175079633) (lf 16712130791) (lf 125355600674856)) (node (lf 100617059360931) (lf 6510321755) (lf 3514795) (lf 123159530176596))) (node (node (lf 581639) (lf 1107989974220161190) (lf 1974503) (lf 3359067)) (node (lf 10268876947) (lf 1777801) (lf 16175194289) (lf 12214255623)) (node (lf 53328528744465) (lf 12544200349672429731908) (lf 1007707) (lf 136351656640566)) (node (lf 11879653543) (lf 53332690034719) (lf 3326231) (lf 139653010145376))) (node (node (lf 11342651529) (lf 69823216705567) (lf 109412288176133265261609002) (lf 3359079)) (node (lf 100615985488019) (lf 1053962173398220994) (lf 2023669) (lf 15301927012)) (node (lf 8338730055520019054755) (lf 103367511432038939215052822) (lf 14093884496544902529086) (lf 14228676692)) (node (lf 7449485359) (lf 12986944728738600517712) (lf 3522857) (lf 7449485359))) (node (node (lf 1433745) (lf 12819243169) (lf 893005) (lf 3482023)) (node (lf 972865490711134344) (lf 663631) (lf 2040053) (lf 10201251864)) (node (lf 30239321546787) (lf 16711885013) (lf 17249018097) (lf 14228774996)) (node (lf 3288670225) (lf 7181475939) (lf 3350935) (lf 3288670225))))) (node (node (node (node (lf 9518817198302440767492) (lf 16174686383) (lf 15772459235) (lf 3293509)) (node (lf 1695919) (lf 140750240481440) (lf 131957302001868) (lf 3252619)) (node (lf 50029859659795) (lf 1695943) (lf 8523817079) (lf 136349643374616)) (node (lf 56628540137507) (lf 136904298930329) (lf 3187075) (lf 15301640271))) (node (node (lf 4630814725) (lf 1499191) (lf 56631493189671) (lf 3277139)) (node (lf 10134659219) (lf 15369609413) (lf 8855513644349823500462) (lf 3539325)) (node (lf 10805829783) (lf 6107603027) (lf 2039929) (lf 12214288438)) (node (lf 8486322024707295297670) (lf 6510321749) (lf 3326217) (lf 139652204838996))) (node (node (lf 1122313) (lf 66524279136297) (lf 1974501) (lf 3408225)) (node (lf 14295441557) (lf 876623) (lf 1007735) (lf 1597575)) (node (lf 10805780625) (lf 121510330785941) (lf 8255135803) (lf 1695802)) (node (lf 7181131819) (lf 69825364418591) (lf 3391773) (lf 131956831289446))) (node (node (lf 630797) (lf 11732696719070564040734) (lf 1941613) (lf 3539303)) (node (lf 48929945346057) (lf 5436448781) (lf 2056439) (lf 16643981319)) (node (lf 2751766533) (lf 48934106603545) (lf 140203773386943) (lf 15301640259)) (node (lf 11879702699) (lf 123710025212065) (lf 3457325) (lf 11879702699)))) (node (node (node (lf 1597573) (lf 1080961229026295952) (lf 15772442787) (lf 3342663)) (node (lf 3288473609) (lf 811075) (lf 69826572574823) (lf 3449251)) (node (lf 6241394715) (lf 62128917192781) (lf 8523800679) (lf 11274838056)) (node (lf 88859811120685952352403462) (lf 104576584825608357357961242) (lf 3260675) (lf 16107044943))) (node (node (lf 11074183301) (lf 93696104730989123407855638) (lf 13208400242012120989734) (lf 3473749)) (node (lf 1220629) (lf 125908377182341) (lf 62129722499121) (lf 3441023)) (node (lf 14966841503) (lf 102157552558725185994768402) (lf 1693419988264353848) (lf 13893025846)) (node (lf 10920688686960707141640) (lf 761933) (lf 3260687) (lf 16107044950))) (node (node (lf 84122371432581) (lf 11585104751532957909018) (lf 1876137) (lf 3309923)) (node (lf 30238247673875) (lf 1794253) (lf 1007715) (lf 14227767303)) (node (lf 1008894837821472912) (lf 9002984002601856041108) (lf 25502367852) (lf 15301640250)) (node (lf 3288686629) (lf 140202833862815) (lf 3359011) (lf 139654083887216))) (node (node (lf 647185) (lf 17114325167) (lf 7584194661) (lf 3285391)) (node (lf 84122774184073) (lf 14832738501) (lf 2056419) (lf 92369177608216)) (node (lf 11342749859) (lf 66526963769429) (lf 9445881521099197104318) (lf 16107044931)) (node (lf 12819226791) (lf 8302034753247350751392) (lf 3424567) (lf 12819226791)))) (node (node (node (lf 1597587) (lf 3959840803) (lf 1603336999258325028) (lf 3293515)) (node (lf 5436219409) (lf 1859779) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 1279072873855795212) (lf 12396716465226540220432) (lf 7986798647) (lf 116559507521576)) (node (lf 100617059377319) (lf 9224371956933029675162) (lf 3416479) (lf 17046683727))) (node (node (lf 73735) (lf 105015642742935) (lf 1892581) (lf 3408215)) (node (lf 1677893637) (lf 1035941177349128326) (lf 1657386792661942320) (lf 10201653272)) (node (lf 2214797329) (lf 981901281160872082) (lf 2056315) (lf 125356540198966)) (node (lf 92919941079177) (lf 1826911) (lf 3522835) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 34638576148511) (lf 2039977) (lf 3457381)) (node (lf 84023517438318590189256710) (lf 1794243) (lf 811059) (lf 15033171975)) (node (lf 11476967587) (lf 103367511432038939215151174) (lf 2089087) (lf 17046683706)) (node (lf 1351139264657915916) (lf 53332690051153) (lf 3309863) (lf 1351139264657915916))) (node (node (lf 9961593105864873607174) (lf 1564849) (lf 925805) (lf 3408241)) (node (lf 720660063086346376) (lf 15906480269) (lf 1728691) (lf 10201194520)) (node (lf 15369281669) (lf 15101272277) (lf 17249067257) (lf 17046683715)) (node (lf 3288719401) (lf 9445746396616225063072) (lf 3440955) (lf 3288719401)))) (node (node (node (lf 2483101701) (lf 12282388643) (lf 15369543845) (lf 3244369)) (node (lf 1204243) (lf 55531042021381) (lf 140203907735727) (lf 3416479)) (node (lf 6375612447) (lf 15101206673) (lf 16712130743) (lf 126455112319016)) (node (lf 127005875298467) (lf 6241869909) (lf 3547567) (lf 125358553464916))) (node (node (lf 1122439) (lf 1107989974220161174) (lf 16175128745) (lf 3211615)) (node (lf 117108257235091) (lf 972891882010476680) (lf 132507191877809) (lf 12214919222)) (node (lf 10625756950164884619280) (lf 12544200349672429731860) (lf 1007675) (lf 139650191573046)) (node (lf 792726454291169416) (lf 69825498701911) (lf 3375385) (lf 126459138850916))) (node (node (lf 6198790635083801870468) (lf 69823216672815) (lf 16040960235) (lf 3408231)) (node (lf 711652314142883974) (lf 1679437) (lf 2056437) (lf 15435874311)) (node (lf 1351717) (lf 103367511432038389123694614) (lf 14093884496544902398014) (lf 704579)) (node (lf 7449468971) (lf 12986944728738600517664) (lf 3195179) (lf 7449468971))) (node (node (lf 1302663) (lf 17248542897) (lf 132507057873125) (lf 3539313)) (node (lf 972865490711117960) (lf 647239) (lf 16443547861) (lf 123155503644696)) (node (lf 30239724216359) (lf 14564368537) (lf 17249018081) (lf 704591)) (node (lf 7583703081) (lf 6778806307) (lf 3547567) (lf 7583703081))))) (node (node (node (node (lf 1106053) (lf 11879653521) (lf 15369789603) (lf 3342661)) (node (lf 927837191354318982) (lf 565315) (lf 1957999) (lf 3375481)) (node (lf 10604470418) (lf 1827023) (lf 8121147495) (lf 139648178307096)) (node (lf 56628540203047) (lf 16711884953) (lf 3195139) (lf 15302516836))) (node (node (lf 10000343173) (lf 34638441930791) (lf 13208400242012121219142) (lf 3375445)) (node (lf 10403094675) (lf 15369674949) (lf 1974385) (lf 3359103)) (node (lf 14966595743) (lf 5704933395) (lf 206716307161176) (lf 12214362166)) (node (lf 1384489) (lf 794717) (lf 3162383) (lf 15033172054))) (node (node (lf 22541666164741) (lf 66524279136281) (lf 16175112361) (lf 3440993)) (node (lf 14295408773) (lf 12175328519692063703106) (lf 974947) (lf 1695751)) (node (lf 123705863905425) (lf 9003002018649834406084) (lf 17114816747) (lf 14227767354)) (node (lf 10994736881380318601250) (lf 105784551419033653416149022) (lf 3522845) (lf 136354877866086))) (node (node (lf 9664831620) (lf 12819292335) (lf 62129722712165) (lf 3359083)) (node (lf 84628054252200188107210772) (lf 5167947789) (lf 2023651) (lf 16644104312)) (node (lf 6778331173) (lf 66526963769431) (lf 9445881521099734106334) (lf 15302418532)) (node (lf 11879702695) (lf 123710025179297) (lf 3522861) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 1876069) (lf 3162443)) (node (lf 5435957257) (lf 1614019) (lf 62129856897071) (lf 3473785)) (node (lf 1812111373) (lf 62127843418129) (lf 8523800663) (lf 13087604776)) (node (lf 96218610196643) (lf 14967087323) (lf 3293443) (lf 16107823216))) (node (node (lf 13221666949) (lf 93696104703966975552176150) (lf 9076870067985174806694) (lf 3490133)) (node (lf 1677893651) (lf 1630279) (lf 1657386792662171728) (lf 3473791)) (node (lf 8191210140627843104918) (lf 14698586323) (lf 206716306915384) (lf 116560447045686)) (node (lf 10920724715757726105608) (lf 123709890978005) (lf 3293455) (lf 16643981398))) (node (node (lf 92918464454789) (lf 11585104749883086422042) (lf 2040049) (lf 3375461)) (node (lf 47830433718291) (lf 1925325) (lf 1007699) (lf 14228185172)) (node (lf 1335331) (lf 9003002017000365523092) (lf 25502367836) (lf 15435874362)) (node (lf 7315267627) (lf 1008928926708908190) (lf 3457315) (lf 139654620758136))) (node (node (lf 385055) (lf 17114325151) (lf 62129722662989) (lf 3309935)) (node (lf 88520954929289) (lf 15906480325) (lf 2056403) (lf 100065759117336)) (node (lf 15369281699) (lf 53332287332377) (lf 9445881518900173848766) (lf 16107724912)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 3473719) (lf 16040452263)))) (node (node (node (lf 1597603) (lf 1499315) (lf 13134568224772871192612) (lf 3342667)) (node (lf 10805715081) (lf 1613893) (lf 110621361578709332567638062) (lf 3219847)) (node (lf 1279072873855746060) (lf 15101206733) (lf 7986667575) (lf 11274993704)) (node (lf 127005338443943) (lf 1810525) (lf 3449251) (lf 17047347326))) (node (node (lf 188423) (lf 135802505322663) (lf 15504023721) (lf 3424599)) (node (lf 5704458261) (lf 1613961) (lf 1657386792527724592) (lf 11274616839)) (node (lf 6509830169) (lf 1744981) (lf 1040507) (lf 126456051843126)) (node (lf 11342766245) (lf 53332690034775) (lf 3227927) (lf 131956428636256))) (node (node (lf 10268844169) (lf 69823216705591) (lf 7449976939) (lf 3506533)) (node (lf 100615582834835) (lf 1925315) (lf 679987) (lf 15033491552)) (node (lf 12013838499) (lf 103367511432038939215151126) (lf 69826438225983) (lf 1695939)) (node (lf 1351139265060569100) (lf 53332690018385) (lf 3408169) (lf 1351139265060569100))) (node (node (lf 1187975) (lf 1564833) (lf 893029) (lf 3441009)) (node (lf 972865490711134356) (lf 8707854109071898083468) (lf 9224480056518695862450) (lf 13892780056)) (node (lf 1026913085091496068) (lf 136904298930389) (lf 17249067249) (lf 17047249022)) (node (lf 7583703087) (lf 1859683) (lf 3277119) (lf 7583703087)))) (node (node (node (lf 4630585349) (lf 12282388627) (lf 9003074083391570215076) (lf 3293521)) (node (lf 1543675923) (lf 11953868503918561476612) (lf 140203773485287) (lf 3441021)) (node (lf 6375596059) (lf 132506252353681) (lf 17114783975) (lf 131952670539816)) (node (lf 127005875364007) (lf 761947) (lf 3383707) (lf 126458065109076))) (node (node (lf 1237127) (lf 1107986125593821334) (lf 2040039) (lf 3244383)) (node (lf 14295408787) (lf 647245) (lf 16175177905) (lf 475143)) (node (lf 10805829785) (lf 12544182333624451366932) (lf 8523833451) (lf 548922)) (node (lf 3959808043) (lf 53332690001951) (lf 3408153) (lf 131956697071716))) (node (node (lf 139277) (lf 69823216672799) (lf 15906726059) (lf 3424615)) (node (lf 819742003801809030) (lf 5436448837) (lf 2007267) (lf 15436144742)) (node (lf 2751766563) (lf 1777753) (lf 14093884496544365527102) (lf 1597526)) (node (lf 4228243495) (lf 12986944728738332016672) (lf 3244331) (lf 4228243495))) (node (node (lf 1433735) (lf 1450145) (lf 131957302051044) (lf 3359091)) (node (lf 3959676955) (lf 778319) (lf 2007269) (lf 125354526933016)) (node (lf 56628003282983) (lf 136903762026649) (lf 17248952545) (lf 1695830)) (node (lf 7583703057) (lf 7181492323) (lf 3178821) (lf 7583703057))))) (node (node (node (node (lf 1204357) (lf 16174686377) (lf 15772475619) (lf 3211591)) (node (lf 1187857) (lf 581699) (lf 62129856929895) (lf 3408249)) (node (lf 14631026843) (lf 1958095) (lf 8121147479) (lf 100066832859176)) (node (lf 88858040197222780681601030) (lf 6376104027) (lf 3227907) (lf 15435874383))) (node (node (lf 11074084997) (lf 93694038668630720082395158) (lf 13208400242012121219110) (lf 3391829)) (node (lf 14161207443) (lf 14295801989) (lf 62129856946225) (lf 3383707)) (node (lf 12819095703) (lf 6107619411) (lf 206716307161144) (lf 13087719478)) (node (lf 26940786663461) (lf 6241820749) (lf 3211535) (lf 15301640278))) (node (node (lf 22541666230281) (lf 66524279021593) (lf 2040037) (lf 3490145)) (node (lf 954846693886673028) (lf 1695949) (lf 974931) (lf 1105999)) (node (lf 15100813465) (lf 8117540287063797563540) (lf 17114816731) (lf 704570)) (node (lf 129204361715875) (lf 105785658228184424664121374) (lf 3178785) (lf 139653412798566))) (node (node (lf 13691363460) (lf 12819292319) (lf 7315742821) (lf 3211631)) (node (lf 84628054252200188107210760) (lf 100344827939109294114897932) (lf 2023635) (lf 17046683655)) (node (lf 55528088969221) (lf 53332287348761) (lf 9445881521099734106302) (lf 15435874371)) (node (lf 16040468655) (lf 123710025113761) (lf 3359031) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 3691405347) (lf 1603340847750594628) (lf 3195211)) (node (lf 3288604689) (lf 1630403) (lf 69826572574767) (lf 3506553)) (node (lf 6241345557) (lf 62128917192721) (lf 8523800631) (lf 11274936360)) (node (lf 100616656707747) (lf 16846135515) (lf 3326211) (lf 16643981391))) (node (node (lf 13221798021) (lf 93696104730989123407757334) (lf 16175128805) (lf 3539285)) (node (lf 46730922074131) (lf 12027664488512300269574) (lf 1657386792662171696) (lf 3506559)) (node (lf 1318945) (lf 14295916691) (lf 16712114393) (lf 12214517814)) (node (lf 10920724719606218145800) (lf 123709890928845) (lf 3326223) (lf 17046683734))) (node (node (lf 10268778629) (lf 1564735) (lf 16712081577) (lf 3391845)) (node (lf 30238650343447) (lf 1794255) (lf 1007667) (lf 704519)) (node (lf 87650737709102135901454371) (lf 9003002018649834291348) (lf 208915397443676) (lf 16107044922)) (node (lf 7315218469) (lf 1144036915530023070) (lf 3211559) (lf 7315218469))) (node (node (lf 647199) (lf 140200551833775) (lf 7584194661) (lf 3342703)) (node (lf 119307817394327) (lf 15906611405) (lf 2056371) (lf 10201022488)) (node (lf 11342749829) (lf 66526426865689) (lf 9408965512754617893054) (lf 16643981379)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 3359035) (lf 16040583343)))) (node (node (node (lf 873787397950718084) (lf 1466531) (lf 1603340847750348836) (lf 3457357)) (node (lf 11879456905) (lf 55531042086981) (lf 110621361574202983892762670) (lf 3375485)) (node (lf 1302559) (lf 132506252353741) (lf 17114800375) (lf 123156577386536)) (node (lf 127005875314855) (lf 53332555817045) (lf 3482023) (lf 14227783764))) (node (node (lf 319495) (lf 855784546461073558) (lf 16712081639) (lf 3490135)) (node (lf 5704425477) (lf 1712265) (lf 16175194349) (lf 11275395112)) (node (lf 6509830161) (lf 48933972369477) (lf 1007723) (lf 131953610063926)) (node (lf 97318121824393) (lf 69825498701915) (lf 3277079) (lf 136354475212896))) (node (node (lf 11342585993) (lf 69823216705583) (lf 7449960491) (lf 3539301)) (node (lf 100615985504407) (lf 1925339) (lf 13651140118577370775602) (lf 15301640199)) (node (lf 15235063971) (lf 103367511405016791359471638) (lf 14093884496544902529118) (lf 14227767363)) (node (lf 4228259887) (lf 53332689952801) (lf 3457321) (lf 4228259887))) (node (node (lf 1302673) (lf 2105535) (lf 7315693645) (lf 3457393)) (node (lf 972861642219094152) (lf 1695823) (lf 16712114389) (lf 116558433779736)) (node (lf 1368103) (lf 123709622493337) (lf 17249067233) (lf 14227767375)) (node (lf 62125695688745) (lf 6913040483) (lf 3326271) (lf 62125695688745)))) (node (node (node (lf 4630618117) (lf 2007189) (lf 1892455) (lf 3342673)) (node (lf 5570207763) (lf 11953940561512599404548) (lf 140203773485231) (lf 3473789)) (node (lf 4228112407) (lf 1728595) (lf 17114783927) (lf 136350717116456)) (node (lf 8486285992611741450374) (lf 53332555767885) (lf 3211529) (lf 131955623329876))) (node (node (lf 1368199) (lf 1107989974220062870) (lf 1892521) (lf 3277151)) (node (lf 10268876933) (lf 745549) (lf 132507057660081) (lf 1105978)) (node (lf 123705863954585) (lf 12544200348022960848916) (lf 8523833435) (lf 1597498)) (node (lf 3959775267) (lf 69825498701855) (lf 3490073) (lf 136354743648356))) (node (node (lf 5167521805) (lf 11732412989545260630046) (lf 16846282987) (lf 3457383)) (node (lf 819742003734659206) (lf 6241787981) (lf 2007251) (lf 16107044871)) (node (lf 55528088969251) (lf 53332287348821) (lf 14093884494345342271550) (lf 15033172035)) (node (lf 7449468967) (lf 12986944727638820388896) (lf 3309867) (lf 7449468967))) (node (node (lf 1433759) (lf 2105521) (lf 131957302051020) (lf 3391859)) (node (lf 3959644179) (lf 909391) (lf 2007253) (lf 126454038577176)) (node (lf 56628540153895) (lf 16711950553) (lf 1157564758855909600) (lf 15033172047)) (node (lf 62125695639569) (lf 6913024035) (lf 3195205) (lf 62125695639569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5c3e7c2a50689 0x1e623e8c35d06ca 0x1f461ae87d10f9e 0x1f4e3cb83650f31) (w 0x1f561b283710df1 0xe661cc83b507b5 0x1f5e1aa84d50455 0x6160c2848d084d)) (q (w 0x1a643ecc69b0d0d 0x152c3eec5270fb7 0x1f8629d854a8fbf 0x12043f1c2d70761) (w 0x161c34186108fcb 0x189a3f3c003058a 0x19e432947e98d36 0xc2c485868fd7))) (q (q (w 0x161434a85a68b13 0x3f43f6c00300e6 0x454088806101fe 0x1c00881748fdf) (w 0x179e35385e68fe3 0x19343f9c6a70cb1 0x5940bf8411084e 0x1a123fac51307ee)) (q (w 0x13dc29847f78bce 0x1a6c34c47f986fa 0x16662cc862c8ff7 0xf6a3fec2950679) (w 0x16442d747ff874a 0x16be305859180e6 0x144c21384d30459 0x200e33e84d69003)))) (q (q (q (w 0x2122cec59d063e 0xea42a64805828a 0x2ec1978348900f 0x202e35386969013) (w 0x19f626b854d0cfa 0x18d2406c17f084d 0xd5435586358d16 0x17ae34585ea901f)) (q (w 0xeec1ed48118d56 0x20563f986849027 0x1aaa40bc68b0d11 0x1a9240cc65d0d16) (w 0x1a2c32e46a58d4e 0x206e35286708cbb 0x190a40ec7fb0ce5 0xf6c321c6990d36))) (q (q (w 0x208620d834a903f 0x183a323c6490c8d 0xb142d388238d2a 0x1234243882580e6) (w 0x20a612a855a904f 0x14c2415c6a70ce1 0xe143d6482d8a36 0x20c60a38716905f)) (q (w 0x1cfe39f86bf002d 0x2a2328c68b0ca1 0x1de40424833865e 0xdec3d048358d9a) (w 0x1d6400b4837870a 0x20e63f486868eb3 0x20ca2edc6950bb5 0xc8419e483b817a))))) (q (q (q (q (w 0x1654322433d86c2 0xcb41a4459587be 0x20f634d864e8c8b 0x804042483f8ce6) (w 0x193e3ec864e9083 0x178e34f86790bc5 0x8da2e2c59b0b89 0x1924350484384ca)) (q (w 0x63c10d8236908b 0x8fe274823e908f 0x64c421c84304ca 0x9a428f85669093) (w 0x51c1c180f89097 0x213e33c869e909b 0x178e0ea85e30a95 0xd2a428c53b0a99))) (q (q (w 0x11d42a54853865e 0x149242bc53510ab 0x164e2c988598d0e 0x194c29385970d19) (w 0x217628386f890b7 0x217e28f82710475 0x2122e1c69b0b85 0x20ac32c48618326)) (q (w 0x9ac13680848cb3 0x218e35286969057 0xeec2ad48658ab6 0x21a628f823a90cf) (w 0xb12435c1710441 0x122c256460f8c1e 0x143c12a822a90db 0x18a6345862890df)))) (q (q (q (w 0x133c2ad48718d3a 0x150412448738992 0x157c261855c90eb 0x157e19083548abb) (w 0xaca43bc5350a95 0xc3c25a4879887e 0x21f61fb841090f7 0x21fe24583bb0ab9)) (q (w 0x160e2c1860d0589 0x212306c5030a4d 0xd2a440c2090406 0x179c34b48838182) (w 0x202e40585ee910b 0x14a2443c0d70109 0x1f6c2a548898a06 0x223623585251117))) (q (q (w 0x17d62d5866b0be9 0x223e0a182050505 0x6a2318c6a70c61 0x132c2a5489182fe) (w 0xd843d448938822 0x152a44ac5210f3a 0x14ec12a850f10ca 0x144c0bf822890cb)) (q (w 0x201609f8804912f 0x22662a784cb0821 0x16fe34786490b7d 0x226e0bd82510451) (w 0x8e244ec1630361 0x3b40dd489f831e 0x22861c1853081db 0x1752451c3f7081d)))))) (q (q (q (q (q (w 0x184416248a5907a 0x229e284873a8c23 0xc8429588390675 0x65c11c48398a0e) (w 0x22ae3fb852a9153 0xa0a2cbc5970bad 0x169c03945d7849e 0x166e2cd85c08b4f)) (q (w 0x194a2e0c46b0a95 0x213e2a48653909e 0x1f02456c13507bd 0x145411548af88d6) (w 0x207425a48b181a2 0x1f2a45ac54b1167 0x113e2278449115e 0x153c457c8710675))) (q (q (w 0x33c06587ec916f 0x161c05680029173 0x133419d45878d06 0x22f61d0833a9177) (w 0x153c45fc6530821 0x230e26784d31183 0xd1e1a384df069d 0xd2a1a7c5950d11)) (q (w 0x165627f822109e6 0x231645e88710a99 0x8ec0d984d90441 0x1f6429441b3846e) (w 0x139c1a248c78d32 0x224445284109193 0x1854162489187ee 0x22961d2854c8c2b)))) (q (q (q (w 0x102427a48cb8a76 0x1a0c2d048cd8a3a 0x1a2434586748b43 0x23462838524919f) (w 0xa300c6830c01 0x156a2c0c6930b02 0x1afc04248d38a6a 0x235e463854c91ab)) (q (w 0x1ef246cc5350a06 0xd5a46dc47508e6 0x133419c48dd8642 0x1a6c34e86270a9a) (w 0x189e34486870d16 0x18b631688450aa1 0x1a2620884c50a49 0x15aa3f1c2cd0fc5))) (q (q (w 0x2622b5c56d09c6 0x9c4042456d80a6 0x65c251427184de 0xc1c277845f0472) (w 0x117e28f856b0ad2 0x225a420c2051081 0x1c443c4856b049e 0x211618383050e56)) (q (w 0x237e13382650109 0x8ec11c80d710c1 0x164e2c9869890c3 0x1d3a470c3210675) (w 0xeec3a348e38a76 0x1cba472c7490ea6 0x1e92473c5070a12 0x229a474c36b06c2))))) (q (q (q (q (w 0x19ac2d548a78a06 0x17d62fa80728b57 0x32407a426184c2 0xb1c16783b091d7) (w 0x23be29a854c91db 0xfc2478c7db0a99 0x171a479c3050602 0x171e03985a50d26)) (q (w 0x209247ac4630981 0x153a1e1c3c30782 0x141429248f78fb6 0x23ee02c80fa91f3) (w 0x153246ac74311a9 0xe342b448fd915e 0xdbc37c48ff871e 0xa4033490186c2))) (q (q (w 0x14c2b680fb05e2 0x241635286849207 0x562401c6a71005 0x1f6447c4907880a) (w 0x1a9c2f746998d32 0xfae1f587808bdf 0xa026c04d0375 0x208c31d45858b0a)) (q (w 0x136420e47d9858a 0x17d412f482389ca 0x155c257812103fe 0x7de2ac84af03ee) (w 0xd5212fc5ab00e5 0x15322d5c32101a2 0xfdc21345f59176 0xa0a485c48b1213)))) (q (q (q (w 0xfaa486c2690aea 0xaca1f5c3050602 0xc141e642b3851e 0xf3e18283ce879b) (w 0x1f4a199c2910665 0xfc0d147d391d2 0x128e18384a28347 0x6820cfc03f033d)) (q (w 0xf406e41a1807e 0x37e01e80de81bb 0x16a06dc03d01b5 0xd4069405b8076) (w 0xc4617c831081a7 0xac2157c039055d 0xcc02442b18072 0xa76142829c8093))) (q (q (w 0xf121e3c2fd078d 0xbfc24b43c585fa 0x124e17f8492892f 0xc4a14fc285053d) (w 0xbfc24a431385f2 0x10061458400892b 0x622195c2890655 0xdc0c34189806e)) (q (w 0x62e01b818a830f 0x21e2437c20d10dd 0x144c0c2428f851e 0x21e61b288d0830b) (w 0x1f422d5c3630b55 0xd8441c47d191d2 0x22e601a88b89073 0xa2c7c58f0005))))))) (q (q (q (q (q (q (w 0x1634001458b8b16 0x16362d480728007 0x1ca2d2c5a500e5 0x16c405040738b5a) (w 0x2862d980a08b53 0x53a2d6c5cd029d 0x184c162414f8b96 0xb9e30b82e6858b)) (q (w 0xcaa2d8c6230655 0x18e41c5432b8c42 0x100632584008717 0x135a22cc66508b1) (w 0x1a0426b45b38cfe 0x53e353814e89af 0x11621c5c6a70715 0x19e432f44598d4e))) (q (q (w 0x173633c86768b97 0xb9a2d6c6790b59 0x192431b42e78cf2 0x17c634d85f08c27) (w 0x16a22d9c69b0b65 0x1a2c26b45a98d16 0x17962fd85e489af 0x2822ecc5fb0bb1)) (q (w 0x1a4c2d240a18bf6 0x17ee34a85fe8b4b 0x183a2c2c6950b09 0x1a0c30445ff8d2a) (w 0x16d634185b48c13 0xcaa2e8c6830ba1 0x19ac2c5432b8d06 0x183e320861c8b17)))) (q (q (q (w 0xa301c6410c05 0x190403940038c82 0xb1632082c480e7 0x16e22d1c5f90b45) (w 0x17e42f045b98bf2 0x17de2fc85f68bc3 0x5a2c7c5f90b1d 0xa3400b42938526)) (q (w 0xb261648016851b 0x5a148c291002d 0xb4c00b42d585aa 0x17e63aa801685a7) (w 0x5a30bc70d002d 0x1d9400b461d8eea 0x188e3b480168c43 0x5a31bc75d002d))) (q (q (w 0x1dc400b46398e4e 0x192637880168c83 0x5a325c761002d 0x4c16c40178eda) (w 0x2e00582d88027 0xb6200ac01505b1 0xa1c15742d98d86 0xac614382b0855f)) (q (w 0xac2157c2fb055d 0x1b242fc42b185f6 0xace18182b28bf3 0xa3a16cc6c905b1) (w 0x1adc30b428f8606 0x1876374861c8c2f 0x188a310c6d90c41 0x1b4431b46238dba))))) (q (q (q (q (w 0x197e36687588c6f 0x190231cc6bb0c71 0x1acc32446418dca 0x192e36a864a8c93) (w 0x16aa00bc6e1002d 0x4c32f45ab8a2a 0x136c276834a8ccb 0xeac29b86108cd7)) (q (w 0x19de2a8854b073a 0x1f3a33cc4fb0839 0xd943be467f89f6 0x1e941b486fa8d03) (w 0xda431b46838faa 0x1a043c0468b8c92 0x136c27683488d03 0x1a5628782288d27))) (q (q (w 0x12d234dc0770415 0x6f43f646a783f6 0x5400986408d87 0x199600a86648d93) (w 0x1b3600a80130e7d 0xcea378c30b1049 0x1740ea470d864a 0x11c45c472783f2)) (q (w 0x1d5612080e901ca 0x1d661db83bf1049 0x1b32364c00b0d91 0x122c2ac46cd8016) (w 0x1434433475d8a16 0x79e0f384a28ec3 0x1d823b2c5410eb9 0x7ac0cf47698a82)))) (q (q (q (w 0xdb405a88bc8edb 0x1dd641f84ae8ee3 0x5400580130c71 0x28c06d47cf8e56) (w 0x219e0b28410907f 0x160e18985830c31 0x23a628b851b0e75 0x1e22487c3210ee1)) (q (w 0x243c3d44911885a 0xecc1aa490f8f66 0x199600586649227 0x156a48ac81b095d) (w 0xe5c19d491784b2 0xfe420849198646 0x142c2ab446588ca 0x4c30b491b8916))) (q (q (w 0x2476388800b002a 0x119420b82970bfd 0x24862478558923f 0x245a491c54104ae) (w 0x200a48bc541077e 0x155a492c2890516 0x156a493c2ff05fa 0xe2a08cc1190236)) (q (w 0x46e1918397076e 0x1612494c1f10351 0x7ec0d7492b82c6 0xbe417e83dc925b) (w 0xbe417f84b287bb 0xd401980e6925f 0x24ce1cb83da9263 0x2496492820d0e49)))))) (q (q (q (q (q (w 0x6e0d4801b035d 0x169a0afc15f0821 0x8ea49ac25d04b6 0x157a49bc3550192) (w 0x4c00b49398a0e 0x24ee3c680150016 0x24f6023813301d1 0x1182332c7790cc9)) (q (w 0x9a411d4461890a 0x8e249fc51f042a 0x147c4a0c21504d2 0x247c23685fe9287) (w 0x94c115446d88ca 0x2516202841c923f 0x6a24a3c7e90ee1 0x22724a4c15d02f2))) (q (q (w 0x25242c4889d808a 0x252e24384249293 0x1e0c3b186d71049 0x1ff605587fc929b) (w 0xce20afc3fb02bd 0x18e2144c289050a 0x11cc2a546398432 0x21a61348868929f)) (q (w 0x20924a8c4890ab1 0x3a24a9c6d30ebe 0x9542ac4955811e 0x24d4490882492af) (w 0xfec2c449218bfe 0x33c48f49598c22 0x83444d491f841a 0x201e29d88069137)))) (q (q (q (w 0x7660ef81d90351 0x1e5a0efc7fb100d 0x199c249495b86d2 0x25761fc88668927) (w 0xce24a9c77f12a5 0x14a24afc69d0c52 0x141c3d7488b9116 0x258e080811a92c3)) (q (w 0x259612982510b19 0x95444b88110ec9 0x69c2134811841a 0x69e245850b095e) (w 0x12bc187830b104d 0x4c40884827896a 0xd8c470496781fa 0x86410b864092d3))) (q (q (w 0x25b610a822092d7 0x25be23981fb1169 0x25c620784d10671 0x12b24b9c47510cd) (w 0x155a4bac54b103a 0x152a4bbc50d0776 0x11d44bcc7eb0d3e 0x2074257497b92e6)) (q (w 0x10424bec877103b 0x12b20d3c5cd034e 0x8ba40dc5571036 0x25fe06883691156) (w 0x83e10782110b09 0x5940fd846f1121 0x260e10a823c9303 0x221a4aec46712b9))))) (q (q (q (q (w 0x237c11c823b033a 0x26162678558910f 0x3a602280b301d1 0x19ae33582eb0d25) (w 0x33c2d7c5af055d 0x10a4072893d01a2 0x18bc3f9859b030a 0x18be0bf85130c4a)) (q (w 0x16ba4c3c4f90a61 0x16be213842502fa 0x262615786090c21 0x262e28d837f130d) (w 0xaba4c6c2150471 0x201a4c7c5850c0e 0x22be05a83a9115e 0x162c08f85b701a5))) (q (q (w 0x1a722dbc22d0452 0x14ec391499189ae 0xaae155828c9327 0xd2a4cac2a50695) (w 0x2666152899786f2 0x165410c82170555 0x24544bb42ab8442 0x267609a80e49337)) (q (w 0x25da4cfc3750a61 0x196421249a1899a 0x268e23784ae8cb3 0x220a378c30f0de1) (w 0x14fc2ab4883854e 0x101e20384f4934b 0x37a4d3c32106a5 0x15724d4c0fb0146)))) (q (q (q (w 0x8f412780c9101e 0x15407c455d8472 0x14bc11d88df0286 0x69a297c51b09c2) (w 0x1aa4356883d0b96 0x239424585350aae 0x11ac2bd85730ea6 0x1c243a5882d07ee)) (q (w 0x14442298447070a 0x1d0c35f87470a5e 0x122c29a81f6834f 0xd7c489856883ef) (w 0x14c43a284db0642 0x1d4c13485730ff2 0x18c4352867503ee 0x3244b9864d0ca2))) (q (q (w 0xe1435e8741034e 0x11ac1fb84530e12 0x88c28884470e96 0xa5420741a78a36) (w 0x14be061859483ef 0x10442e5c6530aa1 0x1ab627c896d02b6 0x132c35fc8f70a49)) (q (w 0xd9c3a3480f898a 0x1d1a47bc57b0e92 0x69e21e874d034e 0x15e43a788f70dde) (w 0x1d2247bc57b0e92 0x69e2bc874f034e 0x190e2a4864307b1 0xd120d3c57b034d)))))))) (q (q (q (q (q (q (q (w 0x4d43ff4913872a 0x1a844d5c6470fff 0x1bbc47b84730a96 0x1d242bc874f034e) (w 0x1d4c29a857b11ca 0x207c2a641a78ae6 0xc841d088c4903f 0x123c2448824918b)) (q (w 0x23de226874e91cb 0x1fe2459c8b30aa1 0xe1429849ad8a36 0x26be28d84f9034e) (w 0x22da4d8c4cb081d 0x26ce19080b50752 0x25a431587eb12e5 0xe841fb86ad0156))) (q (q (w 0x1d143a5874d0e8e 0xde4223843d0e92 0x26bc377847306fe 0x14c43a784530e12) (w 0x11340d3851b09f2 0xef41da8824834f 0x145c2b987f8876b 0x1ab629c854c8c57)) (q (w 0x22824d7c4e70695 0x26d627c85170ae2 0x109c32d87fb0a95 0x11ac0bf848b07ee) (w 0x10f43a7874b0e9a 0x14d4287844d088e 0x114c38481a70e46 0x145c2b98986936f)))) (q (q (q (w 0xe144db87531373 0x24542ac49b78dde 0x26dc1208980922b 0x111c3a581a70e46) (w 0x5e43f641a791ee 0x10f43a647ed82f6 0xea44b441a7834e 0x26de23a874a91ef)) (q (w 0x69e0d384530e11 0x152a4cfc4f7133d 0x25f24ddc53708d2 0x193c29549bd8916) (w 0x5fc2698426937f 0x141429349c1912e 0x22c04684b49387 0x27162e8858c8117))) (q (q (w 0xf6c04981210b19 0x3da4e3c1d707be 0x3e24e4c0fb0246 0x9ac2b349cb81ae) (w 0x193c20849cd8942 0x273e3ed88768c9f 0x16062c085fd0539 0x1ab22fec521110d)) (q (w 0x14744e646ad873a 0x273645f8856910f 0x25624e8c3710a51 0x193c295495987f2) (w 0x15224e9c4c909a6 0x2941c948bb9176 0x7ac0ac40a58662 0x8fc11b41e983d2))))) (q (q (q (q (w 0x8de29a88a483d7 0x3e211fc3a5103d 0x8f2198c0f5004a 0x155a40fc21b0336) (w 0x1a94245886d07aa 0xf5634f85cd0d2e 0x116637884a908b1 0x2422452c0d90475)) (q (w 0x206629a89771032 0x8c24eac46b10ed 0xd524ebc20d04aa 0x197430986ab1342) (w 0xeec24589090cc2 0x1a5c3f989089343 0x4942b449d98916 0x496042882b0506))) (q (q (w 0x276e18383050ac9 0x229646f88a50109 0x15244ecc50b13b1 0x229610e88a493bb) (w 0x1ed24efc5790f3d 0x142c48549e18af2 0x11ac29a89dc9217 0x152425583d893bb)) (q (w 0x1aa435787fb0c8e 0x12a425386428d5f 0x14d41dd86af12ee 0x169c1df855a894f) (w 0x21f2254c50f126a 0x126c2b3464388d6 0x251c31946af84d6 0x16ae19083bb0b56)))) (q (q (q (w 0xea44a3c475116d 0x215a4f1c321016a 0x279632186510d3a 0xd241a280bd0519) (w 0x27a62bc87aa93cf 0x21fa4f5c5790f85 0x324355823b049e 0x143448489a10cba)) (q (w 0x5dc2ae487f8916 0x14441dd887f0916 0xea447e455d8642 0x18b419d487f816a) (w 0x25f2316c0b50752 0x9543b449ed88d6 0x27c6190887e93df 0x18724f9c48b13d9))) (q (q (w 0x266a4fac16b02de 0x65c11e499b8916 0x2216442854893ef 0x190a44fc21b113d) (w 0x8e24bcc46b12f2 0x8f24fcc19304de 0x103a4fdc03d007e 0xd2414a83950b96)) (q (w 0x5bc14849fd8696 0x13cc11049ff82d6 0x27f4500c32f13fe 0x281629d81a69407) (w 0x159c2b2812b0799 0x196632c84ac8acb 0x49e11e81270471 0x190a11ec8630ec9)))))) (q (q (q (q (q (w 0x20f43214a0782b6 0xeec1db89889413 0x136102804c9313 0x88222cc4ab08b1) (w 0x136427480bd1042 0x145c30e837509ce 0x2f40ba82208957 0x145c30e84d909d2)) (q (w 0x1f2c2378a029043 0x1ba426c80bd089a 0x1f041fb861d06ea 0x208428b85190f8e) (w 0xebc00a44ab8956 0x37c07c4821875a 0xd12501c07700a6 0x26043e54a0b83ee))) (q (q (w 0x1f1c4748241089a 0x1fd2506c5170a32 0x1f2c235848308c2 0xa84410844d02a6) (w 0x30c1a583490442 0x13a42728a0d0e0a 0x23a427184e709b2 0xdd428c87c70f2a)) (q (w 0x1c820a9c5170f82 0x145c0a9846188a6 0x8aa0a9c4ab088e 0x1d4c10687ef04a2) (w 0x179c2e1811500ba 0x1dcc07285bb0b7a 0x4d41d287930dce 0x12ac12084608957)))) (q (q (q (w 0x1c140a680d106ce 0x2ac05e80c30c3a 0xfdc427841488c3 0xa544cb4415940a) (w 0x1f1c27384d9082a 0x1f0220ac5170a32 0xe9427384151332 0x1ee4230822102b6)) (q (w 0x145c47487af02a6 0x54e26c84e90a02 0x11cc3e084410f95 0x54e28b815308ea) (w 0x105606883671339 0x1364017802b132d 0x882015c15309ce 0x54c26c84e9018a))) (q (q (w 0x5bc110402b8056 0x200c3264153817e 0x1d4c106853b12e6 0x1f1c474850107ee) (w 0xac3d183210a32 0x1f02015c5170f5e 0x145c0158461888e 0xae28b84530e42)) (q (w 0x252a255c0a301f1 0x163c3058615055e 0x1d422ddc323064a 0x10415945c3834e) (w 0x106020828e8567 0x1b32147c7910d91 0x15ec4f046c98e86 0x1b9e1b089388d9b))))) (q (q (q (q (w 0x228208dc53f0235 0x147c4fc475189f2 0x1abe2ba86ae8ee7 0x258a410c50f13ad) (w 0x13ec15545438a86 0x160614285808557 0x2292450c35f1189 0x13fc4f348a5801a)) (q (w 0x23a617e8988918b 0xf0a3acc2fd0eb1 0x14544bf43c385fa 0x252e28989c09273) (w 0x1f5a3f6c0370fd9 0xbf41da47d78a2a 0x1bc617c86f0876b 0x271a472c2ff11c9))) (q (q (w 0x276c09243dd87ba 0x258e28889a0824b 0x209a4a4c2411291 0xbe422c4827925e) (w 0x2486493892088b3 0x120a317c2410c5d 0xc4a166c47d059a 0xb742d286190916)) (q (w 0x2442c686090562 0xbfc01a83db07b2 0x1d840f0855f023e 0x18a419c86a10c8e) (w 0x14341dd83530d3a 0x25dc1af86310642 0x14d42a686970d4a 0x151c36442b18742)))) (q (q (q (w 0xa1c474447d8a8a 0x143612289388907 0x15721eac50b07a9 0x143c490455d86be) (w 0x23a602980f28abf 0x24861fb89bf10cd 0x13dc2bd83751059 0xfae47683ea925f)) (q (w 0x39a476c2470e0d 0x4e609c80e7808e 0x178a31cc2170c71 0x1afa49cc47502ca) (w 0x215a4bfc3a106d6 0x122c3ba49898fb6 0x104426285268eeb 0x1c324cbc651102e))) (q (q (w 0x95434a40af815e 0x1c36261854a8d2b 0x1d824ccc46b082d 0x273c306499d8a6a) (w 0x8bc26482269343 0x59c14d8998845f 0x1dd63ba887c8993 0x149a4ccc5f10bd1)) (q (w 0x83434a89bf8fee 0x271e28e89da9383 0x32e10880cb0459 0x1caa42dc85b10f9) (w 0x8b20cbc789032e 0x14240cb409d813a 0x9a42b541978a0a 0xb1c29d86c8939f))))))) (q (q (q (q (q (q (w 0x1f7a4ebc2cf05a2 0x51c47949e18486 0x14941ae868113cf 0x1a7412388170dea) (w 0x27e629a88770fbe 0x1a04506c9e70de9 0x1df2507c35d06d2 0x152c34e881710f2)) (q (w 0xb4416384809423 0xc1418389ce9427 0x21141068742942b 0x5dc21648458e56) (w 0x1df250bc22909d6 0x110c5094a198a0e 0x28644fc4a138f1a 0x90c3958a150f2a))) (q (q (w 0x15f4508878093f3 0x27e63c689d713f2 0x1e3423a84430f09 0xe9446c49f993f2) (w 0x1e042ba87951423 0x28443c04a1b8d02 0x286c50a87950d02 0x1e5250dc9f90f1a)) (q (w 0xe5446c4a1d942a 0x28541ae83ef0f2a 0x286c2be89e7028e 0x27e43c68301060a) (w 0xe5413e83ee9437 0x1e54180830511b2 0x13044fc857d142a 0xc0450983070afa)))) (q (q (q (w 0xda43be4a1f8f1a 0x23c6478852c9443 0xc141838575139d 0x14b44d5868e939f) (w 0x273c3ca83bb1442 0x287c3c0877d0f1a 0x27e450d86f51442 0x9543b4877c9357)) (q (w 0x142429386850d4a 0x276c1278a16939f 0x15d42b588450a3a 0xc1c10689cf0f2a) (w 0x179c0d28303060a 0x1cac28485270d0a 0xb3c16882c70d92 0x1e444d589f90f1a))) (q (q (w 0x1a561068694908b 0xc1c27584e30859 0x270436449cf8606 0x142416782d1058e) (w 0x286e342852c942f 0x271c3ca87dd10ed 0x11d40b288910f12 0x1cac28484430f0a)) (q (w 0x24424e3c1f10afa 0xc0c183817702fe 0x286a50fc4e309d6 0x23cc114835d0bce) (w 0x11f41278279041a 0x287c50b87950ad6 0xc141638307138e 0x9e62be872b0a12))))) (q (q (q (q (w 0x23ce1ae836f1419 0x1e042be82790981 0xc1c4fc89ab108a 0x1e44509878d0602) (w 0x9e4228871084f3 0x5fc11742798f1a 0x1e342268278908b 0x1bd41c189e684f3)) (q (w 0x1e142ae87888f1b 0xde4223843d0ef2 0x146c298821504f2 0x26ae3be8a1d09f2) (w 0x2062438c8710a91 0x1e24015848b02fe 0x111c21e85310f0a 0x1bd43be8515070a))) (q (q (w 0x9e44d5872b0482 0x9043c6481989f2 0xdfc298851b0e56 0x1e3640c878109f2) (w 0x157440cc4470f09 0x10f43be87790f12 0x1e0428d827906f2 0x13e441682151316)) (q (w 0x170a4c5ca150f2a 0x10f401587891022 0x148c13c83850a62 0x262c395878d09f2) (w 0x3441b389629023 0x1e243c2877d02fe 0x14c421e84470056 0x262c39584f904f2)))) (q (q (q (w 0x22124d5c8110dea 0x89c3c283a108d6 0x14cc50f8447041a 0x15ac4ed824f0e86) (w 0x3442d587950056 0x26ac1bc87790efa 0x1e3413c8305060e 0x204437a898b0e56)) (q (w 0x277440c42278f02 0xac1ca878902fe 0xdd44cf83e90a32 0x1cac13c8301060a) (w 0x25a22d5c2271316 0x4bc1ca83f70c5e 0xfc41f487890f0a 0xc141bf843d088e))) (q (q (w 0x9e436282f70602 0x1df41b1898b0e56 0x16ac3bc80b5044e 0x25f2113c8110dea) (w 0xbde24581fb08e6 0x89c2b9879504f2 0x89c21e8788844f 0x5440ab8910844f)) (q (w 0xc1c3c2817512f2 0x5d60ad82790606 0x8b22d5c39511dd 0x204083462f8fda) (w 0xb1c3644081859e 0x1de2362c2d1059e 0x1494419877d06c2 0x1cac40b80d50172)))))) (q (q (q (q (q (w 0x91c121869d0dea 0x14ec23987df0a96 0x20413c82190e86 0x20611387911432) (w 0x1b2623883ab0aa1 0x1df43c6c36111a1 0x89c3c884ff0ef2 0xf440a383ea8fdb)) (q (w 0xa541ae86810696 0x91c37a84170d12 0x1fb4110815b0ca2 0x11cc2a5869d102e) (w 0x1cac10a89d704f2 0x204611387910486 0x20660b9816d0bf1 0x1fb411088110f0a))) (q (q (w 0x1a7440b82150102 0x275c13c84730a96 0x89c3c882430e56 0x1a040a380fa8fdb) (w 0x5d4344802706ba 0x8840ad88190f0a 0x205c3f684df09ce 0x11cc2a5869d0ca2)) (q (w 0x1bd40408279034a 0x1cac10a89d7048e 0x5d611387910486 0x1a243c488950859) (w 0x56c0ab815110fa 0x2fc2fc8303060e 0x1a7440b86510102 0x1cac4eb846b0a92)))) (q (q (q (w 0x30c3bc83a90486 0x1e4412386f502ea 0x5620abc279044e 0x21f41fa87890336) (w 0x55c0e4816512f6 0x11ac2a4869d0ca2 0x8544eb82790106 0x2fc2fc82430e56)) (q (w 0x30c3bc83a90102 0x1e4412386f502ea 0x1df2041c2d1044e 0x1a7414a8629067a) (w 0x101423f854d083a 0x1294041878502da 0x17e405589d704f2 0x1de41d48081017e))) (q (q (w 0x91c37a81750186 0xb1c16882270f22 0x15ba040c175043e 0x28643ef408384d2) (w 0x9e4113879108e6 0x253a040c9d70102 0x14143ef41578a76 0x87e19088fc82eb)) (q (w 0x1542040c0810e21 0xb462398227874a 0xcf635483038ff6 0xfa226fc4530101) (w 0x25dc3c083730b56 0x1a1434386a50ff6 0x122c29a8301060a 0x283c3c8456f84f2))))) (q (q (q (q (w 0x15bc47c45ab89be 0x15be2d584df0f22 0x17e626f85250f21 0x1e1221ac4350101) (w 0x1a1c3fd843510ae 0x16ac2b787890bf2 0x1df426f87910a06 0x51c1f744358ef2)) (q (w 0x1df2180c301060a 0xdbc29a887f0642 0x137c3c884350dea 0xc041b587808adf) (w 0x1a7440b83b10a4a 0xb3c1638743100e 0x15bc19a84df0f22 0x137c3c88503086a))) (q (q (w 0x140c29a888c858f 0xb3e13c84df0f22 0xfaa180c281058d 0x30c47d43eb86ba) (w 0xc0451086f507d6 0xf4404082cf06ba 0x12942a982c70afe 0x9e426f87910f0a)) (q (w 0x9e4225808084f3 0xb1e21f808084f3 0x1e4416388f90f11 0x201c34e881709be) (w 0x15dc47942c78d8a 0x137c3c882c70d02 0x1df2163c2790f2a 0x1e4434085770b56)))) (q (q (q (w 0xb3e13c879509be 0x1a142f388b10ef9 0x286416782450a52 0x15ac12784df0f22) (w 0x1cac1068305060e 0x9e43ca8743142a 0x1bd41bb89e68603 0x9e43ca85770602)) (q (w 0x17e2163c2c70ef2 0x232c3a142cf859e 0x1a1c3fd82c70f02 0x1cac4e78082858f) (w 0x65c28285090f12 0x20418283070a02 0x9e43ca84df0f22 0x20416382ce8103))) (q (q (w 0x20e12288b08103 0xd1a0cbc08d0965 0x25402d4279854a 0x13142378866812b) (w 0xd140168348858f 0x2160408084859f 0x2202180c0811009 0x20443043058102)) (q (w 0xfae040882a860f 0x237a138c08104e1 0x20400a44358102 0x4e0408012802b) (w 0x17f2005c0810015 0x20445244df8102 0x20604088408adf 0x16ae28985110e5d))))))))) (q (q (q (q (q (q (q (q (w 0x17e62bd85730f71 0x24a22fec6870a59 0x101427a468182ee 0x15d424c884a8d13) (w 0x4c00a828c8d8b 0x1eb428887c48deb 0x141428387a88e23 0x229c3e647118e22)) (q (w 0x106020842c8e57 0x152a216c95f11dd 0x1540424743903a 0x12e02580fa8ef3) (w 0x9c64fd8271060d 0x2c00980150c41 0x1e0600986488efb 0x4f60a1813d0109))) (q (q (w 0x210a3c2c0d710bd 0x523c4c13d033a 0x1e023c8c5450a8e 0x19023c0c00b002a) (w 0x19023cac16b02de 0x207a3f6c0b9017e 0xec3bc48058a42 0x1db63b689828ef3)) (q (w 0x20460b9816d0c95 0x197a40cc0bf0441 0x192a40fc16b02de 0x1252415c16b02de) (w 0x164c2a644958cce 0x21061db89329067 0x25ca421c4fb1329 0x2e4325485f87ee)))) (q (q (q (w 0x21fe01d80f690c3 0x220605c80d501ed 0x1a9421384cb1235 0xd7c3d048858fe6) (w 0xa341a5489586ca 0x54c01e816b13fe 0x30c27f80f70442 0x3de10a80591102)) (q (w 0x185a0a9c8cb0ea5 0x104a440c17302da 0xdc11744138536 0x5cc311422f806a) (w 0x6c02448a582da 0x5b40b9864091bf 0x59e0b3841291e7 0x2422209c9850451))) (q (q (w 0x122c442491182fe 0x24a627f8a00910b 0x24ce10c80b90441 0x257e05c80bf0c39) (w 0x14fe29f83b70ab5 0xa721a0c2970681 0xc9440149778c02 0x168e2d1861e864b)) (q (w 0x19224c1c1dd084d 0x5a4c2c16b02de 0x170a4c5c16f02d6 0x1240d54995841a) (w 0x22a629088a89357 0x271e19083610675 0x21f2440c1711101 0x273e42b84750ca6))))) (q (q (q (q (w 0x1dd24ebc7950e3d 0x15323bac16508de 0xa2c21249db8736 0x5cc00b49e7850e) (w 0x190c4c549f982da 0x241447c498b82b6 0x35c3bc49ff8eba 0xc0407a8a0181f6)) (q (w 0x14c07d43018702 0xa14145840e941b 0x284e2e88186941f 0x237250ac36f0a51) (w 0x83c11548dd8192 0x2866268833e942f 0x23a231cc2150c71 0xdec44148e98286))) (q (q (w 0x216e282885a9107 0x22124acc28b12b1 0x143c4e048858a16 0x16ee26385ba9383) (w 0x2442138c51f04e1 0x11ac4cb49118a26 0x24862828920932f 0x16ea3bac1fb0ee9)) (q (w 0x5ec20945bb8642 0x5ee35285e7091e 0x27da209c7790575 0xdc21449f78a42) (w 0x5cc11040398072 0xfdc4fe4a1b817e 0x12e060804a93fb 0xa3250ec0c1002d)))) (q (q (q (w 0x6640f5402f805e 0x273623a89cc943f 0x1092167c2cf1189 0x2f43254a2187fa) (w 0x11a430a4a23818a 0x2f4320461588f2 0x21cc1254a25818a 0x21ce2a080fd077e)) (q (w 0x289e2788409059d 0x1922409c3671025 0xcea324c00d000a 0x21d2085c10b0212) (w 0x249a514c213037e 0x164430a49278a6a 0x276e29c89da9457 0xe9e1d384790aa1))) (q (q (w 0x28b63ad86cf1049 0x2282517c0ab1141 0x1dec5164a31816a 0x28ce0b281a8945b) (w 0x1eda191c3230675 0xd0251ac36f06da 0x2d447b4341873e 0x16f451bc7e911ef)) (q (w 0x205640a852a8b7b 0x1efa51cc4fd0f75 0x20a51dc4f909fa 0xed2041c52b0fee) (w 0xbbc23f43b5852e 0x28fe29d85c2947b 0x133429c83c706a9 0xc9c1c383549483)))))) (q (q (q (q (q (w 0x29042a6854b0c2a 0xc9e12f85910c7e 0xc9c17d82fd06b1 0x5440aa8238864f) (w 0x30c1bb80fa82ab 0x290e32984169483 0x25ea203c545080d 0x48c06d4a458a76)) (q (w 0x154429d89b68247 0x14943ed89b78a9a 0x29261b48714948f 0x5ce0b9816d0521) (w 0x224a43fc03d10fd 0x37c474489388ea 0x20ca003c0070052 0x7ec5194029874a))) (q (q (w 0xb2c16b84809467 0x6f40f981d09497 0x179439387ef03e7 0x14ec2a786a30b8a) (w 0x293609a83a508ea 0x194440b82c70a4d 0x9240ed8558949f 0x2d420a425784ae)) (q (w 0x21ae10a886a882b 0x1492510c4871441 0x4742ad48cf919e 0x17d208ec2590496) (w 0x186a2fac7e90ff6 0x11cc2a84a518c02 0x194e329885e94a7 0x18ba20ac5bd0829)))) (q (q (q (w 0x200a2dec20d123e 0x15044ab462f8a76 0x12340be842a92af 0x754172841694ab) (w 0xa441a242e588ee 0x540058013051a 0x91c49042d985b2 0x7142f0860494af)) (q (w 0xa8437a45e1853a 0x136446446f5854e 0x29661b4852a9193 0x8b4114811f01a5) (w 0xd5426889728453 0x1aa43fd823694b7 0xa0614080fa94bb 0x290452fc2b50695))) (q (q (w 0x267c0a384e70186 0xdf427b87b50d9a 0x298622387bc86fb 0x2674354883d10be) (w 0xdf43e1862b0f96 0x213a1bec7ab0e3a 0xdf2354c85f08ea 0x114c226879f087a)) (q (w 0x3f407f86c286fb 0x1b0e2a0824b10ea 0x213e13480d50475 0x5760ae81630fcd) (w 0x26ec1d389db0c21 0xe9e28e840682c7 0x2262203c7db0aa1 0x224a308c83d0ff6))))) (q (q (q (q (w 0x1f6e3fd883d02ca 0x202e125880b0a95 0x1f0a449c1010715 0x134444949db889a) (w 0xb1c48b8759104a 0xc2c247848912e6 0x12bc3dd87c7061e 0xde422389b9096a)) (q (w 0x1a7c35286510b9a 0xb4423986970d3a 0x1d9c36d89db03f6 0x1d341d2853b0f0e) (w 0x1bfa449c4530e36 0x1a743148385121e 0xf4422687c305a2 0x21ce12c8872921f))) (q (q (w 0x17bc35285430de2 0x1d0c24786970912 0x201c0fd847312de 0x20b44dc89eb0f8e) (w 0x1d9c36d871b121e 0x1d34229853b09f2 0x1f0a244c8930f3a 0xea422688b708e6)) (q (w 0x2d4190874d0a76 0xd741c186ff0f52 0x15ec29884890f66 0x12243d984f90a36) (w 0x150c497879c8a87 0x8ea244c4890f66 0x85400880d50eda 0x17f63ed85fc8a87)))) (q (q (q (w 0x131e26184c711f9 0x1f7a378c1651499 0x110c3e1476d88ea 0x17f42a587bb08e6) (w 0x14a434387fb0a76 0x224e24487110f8a 0x11cc3dd84450f85 0x1c6c487c54b08ea)) (q (w 0x14a434387fb1126 0x14ec24487c50e22 0x1c6c12386fe9127 0x13fc110890f0186) (w 0x1f1410a88070f3a 0x1eea487c53b0912 0xddc404485590aa 0x201c465879d0f66))) (q (q (w 0x11d43dd8a39114a 0x1bfc2a6854b072a 0x14ec24487c5048e 0x5c442a4917921e) (w 0x14ec48789170e36 0x212409e80f290ab 0x243e06a80b900b2 0x215248bc3a9138d)) (q (w 0x12243e287110b26 0x290c42b48559126 0x147c1a587c7052a 0x1eec0aa847509ce) (w 0x35401388a50c46 0x3d4520826502b6 0x30c0a383010442 0x1ecc3ce86ff09fe))))))) (q (q (q (q (q (q (w 0xd741b2836106d2 0x1f1410a86dd10aa 0x9e3a687a90912 0x22b2180c2450a51) (w 0x9143ef44898746 0x6fc0a746238a12 0x261a0a7c3fb02f2 0xea446c4179870a)) (q (w 0x904229871a90ab 0x222e1b4888a9127 0x2296284853b0ed9 0xe94456c53b1065) (w 0x276e22687c4925f 0x229412184510e35 0x28e61c683b093d7 0x1cd44f584430f75))) (q (q (w 0x276e4ed874d004e 0x1f124f5c3791371 0x205c3ce89eb0602 0xb441b3869d1366) (w 0x1f0c239874d0a76 0x1cd43d4851513b6 0x9144454a43804e 0x26cc3ce488b8a2a)) (q (w 0xac4dc899f06ba 0x154c52187b30aee 0x11cc3d4888b0f8a 0x1d3429d89db0f86) (w 0x22c24cfc0270e6a 0x21dc34b85e71126 0x1bfc44587c5041a 0x1cd412a853b08e6)))) (q (q (q (w 0xe545294893804e 0x267c44987c69487 0x276c3e187a90dfe 0x139c52f46ff8e9a) (w 0x30c27f857b0ea2 0x8aa3a8c1471482 0x179c115c71b0486 0x1f1443b869700b2)) (q (w 0x290407a80c90ea2 0x1f0c239820d0186 0x9543d4851513b6 0x51c01387350e9a) (w 0x25ba449c35d0dfe 0x114c1f8871b0612 0x21943e283b30af6 0xd74449879d06c2))) (q (q (w 0x1d3429d80270e6a 0x276c3e187a908e6 0x1002449c6ff028e 0x70c00187e7052e) (w 0x2dc2f788751452 0x22dc34b83c101fe 0x19f421688651016 0x8341d48321100e)) (q (w 0x95428a84730a76 0x179c0b8822a8007 0x21dc3dd86970556 0x3d43e280c9111a) (w 0x1e7406183770ea2 0x1b6c0a388930006 0x8343c387670dba 0x276c3e184730a76))))) (q (q (q (q (w 0x95437f87a90a2a 0xe01387350e9a 0x1ecc16888631339 0x9c39a82550006) (w 0x1ea44ed87c30e9a 0xd944dc87c48007 0xc3e387a906ba 0x26e401487c48457)) (q (w 0x1cd428a874d0a76 0xc3e387a9004e 0xa21e0c7b30456 0x100601387350a2a) (w 0xf0420083850f89 0x1d3429d87b30456 0x245a115c6ff0f52 0x112c38d43c18156))) (q (q (w 0x223429487bb0486 0x90c29344018a2a 0x290402c871b085b 0x205c20083610f3a) (w 0x51c3e2854b0d3a 0xc3e3822b136a 0x11cc3d485150dfe 0x1d3429d89db0f86)) (q (w 0x39a001c0270e6a 0x2b42de40278266 0x57c39387551172 0x1a1c41e85e502ca) (w 0x142434285e71136 0x39e348859b01d2 0x52e03c807f0295 0x5ea115c5411051)))) (q (q (q (w 0x7ec44e417b84b6 0x1a9e23986a68803 0x1a1a36dc2191075 0x3bc42445f58bea) (w 0x11ac45d40ef827a 0x93c11d46ff8742 0x1a941aa899d0192 0x226238dc3bb0c62)) (q (w 0x1f7a32ac6a10caa 0x1d446a473588d6 0x27ea3a6c07d00f6 0x18e635d80050c72) (w 0xd9407c81470da9 0x1b5601d803d06ba 0x147c37481651399 0x18e4290800307ee))) (q (q (w 0xea441947518d76 0x30c36a865f0eab 0x14040078005001a 0x1504368851b0dca) (w 0x1aec31c851f0dd2 0x1d4436c47678e9a 0x24f424883c28ea3 0x1a942cd88d30ab2)) (q (w 0x1a1434883ab08d2 0x91c292883302ea 0x2ac3b386490d16 0xc40078005001a) (w 0x150436885010d82 0xfc0f5824f0e9a 0x1ba42908003007a 0x18e428d86e50a3e)))))) (q (q (q (q (q (w 0x106c11043c38d76 0x21541ca8835069a 0x192434582471066 0x341e1827501e6) (w 0x1d401d800f000a 0x139c26c807d00f6 0x147c37485410a02 0xf401f81eb0e9a)) (q (w 0x13a435d851b0dca 0x1a2a1a6c7510c72 0x3c002800d0daa 0x18e4368851b0dca) (w 0x262436c43c38d76 0x27fc37084450a4a 0xc280834d0d6e 0x150428d86e50a42))) (q (q (w 0x1d3431c851f0dd2 0xf401f81eb049e 0x21fa01fc3c30d76 0xd84368434d8186) (w 0x106e11588d48787 0xf0c32f45018dd2 0xd340078005001a 0x14006868b06ba)) (q (w 0x232c39f434d801e 0x1fec0078005001a 0x3432585250d0e 0xfc284800f000a) (w 0x142429243c3869a 0x1cfa31cc34d007e 0x3431c868703be 0x140235dc00f000a)))) (q (q (q (w 0x1f403d803f0a12 0x18e434286a500ea 0x1b560a38a408a03 0x1b6401384450d6d) (w 0x253c23a83270dc2 0x7742a5873f123e 0x1f5c26a84cd045a 0x34280855306aa)) (q (w 0x14243608031000a 0x18c42f383d1069a 0x1fec348859b0d0a 0x34412286390d0e) (w 0x1aec41a86d50c92 0xf0c03a807d00f6 0x1b4401f800f0076 0xf1c1d587d8804f))) (q (q (w 0x247c4dd86ad0a9a 0x3439f886f0a76 0x1b04363800f000a 0xf442848027007e) (w 0x1a1c3fd86850bce 0x192406882450c72 0x1ec35d88350daa 0xec1e1807500fa)) (q (w 0x9e368803f001e 0x1b92018c39b0645 0x28ca191c027089a 0x5fc48586630bb2) (w 0x111c36c4327807e 0x1b9401f8241064e 0x106a193c6e9004e 0x1b4432e83bb0d56))))) (q (q (q (q (w 0x192c22386d91216 0x5fc19386b3109a 0x3c002803d001a 0x1f403d80750076) (w 0x1ba428780270dca 0x10f436e403b807e 0x1b8401386e50076 0x26e4372403b8646)) (q (w 0x1054325403d804e 0x1b440078005001a 0x26e2002c03f0482 0x9c372800506fe) (w 0x27ac41a40058076 0x1f403d8075000a 0x1601386e50076 0x1435983850079))) (q (q (w 0x1601386e50076 0x1adc01384530dc9 0x30c1a34005800a 0x3e2188002801b) (w 0xaca013c42f0005 0x1264001403b883e 0xfe20f81a2807b 0x67a03ac41f0945)) (q (w 0x107c0d0407b883e 0x67e21c800280fb 0xa0d0c4330005 0x148400141a3887a) (w 0xc8e21f80028567 0xa193c43b0005 0x1474001434d8a32 0xf0e20480028737)))) (q (q (q (w 0xa1e3c49d0005 0x66c00144098942 0x6460c880028337 0xa0cac1950005) (w 0x2334001419d833a 0x106e26f8002882b 0xa217c8870005 0x1b1400140418082)) (q (w 0x10ce3c480028863 0xa21cc41f0e21 0x22a4001443b900a 0x10fe4fb8002887b) (w 0xa24cca270005 0x10dc00143a7874e 0x10de20f85428007 0x22da0f3c41f03cd))) (q (q (w 0xf6a20fc4cf09aa 0x1cda24ec3bf0232 0x212250c509042a 0x141824085800a) (w 0xc1e0028306860b 0x10d21f5c00507d5 0x141644435800a 0xa4600282908593)) (q (w 0xb4a16ac00505a9 0x1414942d3800a 0xa36002828c8527 0x106a155c0050555) (w 0x14092441b800a 0x128e00288c4824b 0x10ca040c0050101 0x1409e4433800a)))))))) (q (q (q (q (q (q (q (w 0x13360028928827b 0x1262167c005059d 0x140174499800a 0x135600286f4805f) (w 0x243a0b9c00502e5 0x1407744df800a 0x1f241be8700800b 0xdf645e86cc81df)) (q (w 0x212280c0c301e9 0x2414293451981ae 0x148606b81ea8a3b 0xa0a13dc27b0102) (w 0x10d41834543886a 0x192651486c28c73 0x198e026803f064d 0x192a359c2151435))) (q (q (w 0x1ed235bc2170432 0x4844e246bb889a 0x1d744ab891b030e 0x5843f986a51216) (w 0x69c0fe81f50d2e 0x1dfc4f9887712f2 0x11ac28585350da6 0x1ee435d87750916)) (q (w 0x68c22387b11372 0x114c38b46c186f2 0xea443888f68d8b 0x18a44b487a48d8f) (w 0xea423a854f0d3a 0x1b1c3d246cd816a 0x1ed2368c6c10f32 0x11ac36840038006)))) (q (q (q (w 0xe2918a3f0006 0x2814368c3a90d51 0xc36286c10f32 0x18a447b87a48007) (w 0x14ec239854f0d3a 0x1b043cc83a9034e 0x1b0422087b48d83 0x2452001c0030f62)) (q (w 0x14d423981fb0916 0x1bec2fc81788883 0x56c4f2802b0006 0x1aea360c7b102f3) (w 0x68c22387b102f2 0x13c140898682f3 0x206405f84e9070a 0x5e427c89330c96))) (q (q (w 0x1ee20bcc0030df6 0xe144dc86d10a6a 0xa0600186fb0f62 0x26e41ae88e10f49) (w 0x26f434e87b90c52 0x14ec23981fb0a9e 0xea405586bb034e 0x85c140816d0442)) (q (w 0x1b020d3c4f902f2 0x1e64061822102da 0x1bec27c86bb034e 0x1b140bc82170006) (w 0x101414940038346 0x69e1d4821e82f3 0xd74198886101e9 0x1ee434385030a4a))))) (q (q (q (q (w 0x8ec38b82690fb6 0xacc219843b087e 0x1ec410a80030f6e 0x205c3e985248503) (w 0x1e641d485510d3a 0x1edc28284750186 0x6cc07944058006 0x2124474813d086a)) (q (w 0x14ec3a441b3842a 0x6cc38b897b0867 0x1ec414083f7080a 0x1e641bd88088503) (w 0xe443e888330752 0x192c03f80a9020e 0x6cc110815100f6 0x13f435985030a6a))) (q (q (w 0x1edc43487b90502 0xacc27381eb0006 0x69a054c2150476 0x2ac06187990fa6) (w 0x14d43d280a9034f 0x1edc10a88690f72 0x171c09d40a98006 0x156424887ef0232)) (q (w 0x1a5c35186a50b8a 0x53421d83a9100e 0x2e4061864b0f32 0x1dfc3af86d30156) (w 0x1edc281853501c2 0x15407941198006 0x1d2409e80870232 0x2a41278265086a)))) (q (q (q (w 0x1ee414084fd0d66 0x1a1a054c21510d2 0x6ce29281198fb6 0x1ec41d484750d7d) (w 0x13fc27e87990fa6 0xc3db87a50a0e 0xc0d387b684cb 0x1de407d41a78f4a)) (q (w 0x106c292807906ba 0x25ec3ed83f70d0e 0xfdc0a1841a8503 0x20443d8897b0502) (w 0x69c110882b0e2e 0x35c06a821504ca 0x1edc05487a50a0e 0x152a054c4330006))) (q (q (w 0x110c3da41a78866 0x99623984750f62 0x149c34387fb034e 0x1cc438b82430a12) (w 0xa0600187b70152 0x1e62159c4330a9d 0x2832202c3a906f6 0x834317443b8286)) (q (w 0x1e643a48337087f 0x103c0ad82950b2a 0xd7419183f710fa 0x1a5c00187b70a12) (w 0x205c292869d0ca2 0x2a439885090d3a 0xcde00187b70502 0x13fc26684050691)))))) (q (q (q (q (q (w 0xacc1ca83a90f32 0xa0219bc281066e 0x11d419b42818896 0x1e92140c2810f62) (w 0x114438b82431072 0x2a439880030f6e 0x30c3cc83a90156 0x245c3d240a98502)) (q (w 0x11cc2a8869d0c52 0x1e641d480a90f6a 0x1edc14080ab0186 0x10cc0ba40a98006) (w 0x112c0d08717048e 0x1ed423980a90df6 0x17f2140c0030f6e 0x10cc4464337848e))) (q (q (w 0xcdc38b83230a0a 0xc3db80a90df6 0x1edc3da80a90d06 0xa0614087b10006) (w 0x25da202c5070f49 0x1b2433b80230752 0x1fec20784110aa2 0x1f7c34384cb107a)) (q (w 0x193c29240238a4e 0xc42219c4c30996 0x124616e829d14a2 0x2a400186830f6d) (w 0x1cc447383008ab3 0x17f643e83268b8f 0x1424180462f8502 0x88410a85c68603)))) (q (q (q (w 0x194440b862f02b6 0xcdc38b81a70d3a 0x2a437d80030f6e 0x10143db45c789fe) (w 0x21ac39844058006 0x1edc12382450e2e 0x18be05486fb0006 0x14a434387fb034d)) (q (w 0x171c3d884050c5e 0x13fc00187b70ab2 0x5ac11041a79446 0xcb42b24405842e) (w 0x66c4a0456589da 0xe744a945c78736 0x4cc098889b12ba 0x39c2f3883d0c22))) (q (q (w 0x142429586850d0e 0x1d2416d85c70e62 0xf42b284150f22 0x91c0b289210736) (w 0x1edc3bf875f0e2e 0x13fc05486fb0006 0xa042ba81a7042e 0xa02073c7b10ab2)) (q (w 0x39e073813188a2 0x140c05486830a49 0x1edc43b869d102e 0x110c07387b90006) (w 0x111414040e78502 0x39a099c4750f62 0x1ec11c40e784ca 0x1a7432885fc834f))))) (q (q (q (q (w 0x5c43d884750566 0x1e641d4828102b6 0x198c092426581ce 0x21543dc85750d5e) (w 0x1adc10a8731048a 0x99411084e909de 0xa043db8207080a 0xc0738799146a)) (q (w 0x1e92092c0a90df6 0x1b3437d42659366 0x14ec01387b10152 0xa0407387990e92) (w 0xc451588ba85b7 0x1fec48f889b127a 0x1a1c2f3859b0fd2 0x142429586850d22))) (q (q (w 0x1dfc3af86d30e62 0x1edc38b8247146a 0x1bec05a87490006 0x39c3cc83a90152) (w 0x7940a5890c89d3 0x151c09483cc8297 0x1ec01e84310ad6 0x25b40aa82390296)) (q (w 0x85428f826910d2 0x21543dc857509d2 0x39c3cc8a350502 0x1bec0928717048e) (w 0x49600187b70152 0x25240d780470b19 0x1fec1d482b2808f 0x1c5a0a5c52b0d0e)))) (q (q (q (w 0x39c3cc8a35066e 0x13f43d880a90df6 0xc9c00187b7024a 0x295c38b42818502) (w 0x1ec423a82810262 0x28d43db812509fa 0x1bec00180e70f32 0x91c0a541258152)) (q (w 0x1bec0738799146a 0xc3db85050152 0x5f40ec84268263 0x259c4a9815d09a2) (w 0xea449e80af0676 0x4c423484790e92 0x17142ec87e90062 0x1a4434387f30b36))) (q (q (w 0x1c5c123852b0d0a 0x28d43bf875f0da6 0x2a437d80e70f32 0x1edc28281250156) (w 0x14ec13240318006 0x28d401881330e92 0x1e6405486fb0006 0x91450a400381ce)) (q (w 0xc16d40318a12 0x64c07688488007 0x5fc4e040a9827a 0x3b626c89ae81cf) (w 0x49617d82ff0849 0x18c43f9835309a2 0x4ce1fb86588263 0xbfc17c85351035))))))) (q (q (q (q (q (q (w 0xdfc001414b85fa 0x5f61b9800282bb 0xa132c5710005 0x15dc001428186ea) (w 0xb6e2bd80028567 0xa193c3830005 0x15f4001433b86ee 0xc5618a800286a7)) (q (w 0xa1b9c3af0005 0xf240014317862e 0xdde1e5800286eb 0xa1bfc3e10005) (w 0xc64001438387c6 0xc6e18d80028633 0xa1d7c3e70005 0xe04001431d863a))) (q (q (w 0xf261f280028703 0xa0a3c1470005 0x50400143ad875a 0x4fe09f80028283) (w 0xa0a4c1490005 0xfcc0014145828a 0xf861f480028797 0xa1f1c3ed0005)) (q (w 0xfc400143e587de 0xf361e883cc8007 0x4f21e8c3d10afd 0x143c11543e780f2) (w 0xfa628789568457 0x53a1f6c50b0881 0x143c0bd414f82c2 0x4762a0811c82f7)))) (q (q (q (w 0x1db212bc54104ad 0x14ec40543ef8a6a 0xfce235865487e3 0x16f2011c46b0045) (w 0x51c1e544278482 0xbec09844318702 0x206a098c51105fa 0x11ac099444188e6)) (q (w 0x4ce17f82fb05f2 0x1bcc0a38a4307c5 0x205c468835d06d2 0x12b433986750ff6) (w 0x11ac3bd82ff05f2 0x26e43c944698f16 0x68c2d5814b09d3 0x1e3c1408559905a))) (q (q (w 0x13fc3c1846b08d2 0x249c27444698f16 0x5fc215865d0d56 0x3c39485ab0e1e) (w 0xbec140882d0892 0x11cc25644e985fe 0x15963c582ff05f2 0xd6c0a380c311d5)) (q (w 0x4941b484d10de6 0x19c431887f30262 0x141c17e82fb0aca 0x11a4274878f0ef6) (w 0x5f423481a109fe 0x1c3a234c19f0263 0x20f4098845110be 0x1e0c1fb81250cb6))))) (q (q (q (q (w 0x1e3a092c4690a0a 0x4960988125089a 0x49609284430261 0x1ac098c5071459) (w 0xb0415e807100de 0x1fec52944698586 0x13ec274878e8acb 0x15c60b6841c89d3)) (q (w 0x11cc32c84cb12e9 0x68417f82fb05f2 0x110c3c584e908d2 0x55c335847c89d3) (w 0x51c07d8779085e 0xd741b486f30186 0x1fec40b877b0a4a 0x1e4c339867506ee))) (q (q (w 0x11ac0a584ad0266 0x13a43c182ff05f2 0x1ca20a5c12508d2 0x67c3c5442f927e) (w 0x344217447d8296 0xbec1b483590192 0x1541f5435985fa 0x3ec2bbc283085f)) (q (w 0xd6437980c3028e 0x249c3c98377060a 0x198432e86130d56 0xbec23e83f7084a) (w 0x11a4274878305fe 0x4960a5878b024a 0x1dea0a5c14701e9 0xf2a092c17d024a)))) (q (q (q (w 0x11ac2ac435986e6 0x13dc140844d0f16 0x13a43c181250f1e 0x11a616d878e824b) (w 0xbfc17c846b0959 0x14d4281844088fb 0xacc1a987930f16 0xbfc17c812508d2)) (q (w 0xe941ec412585fa 0xbe4292868f0c8e 0x28b217cc12505fa 0x1c4037806b06ca) (w 0x49416182c1057a 0x233c23e412585f2 0x1ac098812485f3 0xb0415e807100de))) (q (q (w 0x14440d141258586 0x1c4037806b145a 0x1e3c16182c1057a 0x4cc3c54131824a) (w 0x4c4092878f089a 0x4c6092878f0346 0x1ac09884471299 0xb0415e807100de)) (q (w 0x496092878f0586 0x1e2c3c185110265 0x1dec22684470346 0xb041b08a2c8263) (w 0x1ac038806f057a 0x1ddc098878f0586 0xddc182406b824a 0xddc2b5406f8006)))))) (q (q (q (q (q (w 0x4ce182826d00e3 0x1fec035870d05f1 0x1e2c23e846b0ce6 0x1e3c0d08783033e) (w 0x20f442f406b8262 0x15c0dd42bd8cb6 0x227c09384350102 0x49e10a816b031e)) (q (w 0xb0618d81490005 0xd844d381df0c65 0x141409287770ef6 0xbf4098878f00d6) (w 0x291a035c74105f6 0x1114092c36b0752 0x17d429241318a0a 0x28820efc36b0742))) (q (q (w 0x18ec30485ff055e 0x1d3a161c06b0c7a 0x1a1a17cc505115a 0xbe447c82fb8606) (w 0x4c61d0836b0262 0x200c1ab84230459 0x14241b7832101a2 0xaea17cc6310bce)) (q (w 0xeec48d42fd8636 0xc0e03f869a85ff 0x18e21abc3050505 0x1ea1ecc4e309de) (w 0x1ac3f7415182a2 0x1106035858c8847 0x1ca234c06b0b49 0x1ac2d3407380d6)))) (q (q (q (w 0x97e035825e88fb 0x17fa271c06b0b21 0x1ac16244e980d6 0x11b6035846c858b) (w 0x24d2277c06b1049 0x1ac4b2455980d6 0x15f603585ae8af7 0x12a2130c06b04c1)) (q (w 0x1ac2dd44a980d6 0x163603589588aff 0x18522c8c06b0fcd 0x1ac2c145a580d6) (w 0x169e03586c28b07 0x109a2d5c06b0de1 0x1ac0b1442780d6 0x16be035864882c7))) (q (q (w 0x11a011c06b0045 0xc9c4c3404780d6 0xdcc1d687ce80d7 0xa0614085308b77) (w 0x16f601583790a61 0x2b408845c789ee 0x18343d7411181fe 0x19fa2fac24706d2)) (q (w 0x14a22fec32d075a 0x91c2fa888912c2 0x14941b287ae8beb 0x10b439d45ff92c2) (w 0x1aa2309c5230e56 0x15420d46158a76 0x51c061821501f6 0x184c2ff85f50e0a))))) (q (q (q (q (w 0x29143a9462f86ba 0x1f0431783f70f82 0x18ce1b087ae8c5f 0x1492317c62f0f46) (w 0x18be317863992c2 0xaac1a580d502e5 0x13ec15280c301ea 0x51c3d783610f46)) (q (w 0x184c2ff85f50e0a 0x17fe31c835d0c5e 0xa28ec51d0eb9 0x21e43cb462f863a) (w 0x132c32785268c93 0x265c34e85490986 0x24142ab464b88d6 0x5040a480848c9f))) (q (q (w 0x1966121872c8cab 0x10b232dc50913c1 0xbac1d8465d8a12 0x22c00e849085d7) (w 0x7ec0d88417096a 0x176441e846f02ca 0x293c34886870cea 0x196a330c60d0117)) (q (w 0x22c29346638a76 0x3fc08085908117 0xeac09d84228cd7 0x11f427480ab0b92) (w 0x6f41ae843b04be 0x3f408081bf0386 0xfc4124888d0dee 0x21c10685090c46)))) (q (q (q (w 0x1d5c13483eb0e5a 0x14ec127846f0d96 0x1a8c2e286970bde 0x1d9419141bf82ae) (w 0x1a5c35281bf0f46 0x1e6c127879f02ae 0x8ac3d141bf8e26 0xc2400183b306ee)) (q (w 0xa0c0f88081116a 0x223437b835d028e 0x8ae29d85090c46 0x26c1bb83d901b5) (w 0x15ac434884b010e 0x12143d184910b02 0x22d43a189f305ba 0x256c37b43d98d96))) (q (q (w 0x7c414180a90b03 0x56c0b4816107b2 0xfdc32188f9081e 0x8ac3968215087a) (w 0x1a743528651102e 0x6fc29d81570d2e 0x1c4c3cf879b08de 0x148c44a8796837f)) (q (w 0x1a1c3fd81568457 0x1a7440b864887b3 0x6fe3cf81bf02ae 0x1242321c0810505) (w 0x194429284170456 0x1740308687098a 0x1f6c4bd896f0d3a 0x11bc29d81571272)))))))))) (q (q (w 0x1e6c0df81fb02ca 0x17ec25441bf8f3e 0xc3c00e84cb053a 0x6c443384170616) (w 0x5ec2ec883d096a 0x1a4434386750d56 0x19843068a4f0d0a 0x90c0fd816508de)) (w 0x2f7 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9445732883617782431840),(2,977381735796056217),(3,55012360503615404773580933),(5,128657491853445),(6,990910679573102745),(7,16711983206),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(13,10920724719606218145797),(17,4464643552722926714936),(19,16175112294),(20,549505682912321624),(21,16712130686),(23,108312969625746),(24,1693419986049490969),(28,1612353544697692167),(29,1630311),(30,140203907735654),(31,819750800901554279),(32,9076870065232570269798),(35,3300600133233110974580400518574527960676712454),(36,1188963496839159812),(37,7969952794534355280005),(38,761199607497760901),(45,756688309946753156),(53,1153058410314539104),(55,633902378027418668766843895904),(56,9445881514498905596000),(57,1823983139865886726),(58,1080995317913337959),(61,783718705347706983),(62,819750800968704103),(64,11879653534),(65,2454463742490701515287127818387481),(66,11678236816),(69,299617156988159735089160716329),(74,756693258285949060),(78,767558489734897463723427012627),(80,130869245464505973024653331),(82,9224371956933029175443),(84,6752301057431852818585),(87,12544200349672429264915),(101,93696104703966974746763283),(105,10256777031044749778962),(109,86871620378770),(110,100066162573463),(111,100066162565266),(115,38387859348733514979139625),(116,84628054252205136379322373),(118,1112507869512106132),(119,8854977648914158043160),(123,972894629782691993),(133,12544182333624451080219),(136,10478164997470484111379),(140,25300869161),(141,15237582615369187237914),(142,115464000900497403604779039),(145,88520887820434),(146,1026887243413594197),(147,135252212523171),(152,761174864392101973),(153,9445881516151394410592),(156,693275741697817789794676293649),(158,11678261401),(159,88521357598816),(160,10805829728),(162,88520954880096),(163,10805780576),(164,10805715040),(165,972861642219094112),(167,124825317383255969558241315),(168,783718705347731559),(169,208924255961185),(170,1107989974220054691),(171,25502294075),(174,16711884896),(175,1603340847750127651),(177,217728804364354),(179,13134536697925339521029),(185,125908242702482),(186,549505682241282104),(188,125909316288644),(189,314473344153949002760815190022),(190,14564368480),(194,13208377720165357772847),(195,10846928735012546469922),(196,10847144907794660253730),(197,10847144912193109418018),(200,92919941062758),(202,96218610196582),(203,13577312605484483747849),(205,100616522457190),(206,100617059360870),(207,1974374),(208,1876070),(209,2039910),(211,609123930057148857516322734183),(217,545000432876585001),(223,77380107919428919159849019),(236,10920972421984172711972),(239,545000432608124948),(243,1080995317913362535),(244,8338788606713825362083),(245,104465886920854),(249,11068532865424234455076),(251,1603389776487817314),(263,14499438109751106387972),(271,4501419933535199469588),(275,25502253153),(276,51513223638715148482154902050486550546),(277,954829647966314580),(279,1396149973103861767),(283,25502408801),(286,14056991003448674074683),(287,549492487162101792),(299,115464000900497403604779055),(303,1805968741356404742),(304,38083487868848175575072774),(306,141304358969440),(312,9408663734191557648528),(316,1031445275444158612),(317,9482450709936640147609),(320,9445854497302812205152),(324,1531274456747122755),(326,108312768168068),(327,1117021365079736440),(328,116009349562500),(329,124805442584708),(334,1459212463857246212),(335,1459221259950268420),(341,1031443076219175060),(343,21878194247),(344,69825498636373),(345,17249067104),(350,197369250226217),(352,1153043564894232672),(353,7261971707682357455438559572492354),(354,1824016129241743426),(355,1603346895869878313),(356,112710814679172),(358,16108069092),(359,9003002018649834406050),(360,25502294113),(361,120407396073604),(362,129203489095812),(364,73753109063630655013429452),(365,17249017952),(370,13135432915899916877860),(371,128452353245149422426816524),(373,121510666338501),(379,69826572509225),(380,68623870035980549999484169862271877145),(381,25300967521),(382,7969885260330617077856),(383,115457101795693092269727831),(384,1693419986250817561),(385,131953274978463),(386,16174686366),(387,74355948493304303560368272),(392,1513262256791060496),(393,1513271052884082704),(394,14027432032),(395,132505178579040),(396,16174948448),(397,14026940512),(398,132505178087520),(401,1384550),(402,124826092412243085223149587),(403,136903761535072),(405,14647120165776485146642),(408,972865490711134341),(409,119860996235410),(411,544991086154948633),(413,119311307055200),(414,25703620705),(416,102762421346443917250895892),(419,990910679573102740),(422,16712130662),(423,13909281931324297969696),(425,17248952416),(427,1153054008509989022),(428,77379222408157193305325664),(441,121510330736736),(442,140202699612256),(443,140202699120736),(446,841876909384951827105718091796),(447,122610379268192),(448,14563876960),(449,122610378874976),(453,124826092304153396034289690),(460,12986944727089064632352),(461,17114783846),(467,9408938485107660308582),(470,121510733455456),(471,122609573568608),(474,144296507045553659530315331385696402407430),(480,1531305795043123285),(481,15235047526),(482,12913153249393756520478),(483,140203773485158),(484,122610110439520),(485,9445723876418527690848),(486,122610177523809),(487,139652943790238),(488,1157564758855909473),(490,943348697831747054072993947737),(492,25300967483),(494,8032705742153564118512365650313222),(496,9445732885817342951520),(497,9445732885817342558304),(498,9445732885816805687392),(499,10805780625),(500,1720444884026351671),(501,17114325136),(502,572019281995743273),(503,572023681049206840),(504,486422848576307226),(505,1927602769700290596),(512,10920981429183024668677),(514,134151761322132),(515,25300926556),(516,140203772993638),(521,65289668996545128644722841),(522,77078245471463234409357414),(525,824256598612508774),(527,3984911099471197528084),(529,47189459995473967980527260616219557894),(531,421969742433686649593598532539770254524420),(534,1693419988264083497),(535,140200551587977),(536,1153042464845799520),(537,4538444037067868143652),(538,12819292304),(539,9076622335366153789543),(540,16643973223),(541,972870438513442961),(542,855784546461098086),(543,15237542083521692524599),(544,1783450743219552262),(551,1144051205892194413),(556,37726371512884956802973384372658518878577282498566),(559,633902377990552192321987133609),(560,139654687866980),(562,1603343596932341796),(564,1751925545827958790),(566,973128469445673671771711619108),(574,1765436344710070278),(577,4685950429615417294919),(580,12986944725439595806745),(584,3542153209055784599556),(585,14462751817976563679278),(586,14462814868921438257198),(587,13503584176538450182190),(588,9003033546046450606182),(590,7748752016770491319457928920629279),(592,1080962324980752496),(593,8117540287063797284996),(595,38387564173824881951694897),(596,7951650389209365051915210374381574),(597,7969714099905545527432),(611,535978939098243092),(612,13134590742770135408645),(614,117112149713044),(618,128657491927237),(619,15532708014095745040434),(623,100616656593043),(625,1841997538375368710),(628,1769972933713297474),(631,262470491963644309505084358662),(640,972894628239057046),(646,4464503913093844484121),(652,824254399589310608),(654,314473646680628388737266991160),(656,855784545655709849),(663,972894630655066265),(671,14093884494344469831742),(673,1153022121733259408),(684,14462819345579271913478),(686,40877472992088672897275878742816383061),(687,4259615216634763967248433248561690547450937350),(690,27985322076),(693,1153061708313116862),(694,62870636635070971071570060),(695,1107986125325230224),(696,9003074083391570215075),(699,9445881480412031819913),(701,14610105065593773359110),(702,59485346408086158308143299459280928774),(703,487303126865555192732815360954429243179012),(704,954846692007157844),(705,33853834064321745101799440),(706,14499438098204019703812),(707,119988322720105807885680644),(708,14647012050793696116740),(709,14794586003383372529668),(710,30529029805961730265759748),(711,15089733908562725355524),(712,262470491963644302907209203716),(713,209465086230616),(714,972894630655066260),(715,3481897),(716,3514709),(717,3547417),(718,15237960931483593752626),(720,3252489),(721,2760969),(722,224307687669826),(723,52174774864004437486433490827676270596),(724,127242468005662085500534803),(725,2048763550285893000700360017477638),(726,128451984121095870547787811),(727,6368991072266166685355649527758852),(728,14757800630218742456338),(729,15385134061506068627506),(730,3252503),(731,28317910084321058834680927550398177563272387018756),(732,3350807),(733,8634071639123921993782),(734,1153058410180812926),(735,3088665),(736,208915397484645),(737,983098),(738,3547421),(739,140754200207486),(741,23958749276),(742,3481969),(744,3252519),(747,140749300826175),(748,3547433),(749,3219755),(752,2150143414885813493418787967614980),(753,549498531388620812),(754,3547437),(755,3383607),(757,3449143),(759,3383611),(760,3416379),(762,1693493105988542489),(763,3350847),(764,141303955308640),(766,1031444725688344672),(767,1693493106324742185),(768,3252549),(769,3318085),(772,3252551),(774,206716709838904),(775,3318097),(776,1878060425020145700),(777,13873095557798949756969),(778,463926293130862633),(779,756693807639068712),(782,1144003375592931454),(784,1026909785281298532),(785,549505682240888857),(787,1697907642959831108),(788,3449173),(789,140204444393625),(790,486437143972560921),(791,77380144785897670455730272),(792,3383639),(793,1143983582705557589),(794,3449175),(795,89070240825430),(796,1693493106324742232),(800,1116981777828708472),(801,1153025969554194590),(802,9003002020299303198868),(803,3514721),(804,1693470016244818004),(805,4464621028127116034084),(807,13909417055807807012958),(808,3449189),(809,209463878131753),(810,11678261344),(812,7822239208911122407465),(813,549505682240888873),(814,206716306645033),(815,954852191243370580),(817,544994932499603497),(818,1053962173800874068),(821,262466260354309245034119086084),(828,8707894651364685938852),(830,4501537032623404761138),(831,1031445275444158674),(832,10921269720583078486052),(836,75566940623002805772632227),(837,5977429707298463227993),(841,1130524467246309524),(842,11437553315291949621286),(844,209465086107736),(850,3383679),(851,202317723467817),(852,549495786166779945),(854,3113051),(857,1099004215441956997),(867,549498534006267929),(877,117108324352147),(883,12618117933655130808342),(895,940937192720975329956127744020),(909,68626385208298636513009834932619108434),(915,1351139264590807057),(917,1144050657008795767),(922,4501550554418812592184),(927,89070240825402),(929,549501284329029680),(938,549505682912247893),(940,2576128492272046993798200480104454),(942,14093884496544566927422),(944,14093884496543493054526),(948,14093884482798926413883),(952,1531277205324840985),(953,1148518522240229545),(954,572019281996062761),(956,95668116070537),(958,1053967671761666148),(960,1053962173263577112),(962,1148518522240098457),(966,206716306907221),(968,140204578537635),(970,1116985627394588792),(1002,83571004678233),(1005,27985223721),(1006,209465086230584),(1007,549505682912411704),(1008,25502253115),(1009,15772393684),(1010,1067478470845169868),(1012,3416405),(1013,3481957),(1014,1116981778298609784),(1016,125355601207443),(1017,3383655),(1018,4058770141607484645417),(1019,3088695),(1020,1153058410315030681),(1021,3416445),(1022,12544673261168609632338),(1023,1585320401457315865),(1024,886458763938100008356550066198),(1025,15237560108916392214578),(1027,25502064699),(1030,108203214782563297027088425),(1031,544994935184261208),(1033,106390158035981836828803097),(1034,1616858794599055416),(1035,3449209),(1038,1715933587817988144),(1039,954856040809250900),(1040,11437553315291882373142),(1041,1112518865702125732),(1043,61146779985817524696903957444972232710),(1046,1153058410180837559),(1047,119307280253014),(1048,756693258352721960),(1049,549505682912280664),(1051,119307280253012),(1054,3416421),(1055,86871620378773),(1056,106390158035981287140532256),(1057,1031443076219551892),(1058,93695551328666912121233430),(1059,855784545857069206),(1060,100617059377302),(1061,1153061709118554295),(1063,9408947463717465038995),(1064,25502122043),(1065,9002984002600916123795),(1066,572023679035809848),(1067,25502408805),(1068,228706539716696),(1069,4464598511229094789156),(1070,83571004858392),(1071,195719982784553),(1074,572016532612669495),(1075,1603340847750594601),(1076,140200014921878),(1077,1099004215442088084),(1078,13577375657532561612880),(1079,11437553315291949621270),(1081,14094726672422590177311),(1082,11585127269531094761514),(1083,25502408812),(1084,206716306989143),(1085,13577312604388260708369),(1086,1603340847884836900),(1088,125905155538984),(1089,1098995421160874117),(1090,15237582624166085640230),(1093,4501550548919509245977),(1094,4501550554418812592216),(1095,1153025969554137233),(1096,267426182051991750787713015844),(1098,1117009262330716247),(1099,93695551328666912121307177),(1101,93696104717478324525719593),(1104,549492486692315156),(1105,1603340847884836932),(1106,544991084208914487),(1107,139650191532151),(1109,1400686012485271608),(1111,396363501956194329),(1112,93694961032856553415655449),(1113,508966137695436848),(1119,1715930838434856996),(1120,4501491998276801232932),(1121,486444291267649572),(1123,1715937986401206328),(1124,1112510068736827588),(1125,25502163003),(1128,206716306915415),(1131,4501550554417403199544),(1132,572023679304269880),(1133,16107995245),(1134,103368729025234195102474310),(1135,6004246891948369672977894734954505),(1137,16107135088),(1138,2576145827663652890332513010057222),(1139,12214804599),(1140,761192459732680849),(1142,6715371514091954159641),(1143,25502408796),(1144,549505681167417400),(1145,1117018612743422072),(1146,9445818464105330507885),(1147,186922815889433),(1148,206716307038296),(1149,972870438983245972),(1150,4501419933535065227284),(1151,9445881518899032973502),(1152,83571004612693),(1153,547234787033035532597908938897),(1154,3137913),(1155,8449410519962276364451),(1156,13208400242012121243686),(1160,13208364209366676987945),(1161,9002984002601856041053),(1164,12544222869320035377172),(1165,14093884496544566927454),(1166,1053962173263708200),(1168,36573991003988746660413481),(1169,14093884494345543311407),(1170,15237830327094399754299),(1173,118779396932022974044848134),(1174,10920981429183024775176),(1175,545000432608149563),(1176,10330573028833030774791),(1177,134151425695891),(1179,56829486763040181729826283276793995346),(1180,549494683097964556),(1181,1080992568060772464),(1185,17114259622),(1186,9003074083389556687011),(1187,36875964154928629092597780),(1189,886458763938100011655152197673),(1192,115457101795695841719967806),(1194,693273020434100502167801700360),(1197,954829647429402649),(1198,195720251220009),(1199,1144003376062832766),(1200,139646433435767),(1201,2576145825246207174060566898851862),(1205,136351455412344),(1206,134152700854420),(1207,67077793251369),(1208,881516070650809633275095195716),(1209,195719848542249),(1210,549501284329029712),(1212,549501283859210276),(1213,67076988092457),(1214,572019282465882160),(1215,4501550554418477015125),(1216,4169428086949073575977),(1217,108203214782563297027153967),(1218,761199056936648728),(1219,140754200477912),(1221,107603253144056433667268709),(1222,135252682399910),(1223,25994524856629262324645892),(1224,14056968488198980911154),(1225,12214820918),(1226,8053514291),(1227,15532703507747539714084),(1228,2580791),(1229,314473646385435442063679873072),(1230,1720444883154165822),(1232,69827109421112),(1233,1657386792662114352),(1234,14093884494345342271579),(1236,65288709594695617777688712),(1237,6004246889530259765819706058080260),(1238,1153058408100192409),(1240,1603349094557589572),(1241,4501491991129237397529),(1243,25503236188),(1244,17114800344),(1246,572019282331623472),(1247,170982179258424),(1249,206716307038264),(1251,12544330956260780974100),(1252,972864940955304072),(1253,7969817686545936883848),(1254,69825767161892),(1255,69825901404196),(1256,13872496543862190702617),(1257,36573990994974398432567332),(1258,208915733028965),(1259,1116983427096051752),(1260,14056991003448674394150),(1262,4685981958111746555942),(1263,1157562007659872340),(1265,4501460465931845804057),(1267,1612353545167495235),(1268,141303955193942),(1269,17114800341),(1270,572019282465824816),(1271,14093884482798926389303),(1272,549487538889990169),(1273,572019281996062768),(1274,1144007225158811774),(1276,1080989815724458096),(1278,604180029024783576819332604005),(1280,65288746551235259491606676),(1281,65288709635229113935610001),(1282,2039931),(1283,1603372184637333605),(1284,1878063173933506596),(1285,7221142000138055968125995964997730),(1287,195720318328899),(1288,572023679639814200),(1289,14646958014196714102818),(1291,65304613132084923109252828698909917188),(1292,12544231877068844466196),(1294,72543408219520413025321072),(1295,855784546259722390),(1298,1117009816449097848),(1300,1414200106143932451),(1303,671103421197770837),(1304,549492486692315161),(1307,229254013558809),(1308,122610379292876),(1309,16442654820),(1310,131957302051037),(1316,756671263824740377),(1317,15906668763),(1319,15532703507747539714089),(1321,25502294108),(1322,108203214796074094030086185),(1324,13872496543861519613977),(1325,7221384605553904215354451765305366),(1326,25703735393),(1327,9002984002601855647881),(1328,136905304703076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395780,get4 s2395780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c14e86030cd9 0x257420b830b003a 0x12d425781b103b2 0x1a1c33a85d9107a) (w 0x1974527808b0d22 0x7ec0b2850908de 0x1d1200ec2431302 0x5944bc41bf837e)) (q (w 0x1e6c22981a30e26 0x6fc3d08a050f3e 0xe742aa838a837f 0x47447285a70cd6) (w 0x134c2688089003e 0x57c172841712fa 0x25ec49c82c712ba 0x11bc0b281fb12de))) (q (q (w 0x7e35285ef0a6a 0xa0ecc44d037d 0x1d12163c3e305d2 0x114438983950c2a) (w 0xe0418c81470796 0x14921cec79b037e 0x217c41e86870456 0xe740ec87a10a0a)) (q (w 0x1144389439d8f36 0x1e121cec1bf073a 0x11440df4555842a 0x11d442d45a78e26) (w 0x169c123879b02ca 0xe7437b81d90f42 0xe7632c871283b3 0x6fa1f7c50307dd)))) (q (q (q (w 0x39a0dfc1d9033e 0x3640f540e78486 0x225401440d984ce 0x169e1ca83e483b3) (w 0x160a2fdc443037d 0x12e4099460388f2 0x1e8422381be8973 0x198629d896e8cb3)) (q (w 0x1d12336c1a1037d 0xd7447c46778a76 0x1a7418488170796 0x19b43a281570cc2) (w 0x198632c85fb0f3e 0x1bdc12386770fbd 0x19b42828661028e 0x17ec3cf865908e6))) (q (q (w 0x205c11588f88cc3 0x19b43a281570d3a 0x19de2fd879f0cb2 0x28f417585710cbd) (w 0x23fc42784eb0d66 0x147c42586f70fc6 0x1e8c123821504d2 0x26f43ef872d090a)) (q (w 0x1d1429d86630e86 0x13f40fd86770cc2 0x11cc3368505037e 0xbae32c85fb0f3e) (w 0x1c60f380710101 0x6fc175844b0e25 0x105c24884b4837f 0x18720f3c5cd0fd6))))) (q (q (q (q (w 0x51c07d42eb9106 0x88410b82ea896b 0x13fc06184cd1266 0x51c1b2802885d7) (w 0x14ec1bd80fb0f5e 0x229c02c80c30ea6 0x1256274849489d7 0xbac4fa84df09d5)) (q (w 0xbac22987cc85d7 0x1fa441e897085d7 0x114c4b087cc89d7 0x3ec1f380848ae3) (w 0x11d42a843e79392 0x21e4330c6870ff6 0x114c3e6844b0f82 0x1ebc17587a30746))) (q (q (w 0x1984292466d8702 0x15c422987cd0746 0xbac3d1844b0f82 0x19863368059096a) (w 0x198405589c70f5d 0xbac3d184530f9a 0x198617587a30752 0x15c422985250f99)) (q (w 0x18cc33087e90d0e 0x114c3e682eb0f46 0x15c60ab875285d7 0x1a1c3fd88070ea5) (w 0x114c3e683010c67 0xc0617587050e76 0xac27c85f90a61 0xdbc1b687cd0cc3)))) (q (q (q (w 0xbac382830106ba 0xc042e387a28603 0x19b61b487ae8603 0x231c3f046778e0a) (w 0x1f2c23986228d07 0xbac38283010f9a 0x1a6e3a9853b0e76 0x1c14122872b0d05)) (q (w 0x1f3433b87530e76 0x1f02180c2eb0602 0x1a6c1808475088a 0x232c1a987ca8603) (w 0x1cac12287dd02ae 0x114c39d87050f9a 0xc0617583010ea6 0x114c3e683710c71))) (q (q (w 0x1c14168869d102e 0x11443e5444585d6 0x18e2222c4450cef 0x19b40ab869d102e) (w 0x1d4c33b82eb0e0a 0x1ebc22789b28c73 0x20b42e3865906ba 0x18e43e684f90bf2)) (q (w 0xbac382853b088a 0xb3a175c7530602 0xc0627f801102fa 0x2dc14d8a1902cd) (w 0x111624b84b082cf 0x113e1a981470505 0x3ea2e3ca5d1339 0x4f231cc05906f6)))))) (q (q (q (q (q (w 0xe0447d42018402 0x19b618c83ca8cb3 0x2ec50e467782fa 0x1aae1fb87bc8d37) (w 0x1abe19782a70521 0x1ade0a2831b0005 0x21235dc32f0521 0x150a09fc145027e)) (q (w 0x1afe0dd80a900a6 0x89a360c52307a1 0x1e7c3cd822788d6 0x149434387fb0262) (w 0xe04228844b0a0a 0x4c6191835d06f6 0x1b0e0c787ed01e5 0xce4243848d0769))) (q (q (w 0x1fcc31483551212 0xb4434b869d0c62 0x1f2404387bf0746 0x35c22880850896) (w 0x5dc0c986c30192 0xe0402c800506ba 0xe1421c86e30ede 0x20dc41783210646)) (q (w 0x9ec0dd40058262 0x882002c059000a 0xc1c0f584d901d6 0x9ec0dd8053086a) (w 0x146407a4131842a 0xc6a13dc13d0876 0xb601682bb0d82 0x21401d863708a2)))) (q (q (q (w 0x16407c89cb01aa 0x9ec09e818f0646 0x154c00281310326 0xd5602c80f8860f) (w 0x140988193027a 0x18841b28962876b 0xaec49d844b0636 0xb5416982c908a2)) (q (w 0xc8c05f803b051a 0x324183818f02ee 0x1413d80eb01aa 0x64c1da80d7010a) (w 0xb430e42c98262 0x1bfc32f402d8076 0x2ac05f8621002e 0x149434387fb0fd2))) (q (q (w 0x1a6c1138620817f 0x1a1c3fd80bf0096 0xb415983650a4a 0x14140c7844b08a2) (w 0x35c04280d50646 0x4f4164835501d6 0x14098819304f6 0x77c0608796805b)) (q (w 0x21a415980d50c6e 0x1ebc19185050156 0x9ec0c782c9005a 0x85400281310326) (w 0x1e9c1d289dc805b 0x27a416d84490f5e 0x12e19187ad0ae6 0x2fe252845307a1))))) (q (q (q (q (w 0xc841be871b0c49 0x15e434d89df06be 0x2fc3f6851b0156 0x854016804b0a22) (w 0x5dc0c7819304f6 0x12e19180050262 0xb402582db0fd9 0x4c40c7819304f6)) (q (w 0x64c13d895f000a 0x12e0028131031e 0xb402585730fd9 0x4c40c9818f04f6) (w 0x9a44474005800a 0xb6002821504e2 0x3e43df855d106d 0x6ec11982350896))) (q (q (w 0x8540a18205111e 0xb43e68059000a 0xac441b404b8646 0x2a610080a8817f) (w 0x272c01680bf0f99 0x35c13981eb036e 0x221205fc0a90102 0x1494342895f0776)) (q (w 0xd7405f80eb8a22 0x5dc0db89cb01e6 0x9cc06b884703d6 0x2a401683230102) (w 0x23a41b280ea817f 0x63c21a82330096 0x2fc35f828302ee 0x2a401680050646)))) (q (q (q (w 0x223c042404b88a6 0x148205fc0d70466 0x1435f808104e6 0x64c00280be81d7) (w 0x24143b440bf81d6 0x1f2c3e4874f0a4a 0x4c6288824f08a2 0x81c3e582b10f3d)) (q (w 0xd741bd81310506 0x12c02c845301f2 0x2fc00280a9005a 0xe0407c402d8646) (w 0x6dc2a1404b80b2 0x3ac054800500a6 0x2fc016804a800b 0x30431b402d8152))) (q (q (w 0x77c3cb40bb8176 0x3ac0c780bb0702 0x1407980ab01f2 0x141401680a9017e) (w 0x3e4016882f0646 0x1605480bf000a 0x275a016c9030795 0x114c0d2800509be)) (q (w 0x2ee0b580048153 0x2fe0a3833b01f5 0x2342060c16f0009 0x207a075c523112a) (w 0x140a3804b01aa 0x3ac504868681e7 0x2a4002815b0646 0x1e5c3cf879b01e6))))))) (q (q (q (q (q (q (w 0x3da075c4510896 0x1482075c0eb06f6 0x11444c540f384ce 0x3de0d288810c42) (w 0x14ec1d488c31005 0x3dc326873f08ea 0xc84440862107ee 0x56c0d280c10c6e)) (q (w 0x3ac1918505000a 0x1605d84df0152 0x2ee19382650a61 0x13ba060c4ff12d9) (w 0xb2075c10101fa 0xab446e402d828a 0x1de40a282fd01f2 0x12143a140f7810a))) (q (q (w 0x2a6054871e8263 0x3020a1c3230e3d 0x112c3df416b944a 0x7c40b7c7c913e6) (w 0x6e44c641b7840e 0x99c0db87cd0a3e 0x6de0a1871f0102 0xe542208a1313b9)) (q (w 0x5bc46481fd03ea 0x114415c87bf0f92 0x36c08b82b5083a 0x50c05482230dc6) (w 0x13940db871f0376 0x15c21a411789b2 0x117408b884702df 0x6dc38f81bb0f9a)))) (q (q (q (w 0x212208bc14d0022 0x45c0e4807f01b6 0x13640ac8221018e 0x44004812709ca) (w 0x250c10a871f0152 0x212402b8084822f 0x9406380d90146 0x5bc4c6402582d6)) (q (w 0x45c012822109b2 0x1c7c0db80a90376 0x15044a34025842a 0x278a06cc5c30752) (w 0x2d406c411786c6 0x2a438183630642 0x5c43df89430f9a 0x36638f80250f5a))) (q (q (w 0xcbc1ca83a50601 0x170c2a084751182 0x1efc1fb80d90f42 0x940ad817113ae) (w 0x1c7c0a189430f9a 0x36611e8156804b 0x8ea093c9d913a9 0x13cc273832f0246)) (q (w 0x53632a82828247 0xacc0a6416f86a6 0x30447b87a0829b 0x25e434e815b0c52) (w 0x28ec43540c18b82 0x170c29d80c10f7e 0x2a438187ad107e 0x50c38f821510d2))))) (q (q (q (q (w 0x1c7c22880770f92 0x1e8429d8a3080ef 0x1eb44eb816b0b86 0x63c05487030ade) (w 0x940c9814d0a3e 0x1dc38f8269036e 0x1e841b189f080ef 0x1eb43e6853502d6)) (q (w 0x1dc0c780a90e06 0x940da871f004a 0x9542e140258e3e 0x17410685ae80ef) (w 0x158c31740a980c2 0x126c32a816f07d6 0xcec0a540c186a6 0x1794328801e8287))) (q (q (w 0x275434b86a30d3a 0x14d4253899a803f 0x5ae35783468297 0xc120c7c0810299) (w 0x3ea0dac44f0aaa 0x1e402a80f70ffa 0x6d207bc3210702 0x84419241b584d2)) (q (w 0x6e6284880c836f 0xf120e4c509102a 0x84404e41eb8586 0x6401081ac813b) (w 0x861d288d68033 0xa100c5d10881 0x30c31c42058632 0x89e46f81ae8423)))) (q (q (q (w 0x6ba119c17d0bf9 0x20f44d841af8bb2 0x149c23586870fbe 0xa9c062834a846b) (w 0xdcc1a2423d89fe 0x142412289d084cb 0x30c02a83e684e3 0xa9e19780de84f7)) (q (w 0x12b2156c3810969 0x9439c42b987a6 0xb0e0fe887a804b 0x61a00ec17b0039) (w 0x7844c1417b83ba 0xb4e1db89a48593 0x15fa140c4f70501 0xce216ac3f7052e))) (q (q (w 0x16142ac430186be 0x17640658046860f 0x974338867b0bce 0x7ec1f684af04b6) (w 0x122c0bf851308e6 0x96e3048440808f 0x15220c7c377031d 0x95443a425d8742)) (q (w 0x1a1432e4325841a 0x4fe09f80028673 0xd1e0a382b30505 0xd56281859310ad) (w 0x1be159831900dd 0x52a1afc473095d 0x12ac21d414b88d6 0xf0c14943639406)))))) (q (q (q (q (q (w 0x996132828e8527 0x15421bec9951161 0xac43d643b58ff6 0x179405481d48787) (w 0x154434b86a30bde 0x27bc3d643d384aa 0x266412543e78d4a 0x14d4106825510de)) (q (w 0xeec1b3823e87db 0x10c211fc535026a 0xf9c34b443b8632 0xf8a1f3c8570b86) (w 0x120c52a444986ba 0xefc2be83fd0eb2 0x122c187830b0776 0x97c2e4813a87fb))) (q (q (w 0x120e32785248277 0x19fa09fc319027d 0x62c4d5448782fa 0x12360fd89a28317) (w 0x24420e4c2430391 0xd4437c42bd857a 0x179c3f988010856 0x90c28485270d0a)) (q (w 0x132c47844a782fe 0x12ae0e483a50486 0x138c30f44b5894e 0xb7c04981d70622) (w 0x11cc40784ad095e 0x12d435884430e02 0x173444b822d023e 0x1a1434684d30bce)))) (q (q (q (w 0x1bf4253852b0392 0x5fc1218509057a 0x6e00d898e8127 0x1fcc342850914b1) (w 0x11400c8954823f 0x181c305858509c6 0x75c067859b055e 0x5fc2ec80350036)) (q (w 0x24ac303401b8486 0x6c07182af035a 0x10ac4a5803507fe 0x32c40089e70372) (w 0x1a442f387f30bb2 0x5fc12185090d0a 0x90c28485270126 0x47c45588008037))) (q (q (w 0x90c28480d106d2 0x6e049801b02fe 0xd61218509137d 0x30c2ca81730695) (w 0x1e5c152804589f6 0x24441b5835d0f4e 0x182c2dc82290136 0x6c070842b055e)) (q (w 0xd940dc84d30a12 0x90c19c87f30956 0x1eba01ac03502fe 0xa0c3a380e70972) (w 0x1fcc4a5824f028e 0xd419c85e70486 0x1eac01a83530036 0x30c21780be8127))))) (q (q (q (q (w 0xd8403785fb0506 0x14ac306861306ba 0x90c11187f30d0a 0x6c0a383530a12) (w 0x23d42a7409b806a 0xc641a9806f0182 0x30447787c08183 0x20041a8852a8183)) (q (w 0x1a5c34e85e7102e 0xe0421d83950182 0x6e4488842b0996 0x90c0bf80930136) (w 0xd4c00d81470a12 0xaf43de409b806a 0xcbc4fc409b8136 0x30606182ab1086))) (q (q (w 0x8b406483c101e9 0x1a1c26985e70fd2 0xd8429581c90d0a 0x5fc1c080c10f3e) (w 0xd40a385090486 0x26c04984430036 0x26e0ff81968127 0x30618885a3044d)) (q (w 0x149a067c1fb0125 0x90c28485970d1a 0x12cc17080c081c7 0x1a342e6809b095e) (w 0x5fc12180cf0cba 0x24c01a801b01c2 0x90c071892d01c6 0x53200dc09302fe)))) (q (q (q (w 0xd603f826d0606 0x24e07c80a301f5 0x153c0e781cd0351 0x17c43fd85970492) (w 0x5fc44b85e90bda 0x125204dc53b041a 0x152c2a684550756 0x1fec0ab853b0d5a)) (q (w 0x179c34a889b0d0e 0x14ec342892502fe 0x1424121801b0446 0xa1c14584288147) (w 0x142405185268183 0x5b401740cf8486 0x38e29e8950805f 0x191c48c810907b5))) (q (q (w 0x1a1c347811b0fd2 0xedc28185250d0a 0xabc0c3842a81cf 0xd2a07cc6090ba2) (w 0x1640dd4109851a 0x6340e38158823f 0x63c22f414d8816 0x1eaa0b6c2690ee6)) (q (w 0x1f241b788af0642 0x1d3c002870108a6 0x1f220c3c79f0e6e 0x5b20c7c4530eaa) (w 0xbe4312416d8566 0x1c20cbc24511ee 0xfac1a383e30fc6 0x1c60a382b30582)))))))) (q (q (q (q (q (q (q (w 0x24c038837701bd 0x51c02c804b0702 0x14ec3d581970e02 0x88c3cf84530f92) (w 0x1c63a78187041a 0x24ba0cbc53b0041 0x1e7c3a7807106d6 0x114c3e481870a12)) (q (w 0x1e7c1b0818e80e3 0x150422987c90a12 0x1d3c0c380710f96 0x45404882e6831f) (w 0x162405b829908f2 0x34c02f88210306 0x18fc2da84e904be 0x4041e2863d0c76))) (q (q (w 0x156c018845701fe 0x92c08e825707d2 0x1a942e28817064a 0x1a7434f85e70bde) (w 0xea440386970d46 0x14243cf876b0dbe 0x150410684530f92 0x61c03887cb04aa)) (q (w 0x1eaa018c18f0e9e 0x1f2c12a80310b8e 0xc8c3a7818700e2 0x43c3fd88ee8063) (w 0x17e43783ed0bd2 0x50c38080d10f55 0xc43a7805f0192 0x16405f405f8156)))) (q (q (q (w 0x2ac02f82450e02 0x17e01884530f92 0x86400b817d0479 0xc427f8405099a) (w 0x454047813a80e3 0xf4c08e8257048a 0x95402f88a50152 0x194443e83a70f96)) (q (w 0x1a742f786a50b8a 0x13542a786970d46 0xb3c1a58395075a 0x14243b586df02fa) (w 0x14ec22987c9041a 0x112c46d87bd0e9e 0x8840ad8405099a 0x17e01884ff00e2))) (q (q (w 0x30c38082451149 0x1f2422587bd00be 0x17e018874f08a6 0x1ef43d5836906a9) (w 0x1c0422987c90896 0x1cdc0b687cb000a 0x17c39b821500be 0xd74122819680bf)) (q (w 0x5c441823d0e02 0x138402f80310e9e 0x114c3e484a109e6 0x85c10c82150e6e) (w 0x1f2c134843c802f 0x1cdc29285030a0a 0x205c00b837104e2 0x114c3e488cb0d3a))))) (q (q (q (q (w 0xc8a038c74f00be 0x5c43de88db10fa 0x1c04061822102b6 0x232c34e865100e2) (w 0x17c018874f09fe 0x15ec1254017802e 0x149428387aa8063 0x1fec403874e80bf)) (q (w 0x1eaa02fc05f0d0e 0x17e3cf805f06c2 0xd341d486a914c1 0x5c38e8327130e) (w 0x1f2416d87cb0a6a 0x21bc51b85e880e3 0x9043d580d10f96 0x1c042e180170e3a))) (q (q (w 0x1c602f879f00e2 0x1c439b815d1059 0x17c3e484f905b6 0x1c40ae89b880e3) (w 0x68a038c05f0f92 0x23e00b871d0d52 0x24602f84470f91 0x2814048808f0f79)) (q (w 0x1c41d0805f0f92 0x1fc449940918f3e 0xbb4177834481a7 0x153c18f8912821f) (w 0x7dc106853b0b66 0x1fec41e83f708d6 0x5ae0b5834882e3 0x20a0c1c29b05a9)))) (q (q (q (w 0x1c72041c509048a 0x27c2d84187802e 0x68c22386aa813f 0x4410e81a6831f) (w 0x6a627185a4834f 0x1c843e681190be9 0x3920d6c44d05d6 0x1f02066c0cd015a)) (q (w 0x16b2072c1ad0886 0x11d430841818302 0x22fc2e041ad82ca 0x90402341b988d6) (w 0x2ee28b80ba808f 0x248a0e3c3530875 0xdec29741c98a06 0x73e03c827a839b))) (q (q (w 0x141423a85930fc1 0xd2c197817283af 0x1120fbc4fb12da 0x13ec1bd80c310a6) (w 0x85c3444045854a 0x89e29a82fe83ff 0x68a12fc6330bfd 0xb6c035427b90be)) (q (w 0x1a74328827a80d7 0x1c8422687cb05a2 0x1f3423087cd05d6 0x17e40ae853084f7) (w 0x1f340aec4f90056 0x4642ff427b84f6 0x9ec17587210f82 0x1a1c3fd81528233)))))) (q (q (q (q (q (w 0x9ec17587210bfe 0x55c01387ca82a7 0x1a1c3fd81190146 0x9ec17587210bfe) (w 0x35401740278ea6 0xcec0a181f712da 0x1cec12f87a30186 0x9ec1758721004e)) (q (w 0x9e0a9811909fa 0x17fc34387fb0ae1 0x3943e582eb0e42 0x9e13d80270e0a) (w 0xabc1eb860907b9 0x1d7416984ad104e 0x52c24e84250aae 0x1fcc35285cd0c8e))) (q (q (w 0x1a7c35083d5006e 0xe942a489dd0d2e 0x122c2858535050a 0x1522017c3f708d6) (w 0x1a7433a85570572 0x103c32686510d4a 0x14d423583f7005e 0x12b2017c48b0a16)) (q (w 0x1a7c3f985cd07fa 0x11cc1d285510d2e 0x122c28586cf0eb6 0xcf448d40a3801e) (w 0x1c543d3800f0146 0x68a007c53513d2 0x9c34b86a5044e 0x28e1d284730aa2)))) (q (q (q (w 0x114c013800f14c2 0x1dc39b400f889a 0x9c01781a280ef 0xe94007808f001e) (w 0x3e22680270a6a 0x28c3d3408f837e 0xbe013802f088e 0xbe017834d0ff1)) (q (w 0x26b4017807701dd 0x1134070800f011e 0x3b2007c0270a46 0x1fe406180bf056a) (w 0xe1400782db037e 0xbe19a8090801f 0x2982029c05306c5 0x56c0d54077889a))) (q (q (w 0xbdc38c408f8086 0x1dc0d1844708a6 0xefc22c4077804e 0xb2416984af0396) (w 0x246c3ae803913ce 0xfdc245887d10da 0x19442e681a30a16 0x1a7434f87f30d4a)) (q (w 0x11bc29a825d0d2e 0x7c42eb80d88073 0xb6c29189ed0b86 0x51c035834d0916) (w 0x1dc00780270072 0xe4017800e8073 0xe144dc400f889a 0x23dc38a402f801e))))) (q (q (q (q (w 0x1a74314802f0dd6 0x61c23983a10aa2 0x3a01cc71f089a 0x23dc375806b8176) (w 0x14ec2a7869d0c52 0xe42e187150752 0x113427c818708e6 0x1e3438a40398e3e)) (q (w 0x61c529869d102e 0x12ec09940778752 0xacc18e83eb0506 0xddc1c080028147) (w 0x28c1598283060a 0x40407e81a88147 0x924125854f037a 0x2ee29d85f30d3a))) (q (q (w 0x2ec314863501ed 0x93c13683eb010e 0x14241d486b50e16 0x28c38a8361041a) (w 0xe403b81b50e0e 0xc1422740778e12 0x20cc1b087148147 0x3961d4853b0a06)) (q (w 0x9a076c4430e31 0xe4418807701ca 0x76203bc6eb0e12 0x14ec29183350a0e) (w 0x141401440e58e2a 0xe407280768053 0x87c38a40778e12 0x14ec03b836f016a)))) (q (q (q (w 0xe601c87090752 0x1a7440b88790e29 0x5f438483a510a2 0x15da03bc0390e26) (w 0x30c41880fb00de 0x75c0cf406f8dd6 0x1bc38a871906d2 0x21e2037c5750886)) (q (w 0x1bc465869d102e 0x1c2401c871300ee 0xa5423a88a280df 0x30c022834b0e32) (w 0x1bc38a40e589fe 0x30c52486ea80df 0xfdc4e6815b12da 0x13fc221871903ae))) (q (q (w 0x9c38480390e26 0xc7c07240ef80de 0x1a7426b86eb0ca2 0x11d442b83f70c46) (w 0x1dc29d80390e26 0x83403780270a06 0x3bc38380ed0e12 0x5d40d0406f833e)) (q (w 0x1c4c02286eb048a 0x1c24239853b0072 0x22ca076c06f030e 0x1cc1d5830d03fa) (w 0x4042e785d309d2 0xfc451480e30312 0x72412a811d1042 0x179c23986b50e16))))))) (q (q (q (q (q (q (w 0x55c34b86a50bde 0xd2071c20d0a12 0xd6153871510f2 0xa8410b87910829) (w 0xd411e834b0c2e 0x1dc06480e3004e 0x30c0ab869d102e 0x14ec31186eb01a6)) (q (w 0x1bc0c384730e12 0x1c4c27f870701da 0xd9438a40358072 0x142444680350286) (w 0x1c6431186eb0186 0x1c1c384853b01da 0x1c4c037818708e6 0x167407240358072))) (q (q (w 0x188c375803507ee 0x142410680ed0e32 0x14ec01c87130e0e 0x194434b847300ee) (w 0x61c38481570d3a 0x281c38c403580de 0x1bac061804512da 0x38e27f88f906d2)) (q (w 0x39610a81cf0835 0x394375836911a1 0x1c4c01a871501c6 0x205c32880770072) (w 0x61c38481570d3a 0xd34140403580de 0x9541dd80d905b6 0x802037c47310ca)))) (q (q (q (w 0x5ec0ee81fd04b2 0x27cc0b0806f01b2 0x111c38c8979024e 0x61c0d1853b0d6a) (w 0x27ac0138715089a 0x1c7c01c87130b86 0x6f40754035806a 0x104201cc2490496)) (q (w 0x1cba037c3f908ce 0xdbc4ad407786d2 0xe1c09081ea81c7 0x246c47789e708e2) (w 0x14d428e848b1342 0x8540b640eb8a0a 0x91c12287150e5e 0x270a076c36906e2))) (q (q (w 0x12943a380ed07b2 0xafc1e240ed86d2 0x186c31e81210622 0x1a9407c891b0eba) (w 0x7f40fa86970fe6 0x11cc4de89750a96 0x3be111848b0a6a 0x1fcc35287fb01d5)) (q (w 0x3ae4e186850d0e 0x3ac1b482450e5d 0x96a075c36906e2 0x246c3ae82af0242) (w 0xffc3f986a5084a 0x7f40fa86970002 0xbdc4de854b01de 0x141429a848b08e6))))) (q (q (q (q (w 0x3b607680268003 0x61b483710002 0x600080eb01d9 0xf8418a82d90cc9) (w 0x3961bd80e481d7 0x1902069c4ff01a5 0x3b64b588f3120e 0x135a077c1170f59)) (q (w 0x3ea07bc515041a 0x1561c08055028a 0x1e9a073c39701cd 0x26442a540f98a0e) (w 0x2d409a81148233 0x1dbc226876a823b 0x1c0c22687008267 0x5161ba80268287))) (q (q (w 0x52e371844d0dbd 0x3a006c33b0019 0x85421e400f8c56 0x5b627e86b282a7) (w 0xb3a0bac6bb0945 0x137424c417b89fe 0x6a61c086b68313 0x12220dac4fd03fd)) (q (w 0x84c0a741c986da 0x72e12389d0829f 0x47209fc381027d 0x14003411d8746) (w 0x63e226818e800f 0x285a041c3690105 0x140c24141d9845e 0x7ae28f802683bb)))) (q (q (q (w 0x9a0fac545004d 0xe6c01341ff8a8e 0x84e2b980268403 0x9a10fc575004d) (w 0xf401342278ac6 0x8be24d8026807b 0x9a124c561004d 0x1024013425984d2)) (q (w 0x976137802684b7 0x9a12fc26b004d 0x127c013426984da 0x9b61e3802684d7) (w 0x9a137c2b3004d 0x15ac013427b86ee 0xa662b38026850f 0xf3a013c569004d))) (q (q (w 0x154c1e8429b8aa6 0x36612a80d88543 0x6b2155c3210601 0xeb432242b3872a) (w 0x70c2c284928573 0x95c1928a2907d2 0x70e12a85ef0d4a 0x8aa12bc34f0a51)) (q (w 0x14d4363422b86d6 0x1c7a15ec7ad0286 0xaf215fc5c30136 0x1baa164c44d094a) (w 0x1bb2167c243048a 0x1e02167c2cf11da 0xb4e48e828f048e 0x67a16ac2470069)))))) (q (q (q (q (q (w 0x1bbc16cc53b0d52 0xe5416a86eb0dfa 0x1c7c16c85c285bf 0x11341ca82df0f7e) (w 0x113417782d308f6 0x7ac12c802685b3 0x14ec480883285bf 0x1c0c37b885d0dde)) (q (w 0xb641d6844d072a 0x1ce416482de85c3 0xd4c38f87a10482 0xe3c1d682e105aa) (w 0x118c22682d9071a 0xb661da88588593 0xb8628185351065 0x4b60a3812d0145))) (q (q (w 0x106400180f112d9 0x10d4139831d0132 0x3c627e8353028e 0x3c405180d70259) (w 0xe44525816d00ce 0xbbc51c82ef0762 0xc7414d800281e3 0xd4c12c843504ce)) (q (w 0x1402096c33b028e 0xcec09680a301ae 0x3c60a380f1075a 0xec2096c0d70475) (w 0xc1c681290a02 0x28c25f8381028e 0xb9e1a982ef089e 0xd4c03f812b027d)))) (q (q (q (w 0xbb61c082c885d7 0x13fc1538a5f017d 0xe341d880c30a02 0xbbc17683190006) (w 0xb9c175814706a6 0x1df2078c2c901e2 0x1bf2153c1ff03ea 0x114407842c9939e)) (q (w 0xb9e117828681e3 0x964141816f0706 0x97c042416f86a6 0x9143c042eb84d2) (w 0xbb61d685bb051e 0x42217cc6c70f59 0x2c00a80130522 0xeb419d80c309fe))) (q (q (w 0x4e17787e48017 0x1efa084c2bf0e71 0xd429a89a10d52 0xa461a9844d050e) (w 0xbac21a89a10211 0x118c2268291049e 0x3c41ca83830292 0x110c25b8451033e)) (q (w 0xafe1d6829a8523 0x26c377850d0e8d 0x264c354409b82fe 0x4240e7809b0e66) (w 0x4ac15f816f05d6 0xc1418035049e 0xe5422684bd0522 0xc640cf835301e2))))) (q (q (q (q (w 0x26e0be844308a2 0x4a078c20d0105 0x1952009c4430136 0x9d41a9838305ce) (w 0x7ac12e82988137 0x4ae20385268213 0x13041c6829b044d 0xa0a009c0130006)) (q (w 0xa620b7c25904de 0x82a12ec03d043e 0x97414c828304b6 0x82410f828284eb) (w 0x15ec2c384228523 0x86434542bf84a2 0x16fc2964217842e 0x7ac14c40e981d2))) (q (q (w 0x16e4114421984b2 0x83e303860b041e 0x10a426983ff0b6d 0x27400c820f055e) (w 0x1a442f387f30bb2 0x90c0bf852d0d0a 0x51c1a980028033 0x14941ca8448813b)) (q (w 0x84c0158530841f 0xde40d184af0916 0x1e6c47b87a68453 0x173401786fd0452) (w 0xb4434e869f0c52 0x1c640fd88db09f2 0xbe22687bd08a6 0x146c1a680470e65)))) (q (q (q (w 0x1ef43b186d70056 0x14ec3634047889a 0xa043cd87a70e96 0x13e403586fd008e) (w 0x113446d84530e32 0x198a017c02f05b6 0x8fc3d3404791b6 0x1efc014815280d7)) (q (w 0x91c4784029805e 0x96401487190453 0x205c138873300d6 0xdc41d288cb0d3a) (w 0x1d2c29d802f0f7e 0x141c46d87de8053 0x1efc13d87a7060a 0x236c3a1406b805e))) (q (q (w 0xa1c242803d0f7a 0x19540b781f100d6 0x7ac12c898d033a 0x8841b980c684e3) (w 0x1ec0a883e50012 0x1d418b8655034e 0x136c0fa82a703da 0x263410a82df050e)) (q (w 0x1e6a03ac1eb04b2 0x29c1e4838302f6 0x36c0b786e70022 0xecc13d806b0f4e) (w 0x14ac342863100ea 0x69412382710a0a 0x14ec070802f0f7e 0x8ec06480290e96))))))))) (q (q (q (q (q (q (q (q (w 0x460f5821504b2 0x1ef446d8131050d 0x7c4040820704f6 0x1c640c9865502de) (w 0x9640f5898d0022 0x46014874b0a76 0x1fec0ab84510f79 0x140c3a585250d0e)) (q (w 0x4438c802f0f7e 0x12140ee406b8e66 0xf8413e83b30982 0x236c18c817d0cee) (w 0x1a0c1ca879b08c6 0x1ac12388d910aa 0xbc3df80110a06 0x1ccc014874b0a76))) (q (q (w 0x441b487a68023 0x1e9a008c02f0f7e 0x1144035c8db1116 0xbc3df853b0e32) (w 0x8b203ac74b0022 0xda4068852b0fee 0x67a053c2450a12 0x1d2c106822d02fe)) (q (w 0xda445587a701a2 0x11c12285090f4e 0x1d401787bf0e96 0xdc40cb40118022) (w 0xbc3df82450a12 0xd4c29d806a808f 0xbc3df8011008e 0x54c38c40478e96)))) (q (q (q (w 0x14942938001048e 0x140c3de80470e66 0x21dc34e881704ee 0xbc3df835311b6) (w 0x46008802904de 0xa6242801b0079 0x1efc3a580cf033d 0x9ec0514047805e)) (q (w 0x65a035c21f050e 0x35c051807586ca 0x9640f5823b0f4e 0xbc3df80f9042a) (w 0x31e00886fd0e96 0x113c3d383650041 0x14ec01787bf01f2 0x81c00886fd0e96))) (q (q (w 0x31c39980470e32 0x3e403a87a68043 0x1d63a5802f0f7e 0x1d418e83810059) (w 0x1c64103802105d6 0x87c0638733008e 0xf92010c0110dfa 0xbcc17884c1044e)) (q (w 0x1c642b6800700ce 0x1ccc104831d0486 0x1efc12c82eb04d2 0x1e0a3821f005e) (w 0x1ccc10a81eb0259 0x121401e87190036 0x113c03580a3040e 0x1e003802f0f7e))))) (q (q (q (q (w 0x1a7440b88790f4d 0x84003874b1196 0xbc3df80110dfa 0xbc43c87be800f) (w 0x1a7440b80218f4e 0xd8447e402d846e 0x3d43cd80ab0642 0x71c1c083950a02)) (q (w 0xbc3df80070a6a 0x4437e8203027a 0x1d4094813e80eb 0xc14003802d0f4e) (w 0x9fc00886fd0406 0x31e1bd81ce80eb 0x1bf403a802d089d 0x1e9a016c0070022))) (q (q (w 0x232c34b86a50ec2 0xb412780070a6a 0x4c1e540078e96 0x9cc18e83810027) (w 0x11c399843504ce 0x1c0a38353005a 0x1c62003c0110dfa 0x552003c00708a2)) (q (w 0x10d44b6848b03d6 0x13c27f80e50c42 0x3ec3cd80d500aa 0xd741b0874301ea) (w 0x1c6429287a703f6 0x1bf40a380f9000a 0x205c29d88db0022 0x1efc3a581570d3a)))) (q (q (q (w 0xb600387bd005e 0x1ccc33186590e31 0x1c46d874b005a 0x1bf40a3802f0f7e) (w 0x271c3d3402d8022 0x1ef4529869d0c52 0x2ac01787bf000e 0xb4061879b0752)) (q (w 0x84008c0110dfa 0x1c3de801105f6 0x460a282de800f 0xa02010c2eb004d) (w 0x4fa016c26f0056 0x87406d402f84f6 0x19540c988490472 0x96400281eb0282))) (q (q (w 0x5941d4864a808f 0xbe03f802e809f 0x124034808d0889 0xb62034c59f0cce) (w 0xd84283807588d6 0xdcc005408d8752 0xe044d4804a8017 0x43c240404b80b2)) (q (w 0x8d41428022819f 0x3560fa828e8047 0x108a07cc19f0f91 0x94409d85890162) (w 0x4a60a782530af6 0x106c0cd87ed00a9 0x4a439c8215131a 0x105c14b8039049e)))))) (q (q (q (q (q (w 0x1944393816700de 0x17bc2e285e50c52 0x1a5c351869d0402 0x170c29d854f0d52) (w 0x1c0c0b284751186 0xea4371876f000e 0x170c29d80ee8073 0x57438f87a10072)) (q (w 0x1560168039800e 0x32077c0d10f59 0x20f41598417052a 0x37a006c47502ca) (w 0x9bc0f8828304d2 0x2c3494129828e 0x2e061833b03ea 0x5fc10082eb04e9))) (q (q (w 0x4a40d5800b018e 0x3ec021800d0baa 0x88c28080c301a6 0x1c38f816504de) (w 0x36381833b028e 0x140406181e51401 0x7ac12c8283131a 0x51c19d800d0e72)) (q (w 0x15401c826f0e06 0x3ee127837c801b 0x2b419480ff0141 0x10042e1820d084e) (w 0x179c2f285d90e4e 0x1454120864d0cae 0x17a415983ca8143 0xbac07d81490636)))) (q (q (q (w 0x2b60be824104de 0x214147831b06b1 0x9b413d81450caa 0x9bc14c802704b6) (w 0x99207dc17d0402 0x3ec27681ff03ea 0x28420b8295015a 0x3bc23a81650ede)) (q (w 0x3e40be84ff0f5a 0x133c4bd40a1800e 0x5fc32685e7045a 0x2841fb851310be) (w 0x1c38f824101de 0x9ec01e82868143 0xa0c3f880db0606 0x674512865512da))) (q (q (w 0x263427f826f0336 0x85412c81eb0476 0x2b41fb897a815b 0x28439c85c30a76) (w 0x15438f800d01c2 0x4a006c0070072 0x9b449d4039863a 0x12141b983ad0036)) (q (w 0xbaa02ac28707c6 0x51c13782690072 0x7d413682988073 0x67c02f40a18402) (w 0x192c46185e9112e 0x9bc0df83a9035a 0x90c127816508ea 0x9a41828038815b))))) (q (q (q (q (w 0xbac06380ac8073 0x67a056c007001a 0x198c37740c79242 0x1c0068475015a) (w 0x17c0178304815b 0x6fc1d482830c96 0x1c0b2824304de 0x9ec06f402f828e)) (q (w 0x9bc02a80d30a02 0x34e19d81470446 0x22c069802900d5 0x90c284802f066a) (w 0x14aa017c00d000e 0xea40d686871202 0xd5a069c2430a12 0x36e137828704f6))) (q (q (w 0x9743c084ed021d 0x130442d82010142 0x13fc06d83c9075e 0xa1c13d8145060a) (w 0x1bdc04587010052 0x594056802f01a6 0x34284826f0486 0xa601a800708ea)) (q (w 0x3cc03d821b0475 0x13140dc402f81ae 0x19ac1f8407b8e6a 0xfe41fd806100c6) (w 0x7ec0dc893909a6 0x1c941c080390e6e 0x96439189930d72 0x59423a8029049e)))) (q (q (q (w 0x25e40504039800e 0xf2c4c981bf0b76 0x9bc3978381011a 0x3fc2d440ad828e) (w 0x1a42c287470162 0xfec030808d0066 0x134c268828b07f2 0x6fc06481ab0d3a)) (q (w 0x17040dc85e312f2 0x14cc005823b02ee 0x7ac10c8215131a 0x12bc1848485015a) (w 0x1f6c2ea86730d4e 0x59423a826f03f6 0x9ec25d809c8017 0xe0422780a300d6))) (q (q (w 0x30c05f40698e6e 0x214051809700be 0x263411d81e501ae 0x1a40f58283042a) (w 0x9bc00380390016 0xd40a38029001a 0x17448081e68017 0x55c2f1869f00c2)) (q (w 0x7ec37781b30a76 0xe642e816508ea 0x1aa2034c35d0cd9 0xa1c01e84bb0b4e) (w 0x9bc141830504f6 0xea40bd86f680d7 0xa1c27686a90792 0x8bc084819d0332))))))) (q (q (q (q (q (q (w 0x14ec03586550136 0xe4380898d0dde 0x1bac37681eb04b2 0x3413780070016) (w 0xc64009400b8052 0x4e1ae83690f56 0x8bc12d801b0e6d 0x5f402a4029890a)) (q (w 0xc6449d403980be 0x13c00e405585d2 0x1f8412c86bd0e46 0x59412389970d3a) (w 0x14cc03d404f88ea 0x1234242804f0532 0x265c42d86750402 0x91c0b2847504de))) (q (q (w 0x1cdc45887aa809f 0x274c34285e7033e 0x9bc00989210a56 0x13c123816508ea) (w 0xbac0a48269049e 0x1eaa009c25911ce 0xc143a7873701e2 0x964127804f0026)) (q (w 0x20f452d401384d2 0x14ac34286870c62 0x1cdc3d5836901a2 0x15ea035c8e7048e) (w 0x225c06583890656 0x19340fc85e7087e 0x217c0bf88910d52 0x67c106853b07ee)))) (q (q (q (w 0xda41b787470d9e 0x31c123816508ea 0x31a03dc24708ea 0x1ac03d872f06d2) (w 0x91c23a83b311ce 0x1cda035c007009e 0xa1c01486550072 0x13c137801300d6)) (q (w 0xd741024039800e 0x195401c803d1242 0x9bc03582870052 0x4c027824708ea) (w 0x85449b4029800e 0x18c441e897309a2 0x141c29586850d0e 0xe612387ab06d2))) (q (q (w 0x130409181f5019d 0x195411784ff0432 0x67c354839500d2 0x38c3a383190a76) (w 0xc14137835d06d2 0x7ac1d9803904f6 0x1c0098029009e 0x31c006800b01c2)) (q (w 0x91c23a83b30072 0x7ac0038013009e 0xe6006800b0052 0x26342ec86810505) (w 0x14ac12d86910caa 0x9bc1b485071242 0x1ae0f5824702ca 0x1eaa03dc37301d5))))) (q (q (q (q (w 0xa1c027847500d6 0xa035c26f0026 0x2484034835d00aa 0x1ac117803d0caa) (w 0xa1c16f81ff03ea 0x13c00980290072 0x2c006826f048e 0x2e01a800708ea)) (q (w 0x190a006c4530e05 0x4e1378259008e 0xbac00681490095 0x4e005827b0026) (w 0xf24381802b130d 0x9bc0098643028e 0x1eb2009c27b0016 0x45c0df402988a6))) (q (q (w 0x19a015c26f005a 0xc8c1b9803f0012 0x15c1e580990376 0xa4c02040098636) (w 0xe5405d402d809a 0x28942f584cd0692 0xb40bb81910462 0x834371876f010e)) (q (w 0x1e5427f81a5004a 0x5dc2f48230805b 0xb400b81bb02e2 0x1e540be845100ae) (w 0x45c3d084ff0db6 0x34428a820d020e 0x14ec014802b004a 0xbac12482270b86)))) (q (q (q (w 0x51400381a5049e 0x9ec06e800b0102 0x102014c01301c2 0x8040c4825b032a) (w 0xbd40a680148057 0xad4032896b02ea 0x5ea016c1bb00a2 0xb40c68a25099a)) (q (w 0x1b6c3ca8451059a 0x41c29d86c70f42 0x19843d684750b86 0x5241c183c9075e) (w 0x37401482830caa 0x2040a2800704de 0x4c070800b04f6 0x4c023816e8027))) (q (q (w 0x4e005827b0102 0x114c13781a90e05 0xa6175800b0026 0x45c3d0817d0581) (w 0x170c29d80290f5a 0x4c229826f05d6 0xb1a014c00b000e 0x9c0ff828f0702)) (q (w 0x10fc1fb82010142 0xc841d4854f0d2e 0x1e82013c53b0a2a 0x1eb42e180270422) (w 0x9bc381814708ea 0x1c0098453004a 0x9e014800b034a 0x153c34f85cd0961)))))) (q (q (q (q (q (w 0xc0f883950612 0xa1c242828307c6 0x4141c9402d84de 0xeb419682b9014a) (w 0x1ec147403983fe 0x50432a826b0072 0x5f42288017005a 0x14ec08b87a109fe)) (q (w 0x9c3d684750b86 0x4c2298029050e 0x4e005826f000e 0x14a013c35d00a5) (w 0x9c16c40298676 0x239c04683a90df2 0xa60a48028804f 0x1b6c4c2817d0011))) (q (q (w 0x9c0df802901ba 0x2623a81490102 0x14ec4c980830e8d 0x188c03b4027899e) (w 0x239c0048027111a 0x114400b400988ea 0x5140838009004f 0x93c009800704de)) (q (w 0x2c134825f04b2 0xc6c1f2402985d6 0x52400481070722 0x4c005826f000e) (w 0x97c1348259049e 0xbb2004c02905d6 0x24013402986e6 0x83c4db40098016)))) (q (q (q (w 0x19d426187fb102e 0x12141af87430ce6 0x7c4040827b050e 0x24005826f0506) (w 0xb6003846b0026 0x1a7418f86511415 0x83429d87e10232 0xfdc00086ed0dde)) (q (w 0x24040df84ff0056 0x332000c8e708d6 0x1d1c2cd8591048a 0x5a439e86bd0dde) (w 0x264c1d5869102c2 0x14e429d802b8a6e 0x223403a85250866 0xe0c1e488e70002))) (q (q (w 0x51c097846b04de 0xa401140398caa 0x9bc4808001037e 0x14e401540018a46) (w 0x1d4292843303ae 0x8e282846b111a 0x1414011835d0001 0xe4143825b04d6)) (q (w 0xb409781470caa 0x4c005826f000e 0x600580270012 0x5bc103802d002d) (w 0x60058001008e 0x2639c844d0e6d 0xb62005c29709d5 0x932009c475074a))))) (q (q (q (q (w 0x170a00bc1d3021a 0x7343d08183087e 0x103c0ad8161052a 0x1a743f9865110fa) (w 0x1b8c28982d10d2e 0x141fb87390ede 0x61c237800108a6 0x8e00381a508a2)) (q (w 0x9e282836b0025 0x21f4328869d05a1 0x9c3cb402988de 0x8c0008365000e) (w 0x101411e828c804f 0x30c26681cd1266 0x56c1ae802709fe 0x69422881870052))) (q (q (w 0x141400980070002 0x8e00380010046 0x4f4148802f0109 0x8bc013c25903d6) (w 0x170c1d286148053 0x8e01180348057 0xa1c03f81ff0799 0x96401380290532)) (q (w 0x172c42f402783d6 0x8c014c475074a 0x9a011c001000e 0x76423e4027843e) (w 0x16f43e4402d84c2 0xac2288034805f 0x11f2015c001000e 0xafc2c283f101fa)))) (q (q (q (w 0x5a40c281110586 0x1fcc2e285cd02c2 0x1a5c351869f12f2 0xb441d2853b041a) (w 0xfdc3b786e3004a 0x170c229813508de 0x360c38035001a 0x1f2404884f9005d)) (q (w 0xe632982d0805f 0x8c015800d005e 0x1f22017c0070002 0x3401782130072) (w 0x8c00080070056 0xae3ea8012801b 0x2009c3710025 0x141400380230056))) (q (q (w 0x8e0cf800d801a 0xbe01a800d0645 0x3e3e4800f0121 0xe2c2c640398046) (w 0x92c089812100c6 0x16240de844101fa 0x16ac26880b3002e 0x444393815f10ce)) (q (w 0x17bc2e285e50ca2 0x230c34b86a30d3a 0x14ec1d281350a9e 0xbc0b280010b86) (w 0xe40a1814b0266 0x10b200bc00708ea 0x1f6c47387370d0e 0x1c017800d01ca)))))))) (q (q (q (q (q (w 0xe600b802300be 0xe43808371066d 0x8c0008007005e 0x8941314017802e) (w 0x1241dc81b10356 0x4043b8824b0716 0x13a42fb829d038a 0x19bc30085a10bb6)) (q (w 0x134424b86690cce 0x57c0ed80610996 0x283c2088465082e 0x194424681d103aa) (w 0xc2c2cc85ef0bca 0x1a742ea8673061e 0x22cc1f986970d46 0xe9416887db1186))) (q (q (w 0x11bc0b2800d0002 0xbc00b81fb000e 0x360ff80d48003 0x2e1cf84770015) (w 0x4003844d07cd 0x8e1e18000802f 0x1aa401180e50f41 0xe9400b80250012)) (q (w 0x4003844d0a6a 0x8340e1400f801e 0x143c0a581330b86 0x5840e08180802f) (w 0x186c30c858908d2 0x18402e83130b06 0x127420f834109a2 0x4740e48841015e)))) (q (q (q (w 0x4cc1b680b50c5a 0x4d429a84750296 0x1a7c1d2800f0286 0x1a8c2e286970d4a) (w 0x1a84323869d0c52 0x4287800710ae 0xfdc04f843e8047 0x45405980170b16)) (q (w 0x44429f80a91452 0x143c01185c304aa 0x11340a58133004a 0x50c11f83a5026a) (w 0x1a5c35285ef001e 0x442b86a30b8a 0x7cc23e4017800e 0x4442d580b30b0a))) (q (q (w 0xe9409a815f10e6 0x171434b86a50bde 0x594393869d0ca2 0x215c35185e508ea) (w 0x8e2e180070002 0x50c0a58133002e 0x8c0c34017801e 0x52c0078143002e)) (q (w 0x140c092400f8266 0xd200bc00f0002 0x197401a40238052 0xe6072872e805f) (w 0x8c01788790df2 0x8dc34e88170c92 0x8e22880070002 0x8c11f81cb0e29))))) (q (q (q (q (w 0x8dc34e881708a2 0x40078503002e 0x196c0728736802f 0x11d402f81870052) (w 0x3c0008535000e 0x4c3804023802e 0x3c28180170046 0xd2007c001000e)) (q (w 0x71c1ca819f0d52 0x400784510a6a 0xb240004013800e 0x114400986eb02ca) (w 0xaf2009c19f000e 0x1134000800708ea 0x2200bc01301c2 0x12140f787f5143e))) (q (q (w 0xae42608a25107e 0x1954182829b1496 0xe5433b83e10282 0x14d400384750d52) (w 0xd4c00980e10002 0x114401a817d0632 0x113400b87a109fe 0x149a004c19f001e)) (q (w 0x1a7440b845105aa 0x1c004850310ae 0x25ea004c0130002 0x429a87c9031e) (w 0x4e0038009030e 0xfdc12380e50e01 0x196c4bd83ef0e6e 0x61c29a800708ea)))) (q (q (q (w 0x4c000800f00e2 0x7f418340098012 0x1d740db816102d2 0x1a941fb897913e6) (w 0x2400385c10d2e 0xc8c000850f0a6a 0x1b8c3b7871f004a 0x46c188400f8f42)) (q (w 0x183c03982c50206 0x7142ee85df0b12 0x744172806f091e 0x1c9c264815f091a) (w 0x5940fd801f12de 0x1dbc23787a1001e 0x1a8c2f286970dc6 0x1a7c2e6869d0ca2))) (q (q (w 0x14d400480070b82 0xf9c003400f8002 0x1242009c0250002 0x25d4207816903fa) (w 0x122c1fb897913e6 0x170434e865108de 0x429a8009000e 0x1c7c0098323002f)) (w 0x9c00f066a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867902),(1,9445732883617782431840),(2,12282306713),(3,1867876),(4,1867888),(5,15385039474368350691405),(6,1130539859603079288),(7,136354744402040),(8,9445858986054938247264),(9,136354743648296),(10,128657491853475),(11,125351238565972),(12,164716273791978136442775261398842099277830),(13,544996034964021289),(14,36574175462412936437637126),(15,38387564191824984863481862),(16,9445859000900962615422),(18,136347495350312),(19,72844532896801243966267489),(21,684613671733469281),(22,28317999330857995963620913615417533924396708708356),(24,8032611666265147168468104755937286),(26,1376296),(28,959350840115249206),(29,1630311),(34,15369674905),(45,756688309946753156),(56,131955623329888),(62,819750800968704103),(66,11678236816),(69,299617156988159735089160716329),(71,10921215660894338752550),(72,16107864176),(73,972865490711109768),(74,756693258285949060),(83,4464503909245218242585),(96,1612353544697438246),(108,572019281995718711),(115,4686017983609559515221),(116,36573252922523626684751877),(118,74961850190595973723488376),(123,127243943961394303509946423),(133,12544182333624451080219),(143,792726454291169433),(147,572019281996062758),(149,545000433346379832),(156,693275741697817789794676293649),(162,122610244370528),(163,10805780576),(175,1603340847750127651),(177,217728804364354),(181,9003002018649834012820),(182,125906363555973),(183,824255499570495584),(185,125908242702482),(186,990910679572824196),(188,125909316288644),(190,14564368480),(195,16107044904),(197,27041058859521016209196224995661744290843408334852),(203,4464643543925961220152),(208,1876070),(209,2039910),(212,1153043560666374240),(215,15975132595802635288584),(217,545000432876585001),(218,1126035162142490787),(223,17181605972),(239,545000432608124948),(244,8338788606713825362083),(245,16577388670),(250,16846250110),(251,8449581680389629862036),(255,16846119038),(267,806227905042391129),(268,1153058959533727870),(271,17248952446),(276,4501550540123483217945),(277,116556353511513),(281,125908779966560),(299,299617156397823387935493783584),(300,12819292286),(303,12819226750),(311,17248010336),(316,1031445275444158612),(323,1153052361390276734),(324,1531274456747122755),(327,1117021365079736440),(332,9445859000902036734078),(335,1459221259950268420),(336,1157561459783229537),(341,12544222869869724082244),(342,84122572750944),(344,69825498636373),(353,1657386792527863825),(359,819747501359702073),(360,25502294113),(361,74962034874230385130274873),(364,545000433346379864),(368,69827109290072),(370,13135432915899916877860),(373,12818972798),(379,69826572509225),(380,9150134565692422922265),(382,7969885260330617077856),(385,131953274978463),(392,1513262256791060496),(394,14027432032),(397,14026940512),(401,1384550),(408,972865490711134341),(409,119860996235410),(441,121510330736736),(447,122610379268192),(448,14563876960),(460,12986944727089064632352),(462,7822239234752128909369),(485,9445723876418527690848),(497,9445732885817342558304),(521,65289668996545128644722841),(536,1153042464845799520),(537,4538444037067868143652),(539,9076622335366153789543),(540,16643973223),(562,1603343596932341796),(566,973128469445673671771711619108),(579,1031445275242807392),(582,1657386792662114345),(596,7951650389209365051915210374381574),(611,535978939098243092),(614,117112149713044),(687,4259615216634763967248433248561690547450937350),(690,27985322076),(704,954846692007157844),(708,14647012050793696116740),(711,15089733908562725355524),(717,3547417),(720,3252489),(736,208915397484645),(737,983098),(742,3481969),(744,3252519),(748,3547433),(752,2150143414885813493418787967614980),(754,3547437),(755,3383607),(759,3383611),(768,3252549),(769,33853944816848729534906384),(787,1697907642959831108),(788,3449173),(792,3383639),(803,3514721),(808,3449189),(813,549505682240888873),(814,206716306645033),(828,8707894651364685938852),(830,4501537032623404761138),(844,209465086107736),(850,3383679),(954,572019281996062761),(956,95668116070537),(1002,83571004678233),(1005,27985223721),(1012,3416405),(1017,3383655),(1021,3416445),(1023,1585320401457315865),(1027,25502064699),(1033,106390158035981836828803097),(1035,3449209),(1038,1715933587817988144),(1041,1112518865702125732),(1043,61146779985817524696903957444972232710),(1054,3416421),(1057,1031443076219551892),(1058,93695551328666912121233430),(1064,25502122043),(1071,195719982784553),(1083,25502408812),(1084,206716306989143),(1094,4501550554418812592216),(1098,1117009262330716247),(1104,549492486692315156),(1124,1112510068736827588),(1137,16107135088),(1143,25502408796),(1144,549505681167417400),(1145,1117018612743422072),(1148,206716307038296),(1152,83571004612693),(1176,10330573028833030774791),(1180,549494683097964556),(1181,1080992568060772464),(1186,9003074083389556687011),(1198,195720251220009),(1205,136351455412344),(1206,134152700854420),(1207,67077793251369),(1213,67076988092457),(1214,572019282465882160),(1215,4501550554418477015125),(1221,107603253144056433667268709),(1222,135252682399910),(1232,69827109421112),(1249,206716307038264),(1273,572019281996062768),(1276,1080989815724458096),(1278,604180029024783576819332604005),(1287,195720318328899),(1288,572023679639814200),(1298,1117009816449097848),(1303,671103421197770837),(1321,25502294108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xb9424780610bc1 0x24e40e8895d082e 0x7ec00f815f091a 0x3c19a801302ca) (w 0x1a7c2f286510b9a 0x14d42e086a30d3a 0x11bc000876f0dc6 0xd2007c0070012)) (q (w 0x1944007885f08a6 0x2400385c10d3a 0x3c0d180010a6a 0x157c03684a8801f) (w 0x1a94219846508da 0x1734161800b0d0a 0x20f450780e70d1a 0x140c1b585250d0e))) (q (q (w 0x1c004846f0002 0x7c408f400b801e 0x2c00e401382ee 0x1c0b28009001e) (w 0xcc01b81ae8017 0x90c32e800b0d22 0x2e00481fb001e 0x148c4bf82a1037d)) (q (w 0x4a00ec5350a06 0x129409389f31316 0x242e0869d0ca2 0xc8c00380010a6a) (w 0x51c02c83810126 0x1c237800f003a 0xd40008009094a 0xdec4fe83228027)))) (q (q (q (w 0x24003846f099a 0x4c01a84ff0186 0x1c480888c8027 0x14d4004800f0a06) (w 0x7400b401f8002 0x1294003846f001e 0xc8c00f80010012 0x1a00fc013006a)) (q (w 0x400785030056 0xcd400b40138026 0xd400f80130646 0x16842e8818a8027) (w 0xfec24783110c36 0x1754171808900c2 0x24e44b7897b12fa 0x14d423787db0cb6))) (q (q (w 0x4c3ba81fb02ca 0x1c00780090002 0x91c1b7808a802f 0x11bc00e8017802e) (w 0x3c0008503000e 0x760098009094a 0x2c00e87750071 0x1c00480010026)) (q (w 0x3c3ea800f06ca 0x42818013002e 0x6cc0038009001e 0x1c00785030026) (w 0x3140b540018002 0x2003c4ff02ea 0x6840004009881a 0x3e23988768017))))) (q (q (q (q (w 0x42009c0450001 0x2008c26f03fe 0x111c000401789f6 0x7e2258000803b) (w 0x2011c2a50001 0x13f400040298546 0xbe20180008057 0xa7a019c41d0001)) (q (w 0xaa400040098012 0xe62218000806f 0x201ec6790001 0x23cc000403f9046) (w 0x1164a280008083 0x2023c1730001 0x27e4000404984f2 0x1360b680008097))) (q (q (w 0x2027c2330001 0x121c00040519086 0x1560da800080a7 0x202bc1f70001) (w 0x5e4000405981da 0x4e416886028003 0x166c3fd812b04ae 0x1a1c26185390a6e)) (q (w 0xdc429688f10d22 0x8ec0648247026a 0x268202ec3a5042a 0xca02fc03d08c6) (w 0x11cc16c403382b6 0x18e300800880c3 0x7fc0a281a90041 0x131c0ef402184de)))) (q (q (q (w 0x11cc17c406586d6 0x7ac0fa84f480cf 0x4e40f0802c80d3 0x6c06880e9108a) (w 0x24c439b81870ed6 0xe4168800b026a 0x1ffc3a38813077a 0x179c2cd87fb0c8e)) (q (w 0x1a1434886870d1e 0xe941678529032e 0x30200dc1350faa 0x1fcc11c805d02ee) (w 0x284434281eb04b2 0x85401a82471386 0x6e00587d50036 0x1a1c3fd88510ddd))) (q (q (w 0xe9400d86f910f2 0x1ffc1de88268037 0x1a842e686470732 0xb4423981fb0d3e) (w 0x1dbc37180390f92 0x1c0c38f8367026a 0x10e400d87ad0016 0x29a00dc00b003e)) (q (w 0xe744e1402d841a 0xb8434e836b102e 0x19202ec00b11de 0x1cbc3cb836b0032) (w 0x66005875b0d9e 0x189c0b180b700c5 0x87c0df828900ca 0x1fec03084790122)))))) (q (q (q (q (q (w 0x21e416c86870fd2 0x38402e801906ca 0x24200cc035074a 0x8ac1708061004e) (w 0x6c009801f0032 0x6600583a50872 0xf7c09b810b0061 0x1814155800905ba)) (q (w 0x16242f786290c8e 0x1a7435083ff0b1e 0x19f405b80b10d2e 0xc841d288a1100e) (w 0x1ce4005820d0a76 0x1e8444a876f0dc6 0x10e43d685c30026 0x2600580190036))) (q (q (w 0x10dc0208a2f12d9 0x14ec004800503d6 0x4c3d085c30562 0x6c00c87ad0056) (w 0x17a002c01d0016 0x1f24380804b048e 0x2605e80390046 0x11cc52981fb1039)) (q (w 0x6e00f80348033 0x12427882f70011 0x1400d817d00a6 0xda411440098016) (w 0x9e3e487010f56 0xe54013848b0031 0x6c01c85350012 0x97c03e40098016)))) (q (q (q (w 0x116c0ac82190532 0xf2a00cc00b08ba 0x52013c2bb012a 0x11400c8027062a) (w 0x13b41978047018a 0x12400384f109e6 0x8c00b80531192 0x9bc00f817d009e)) (q (w 0x5fc016874e800f 0x2c01180570e6e 0x118c471854e802b 0x5405e804b007a) (w 0xbc29586870ff6 0x1eac49d8369048e 0x10e401187c90e02 0x11cc09540158016))) (q (q (w 0x7c0118057059e 0xb3c03482d28033 0x5c16c812b042e 0x2f41a1800108e6) (w 0xe5400f8019018a 0xcbc02382208033 0x5e00b805109e6 0x16c143837f0575)) (q (w 0x16403e807903d2 0xf40f5845d08b6 0x28944b5804100aa 0x5c06280bd0686) (w 0x64006828f005e 0x1c1ca8373002a 0x7c00d800904de 0xe40be84390076))))) (q (q (q (q (w 0x2c0028023009e 0x1a644808580800f 0xe4038800b001e 0xe40484009800a) (w 0x170a00ac007001f 0x2c17b802501b2 0x260038009002a 0x23e200bc3a90ac9)) (q (w 0x3c00b86871202 0x2c002826f037e 0x170c29d8066802f 0x6fc00b8703002a) (w 0x14003800904de 0x26009800e800f 0x2400f82f70069 0x104a004c0070016))) (q (q (w 0xc0c0f283b10052 0x440b784310472 0xc2410a825903d6 0xd4121896f0e5e) (w 0xd843a3853b003e 0x51c1c082d90256 0x11cc13781bf0752 0x4c01d803900e2)) (q (w 0x24a007c00b000a 0xfc0018041056e 0xb5c010814508fe 0x9bc0a383810596) (w 0x10e40078039000a 0xe00580070012 0x3d419880b900b1 0x7940f1835b0192)))) (q (q (q (w 0xf8c14183b30416 0x12c41d882eb0842 0xe0418483150636 0x1a7c2e686970c62) (w 0x153c00f871f03f6 0xc8423985c30a76 0x9bc0df83a90f5a 0x1c421c800f028e)) (q (w 0x1c00480130072 0x6aa00ac00b000a 0xec402182ef0066 0xc00a84310576) (w 0x1a8c2ec802b0702 0x7c38f817f03f6 0x1a7419080f707ea 0x6fc1d4853b0a9e))) (q (q (w 0xec01c807108e6 0x10e400785c30f5a 0x2413780070026 0x882001c00b000a) (w 0x25ac05582ad011e 0xc14a8037067e 0x1a8c2ec802b02fe 0x18a400f871f03f6)) (q (w 0x170c29d854f0d3a 0xea43d6832108e6 0x10e4007826f037e 0x24009803900e2) (w 0xe0058005000e 0x13d417e80290019 0x41998779010a 0x263421b830303ca))))))) (q (w 0x9640f5801102de 0xc39c8215009a 0xec01c800f003e 0xac00980090872) (w 0x140038381028e 0x1d0016 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h58 h62 h64 h92 h93 h94 h100 h107 h116 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2395780 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z1213 96),Z2511,Z3635⟩,⟨(R u71 Z331 71),(R u96 (R u94 Z1648 94) 96),(R (R Z2804 u86 86) u126 126),Z3837⟩,⟨(R u14 Z609 14),(R u101 (R u71 Z1988 71) 101),Z2999,Z3956⟩,⟨Z928,(R u100 Z2267 100),Z3317,Z4119⟩⟩,⟨⟨(R u1 Z43 1),(R (R u90 Z1338 90) u92 92),Z2606,Z3701⟩,⟨Z410,(R u100 Z1749 100),Z2850,Z3878⟩,⟨(R u7 Z725 7),(R u57 Z2067 57),(R u121 Z3040 121),Z3998⟩,⟨Z968,(R u62 Z2341 62),Z3353,Z4137⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1402,(R u116 Z2684 116),Z3756⟩,⟨Z481,(R u37 Z1879 37),Z2909,Z3913⟩,⟨(R u96 Z794 96),(R Z2143 u58 58),(R u57 Z3118 57),(R Z4054 u93 93)⟩,⟨(R u22 Z1030 22),Z2394,Z3439,Z4157⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R Z1577 u32 32),Z2748,Z3791⟩,⟨Z546,(R u37 Z1908 37),(R u121 Z2934 121),Z3932⟩,⟨(R u22 Z871 22),Z2226,Z3256,Z4090⟩,⟨(R u7 Z1149 7),Z2463,Z3525,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1228 96),(R u121 Z2529 121),Z3645⟩,⟨(R u7 Z338 7),(R u37 (R u1 Z1677 1) 37),Z2808,Z3860⟩,⟨(R u14 Z653 14),Z2011,(R u57 Z3003 57),(R Z3983 u93 93)⟩,⟨Z940,(R u37 Z2281 37),Z3322,Z4123⟩⟩,⟨⟨(R u65 Z66 65),Z1363,(R Z2618 u52 52),Z3710⟩,⟨Z436,(R u100 Z1754 100),Z2869,Z3882⟩,⟨(R u71 Z749 71),(R u57 Z2080 57),(R (R Z3075 u58 58) u64 64),Z4039⟩,⟨(R Z992 u52 52),(R u62 (R u14 Z2348 14) 62),Z3385,(R Z4142 u107 107)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1469 u30 30),(R u116 Z2688 116),Z3763⟩,⟨Z493,(R u101 Z1890 101),(R u57 Z2922 57),Z3920⟩,⟨(R u96 Z804 96),Z2166,(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z4058 u93 93)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2411,Z3472,Z4162⟩⟩,⟨⟨(R u7 Z305 7),(R u96 Z1586 96),(R u62 (R u22 Z2762 22) 62),Z3821⟩,⟨Z572,(R u101 Z1933 101),(R u121 Z2938 121),Z3938⟩,⟨(R u22 Z883 22),Z2233,Z3260,Z4094⟩,⟨(R u71 Z1169 71),Z2482,Z3574,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),(R (R Z2563 u52 52) u58 58),Z3665⟩,⟨(R u7 Z343 7),(R u101 (R u65 Z1703 65) 101),Z2824,Z3864⟩,⟨(R (R u14 Z675 14) u30 30),(R Z2033 u36 36),(R u57 Z3013 57),Z3989⟩,⟨Z947,(R u101 Z2311 101),Z3328,Z4127⟩⟩,⟨⟨Z88,Z1367,(R u116 Z2675 116),Z3716⟩,⟨(R u14 Z447 14),(R Z1788 u36 36),(R Z2882 u52 52),Z3895⟩,⟨(R u14 Z759 14),(R u121 Z2109 121),(R Z3101 u92 92),Z4043⟩,⟨(R Z996 u52 52),(R (R Z2380 u78 78) u126 126),Z3405,Z4147⟩⟩,⟨⟨(R u100 Z183 100),Z1564,(R u116 (R u100 Z2692 100) 116),Z3778⟩,⟨Z503,(R u101 Z1896 101),(R u57 Z2926 57),(R Z3924 u107 107)⟩,⟨(R u65 Z840 65),Z2179,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),(R Z4062 u93 93)⟩,⟨(R (R u22 Z1098 22) u30 30),Z2435,Z3501,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R u7 Z316 7),Z1598,(R u62 Z2767 62),Z3826⟩,⟨Z587,(R u101 Z1940 101),(R u121 Z2942 121),Z3947⟩,⟨(R u90 Z905 90),Z2242,Z3296,Z4098⟩,⟨Z1182,Z2486,Z3591,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u90 Z1271 90) 121),(R u116 Z2580 116),Z3689⟩,⟨Z386,Z1730,Z2837,Z3874⟩,⟨(R u7 Z713 7),(R u100 Z2054 100),(R u121 Z3027 121),Z3993⟩,⟨Z954,(R u14 Z2333 14),Z3337,Z4133⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1389 u92 92),(R u116 (R u100 Z2679 100) 116),Z3733⟩,⟨(R u90 Z469 90),(R u116 (R u100 Z1864 100) 116),(R u116 Z2892 116),Z3905⟩,⟨Z776,(R Z2138 u58 58),(R u62 (R u57 Z3111 57) 62),Z4047⟩,⟨(R u116 Z1003 116),Z2386,Z3430,Z4152⟩⟩,⟨⟨(R u100 Z187 100),Z1569,Z2722,Z3784⟩,⟨Z531,(R u101 (R Z1904 u69 69) 101),(R u121 Z2930 121),Z3928⟩,⟨Z859,Z2195,(R Z3233 u64 64),Z4086⟩,⟨(R u7 Z1139 7),(R Z2456 u64 64),Z3515,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1640 96),(R u62 (R u22 Z2773 22) 62),Z3830⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1962 7) 37),(R u121 (R u90 Z2976 90) 121),(R Z3952 u107 107)⟩,⟨Z919,(R u100 Z2263 100),(R u96 Z3308 96),Z4115⟩,⟨(R u22 Z1194 22),(R u57 Z2493 57),Z3613,(R u22 Z1194 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1217 96),(R u121 Z2519 121),Z3639⟩,⟨(R u71 Z332 71),(R u96 (R Z1657 u92 92) 96),(R (R Z2805 u86 86) u126 126),Z3854⟩,⟨Z612,(R u101 (R u71 Z1997 71) 101),(R u57 Z3000 57),Z3957⟩,⟨Z932,Z2268,Z3318,Z4120⟩⟩,⟨⟨(R u1 Z45 1),Z1341,Z2610,Z3703⟩,⟨(R u65 Z415 65),(R u100 Z1750 100),Z2855,Z3879⟩,⟨(R u71 Z736 71),(R u57 Z2070 57),Z3052,(R Z4034 u93 93)⟩,⟨Z969,(R u14 Z2342 14),Z3359,Z4139⟩⟩,⟨⟨Z141,Z1403,(R u116 (R u100 Z2685 100) 116),Z3759⟩,⟨(R u90 Z482 90),(R u37 Z1880 37),(R u57 Z2919 57),Z3914⟩,⟨(R u96 Z801 96),Z2150,(R u57 Z3124 57),(R Z4055 u93 93)⟩,⟨(R u22 Z1032 22),Z2401,Z3452,Z4158⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z1578 u32 32),Z2753,Z3792⟩,⟨Z555,(R u37 Z1909 37),(R u121 Z2935 121),Z3933⟩,⟨(R u22 Z876 22),Z2227,Z3257,Z4091⟩,⟨(R u71 Z1158 71),Z2465,Z3531,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1231 u86 86),(R u121 Z2532 121),Z3651⟩,⟨(R u7 Z340 7),(R u37 (R u1 Z1678 1) 37),Z2811,Z3861⟩,⟨(R u14 Z656 14),Z2025,(R u57 Z3010 57),Z3985⟩,⟨Z943,Z2299,Z3323,Z4124⟩⟩,⟨⟨(R u65 Z69 65),Z1364,(R Z2619 u52 52),Z3712⟩,⟨Z440,Z1758,Z2875,Z3883⟩,⟨(R u71 Z751 71),Z2086,(R (R Z3076 u52 52) u58 58),Z4040⟩,⟨(R Z993 u52 52),(R u62 (R u14 Z2349 14) 62),Z3386,(R Z4143 u107 107)⟩⟩,⟨⟨Z178,(R Z1470 u30 30),(R u116 (R u100 Z2689 100) 116),Z3773⟩,⟨Z496,(R u101 Z1891 101),(R u57 Z2923 57),Z3921⟩,⟨(R Z806 u78 78),Z2167,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),(R Z4059 u93 93)⟩,⟨(R u22 Z1077 22),Z2418,Z3477,Z4164⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1588 96),(R u62 Z2764 62),Z3823⟩,⟨Z574,(R u101 Z1936 101),(R u121 Z2939 121),Z3940⟩,⟨(R u90 Z892 90),Z2235,Z3261,Z4095⟩,⟨(R u71 Z1172 71),Z2483,Z3575,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1253 57),(R (R Z2565 u52 52) u58 58),Z3668⟩,⟨(R u7 Z344 7),(R u101 (R u65 Z1704 65) 101),Z2829,Z3866⟩,⟨(R (R u14 Z676 14) u30 30),(R Z2034 u36 36),(R u57 Z3014 57),Z3990⟩,⟨Z948,Z2325,Z3331,Z4130⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1384,(R u116 (R u100 Z2676 100) 116),Z3718⟩,⟨(R u14 Z451 14),(R Z1817 u107 107),(R (R Z2884 u52 52) u64 64),Z3896⟩,⟨(R u14 Z769 14),(R Z2112 u107 107),Z3105,Z4044⟩,⟨Z999,Z2382,Z3410,Z4148⟩⟩,⟨⟨Z184,Z1565,(R u116 (R u100 Z2693 100) 116),Z3780⟩,⟨Z515,(R u101 Z1898 101),(R u57 Z2927 57),Z3925⟩,⟨(R u65 Z843 65),Z2191,Z3211,(R Z4064 u93 93)⟩,⟨(R (R u22 Z1101 22) u30 30),Z2437,Z3505,(R (R u22 Z1101 22) u30 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 (R u94 Z1634 94) 96),(R u62 (R u22 Z2768 22) 62),Z3827⟩,⟨(R Z593 u92 92),(R u101 Z1941 101),(R u121 Z2944 121),Z3949⟩,⟨(R u90 Z910 90),(R u100 Z2260 100),(R u96 Z3297 96),Z4101⟩,⟨(R u22 Z1183 22),Z2487,Z3593,(R u22 Z1183 22)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1276 121),(R u116 Z2583 116),Z3691⟩,⟨Z387,Z1732,Z2841,Z3875⟩,⟨(R u7 Z714 7),(R u100 Z2055 100),(R u121 Z3029 121),Z3994⟩,⟨Z958,(R u62 Z2335 62),Z3339,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1390 u92 92),(R u116 Z2680 116),Z3752⟩,⟨Z470,(R u100 Z1866 100),Z2895,Z3906⟩,⟨(R Z783 u32 32),(R Z2140 u58 58),(R u62 (R u57 Z3112 57) 62),Z4049⟩,⟨(R Z1017 u92 92),Z2388,Z3432,Z4153⟩⟩,⟨⟨Z188,Z1571,(R u101 Z2729 101),Z3786⟩,⟨(R Z541 u107 107),Z1905,(R u121 Z2931 121),Z3929⟩,⟨Z864,Z2196,(R Z3234 u64 64),(R Z4087 u107 107)⟩,⟨(R u7 Z1145 7),(R Z2458 u64 64),Z3519,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1641 96),Z2780,Z3832⟩,⟨(R Z598 u92 92),(R u37 (R u7 Z1971 7) 37),(R u121 Z2980 121),Z3953⟩,⟨Z922,(R u100 Z2264 100),(R u96 Z3309 96),(R Z4116 u107 107)⟩,⟨(R u22 Z1195 22),(R u57 Z2497 57),Z3620,(R u22 Z1195 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1225 96),(R u121 Z2523 121),Z3641⟩,⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u1 Z1666 1) 37),Z2806,Z3858⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),(R u101 (R u71 Z1999 71) 101),(R u57 Z3001 57),Z3959⟩,⟨Z935,(R u100 Z2269 100),Z3319,Z4121⟩⟩,⟨⟨(R u65 Z63 65),Z1346,(R Z2615 u52 52),Z3707⟩,⟨(R u65 Z418 65),(R u100 Z1752 100),Z2859,Z3880⟩,⟨(R u71 Z740 71),(R u57 Z2074 57),(R (R (R Z3073 u52 52) u58 58) u64 64),Z4036⟩,⟨Z970,(R u62 (R u14 Z2345 14) 62),Z3382,(R Z4140 u107 107)⟩⟩,⟨⟨Z155,Z1404,(R u116 Z2686 116),Z3760⟩,⟨(R u90 Z486 90),(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57),Z3918⟩,⟨Z802,Z2164,(R u121 Z3142 121),(R Z4056 u93 93)⟩,⟨(R Z1049 u5 5),Z2404,Z3458,Z4159⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u96 Z1584 96),Z2754,Z3801⟩,⟨Z569,(R u37 Z1912 37),(R u121 Z2936 121),Z3934⟩,⟨(R u22 Z877 22),Z2229,Z3258,Z4092⟩,⟨(R u71 Z1161 71),Z2468,Z3534,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),Z2541,Z3661⟩,⟨(R u7 Z341 7),(R u101 (R u65 Z1692 65) 101),Z2813,Z3862⟩,⟨(R u14 Z657 14),Z2027,(R u57 Z3011 57),Z3986⟩,⟨Z944,(R u101 Z2304 101),Z3325,Z4125⟩⟩,⟨⟨(R u65 Z70 65),Z1365,Z2646,Z3713⟩,⟨(R u14 Z441 14),Z1765,(R (R Z2880 u52 52) u64 64),Z3884⟩,⟨Z754,(R u121 Z2096 121),(R (R (R Z3078 u52 52) u58 58) u64 64),Z4041⟩,⟨(R Z994 u52 52),Z2356,Z3388,(R Z4144 u107 107)⟩⟩,⟨⟨Z179,(R Z1472 u30 30),(R u116 (R u100 Z2690 100) 116),Z3775⟩,⟨Z497,(R u101 Z1892 101),(R u57 Z2924 57),Z3922⟩,⟨Z811,Z2168,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),(R Z4060 u93 93)⟩,⟨(R u22 Z1080 22),(R Z2430 u107 107),Z3483,Z4166⟩⟩,⟨⟨(R u7 Z314 7),(R u96 Z1589 96),Z2765,Z3824⟩,⟨Z577,(R u101 Z1937 101),(R u121 Z2940 121),Z3943⟩,⟨(R u90 Z899 90),Z2236,Z3262,Z4096⟩,⟨(R u71 Z1174 71),Z2484,Z3577,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u90 Z1265 90) 121),(R Z2566 u58 58),Z3670⟩,⟨(R u71 Z365 71),Z1712,Z2830,Z3868⟩,⟨(R (R u14 Z678 14) u30 30),(R u100 Z2048 100),(R u57 Z3015 57),(R Z3991 u107 107)⟩,⟨Z950,Z2329,Z3333,Z4131⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1385,(R u116 Z2677 116),Z3719⟩,⟨(R u14 Z453 14),(R u116 (R u100 Z1860 100) 116),(R (R Z2885 u52 52) u64 64),Z3899⟩,⟨(R u14 Z771 14),Z2117,(R u62 (R u57 Z3106 57) 62),Z4045⟩,⟨(R u116 Z1000 116),Z2383,Z3425,Z4149⟩⟩,⟨⟨(R u100 Z185 100),Z1566,(R u37 Z2703 37),Z3782⟩,⟨Z522,(R u101 Z1899 101),(R u57 Z2928 57),Z3926⟩,⟨(R u65 Z845 65),Z2193,Z3231,Z4084⟩,⟨(R (R u22 Z1102 22) u30 30),Z2440,Z3509,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u71 Z319 71),(R u96 (R u94 Z1635 94) 96),(R u62 (R u22 Z2771 22) 62),Z3828⟩,⟨(R Z595 u92 92),Z1957,(R u121 Z2945 121),Z3950⟩,⟨(R Z913 u86 86),Z2261,(R u96 Z3299 96),Z4102⟩,⟨(R u22 Z1186 22),Z2488,Z3610,(R u22 Z1186 22)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1277 121),Z2592,Z3694⟩,⟨(R u1 Z389 1),(R Z1734 u36 36),Z2843,Z3876⟩,⟨(R u7 Z720 7),Z2057,(R u121 Z3036 121),Z3995⟩,⟨Z961,(R u62 (R u14 Z2339 14) 62),Z3341,Z4135⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1391 u92 92),(R u116 (R u100 Z2681 100) 116),Z3753⟩,⟨(R u90 Z476 90),(R u37 Z1873 37),(R u116 Z2898 116),(R Z3907 u93 93)⟩,⟨(R u96 Z790 96),(R Z2141 u58 58),(R u57 Z3116 57),(R Z4051 u93 93)⟩,⟨(R u22 Z1025 22),Z2389,Z3433,Z4154⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1572,(R u101 Z2736 101),Z3787⟩,⟨(R Z544 u107 107),(R u37 Z1906 37),(R u121 Z2932 121),Z3930⟩,⟨(R u22 Z865 22),Z2223,(R Z3235 u64 64),(R Z4088 u107 107)⟩,⟨(R u7 Z1146 7),(R Z2460 u64 64),Z3521,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u96 (R u94 Z1646 94) 96),(R (R Z2801 u86 86) u126 126),Z3833⟩,⟨(R u14 Z602 14),(R u37 (R u7 Z1973 7) 37),(R u121 (R u90 Z2981 90) 121),Z3954⟩,⟨Z924,Z2265,(R u96 Z3310 96),(R Z4117 u107 107)⟩,⟨(R u22 Z1198 22),(R u57 Z2499 57),Z3632,(R u22 Z1198 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1226 96),(R u121 Z2525 121),Z3644⟩,⟨Z334,(R u37 (R u1 Z1672 1) 37),Z2807,Z3859⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 (R u71 Z2000 71) 101),(R u57 Z3002 57),Z3982⟩,⟨Z938,(R u37 Z2278 37),Z3321,Z4122⟩⟩,⟨⟨(R u65 Z64 65),Z1362,(R Z2616 u52 52),Z3708⟩,⟨(R u65 Z428 65),(R u100 Z1753 100),Z2863,Z3881⟩,⟨(R u71 Z748 71),(R u57 Z2076 57),(R (R (R Z3074 u52 52) u58 58) u64 64),Z4037⟩,⟨Z971,(R u62 Z2346 62),Z3384,(R Z4141 u107 107)⟩⟩,⟨⟨Z158,Z1414,(R u116 (R u100 Z2687 100) 116),Z3762⟩,⟨(R Z488 u78 78),(R u101 Z1889 101),(R u57 Z2921 57),Z3919⟩,⟨(R u96 Z803 96),Z2165,(R u121 Z3143 121),(R (R Z4057 u93 93) u107 107)⟩,⟨Z1062,Z2406,Z3469,Z4161⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u96 Z1585 96),(R u22 Z2760 22),Z3820⟩,⟨Z571,Z1931,(R u121 Z2937 121),Z3937⟩,⟨Z880,Z2230,Z3259,Z4093⟩,⟨(R u71 Z1165 71),Z2470,Z3572,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1250 57),(R (R Z2562 u52 52) u58 58),Z3663⟩,⟨(R u7 Z342 7),(R u101 (R u65 Z1698 65) 101),Z2815,Z3863⟩,⟨(R u14 Z659 14),Z2031,(R u57 Z3012 57),Z3988⟩,⟨Z945,(R u101 Z2310 101),Z3327,Z4126⟩⟩,⟨⟨(R u65 Z71 65),Z1366,(R u116 Z2674 116),Z3715⟩,⟨Z444,(R Z1787 u36 36),(R (R Z2881 u52 52) u64 64),Z3885⟩,⟨Z758,(R u121 Z2100 121),(R u116 Z3092 116),(R Z4042 u107 107)⟩,⟨(R Z995 u52 52),Z2366,Z3390,(R Z4146 u107 107)⟩⟩,⟨⟨(R u100 Z182 100),Z1553,(R u116 Z2691 116),Z3776⟩,⟨Z499,(R u101 Z1895 101),(R u57 Z2925 57),(R Z3923 u107 107)⟩,⟨Z833,Z2169,(R u62 (R (R Z3183 u30 30) u58 58) 62),(R Z4061 u93 93)⟩,⟨(R u22 Z1083 22),(R Z2434 u107 107),Z3500,(R u22 Z1083 22)⟩⟩,⟨⟨(R u7 Z315 7),Z1597,(R u22 Z2766 22),Z3825⟩,⟨Z579,(R u101 Z1939 101),(R u121 Z2941 121),(R Z3944 u93 93)⟩,⟨(R u90 Z904 90),Z2239,Z3263,Z4097⟩,⟨(R u71 Z1175 71),Z2485,Z3589,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u90 Z1270 90) 121),(R (R Z2567 u52 52) u58 58),Z3675⟩,⟨(R u71 Z366 71),Z1729,Z2832,Z3873⟩,⟨Z705,Z2051,(R u121 Z3026 121),Z3992⟩,⟨Z952,Z2330,Z3335,(R Z4132 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1388 u92 92),(R u116 Z2678 116),Z3722⟩,⟨(R u14 Z458 14),(R u116 (R u100 Z1863 100) 116),(R u116 Z2886 116),Z3900⟩,⟨(R u14 Z773 14),Z2119,(R u62 (R u57 Z3110 57) 62),Z4046⟩,⟨Z1002,Z2385,Z3427,Z4150⟩⟩,⟨⟨(R u100 Z186 100),Z1568,(R u37 Z2716 37),Z3783⟩,⟨Z525,(R u101 Z1901 101),(R (R u57 Z2929 57) u58 58),Z3927⟩,⟨(R u65 Z847 65),Z2194,(R Z3232 u64 64),Z4085⟩,⟨(R u7 Z1137 7),Z2444,Z3512,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u96 (R u94 Z1636 94) 96),(R u22 Z2772 22),Z3829⟩,⟨(R Z596 u92 92),Z1958,(R u121 Z2975 121),Z3951⟩,⟨Z917,Z2262,(R u96 Z3300 96),Z4114⟩,⟨Z1189,(R u57 Z2490 57),Z3612,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u94 (R u90 Z1333 90) 94),Z2594,Z3696⟩,⟨(R u1 Z396 1),(R Z1735 u36 36),Z2847,Z3877⟩,⟨(R u7 Z722 7),Z2064,(R u121 Z3038 121),Z3996⟩,⟨Z966,Z2340,Z3352,Z4136⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1392 u92 92),(R u116 (R u100 Z2683 100) 116),Z3754⟩,⟨(R u90 Z480 90),(R u37 Z1875 37),Z2901,(R Z3908 u93 93)⟩,⟨Z791,(R Z2142 u58 58),(R u57 Z3117 57),(R Z4052 u93 93)⟩,⟨(R u22 Z1028 22),Z2392,Z3437,Z4155⟩⟩,⟨⟨(R u14 Z262 14),(R Z1574 u32 32),(R u101 Z2740 101),Z3789⟩,⟨(R Z545 u107 107),(R u37 Z1907 37),(R u121 Z2933 121),Z3931⟩,⟨Z868,Z2224,(R Z3236 u64 64),Z4089⟩,⟨(R u7 Z1148 7),(R Z2461 u64 64),Z3524,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 (R u94 Z1647 94) 96),(R (R Z2803 u86 86) u126 126),Z3835⟩,⟨(R u14 Z605 14),(R u37 (R u7 Z1974 7) 37),(R u121 (R u90 Z2982 90) 121),Z3955⟩,⟨Z926,(R u100 Z2266 100),(R Z3311 u126 126),Z4118⟩,⟨Z1201,(R u57 Z2503 57),Z3633,Z1201⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
