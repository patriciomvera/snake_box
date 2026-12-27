import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2219255 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12483067962) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 119311441764553) (lf 139105067180221)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 68723570745373) (lf 139103322218653) (lf 3359035)) (node (lf 102814874558611) (lf 1859779) (lf 57731273498697) (lf 3252619)) (node (lf 106113677893785) (lf 15906611405) (lf 140203773485231) (lf 10201366552))) (node (node (node (lf 1630343) (lf 136352327729216) (lf 1630343) (lf 1630343)) (lf 16174686353) (lf 123709622395033) (lf 140203706269886)) (node (node (lf 10537312403) (lf 136353804124246) (lf 10537312403) (lf 10537312403)) (lf 69823350956091) (lf 123710025162911) (lf 3408201)) (node (lf 103914386186381) (lf 8486430125394151096454) (lf 16175145161) (lf 3359103)) (node (lf 1368103) (lf 53331750363153) (lf 132507057660081) (lf 117658213859356))) (node (node (node (lf 253969) (lf 16107724912) (lf 253969) (lf 253969)) (lf 104465887019174) (lf 14832853147) (lf 3178765)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 105015911309487) (lf 123710025212065) (lf 3408215)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 62129722712165) (lf 1105999)) (node (lf 1908873) (lf 14698586323) (lf 991319) (lf 14362001452))) (node (node (node (lf 3288473609) (lf 138551887888456) (lf 3288473609) (lf 3288473609)) (lf 7010609527555859234970) (lf 68725987057741) (lf 3391773)) (node (lf 88520954929301) (lf 11806208975238779568176) (lf 195720318328900) (lf 3457381)) (node (lf 35736342749209) (lf 1925339) (lf 138554371817676) (lf 16912539772)) (node (lf 11068532865974057410572) (lf 972894631594852500) (lf 17114833147) (lf 117659958689846)))) (node (node (node (node (lf 872488965) (lf 138550948364346) (lf 872488965) (lf 872488965)) (lf 62125695688749) (lf 136904298930391) (lf 139104999932092)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 12685107357) (lf 139103053652125) (lf 3375425)) (node (lf 837756402579759250) (lf 55531042086981) (lf 66528037642341) (lf 3473785)) (node (lf 106113677861009) (lf 663631) (lf 9372022478413690945710) (lf 138548666662936))) (node (node (node (lf 13490069641) (lf 1597519) (lf 13490069641) (lf 13490069641)) (lf 1466515) (lf 8265118743802991411352) (lf 3227907)) (node (node (lf 14295441557) (lf 126458870415456) (lf 14295441557) (lf 14295441557)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3162443)) (node (lf 6936696433977169445004) (lf 12101532530700077023300) (lf 7315742763) (lf 10469212167)) (node (lf 10847144912193109417990) (lf 132505178579145) (lf 1085498367919390896) (lf 131951865233436))) (node (node (node (lf 9961593105864873607174) (lf 16913031292) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855784546461073558) (lf 14698569883) (lf 3244303)) (node (node (lf 118209782210711) (lf 139654083887216) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866527) (lf 123709890961569) (lf 3244383)) (node (lf 10805829783) (lf 647245) (lf 68727060930661) (lf 14362402902)) (node (lf 58827026571307) (lf 14698569875) (lf 1040439) (lf 16107044908))) (node (node (node (lf 11879456909) (lf 14362001487) (lf 11879456909) (lf 11879456909)) (lf 9224218816401005428890) (lf 68725718556701) (lf 3424547)) (node (lf 972865490711134356) (lf 11806208974138999439392) (lf 131407143526599) (lf 3457387)) (node (lf 53330676293661) (lf 6241755205) (lf 62129856929839) (lf 10200907800)) (node (lf 3154468903) (lf 1540282755446259734) (lf 17114816747) (lf 131953610063926)))) (node (node (node (node (lf 1105927) (lf 12885549120) (lf 1105927) (lf 1105927)) (lf 62125695672337) (lf 136903762043033) (lf 1720444884026638398)) (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 16980123837) (lf 1826911) (lf 3506497)) (node (lf 1286173) (lf 117111747322053) (lf 136905372803303) (lf 3219847)) (node (lf 7084274890716363292816) (lf 1712335) (lf 111225344864161882050265136) (lf 102265050841116))) (node (node (node (lf 24740957921293) (lf 14362894422) (lf 24740957921293) (lf 24740957921293)) (lf 1548467) (lf 9150593986187708924056) (lf 3449251)) (node (node (lf 30238650343447) (lf 139653010145376) (lf 30238650343447) (lf 30238650343447)) (lf 106115691405487) (lf 1585320401457348688) (lf 3457357)) (node (lf 8117414155484147122316) (lf 119311039013063) (lf 16846266603) (lf 12214919222)) (node (lf 127005875364007) (lf 132505178579089) (lf 2056403) (lf 12214255660))) (node (node (node (lf 1302663) (lf 13893173320) (lf 1302663) (lf 1302663)) (lf 66524816023577) (lf 68725987057755) (lf 3211543)) (node (lf 7896026205551422750854) (lf 9371810785588751483038) (lf 1013431976714698912) (lf 3408225)) (node (lf 12819095707) (lf 1695949) (lf 68726792429645) (lf 1106020)) (node (lf 12483674283) (lf 186923151433748) (lf 2039929) (lf 102266795671606))) (node (node (node (lf 11879587985) (lf 819279) (lf 11879587985) (lf 11879587985)) (lf 35738222026781) (lf 139103053766869) (lf 3391789)) (node (lf 1269787) (lf 106115624206496) (lf 1071984270166999238) (lf 3285391)) (node (lf 53330676293649) (lf 100344827939109294114897932) (lf 110621361574202983892762670) (lf 10201096216)) (node (lf 11879702695) (lf 119311441649815) (lf 16846119099) (lf 105565599039546)))) (node (node (node (node (lf 581639) (lf 123158187999296) (lf 581639) (lf 581639)) (lf 16174686383) (lf 136903762026697) (lf 140203773386943)) (node (node (lf 46731190509573) (lf 123159664394326) (lf 46731190509573) (lf 46731190509573)) (lf 1564735) (lf 105785658228184424395685918) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 16712016103) (lf 3441021)) (node (lf 8265006124671624741008) (lf 1712209) (lf 132507192107241) (lf 109961632350236))) (node (node (node (lf 9887797121270329483268) (lf 1597540) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11437260579666835849238) (lf 1558297154291458074) (lf 3178761)) (node (node (lf 100615582834835) (lf 16912449636) (lf 100615582834835) (lf 100615582834835)) (lf 106115691372703) (lf 1585320401457250336) (lf 3424597)) (node (lf 4228128799) (lf 119311039013061) (lf 16040943787) (lf 1597447)) (node (lf 1908903) (lf 132506252353681) (lf 1728691) (lf 13422362668))) (node (node (node (lf 1695919) (lf 13422592072) (lf 1695919) (lf 1695919)) (lf 1414164371881811994) (lf 68725718605853) (lf 3490073)) (node (lf 31338296188937) (lf 35738356260897) (lf 128658297348290) (lf 3514795)) (node (lf 14966841503) (lf 1794255) (lf 139104396091627) (lf 16107233392)) (node (lf 59927477755949) (lf 121510599237781) (lf 2040040) (lf 109963377180726))) (node (node (node (lf 1204243) (lf 16107044943) (lf 1204243) (lf 1204243)) (lf 68723570860061) (lf 139103322218709) (lf 3178801)) (node (lf 10404368998033204142098) (lf 581699) (lf 1071983720075411622) (lf 3457393)) (node (lf 106113677910169) (lf 14027432077) (lf 140203907735783) (lf 13892780056)) (node (lf 12819226795) (lf 972895731106496662) (lf 208915598639164) (lf 13893058618))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 8781505959783715651750) (lf 136903762043093) (lf 139104127525053)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 12953559227) (lf 139103053717709) (lf 3440955)) (node (lf 120407060603027) (lf 1613893) (lf 66528037642343) (lf 3408249)) (node (lf 106113677893777) (lf 14832738445) (lf 140203773452463) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 136904298930329) (lf 1148555359906676926)) (node (node (lf 14295408787) (lf 138552827412566) (lf 14295408787) (lf 14295408787)) (lf 35738356211759) (lf 140202833862815) (lf 3424585)) (node (lf 121508719730843) (lf 8486466157489704943750) (lf 16712016073) (lf 3383707)) (node (lf 56628003266595) (lf 62128917192721) (lf 1085498367919587536) (lf 123155772080156))) (node (node (node (lf 647185) (lf 16643981379) (lf 647185) (lf 647185)) (lf 104465887019158) (lf 14967070931) (lf 3195149)) (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (lf 105015911309471) (lf 123710025179345) (lf 3424599)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 68727060930667) (lf 1695879)) (node (lf 127555161342088) (lf 14295916691) (lf 991287) (lf 15033172012))) (node (node (node (lf 5435957257) (lf 139651399532616) (lf 5435957257) (lf 5435957257)) (lf 9224227824150620029098) (lf 53332555702301) (lf 3522845)) (node (lf 119307817394327) (lf 11806208975238779568160) (lf 1603340847951945796) (lf 3506533)) (node (lf 53330676293663) (lf 1053962173398220994) (lf 138554573168844) (lf 17046683655)) (node (lf 3288719403) (lf 990909030104334484) (lf 16980599019) (lf 123157516910646)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 62126769446959) (lf 123709622509721) (lf 1139548160517701820)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16980091067) (lf 8265136760400524181660) (lf 3408193)) (node (lf 981871590655615122) (lf 55531042021381) (lf 62129454227529) (lf 3506553)) (node (lf 123705863905425) (lf 647239) (lf 1974385) (lf 139648178307096))) (node (node (node (lf 13490135177) (lf 1695939) (lf 13490135177) (lf 13490135177)) (lf 12550856883) (lf 9150593986187843240088) (lf 3252619)) (node (node (lf 14295474325) (lf 131956428636256) (lf 14295474325) (lf 14295474325)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3195211)) (node (lf 8117288054694580748428) (lf 12101532530700077006856) (lf 1630363545496281130) (lf 10470088732)) (node (lf 12282355879) (lf 114912724066449) (lf 1085498367650955440) (lf 136349911810076))) (node (node (node (lf 1187975) (lf 17046683715) (lf 1187975) (lf 1187975)) (lf 35737953558553) (lf 9224371956933029675162) (lf 3260687)) (node (node (lf 6715326495144419672198) (lf 138555109113976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551833775) (lf 123709622460577) (lf 3277151)) (node (lf 12819112095) (lf 745551) (lf 62129722662957) (lf 15033171975)) (node (lf 32438613270563) (lf 8043744303020015894674) (lf 843863) (lf 16643981356))) (node (node (node (lf 10805715081) (lf 14362992726) (lf 10805715081) (lf 10805715081)) (lf 9224227823600260169882) (lf 123709890978005) (lf 3457315)) (node (lf 972861642219094152) (lf 106115624304816) (lf 131407143526567) (lf 3506539)) (node (lf 35736342700049) (lf 5167947789) (lf 69826572574823) (lf 100065759117336)) (node (lf 4228243499) (lf 119311441748119) (lf 17114816731) (lf 136351656640566)))) (node (node (node (node (lf 73735) (lf 13893107776) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 123709622493385) (lf 140204578824415)) (node (node (lf 15944596496389) (lf 136353669906516) (lf 15944596496389) (lf 15944596496389)) (lf 139101174472861) (lf 53332690034775) (lf 3522881)) (node (lf 51129237069837) (lf 112163609419970) (lf 132506789404873) (lf 3375485)) (node (lf 8264866511433774596240) (lf 1695943) (lf 13577312605488510795824) (lf 105563585773596))) (node (node (node (lf 24740957888517) (lf 15033172035) (lf 24740957888517) (lf 24740957888517)) (lf 1548437) (lf 1794139) (lf 3482023)) (node (node (lf 47830836387863) (lf 15435874404) (lf 47830836387863) (lf 47830836387863)) (lf 106115691405471) (lf 12986944728738600452128) (lf 3178833)) (node (lf 8117414157133615890572) (lf 114912455614601) (lf 15906726059) (lf 12482723847)) (node (lf 1035927981531652230) (lf 132506252353737) (lf 2056371) (lf 12482723884))) (node (node (node (lf 1433735) (lf 116561655005256) (lf 1433735) (lf 1433735)) (lf 1405189058732695576) (lf 53332555816989) (lf 3277079)) (node (lf 1253401) (lf 9371806279240076607646) (lf 1013431976446263456) (lf 3440993)) (node (lf 14966579355) (lf 1679555) (lf 68726792429613) (lf 15435874311)) (node (lf 15704899755) (lf 186922681532436) (lf 8121032761) (lf 105565330604086))) (node (node (node (lf 14027071633) (lf 1695844) (lf 14027071633) (lf 14027071633)) (lf 68723839311931) (lf 121510733455517) (lf 3457325)) (node (lf 32437673631771) (lf 106115489988768) (lf 1071984270166999206) (lf 3342703)) (node (lf 88521357631641) (lf 14027432133) (lf 132507192090855) (lf 13087473688)) (node (lf 12819243183) (lf 122609976631495) (lf 2072701) (lf 13087752250)))) (node (node (node (node (lf 1122439) (lf 12885721152) (lf 1122439) (lf 1122439)) (lf 132504104607919) (lf 119311307448473) (lf 140204511707358)) (node (node (lf 86321931657363) (lf 14362116182) (lf 86321931657363) (lf 86321931657363)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 98531217821735768159698950) (lf 15638257865) (lf 3473789)) (node (lf 8265006124671490523280) (lf 53331750395977) (lf 132507192107217) (lf 10469629980))) (node (node (node (lf 112710479126669) (lf 15435874371) (lf 112710479126669) (lf 112710479126669)) (lf 105015642841239) (lf 14967087323) (lf 3211529)) (node (node (lf 118207768879251) (lf 17046683748) (lf 118207768879251) (lf 118207768879251)) (lf 140200686117047) (lf 1585320401323032608) (lf 3473749)) (node (lf 2080595991) (lf 128107668906181) (lf 15772442795) (lf 1105987)) (node (lf 15637815463) (lf 8265082710607389065360) (lf 137454121795762) (lf 647212))) (node (node (node (lf 927837191354318982) (lf 126457259802696) (lf 927837191354318982) (lf 927837191354318982)) (lf 1414163272302936090) (lf 53332555767885) (lf 3522841)) (node (lf 10330428900450345598996) (lf 35738356162593) (lf 1603340847951945796) (lf 3539297)) (node (lf 1318945) (lf 1925327) (lf 139104396091597) (lf 16643981319)) (node (lf 59926672416781) (lf 121510330671253) (lf 2040024) (lf 12214460470))) (node (node (node (lf 1812127763) (lf 16107823216) (lf 1812127763) (lf 1812127763)) (lf 35738221912093) (lf 123709890928797) (lf 3359031)) (node (lf 10404369013426501148690) (lf 1614019) (lf 1908841) (lf 3482023)) (node (lf 123705863954585) (lf 14832738501) (lf 132507192058031) (lf 116558433779736)) (node (lf 16040452267) (lf 999917878962077846) (lf 1711436585126035516) (lf 116560715481146))))) (node (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 119311441764505) (lf 139105000063196)) (node (node (lf 12013723795) (lf 17046683727) (lf 12013723795) (lf 12013723795)) (lf 106115557187741) (lf 121510330736797) (lf 3277119)) (node (lf 120409073885339) (lf 55530505183301) (lf 62129454243913) (lf 3424633)) (node (lf 123705863938193) (lf 15906480269) (lf 8855513644349823500462) (lf 131951596797976))) (node (node (node (lf 9740205138888510980100) (lf 139650862661696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1499315) (lf 136903761928345) (lf 3187075)) (node (node (lf 10537345173) (lf 139652339056726) (lf 10537345173) (lf 10537345173)) (lf 35738356211743) (lf 140202699612375) (lf 3457353)) (node (lf 121508719763613) (lf 1646665) (lf 1117024664621465800) (lf 10200743943)) (node (lf 56628540137507) (lf 101553901283135817486237712) (lf 1085498367919587504) (lf 10469802012))) (node (node (node (lf 647199) (lf 16644595832) (lf 647199) (lf 647199)) (lf 100617260679318) (lf 16846151899) (lf 3162383)) (node (node (lf 118208171532435) (lf 136355548954736) (lf 118208171532435) (lf 118208171532435)) (lf 140200551866551) (lf 123710025179297) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 8560262142083443769480) (lf 59930565189677) (lf 14228185172)) (node (lf 1400875) (lf 14698602707) (lf 1040487) (lf 819244))) (node (node (node (lf 5436219409) (lf 14227767375) (lf 5436219409) (lf 5436219409)) (lf 9224227824150620029082) (lf 68725987057693) (lf 3440927)) (node (lf 88520954912905) (lf 11806208975238779502624) (lf 1892455) (lf 3539301)) (node (lf 35736342732825) (lf 1679437) (lf 1957999) (lf 17046757502)) (node (lf 4228259887) (lf 990910679573102740) (lf 16980599003) (lf 12214632502)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 136903762043081) (lf 139104060407996)) (node (node (lf 1220629) (lf 14227898452) (lf 1220629) (lf 1220629)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3440961)) (node (lf 981886983952629915) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3539321)) (node (lf 123708011454617) (lf 778319) (lf 13577312605488510992464) (lf 10469343260))) (node (node (node (lf 900803498022609030) (lf 14228676692) (lf 900803498022609030) (lf 900803498022609030)) (lf 12282388627) (lf 9150562459341049888920) (lf 3350935)) (node (node (lf 954848893111279762) (lf 136354475212896) (lf 954848893111279762) (lf 954848893111279762)) (lf 96114251522628260181950494) (lf 9371950412022486253726) (lf 3244363)) (node (lf 8117414157133615939732) (lf 114912455614661) (lf 16040960235) (lf 1105964)) (node (lf 15503581351) (lf 132506252353741) (lf 1085497268139327664) (lf 138548935098396))) (node (node (node (lf 1302673) (lf 17047249022) (lf 1302673) (lf 1302673)) (lf 66524816023607) (lf 1810525) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 139654620758136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551833759) (lf 1013431976714764496) (lf 3342687)) (node (lf 14966595743) (lf 876623) (lf 68727060930637) (lf 15033491552)) (node (lf 58826892337187) (lf 1744981) (lf 843831) (lf 16912449580))) (node (node (node (lf 11879456905) (lf 15033172047) (lf 11879456905) (lf 11879456905)) (lf 1548349) (lf 139103322218715) (lf 3227943)) (node (lf 972865490711134344) (lf 106115624304800) (lf 127008828350631) (lf 3211631)) (node (lf 53328528744465) (lf 7315628109) (lf 62129856897071) (lf 102264782405656)) (node (lf 91277957943850287122169894) (lf 122610110881991) (lf 17114816699) (lf 138550679928886)))) (node (node (node (node (lf 188423) (lf 116561118134336) (lf 188423) (lf 188423)) (lf 11216124826914795126800) (lf 136904298930389) (lf 140204578824383)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 16980091037) (lf 69825498701911) (lf 3547567)) (node (lf 85835946946058649289785356) (lf 116561924366530) (lf 16175145191) (lf 3391869)) (node (lf 8265006124671624773784) (lf 1827023) (lf 13577312605488242360368) (lf 10469531676))) (node (node (node (lf 42334217805837) (lf 15033983072) (lf 42334217805837) (lf 42334217805837)) (lf 12617924756) (lf 6376104027) (lf 3514795)) (node (node (lf 47832447000599) (lf 16107044964) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117051) (lf 1585320401457348640) (lf 3375445)) (node (lf 1302559) (lf 128107668906183) (lf 16040943843) (lf 12483354682)) (node (lf 1450151) (lf 123709085524113) (lf 1859795) (lf 12885426220))) (node (node (node (lf 1433759) (lf 117661166649416) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 68725718605909) (lf 3408153)) (node (lf 31338296188949) (lf 1581121) (lf 1013430876934635680) (lf 3473761)) (node (lf 12819095703) (lf 1794253) (lf 59930162339885) (lf 15436144742)) (node (lf 15704998059) (lf 1531274456545656852) (lf 206716307046456) (lf 12214362166))) (node (node (node (lf 14027202705) (lf 15435874383) (lf 14027202705) (lf 14027202705)) (lf 33539064438813) (lf 139103053766813) (lf 3522861)) (node (lf 32437539397651) (lf 1597507) (lf 1044962122311188646) (lf 3408241)) (node (lf 106113677910173) (lf 14832771277) (lf 140203907735787) (lf 109961363914776)) (node (lf 16040468655) (lf 999917878962176198) (lf 208915598770268) (lf 109963645616186)))) (node (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 12953460881) (lf 136903762026649) (lf 140204511707326)) (node (node (lf 10268876947) (lf 126458199326806) (lf 10268876947) (lf 10268876947)) (lf 35738356244527) (lf 140202833862875) (lf 3342661)) (node (lf 103914654638235) (lf 127008023060679) (lf 136905372803273) (lf 3506557)) (node (lf 2886000675) (lf 62128917192781) (lf 132507192107185) (lf 13892812828))) (node (node (node (lf 10470162573) (lf 15436636262) (lf 10470162573) (lf 10470162573)) (lf 105015642742935) (lf 14832853203) (lf 3227913)) (node (node (lf 100615985504407) (lf 131956831289446) (lf 100615985504407) (lf 100615985504407)) (lf 140200686117039) (lf 123710025212121) (lf 3490133)) (node (lf 4228112411) (lf 119310502109321) (lf 9224444023324234498218) (lf 1597575)) (node (lf 1450121) (lf 8855378520966094717072) (lf 1040505) (lf 1695788))) (node (node (node (lf 1187857) (lf 131954818023496) (lf 1187857) (lf 1187857)) (lf 105016045559979) (lf 68725987057749) (lf 3195163)) (node (lf 10330428900450345598984) (lf 35737953509409) (lf 195720318353509) (lf 3391845)) (node (lf 18144022470681) (lf 1794243) (lf 138554573168874) (lf 16644104312)) (node (lf 11068532865974057410602) (lf 990910679573217476) (lf 16712007896) (lf 13893025846))) (node (node (node (lf 10134659219) (lf 16643981391) (lf 10134659219) (lf 10134659219)) (lf 68723839311917) (lf 139103322218701) (lf 3227961)) (node (lf 87421711769747) (lf 1630403) (lf 62129454243941) (lf 3506545)) (node (lf 123708011454623) (lf 15906480325) (lf 140203907735727) (lf 117657945423896)) (node (lf 12819226791) (lf 999917328870719638) (lf 1711436585126035516) (lf 117660227125306))))) (node (node (node (node (node (lf 13020315782) (lf 136351925076026) (lf 13020315782) (lf 13020315782)) (lf 35737416622125) (lf 123709622509769) (lf 139105000063164)) (node (node (lf 14161207443) (lf 17047347326) (lf 14161207443) (lf 14161207443)) (lf 139101174472891) (lf 139103053717661) (lf 3350935)) (node (lf 120407194820755) (lf 55531042054213) (lf 66527500755017) (lf 3449251)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 136349643374616))) (node (node (node (lf 10268844169) (lf 13423370312) (lf 10268844169) (lf 10268844169)) (lf 1532083) (lf 9150593986187843240136) (lf 3195139)) (node (node (lf 117108525703317) (lf 15033204832) (lf 117108525703317) (lf 117108525703317)) (lf 69823350956087) (lf 140202699579551) (lf 3490121)) (node (lf 121508719730829) (lf 57729796874309) (lf 1925227) (lf 10201653272)) (node (lf 10847144907794593103878) (lf 123709085556937) (lf 8892402629997261095088) (lf 126454307012636))) (node (node (node (lf 647215) (lf 16912449603) (lf 647215) (lf 647215)) (lf 104465886920854) (lf 14967070875) (lf 3211535)) (node (node (lf 118209782145171) (lf 138554572243056) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866543) (lf 123709890961617) (lf 3490139)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 68726792478765) (lf 14362001415)) (node (lf 32438747504683) (lf 14430134419) (lf 1040471) (lf 15435874348))) (node (node (node (lf 10805715085) (lf 14228774996) (lf 10805715085) (lf 10805715085)) (lf 9224227824150619963546) (lf 68725718556749) (lf 3359011)) (node (lf 720660063086346376) (lf 11806208975238511067168) (lf 131407277777063) (lf 3359083)) (node (lf 53328528777241) (lf 5436448837) (lf 62129856929895) (lf 85772107743256)) (node (lf 7449485359) (lf 1761367) (lf 16980598971) (lf 126456051843126)))) (node (node (node (node (lf 4630618117) (lf 109964048269376) (lf 4630618117) (lf 4630618117)) (lf 62126769446957) (lf 119311441666201) (lf 2089087)) (node (node (lf 15944596496403) (lf 126458065109076) (lf 15944596496403) (lf 15944596496403)) (lf 12953559197) (lf 9298154428528259072156) (lf 3473729)) (node (lf 981886983952621714) (lf 97926681079912863791333380) (lf 66528037642313) (lf 3187075)) (node (lf 123708011454609) (lf 909391) (lf 13577312605488510992432) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (lf 12550824083) (lf 9150593986187843141784) (lf 3416479)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 106115691405495) (lf 1843297) (lf 3342667)) (node (lf 8117414157133615939724) (lf 119310502125765) (lf 15906726115) (lf 12214255623)) (node (lf 15503646887) (lf 123709085556881) (lf 2056419) (lf 139648446742556))) (node (node (node (lf 1433745) (lf 13422420040) (lf 1433745) (lf 1433745)) (lf 66524279136281) (lf 53332555817045) (lf 3162391)) (node (node (lf 7896026205551489900678) (lf 139654889193596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7084410014100092207262) (lf 1013431976714764448) (lf 3375457)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 68727060930605) (lf 819207)) (node (lf 58827831877675) (lf 186923151433796) (lf 712759) (lf 17046683692))) (node (node (node (lf 14026940553) (lf 15034081376) (lf 14026940553) (lf 14026940553)) (lf 35738222026797) (lf 123709890977949) (lf 3326247)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 131407143297191) (lf 3260783)) (node (lf 53330676293657) (lf 7315496973) (lf 110621361578709332299202606) (lf 105563317338136)) (node (lf 11879702699) (lf 122610110881943) (lf 16846250171) (lf 139650191573046)))) (node (node (node (node (lf 319495) (lf 117660629778496) (lf 319495) (lf 319495)) (lf 12953460911) (lf 123709622493337) (lf 140204578693311)) (node (node (lf 46730922074117) (lf 139652204838996) (lf 46730922074117) (lf 46730922074117)) (lf 1135012671898730652) (lf 53332690001951) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 136904835915977) (lf 3416479)) (node (lf 8265006124671624773776) (lf 1958095) (lf 13577312604388730732592) (lf 13087506460))) (node (node (node (lf 9887797112474236461060) (lf 819267) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1499191) (lf 6376087579) (lf 3547567)) (node (node (lf 84023517546408279781031942) (lf 16643981412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691372719) (lf 12986944728738600452128) (lf 3391829)) (node (lf 2214846487) (lf 119310502125705) (lf 16846282987) (lf 12886007872)) (node (lf 1368201) (lf 132505178546321) (lf 1859763) (lf 1597484))) (node (node (node (lf 1695903) (lf 123158724870216) (lf 1695903) (lf 1695903)) (lf 1414164371881812010) (lf 51133398294557) (lf 3424537)) (node (lf 31337759285257) (lf 35738356260913) (lf 15772475619) (lf 3490145)) (node (lf 14966579351) (lf 1925325) (lf 68726792233005) (lf 16107044871)) (node (lf 26941055131661) (lf 121510599237829) (lf 16712007896) (lf 13087719478))) (node (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860077) (lf 123709890928845) (lf 3457327)) (node (lf 50031738724379) (lf 565315) (lf 1071984270166769830) (lf 3441009)) (node (lf 123705863954589) (lf 15906513101) (lf 132507192090799) (lf 10201194520)) (node (lf 11745452199) (lf 999917878962176150) (lf 208915598770236) (lf 12482895930)))) (node (node (node (node (lf 1368199) (lf 131954281152576) (lf 1368199) (lf 1368199)) (lf 16174817457) (lf 136904298930377) (lf 140204511576254)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 35738356244511) (lf 140202833862871) (lf 3227975)) (node (lf 121506572230805) (lf 7896134315035445444742) (lf 16712081641) (lf 3539325)) (node (lf 159432004911139) (lf 62128917192777) (lf 132507057856689) (lf 116558702215196))) (node (node (node (lf 13691486349) (lf 16107044931) (lf 13691486349) (lf 13691486349)) (lf 855784546461073558) (lf 16846135515) (lf 3326217)) (node (node (lf 118208171548823) (lf 136354877866086) (lf 118208171548823) (lf 118208171548823)) (lf 140200686117023) (lf 123710025212113) (lf 3539285)) (node (lf 4228112407) (lf 8560262142083443769540) (lf 1941613) (lf 13422878792)) (node (lf 1908913) (lf 14430150867) (lf 991335) (lf 14227767340))) (node (node (node (lf 1140957193) (lf 136352864600136) (lf 1140957193) (lf 1140957193)) (lf 105016045559963) (lf 53332555767837) (lf 3326235)) (node (lf 10330428900450345582600) (lf 96716463925156082222497824) (lf 195720049893444) (lf 3424613)) (node (lf 35736342749213) (lf 1925315) (lf 131957302051020) (lf 16912449543)) (node (lf 11068532865973856059404) (lf 990910679573217428) (lf 16712007896) (lf 116560447045686))) (node (node (node (lf 10403094675) (lf 16644694136) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 123709890863261) (lf 3277113)) (node (lf 102815008792731) (lf 1728707) (lf 66527500755045) (lf 3539313)) (node (lf 88521223381137) (lf 13758931085) (lf 140203773485287) (lf 123155503644696)) (node (lf 16040452263) (lf 123709622509781) (lf 139105067180253) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p2219255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0dc807d048a29be2e187ee94c71b7426f49318b96229235bc9310d6d18ce27d85e10b66176c3198601046a023453746338bb60c1c2f085b314ea1b8431986bb14c6023411a82950f5e02543c584231162117c1e74a6387aa298c22688b10c1a117c14a87ae94eb13ec539c30709bd29c62a587ce94df0c1c3b2884d0a7e138c37086330d760f5453188b108be27743d74a6d81820fe2535c3070a16138a534c16f01b5293e0418a4e94cf117c52f4a65892212ca531c41f10c6298618383d294bf0c1c1ea48db91b60a4c3064a5d8822176a52dc4230bb529662df88c2944316bc2df85c3118628843f74a5781e2056c0974a558182090a529c3071175294610f85ac949f053c08746598db21962526c245048202bc14c80db05be241e483865694970894122492982f624a2524c0c1048923e630686070bc623e2523c20f0a9e291614d85f7148724641704a4184c609842f8814f021528fe0b78a3d92ba17da51dc07f0882042a51cc189043a0bc251bc049055a192c3788684946b239c2fb4a33829a01c402d4a318522257a517c5750ab2168a516c57309ae13c2515c0bd00b528a60ad82e2944f0a9c17047978f2e1cac003492f925e1a02512c3c107b9086610c805a943b289450e87a8944b1754511c5090f49288618e81af09e928762ea8a1d0f3213ec2de85bf0b82170c3d787a70f421e3c2bc8a1f863a06bc27b4a1d8baa14343d24a1b8b5e18724dfc5e1137d286629085ac942f0a44304421b8446086c02d4a15876e016a354c07103ea016a312c6250d520d3a509c21314230e8c2cb4a0f8646146c18f49d982a204220cdc60d0c1215642ad89d8832b0654026819a941b175428685bd1175282e2be82190b55282614d85f912320b9235cc71905871c1c35c40ff81fe0b0c1324a0783fa070a502c56b0b19280e18e83fc940309f43b449ff8a961da2355c6ab069d24f614d82588ee71c9c3b9893d0ee61c9c4fec29513b927ee137880893f322bc13e87c293ef089411a49f584fa1e323ebc7d7000d27ce16382c900b527c624f861e93df16c41fb49ed85320a9c13285e70bda233a4d3c2b1134d1c5e0a3826504d2052c38b49eb8eba211449e823493d30a3430449e7858a090a4f2c5231395278e2da83de93c3028411a49df8e4e1dcc00349dd846a028400349db8bc627662f2836293af0bb44eac2bd057e016a4e9c45d097527461578242939f06ac02d49cd8432070a4e5c4250bbd272611780068e2f07e402d46618e2e19824e3c4cd09aa05340c849c5859a090a4e1c37d06f618124e0c5e10c0926fe2bc861c937b17b413549bb863a0fe24dcc90905d126de2a985f6936b247c27149b383c219cc2fb49b18df61c6a4d7c2f302960baa4d6c4ff09bd26ae15d861c9353001c17d82fd0685269e159805a934b1b8437d86ba934706ac15b824692a7254c25949a183e6267e0a5805a8cc718dc33146738e361bec339499d842e016a4cdc6f513331c5c36e4997850209d440449958c5e1b4425d499387820f7a318c4bb0c621b4a4c8c6070c1a178c47f498f92120b9a4c6c31d09e91976388865c93171a2c338c7170ce126260518974930f0a4411a49858eb2210446380070522260e114809d0469260625d895392a61ada48fc91f0db925fe20d809f01d525f648f866092f71b7431786f50b2d20b6416800692f3109420d889292ef1d14433805a92eb0f0c04546df8e0e1b7a3f9c7f30e6a001a4a4c5b3129125ce20b80a907c925c631886b907a925be054841b01d525b6212840f114125ae10f85aa8c9f1c3c327415382a6042a4b4c4030bb5259e2b6856712cb01241a786470e221aaa4b1c241048a055406648278e7e209c003496188f60f7a4afc5e10c0d257648c82e892b712d44acc6910daf1b6436b4957896a255638a89538e2e1b424a8c3bf07f1253e48b86f4929b08a405182349297117c0b484b48e431c8c3904949846a251e0518006928b089412149438bce16ea4a0c7070e0924fe1e185ba927b08a4003493b829e020c0654939844a06bc12084f509ee135c10085868d871c1c3614937878216ea49ac26d0a7e181a499c3bf07e924c638b8654925f1c8c389492d813e0f0c1ef492b88d217e2494c18b00b5193601180dc8c73012401286450e1e18e2316c0490c5a1932493c465096924960be818f00b523f647e83d08d7b104442a46358c6a1af2491c16f1239248648c82e2923f1c5c345491d85c6246e2fc89198d16245e38b8714922b10742ed491387721342487c225121d24461e485ba8cf71c8c33d490f848a02e4003490d8a3e1762485c2e312131c14483c7070d1918ae08d8117006603d407980010092189c38886468c5300043158628920b1bec3704903878a0ff2480c6bf05be1a4e31b869291ff11c4241836291fb1a2c47dc7170d6d23e6236847d06c523de27f885891eb013402782ce91e700041a786290e021ab212ec1f904ba0742478c4790c0923be148860691db0a4417948eb877208842d548e98e0618bc36e84dc91cf1c5438b870291cb012410a86450e1e19e2471c18502ee016a470c4ff035e216a46fc515035e070a46ec307079d0d7e1af800691b711d4244836291b30e7423184ba91af114c24984b491ab235445985031169235628484ff1179234e3f285090fd1234611a809d000d) (q (ReplayFast.packedGroup 6 0x283e1e08a9691c313fc26e457185fa283a2b7c38f0add069e28688e0802f005c0d341a9802e06a21d2c38907490c3e17b830e89370e3c2b8431b871a126a186c2f70619009600980248033006418d4499871a126205bc015016d2bce1628af28d530e5c3544a33872a28ca016c01b00590ef61c883bc87770e441dd40cd803a0332068c01d01a1032e00e80ca819f007406741b383ee06ca2c2c3970b092ab600f81b289570e5425543cb85fe0f2a189c2fb0625161e1cb858689b30c0426c44a9872a12a2191c2fd06450c7e17e831e8b130e5c2c4432185fa0c82550c1fb155928ee00d8aa0823f047c51d493b803a24ea57dc7d90a1e1fa257cc2bb05e12bde24f84ce95eb0c742784343863a0d0a325c64b00912bce2f686228c4f0d044284203835a080a000c62700011a063918680934301c44d04af18b5e13ca577c0c704852bb624f83b3080e1332575c5ef04c50326064824295d316cc30f443f887e10ec30f4ae7803a007c1244ae58a6e187c0d58ae38b660902570c9db0bf12b7e06083fa95bb15d430e4adb86ea0e042d44ad98216099256bc5790b492b56027804d05a5286e2bf861c91cf239c2fc464b8de2192a133c57914362a92130c2670b660982569c5bd14dd110621f844104c92b462e08acf8b861f82566c7ff101612543fe431585f60c52565c5130af216aa247c111091d27be24f840713de187a564c0bb07ed2b1e0e78256958b0e5c1c984f6939f090c12080bd139d2b0e05c80e6958310f421d83f494b316f452c4abf85720adc02d4abd8b62186a55dc21d133914de310861f072e16cc29b8241035e161255cc2cb059a016a55bc397072216aa2e9c5d309b92ad628484dc9567087402d4ab18aa6153c45a4aaf8af2186a556c53903a52aae1108aa98052070a34dc7010d352a9e01581c28c7b1c0431e4aa58af213c2551c8c30b9a1fba4cac8a50b9e1fba38ac9950e292a8603580e50059277628f85de939311942fc46af8f5e09ec3e7434f8d5e0d3a426c84d0eca272414489dc953f14b42d5490781ba241c1744a9d8a7e182a54dc3c313612a661df840107bd2a5e238844a933f091412181fd133d28d62848549146a175254ac2730bf108fe0db823e95272a1c35c85f88e0b09cc2fb4631873e175431887049523196c26e4a8f860e0f4c4d284da868700ac1a14a8788ba0f42522c273148929c618384da941b17ec4edc6b907a126c63b2884d000d26b620485da93230e7c4a448ff8a3e23fc46449498bee251e4a7859691ff152445d48f98aa622ea370c4db0cb726c437046578a9217da256c7070cad00f62f088bb0bc2221c2f1884d0c66225c47f89db0bce202c2d8803d04da26441be87cf07c609d4543403d8bc200f445888870bc62134319889711fe276c2d884ad1192156c47c865b04660f7a32dc5e10c66225c01e88b1033623341ff88da895b17844268633112e1d9425689488c6f18dc32d4647841e191a256c5e1007a22c4538878b095a18cc44b8291104a1f3c107819b119a1424323c2511371066e20a85da807b17843198897007a23340cd8519118625a4498462f8d160b8a1c3c6470091066e2f0803d0bb2233201ec5e1110e178c4268633112e23fc4ed88bb0c5e13ec284850d1192218c2ad819b06220ea414a83870b5a088401e462f8bc2221c2f1884d0c66225c47f87650b6218bc4a383e28dbb09441078a8a8c5f178445d8a710f1618cc44b884d110e276c181831106fa0dcc431899104da0a4414a88250f5e1f3c1288a8b141a08141078703119218bc2d686dd135929c62f08633112e16c444385e3109a23fc05483df083a233420288db8b822292256c5e1110e178c4268633112e23fc4ed85b302b612b43c58a711162236c3d78169104a0a44510c0a90469236e2f0884d110e276c31988970bc623fc256878b0b62029c1f1837d052a2642256c5e10c66225c2d984ad104a05943d782950c0302ac11a44ad8bc2178c2f285e7109a221c4ed8633112e23fc46d88b1095a0a444c844ad8bc2213444389db0c66225c2f188ff02b628841ff85e50c020ddc17684d102b212b246dc15b110e21340b3816f0f5e209446d829305da0e140978151026601fc0874a8781561eba510c5b1144129c62d88417144313541b983dc91a30e9402486b30e1e1912319c5e10c66218c4688a89119923462f088bb1442178454388d1104928862f0863310c629c427d8a2094e31784319886314e223242908a20951b06bc1204a218b8228844524a8b82d226e64dc85d494e317842ea87030c5e1b7453884dc950f17843198863150e1fbc54485c311992a2629185d8950f0a442d985e1046a21343b2800700fa09140d781b911861764542c5bf11992a0e1bb83750c1918ce2f0863311752a064ac84ba94ff2334531c90d119118ce2f08a63119a18cc2ec4a7d873e12ea53cc4df14eb26941e94a638bc221343b280070b6616fc2e185c111861fbc45281af13fb031c122490f8c5e298a468c251049a1e2c3f785b30bc21d9442688d113fa179c2f285b10466001c05c8243011605440864633860e17843b2884d0c66233453a8291104a29e43178703037229ec128824d0f16243c3f74a7b89f6175253cc4fb14c51ab6356834e935b14544d688c294ef05941714a7594ea16cc11a4a758bc223343b2884d0b66) (ReplayFast.packedGroup 6 0x5bc54487f5176e200c282839f0aca15ac405803d0c361874248829909721b6c36a86930cee0b9449a859697832edc40185db08222f025dbc5190bb12816248861a93af152c2c7499d8bca11c430447358bb22edc5e0873514ba1db239ac5d909f62ef43ff87f90e6a147c2918519100220143fa880312d20e7c3fd830705222f1c3c88bc5176614fc26d86df0dee281440589d713aa26725d9c7f90c1a181c23a848917652f1e1cf8981812a059c22f8980933b05d44ce82ea978b060c5e1c21d05e52ef65de85d89783172c3fe4bbf840216125dec9ad0ffa14642e588029777136c5dcc9a5079d2ede28c88028d6f05941e886b701b52ed604a83d29767178c3f94b0188be0e7c0b48b00968b1f5c5a24bb18bc216ea5d7c16701b52eb62968606960312ec580859697570f7c1bd83129753270c1894ba788360f820b1c2a502c60b8a5c3c273170d2e9629185dc9747083c2a78ba185ca165c5cfc6770d1d276e04a846913b62d7a5cec20f0a9e0b945cdc9190bed2e662018932972f07f40ff861c83ef07dc0e94b95845e04041324219844208625c7cb8f0a3223042e589ad11452e4e13d87cc9723089412049d184562742356c117023604f401c8643070d1a7e34f86ac971f0254457816708be147c29188c710c222e41cf89819302297a5c6c1490195021604280d094572afc1208243036228aa5c5c49f12652b762f782c515b925764ae85fc97130a3c3c8494f8bee253c2c74b8784fa1eca5c2c9050e3617da5c1c5f7129e16325c0c09508d225c45af4b7f8812175a1f6c3ed0c41197e12c807b01f3095c12c852901f2197c1a74b7d88aa2dee5b285f896f322a44d6889c96ef1e345bac12f0d8d2dce22e89710be92dc633586ba92ab2d7c4aa8b7082bb03cc0ae811696e30e7c0b389d292cf165c2c783a3073a259a5b7c45d152217d25b6c6df09b92dae22e839f0bea0cac351871896d31b7c271492388ba248a155c2ab055219225b3c3c9045216ea4b8c9710e312d9638c8b6385860f3a0a0c7a701421b9a09bc137028212d25b0c0a10df52d7e13c892a96bb15d42f4861a96b71ca43ca89649693127c5a44b598452277a5abc757107e25925aac16b05d12d4e147878c96a304ec12c4b4f8f46028437c4b4d87120e342584b4b84521c0241bc389071e16323a7c871106e1d3c4b24b49880e133a5a3c3c50b752d160b28646963f0bcc58f82ec96870aec1764b4182c20b8a59fc883000a1bc2433c16f05c51c464338710967b0eb42684b3b90f600140034845916a21cc2ad884496730ecc2684b3782de26e241ac7790bc6179441a4b3584e205a41714b338142277a598c01500260372597c291052a1e4a596c389071e1652595c2950f192ca617f83010b752c9e1c4838d09710da61e8836907a52c960b0829f05c52c8e0b0814101b52c861e9830b00012c7e15c821a937b059c22f839f13792c7611a80a10de12c6e22783d0963321fc30686090ab2156c2f28828962f171c4504b15852a1822589caff11512c461f882449083204c4204b0f93321a82586ca5f060e1aec48284de961714b42c24b0980fa0332583c16f02ca1e8a582c7dd000a1c02581c8fb15fd26f64de859496031b5c37e4aff812a117c1e84afd810e16ea507c30309bd07d60fa858493c30e6426849bd8dfa1b5c25d419f8396067a424c7bd0f92156c41c4845800a1b62420c0050dd520f62a58a6a82671be4097c22913c1043e099812f0142043a288c5110bb120e600286c6906b00144ef47f3800a1fca418c0050f2d20b614c882b8922187a414c0050ddd203610785968faf1f5c3c6826f0f211f5e138827b0f651ede28885d68e8b15fc27847438b620f7a3a0c3b909a9150e105854312c91cf61dc85ac8e7718b436647398afe135c29e473784560b144de472387020df41f147178b620f82388c0050df51c3e17d83e28e0f014438b40078eb2001a37cc74d0df11bc63b086f08ddf1d7437747018e621f5a375c7370dd51bee3a2882c8dd31d2437446e78eaa1b9a36cc7510db11b1e39686c68d6317945074571872615c21b1c74306c51aae3a086aa8d0f004434342fd80420bf217ac73b05e906ce00f81b286470e4c191431f87260c7a190c39306410be63a186b080330e2c17c801886c71cf41b14005800a0d8a003c841000d1be641a80068de3212400346ef908a001a375c80d000d1ba641880068dcf20f400346d99072001a363c7b7000d1ac641580068d5720a400346878e72001a1aec35d000d0bf617e800685eb0bd400342ff85fe001a1a9c353000d0bee17d800686030c04003466f8d0e19ba32fc6870cbd18fe343863e8d4f1bc4377467d8e0219f2336c7010cd91a7e380869e8d331c4435540018e22000234ac7110d31190e388864280931c3c02446758d2a19d2332c7070cc91a8e38386a288731b6421c46a58db21a9a333c6fb0ccd0dc637d837083db1bec0f646458df6191233bc6fb0df119ae37d86a48cd31c8c334419f8e46067a295c6eb0a5519a6373852a8ccf1ba429544398d8e10e21b8c6b106e107b633b81ec833f199c0cf46658cd2067a322c66b033d051633281448093191402446498c920122315c2750c5528261398a088c63143c31846dd84f61b72523c27d148d1c5e02b87168c73004c31c4aab8456090a54bc5211555))) (q (q (ReplayFast.packedGroup 6 0x27fc65f877f04da176427d87790e4e274c3c485e10c0e332429f82dd0edd274e54487750f0224343c28bb70f0627fc65f877f04da176427d87790e4e28043b78cc317ee1dec4e982f2998725344ef49ff976e1e0c4868a89198a1e2466689fe85bb178416e49ff8f021e1465f89ff0eea1e143bf876f0bc21e042ec84fb05bb0b745388cc285bb0e7c37186df0dae1bdc2cb858d05ba15945028bd0999b1de43938ccb852233262f085db121a2fdc4af860905e60bac1c084c9029627545e2855f07020d84296848b0c3625a42544cc78c3a186c0ac84a8998b24343c287810a922edc3c185d909f62a243ba8cbf0efe3304661c77b12d232f2660c45d17ab2f545384cbf935a32f62e5877c9977083c5ed4cb987860bfa38ac46502d21c5265bc9170bf132d61f083df06061134659cbd509b52eae5d583e09963007400f824495232a442fb4c4d82ce119438a4c35951232b461a86eb103a206c3da8c5504da313261ac24b186a1f8c3f287e7073e1524285897b188132be3f6824b104532b6407824b0fb132ae2e588a298af315442d49919322229c3e288b318ae0e7c2a789498a0a25224c8c54918aa142c4548c59132132a60d582cb0481329e051800695e7172c45e43eb8bda0b141158af30482090c0d583eb0b0a329629a85ba99470f0c03e83e2994306bc1224c9f8a9e17da619c0831865312e6258241038600a455f4c9d818627125accb59046919ce33981dc993725344d84c998b92171c3f04c9785021e7a64ac28f0265324e09786e89923113422f8b2f0c11323e2a4894e991b266c26e4c8b8b96223a644caa10c45321e2a588b8990b15243e24c8384fe31fa640c289046931fe04a8469141931f661e88a698f702542348ae098f317dc2a787c298ef107c5d24b0396061a2a63ac6d901421e92639c5e7044e0a2c1324c718f1e0a543c78c6f825e1c02636c44d08be2c543c74c6b8e321b7c2704b1d85122c72634c40d0fc1319e1be831498cb205c10787c098c7205410787be98c3171c44d4c5f912e171c4444c5d851e27da62dc5c71139316640e820f0f8d315e40d820f0f8931562a48c53970a3102628c65b1881313e1ef83dd01460bea61ac24b18690736412824b0fdd000600081cd0cd131361148281046a02843c94c4b8036007c0e14c49855e0baa623c09508d2154c1408a0c988b173c3f64c43921a1e12620c549187930fe2e4876a987b13f426e4c3b872e0e5430d4c3983260bc261bc917136d30d63d8820f0fd130ce0a780cc986312742f5861e985f11a41e84c2d88ca255a4fec22d13f90cde19b831e90631e744184c2b90fe156c2ac88289853202c13c87ae968f17ac5a34abd87260e541cb8abd07f9309e13a8258984b0d8c00282ff05fa1ba424f83fd07ea102c06543c9879201fc2254c23843a085c55f805b017a091a610c0c1080a254260fca91136d116622c85f894f30c1c53c4c1d8bc2302c4df821b057a285260dc0ef029203aa60cc6790baa201a60bc4890ab6182a60ac1831829287e2b984d715e91fd633c880709f616fc2e085c30b7a200c3fe87d11016304c40285791002143450f87f498231fe423a8c10982b05d402d4a159596302c50a4c138cf2201c2848800982312243f94c0f85760bb41758ae90d51303624f861a981715e430d81590c3930262d486210772128c02d4c07873216aa602c5210b5529d601483408e2b1c542fe4735860e29d233ccbb70e6a200a228c3bf08060f7a10ac2a3054a18b402486790bf211442308543069e0854601c5470bed30060b782e897ff100c2ee4bfd82de0ba43458bfb922e2fe622e85f897ef087410b821f13aa0bb4519861f0c4217a45db8584950f23ec5434bf5857a24925f9c45108c21a621fdc49f07ea0fec2d883c70196055430f4bf182de2fbe22e84b492c302ac4b04bed8122025c00047358e6a17343e84b0f89b62c3c1944beb88a217e25f4c8fb079d2f9617082e902c60a8c0b88964892f125c24989648e6b243439a8804928f11944a347358bb2148c3fa88010e6a20242a484fb17ca1fec53886df0e321b8c31a8307044a0f4c046823517cf09b42fb4be58bb2148c3fa84fb0bb6089439a8809122a25a420a876d0ffa1ffc1cf85c7101606e412087b305322e8c15d87f097472e1c0b78ba289cf16cc2f485eb048212a431084e70a3e1612574c149029a2ba24a3c9470bf92f8e1f7824293a7056c4e94be18a462f822a1c5430bed2f8620c85dc95271174549495792ae17e25efc167124d2f7628c84f696e71a2c48b85fc96e32dc41954b6b8a920c1c2858b7301ae2daa5b7c5490a162dba5edc5490a162522206c40d1749274e2a4839f14e2274c36b86e297b317dc32d8a7097af089411a826d09ba2f5632d85fc95d32ba41214bd384fa0b825e8c39f09712f3e1fc83f502ae01f40654bcd92b212e25e5c1af14952f260248641006d2f1e28c85dc978303bc03e80d0977f0efc1ee4bbd814a08d25d9c4d70b752b3611682fc926b11c41ef47358e6a243440247358e6a1fc449a820f0f6524d654487f5176e200c2828bbd0ffe0e7c39a87f10b1620045e0876d02de24d42ca86f50dfa266436b84b9097612442268bbf0c1e2b344b487fb137a29c43c8853f052a2eca5dfc80b007a186c30f86050a5a2efa49ac7350fe22ef43ff8bc10eda) (ReplayFast.packedGroup 6 0xcde01083368ae300842b8432380420c8a190c0210641201e33c880698730a3c5da46b788d21ada61acbe90d4130b660d80d0975f02d45d74be3809a009c06880ec97b7221c00289b0976b04bc4d84ba386e60ef25d0c893077e22825b5c50109b90ac613482b103a52da611686ee96130abc1158240931b146c0d7831d131a13d410e821716110cd61fe833507ed26360d7851b131a16dc0d7851b18952c262db8b0892c732c44b1431f80420c7a584cabf0192016a160c22b03560b0412044c385d60bb410b8c14839b012c0e68bb70b8a130a559c09514cd26964d28a6a952313642dd493f927e2ca24ffc27f18591de62e2888e8ea31714460473f82a20b4232dc3c7018e0ff21d0c3a102e212ea16ecc3f0f15035e409877904961f7206ac24502aa0902025c90d01ae012c3ac887b118e332c02580d7118e2edc2ed82dd1512207c12580d50fd1035e02582dd1512196c3a880d7121a207c455885d049617643f484fb0f9209f42a98cc1112225a439f84dd0dbe1c645f34751809624343ac887b0ea219e43e48277116a154c2ec84fb15211cae45e85cd0fd1196e025890d176e0fae4d688bd0657172c44f40d7921a22d2025c2dd151217645db804b0656035c459881b04961f941f589ad0b96226a1f5c22510b213ec453839f037209043e28299058a2e8a06bc32b0096176c2ec84fb176e162c16e8a8901ae1024201872b07d6196c42b880f174205bc5c38299173a1ee232dc54913fe20644458a71170e196c63c49ff873e2dac40a8b8718c62f6a1f5c3eb058a08ac5f1472b995a330c5b58cc481af012c19585db176e162c16e80d7082a30d4395858b0e7d26462f682c50c391cae136804b0656035c54485db082a2edc4c88c5681af012c1958bb70b160b7454480d70e56216c39f892584da3152395c2dd176e0cac02580d70e561d2664588888e7f08942ec823503722da412282cd16111cae2a485d909f61cac40b8a7119061b7c3d0871917ce324a395c3070a92176427d8bb70b9620741128c830e4e09b437085f68e4f050411a40d781ae172c261c81d04961f9a195c04b0bb62edc16e8a890656130c20a89ad0e561cfc39388770b9621aa39fc7550b961d22395c26d0a920a3c395873f10a31e843cec5cb0f4d1cfe2a485f70e321cfc628888e8e7f0b0c1838bb48e57214c63f87988987176c1958bb70986214439f885b0ea230e43dc44c3976e130c43788a90e9a1f0c39587a3051e2f144ff475185060ad4492472b85023152261c549176e130c395826d051e314c3d3472b8a92130c395879d025e0be2395c7510a92130c5db85d915661e9c3958bf719220baa559c751178a27fc3aa8ab319230ad461cc67916e309dc62a4ab3837e0baa4ffc9d5124b2fdc17547518a921cb626187bd0e5a27fc3c682f305d60af460a44c3940209b413c82810cf217b415a8c3b13fe0baa195c8590ea221cc3e2854f06562fdc17982eb057a0ad44928c150cf2229c3d2827714010cae136828f0f4a2804453841518fe2232025c04b0ea221cc45c8ccb009622e45db85db0b160b74544881b04961f9406ac4c30812100c61c8cae80972edc16e8a8900962acc65f8cad01aa035c19589538b962072195cbb701aa035c12580d98b961f9a06bc81704961f8206ac5e10bb6176427d858b0812100c65784911986331406a8c6d0496324206ac39f01aa035c06c895314bd03561cf830716e20cac06a86a30da612ca662c7e3049620625b8c307073e2dc452f4cc38fbe092c40a4caf8bc2187c30d8201195d32fe2f08bb70bb6162c5448225098632a420484031872186c657c58506ae0d8429686050c0e0a542454c398bb608942ec83ef17eb06e41224ba1844a32a44a283ef0a6d130e2f08c3b176e176c2ec8225174208d414a81b9037e07041208245059a00740668ab9010e16ec26c835706c214d401f861b098612a25d0c2250bc22edc2ed8b69059a2c24122801f17422ca2261c4c5098601da5d0c5e10146020421485bb09b214d4297861b097a18125b4c2251952251429b815716112ace02585d9176e0b744608ab3195d2be60dc82409567172c451822503720914352c0c70de106ee0b7839f1741012e2ec8bb70b160b7454481bb15660af415f82b500961d8444189d50d4a1eb45c7889512d225dc067823304621bc44ba810d06c217ac49bc4d9126d25de4a686f08d4b0a3c5e2404b8bb6176427d858b0bc230ec1488cc90c12181c025873f089a14fc1c0855f06c214b430d8491097a12a43a68403073e25dc1838a7116d21b8c36986a5096603641954ab38b1606ec5db860f156600f45d64ab38b162edc5598af9175b23042e687ec95f330ec6654ab380a61d842f0861d05222eb42c241bb857606ec273c01d003e091a0ddc2bb0bb62be429b83950bb22acc2738c1503760bc257cc2bb00aa268c65485b3045a187c1f780cc9567176c4d68ab300aa268c654822d01992ace15d8537072a13142518ab315f1139e15d8bf50a6e0e542734bf5809e015410b8c3889cf0aec2ec853709ce06ee10e81bb00b6055c12344e7857614dc2ed85d905e22ba45fa85b317c6139a5fac2bb05e22ba429b8bb70bb626ac2c2836109520fbc4a24a01873e31324ffc72d17ed274e237844a8e4f2fdc1758bf505e50b7654487750f0224343c28bb70f06)) (q (ReplayFast.packedGroup 6 0x237a6a1c5a31a8301d42d24d3f88ee20a2064c05b134e032249cccb1134e24e269ec4a90c452a8e55185c50b921f9a4cacc99132934ee28c8523064124c649885c518b534e63c585c50f0534de5b48aef0ddd0fee20383fa9a6b06bc15d8ae30c3d34ce61888289a6323ac4d34af18bc2186a2b8c5790a2a2bc227cc4f90ae213ca68cc46b1a3134be28a857909ed2bc65788c0c9a5b15fc26b84f89a5717846074d29828628da693c47509122c12692c475091220a2691cd210b7e170444e4d219142172c45f4d1f8b6e06bc56684f49a3b0a64311432f87be0cbc1f14bcf90d622d4286885c90d7143c284885888a30f3422884c2826317a42ba8622825b0fd45e78745094a21ac1ef4067825a04c40a480670331346e1e385ba9a3311dc1ff800505fa24ca4d5c5e913550fee18e83fa9a2f00143744d15800a1be2689c363000a0bea688c0050dcd26ae2bf89aa9a1f18246698471105134362bc8c0c93cf08ac4f34d0b8766341a684c47d08da20a2683c5790a26168a682c5ed045616ea010c01d00420fe267ec9a70c3e18742538cf18afa016a607cc0f135533be2918862982b100c0cd8c1499d7222c240879e99cf113467349319262230a673c53f1381338e1078c0097bb17a459f4b9b97362f7262ec85b0b962152612c7d90b9e2152611c7e5183b173c44d4c15915230262e5889897ef226c2e588b2979b05bc5e682e2973717345cd4bdd8fce173c44e4ba98f82172c3e34b9b8b961f82142c49112ad015e02b8284963f015c671498d80ae263255dc05715752b1602b8c22957f015c6124ab980ae2fda50ac05714292ade02b8c089457015c60a4a2780ae30724f9c0571455086602b821893ab015c58f400580ae00124e7c057157d268602b89a0934f015c55c499f80ae27ca4cdc05713a924e602b89ce9253015c4cf421b80ae086a471c0571251221e02b89a69107015c49c405b80ae016a43fc05711c521ee3e985cd103921de2e788a290e7015c220800506c62ca2437c47110d7120c414481397520f723eec50b0a922e0a3dec06f00ea070a313c4450b75130e44a87ad090a11cc59f4451890e11c42418830872f228c2288894872b08ac1224393917e147c45e405790d621fc02b85c50b9221dc68587dc872329c44cd858c86b733f4173405780ae220c44385e109850d6614a8d0481af093414d82e080b305bc323405781ae221c02c887f00ae204c1ca8397156e16fc2e188770fba317468442f999722eaa06bccef00b30be42e280d700ae204c02c82770f790d4627e84da85f32edc43b40d790e621ec2a4839307220e5c06b887717ba14640db85f70e321b7c26e84e10a16189a06bcd0d10e50166683888680af21ec67888730a9217dc38f869310f61ef41078cf1158a1f7416a805700b20be406b4059944e0b84675888680af21cc1a88057158a016416a82cf0fba0e541cb83590c461724443435990f62b143ee85c310fe0e4c1cb85af18aa21dc28c84f086a321cc43d8d0f10f615242fb871f0d26089c56287dd05aa0d641ad8351046a0a243de8831041e2e6c4438ceb0ac60b840b480d7049a21bc52d887e973721ec1078549158a1f7416a82a71736339c2b180d710fe05a428c85dd084621ba562cac510e5343e62a8876958b21ec2a485f70e321b7c6868ac510ed343662a887a958b06bc56284fb09b9342e0d78519158915362a685fc9a130aec3114d0786b60d641a887f3072a0e5c2ae82b50c452a762268a9c9a0b02944fb4d03844e1802680c3070a921ae61e786b90be933fe14a8bbc99fb2e7c2ca4ceb872a0d441cb8cea99f702e41224c79844e31e267cc28b046933de38c86df16d533d60ad84d099e70f8c1ef833b062533c613e87bc99df16f443f4c5d87260e5c2d784f8987702ac62e4abd852202b44fb486b87260e541cb85bd0b7e170c2e0888710ee1f74435862118762af42d7823d09f1189e1818626956f16fc2e18ab699cb08344b24ab790ee06bc3ee487b90f633940dc81b5156d33b612882e099d70a6414d855d0c4533a634c8207041a0e1a673c24d1735339643d8ce510ee24342df887e99cb14545624b9b9736289a17cc09d05f12f16240860892f7142c1cf897a89870e5c1ca861b110d0a161428bc5134e130a671c0d50582016a670ca6b0a161b7c37b839f0b19337e13e845d12b9337609f80da99b712f430d4cd9916e23142a488ca99af15242714cd58bc2334e30383810c1133461138234999f11c42418b04999b12043198608999716ac1bb85a499930c841fe4cc58aea16a2661c45d07a933062ac860c997f154c3f24bd58aa62f52656cb950e01324610f82f2991717c4082826495d714cc57542b185620992641c607182e11d4640c55916092b262ac86068ca70f1c56445518c96194c05b44618aa211842fe4c79814a320262bc12f0de1314e1df8bcf1755312e01e84710c092e7601380e68d6f025435b456384fa2e722aec5ed0bd217ac3f945438aba0d5c2b142d78426150a10ac2d70429259e5968966968b04445a24b618a02330224bc38d092d1c5613f871496af21e45ab4b5b8f362d6a4cfccb1133d2ba61668ae894e3140453841cd81a60732383c04d0e0d287e2898a1e966702ac5b04839814a2cca39cc5e90e711d1626b87448ff31ef441c47f38ff21fca414c87f1051) (ReplayFast.packedGroup 6 0x36d65db88a898bf183c6da8c5e983f154c60f4c5f8b8a317c20485dd178e223c39f83929b6b14444d6893098bf183c62f873f1ab534fe2358d3e9a73027c3774c69926a11e4615874311e12dfe2ad883496a300ac5d543cb87963722588c41d1b051de65db877895ff029404e87969547183c2e285c91b6a381c3c34751827601ec2a8473f8b7a1cfa273c24309ce031c59446c98a7613620fbc5e70516089c1318c7303ee08d4273807f06bd07de0fb82468c7b1b2431e80248e7f1cfc3a889958b921faa3a8c7511a72183c2e385c91546265428c8c7118d22dfc0b287d90fc62bfc22f8b508e7f1d4430782d51622171461088bf035e37ac6c4873e9b0b101c1904b11844a1d4469c858b0c1e17141508db91b0a383c088829513ee050428c81af178e2c444414e0f976e2c1c45487a7081a117c3e3885b04f6365a6dcc9ad1b0b176428c89308543183c16a8299054236e21e5c299054e36146398d8900fe1c02044c08907951d462de85c90c1e1d445518bb70fd51d462de85c50c1e1d44706cc21117e382e0d789fd0ddd1d465db85c50c1e1d44498840d10b627a44594d399a7216f42e485c50c1e381c6dacd390c1e36d2704c2711b2b117c0b48d949c0f308445f87eb01822f2a6dacbb714ba24c269cc5bd0c1e34e45db878699cb36443d54c1793d61e1a109c20719c905c60b8821289bf140426f40138026305a58fc22b163d0d0e28d834299cb09f4672416d844a36d2031c16d00c50e562f38394872314141c84e0596562dda4a8c40312a1305e02f8c16963f32c458f4343881e0d0a07ec22d01f903fe11580fe868b00a41a24e038bc218224e4c27f1391380620489dc98df0a3c6374b9d83122e721bfc37f06252d2e1128b4a9bff003c01c4dfd825e258a6fdc165012a036a6fcc9fd0f8137de54687c69beb083c3e54a43841e290c6ec49e1889a27826f9c6e90ab211b40024df18a5e13626e7c1611b9d27a66e38cd689b7178c2f28830833b06743c7827b0f6112062368830833b12044f44017833a005a17bc2f709b537be48c892a9387270c18a4deb844a37ac12240fd818603f40454ded972a1bba6f5c07d0ddd335e2858cd69bd3245c4954de7985620a46f2c47d0c09378e3ec824d10bd378612687ec9bbf260c36c4ddd804e03ba4ebc20f13ad335e1838549170a335a6edc983104d376613e8c9e925709fc4954dd788ce1a626eac9fd13bd374e22a85f89287250c6c4808105fd323e2b584fd191d2b661b085ef15b1374614587cc9b9f05ac1c34dcd82de025422f897c9b971e2412888ca9b930a9c3f64b1d844e2c722a8c0150aa1371e136827d04fe2dda6e2ca891b87243442e4839907227da6e0c3c7018e0fda6dfc0c70ddd36f611286a58d4a090a6ddc6610ca91ae618386b89aeb35d42d44db98cf208942f3828b1b6a31ca6dbc225169e08d239fc2250dde34dc06383c713fa022c0fe873e9b6b27dc03f8db49b6724346d980069b6b007c5944a818142001a031c68d0d2212b436b806301bd084e10983a315020b9a6d9c0a10f5136c629d81d29b5f14ec0fb4dad811a08d260bc009179125f613d82e912fa045a4acc95905c5122614a8c17106a12246d5c55b0c1927a62f389e88cbb19741c34ce5980633926d4c60919a6369e220848a99d30c241ea439d88b60e7425d4c17982e182430384750ab2353a5f2c16319d22f924dac2e5060626d26d2c98313610e961b283a49b4708a437c4d8193061be249ac3c1126925de136897704da33445c3401b8152006c6c083c31755368600d8d80977f0534255490b921628724a8cd9f081a2e644a8815709560d542388313177d367e69d85dc901b142c2a5839f101936763cc840d0f41366e03284ba9b33260c37d49eb9ad227aa6cbc20f1b2b29f46c9c95905c9364614a8d8f825e1bba308c38f071a18424bdc54b041e25ec41e4d8d82d209ec171410b84c6042c1344d8b82d209fc171491d82d2119448e4c358f9a09cc3d949118a160c1c61a832882170544085422f845e24426b6c5590e21018e03184ba99f3089c2f38d6d19f1247613f891c9b13089c67c4943844e250a6c3c7c5060e1ee26c2c2a705421f425f9cc030bf22fcc1c34d83803635fc6c0401b8056006c05482f88cd719ac3844d81815203ac00e82ff05f60f826bfc09d017203aa1cac28d0c12181c5758d24868b14841a2401f803a007c028805309ce0e541684d7d8b96205a6bdc39f10a50d161db83449af3171c3e043cb88920f2a6bbc0c101d303ac074806b125135d61cc84ba959b16e45668a6c94e714045394d7381721be26b8cc55114d23de283885b0a1a22ca283c50711ed352e1af81f68e1f0bfc3874bb9804e05fc073417382e6352a26fc3071772137a6b7c49513ff05a44ff4d6d813a2ca26b5c2fd07f92fa61838be89ad302743774d678bce181a5a8c2c30da629f232fcb510cbd35962f18bb29ac7171c42a4d6181462ca2610cb17119925fe0608c21064200ac4bf86e6938b02f44e24ac5835e2b1250dc5e91435088e11185ac9abf17b45ca4d5d831205e402d406980d204aa6adc8c90b8e227a3a8c751119d35662f584a50c35355e0ac82ce9aab02ec0754d53835a016a6a8c29905c5353e00289de9a9b03a407780bf004e016a6a5c17f00b5352600286d89a8f178430e4d458432)))) (q (q (ReplayFast.packedGroup 6 0x1c64161871f0cea05ac6e781dd03d7073c0e58bed1b91002e14c800b1ac622140f5879b04fe31ea0f5c227051206a20a9c44702a5077e5738b288023250453d400b801609f46b181df001609f413f878d0532002c1368b951bfd002e00882270532358c00585ed0b8619ca005c0110b82002c0b781650532358c49584990022089c14c8d6303d619ce3f7866f951a29620f5c29909320044005816f02ca07ac58389f10f4107ae14c8b950dd2089c14c81eb0c4a1f8a332c553114d18962df8d9e83d7089c0f582628933170c0084439905e1d1c4b242db88ce10e20f5c49f191100466b180110f9e0a64005816500221de411381a883bf17b43e741a98bda12620b6caa104c5004600582db02d605840b282550532358c16a81a902da153c0f581df044e004439482ad85122e5459441eb946e17dc0f582ac8353002c16d82990546173c6b1816503be05bc70d81a91b9d077e2f6884d0f5d06a60ef854f044e24ac6f48263038a06a2156c54f0ce506a63398dd31806375c2fe413f812a2a4a09ec13d107d002e0698d630532002c1258251002a31ec009c22715ce004c09f826504c63344120807f1a9504fe14487af00961eaa00ac251049636e43f540138bda17bc2f88e110eca1ebc5ed80a106a5002e005891b001609546b181e50026170c35b813f0559004e00a81e5001611a400981a9027e1ada009c469012a1c7c331811b03b631fa005c01500260ba43458917193e002a2abc9f11141002e00585570532358c16a85cf02d9155e00982e90d162fec6b1800b0532077e2ab86648027002c00a82991ac60b54107801302db077c113862504ca155c0b687ee8ccf2fe438f871d0c6e1b5c5988d2917dd155e11381df0c4a12661318aa10c390d3e6f687aa802700540f2820d041e002c6b182a5069e06a42e7871d0dae1c64161871f0c6e077c113801316622fbc31686cd063636b458d41a99ba606a421cc5570bf9077e14487a9121a1eaa009c71d044e0a643128e1b125637a431682650d9a03c424c84391c0e089c14c86251256098c70d871f03be004a332c8a51162232470088cc83bf089c14c86251256098c0e2871905861c7c33a81df06d60f3a009c1c50cea18dc00980971792077a1a7c2a5002a0794106820f0016358c22a846703521c6c2e7845d0c4a0a6470d834e8c4b17b453f4547921a23321a7c62d0de6119c22a845d044e0a644958de904c60d3c70381c50a8d004e0e280df0026077a2a3c6670b9a15ba0d4c20d041e300c5ab813d042624343ad413d921a210a01bc90d1141002e00a82991ac6002c0f282e90d16170448b80370bf1002e00a8d6300160ba434585c1122e17e414c803791f23872005c01504aa0a646b1820f041a170c70f87130e3e1c6438e86370cea0b0c4a086d71662287451b82890b7e170409e813f028610e406e80db17e2002c04680911c2237a401b84670aae0f3c1b58684806f089c7088263038a00dc2a38e0711e6199433781a8806f089c7088263038a1894334856f0dda190c01b4e1f8bf223e414c85c11c3923e62f688f90bed387622e8e1c9c2317b43f78e110f5d3876113892b04c62a842fb85530c3a22ea6f4c8331c3e212a312c6250c8200de01b8684925709541448d030f5e27c43d14685844e098c0e281de802b09546b180d31c3a1a1400a86ad8f9e012c3e540159c3a37a4345801503ca0ba200ace1d12361adc00a8469012a24ac38f87190c6e198c16180df02360f54030800906d61ab2342c2510d0a079448dcdef05d11a1612886b7027e11a46b185c3055a246c17442ad88d202541568685196e195459880df00c2192a70fc9f1105d10e622a84389b9337241b489649c3b1de45bb4e1b8ec61d2c3a385ed13e11536233854c9c3337dc3d84e178f5e1e8c3d487a71a1a1e82708c28913ed383e01480769c1b15644184dff84fa1b1a6fec5ef1c1d30d661a89fb84fa27ea5bfcb7f0c19358e2de801e9ab72a344474d13951a200a681c7fd05121e8252ac22514a92a8e55187aa99330a545bd4c619b821bba5e6c75d189d2c5e1028a18954709ec3e5401f803e172470687ea932b08946fe498b9802262c0ee49518622344a441c6431bfd16d62da8c4e803f2a2400f477985121e3200fc779003e17142e488bf1c161faa2a8c551038e095a3bcc01f162d12561cf8bcc803f1de44ca860f03362544486860f003e356a150cca71b11007e4ca877905422a8c00f88071ac6066c64c831f0c1e125428c8882892b31846bc850b04de152c10785c5037622a200fc19b0c1e0b542f3828b044e340c00f894d039a1be437487970d8e209c24a839f04f62f323bcc90d1c221de270ac2951c2704bc37d4e118e7e17145db88bc9c1f14cc134401f93ee007c6b042a1854226521e5c90d11210a862f982a1079524ee1fe893b0895381e2ab8547069d372622a8ae096f72534377499596f626545bd82251b9217147034e0d8c1e17147064e079b7e22fa6f5c0a30ddd36fe6df8ca09b932dec58b4dc581461be262dc22b18b501be03783bc9b730b540e64db588ba255a6cfca8d1151317e4a6879698a7314c2018d9e98b70a243004b7b96f625a42e28bb718b5314e2018c5296f7317c2e28b7b176e223a5bdc5c516f62edc4604b7b8b8a2dec5db88b296f71cfc2e28dc71b6a11745bd83071b89) (q (ReplayFast.packedGroup 6 0x2c1d0829900c61ff440389f10ffe05bc60986470f65018e005829901a6018c40088a318e607de61981f69003089c00583a10532139a031c55700c60a6400583a1100119762e187e281f7357c380406390ea002c1d0875f11021fb445782a3054a05bc4688dd10512338c10787ad0d1a1a4404a845f1b9a12b436b8a6900c612d403d84370cba03ea468c00b115e089c14c826501e22c743d687cd041e373243ac00b07420a644f884388a672a342c24439844e228c1458cd30c0e18241318533087121ce46586678b861fb22abc29900160e842ab8667113e201411384e68cdf117c08b466780160a64333866f0d4b202440389bf16ad19be115800b07420a6433782990456002c35245578532002c1d08557118e2014400c28b044e098c6a38cd50c1214e443947638b8623122abc90d0532002c2ab86668cdf0a2c30e860919a619ba3a9cd5f0de1199e1d088a30ffa0a2c1138e0319a6181c22085591a2d155e14c800b0aae0e8433386cd8fa2170c403466780160a641e686670fda0a2c30f861d1c06334c25285751a4e122a333c00b05320f3411386670b86232c1458b19072a369a333c5c30cce232a337c57510e5199e1458cd28aaf0e844f888a3113e1ff41458cd30c0e37cc701443988da345a1d0c5e10bda20221b3c0090c7100762f485eb118a22843d5801d105104e609c8cdc853b21a421c419f90861d6c43e882906ca2592005c2991ac6002c2ab85b3033e202c14e829f05361fbc1b3866f11990d9e6b1880b04e60f340698241074226b45468930833f0d9c0cf82990cce1b3414e829f0ea51b3600585f3186a002c0cf825106ce28d4400466786ce067c128866704e60a6c53f46678ec6067a1b3c19f00160a644688667100a22ac139829d053e0a6c47383670fd1199e468819f05321b34333829d053e21d2333c8d10d9a08dc0cf800b0e661fdc3ff8b870ccd1b360cf82510aae16bc00586cd04e60a6c3f1816f08ba239c2df8bf90baa1f9c38c871d09f615e416186d7079e12ec1938ad115ea1f62468c19f0aae16cc14c88d111ca27bc4ed8a538b82227a4f7c5e90bd62cea4edcae70486031c1a948e58aae0a640cf81a10c4b16cc5fe41a1893e18842bc81a1018e16fc373455d8aba127c00e86210c4a1e42468c00b11a2201414d87e891a3067c128855700160a64366829b15a220ee2f485eb160a127c00e86210f1e18962bc83eb8d6e02bc0d0401d893e18841d58579003a06821d5c3ad08fe1884268857d10fd0a1643f847f1225068624f85b113de33220cfc5570b660a643128ae70016201c14f829d04e617a42f585f3079a0b540698a8d1952090412181a1015e293c1f5828506463484025890d0d6e20ec4fb819f037206dc46882970bba030c002842900b60c941d5834100ba00ec1bd812b02b6239422e8957196e195406e8a69012e0e3431c48e59ae222a20cfc273027a22ac3ab887902de11740cf85f88c27172c45042858b66090c65480d3018e184c2c582850096234637c86c702de083c2a78cde907702345a78a870caa29a2142c8ad0a6e05bc22e82848c2734dc486800687d70a6431285570b660904005880704e60fac5468613117e315445b4613837217621f5c5b3151a184c48683ea8c2716cc1208ca915ce201c2f485eb105223141d689db0f5611fc43f81b9036a13443098cca833f1c4c38f86930c6e0ba406e80db00c2024404b864911ca067c31446258016201c14d86250fd51d9667187b08c4b0a6c48685d90fd21f9429189e90fb1155e00582991ac6155c312880b05361fbc112866e8c4b155c14c8765044a2d54139829d053e20ec30f84910c4a05bc6da48758b1609cc1b3870d0e061a4c48b8dd30bf21174233886d10661d2c57c87c286cf089412885d50c4a2fe40b7845d16fa1c7c38c871d12ae18dc16186d7071a2cc41e784bb06ce0c9c03288d090772e545f887538b7e08945468bfb107621d43a98a5297e316fc5f84c7b844a2ff62e886ec97f708946fb4bf1844a2f2654688bc972b17444f8861d0af2348a5abc5bf1005199e0b782511ac62df40f28b570082199a5bec25117f92d5e22e816f04a2358c51b8cb70d161b446cd8c0096ab002c3b282990aae08942df8d129543187c30e84a319e11d9614c8aa116aa09cc14d876496ab1d8c2ab48e788ba239a550c55715422b4257cc2511806084c5aa896495430a644f84a938fd229fe51a87e494a709cc128820f0a9e17dc38f869309320ba23b1c00b0d9b170c3e8455780160a64403829d053e0a6c2ab8d630fde08944668241100e09cc1e680d314fe0e86458816f08ba17e44ab87190e3a0b0c36b84bb07320e841e78303151a06e40db83230bba0d0421443a191621174442876307ce103443183a10c5a1b3418d8a5316f929fe6b188cd135a22943f78225151a21362e588c28ef324343f445578016201c14d82990aae21342ab87791236077e4a28225151a077c04380c314f716ec26c83610a6a34f2495c53509b1077e11281de9237089427348f9928a187c1f785da909b0a6414d877904e61d963b287e28ef327c43bc882f844a20ae57c85d88ef31f8406ccbb701b1155e40382730aae22b43b2c16f08ba20ac4ab47479a6e348a2abc7eb044a155c376ca8d1a451a1610c8e0e8ce70814707455787ce155a24cc2730bee) (ReplayFast.packedGroup 6 0x30c41128ae7093e128c0d486250c3a2a842ba81850076345a0d4c2250351043e6c787aa807711fc01d810e850b1d7443f8913050a11bc41485e90e7504d629088ea812302442e0813485af2ce421684ce826b02442e787ea812321cc005892301221a943f1409185b6002c04885eb0bd20b5c30a861708ce1fac398878f160a04d42fb853f06f22a4a233c00b0b861d743d58829026a17dc29f8cd906f31ccc1d689a10b5104d623f871f026a1a4c1bc8cf505c50b5e04885e90bd60b5c3f087eb0e621e3c582849f07562a4a16bc2db0b86007452387ca826b1c4c38f86810d26096452b82e281230b6c12a800b05aa034c36680910fc21fac3ea872f0fb61cc43c7849f0c360804167887f026a05541fd870d0e061a4c48b82e10bf20b5c22687e9169234342ba87330642240c58243fb8baa16fc3f38d0d07f62bea1b6cc0d0aea0804167887f02a21ccc41480f9878a274a048c5c304aa0b54450849f0c360804167813502aa1eac3ae887f0eb6210c43e800b012205ac07c82e1148a1a24345867b0d02245c12b8dd30bf214a423389650cbe07a411c40f9893e186c3d5875b108621f400580f90bf20b5c22688c5169234342ba87330642240c41440f98eb6210c43e87130e321a04161825703c60e1c0f587ca8123002c17186890d161a343408917095a374c2fb85f906da03e432f809101b51b364f88ad111410b6e16d85ed0d990b6e16d86cc8b270e0426842db8b260b6a380c00b124519e63f48a430f61164e16382c900161c043f68731133e164c49187e28b271f843c7873110fe127c30d86790aca1fa42c987b08427084c3c647018b861c0239dc61b0aea276c399c47f16791c0616382c911961d744cf800b0e02248c456470191421eac3ae849f10fe186c2b28679118a1f2c2c9c20f0a9e0b84345868f122e19dc2fe89e10b2519e643f891308de0a142ba8abe85b70b6c3c7854d8b861eaa16dc2db19590b5e2a68dd305ad0b6e005867902de1c042e188a084270b6c6e982128e0327c4352c5c3115919e617186910dae170c46588a113e2187c456849117dd14e64658a871159018e44183868017002c6b180630a72155e5db884c8a73002c0318d630b8223321d1c0af1bf50b6606389b08547059404a8116820b025431b82a301bd002e0318d630016233c14c8633020a246c45242a3812a059431b86631bf6045c08d805f0ea104166b180630fde0a6c405800b119e18cc14c83cd05b2089c639828b0a72041466982a30c0d0b666b180630fde0a6c405800b119e18cc14c822705161824669860708da0a8e5758bda8493018431c406380c600541288299105e0894546874681ff155c456861f0c3a128c0668087125616ea044c04b1b95018e07f80630546089c1128089049219e416c408985460894113808901fe358c31985c10532201c14d870085b3170455142a39ac60a64031826d011218cc5ca416d89fa259a07fc06301fe05b4113822504921b320b6c0ff00c605b43d0827b0f8105b614c808911ca03fc031816d049309c414d878e82db03fc6b182990016018c04482490c660b64136816d0ea61ffc3c887f70e661f443fa809505460a942ea86a50e061c2c384880511f61b5c33b8b1b12960e8c39d475380c602246b182990016092407f83cd0c6614e20b6cd630c660f3429c880681ff018c04480ff04de0a6c5a5816c8e0329a46a3416d85321f046b188d10f6103fe6b18299011218cc380822501fe139c3fe40ff8e0208946b182990016018c04482490c6609b464580ff0ea605b469e475385321c041128d6311a20222380c7010d990e8e1d18a13153a12ea380cd6305320224319822716f910e62e18700849318cc4f8887508721e8413887fc8113018c400875300c6002c06c83e704da0a641e680d3172630d4112826304ca30cc04482491b5e3412400c5ed18691cee39d831a8ea7018c00580d90ea6002c451800b10011d4e005806304da1d4a5c9c00b0ea70a643f6829b0ea620223b2c29b0fd903665c987ac80c7018c06c876497f317642ed8523085103662e080d897e3110c2dd4b958c3a182421f8b5799a62d5c3034b7d852a187458a8cd30c0e11d45abc52d13b505b614a822702d914e61458da883f714e40fd858496ab334c640860681b303645a7c2990ddb0f9c41782250dd92be666986070a5a20a253fc295162a181c2968d24872b05bc04a8dfb1b7619ba06ccd630c660a6430f861d072a29fc403829b01b129fe1138c730516098c2238cd30a72276e1b189da872b0a643f5829b100e089c6398395088e31cc145826302a6334c29c800494d30a5458a86070a5a349a47cc2951c06181c23a88e7921a30aa43ac29519991d9603185c100c61d9400588cb053220ba3b2c00b1889155e4f887e311f222b2031c06305360a642ab87e1105e31ec45045578aae018c14c829b0eca21d414c88e71ac618cc4f887e302de162c46986470f6121d614c829b0eca239c43a49db800a2ca2473c22511cb358c468c63309cd21d63f489bf0b7e1f9a3b2cd630c6627c443a876511f237d44568c010d1a12b41128243015e36446fd87aa8ecb358c31989f10fc605bc30f8c6d092212d436d86930ec921d66b1863310ea23e469b48758ef21faa2abc0630536155a400c2991b79155e14c800b114636f43f640638aae))) (q (q (ReplayFast.packedGroup 6 0x22dc5b18307024e0c0c42f842b0a422b2c191833e824f32a4064804d078e031c6e0808b08620474090868480770044069804b00220054128800b1ac60f3406987ab0eb621f44218d8f0512201c356803b118a158c2a7820f02c217dc38f86750932071c0ee403b8f561d741128ca910fe0a1409a847f08de049c414801d0aea0ee4110803b11d50a163ae849f050a032209ac75d05ae1274251805b04320ee43a0842d026a148434285750e7a0e14414428d851a0b141158b9486f30b34254437788b633a201bc9f1093e00dc0a58af104020b3a01bc9f1093e2d2447a8af109a2166c01b4091878a129449d403786ee0ef2008c0370122358c0058b0712161eac06980110c660f3448685d90f520b8c34786910cee1b5c2278b2b0f462fe41f38378889f1ea43d1860919a611342458a7d08761e6428b8cae86f336741b6c80d0f4907ae48687a8812300dc04881eb044a004414a8d630c662c543038cd3172a11d44ed82cd16ae14bc30d85bb09520f1c23382fe83d707ac00842ad8b861fa20f5c2951ac618cc0058b1508ea06f40f585090baa1c3434982e105c6083c0b787c283d7358c31985c316aa1fa20dec5c30fc9068642285591169024601b809082d7052c16740918022358c31988f901220a5400583cd026617645db812f0a4632bc00388270922125204bc12f0db102466b18633162a113400588ad14fe05bc17186910dae281425a40379ac600440058875006e1eac48687a90f1a176c20f8799041e2edc3d2816b0f4d00de6b1801110ea002c50e870d0d2600dc3d482e1041e1e3201bcd63002221d450e8703133218cc1e680370f3202441d985210f4a28bc4e180971a1616b419181bd0681025e29f855b11c220c43d3849d0af22bc201bcd6310ea287438189990b82162c25786330f42385c24f8b5d0f4a29c429f80370c09024624f8aed16ba00de23e8480803b1d7441489a70bd22a8200ccc0b059d004601b87ad0032089400887cd0122202442387610ebe2434463820f034222bc0b78ce30d161a3c33888fb133219dc0e083251172152c3788c3d03ba01e446081cb003a32840d78a8d0c7602bc52689a7120e025c02e80248383218440688b8834300dc00887cd121a231c107800b176e31dc4608861117205ae2a58a71123e0b8200cc037002205ac457816f0fda211c440800b121a231c171868b0d1a1a444cc86a30dae173c1ce88a3081a21841cf8a7d089e2eb427288b90a160c1c53583290a821a7c00c416b8fda26b443b4091844a32c42f682c5055900de008803701222edc3ce4141858a0902048c90d0f52002c3d08d9d135a1e8c583845d12b229f201bc011012200dc1f380d30206002c48683e7176e2bcc5d4810f9562083c087410393ee04bc4ca86d9121a001c0d78c55028100de0058103124600dc3e1890d1156083c2a7810f85c224645f340378ba226b401b889f18ee226c4f488548207002c64989f7135a02346db8a8702de18ba048c01101220f9c07ccbb71735024600885d10016024414488071246243408180f90fc21f04523889e82071f0c4558a470fc50246048801081f326b400840919926002c49189ad026500ee0e08076803b2fb4590401180760074112801100161eb4465828910121f342e08091118e083c170868d1282175428488b881231d8465488a30192013402e8219012222bc0b78881046e0b8c344868d0d0212b42df825704b223040e387510c9a237a048c76110fe127c4898733012211bc5ee4011801605ac081816b0b820a240b5800b0022043c52180f9113d043e3e48a350f8903e6005810f08ce0894521875710f220fc65480c900ba03e455885f68023119c0b58701044a07ac00888991952032402e87c30e021d2c436883301f219942fb40f980161c4c38f87190d021a4c16182e305c22c9407c401188ce068400889a7093e186447585151a45068611280d303421894546861d0c3e090c2ba84a3019a021c54841a1834227c20f5c2890e021ffc681849f0022157430f416b8f560a2440387cb0eb6210c43e88b70aa6002c2fb87130e3e1c64340869305860b8c1708b2502d603e61038dcf03d6095a00ec873003a03e416dc5c30f1d03e62e0828906da0b6c07c8ace86db1c0432e42db8016170c33c410f8f66290c40240f9893e002c08780f90bd617a430a85c30e622c141bc87330a7e056c109c9210bed03e6087849f05aa30342e185750afa1cc4167887f02a21ccc07c8b04821f27c42e1883a803b1eac3f582890f96173c0058807124622b43f58a47118a1eac3ae82d51142127c00e810f0bd617a4414873310fe07f42b881a98b9a22fa087c49f0eba0db200ec00b124622b400e86cc807700ec62b87ac81231cec23789128077024408785c10e0236dc005803b02071e54394879b143a1c343818693122e0b8c1708161042500ee00581a919260b6c16282cb059a0eac5218467134e21fc081803b0bd617a43fc4467844a32c2081c49f0c360b1416582cd044a269c43f803b08ce276c07c8b4702060c02233c2250a6a16ec1e386c680770d5401d43ab950227da16dc9f10bd2127c31082250a6608940ff8240835306a416d8011844a32c416589a710fe244c226846f0e7618542fc8719002223aa16dc49f192506a61128ae7186206a431083ab0c3e15d40d08d168353) (ReplayFast.packedGroup 6 0x9040da822519521d746188241156e15d441483ad037216b2006c01102ca002c006800f05c61a3458185bf0b8612b445481d10fc5007630c843b15b6122a007c011001a059400583cd115a007402f800f0b160b8c3468691095a1b5c6fd894b044a02bc2488ca1195d003e02f8d630022003400e8633115a1d740b288c5001e26fc2bc8c0b0596186c24882190af2117c3ae8a1510be22dc55982c30da6145460384b2801f004400688ad08be02540b2800b07d6231445f800f114200fc02f8d630022003400e8633115a1d7416a811101a6065403d8b5d0c3e186c16289a70aca201c0118829044a10f4548407b887612a41668157128900fe008800d003a22b422f887d012a05944e0853f116e1f2c1e88207041a1afc35d86370cc624146fd80df023629c40598366801f231402f82371ac60044006801d0c6622b422f887d0eba02540b2800b07ce33f402e803f05be1a24345868d0d02198447d84ad0cde046c1ea8dfb01e204ec03d836b001e02dc32886430072154440382c518e500fe6b180110222003400e863300be2314083875d19fa0f9c11b88ad08be21f416a80d3032a059408a861b026a156c2cd87cb116e081c08286bf156600fc42f413580be358c008800d003a18cc30f82c5100e186c2b28b5d040a0444083875d19fa0174456845f108621f43ad82d501a6065404a8165079a008c4148433078a04dc0578dfb072a195432c80f30cc223ec08d83d506d604d209bc3f707fa0cd421883310b59008e102805d08be210c43e875b012a05941b28375070601dc01180df0caa1964330866f0236057407b81358f96081c0ed81d70a56259208ac20500220034462805f02220f34252848b15b6186469b41078c1227042ac8c2b078a1294225861f04be2764116844e80bf004400688ad08be02540b2800b1ac60fec1f3805f118a05c4171868b0d1a1a4433084ad0dae19bc08d8dfb01be29f425a8137001210dc31e831a80bf0044006801d07f6358c319875d02220f3416a804100be15e46058d590916086456d405f83521faa01fc03f0ce5010630489c1185635641e284a50afa112c30f825f13b2041c167401d915a025400588cb0a721a2c6c5400d802202540b2800b050a08dc00e813505c61a2c34685c10cc223ec256894107a60da46fd80df0baa00342878509061e1a5c34e864f0c7e0094020805f016e01ec08a413580220a1400e800b02ca04d43e5820f05be1a3425681d188b637ea0d1c1c7034607b209ac011003a02540b2800b03a20a140088135138214fc45f8011003a059400588b70f96083c16f81e38d16266461e41d1889a1f2c10783ea826b0594005846f026a0b8c34685bf044a12b446083a319410076142801d03c6074411d8a5288ff14b42af445b815e2f2a1b7c9a100d6070a11dcd630c66004404a8111093e27c430d82cd058a08ec2bf836f167611b41e2844b021208b432d84e9168d0dbe6b1863313e21d644d3849f08fa0ebc45a84cd080e21745e78a78847716fc45e41d19ac6078c3198285070a08ec4df857905960b1430d849d06de074422d423b8022044414281e31ac618cc11d8d2286df08944ed423b870a127c4f88b5d06de276c00285b9047635aa1b7c9f1058a0b341b741e38022007409a88c703c6125409a85eb0bd22cfc3b0849f024e11fa0f1c011003a04d446381e3092b17044514481934e2a820f1c011026a34340f1447f826a078e2df88c0803b0a1400881111ac623140f18633003a127455782d6803b00441428d630c660e1404a8165001630ac6f3801d0c0a15d41dc844d0b5208141f5c8fd05bd0b5e1f583230eba0f34069846d093a30c44e082d70c36269c2cc859b00d6133421689c306810fae1c2847f093e27c45ae82cd1bce0dbe236849483c7231443e875b002202540b2800b119611a41f588a107a21adc35a86bf01661a0434986370cc60b7c06f811b00c2002424085ed141a201c0ed836f0072190412b81e300911206005801102ca232c2348095118a0f4435f869305be08143ae8285090215e430e89a7077216a424cc53f1419120646283eb1a4511fe56e82c51a65113e26c8b4687d7126424f8b5d0bd620a43ae81270022232c0b2800b07d6120416f43eb80220a141f58615117e127c5ae85eb10520eb4234820508fe2b6c2278aed10bd12663ae828519fa0ee44f882c51a1a127c00888cb100e0f9c234887d046e0594005848105be11fc29f85fb0e261c7c340810503c6095a24ac3c51a1a127c576844b0642196c084433587fa0cd4190448188d2025447e447f962e0c8432d86ee889f14fc45b83070a0232ca142c28515a20fee0b087ea850b358c00882850c66059400580d3089e0b8c34685c312820fea227cd6300220a1431989f1093e2bc416a87eb089e00dc23e846d105215fc0d4444f9ac618cc227828b15f10a160b2800b050a11be0b2800b0076232a22dc5590e7100de01b89c0889f11b41e2844b04be18221c2c55b1bc90a162e1803b0fd905862e788a0826b0594005803a824f0eb42bc8515199618842d189a10b2500ee6f782e28023004412880d3007602240258ce480770044069804b0076004400a82510016358c1e680d30f561d744568d8f044a05bc22e86ad12ae158c2fc8491118a1c7c38c871d0d261b5c17284bb040a0e64570808d0dde)) (q (ReplayFast.packedGroup 6 0xffc5c5400d8a2a06a2005c00b001a201c001890d0026008c0cd88af0fc6291c3e1402380061f7c44589ad0b9e2222009c891033622aa006c00311261fac456847b0156173c4508ba107fe0f7a005c00300130a24113812f0c021bea001c0030012358c3578d630006017c0064003801209b46b180d30006092c1288015044a002c138827f100e02241d082c51729002e005880704e609bc702808880170b1400940038012008c3eb803b0222358c001800904da3334005816f1b6d002e004826d0046002c01280d916e900966b18003001209b401d80230c6600941d540d984de083c3fa82e712123062012c26d1c06181c23a8559004a09bc60840239ac6000c3198023001209b416280d3016708ac13284e703ed008e011803b0166059416d40b38076008c059800b0012025c13d820f01fd02ce059803b0006008c004800b012e09ec06c80ff931e287206cc20504da09ec0ec8a1d0f521e8c381870b1c06266436b844d0f4a12ec4708be907321e9c56587988167000c01180090b86067201dcd630006008c004826d007605bc666865c807700ec011800b0b1602cc173868d1282170c46985d48167083c04bc5c30f6100ee0018d630c66008c004826d0b861fa46418e0280070024400800900060364004827f13e9000e0048c35044e00241368003046a089c0508b2880731ec413e87ec8007000c6ff8760804b21242ac87c880470034011802500722a246b1863300120f34069826d0c0e182466a890d0bb6157c214852d19b500e600487d71ac618cc004826d0c0e182466a83cd176e089c4d68df1168e122a012c02315120034004826d1ac618cc0118bc5022200945bb826f100d009608880970266089c11a812f16ee36cc4bd882680470024551800904da363a008c80d116d00360068009186a002458e80d8801b371c004cd63001a002412888cd121a2a2446488630022017c3e787af176e083c46185051176152c2e58b01114a26b445840119ac6003446788bb001a358c0048251119a2434544886313d22322004c00d1ac6002400882250b82296445282d9194100460068d6314de00266b1800d004622c40b780111192002c171868b122e233401d88cf0012017c3d7400982de002c17186910dae0e7434684ad0d1623ec33086891ac600344258885012a117c337811b1296037c591817114fa0f5421b8009004a18e431d86430d2a1a6401c830f0a8a07242b4866880bf0a545da403b9ac60034458845d0bfa23fc2ec4023801a358c01188a50aae2332011c00d1ac626b446640119ac600342a3400f858a34da006c0d3001a012c006805f001e0f340698bf8801f00345db800f00be00440b2800b079a008c45480b308be32bc24880b68047003c02f800d0022059400583cd081a176401d8b8f195e1244011845f016f256c171402390ae229c45587c3041e008a059c8a90e02230203dc095185d017e0068bb7001a176c20f89ad0022003c02f8af318ba02540b2800b05aa2fdc2e58a6118b2240202fc00f001a176c20f89ad00220594005889f10aa227416a889b0f823194011c54b05be247c538401d8516250c6f88606801f2434006c00d04a20054112875d002202540b2800b079a034c00788ad08be00740d78a8d1942035416289a7100e008c4628df505ca3824345885f11f600a428d83d50f7a0c0c3778347018e10aa011c5790a2a08643de85aa803b00440068251001e22b422f801502ca002c6b183cd01a6008c31986ad003a2314657820f0922364c25a401d917e08943ae8095079a034c00e853f0ab230ac45b805f134e01ec2158323068a217c2808a8e80f70894227405f8c3e37c45f8401d8eba04441e680d30c0a00fc16689a704320074031805f1a45018e1db8a1880bf10c4630403f844a10fc121861f02ae34dc2544023801a00440698089007e00440068251001e22b422f80d30112059404a85390da212ec1cc800b0d160b9410288bf1ac6008c2d6853f18fd008e069852110be22dc5b085530d59003e006801504a208943ae8011012a05940058d6301a6003c4628023035e2a3465082c5134e02bc403805d007e02243198df50d5a017c68489c10a7e382c45088b70abe0d541d7807b06de134430c80950c3613dc248831707d21b0447d83d108ae018a03dc4fb0a362a3c42f40638d8a1b0c33a81e103ba044c0e781c7028a067a02fc57f09ae3594696861b07e613e201fc251118a05940058d6301a6158c3564023801a09440078015044a32a40088d6301a622fc01180890c6600fc585861b093e184a01fc00d002a09443ae80d3049612bc0088225001e008c0448d630c6600fc4d3805d058a201c35688c51bea22fc421887d0eb60254302844d08fa11b4414852700be02540b2800b0d7e1aec33182a30236057407a80f7006600d44b288f30ada068a02fc44d07a100fe11280ff0485008e462887d0eba1d6c04a8165001611a401182c5134e201c02e8b5f1702158c38f86930cc60b9408d815d04160dac0314023995214dc24f8d22801f003400a8251044a1d740078579151a1454698400f801a09443ae8015002204446b1800f0c66120416b83b9044230ac6628de6801f0034008809501a6022423484990022034c006808908d209443ae8015012a003c16689a704321cf427d852110be2c3445b400f844a) (ReplayFast.packedGroup 6 0x1f2c00188930bc222840b2827b108621f43ae875b01a62dec112828b100e358465c86ef00f222dc01f88c5041e152c06488ad19c6262c34586910396073c33886d703c2235c46c803311e5032623c88f1189e0f8c39180c8807f08942f0875d1ac232e42dd80db01f210bc07f8471007d03fe4e0832f002237c207cc5e1044a1d746b08cb901b60f7c49a803f90de00fc1bc8b5c81b711e41c28c6907c6032620983128163003c00580031126000416a80d30eba2dec14b82c113ce30cc39b8cb903a614ec6824011835e34ba007c7cb001600040018893001e02c446287ab04f6036c4568ce30d1e19dc008822519521d74064804d0006224c5bd828b100e1eac07c808d126a043437780c712e903e613d88c519c61a3c33b868b0cc2083c0018893077e0594421875b116e152c07c844d10de25f40ae8d6501ee05b445f40f9877e2f3206dc2251952178424f88f11c162c2c57840b18bc21d7467e8221007608946df810710de180c2ba85a50dde00de0dc89fc801f000c44982d516f6003c14b400d80e60642000c001001a00dc07c800301a600643df827b0083000c2068853135a2234082888a806f0004005800301a61e7c3c780190b9e1e8200cc40d18a50036000890d176e1caa000c00100161f2c3d5800d0fd605843f58019115a00dc13d8ce30d1e19dc34589990006224c06983bf116e152c406885f080203fc45f84fd0162036c02040ff88020efc18e812c808309ec671868d095a010206dc003112609ec671868f0cee203442f8401077e02bc4dd81a8806f058427d827b19c61a4436b868f0cee1a34256868b1332083c0b280031126210c3ad83bf116e152c406885f0a36100445f8037008202c604683e10606138a020c16501b500de1df84fb015e02c419a89670922114c25a40198006224c2f084790c120a2c001889308f21fac2f082d5006e0582006c003112623143f582d5001a00640b0403b9592343a00cc75d0bc20104238886f185615d45ae85a5094e0862006c00d0fd500060058019000200ec05a80ff0f9a09ec671868f0cee000c44a8be1038103fe13f846501ba000c3df8be10f72321450040dd8a9e2dcc67140b580061e7c3d6878d04fa338c347867717c20db43cc403b800600ec05a8895033622ba05ac003016a1efc0cd87c2816b153c05a403b8f3e066c3d140018032000448688c680030064000890d0f91000600c80dd01fe043c3bc846504fe05bc3078003121a2ac44488757107e21e445a85fd0e261c7c38e895d0d2618dc36b820d040e17740b1862d070e100c20c86f3189a2f7c44f885d0736124c5d7803b17ca024c047856f0001043e28f85230a3222d442e803b072503fe00581ea81bb000c2ec851f0025006600587cb0f56232c45b80190aa602d613d81650093083c51e4019919622dc3e5855300161eac13d87eb118a006423285fd0e3e1c7434986d71b160a6414d88070bda012445f85790c4602262488bde80931fac00587cb119622dc00c87ab0aa6119413d85fd0e3e1a4c6c5829b100e05944ae8207041a1d6c43e816300921acc14c871d0dae18dc01d8089016a2ebc06e8093049102262f688a1118a187c30e8491094a15d425b83a5105100ee2a9846504f6009667b85fc803323143f5800311261d7416a80d3115a00942e688bf0af223ac01d8019063e0ecc2098a0b138e016c69f85e9181500662bc8267154a13dc4cf85af172e006201dc5790eba127c6ac8b5d024e20a2012c00d1189002e0018025007602243e6890d0f921f142a480890f9a000c005803b0f8a1efc0cd87c302de24343e48237044a18046e38be70e3e1a4c62a82e305323862044c03b011224345588c87118d036644a85531119022601d800b01122f8448680d90b6617b461a810f02de180407f8ce30d161a3c48b86770bee070207fc8b510ba03fc38f87190d261b7c1718b6b05322f22087c90d0336000c4578013041e17dc38f87190d261b7c5e9829918fa367a082cce302072e7c40640d98076002c044890d01b205bc0cd8be118b6089423380ab0c0232e45d58c350806077c14c82e30d161a3c48b867701fe2f9c0e040ff97ce231a06cc00b00760224486819b000622bc4fc801303361d344868be1015604cc65c8bab021e100c14c81de80cf218403388c0811300ec0018895121a002c01d800304fa0b54069889118c6022451f888a811326b4448827d02220894081810f053220aa01dc03b000632644494067873e14142cb403b8f96002c465827d0006224c3ae8b7b044a02ac65c86ef116e154c03385eb0bd220a4242803a80cf03f400188930b7600ec226847b090a11cc09185fb115a00144ba871f02de14d4063869305c612a468e403b916e0f8c1818b8509c1002e001800b004b178458a84871c290046200801110bd002e0058025007600e43d887ed0ef2017e2a7820f147d00ee012800b02de000c01d805f0f9a00244868b8705c61f2434589170cae1f1202fc003007605bc02f8895163a02ac4868c3517c2231c4308d970b9e11341cb405f800600ec0b7827d05c61a2c48b85f7121a2ac201dc29b0012201a012c00b0f961fac465827d0006224c0b784af01a60094403829b05c61a2c48b89b7116d0096055827d02220b542f68289044e1bbc1a7810112ea22dc14c80670aa60b8c2268b728047))))) (q (q (q (ReplayFast.packedGroup 6 0x230c48a81da84b7174412d87a704da23045f0885b16221e0c4598067121a22f212dc013051e230c00f881c8477207413680030f0608ec4608249916611744f2890d10b622f4183850b0a9232ca11dc225103a000c3c185d10bb633fc3d3845f02d2109442d85d911660c1c1e782c30da629f41c9420b93061b9a0fcc27b0f8d07de2a488b283db02e41168bb9127107ae12c892f0bed077e207832283b717443c181d9809600020ebc5151a3e2a3205dc3c701760fe203fc46500fd00ee58c803b0bc621ba0e8c2f305d6062444341c983120bca0e0c41d174906a620e801a833f028c5d5419d8bd2329430e40e181c201f45c64053807a067c0d4847908260f7c1f283110b720674478852d0c3a186c25186090786285c14581c1059e014c38741c188260f7c1e185b919621c3a0d4c41308f2067c54d83de833f11e401e819e83470d8c00282fb05fe0f720cfc2330c11067649a89da8333000c0008897114a25a4466419583f214f20b9c4690bea1c7404a863507a905c6036834082db243440f413f8f2609e409f416385121e4a0a2c5db0822205c5db895280ff153c14085fc804317b41138b2900fe020401082648217089c4c18bbd0bda09a4085836108922a4209dc5ed04c607ec30e4137876e16aa09ac5ef0b7504c61df8c4e825b0a1c6b341278aa61ae2059c28b0bce0b14059412382d209ec174412184822a5c4d3411586aa0d842af41138bce1822087c355020f0d842b040fb84a209fc07d8c0103ca11942de816f020e08342e085c3139227fc389871f071a050c34086370cc62cc43258a370d960c6c21b825b03ae0462083c2990b7e170c3e387b1044a2a3207dc68b122e2722075c41d174a2eaa06cc40115a102d65d58077880a2b42034c5c30ed5014628a8aa4807330b40754013815608940098cb1007232e41f140398156089411a8cb1002600e418882fb195202d465c80fd07be33cc02d840108360cf4209833900a206bc0da80c900ee04844ba80d9047a0014098853680a309140e18c3300d100e60558225046a0a24009837f06260d541b980b50071004e1128013196232e2009c0dd024609b4242847308f630ec11280ab022203ec08380fd000a25d42f480db018e16ec06485350c4601440094107844a041c2f485bb044a32c41804107889a114468a884110521fe46a485f90e3624345f08677000e203441340fb844a11cc24280fb01fe043c00285e9020e01461eb8050821f03fc37384ff0db103fe27d80db000a276c6a485af05fa142455289ee81f702ac1128c3b089a11cc24280dd04da03ec08880ff01b600144ed845106c617e417d87190e2e25042e085d51a2e094420289de81ff03fc028c0ab07c20374091848508e611ec1128cb100a20bec00289750bd2031c2dd80c901f103fe243822518761134239848501ba09b407d83d701fe1d8459f85e91652041e06e812308f6089405580fd12ea004c0638a7a81ff17442fc87190b7e348c4a084050baa09443c140fb9082036c2df881c81f314d430d4013844a02ac1e183e30026031c4ba812313ed004e2428473000a0f0c11285e90b7614d423d82cd0025037605589f680a3014407e82fa81b717a45d940b5815630ec11289f71952119c1368295023a04940b9887f19720f7c1f1870f060625d407e80b5018e0664217807100d60cec18881c3047a06bc064853701b204c400240d98bd6112a064c4a9088a0d8454840b58ba21064486804b016a00043ba87890efe1da43c08785073e32ea05ac823101e207c3da881b0a9e195c28586e0807308940958a4f0486091465889a7036a06dc03b402384522a340d78011134e27f454b831e80170004005866680430b1c0e9853b0b75002e000800b016203243d880390fc62b4402f87e90042219c3458917197e17da010c299077e0084345868d122e25042ea85bf139213ec2fc87e70f1e11342bc826701560fb41ef40218532300410280210baa16fc27d87e70af2286c6ac8ccb160900866008207041a05bc3ed872f0faa1c0c38589170dae008405a87d080430a643ed872f0c1e095451b8143124e1e3c14480fa801b0a945a0400b800202c456882d501a603641ff849f077e0fdc010802312c2036c0058d190bd227c430d88f502aa080402d400b87fe127c1df83f7001613340a4800c81b7127c2f6822713e2186c2dd82c70a6a13a42c240d987fe127c1df83f70042008c5ae8d1900162bb4266814906420ee46a985708193170c00040b5964a2fca058c0b10002000c44a87bf04fa02d444580c9044a000c38f869310ce0a642df8d5a816b000c05a85c11111032606c85f6816b127c37d8225018e370432d8ca11b0902c600080030083170c3ef403f929a1b1a007c22d15dd002e1ff8af6800302c4007803f00022edc00585e10bb2066c307822508ce32e40dc85bb01aa37c426c8c4b0a6a004e254861a8017002c007803f033617645f0890d176e004c05a80410f9a1f143e187b904fe019e2a48a0080832f84064827b041e338c3478677008222e42a58066808309ec02040c9982a176a05ac0b50f45004e27d803f0002003c0058003118e004c3d487c9116a2ac42328ca717ad02c60078969007f000c0078bb7007e1d22020c46501b900fe001800b001e1e7c3df827b000601041e5400f8002002c00780b10f56) (q (ReplayFast.packedGroup 6 0x16e0ed805a81ff170c11287e881bf10041fa406183b62d2c594400183b60d4c1ae835f00c21bc400088290b7a0d3a000c0df0ba2000206fc1db00c21bc417f8301049609445a5801f176226c2030c0d300c21bbc00f89b100960184000c01f000226c2030c1db05fe0d4c1ae82510b7a26c407f825100061aac34382f50e1a1c0c3498637122e12140468b330f2e059413f845905d20b8c06f81e50272018431681f90bed12160ed85bd04a2000c37d870f090a113454a40ff8baa170c2df8b4b01fd12161a789b103b60c041af835306ba1fcc17f8d0500150d3e4d881db0bc20d3a089c28b022512060ed8b28869f2ca42e18b4a85af14841db8a7484770de40d7834e83b7076c11d836f05ad08ee11d875c838313940e041f589ca07d20fdc4e50d91014627281fa8043014401040ff81fe008209dc4e50275075e0eb80208047008c01040db81b60082239c4e516150cd62728334803b139400e401180220082237c5110041119e516802088b71edc010445789ca37c222acca10041113e546802088932f1c01044459aca008221fcac5004110de2728d2288673514010443189ca2142213c4e512610fe650d802087e734d401043ed935600821f5cd0700410fa6272887a86870d0c01043dd89f200821edc98d00410f5e501802087a72bd4010426784ce00821e8ca1f00410f164df8020875f2edc01043ab981600821d2ca2700410e8e4f9802087432b5c010439d8e7200821cbc7450041080e1018020836306c401041ad835a00821cac4ef00410c7618e8020872715ec01043878b0600821c2c57f00410e0e2b98020835f06bc01043798a2a00821b7c51900410db628d802086d7145c01043698a2600820d9c4e503650d9e272858486cb1394556436389ee00821acc4f300410d3e27a8020867b13c4010433b8af2008219cc4ed00410cbe27580208647139426c432189ae008218dc4e506450c5e2728588861f139429242f989ca0c8216fc8df0041076e2e681da85af08ec2ec875c85632edc2e6802084c71564477424988aa0f4211dc5c303b5074e56c81d283f3381c36341f78152042a0edc4670e610706100858883370f5c1ed80ee82170efc029c40507bd008602987e704761d540cd881d0382174400f88c303b6223c00187830042230463c87a703f2296c12488a880430a2c6c480210215076e0cd881d0ba2098a0e0c75505ae22fc0fb81db083a02a40e082f883b7066c40e82d7003e230c0ed88be83ef0b5c44781f7056222cc45f819b103a007c46180030f06296c45488c10bc20b7c2ed842510b6176427d82e7860e2eea16fc44d08be2c543d342b1911e0b5c45f819b103a000c3c18a5b1152200c139824883ef0b5c29f82df11820ac40fb88bc85bf0b5c45f819b103a007c46180030f06296c45480530fce200c14d85e10bb2176c4e08607084a1134136829510b61f1c3d381691b2e0e4a159c2291311077e13b8c9e8337014c3f385cf056622f40cd829111820a3c3d382831006227416b88bf16f2077c4b4840d0f06223c4aa885a84b72ffc69d8b98841711a45ea41df94ba22720cdc8b304160b5c45f87c704b622a415988bd0336176c447841f10b6077c3d3809505b31cd441e425b84b622f4159c2d70563243445f425b8f8e152c16b88bf0416096c44781df0f4e0ac4544885a85632694559411f844e3624159811f1bfa0ac216bc0530b861f9a151c0f304b108ee2e188be83df142c5ea41df825e1b9a064c1ef03a502ce17982ed05722aea029c23b1a4608ec45f80530dce003c15d8a5880a72074029888f00061e0c06480b3115208943aa8ca91272238c01386e701f30274561405381920a8c11d88bf1166032400987a70c1e02cc454881d044a1d5423c80530bc21824302885b051614343e381df01f214bc49f40f981f234420efc47906fa156c45e8b4512e61e0a07cc5e1126d03264618d63103902ce11d88bf0b7a08ec40e84af044a1d5446181df007a02cc1ac80c91272013401386e7013a02e46bf8cf91496039c4e181b900e603e41e3840f01160c84086844707f903e61918341084d032625782250eaa24e44bf8cb9009a16ec06480f909b102ce461823b117e1e0c001888f00261e9c3e380b3117a235436e40b3918600f43c180b30006223c00987d702de08ec45f8251044a0b5c2ad8559126e344216bc03d11861d543028c4b089a120c65c8d1116ba0674142c491053202da0efc81d047622fc46081df0f06000c128888f01f6004c3d341df850a230411d88bf103a089413f84651272009c15188b30f8e1b9c4478553017235fc2fe871514961c641cc81b90dbe2d8c26e830311ee077c1a042a584a203ee07d891c8547004c373894d07860a5c4f38d0501061b2439b42858f4e02940f686e68417082c3c1423b850a089411d82350bb2082c1518111015a01f45fa42a38476089439342858476096e4a686e6847708ec454825b0336223a12dc23b1152296c2ed878304b6000c3d3828f1039096e11d88a904da108c3c18003012a207414888c10f8e11a41518a0d0a9e22f211dc26d095e096c447823b051e0a443d388c10f8e117c48688bd00fe1c641618285054a216c68088b2850b17745d288b309f60a12152c42516261e0a151c5d9116613ec28e828597aa216a12dc5d104b60a4440e8263803e) (ReplayFast.packedGroup 6 0xd341a58349008e011402185c10b860a743ed831d077e089449983970966135c21d895107c11546200853b8b8221a228ac3a5102221f41b589cb0bae1ddc20c8514874b0e9443e836b0bb10e961a6834b0692011c0228043074a155c3a743a5852214ec2a88609071a0e2422684b10daa19dc303853f106e21e42de83a51109155e1c6853b07120a442a88609089a12c436787210a1221e41d2821f110a0bac14c86108a770a4429d85470aa316f401e45478c12334c236852a8a770a442f186070a7e156443c88710a7620dc2a0c6f513322ad229ec4790c1114ee1a6834b0692011c02280430a121d3a29cc05b03f20e4c2d5401d803a0eba02fc27d00bd0036125800c8a271484289413b829604ea0ecc0d303b11496207852489a711e467544af8b8a2a12215c4af0855064e2578192832f12bc0cb448d895e1232245c4af091510be257842e885312bc21443bb895e0eea255c4af095512a625784a88047134c01144d189a2008a267c4cf00451336266802289ab1354011418b8316008a0c7c18f004505de0bb802282f705ec011417d82fa008a236c46d004511ae235802289931324011418d831a008a262c4c500450ffe1ff80228817102c0114407880e008a210c4210045131e26380228997132c01143b98772008a1dac3b500450ece1d980228983130401144bf897e008a250c4a10045128e2518022893b1274011449f893e008a1d6c3ad004511de23b802288fb11f401143a7874e008a23dc47b004506160c28022897b12f40114417882e008a23cc4790045108e2118022881310240114415882a008a0c3c1870045104e20980228a57001435545178cd60ca220fc41f0045145600188648a27087c55344f798c62242032c4bb096a019424b417389ee0b7a09dc1491555036611582c50275015e1168cfa8047008c2f98173115a145c3bf805710320944001888b01b2144c29382970a29144e0b985131159149e2f980130015036628b877f00ae2064113852702e622b412880230be6036445881410015149e0b988ad0b7e036445885170efe05cc45680571032094401185f3035e002a06cc1730b7a22b202bcc950f46008c06c888b08d21f0c140817300ae22b445385530a561c6436f8b6311c20c1c42b81d70cb9036606c87a3051e145206cc0230f8619946e288a70f86008c14085270e321b7c275805702e622b447084e106060f8426e850d10ae075c06c405782e622b43e180231156153c45380570a4e1c64056c6df1569015e37c822900ae222c05687c280af008c3e185170efe000c40c853904ee0a043ff80570f4514e64558539004605cc4568a35114d14e60118173115a22ac3e1854f114e17dc299c7190dbe174a0c4c1891bb9074614181d08a5717f401145278bee008a28bc173115a145c32e4405880a006a28bcd730a2e107211fc22513462e742728485047e039a28bc1730b7e22b220ec22508a90f66008843300560c7a1bdc22b0281075e0d78a97090a075a1a3c37b06ea0d1a16cc33b0c3905ce0b982d886df260c054841d046a16e419ac2fb07c105ce45383351512222c0118857121a05cc4554335875e0cd42018c08866b0ebc45383350046249428a433593ba22aa056c02304da0a0430087a28047008c45680ad1032007c4588335122a07643bf4335804622b405688191116000c16cc77f14ba30241d740ad915e0a446c08023115a176c01188ad151202b2099c60719a6157a056c1330f461dfc16c888b012a02b42268023115a215c2ec84fb161a229a16cc0ad07b2145a056c133004622b445782911c0618242d985b10bca17644c382d90a2a176c056807d06de148c0df842911da2efc19a42d9915e0a4401188ad0c1216cc45385e50bc6345429387c3130e02342ed841d084a222c16c8856826722bc1488132856f0adc294c17903f1149e6d588aa8a4b0c7405d451b880a35da273c33b0c35008e32e80231b0208c437c80b901bb16fc22a40238f86008c453850909ce20643bf851b09ce20643bf8003111622bc14a80dd0cb9146e3d18b070a3309ec323403786f20d8a011c65d11561be401b80230a2500de11288af09ce20643bf8003111622ac37c84eb0a2617842dd832308ae0d842ba81f3006e331a273c4e70cb9145e45782911b4608d228ac94d0df1139e457829109ce144e2de88b08a230de410f85590706169227fc5e1059f0cec1bc81f38c3a186c2d28d4302b20d3c0f9835d059d13e6065815502920bba15bc49905d60adc27244f783ae009c24241738a920c1c0b98cd704da04cc3d144f5877e100c0cf800689e704bc00341f185da07c40a4807100b513c64c1800689df0efc2dd41db929a001a059c1db016504c60ed81308047076c011412183b604820e8c1db03a100760ed801c89db076c2da44eb83b632e2274c1db19f1139e0ed8d2a887f076c21f44e583b63572271c1db1a9910ce0ed843289b3076c60744d783b6358202bc1db00ad0f6e0ed83da896f076c55d44b383b6313a256c1db1571129e0ed8a2a874b076c1d243a383b60e8a10cc1db043112660ed89d485f7076c17d430183b60c02249c1db13510d7e0ed835e85ff076c17f435383b60d4a242c1db139d11660ed89a086bb076c4d3434f83b6267a17ac1db1335086e0ed86a883f3076c10d41e583b628ca09cc1db110d))) (q (q (ReplayFast.packedGroup 6 0xaec02040a583da029420c856f05eb0afc17a84b7031e0bca2b7c5bd112d02ce242818f0165106617582ed02fa12da052c1ed112220542b780a50ef609446b18897016200f420c40a5814a15c66b188968adf22343df8539071f09542848b4483db36641c740a58f3e029437d85c303da1f7a253c8970ade22521c7c891111a14243df877b0ae21e7c02c88150b7a16fc2e18897071e1f7a02cc26f00b10e3e5a182bb071e129a2b8c77b1122223428487bf02221b7440a85bd0b86225c3ef8b4305762ba41758071032515be01e835b1462334c2b6c55f0ad30d8424542d187260cec168455d8b823564444455184fe29da2a0c17d031e016a29dc55b1ad90fae44886070c12334c2ac83ea8a7336643bd452b844a010228bc8950522366228ac3ad0772016c38885770ab2169226bc3b900450e5e290839689a7127c30f449989461864237c2190b55110e14a879e8833134c30443eb88da1c421e8c44709550e3e0d88b90871b063c0be8538822f03d404781168717298c1c58863083233bc2eb438b8a9e0a04500827287132d942fe412f851e04ba1b9c2250b750dae24880df877e037a1adc5e1142d0d3624f8b5c8217042c496803886970ca444943498c5205c2194c4230bb5010e0218e06856f010c47942ab80862f9210ac04304290a7602182aa84cf010c4b241e5808618b20b8c0430c91036e021862a81af0adc24c40bf8886189a037c21f05d501861488a3105d60bb410f821703ca11cc310404381b621f42df8042808f101c015818d01da0bc405f84b6808b0ed40c78022808721c406d887d00de0ca4427804510f2010c18a8c6706e60fac1ad404581b621f4030888101ae15242a0404390e20ca4427836901b621f41a6834b0692011c02280430b7a17042e18885053a1f6c19d831d07a23564133852b06ba0ea40b88cca8653036c43e806f10ca0e2c1c4850d060e0ca448786a081b7176427d836b109e0d341a58349008e0114021838d0bb6102443480db0e9d0e361b5884f00c222040378865069a0d2c1a48047008a010c22e8b4d0da223ec46e874e86d7103443485d90b960daa06dc061110201bc432838b07120c1c2e58b0f08de152443c406f80de09b406d406f869a0d2c1a48047008a010c3a7806f10fa0d341a58349008e0114021838d0b9625a414e438d871a213c1c784d710f10e3e0308881071e0e243ee44d780de11bc43e438d80de2f8443e406f80de0d341a58349008e011402185bd0b7e170c44287db00262d6c0308881044a0e344ff881108b70aec22743f3880213b418e83d1158225421adc5bd1109035e0308881071e0e242a485090b1901be1ad80d700dd036e4a686aa81af0d341a58349008e011402185bd0b82035c442406f81b601bc2ed887c80df16fc03780db074a0d341a58349008e0114021845b10fa16f42e08885053a2d7419d8d590a550e961d684770999036e20a83ff01b501be037835b90fa09ce20a85da80df14ec2a883ff126616fc43c855106b60ffc1df831d109e16f4442806f04e60c0c26b427387c2028c355406f90f209cc408855107fe01bc3bb824f07e61f6a037c18d0152133c01180ef08ee01ba139c2730a2d037e18e80de84e715441ff893306b60efc1fb82730eee03042e187da86b7140c287831d109d09ce1ff85150aa20e941ad82728aaf133c03984cc86b7083c3dd427380c222041c783890b2a0d6c37f82990d26187c17485ed04e61fda2a8c96910f914560ad8165099e11ec3cd406180c2145440845179ac6221226bc38b0712145c2ea406180c2171426b45478812176a26cc47d0c19135e26c829109ae221401e8a31093e151c296861a89b315443bb806109ae0e3c1c484d910fa2434206896910f2213c4388865072226042a58e048aa31454408829113061aaa28ac4d909ae21f400f888503b229743bb44d98b7e018226bc8690b9601821d2c24d04a20e921cbc3b30b59035e24f829c80c30e5c44280d710f20ebc43e83c50532178419d861b09ae1ddc030828b0fee0d340218047008a0d241a5829516b60a444088515093e05a459386db0d262cd412684d88a2b0ebc06dc53b10f9035e26b877701b6213c030828b0fee0d340218047008a0d241a5829516b60a4440887bb04da0e2c1c480d710fa24542ed8865084621c422f891081af083c2878b2d0dfe1a4c06b84d98fb608940d78a490a75135e1a68043008e01141a4834b01b6213c030829516b60a4440887bb04da059426b84d910f2143c32344d989ae174406d806105222044001886501a60e5c44285e106760b3c30d86030ab6156429583c1094a1274217881289af01841488811072e22140ec887c80c30e5c44285e1075e21f42e187db044a1364030886509ae27da030c7db00061ddc4fb809d00c113661d7887d0b861f6c1cb88850bc2136440843a58fb6360c3bb43978b7a0ebc43e40db86da036c1d28d631021036e1d288110a2a0e5c43280030eee154406d840f0a7515461d28811072e21940018777013a1aaa06dc0db04521aaa06dc885072e21942ab80db10e222142f083a5102214543dd855110f20cec0f9855b0c3614ac252853a8aa314242a8854b1919155e1d2881100061ddc28a834d06960d240238045008616e42e0829d0b8635dc3ed45518a120e3c4eb87ba872f221428a85510bc2) (ReplayFast.packedGroup 6 0x3a204cc6290132036a04dc0f701e6099a045c43f018202ec207808b05f21072045c43f0136037411689fd0356027404540dd887e02ec20886ef087e030411280dc817710fc0728a6d01760bfa072c43f088e0f446bb80e51afe0bf2223cacd087d0f4604d843f018203b40158027159a29240d581af07a2016a1e3c09b087e03042058acd149206ac0d783c71252016c21383d182b20be456f43c7804e062c076409b94aa10fa045cd77081603041e3809b0116196c0a8844707a2279c086409f813e25d221fc499037210fa24cc4990b7e17644504499835e10fe02b86e882e7009c02d40c382e616fc06142478836360a061c0c30182268c12384e501da039c2088d68848f06dc0138485048d030e0b985cb01861ba2216c96d0d7a217a213c02b084203b220fc43b09510e8e69c889282e710fc0b981af0746013c112844f0186292415d835f0602161c1ee43a3844a0e8a07fc5bf0b8203fc0d78a49113d0fb6190852d09de0f720bdc18b02f6016a1f5cd630c6505ae20584d30c36155c0b584ce869f186c30f816b86ba0d3c100816a876b062c1da802287b70834103817087b3134426783b308590f1620983b309a90e8620b847912590e2e62f879e82c70e2c141816287172e243f841db83b622421c1c02b083603ba18bc295118d0ae611285bd0b7e116c3d742b198de1e3a11fc3191221077e0d78b08838308a468d40d9814612cc1f18413062501ee0e084af01b21e2c03d8003112e26c427581c117c2067c2018426838308fc1d781af119a03643c5807b047e00044fe88da80f7209461c8825047e0704467807b050627dc4e8807d13610706412823f044a036415c8291112e2af44fb8633010201f422a81c10b76115c191860b06ae15a20e0c291016702cc20c407b8f5e209406c878b185201ec46685d90562002447f8c7e80f71ebc4058c2900f6077c46485c1114a070443187cf117614341058897077e0ffc0cf89b08383087c11f82250a42075c1d983970b5614b40e08317035609020efc7cf03be1c6436f854f156a22ea03dc38300f61f3a1c1c8c9121a08fc46685c1114a12bc0d789fd136101ee11f80d90f1601fc2a7871914020b0c431807b119a16fc1ed88da80f703643c58be100f6225a167c5530bf904c61ff813085630ac446782b98522326a158cc390f5e03643c5838b0f9d064e56a8192847f1fbc56982b1119908c60d689cc83df08940d780d5086506161bc838281b3036446685bf0b822b4c0d788a501fb089452440d99b4a09b406c89e510c6225c45d87cf01fa2094148828f121a233c3d788c908d207ba07ec7cf01b2279443188971176176c486842312f6232206cc0a909d6036407588cc81b326c46d2823101522b4c28d80b9114a172c22a40c3813a02e411f409b8172026c5dc80fd00b502c623c860480d7061402d40518572030c12340098012014444980d900d617cc1d08815059e0f1444b83d901621dea1ecc0d900a2224c29585c30b8215cc3ef43c58b7a224a1d0c051112615bc03580d900a2224c004821f067617cc1bc83a1199615842e183ed0fbd0b3e128824d0ef6358c3ef8897019308941f5845501820f62035c89500d61dec06482cf00790326035877b0192225c167cd630a2e2052064c89501b20144449800909ce032414885c11112129429d82ce871f0a4426c406b912a0024035838f0012036444a83c5112e0a446b1881487070c841c181af06b10f161bc85e1078a139c1d5849d0932086428a406b81a6225406c80511126002403588151ac6225c01e833b059e157429d40c98bc2380c2738607087614ea035c00901b20de444a821f0522107c47682eb009e01340358073019210cc2d5833b05a50e3e2c5838e894311b423e8710888705f42508022883f225414888ed1c260bac0a5819287d708944e2438f87d6178c2f2853b09b21c421adc2770bed0d2e26783750045036602885bf112501464868009801201440a988928013036440a8009112a0a4402888931c26225c25385db06b612b426482f284df148c20f85de82a717141d7400980a2224c44687bf112200240a987fa801322440288893111a1efc1d78009192e3152130cc55075d054e5b883ae81b30144449801f112e03640ec877a81b3223402880d90ff6224c00f889711221efc2ed842312f2214c406839f0dfe1bd437e8693122e1b5c0ef8895007a054c701860719a611342af84b10a5a28120a9c7bf0ff609bc44b820f088604ee16a811102d20a5c1728bd1007a20b206cc8930f7e22442a580d905160a2444a879f02761dec2ed834b12f235ec38a413b803e225c0ec8892825b20345cf82e481b3007c44b889303b214e2028c0510081032644a85e7025a047c50b40a5844e0bac17684b70e0e051c2f780c904c1014605287fb00a203641578c4905da04ec25b40d9902a014405287fb0ae2089c16280d9089d014605287fb111a09b414582890506225440a84f700a20b142b84051844e22442278c8f112e26444f38ae500a21cdc041815283db12dc17840a5814a224444687bf03da0e3c148889503be1c6436f85c30fbe0894620844e871f0294448838f111915e611285bf089d07b60528891111a07b41c7c8151ac6225c1c7877b0b861f7c2df85c1044a15ce0d78a4911110e3e3df8251071e110c05841ed8ade)) (q (ReplayFast.packedGroup 6 0x32a422780cd06ce021c0ce401384c61e1c20c82910ede0a2c3b6824d0536004a03cc03f02ee1e143c0854b04c61e1c284851f0f161064148876f0532004c126876b06ba0174107828b0eda0a543b3826d0e4a1dc44ef84dd00f21b94349867505ca07740f0815f038e072c0198348802705dc3c2803f08320a443b7820f04c61e1c13682e10d1e19dc28f803d0f1617043be849f0c36116430285170b7e004a22cc5650a3e1e2c24f81770f0a00fc20c82910ede083c1318787007a14fc301858f08b2143c20387748833147c01e878b04c6181c30485170a5a1e1c30d849f09b10bd617a84188a3f098c2de878688b31dbc6b1878b069b133c2ab834e84c7151c11e877c82ef05dc3c58d630ede098c1a6438d87660da41c6434d942e0a445bf426382ee1e2c6b1876f08fa145c41a826282ef178428f84590a2e15641a68cbd02ed11662f089c10ab615646a7849d09ce147c295878708b232f2295c5c30a71147e28f85e11382156c2ac85991a9e127430d451f8a56147c3c3453989ee1daa295c517069a13662e0877c85d309b4386870b0d261b5c174820509b1145e23685168a370d6c01f451788fa353a28ac44d08be2c543b343d386d20f4a282c9df0bc2070227bc5bf0b8206bc6ea877c89df154c01f44d9889a35d226ac39f0a921c52264c20f19c6048c3b341e78b2e079c2c6416b893e05aa25dc483138112ce464801f02d912be2f18ac8895b001417e44a780061e0224cc77d000622220a2c1450edd121e1408c7e88b310242eb405189460142218c35d0c3d0ae6232816912b9053e15c87ab029e0c662a38431075d053e15c814f0f5a1e943d5831918be09b413043198f4a1e7c5b78a890f31053e3d587a505aa2cbc1d78c5f0012053c518860d0c0e1ebc2ec84db0ad6148c23e803f0f32152c670414f875e053c2a38430829f14fc1d782d5165e1e942c5814f1c061ebc2ec856b0a4633843cc414f85aa2cbc62f814e847f152c01f4121863213f41838121047d10d613b803e85730ae416d43ab87fe24ca0f9c4bb086a12e20bbc3ab067616940fc81f280d705dc035443f9a820eea12ec22906bd08461088a10825f04bc40a82931c2504be14a843f090e04bc12e444780221faa21fc60107db08a437543d18c36187415f84a88273087409c41338b5e0c84099439d835a2a9a1bec28301490dee1df83ff07bd0976055825c868302a41c1431b8742105c6d0412f825e0bea09ac66d02e102be50783e2812f02bc5ce403f807e04d404b42ff852227da0f8c1f105d5014625b805084bb13ac1f140dd844a03720dfc4eb096504d6363803f0b7e17040d78df881d30c8409a407589d62eaa01fc03f0f9224343e5403f807e1ee43e585230bb21f2a01fc0750f6a00fc3e6825d01d21f2c3e2854916de1efc4b48d790f9e1cb43e280e904ba00fc3e680750f6a09b40338b5280eb01d4074403f81d206fc3e5825d01d21f1414882ff0f1a0ebc01f87bf06222a243dc431195661aec4828a7285ff04441488b7684bb1f2c2ed87cb08121f0411ec5cb075d06fe03a87b4836b380c66a856d12bd053e1c0856c81d303a43b4413188e22892074c0e902621ed406185cd0f61050638c86df187904c63e5801f0f9e0ebc3e289e50f72140448a87bf1b0e243452e85db0f921f042118b6f06320e7c3e689110243339c587407580ea1f2a074c3af0f9501d600f81d90f9d004e30183f904ba0e72008c013095e0042009c0110c26004c15d8d3680a31504178401380ea0144410801f119a036c3c3837b0006224c5bd8013044a00443778233052e27f41e18bab0bc210bc06ec5bb08ae02c203ac0db0f0e2084112801f119a000464e80db0f0e2084001889316f6007c466801300221bbc11983c300da0a5c4f38d05010607ec39b406d8786004c11285e11b1216ec1918361021a0acc11e819c80a3036c3c38821003e23341128ca90006224c5bd801300a200441bd80d500b600a40e186ef04660a5c4fe83c30bc216ec191835706c214d467984790952186a028c01101b61e1c10280dd10be0144410801f000623344498225036a004c5bd81211952035412087ab04da231402d829902ca1f2c0368075116e152c27e81bf0dde27f418d89b5068103960a7844a81bb0374028c4b7036a014437740dd844a06d406a80dd0432231206ec2051042007c46680db0f0e08940a080031126004c5bd82970bc21f2c1208299048a0044282826d116e152c0dd86ef046611e404380b10e460362008c0db0f0e06bc008858b01ba208400f8003119a224c009822508aa113c5bd814105320d7413680e9040a116403a87cb052e178445b854b0262217c28581bb08f202c426883ed0abe127c1be80e48263208400f86ef010e11144378ca3062225442af8c4a81d3208400f88cd044a113c1ae81af01d2217c1b68aa881d31e1c410800311262dec00f88cd044a06bc0a08013052e1e1c410800311262dec1368225089e0a6400f88cd0b1637d42f087cb116e152c28581bb08f202c409881af01d214b429783dc81d3150c437855f06fa2da412280e59946258a06ec1af172206bc15d86ef13fa3082008c8c5035e089437789fd01ba208400f88cd0022048418f40dd9142089422782bb0b8e01ea06dc08b0dde015c0d783e7086d03062b2894e81772cac3d6409d844a) (ReplayFast.packedGroup 6 0x148409b40bd82421eac00582d500a21e7c62f8b2f0f5a058c01f87a50aa614cc1ad40bb829e002a056c27d059d002e09087ab0b7e002a00dc0a902a5002e028879f0f2604843d587950e52317c136803f01760a2c3d680ad0f1e093450e870d0e06358c34989170f5e300c005876700362fac3d28461055502b609087ab00a21e7c62f80bb05161eb4056803f0f5209b40d78b1f152e1e943cc850d183d02ee028879f18be02b43d48379052e17cc0f0878f044a113c0d78455030a07bc0aa82d108a20d641b184ed07e20cda056c0bb0be601443cf8c5f015a0a5a05dc7a504161e4c09087ab00a21e7c62f826d0176152c10785c30f1e089422781af05322db434686f719da163c27b856500ae292418083dc815b04843d580510f3e317c14587ad007e153c3c98dd90e3202b43d2405182421eac0ec80c9040201443c88227017a1e4c39f824d0f5e04e43c740bd80a21e4406b876702421eac0ec82db0506089c1578b0913a2260c0d880bd03a6290206bc0510f2208040ec81210f56000c12781df0f25014606b87ad019201440ee8767029e04fa0eec1e103ba1e3a0f2c5c10115014610080c902421eac028878f049a0792028c22b0f5e03242c58225047e1d9c00180510f2508fe09087ab0b820f1a115c0c91ac60792100c201007d077e0ef878e8417048451187aa8403035c3d681210f56032450e87030a9e266455a87a4819308043c980030ece07643d481210f56358c3d780c905b508060ec87a906f204843d5821f04161ebc19d8ccb04020aec16d420b824216f43d5420185b20fe42f5883081af04843d582db01ae2cbc001876703bb076410040d784161e4c0ee87af01ae17243c740d784161e4c11587a901ae07641e6822513ee2af403e84548457082c0f2c14f0f2507760ec85e103ca0772105c1210f560764001876705b608060d780570f2d07962738e030c0e334c21d8e0c83c304842a641d9824216fc3d54121875e07843c985d1003e1ebc0ec8767122a1e940f087930632174400f87af03b21d9c3cf812113ca1e62090c90d0f520e7c5b787ad14ba04843d041e1921a07760a787a882c7058c62f404383ca010a0edc02d03850746140820a836b022c3f0419d8c1e312c25d811283271e24001889482ef1dd4001885282d70d940e1406380c6319c16b415f8fa61f7c001876a827f000c09f40ed81da22320a9c0a301fd044e00280ff8002277a076c4a7103501b611486d8800f044c462800701fe057c08988c500da231c0bb878501fe001c07687a904a2059413f822702a61fa42278299007e2ac4109406d8226231400380ff00da057e40f81df055901b60bb806d0f0904e6162844e8037089c054841709d60f8400d83df01d211ac4a840a58506074409c80a481ff044c2df88c480db001c00182a11121001e08988c500da001c2e187e90b7a16fc22d88c881f725c42fd40078452001a063c29105e9014615d8ca900a214da036c81f02d6044c462815f055a044c46280ed0f5203fc3c2825101f6231c0368d63119101b66538113118a001c03680c714a501b61128c9d08aa01b412240ff822603fc462415f8226231440f88910006057c3c2416b903e05ac27887850006076a0b5c1931122207c6b188c9033a000c3c283eb02d6044c2e088c482d7227c045840b093e134c0b5861b11ea11f4100834f00b6008c0aa84270779067607682968327064c0a987e8832703b414b8193044a11e446485e1138213ac2dd852f0abe329c3914193822616f446240ed8226231407685bd119103b60bb87850326224400180ec83270f340ce881f03260c5c0ed419d879a0a3c0ed40ed81da207a0c9c1770f0a044c462800304a2149c4484177822623140afc15301fe1fa20a9c7630227044c40f85d1096607643c283af14ba0caa089c1530f0a2614089815301da1ea42348785075e279442e84df1169054e45a83af02a6151c1954153822603b43d483af15120c4442e41138796044c19583ae8227103427a4103899e0dd41de40ed851e13ca05fc52500560db424940b781161f4a03cc0ed00fa03ba030c28b044e044c669860708822bac6a4404b80f2012c1488cd31a9e181c297852d002601843c5850507a101e60258a1708e201e43c38087801e01a203cc00f0bb6176403c80870f0901e602582910c0e285c00984890b3e14742cc807905d60bcc214814b023e35640c940878522004c2c58773036a054c3c54079942e334c2454061801e30fa025c00f0bc20b72007c4f70f0e243405f878b0bc20ebc00782cb0096186c23981030c0d012e05f878b001e0b3414c801309ee1e1c48683af00f21784025841f09520454302404b8922004c3c5804b075e01843b785e112d21dec04385150fae1d9c0b480b680f31784162822b13ce0b041468ae502ae01e2081c01309ee1e1c4868785017e1e2c02583af0f0201843b785d90a461dd41368087007e040c264400f817e003c3c540618576018205fc4f70f0e24343c280130bb617641d785230f0215ac3ba839f0b8e1df4201877b047e0e42043c2951071003e112844f048632a42f080130c3a2e5430f829502ae01e42ba800f09520c8c05f400f801e277a03cc5e10c3e18741b3847306ae0d840ce860509160efc254401382ee147c3c5803d00f21874269861f0946004c3b582250486)))) (q (q (ReplayFast.packedGroup 6 0x10ec2ac84ad000a0c0414b40e58ab60ec42d4403b852200ea062c32d066204c2031c15701c900ee0c285e511de00ec08f821f05e60bac0a58369018a16ac19981e900c503161c9839500df2a5c02d4063876e16844d7805a8077031401d811f035a01bc031805a80df087c037814b11d903160c285e50c1210ec21e860706aa00ec08f8369004224341b183930b3a166c07b81d70a2610ac1eb84f9018a0c540934185830a047c25780050752156c19b4185921a0d7c18082fd0dde0d4c11d403b807626741828483030a181c2ac800509d60c042e18373199d061608f830500760da42f185ff030a0cec2e18cce867712140f04305933a00ec660860d0c12156c2d784ad0477170c11d8b0485bf15542318035060a0dc2169c2910075053e1488c16823f0cec2f2821f0522285c47788ed029e0bac51d814b023e0b7c0f482d285ff0604179414f843e0a4417f8d8911da261c175814f02960b4a19dc511121a0cec2de882886770a442ad8a83066f0de4528413786d204da195c50913ad0c660a288210b8216fc2e188170fa61bac18bc1af13f900de14f803685f70efc1ff81d307ed029e20b80a701760f7a17ac46b1325067e14682ce828b0bd40a28009174a067c37542f5875e051400484031af90ba625482d6828b05141d7416d8dd601f420e4145828a10346be41458b8a203c01f816d1036152c1838a710b961b8c40b8635028a151c1ea8a6716de11344118b2f007a18220a2c145012a02340b6854716de208c59783ed04690b7610c8c04852f0de419e414d87660f1429084cd029a07f410c8a9f12a104460888296832f04440cb42db8222122a0c8c111091904a60888190821b0444086410982220422005c129001504ae095800a82eb05d40054125824a002a0c1c183001505fe0bf800a830306040054295852a002a149c29300150a3e147800a8143028400541018202002a169c60f05a50b6630784aa80f7188c03d42d78c3601ea168c61f00f50b3e30e807a859b188403d42cb894601ea164c38500f50b1e2c0807a858b0b1c03d42c1859201ea15fc2bf00f50af615e807a85770b2c03d42b9859a01ea15bc4a500f50ad61c3807a855f0ad403d42ad857601ea151c57d00f50a862ba807a853f0cec03d428d858a01ea144c5eb00f50a1e2f4807a84e317b403d413b841e04ea048c2750121010e13b804284430ba401040638442018a08fc287023d098e13f82b8803b179c00e425f84a22cda127c1650a31017e128805e841709c410541df88be077a0cfc3c3033d066600f8198848b243458c422f8be208ba064c221019108c621083b483d30de4118403b921a00ea00bc1e9002d08fe112844e839b00543e981cd049e2082068c0d1010a2bf2115c36d154d088e6e1885e80d701ac005420b853e0a8a100c75b121a1d5a0fec49d00f507c6621878683c308945c881f10485077e04a816702350776144800a83b3149418083d283a7127c03d40bf883602fa0d8c0c3116e068e52e8c22833b22844b680be832b10fc2d140db884a173c06d87ea830f0e4c0fe8362830b0edc111416381721b620a9c475001504be17d84eb07c1047626683a703461c42016c1931045008601685e508da285c01040e18396073c15b40dd829203841bd80ce8043008403d890d01b900b6486802d004201ec06ec5bd027d03660bd840b09c500b601685590bc623ba063c577032902c60c682f2805b24340168c2b071e20a204dc54509b9024612b8c27038e026a016c0910b7e0de410f88ed071a15040c7802d046102460c68291192100860638021012211f44e04091804213fc0b180910162127c2e58d168163058c04885e109ce24340584091804211b44e04021804216fc04885e1121a30ac24e846d069900862ad81630bc2139c24e800506020bf4010409182c62434048849d01b2156c002830105fa02c401040d9812212f44e040918bc2243427380dd077210c40c38090816316fc41440918bc2139c1f485e109ce03741d982f9098e0eb40b18113012203741d681630226178426384cb121a0f6405886b10782166c31081510a7a2c5406c40dd8bc2037430f40d98516036408440dd81ba243441085e10b7e139a06ec11d0bc2139c0b180dd0006004c205818b09a2172c0a940dd823a058c06e84170316128426840dd82c603740ce800881bb04742f084e702c6156c08980dd001214f412f86b081bb178447a80090782037208ec1630bc20614004853d08f202c420b84d10ab6052c0c8811d025e1ac408941858bc2139c48681850006004c0c3c40b086d06162f08163030a0d3c268418588da11f442041638aea178430d85590aea27042ac84a3097e08642d4415388da11f468b414f872616dc0d6837906b104fe00f8820815702ac005413b80f609b437f86fd0d261b5c09d40f793860cfa021c6830e32095c12c85fb038e03dc079804282730d0c3f0412785ae016a090c45d024d01e6013807917c5035e4868006814f029c00540bd881e02fa05dc47b001501460c3800b801602ec3d4400b827201443c887a502421eac05e8a1d0e06245c005826d050e00fc4db87ac80a3002c16a80d70f5a2cbc3d680510f3e04fc30386090ab2114209fc7ad00a21e7c2f184db08a236aa09cc0510715035e09087ab017a287438189170f4a10d44db803e8193) (q (ReplayFast.packedGroup 6 0x74c32983290ddd06860d081e515a106ae18f85bf026d06860d083290021068e14f83790b55068619483fa833f00ac2108bc1084d062e0c584d681db0ecc0768396832b130416282c70599058e0d582ba816f05142e085c3016d04de0d780368227104c17a811312a211dc1f2412f8aca04da094c477025d049e15c805a80c7074c17d83bf07fe0e940b18127051211ac03184cf0aae04a20b1c287054206120abc0130f11054627b815e82970a543044145828a208209bc271033d048e160805a823f1a3438c81231b16083410a411586d204dc6658356819b0ab4061817d0a8206ac4d1824115c608b407b81d3019903b605184cc81c7014415680d185e2087c25b82cb05a20b342d9828703ea113a04ec21f06f20272060c1f9039102e6147818105da0bcc15f81f881670ab411f409d853e16ac66583b906ad018606082cc803f007c40d8061116e170c3f2809d055a01842bc88b6813b01842de88b681030ab40f0407d831e2f0a036c21d05f9018601f80611172007c40d806d04da0a3c03e89150f0209cc4868ab1116a28045f0885880fb018445c801f10360a3c136890d007e2ac42e8888d18fe06c43c0406d8db224346ef8781007e018445c8ab10452253411a888d090e0282030c01f10360a44030806d013a02e410282eb05e6052c36c8229129a261c059808100fa00f42f285d90bb62a2416c8d3b07fa10a205cc01f10360a4405c894d0db102e600f881b075e02743c0806d00c2243445a8009016600f42ec8a890ad613ec4de885881670a444868a170c0e334c04fc11505b5027600f881b0522377a036c06d003e206c63a898680c3007c40d8291075e02cc2e687e4803f027c05c801f0f0200540cc80b90b9e1f9200fc0b90fca00fc04f88b7121a22d4107801f013a09ec19480d1122a00f400485db084a21646ca82990536018440340d182d2243445a88b908ca01fc38e86d714fa279442c40b9813e02e444d808b116e0b544b480ec8173027c45b890d116a027405c868b0d22245c36b80d1065205a448a80090bb6117c53e842510b10346112809f116e243445a801f013a00fc16a878101da059454484eb10b2006c5d5841500fe29f445c844d007a18142dd8457075d02e604f88b7007e243445a820f013a09ec05c878102ca2d3c17240b9813e22dc01f890d116a083c04e827b065205a4172829902c6251204fc1bd013e0b540f280ec813f0b9c05c87811ac6034404e803f013e074c15b82a5117206fc071886b049d038e01e81a10c09027e6b1809d01721e040b2809f01a200fc13d801b15320dec15288b9007a038c2ea870d0d260cca071c03d0a0e0d4c5e740b981a207dc173409f9ac6034404e82d5049a055c3f280a9044a13ac12383e306261b641aa80b9013e03e4071824281a300fc04e827b089a034423c88b9023e105c0ca81510bf21c7c34980a9007e027413d8d8309d61f945a882a7145203ba0cac0d1023e105c1268d830fc90546068811f082e02a417383bf03a6194c19a411f81a211ac23b8d490f020d3c2de811f05ce0efc2dd85bf0641034601f809d04f60b540b480d10f02055c1a782a51172358c23884831a9200f422684eb0b7614d414240d1813a0b5405480d10be6170c3f2822513ee022c36c8111017235bc07cc28d0485034604e88b91ac603e43f2824d01a103e623884831a9202a46c4803d09d608942dd86d90a6a02e44ba82cf01c7054408640d1917211c42418d491ac600f4054809d02d2113401f827b01c622d410786311372216428182470056106c05f832112de306c06840e3890600f42ac82a10c0e08842ea84fb032a1694015841b1836086204ec2d5013a03b40368359007e038c4fb835b04da03e445b890d01ae2f84558820f10b201d420a839f12920eba07cc0e30db216fc2e081af13fa226a071c09d0fca0b5407685c3116e006460e409d85aa0d6403680e3116e02740d140e385aa0d6403685c30fca027636c80b900ae02740db80e301f10d6e45c829504690aee15d824086b32bfc05580ec86af0a7c17e80e5067905fe2e085c301161fb2071c0e302fe24a20dfc401037d0d4e14f82d685bf0e6c16f434f81a608a407f4285859e0a1416b434d8eca20221a4c5cf03310cfe5e78007116e142c42f433d853e0b3a19dc2ad05e10cde1ce84e485c309ec6c682e10042083c003432d882602a401583a10071055600d8976827f08fc3f640a3827e16f405140cb8b620a241438005095a074c1fa83fd08160b340aa8127055a032a173c5c11135075e43088b9112a1434173418583a60b5a09fc021070215842968531014616fc0eb410783a60eaa051c90d030a028c1c088290a5a14c4008810703ad028e48680a3027d06161b08184852f0044083c5cd0fd5028e2e280a30702008410f8315020e123a051c32d066e028c1bc821f052e01d426385aa866f0d7c0c2412f88d6105c0548005025d0cce6a882d0866324342c581f100062082196c52d03090c56028828f05e50c166f0882285fb0afc15e805a852f14841d9896a847707343b7876b049a1e1a0ebc37905ae0b3c25f815908dd061601083810ac1055e3c08251103504c66e58822824f044c420411f85120a1c6a440f7855a0b42072c5af05120a1c256833c807700ec01e829f059e0b5c15f82bd03f2016c0728a1711de) (ReplayFast.packedGroup 6 0x2440ee880705360274465851b0e36158c33b815b101a0e0c42f409d815613ac075409186de27aa005c145003e004c004800300161e243c3802f96de2a240bb400b803e00240a2803f041e004c57f800b03ba201c01788cb08ba2dbc504885f02b600ac07785cf085900be03e801f13ca08dc4bd886118aa11242088c24801700fc0a28aff00fa007c004820f0a96004c4bd8cd1100e0a6c04488cb08ba07ac50489b301e2056c017800a811327946ed407d84da33444fd407988ca09fc2fe406b91d21752030cd5705ad01766698607013e1822028c295007a052c303815311ce001a024c0a101fd011e044807a80430f3407484c3015d004e0098021052201f417e803d05da01e416684c10c1101163038cd308fd008e00f8509000d00860098021055a033406840218042199c4658547047a228a010c0130042038c066833b007e087c0248006804300840098047004600840098051007e01242a08045059a16fc15a40498502007c2a480210a12008c00982f1040a12dc1658060804700840098023008f001c2df809c804702ec01f8281003e154c023801305fa063c15680210a122b44011840b080e0ffc004848703a21dd2011c5570696008c22683990bfa1c6c33b858d0aca032c16b404780260ab4010804583a62b42010c013003e029c0518045059a011c02e8079004200fc1418553188e224c04884130092001c058817d0a820b1c067806b1051033e144846b07820bd41e48109089502c6166807904da1594178834b099e008c102844d08d60e642fd88290e36018c33b84fd0b21024600988a101a60b34048817d0a82063c10d82b503fe0a8c18781da81230bc410f821d012211dc2688ba305a216c46f583e281230ef4268846b1052172c031402180ba011c0698045003e004c05380a300220b442d8827105120a1c403882904f200fc2a98021112611a404685fb10be1c6420386df07ea012418e8c3d000d00861ff84770041023604a8469060e03ea03cc2ed05d605f410d405d808a004c028c051051e0bb2024c21f01d9011e022801f0026029c05184470f0e06340f68161031a0bc410f8a390816110c0238102808b007c00980a70146111c14c82af057e0bf425b8079008a058200bc25704b2071c00b80f302690116069805d100e028c008875b108601f41368315007e010c44983ff020e011417c80488087154c04a8469008617ec16187130d02095c0e78ce9012101e600982fd031e0afc25b801f014e028c0088787016208c4136885f011a01e420b8893060e02ec23484ef071102ee06e8012811b007c00980a701460bf4118885f057e12dc058826d057a102c06c818b0aae023466c844d0bf61c641618a5f0745028e48680a3055a033407b83af059a0bc414381f48147151c06b854904e6243405d82cd05a209c414383af100e07d41b3843505e2015402880a318fe0022051c5cb014502ee2a3826f04e6033c06e803f0176222442a83af0a02074206ec2bf096e0c52067c2af100e10d415f84b704de09cc06b8315001200fc19483af08d21dd427e8bd4814f004c16584b7014e033419d40a7803e004c05380dd0226074c165803f023a04a4623889303fa095408680d3019e03e2094c013059612dc028828f05dd04761be880682270b2c0f684c50bb5037605380d30596074c0678013096e07f400f82af05fa00fc03e80dd062a0434623889301f30acc37740dd84e60024623828e817709cc0048c470b9e0ac2053c2cb0026029c0f6818d098a176c3c340a78026074c16580a705fa0abc403803f04ee12dc00f80bb0f0e07c4139826f0ef61dd428581d1062902ee0c7801f0aa612dc058819f00f2105c211889310be0c1c1c48469051d029e15680cd03d9028e3be818d03d901ae23b811c80c70a1c16482ce80930ffc010847708d620a414382c9030900860e982fb01ba133a009c01f0632055c05380490042001c2848063007e0c6c127801280c700f414a853c8093029c0ab831902520d3c0a680490fda13ac0ca816300c60444138828d01f216ec11f81fb0602020c1354063832a13ac05d80ab02f6077403583e308260dfc18985bf02560d54527841c80930c64053812904a2034c00f8157014609fc0b2803f0aa6012403185bf018f2b441098299047d01262a98049000d028e09480d3014e055c18c80bb007e02ac1bd81b5000e028c18f85bf026e2b42051c0ab0176104c1e2811307ca1d0c4f1806b0542028c06382ce836b094400f820f03361a2c5e985bf053208fc568419b84fa30da0cac01b13ed05ee05d80ab07bd04a6094814d0ed613dc053414d8b86029a094c157082e02a42758b5107be03bc094817b09820a1c16382d6814f055c0a68319014e0654009819984960d220cac23702ae029c23c8417015207dc1968074814f055c053814d84e6111a053c0a702ae0c6411b82730f0e08ec0a683e7033105360ca81568147104c051814c832b09cc0b040a782ae105c19480a913d613ac1ef83e1014e2d44094819b022206540bd41b18b8206d20d0c54b03c5055e18c80090006007c01f81a102ae06c40db8177037a074c20381bf1b82277a0dfc00300d106f618c81a1001206c42e084988363000c3c383af0bb610242e58498834306c40d0840b03a6194c1f3808b087106de13e85530a1a2f620d8c1a10816))) (q (q (ReplayFast.packedGroup 6 0x401f827b002605a400f800b001a00742a5820f005a00bc02b8009006601e423282630e3e1c6c349867705ca203414c8775002a08fc27e801b17ad00ce107854b00ae002413d81690f122184285880d073e06ec37f86fd05321a4c36b8c0109720054248823f04b632aa017c02f03520022017c3af041e152c27e8b0110c2314403c402d8b160cfc42f88cb073e251a00ec0d71196154c03c87190dbe088c38a84dd064e1382006c00b0002004c01f801f003a00342a5820f005a00245f084470f0e232c1258262805b000c5448786801b0c9413d8169000e035c09e820103e20cc4223801111960d3c0e6855300f21194131802f023e1c7c38d871d040e083440386df0d26198c36b82710aa2003414c8171005a0a7c023402d8d3600b408c811b01e2024c047826b0c5207140d28644805b00cc01a830d09c100760058001007e004c00f801d0a9600b400480a909d627945d388cb060631ac03c402d807e00741078013003e152c005800104f605a422f89e5088e232c03c8a090e3e1c7440386930dae09c4172829905a212444a5401d8056002c0008013000e035c2908011003a00244bc80a901220d040858c1b0222065c1a3821904e22a5c1a28191005a124c19c822e805b089c06b8011000e148401581c302d6008437781b3009e015413581970106039a00ec03f0002004c0b4813d0402035c223800b1196007c232855300f21c4c340871f0cc60074403802b000e00b4028c271053e0cf40f480c9024500b606b8296803b09ec504829b04ae24f41058207041a072c07a809907b5002e000803f04f6004c00f803d001600b42a5820f00a2015c0048059075e25a42ec801d0036028c27580750eea0d3c61285bb03720c8c06a83610a6a0ba203ac13b10190166223878710be092c0824057879a05dc2858b0080a300fc0098001001600b400f8a890f0e000c0048787088e092c13d8ce30d1626641a780030a96173c5d088a10802006c54c83e110de0c0c1a88444805b035c0f88199088d002e000803f04f6004c0b4801f0016083c028802d001202a448a8d89088e217c403829b025900b6028803f0016083c00f854b007a00040098059075e176400e84fd100e2c0401687d9044a06e402b848080b3162c19f8b0110bd014601f800b0026000400f89e5088e27ac1458807005a01262e7819c805b083c0b4827b05360684172400b800e004c01e80d7002227ac145829700150086503816a80170de414f833d05ae23d40ac821900b6068c66581ad04560eea000c00100420a5400585bf0b861f4c0b689f6804300b40058001052a01240ca8020809300240018086806f0cf415c8432805b002c000829515fe27dc010c5c318e1002e000803f0026051414a80510016008400180090156028a010c29500922d62005c295028a007c04889eb001225ec0444001807e004c00f800b0ba200b4003803700b200043c4819302620d3c01088610b861fb40b185bf00f900860b7834f0a1a16fc2ea870d0e061a4c4cc802105c60a6409f8237069a07744f681010de1008605589fb09d60082000c5530b86000405385bf0156174414f8065015a08ec11281ef047e058c03a40ad84fa14e40b780c6814f00240af800309ed01f60f7823f00eb00a409340018ba201f405580a70eea1f6403a842f0b7e0c5c00040a78ba214340cd87030baa027e12884f7047501f600481b702ed01961df840107a60fcc1f0405980b205fc0054059803e004c01f800b005a001c01b8aff00b20024275809f00fa027c00f8013007e002c0168007006e01640328008813f170c00540598aa606dc22e80ad0e32170c2df805880df1f640d583e70115016614f86df09ba0164015805f83b207bc56840598fb2069c07e81aa806f00b4003800b0b861f4c11281630dd616fc0d7803701aa27f4037831e805b007c00585d1007e004c2a58509005a0c6402f8789032604c41a78059015617544048703133213ac61e802080bf170c02f8538813b09f412f85c302a100b6009800b007e007c05b802d15fe13ac2e1806500fb0d0420d83df169604945104065880a06c2016c17f001214242a5827d00d606dc22e85c1049a32cc04587e10b7e006618183430fb1002e01f8013003e0514005800701ae232c22380110aa609f400c833103e208ec004834f02de00bc40381dd0dde13ac016402f8536084a016c271020216ec1328269058a36c200cc01f002600fc0058aff00320244275802d0682106c09283de805b035c223840502c100660a280d7027a0804465844715fe09f4004845d015a1c4c38c871d0d020b0c36b801903ba201c14d8257038e073c0908223005600b450486ef005e22842168d54805f0f3c1848064805b056c07780db0859006606b89ea8017051401f8013003e152c107800b088e006401680ab17c2055405181dd100e00bc3c487ed10c2142c03a81bb08060a6437688a2805f083c2a587050e3e1c6c3498677101a1dd43ec816f05ca0a6462a823e805b0024017802c8033002c2238145002600fc00f8aff13ca027403e800904c225ec430400b828a00fc107801f0a96004c11b800b013e00644658787047609f451f4019815608dc00c8be1014607744038877046e152c3828a470e36005433b880d0ee9028e5ac834f0469027e00580ab007e007c2a581450026) (ReplayFast.packedGroup 6 0x170c3b587e10fbe0dac5ef4015890e01a2006c0b30ccd00260008003053e0de410f81150b4a332c2b080e508ce0c84006831e800b003c00080030166007c00580110026001400380230a9605fc14084650b82005c0048041015213ac05a400980320054444840f00560db400480ee803302a405e8888802f2dbc65985c300322b4200ac36d0706139410b8336800b0004001829f06f2087c00a8ccb0b560d5c03982330009003e00080030166002c2e182b0801700440018013003e006c003800b001e152c1d7844711961e1c140807f14021c7442f86d718fe224c5ef849101be0582007c0d300020b5400980030022006c003801704a619fc353867d0016007c2a583af014a1d6c22388cb132e201c03f801d0e261c6c44986810cee02a4007885f067e00b41cf82111706082414e8ac70935005e005801f0036001c2a580010022000c00983af014a1d6c22388cb132e201c03f87130e3619ec3408677003a224c054800f10be0cfc016839f170608441028565002e018c17881d50406139200bc29905fa005c04b8238803b004c00f800316de012442f400b8016000200dc0010022000c009890d053e0de410f85a51996043c072856106ae0b5c190804d09520704377401180060004009803d11de285c148803b070204cc022855f059e0b5c15f800d083d003e015836d12f20e0c004cc1b096e0cda002c0030002004c1bc829f043e068c66581150b4a0bc41dd80e5021e0afc5ce818905ae0fbc25440038b7e001400180010026007c007800700220084040800b001209d400d85d91512173400e80670fb10086136801b0bb2173462a801d8fda0ab40dc8b9080373154465400989fa152c3c387710e4a1e2403f846515121c6c38e87750cee1b5c1cf8b6f05be08442c681e7096200242b3849712d21df2005c28f0016087425b82fd02ea0bb2007c001001e004640382af06f9003e486801f00260004001858b03e200144658447043e002c00e8893050211942a985fb0e3a1b5c38c86df001e004c000821f0016059c48680110a42006c151816b00520bf402d82f10292051c07c401d850211940b385530bf61c7c33181170e3a1b5c38c82c30e26162c100813d012a02341248cc303be0ddc0ae8223061600c400d80e10086159433482a904cd006e10f8521019216ac17e839914ca0b32007cb6b10bd002e14782eb00160bca002c5bf0009002e0c182fc800b00f4000829119a623bc00980050016000401e80050006012c14880810026007c48682d3043e002417582fd057a0d9454b831110bd00161488cd311de00142af800f04ba261a007c0a106bd0016303824502a6239a001c5bf003e004c0008003000a003c00380c30b9a006a007c58b121a02e411188cb050211942a98024800b00041488015001e001200ac01505d614a4176401b888e1f643f6891516de1f7a00ac2bf01820bf2001c5bf0005003e0008013007a23bc50b82910702002e02e894d06be157a001c01f0006001c2a580130002002c4f280d3029e232c0a0807e8007004c000802b0186087c2908003004205ac0bc82eb0546169466582cd08ae0a44087856109520a1c006c1c106bd002e2df89e5051e27aa002c18105260bb403682fe8007087c290802105e1000618c8001007e004c00f800b0006001428486dd001a1dd404384d50f11003610785090a9605a4006824d03ca1f644068b010dfa002436b80a914fa13ac568844d00a50036107850904f62a2a002c0030026002c2e88001007e09ec0b4801f000e0014006800f0a1a16fc1bc829f002a14fc2aa85530a8a1d7c42381310baa2a2c386870b040a081c10686930dae169c6c68399097207cc0a18266802b174404f85bf0a1a09ec0b485d50e1a1c0c38587090d26266448b86d705be363417b807905321d7c11f834d0fda09c403d8491096a114c04d82aa801f21841528774801b002c2df800b000e0014007803d002600040b4803f053e0cf416b82990922056417082190d22068c36b83990971001600180130016007c01f80050b7e006c00a800c803708940f7844f02c60ae40b9400d803e004c01f800104f6002c00180050ba2006c00480a909d600346f183050a1a01dc65a400d801a1434035401b8002004c22f83cd003e00fc0058003000a075c0db800d8b8601ba002c03d0b7e0de414f833d05ae13a40ac82190346332c1dd8027006e23d2001c0130016007c000803f0006152c284820f0dba0014043878900f2170c04e871b0ed619dc0ca832b025e0442002c0030016000401f8013003e00ac00285bf06da003400480a90682091c20d80bf1836042c1a38039083e065c0c8807105122d9c0e1832f05ad00362df800c800b00ac001800b000200fc009801f0b7e0db400680090152091c20d896f017e13ac49a8c1b02160d1c01c8085088a0012006c5090a96117c2e185c117760c0c04581388007004c0058001000e000c006801d001216fc14f801b00ca125415284d8803b0f342e180a6801b003400540158aa605fa006c02b000e16fc14f805e8007001c0068003001216fc01e8521053e0cf416b80c90036056402d806505ba061c06284a8801f1744128800f0475000e1e68003001e170c0af400d807a003410c85bf053e0cf40ac82d6801b00ac01e8521038616fc14f81af00a20cf40f480608017)) (q (ReplayFast.packedGroup 1 0x17140004003888e1724000c03f003e004400480070a96002c0078001000602cc0098005001a0a0403f871d0dae005400b85c30ed628043ec40178b82) (ReplayFast.packedGroup 0 0x42de8003075e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2219255 : (runProg 6 (evenMask 217) (s2219255,get4 s2219255 0) p2219255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h82 h84 h90 h92 h122 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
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
  have good : Claims4 f s2219255 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4059 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),Z2251,Z3193⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1520,Z2371,Z3589⟩,⟨Z631,(R u101 (R u65 Z1704 65) 101),Z2650,Z3854⟩,⟨Z796,(R u101 Z1939 101),Z2847,(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4076,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1227 84),Z2267,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u90 Z472 90),Z4144,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1557,Z2415,Z3653⟩,⟨Z686,Z1814,(R u84 Z2692 84),Z3880⟩,⟨Z917,Z2029,Z2901,Z3972⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4096,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2311 101),Z3372⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,Z1590,Z2465,Z3718⟩,⟨(R u7 Z723 7),Z1867,Z2754,Z3919⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u121 Z2096 121),(R u59 (R u57 Z3002 57) 59),(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4112,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1494,Z2343,Z3452⟩,⟨Z573,(R Z1628 u64 64),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3780⟩,⟨Z764,(R u101 Z1901 101),(R (R Z2804 u86 86) u114 114),Z3936⟩,⟨(R Z1102 u18 18),(R Z2167 u122 122),(R u121 Z3132 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1186,Z2255,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),Z4132,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 Z1532 90),Z2375,Z3614⟩,⟨(R Z646 u69 69),Z1729,Z2658,Z3862⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),Z2858,Z3958⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4083,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u121 (R u90 Z1271 90) 121),Z2271,Z3321⟩,⟨⟨(R u90 Z482 90),Z4148,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1564,Z2430,Z3661⟩,⟨Z699,(R Z1839 u44 44),(R u37 Z2710 37),Z3897⟩,⟨(R Z942 u20 20),Z2049,(R Z2909 u128 128),Z3976⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4100,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1393 u123 123),(R u101 Z2320 101),Z3385⟩,⟨⟨Z538,Z4164,Z538,Z538⟩,Z1595,Z2474,Z3753⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),Z2764,Z3924⟩,⟨Z1027,(R u121 Z2109 121),(R u59 (R u57 Z3012 57) 59),(R Z4013 u86 86)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4116,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1498,Z2348,Z3481⟩,⟨(R Z595 u92 92),(R Z1632 u64 64),Z2632,Z3806⟩,⟨Z774,(R u37 Z1910 37),Z2810,(R Z3941 u86 86)⟩,⟨(R u7 Z1141 7),(R (R Z2192 u41 41) u44 44),(R u121 Z3142 121),Z4046⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z1198,Z2259,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z444,Z4136,Z444,Z444⟩,(R u90 Z1539 90),Z2382,Z3618⟩,⟨Z652,Z1749,Z2678,Z3868⟩,⟨Z805,(R u101 (R u71 Z1988 71) 101),Z2882,Z3964⟩⟩,⟨⟨⟨Z261,Z4088,Z261,Z261⟩,(R u90 (R u82 Z1319 82) 90),Z2275,Z3333⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,Z1581,(R (R Z2456 u44 44) u64 64),Z3675⟩,⟨Z703,Z1849,(R u101 Z2734 101),Z3906⟩,⟨Z961,Z2053,(R u121 Z2940 121),(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4104,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1413,Z2332,Z3424⟩,⟨Z545,Z1603,(R Z2485 u128 128),Z3759⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),Z2770,(R Z3928 u114 114)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3052,Z4034⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4120 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1503,Z2361,Z3528⟩,⟨Z599,(R (R Z1657 u92 92) u128 128),(R Z2641 u123 123),Z3823⟩,⟨Z778,Z1931,Z2832,Z3946⟩,⟨(R u71 Z1161 71),Z2205,(R u121 Z3150 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1215 84),Z2263,Z3257⟩,⟨⟨Z458,Z4140,Z458,Z458⟩,Z1553,Z2407,Z3633⟩,⟨Z676,Z1773,(R u84 Z2682 84),Z3876⟩,⟨Z809,Z2011,Z2886,Z3968⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4092 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1362 u25 25),(R (R Z2299 u41 41) u61 61),Z3351⟩,⟨⟨Z522,(R Z4156 u114 114),Z522,Z522⟩,Z1585,(R (R Z2460 u44 44) u64 64),Z3710⟩,⟨(R u7 Z713 7),Z1855,(R u101 Z2742 101),Z3912⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2057,(R u121 Z2944 121),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4108 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1470 u25 25) u61 61),Z2339,Z3437⟩,⟨Z563,Z1609,(R (R Z2537 u81 81) u114 114),Z3763⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),Z2781,Z3932⟩,⟨Z1091,Z2156,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4038⟩⟩,⟨⟨⟨Z387,Z4124,Z387,Z387⟩,Z1510,Z2367,Z3545⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3829⟩,⟨Z790,(R u101 Z1935 101),Z2837,Z3950⟩,⟨(R u71 Z1169 71),(R Z2220 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1177,Z2252,Z3204⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u90 Z1527 90),Z2372,Z3593⟩,⟨Z632,Z1712,Z2652,Z3859⟩,⟨Z798,(R u101 Z1940 101),Z2850,Z3955⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,Z1228,Z2268,(R Z3263 u123 123)⟩,⟨⟨(R u90 Z476 90),Z4145,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1558,Z2418,Z3654⟩,⟨Z688,Z1817,(R u84 Z2693 84),Z3881⟩,⟨Z930,Z2031,(R Z2906 u128 128),Z3973⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4097,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1390 u92 92) u123 123),(R u101 Z2313 101),Z3373⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,Z1591,Z2466,Z3719⟩,⟨(R u7 Z725 7),Z1868,Z2755,Z3920⟩,⟨(R (R u84 Z1021 84) u92 92),(R u121 Z2100 121),(R u59 (R u57 Z3003 57) 59),(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4113,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1495,Z2344,Z3458⟩,⟨Z579,(R Z1629 u64 64),(R (R Z2567 u18 18) u58 58),Z3782⟩,⟨Z768,(R u101 (R Z1904 u69 69) 101),(R (R Z2805 u86 86) u114 114),Z3937⟩,⟨(R u7 Z1132 7),(R Z2168 u122 122),(R u121 Z3136 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1191,Z2256,(R Z3209 u122 122)⟩,⟨⟨Z436,Z4133,Z436,Z436⟩,(R u90 Z1533 90),Z2377,Z3615⟩,⟨(R Z647 u69 69),Z1732,Z2659,Z3863⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),Z2859,Z3959⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4084,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 Z1274 121),Z2272,Z3322⟩,⟨⟨(R u90 Z485 90),Z4149,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1565,Z2432,Z3663⟩,⟨Z700,(R Z1844 u44 44),(R (R Z2722 u49 49) u61 61),Z3898⟩,⟨(R u84 Z948 84),Z2050,(R Z2910 u128 128),Z3977⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4101,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1400,Z2325,Z3386⟩,⟨⟨Z540,Z4165,Z540,Z540⟩,Z1597,Z2479,Z3754⟩,⟨(R u71 Z739 71),(R u37 Z1879 37),Z2766,Z3925⟩,⟨Z1028,Z2112,(R u59 (R u57 Z3013 57) 59),(R Z4014 u86 86)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4117,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1499,Z2356,Z3483⟩,⟨(R Z596 u92 92),(R (R Z1654 u92 92) u128 128),Z2633,Z3808⟩,⟨Z775,(R u37 Z1912 37),Z2811,Z3943⟩,⟨(R u7 Z1143 7),Z2200,(R u121 Z3143 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4069,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2260,Z3251⟩,⟨⟨Z451,Z4137,Z451,Z451⟩,Z1542,Z2383,Z3619⟩,⟨Z661,(R (R Z1761 u66 66) u114 114),Z2679,Z3873⟩,⟨Z806,(R u101 (R u71 Z1997 71) 101),(R Z2883 u64 64),Z3965⟩⟩,⟨⟨⟨Z264,Z4089,Z264,Z264⟩,(R u90 (R u82 Z1331 82) 90),Z2276,Z3335⟩,⟨⟨Z500,(R Z4153 u114 114),Z500,Z500⟩,Z1582,(R Z2457 u44 44),Z3689⟩,⟨Z704,Z1851,(R u101 Z2736 101),Z3907⟩,⟨(R Z969 u81 81),Z2054,(R u121 Z2941 121),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4105,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1420 u20 20) u26 26),Z2333,Z3427⟩,⟨Z546,Z1605,(R Z2486 u128 128),Z3760⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),Z2771,Z3929⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u59 Z3061 59),Z4035⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4121 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1504,Z2362,Z3531⟩,⟨Z602,(R (R Z1658 u92 92) u128 128),(R Z2642 u123 123),Z3825⟩,⟨Z785,(R u101 Z1932 101),Z2833,Z3947⟩,⟨(R u71 Z1163 71),Z2207,Z3158,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4073 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1217,Z2264,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z467,(R Z4141 u114 114),Z467,Z467⟩,Z1554,Z2408,Z3635⟩,⟨Z678,Z1791,(R u84 Z2683 84),Z3877⟩,⟨Z810,Z2022,Z2888,Z3969⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1379,(R u101 Z2304 101),Z3352⟩,⟨⟨Z523,(R Z4157 u114 114),Z523,Z523⟩,Z1586,(R (R Z2461 u44 44) u64 64),Z3712⟩,⟨(R u7 Z716 7),Z1858,(R u101 Z2745 101),Z3913⟩,⟨(R u84 Z1003 84),Z2059,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4109,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1472 u25 25) u61 61),Z2340,Z3439⟩,⟨(R Z569 u44 44),Z1614,(R (R Z2562 u49 49) u58 58),Z3764⟩,⟨Z758,(R u101 Z1896 101),Z2793,Z3933⟩,⟨Z1092,Z2161,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4125,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1514,Z2368,Z3572⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1692 65) 101),Z2647,Z3830⟩,⟨Z791,(R u101 Z1936 101),Z2839,Z3951⟩,⟨(R u71 Z1171 71),(R Z2221 u123 123),(R (R Z3183 u58 58) u61 61),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2253,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4130,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1529,Z2373,Z3610⟩,⟨Z635,Z1724,Z2653,Z3860⟩,⟨Z799,(R u101 Z1941 101),Z2855,Z3956⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4078,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 (R u90 Z1265 90) 121),Z2269,Z3318⟩,⟨⟨(R u90 Z478 90),Z4146,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1559,Z2420,Z3656⟩,⟨Z694,Z1818,(R Z2694 u114 114),Z3895⟩,⟨Z932,Z2034,(R Z2907 u128 128),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4098,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1391 u92 92) u123 123),(R u101 Z2316 101),Z3382⟩,⟨⟨Z532,Z4162,Z532,Z532⟩,Z1592,Z2468,Z3724⟩,⟨Z728,Z1869,Z2760,Z3922⟩,⟨Z1023,(R u121 Z2102 121),(R u59 (R u57 Z3010 57) 59),(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1496,Z2345,Z3463⟩,⟨Z583,(R Z1630 u64 64),Z2594,Z3783⟩,⟨Z770,Z1905,Z2806,Z3938⟩,⟨(R u7 Z1137 7),(R Z2169 u122 122),(R u121 Z3137 121),(R Z4044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,Z2257,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z440,(R Z4134 u114 114),Z440,Z440⟩,Z1536,Z2379,Z3616⟩,⟨(R Z649 u69 69),Z1734,Z2661,Z3864⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64),(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4086,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u121 Z1277 121),Z2273,Z3328⟩,⟨⟨(R Z488 u66 66),Z4150,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1579,Z2434,Z3665⟩,⟨Z701,Z1845,(R u101 Z2729 101),(R Z3902 u86 86)⟩,⟨(R u84 Z950 84),Z2051,(R Z2911 u128 128),Z3978⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4102,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1401,Z2329,Z3390⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,Z1598,(R Z2482 u128 128),Z3757⟩,⟨(R u71 Z740 71),(R u37 Z1880 37),Z2767,Z3926⟩,⟨Z1030,Z2117,(R u59 (R u57 Z3014 57) 59),(R Z4015 u86 86)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4118,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1500,Z2358,Z3501⟩,⟨(R Z597 u92 92),(R (R Z1655 u92 92) u128 128),Z2636,Z3820⟩,⟨Z776,(R u37 Z1913 37),Z2813,Z3944⟩,⟨Z1151,Z2201,(R u121 Z3144 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4070,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1205 u20 20),Z2261,Z3252⟩,⟨⟨Z453,Z4138,Z453,Z453⟩,(R u90 Z1545 90),Z2388,Z3620⟩,⟨Z673,(R (R Z1763 u66 66) u114 114),(R u84 Z2680 84),Z3874⟩,⟨Z807,(R u101 (R u71 Z1999 71) 101),(R Z2884 u64 64),Z3966⟩⟩,⟨⟨⟨Z267,Z4090,Z267,Z267⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R u37 Z2278 37),Z3337⟩,⟨⟨Z503,(R Z4154 u114 114),Z503,Z503⟩,Z1583,(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨Z705,Z1852,(R u101 Z2738 101),Z3908⟩,⟨(R u84 (R u82 Z997 82) 84),Z2055,(R u121 Z2942 121),(R Z4002 u86 86)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4106,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1447,Z2335,Z3433⟩,⟨Z558,Z1606,(R Z2487 u128 128),Z3761⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z2772,Z3930⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R Z2143 u44 44) u58 58),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4036⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4122,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1508,Z2365,Z3534⟩,⟨Z605,Z1659,(R Z2644 u123 123),Z3827⟩,⟨Z787,(R u101 Z1933 101),Z2834,Z3948⟩,⟨(R u71 Z1165 71),(R Z2217 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1225 84),Z2265,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u90 Z469 90),Z4142,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1555,Z2411,Z3641⟩,⟨Z681,Z1799,Z2690,Z3878⟩,⟨(R u1 Z823 1),Z2025,Z2889,Z3970⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z4094,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,Z1384,(R u101 Z2307 101),Z3353⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1588,Z2462,Z3713⟩,⟨(R u7 Z719 7),Z1859,Z2748,Z3914⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2060,(R u59 (R u57 Z3000 57) 59),(R Z4007 u86 86)⟩⟩,⟨⟨⟨Z334,Z4110,Z334,Z334⟩,Z1475,Z2341,Z3443⟩,⟨(R Z571 u44 44),Z1623,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3776⟩,⟨Z759,(R u101 Z1898 101),(R (R Z2801 u86 86) u114 114),Z3934⟩,⟨(R Z1098 u18 18),(R Z2164 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4040⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4126,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1515,Z2369,Z3583⟩,⟨Z626,(R u101 (R u65 Z1698 65) 101),Z2648,Z3831⟩,⟨Z794,(R u101 Z1937 101),Z2841,Z3952⟩,⟨(R u71 Z1172 71),(R Z2222 u123 123),(R (R Z3184 u58 58) u64 64),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4062,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,Z1184,Z2254,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4131,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1530,Z2374,Z3613⟩,⟨Z638,Z1726,Z2655,Z3861⟩,⟨Z800,Z1957,Z2856,Z3957⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4080,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u121 (R u90 Z1268 90) 121),Z2270,Z3319⟩,⟨⟨Z479,(R Z4147 u114 114),Z479,Z479⟩,Z1560,Z2427,Z3658⟩,⟨Z698,Z1830,Z2700,Z3896⟩,⟨(R Z940 u20 20),Z2048,Z2908,Z3975⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1392 u92 92) u123 123),(R u101 Z2317 101),Z3384⟩,⟨⟨Z535,Z4163,Z535,Z535⟩,Z1594,Z2472,Z3739⟩,⟨(R u71 Z733 71),Z1870,Z2762,Z3923⟩,⟨Z1025,(R u121 Z2106 121),(R u59 (R u57 Z3011 57) 59),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4115,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1497,Z2346,Z3477⟩,⟨(R Z593 u92 92),(R Z1631 u64 64),Z2627,Z3801⟩,⟨Z771,(R u37 Z1906 37),Z2807,Z3939⟩,⟨(R u7 Z1139 7),Z2170,(R u121 Z3138 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4067,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1197,Z2258,Z3211⟩,⟨⟨Z441,Z4135,Z441,Z441⟩,(R u90 Z1538 90),Z2380,Z3617⟩,⟨(R Z651 u69 69),Z1735,Z2664,Z3866⟩,⟨Z804,(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64),Z3963⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,(R u121 Z1280 121),Z2274,Z3331⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,Z1580,Z2435,Z3670⟩,⟨Z702,Z1846,(R u101 Z2732 101),Z3905⟩,⟨(R u84 Z952 84),Z2052,(R u121 Z2939 121),Z3979⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4103,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1404,Z2330,Z3422⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,Z1600,(R Z2484 u128 128),Z3758⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),Z2768,(R Z3927 u114 114)⟩,⟨Z1032,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3015 57) 59),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4119,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1502,Z2359,Z3506⟩,⟨(R Z598 u92 92),(R Z1656 u128 128),Z2639,Z3822⟩,⟨Z777,(R u37 Z1915 37),Z2831,Z3945⟩,⟨(R u71 Z1158 71),Z2203,(R u121 Z3149 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1213 84),Z2262,Z3253⟩,⟨⟨Z455,Z4139,Z455,Z455⟩,(R Z1550 u86 86),Z2389,Z3632⟩,⟨Z675,Z1765,Z2681,Z3875⟩,⟨Z808,(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64),Z3967⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4091 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1341,(R u37 Z2291 37),Z3339⟩,⟨⟨Z519,(R Z4155 u114 114),Z519,Z519⟩,Z1584,(R Z2459 u64 64),Z3708⟩,⟨(R u7 Z710 7),Z1853,(R u101 Z2740 101),Z3910⟩,⟨(R u84 (R u82 Z999 82) 84),Z2056,(R u121 Z2943 121),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1469 u25 25) u61 61),Z2336,Z3434⟩,⟨Z560,Z1608,(R u121 Z2525 121),Z3762⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z2773,Z3931⟩,⟨Z1079,Z2154,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨Z386,Z4123,Z386,Z386⟩,Z1509,Z2366,Z3540⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3828⟩,⟨Z788,(R u101 Z1934 101),Z2836,Z3949⟩,⟨(R u71 Z1167 71),(R Z2219 u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1226 84),Z2266,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,Z1556,Z2414,Z3645⟩,⟨Z685,Z1813,(R u84 Z2691 84),Z3879⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),Z2028,Z2898,Z3971⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z4095,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R Z1388 u92 92),(R u101 Z2310 101),Z3359⟩,⟨⟨Z526,Z4159,Z526,Z526⟩,Z1589,Z2463,Z3715⟩,⟨(R u7 Z722 7),Z1865,Z2753,Z3916⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u121 Z2093 121),(R u59 (R u57 Z3001 57) 59),(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4111,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1476,Z2342,Z3449⟩,⟨(R Z572 u44 44),Z1627,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3778⟩,⟨Z761,(R u101 Z1899 101),(R (R Z2802 u86 86) u114 114),Z3935⟩,⟨(R Z1101 u18 18),(R Z2166 u122 122),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4041⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4127,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1516,Z2370,Z3585⟩,⟨Z628,(R u101 (R u65 Z1703 65) 101),Z2649,Z3832⟩,⟨Z795,(R u101 Z1938 101),Z2843,Z3953⟩,⟨(R u71 Z1174 71),Z2250,Z3192,Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2219255 ok2219255)
