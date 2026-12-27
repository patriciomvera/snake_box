import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2482636 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 1035927981531652258) (lf 972891882211819656) (lf 1080995317913796782)) (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605713) (lf 122609976533143) (lf 16846119099)) (node (lf 7969822190145161576584) (lf 855784546461073558) (lf 140202833862875) (lf 3162383)) (node (lf 123708011454623) (lf 106115691372703) (lf 130857387704518) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802173604) (lf 62128917192777) (lf 1085498367919390896)) (node (node (lf 117110136283269) (lf 138551351017536) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 1008925627905638600) (lf 16980484317)) (node (lf 51129505521685) (lf 11585104751532957909034) (lf 1585320401457348640) (lf 3277089)) (node (lf 12013838499) (lf 1581121) (lf 6778593321) (lf 3375481))) (node (node (node (lf 774704907479523460) (lf 126455380754476) (lf 774704907479523460) (lf 774704907479523460)) (lf 26941055082509) (lf 14430150867) (lf 1859763)) (node (node (lf 100615985488019) (lf 131954818023496) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 53332555767837) (lf 140203773386943)) (node (lf 4228112407) (lf 12953493677) (lf 8302034753247350751392) (lf 3424567)) (node (lf 125905692565667) (lf 141300197695649) (lf 132507057873125) (lf 3539325))) (node (node (node (lf 11879587985) (lf 139650057355316) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 119311307415701) (lf 7986798679)) (node (node (lf 101715094462613) (lf 125359358771296) (lf 101715094462613) (lf 101715094462613)) (lf 12416622757) (lf 121510330736797) (lf 141303419248833)) (node (lf 35736342749209) (lf 35738356244527) (lf 125909316706469) (lf 3178833)) (node (lf 56628540153895) (lf 15436677319) (lf 9298240007368015970476) (lf 116558433779736)))) (node (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (lf 2751782921) (lf 1925339) (lf 7584211053)) (node (node (lf 117108257235091) (lf 126456320278586) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446929) (lf 999917878962077846) (lf 208915598884972)) (node (lf 120407194837147) (lf 106115288719529) (lf 140202833862815) (lf 3293455)) (node (lf 106113677893777) (lf 105015911309487) (lf 1071983720075411622) (lf 3539297))) (node (node (node (lf 92919001325701) (lf 138549740404776) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802157192) (lf 132505178579145) (lf 1007735)) (node (node (lf 1237015) (lf 1753174) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 14967087323) (lf 14093884496544902529118)) (node (lf 14832345243) (lf 12819325083) (lf 123710025212113) (lf 3326247)) (node (lf 15235080355) (lf 1441187619047604256) (lf 16040960235) (lf 3473785))) (node (node (node (lf 1302673) (lf 100067638165556) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 14430134419) (lf 16980549845)) (node (node (lf 963857191877664914) (lf 123159530176596) (lf 963857191877664914) (lf 963857191877664914)) (lf 12550824099) (lf 123709890978005) (lf 9445881521099197104318)) (node (lf 12819112095) (lf 16980123821) (lf 9445746396616225063072) (lf 3391803)) (node (lf 125905692598437) (lf 112713432342661) (lf 130307900350637) (lf 3441023))) (node (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 9003002018649834406036) (lf 8523849851)) (node (node (lf 119307817394327) (lf 139653010145376) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 8265136760400524181660) (lf 1157564758318907584)) (node (lf 35736342732817) (lf 35738356211743) (lf 1099008066820260004) (lf 3490133)) (node (lf 100616656707747) (lf 114912455614661) (lf 69826572574823) (lf 131951596797976)))) (node (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (lf 10920688686960707141640) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 86321931657349) (lf 1572928) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849709) (lf 119311441764505) (lf 17249050875)) (node (lf 120407194820755) (lf 106115288703129) (lf 140202699579551) (lf 3293463)) (node (lf 123705863905425) (lf 140200551866527) (lf 925799) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 132506252353737) (lf 2056437)) (node (node (lf 1252047977422454807) (lf 1966192) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 8855301943827497320592) (lf 14967070931) (lf 14093884494345342271550)) (node (lf 14832345229) (lf 12953542813) (lf 123710025179297) (lf 3375413)) (node (lf 1351717) (lf 12953575601) (lf 16846282987) (lf 3195259))) (node (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 22817767509) (lf 16443416757)) (node (node (lf 18143619768341) (lf 138552693194836) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 121510733455517) (lf 141304359002337)) (node (lf 14966579355) (lf 16980025501) (lf 15772475619) (lf 3375425)) (node (lf 99517413499013) (lf 125908377247941) (lf 132507057823917) (lf 92369177608216))) (node (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 1761367) (lf 17114833147)) (node (node (lf 101715094446217) (lf 139653278580836) (lf 101715094446217) (lf 101715094446217)) (lf 11437512784544503578646) (lf 9298167940976408625308) (lf 3350935)) (node (lf 53330676293657) (lf 69823216705591) (lf 1099008066820014244) (lf 3424599)) (node (lf 127005875314855) (lf 119310502125705) (lf 140203907735787) (lf 94568469331996)))) (node (node (node (node (lf 13221666949) (lf 1376296) (lf 13221666949) (lf 13221666949)) (lf 97318121824393) (lf 15906611405) (lf 141303419347121)) (node (node (lf 117108257235077) (lf 123158187999296) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 123709622493385) (lf 17249050861)) (node (lf 981886983952629915) (lf 864792845495992472) (lf 1144036915530088606) (lf 3522841)) (node (lf 8264866511433774596240) (lf 9371810785588751548590) (lf 925797) (lf 3359091))) (node (node (node (lf 900803498022609028) (lf 116559775957036) (lf 900803498022609028) (lf 900803498022609028)) (lf 1053944579064430763) (lf 1080987069898653896) (lf 2056419)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 3959873587) (lf 16846119067) (lf 141304358756543)) (node (lf 2214846487) (lf 16980074677) (lf 123709890896033) (lf 3506485)) (node (lf 1315106069726691365) (lf 12953526449) (lf 1941613) (lf 3391869))) (node (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 186923151433748) (lf 974903)) (node (node (lf 1261025489527685128) (lf 126458199326806) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387137825643986964) (lf 139103322218701) (lf 141304358772929)) (node (lf 8191210140627843104918) (lf 1135009372759752860) (lf 1876069) (lf 3506497)) (node (lf 6641602578041397330052) (lf 1026932878649892996) (lf 139104127590573) (lf 102264782405656))) (node (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 122610110881991) (lf 17114816747)) (node (node (lf 6789122479188201341064) (lf 138554572243056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 1576312652513853470) (lf 3547567)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 131407143526599) (lf 3277151)) (node (lf 127005875364007) (lf 972891882211819716) (lf 140203907735727) (lf 105563585773596))))) (node (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 972891882211803272) (lf 1144046262788374702)) (node (node (lf 46732801187861) (lf 117660227125306) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446957) (lf 999917878962176198) (lf 9372081034554964132026)) (node (lf 7969822190145161560200) (lf 106115288719541) (lf 123710025195679) (lf 3211535)) (node (lf 88521223381137) (lf 140200686117047) (lf 130857387704486) (lf 3440993))) (node (node (node (lf 1188989886728896521) (lf 125355600674856) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 792726454291169416) (lf 1513271052884049936) (lf 9445818464107209818288)) (node (node (lf 6641530511650192507012) (lf 139650862661696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 1008925627905638552) (lf 9445872513900345131228)) (node (lf 10478164982626875768844) (lf 11585104751532957909018) (lf 1585320401457250336) (lf 3195173)) (node (lf 15235063971) (lf 35738356162593) (lf 925769) (lf 3408249))) (node (node (node (lf 918828892453707908) (lf 131952938975276) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926672416805) (lf 14698586323) (lf 1728691)) (node (node (lf 118209782145171) (lf 138551887888456) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 68725987057693) (lf 1153061709118554334)) (node (lf 6375858207) (lf 12953493661) (lf 9445746397716005191840) (lf 3506487)) (node (lf 125906229436579) (lf 9445602264933327044768) (lf 139104396091627) (lf 3359103))) (node (node (node (lf 14027071633) (lf 102266795671606) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 121510330671253) (lf 7986667575)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 12416622741) (lf 139103053717661) (lf 1157564759124345056)) (node (lf 53330676293663) (lf 35738356244511) (lf 130307497435301) (lf 3375445)) (node (lf 56628540203047) (lf 15436792007) (lf 9298226494919463764140) (lf 117657945423896)))) (node (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 3288670245) (lf 15705260236) (lf 7584210993)) (node (node (lf 99516339626131) (lf 131953878499386) (lf 99516339626131) (lf 99516339626131)) (lf 91882494582086001678942224) (lf 999917328870719638) (lf 208915598884956)) (node (lf 102814874558611) (lf 106115288719513) (lf 140202699612375) (lf 3326223)) (node (lf 123705863938193) (lf 105015911309471) (lf 7584145509) (lf 3424613))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 1400875) (lf 114912724066449) (lf 974899)) (node (node (lf 47830836387863) (lf 1835104) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607889) (lf 14832853203) (lf 14093884496544902529086)) (node (lf 10805813397) (lf 9224227823600260169882) (lf 141302345490653) (lf 3522857)) (node (lf 12013887651) (lf 1441187619047604256) (lf 15906726115) (lf 3506553))) (node (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (lf 11879686309) (lf 14698569875) (lf 16980549813)) (node (node (lf 963870386419859607) (lf 125358553464916) (lf 963870386419859607) (lf 963870386419859607)) (lf 12550824083) (lf 139103322218715) (lf 1153061708313116862)) (node (lf 14966595743) (lf 16980123805) (lf 15504023779) (lf 3522875)) (node (lf 99517145063557) (lf 125908377215173) (lf 139104127639725) (lf 3506559))) (node (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 9002984002601856041108) (lf 8389615675)) (node (node (lf 119307280507017) (lf 126459138850916) (lf 119307280507017) (lf 119307280507017)) (lf 30239992635415) (lf 9298167940976811344028) (lf 1157563658807279808)) (node (lf 53328528777233) (lf 69823350956087) (lf 1062975421309026468) (lf 3539285)) (node (lf 127004935774371) (lf 119310502125765) (lf 69826572574767) (lf 138548666662936)))) (node (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 14832738501) (lf 141303419363565)) (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 123709622509769) (lf 16980599021)) (node (lf 120409073901723) (lf 101716973658265) (lf 1008928926708973726) (lf 3375385)) (node (lf 123708011454617) (lf 140200551833775) (lf 7584145481) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 129204361715875) (lf 123709085524113) (lf 2007267)) (node (node (lf 1252047979033116695) (lf 2064508) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1466419) (lf 16846151899) (lf 141304358985951)) (node (lf 8117288054694580748428) (lf 16980123835) (lf 123710025113761) (lf 3391797)) (node (lf 29140078370853) (lf 12953575585) (lf 16040943787) (lf 3219847))) (node (node (node (lf 2214731785) (lf 116560312827956) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 186923151433748) (lf 1040503)) (node (node (lf 13745439023113) (lf 139652204838996) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 123709890928845) (lf 141304359002305)) (node (lf 12819095703) (lf 16979959965) (lf 15504007331) (lf 3408193)) (node (lf 125906229502117) (lf 117111747289221) (lf 139104396091597) (lf 94568200896536))) (node (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 188024407965783) (lf 16980599019)) (node (node (lf 119307280490633) (lf 131956831289446) (lf 119307280490633) (lf 119307280490633)) (lf 11437512784544503480342) (lf 1826911) (lf 3416479)) (node (lf 53330676293649) (lf 69823216705583) (lf 1892455) (lf 3490135)) (node (lf 100617059360931) (lf 119311039013061) (lf 132507192090799) (lf 98966515908636)))) (node (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 14832738445) (lf 132507057660081)) (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 97318390276241) (lf 123709622493337) (lf 17249050845)) (node (lf 981886983952621714) (lf 833265998702641304) (lf 1843297) (lf 3195163)) (node (lf 8265006124671624773776) (lf 9371810785588751548574) (lf 7584129065) (lf 3391859))) (node (node (node (lf 900812294115631236) (lf 117659287601196) (lf 900812294115631236) (lf 900812294115631236)) (lf 1053944578930204834) (lf 1008921229187940496) (lf 2056403)) (node (node (lf 100615985504407) (lf 123158724870216) (lf 100615985504407) (lf 100615985504407)) (lf 12282405043) (lf 9224371956933029675162) (lf 140204578824415)) (node (lf 4228128799) (lf 12550774941) (lf 141302345441489) (lf 3522869)) (node (lf 95119098552483) (lf 12953526433) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 10805715081) (lf 126455917625396) (lf 10805715081) (lf 10805715081)) (lf 7449468971) (lf 186923151433748) (lf 8523800679)) (node (node (lf 1261025489527668744) (lf 131955757547606) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387137825643986964) (lf 123709890863261) (lf 141304224686305)) (node (lf 1318945) (lf 1135012671294636188) (lf 7315693605) (lf 3522881)) (node (lf 8412490009117514285188) (lf 1026937276964839556) (lf 130307497500845) (lf 105563317338136))) (node (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 122610110881943) (lf 17114816731)) (node (node (lf 7969714099905612644488) (lf 139654083887216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 1576329145255452702) (lf 3383707)) (node (lf 123705863954589) (lf 106115691405495) (lf 131407143526567) (lf 3318163)) (node (lf 819750800968704162) (lf 7969930299079227113608) (lf 140203773485287) (lf 1277980))))) (node (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 1794253) (lf 1144045712696983726)) (node (node (lf 86321931657363) (lf 123157785346106) (lf 86321931657363) (lf 86321931657363)) (lf 35737416572945) (lf 999917878962176150) (lf 2072701)) (node (lf 1269787) (lf 101717107974313) (lf 140202833862871) (lf 3244303)) (node (lf 106113677893785) (lf 140200686117039) (lf 127008761233574) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 828755251310133384) (lf 1513271053890756624) (lf 1153054011731607728)) (node (node (lf 7822122132367603810436) (lf 1638472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 977398781112287384) (lf 2089087)) (node (lf 10805813403) (lf 12819325107) (lf 1585320401323032608) (lf 3227943)) (node (lf 11476983971) (lf 175926223028272) (lf 925737) (lf 3424633))) (node (node (node (lf 385055) (lf 138550008840236) (lf 385055) (lf 385055)) (lf 11611234469) (lf 14295916691) (lf 1126034062429536434)) (node (node (lf 118209782210711) (lf 139651399532616) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 68725718556701) (lf 1153061709118554302)) (node (lf 10805829787) (lf 16980123829) (lf 9445746397716005126304) (lf 3522871)) (node (lf 99517413531813) (lf 117111747322053) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 14027202705) (lf 105565330604086) (lf 14027202705) (lf 14027202705)) (lf 12819243183) (lf 9003002018649834406084) (lf 3080310)) (node (node (lf 88520954929289) (lf 131956428636256) (lf 88520954929289) (lf 88520954929289)) (lf 12148056213) (lf 139103053652125) (lf 1157564759124345024)) (node (lf 35736342732825) (lf 69823350956091) (lf 134705543946405) (lf 3391829)) (node (lf 1324114368627277863) (lf 1646665) (lf 9298240007367613317292) (lf 125354526933016)))) (node (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 2751766537) (lf 14027432133) (lf 7584194609)) (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 97318524526761) (lf 123709622509781) (lf 1711436586065690716)) (node (lf 120407060603027) (lf 101717107875993) (lf 122610245099679) (lf 3227927)) (node (lf 123708011454621) (lf 140200551866551) (lf 843877) (lf 3457381))) (node (node (node (lf 110512261111941) (lf 98967589650476) (lf 110512261111941) (lf 110512261111941)) (lf 102815948431523) (lf 132506252353741) (lf 1007667)) (node (node (lf 47832447000599) (lf 1867876) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 14832378013) (lf 12953542837) (lf 123710025212065) (lf 3178801)) (node (lf 15235113123) (lf 175926222913568) (lf 16846266603) (lf 3539321))) (node (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 11879686285) (lf 981902380739747986) (lf 16443547861)) (node (node (lf 963870386419851410) (lf 126458065109076) (lf 963870386419851410) (lf 963870386419851410)) (lf 6863008549520194945170) (lf 123709890977949) (lf 1148555359906676926)) (node (lf 10671579287) (lf 12148121757) (lf 15772459235) (lf 3277119)) (node (lf 125906229469349) (lf 117111478853765) (lf 139104396091621) (lf 3539327))) (node (node (node (lf 12013707411) (lf 117659958689846) (lf 12013707411) (lf 12013707411)) (lf 16040452267) (lf 9003002017000365523092) (lf 8523833403)) (node (node (lf 88520954912905) (lf 131956697071716) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579116744491030) (lf 9298167940976811278492) (lf 3187075)) (node (lf 53330676293661) (lf 69823350956079) (lf 1099004218327990436) (lf 3359063)) (node (lf 100617059377319) (lf 110514274869385) (lf 1648379043718676526) (lf 139648178307096)))) (node (node (node (node (lf 13221601413) (lf 102265856147496) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 15906480325) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 123709622509721) (lf 16980599005)) (node (lf 837756402579759250) (lf 106115288604825) (lf 1144037465621479582) (lf 3408153)) (node (lf 123708011454609) (lf 140200551833759) (lf 843849) (lf 3457393))) (node (node (node (lf 110512261243017) (lf 1409068) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 132505178546321) (lf 2007251)) (node (node (lf 87421443301523) (lf 2080894) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 14967070875) (lf 141304358985919)) (node (lf 1302559) (lf 12550840493) (lf 123709890961617) (lf 3424565)) (node (lf 55528894308389) (lf 17248559295) (lf 15772442795) (lf 3342715))) (node (node (node (lf 3288473609) (lf 117659824472116) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 186923151433748) (lf 974951)) (node (node (lf 1261025489527685140) (lf 123159664394326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328347856932) (lf 139103322218709) (lf 141304358904033)) (node (lf 14966579351) (lf 864793395117523100) (lf 15772442787) (lf 3440961)) (node (lf 125905692565637) (lf 125908377182341) (lf 139104396091565) (lf 98966247473176))) (node (node (node (lf 14161207443) (lf 131953610063926) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715651750) (lf 1540295950055694358) (lf 16980599003)) (node (node (lf 119309428007061) (lf 138553901154406) (lf 119309428007061) (lf 119309428007061)) (lf 105015642841255) (lf 69825498701911) (lf 3449251)) (node (lf 87046200935750735069642768) (lf 69823216705567) (lf 7449927719) (lf 3539287)) (node (lf 127005338427555) (lf 114912455598217) (lf 140203907735783) (lf 100066027552796)))) (node (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 8707854109071898083468) (lf 1153054011731837136)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (lf 132503030833321) (lf 119311307448473) (lf 16980549869)) (node (lf 1286173) (lf 864792845361676440) (lf 53332690051105) (lf 3522845)) (node (lf 11208532131) (lf 9371810785588751483038) (lf 827465) (lf 3539315))) (node (node (node (lf 86321394720901) (lf 123156845821996) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 1080978823225868432) (lf 2056371)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 1810525) (lf 140204578824383)) (node (lf 6375612447) (lf 16980074669) (lf 123709622460577) (lf 3359031)) (node (lf 99517145063587) (lf 12953460897) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 11879456905) (lf 131953475846196) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 119311307530437) (lf 8523800663)) (node (node (lf 88520954929301) (lf 138552827412566) (lf 88520954929301) (lf 88520954929301)) (lf 169328347742228) (lf 139103322218653) (lf 141304224686273)) (node (lf 35736342749213) (lf 1564735) (lf 195720318328868) (lf 3547567)) (node (lf 8412526040113556504708) (lf 127008023060679) (lf 139104127393965) (lf 1245208))) (node (node (node (lf 29139004497941) (lf 1523770) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 119311441649815) (lf 17114816699)) (node (node (lf 7969822190145161576596) (lf 139654889193596) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 1576329145188270110) (lf 3178761)) (node (lf 106113677910169) (lf 140200686117051) (lf 127008828350631) (lf 3342687)) (node (lf 1035923583082487970) (lf 936859236700815496) (lf 131407411994799) (lf 109961632350236))))) (node (node (node (node (node (lf 10872832132) (lf 126454307012636) (lf 10872832132) (lf 10872832132)) (lf 2751782949) (lf 1925325) (lf 1974385)) (node (node (lf 99516071190675) (lf 125356808634426) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 972895731106496662) (lf 1711436586065690716)) (node (lf 155033153011739) (lf 101717107974297) (lf 123710025162911) (lf 3260687)) (node (lf 123705863938201) (lf 140200686117023) (lf 130857387475110) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 131952670539816) (lf 110510650499205) (lf 110510650499205)) (lf 828759099802173576) (lf 123709085556937) (lf 1153054011597390000)) (node (node (lf 7822230220957683957892) (lf 1736788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607913) (lf 1008925627905540248) (lf 69826438225983)) (node (lf 10537361557) (lf 12819325099) (lf 123710025212121) (lf 3309863)) (node (lf 12013854883) (lf 175926223028256) (lf 598057) (lf 3449251))) (node (node (node (lf 148437157003280) (lf 139649520484396) (lf 148437157003280) (lf 148437157003280)) (lf 11611234445) (lf 14698602707) (lf 16980549861)) (node (node (lf 819742003801809042) (lf 117661971955796) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282388627) (lf 1567320846489067548) (lf 1153061709118423230)) (node (lf 10805829783) (lf 12953428125) (lf 9445746397715736690848) (lf 3359035)) (node (lf 95119098552453) (lf 125907840344261) (lf 139104127639781) (lf 3408255))) (node (node (node (lf 7674638256168252833928) (lf 1490998) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 8117540287063797563540) (lf 2056315)) (node (node (lf 101715631349911) (lf 138553498501216) (lf 101715631349911) (lf 101715631349911)) (lf 9002839869819446395028) (lf 9298167940976811344076) (lf 1157564759124213952)) (node (lf 53328528777241) (lf 35738356211759) (lf 1099008066820260036) (lf 3424597)) (node (lf 96218610196643) (lf 180325276262408) (lf 1957999) (lf 126454038577176)))) (node (node (node (node (lf 13221568645) (lf 94569274638376) (lf 13221568645) (lf 13221568645)) (lf 3288670217) (lf 14832771277) (lf 7583965233)) (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 119311441764553) (lf 208915598770268)) (node (lf 120409073885339) (lf 106115288703145) (lf 140202699612319) (lf 3277079)) (node (lf 106113677861009) (lf 140200551866543) (lf 6913040457) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 100067101294636) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498147) (lf 123709085556881) (lf 203417839386674)) (node (node (lf 1252030385236410391) (lf 1884262) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 8855234388183685070992) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 14832345237) (lf 12953542829) (lf 123710025179345) (lf 3260721)) (node (lf 8338730055520019054755) (lf 12953575609) (lf 16040943843) (lf 3187075))) (node (node (node (lf 11678236816) (lf 1474612) (lf 11678236816) (lf 11678236816)) (lf 15906250925) (lf 1744981) (lf 16443547829)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 139103053766869) (lf 141304359002353)) (node (lf 12819095707) (lf 16980025517) (lf 15369789603) (lf 3350935)) (node (lf 125905424130181) (lf 125907571875973) (lf 132507057823949) (lf 85772107743256))) (node (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 12819226791) (lf 9003002018649834291348) (lf 1702429936701104186)) (node (node (lf 101715631349909) (lf 138553766936676) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503578662) (lf 9298154428528259072156) (lf 3318163)) (node (lf 35736342700049) (lf 69823350956063) (lf 9003074083391570215076) (lf 3408215)) (node (lf 127005338443943) (lf 119311039013063) (lf 132507192090855) (lf 92369446043676)))) (node (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 101716705222823) (lf 13758931085) (lf 132507192107185)) (node (node (lf 99516071190661) (lf 117660629778496) (lf 99516071190661) (lf 99516071190661)) (lf 132504104607919) (lf 119311441666201) (lf 141304224653533)) (node (lf 981871590655615122) (lf 864792845495992488) (lf 1144037465621446814) (lf 3490073)) (node (lf 7084274890716363292816) (lf 7084410014100092207262) (lf 843817) (lf 3482023))) (node (node (node (lf 756688309946753156) (lf 109962706092076) (lf 756688309946753156) (lf 756688309946753156)) (lf 1053937981860438178) (lf 132506252353681) (lf 2007219)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 14698569883) (lf 141304358887615)) (node (lf 2214846491) (lf 12550840477) (lf 141302345474265) (lf 3473717)) (node (lf 55528894341157) (lf 141300197744817) (lf 9224444023324234498218) (lf 3375485))) (node (node (node (lf 3288604689) (lf 123157382692916) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 22817710100) (lf 974935)) (node (node (lf 1261021641035644936) (lf 125358687682646) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328347856916) (lf 123709890928797) (lf 141304358904001)) (node (lf 14966841503) (lf 1135012671697289372) (lf 1053968771944571042) (lf 3473729)) (node (lf 125906229436549) (lf 954875284611965060) (lf 139104127590605) (lf 100065759117336))) (node (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 188024407908374) (lf 16980598971)) (node (node (lf 119309428072601) (lf 139653412798566) (lf 119309428072601) (lf 119309428072601)) (lf 105015642742935) (lf 53332690001951) (lf 3514795)) (node (lf 88521357631641) (lf 96111964126363120197550110) (lf 1612353545167495206) (lf 3195229)) (node (lf 127005875298467) (lf 119310502109321) (lf 132507192058031) (lf 102265050841116)))) (node (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 6789194545579406164104) (lf 1712209) (lf 1153054011731837104)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 123709622395033) (lf 16980549853)) (node (lf 18143888236565) (lf 1531963) (lf 1585320401457348688) (lf 3178785)) (node (lf 11476967587) (lf 9371810785588483047582) (lf 827433) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 125355869110316) (lf 112710479126669) (lf 112710479126669)) (lf 59926672416811) (lf 1080987069898653840) (lf 1859795)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 12148170915) (lf 68725987057749) (lf 140204578693311)) (node (lf 6375596059) (lf 16980074653) (lf 9445746397716005191888) (lf 3408183)) (node (lf 125905424130211) (lf 17248559281) (lf 68726792429613) (lf 3506557))) (node (node (node (lf 14026940553) (lf 138550545711156) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 121510330785989) (lf 8523800631)) (node (node (lf 84122774184073) (lf 139652339056726) (lf 84122774184073) (lf 84122774184073)) (lf 99517816152213) (lf 139103053717709) (lf 141304224555201)) (node (lf 53328528793629) (lf 35738356244535) (lf 130307497681093) (lf 3490121)) (node (lf 1368103) (lf 14362935495) (lf 9298240007368016167084) (lf 109961363914776))) (node (node (node (lf 46731190542357) (lf 109963645616186) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 122609976631495) (lf 16846250171)) (node (lf 7969822186296669536392) (lf 855785096552431766) (lf 123710025195735) (lf 3227913)) (node (lf 123705863954585) (lf 106115691372719) (lf 131407143297191) (lf 3375457)) (node (lf 1035927981531660455) (lf 972888033719779464) (lf 140203773452463) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p2482636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a57bc44308d9287e2a58a1e95eb0f442054af38c9a073c578c3d50ad92bbe2fa89170b021b0c28283de95db17d4575c625157a0e1c28486ca95d30f1c2054ae792d21512572c6590cc92b8e2e1861c95c3194c3324adf8bde15442c04add89fe111c2414adb8882264c32683cb08ca14a41fc4ad98176013a56bc1b105a92b561b583a495a7110c2324ad1837e15a2567c295009d2b362e08acb8a9a159a560cacb15822022565c5990b4a16442d188050fde201c3fe854b0cca195c32c88010fea0f74562c1f10b092b0656087fd158a1992564c09908d52b1e01583cd07fd2b1632986550cae1964406880710021fd42fa83dd0b02161c2a581f1100a2b0e2cf87ee9583169c2ce85950fde201440386650a96194c32c880d0fea17d40f88582957f24e455f4a338ce228ca55fc3c508c92af61558297009d2aee2e18ab4957310d40274ab7881628ec2324ab58ba6102a559c06104ce013a558c0bf145d2abe15b82d4955b19a43444aab8f4e1ef2554c151096a1452553c177009d1ac604084568d5f1ac431486ae954b19b41904aa38c5618b43564aa18bf20a543124a9f8d16116622c87bd0ecf1e9c3b34a9d8cbe0dc41784a9b856a204a54cc62d0d152a5e283804e952b12f42364a938796159a548c37106452a3e1ee848a951b153c2b44a8b839a0b9a544c3ad150f1d4c379c6f30eca115a542c659145b28b43324a83871e0e440274a819136173444f4a7f8da229f628286c694f7226c2cc889e94f30dc44514a77858a269253ac63b090929ce04a8a7189c61924220846894df246c3324a6d89ea1ab2146c28d009d29ae1c682fa94d318fc2344a678ce619d42054a6589ba061c531c431093e1522530c6570cc9297e1c28387009d2976113819d0451296e1bd82fa94b307a417e4a5783da013a52ac98508ad294e14a822694a30b2c1648006949f06fc1124a4d93fa0eb2525c54b0acd29260e98a478bb215a2522c6550cae20941ee881e94870eb44fe82dc948317342b44a3f838a0a741144a3d872a0bea51dc41508261a8a51cc1f1044928de2fc804e946b19c43514a338bea1b12518c6470d4528be1ee8486945b24fc1d64a2b8cd216fc3444a29800e0224513c44508d528960f48006944719ac3454a218c9a287e1e5856c943b07a416282fc94370ad416c4a1987061b1250bc1ed06fe0bfa50ac7870f7d284e1328a118292013a507c29303da089a38ec6f90e392836149804e941727dc3324a09837e001a503c229044e06740ee4711888611a2377c6ef0e21281620083ff081a0f6a501c5250deb1bd43c14a018c9a18fc2a789ef08d527fe1ee858488b7130422d49cb93961d92419c83305320a7444f483390660a9c42149fd92321d4a4fdc49d011203fa4fcc45713ef24c43d149f5886210024f9c851039a22f24f8c4310a9127be044800693db111403c49eb893e064c08049e9854e187a4f3c3110626205a4f2c313039a08924f1c2a70c4927862e3899a93bf1f0c3bf49dd86e21ab239ec2f101aa1cf43e2871293b7102427649d985f20bf40a980c888bb18fc22e856c93af135c23449d586e221a24e9c4d508d127464aa83ac939f14843acc7590f0b1e1c3c249cd8a421ee44e5c7bb0f0127262208486938f023c00349c58582001a3a2c6f90e89270e3fe89c1898205b429049bf93560b9a3e1c7c50f8526f63d387a49377111400349b98a96160a4dbc3d5136b0b044d9c2bf000d26c60a68071018d26be27a8520935b05941d649ab8386075c00349a9811e028400349a789e61aa24d2c2c7000d268e220848493431f243a0c7a70e81267e23a899d8f921e9c3b8499b8bae102a4ccc14f0975265e26d84cd0815259e33287a10f46259c3d249958df21cea4c9c4410905264606b898f8e6626363dd8714931716e434449898f7a261e37a876708a1261637b8738930702242228468930311a4232808912ff0064003497b8ada25ec2b4497d898a1a2a4bdc41507ad25e60c8804e92ef165c45f49758d121bec3db470b854e05f41e146fd803e0362376c0470e021bb437e80228de3011c378870a92e705f40c7804e92e3130c290496f83660b524b6c1b705a925ae0c4804e8f331e8437dc6fb0f3218ba4b4c181032a013a493c315124d259e37d86f30dea1d1c3dc875506421a2411f83a4924f0e1c153804f005e249a4b2c5d103a615a24b1c5d10ad1258649287bc8def1bdc3b4495f856e0b5a4aec4c912b7134c205495782e2255a4acc955074d255e1d3868b12ab1d4c4a9c7bb0f71254621b8544929f25243d0494d889619123c7c7c50f1d252e3a889498f8a1cf20d1c1a30aad251e3d189458de6250e3b2845492830e9c49fc7a50f4e1d5249ec7370f2e1e3249dc2b505ad1d6e37c875a9273133c49bc4df081524d616c89338e721bdc3b4845492631eec3b2492f89961364205492d8092012c1cb492b89aa1a8a494c40909dd249e1138229033a0802492c6f50e69248e3358688924310dc1548624923f1ee448ec7bb0f45246e3d189198f761cca396c04705161c043d7872c922f19e433d840a922b062c0bd804e922710b42054911837a072c003490f83e2089a486c663121702b423b490990e6164443a490787961192482c90511d6164447649058b321634479490390e2166443a490185060e9247fc1bd000d) (ReplayFast.packedGroup 6 0x12f45e4819302620a941498bd70a4e08f434282cf14be1b2c5ec84db099a2f7430085b10d8d2f8e23b8be1960e1e825efc5bd0d192f763658bdb8bf6102a5ecc3590cfa1b1a5ebc54717a314240274bc9913e2194364c5bd0cb21a3648e868e82631a14167813089e306245db823d0d0a0b3c36a84f1054e1b24346813183260c541e1837d06b204c43c68a0b805e019a346c6c9054e1b5425e8bc917a20df43ec866b0c4e18942dc84190be21a3420587c1099a1d743e7873b0106282a5e8c2a70daa189c20c89170d8d2f2636a84a90c4e189420c8ba18be2102a550c1b70fc92856550804e925319f448b84db06b11b2615386d5086e10c429c842d0a521e343ef891714be1b242fa85950fcd1e3618a8a5f078513c625e8865056a13c43fc873781062e22399c407125113c60c484db099a102c27887370f2e1e34399889b036e16fc2ae47338be21b542e0854d0c3a10c44498aef0b2a2272278c4db099a102c2f88917056a1b544b6889b0b82187429486c283132edc25e844f0d0a13ac5e58a150e6606243ed881709e22194493cb9115c913c62788b91124d13c61548295154e13c2493c30d124e0e4c1ca8ba1009e0244042802f176329740034927861a2f1c44e86550cc913c618682a9052a013c1ca80bb05fe0bec10c8a77012203e20c4c685089e12f45e584eb031213c44938bcb1031249e09781310dae0a9c18a83c3070e0e0c1c2804f124e2ec4017854b171e040c03383ef07bd13c636b87d1054e2f241be838309e12f261e18309066213c63eb87d90cb2247451141898dae13ac0c48179030a1f44153804f09e20e142fc85cf09ce245c25486c88e67285425e8bb717a22f2439987e497931b5c25e8bcb0d0a113c275818517921e943d387bd14461a3c2df8823110e0c54153837d07852f2634286d7097a2f2c11e82cf0e66208c5e48ae510e11e2e3de87a70f1615725e8c89b0e6706dc3994a15897a28545ea889e942b12f45db8a1517aa1fa250ac685089e08f45e884bd17962f6c0d88bd9142a0c2c1c1856b0826139c204867b09521b345ea8827178e18041338271044128565c886650cb22f5a3b2c769142a1a3a2b8c7bb0eca11422b5c5710c6615aa5ecc1b703622f2c5ec88230d1e0c543dc87bb0f462f74572890297bb23b448285a303e222f401a822497b712f43994bd98b7e16f44764bd790ea2f562de8bd393121a3a5e8c4190bc210242734bcf805e013a5e6c1ef0bfe160a5d8c2a5005e03e41148a5d0172073c003473397621ccc16a4bcb976225bc399c7330e6a1eec3d387a30f7a1994314868a89e3013c2fc861e89d713c420284ea97930c541c18b03179207b402780bb02fa0bec1e182c304320d6409780f897930be417f863d017e02ec36384a90a252f1e0f8854b05f20bfc2c28a77017e0f7c57ec02d15f92f163158b8897872ecc16b4bc18cd2194c5dfc91d0d152ef605484849777152c5c74a0b897a282a5dbc4bd01022edc505c2d70c56282c22a4bb98f4619925dbc4bd010224ca5dacbb116260b5c3148bb38e6a2aac3454bb18c56247454c4baf815213cc2424bad8a9615343024bab8b6608da5d4c647039e15a2116c22d035d2e9e31981ef0bee160a5d2c2a9174700cc1134ba1872a0e4c02782a9030600bc07c8b9f85ee089a562c63315892e7633486ac973709541774b998202040c03480cc972f07c45cac035044d2e4e05484768dff1e7c37f4b9193ee11425c7c5f50b011dc62a986448deb1bd43b84b8d8ba61a8a50bc309142d2e2e2438489088e14525c4c93305ad2e1e33287a30f761d940418454970b19ac5c1c4c30d152e0603e8b7496ff0a7c5bec94b074d2dee0408b7496f316a43124b7783be0c025bac0db131e0b5a5b9c4e308d12dc617d821b06012dbe220848f08d12db626784ba94230bf417d826f142124763dc891d0cc92dae4a0866496d30d741804b678ca20b9c321846a9407280c3d2446f8102036a233c4670c6a11ba5b2c091010a001a5b1c03507fd2d8625f845496bf0f7456e85810aa2102a5aec2b505a92d6e0f489d8853f02b433182f0851f0a7c147804e8e33059c29246f98df21c625acc703008d2d5e15b81b505a70b4c4c780da96ab10343134b5382ae14625a8c63b0c622d4207ac63b0c62119407a846c96a315242068464969f19c445a411b82a2046a5a6c423008e1d843d787009697098411c4b4983e20be25a3c4210a492d1606182fc9687196443c4b4182ca0e9a4c6c98d0ec92cfe05f8486967b020c22d4b3b817e0bea59cc35d05f12cde0b3802101b52cd632a88f6966702fc18682fa96630f842454b1396261992597c2a70c4d0396072821e965b02dc0034abf94ce19cc31d8631157d2cae1e4801108392ca60f482f8964f0f442b747178f0e1c5a592c6470c72153449786a296470f3c2b64b21856e25ba568c54b15a12c7e57981cf163b08942b4856d082a003c1eb4b1b839e28224bcc17f12f12c6605f82fd01fa04040058a76962f02fc17e4b158a9627fa588c2830b7a2c42589c91b05ad2c46335835f0d1225541d24b0f8a122af2586c17113a21a22585cac112360b5257bc4cf15ed2c2604082dc960f1f143b64b0580d612bc08b4b03831e0a9418a83c29603011c1bc8aff8e0e1e443a64afd839e089257dc14b00c2013a57cc1d50382)) (q (ReplayFast.packedGroup 6 0x30943324c3589e61b32343c4bf0d0d30ce48e86888e971d743a54c318df61cc23e2c7310e8f1f143a342178602085c18e4a1380c2284a617c54f035d30b631c8582985719a43298687923a1a1a614c0c305f51da639c87870ed21ac2613c917081614043634c2593ee2d823c8c5050e7710c4249853e85470a8c148804e816b02d42258078845f08bc0d7439b8bb617242054399873601341cc472f893e10c42a047218f861e8238dc72f0f221c82097c12f0e7620d2381c40f17b1041e02387030f661c6c083473b981a1cec4484c23818a0bea610c63d0d8d307e38a80d4983b12b425486c69837258416e473b897a0cbc39d8c010fed306631e82f8982f168c43f4c158bf2188a609c0bf09112aae01a81028e6b2aac39a4c118b32226a607c1f7000d30361a38890981702044a14c09836a23b24a1c9430f761e8c332862b1269301e2e8856a980b069c3224c0381022ed2600c08317691c7e02387010f5e1c7a5ffc5fb0d891ee60418bc28e77288c3dc87c10f761d743d1873b15822ff6041895e97f719a434547238f661c8a5fcc3dd09112fde00f80fa95ff2bfc02347078f221c1a5a1c65316851e9e0da883e8f4b19943d287a70f7a288c43e4bf58832139a555caab14452fce32b865910d92fc6442888f09ea220a5f7ca510c89265e4cb87f697db17d431244ef823a13ba5f5c4550bfa1d8a5f4cbcd0ec529d6282849314ea1b1a5f3c3dd0905253e4a78664976f02e42424b3581021152275c4bd08a104be5db812f166a224425e8bc109d52c66007856c90f312f45e047e989ea1fa2275c4eb097a1fb4462892710f2169c185882b054e2f9c4878b1897cf00bc0148a7702622c3a58cc59511ed2c3e17d82f90176295a54bcb910cc91db639885fd8f8a1db423944eb8d0a113c2758be70cc913ae32986570cb2269c3f688df10f213ac24b8b0f07ba02fc2fe830b1632122401881f9152d2f9e25e87a50f5a1e9c3ae87bd0e762a6434586690fda25bc4158315006a0a9c56b822897cb02dc07c4bdd89ea11ca5d9c66917652f66312862717af10642d4840a89d706140c984ea97ab005c0534bcd8f8a1db423b4b35825e12f459a8bc111f52f262c885a3117d2f1e53b82fc96bf0d742f386aa966b12f45ea4b0f892e0f742d884e7160b12ac2548482934f194c59a47e9815211d22fec49f07ba2b742d8840116be102c29484330bfa2f9424445b18826103c1fc44f187ba152c2c084890313179c4d3413187020dfc027412f976e12f40c48131025e13c42d88aef0cb21fa45ef88268fd30ad432c86d912de1cc43e2876d0b4a1fa40c985a71182127c582840f0866245c52f82b512de1cc43e2876d0cb2127c58285290d8d2c162a384f30a0a11cc46d4aef9026169443a45b1831213c40988bb70b612bae0db81b310452a6e36c854b15da10b45774a2585ba0b5c0d98a9a8f1b265c3f745b1944a1e342fa85b112ef25dc2d38595104916c62f881930db216c2512c6d90fa2169c2cb87df0fce10c457645b18862127c2d885470c4e12a4506c419081525de4bb881a8f1b1b643c684370a52297c365478d8db22baa2d8c1930db2127c587854689e304c40c488170b62169444f86d50b3e169c2cb889b1126227421885f50f1a1b0c20c85c1056312a4205412f82620624158812f102e13c4494c6d50e67169444f44f182620624158812f102e12f4399838d10f619ac278478d8b2e18742fa889c8e67062409882b1025e16c440b84bd0d8e1b1428288970cae2f642fa8597113916c60988817097a199c33e84f110f504be11e844f0d0a0b3c097823d0d0a0b3c494412f87060c2c36c819307861b1c36285290a4e14241338bd700ba040c080812f00d20d643998b05014e0b0c1958003046d0ac60988189176e12f43ed87d10db20e0c15886c70cce19f43ec84f197662c82158c6d9047a12f434282cf0a0a1f8c32b8bdf0fd224a436285f50b2e1f9a098c189176e08f434282cf026213c415887db07060c242d889290d8d16c629685090786106e1528a0c85630c34158819307062c0c1e182a70526106c294852717ad106e36586c70c7a16c417c81f10c010ac618682b10cae195444b889d092a141405f81f1090a190c17e42b1861a08f4158841b0a5a06445e3441b944a0c3425e878d0a6a149c5e382a91416106c48b86c70d8617c420584cd0086004400980f905ee087a5e3c9eb0d961b1c2fc863d009e02ec17d4a25861a00bc0148a7713d60bec17c80b7144927ae1c98395009d1e36081810100f602a405f80bb112e11543b187c50eda11d42798547086e10b4027891707261b1a158c30d047a227c2cc85910b46226c44e88930a9607c45e38035093e2f342c1822712f21b0415886c98866151a278c6d50db21f6c278889e8a7302fc08044f1861a16642c8889b113a152c0f88bc70d6e160a098c189097a13c409886d9179104c62788189176e12f40988bdd097a2f2429485350a7208f434282cf0f1a08f425e8685059e1b2432b89eb17b32f7c44f49eb862a27ac5ccc049005e2e624f5c315081e10f452f803513d6040a364c8db0d9221b24f5c12f17b11e3629a8539062a1e340178b0302060df409783588f1b0c5420785390f1a10f4149803513d62f9605e804e826313c45db84bd02622f763f486c90fad04c62788189047a) (ReplayFast.packedGroup 6 0xab268ec8e9118a237c21884930a91340e32c86570ca623ac62c88f111ae347443844f99136340c27c8ae09a7b19ac69dc4bf13121a2a372c6e50daa1a9468188991a6e13e45304d3987ba2e3a69bc6d51a6b235445d88e31a470f745dd46e58d0a1bac372889f11da230447984f90cca195c32c8d2311b621d40fc850509260f742a084890866345a699c8bd11d63164698c4311a5f17d430e4d2d8a962592695c7210d5904de1b18137074d34a626187fe9a4f0d0c3fd4d258cd625f209bc1370645348e46088db162a23ca690c5f10cf21b0a68fc835069a1fea68ec5f519d1346e25f88aa99f3141467c427b84f60db41d24d198aa607dc2c14d17818a013a68ac7ad132a344e61d884e9a230d945ce4d0f8dc222aa686c3710d55342e44884f98f46254c49887ad0eb619ac659868b097e115c45588b10daa22d43298365074e03443d08b0708ee13e2684c847069a2032683c809069a210a682c803069a20f2681c8ed11c21b544784d0187060bea67fc54b0ad133f603d8456946328c440c4cfb870629f249fc93f074933e6249854299ef0a0c4074cf5888e1912679c2b906e20bbc14f81df162a2372678c657195d33be280840a99db14142a24ceb8a9e15ba674c50512a227ac3654ce799a6339649f8ae099c7193c4774ce184fe2112518c8b31462229a656c287074928c63ee8cad1462338431c86310ce619d420586930b3e169c4438c9d10fd33862d2888b199633662cf88869997191c2e686a29463332c5184a8193362a02665c6530cca1eb43ad8cb5010201fc6658cd90fe5337e216854495032ad44764a318b4a2d3c540808100fe167c670885919be28c2670c64b0d460d4466d4a818b4a2a042cf85a70b2e3384319864710b223b447888bd11d60adc5898b8f0cae0f7446b4ce18b3e2a045a786a319be1da461d4cdf90ba173442c4cb98baa32e266ec65708e9324e218854495032d3c32586a3068a0d3c1a8859f19b62a042cf816519262a2241fc8430b9a20fa649c27704fe324c41f4cdb901217344024cd986960d4c4268cd31059335e1a887fa99ab02a417d4ccf8cb22122656ccad10f92dde1ae8b76995b32b43ee4cc5856e0c8a65ec16d074d32b66568cbd00fe331466786530cca1eb43ad8ccb997e332c669c36518c51b7e36f88aa999f0d4440186d11019331603f8cc5199e332a668c6fb0572219a667c6530cca1eb43ad8365199b05c41d34cc98baa20d2662ccc51991332e1a283510ff133264488cc78da622d2662c07f02e233141d68755137a0d445604cc584fe32fa65eccb5197a1694661ccc111f61b6c4744cc18da21b3c4724cbf869e0d443f84cbd88ae1dac3ad86f90b4a32c40b880db1977083c1d64cb98bb223b265ac653195f27e43324cad995a32bc65a88610d9e32de2d2885c996b29544af4cb384f60d841d24a4d841e2932658ccb111461b3c44f4cb18da61b7447d47998f321992657c081109d32b642786530cca1e84655c66d056e1bea654c13b027a1ab22f5c66d06e617ac3554ca78bb220d2652c5e70b05328e1b286ac8bd30d942f44ca18a9e001a64fc0a901a932761e385669937041427984ba993327f416a4c9786ca2d0264ac7f1190220f23d3c1b30f4d324e42185cd0c4e1a8c31c86730cea159c648c40d08152936526895e930b26146404a438366290a647c66d06ca29b2646c0a901ad322e17c82fd02a6322603480c8990f05c40b28802990b24c46404c8380d2001a640c07f08b531fe03a864498fb09bc0fe4c7b8cda29b22f4c66d0bd131e6536886c98ef16042c282710c0531d61ee854b162a1604138860303f616a40ce856898e71aa44cec99d08e531c6133860094db197453645e98cb617a43554c6f829e055c25d4c6d956a210a2eec6730cea266a2e5c5dd0b96102a635c08105ad31a624284470815319e1ee858118cb18fc2414c6384fe0e92630c7430ee611da62fc049055d317632f82ee98b717ec2c04c5991c2167c4104c5793462fca62ac6310c7611a2629c22301e20882628c4370daa1522627c4370daa189a10dc0fb043603f227cc7a10f5a1f0c3ad8b9d074e0e9409e84f900ae1bc43be4a698c6629a261fc29b05191cfe48c873e97571a0425d4b6d8c9a15343224907806210d403347bb8c9a241a3dac419082a11b23d9cc0f134d1ec601280668f5f19342b7479f8c6218ec235479d8c6e190c236479b8fde06d44024797856a0bc23c3c2b505dd1dee3318c3e8e9f19d45b647298e9e1ca2023c77b008d1c963cf87248e1b1e7c38647778f661e6a3aec7b30eed1c063d787008e571d7439547098f761c223b9c7870ee51d7e3c3875e8f2b1e5c3ca466f8f6a19ba3cdc7b10cdd18be3ce862e8e131e6c31740478e12011a380c701008d1c163828046961f0c345874aed8db22bb256dc49315b52d462698b508e170c543854b6d88862db2563c49d158d2a7615c8a9c941f0c2450749e5806a27924b2c64f12c9287e3268a1e95ef192457b426d84da2eaa626c3830dae0f0a625c669153d3126444859510fd311e36c8c458a0a150a606cc0d188713146004c0d981a1fea620c3dd0b0130fe0568474987b020c54f4b6387ba2d8a383c707008d1ee626287b895ff179c366437795fe0dda61dc08112bd1d263a487bb0f8d30e62cf85a511d930de25f8a96984b))) (q (q (ReplayFast.packedGroup 6 0x39160f882fc9c8716f45564e1b80e2386a720c2f9044e00cc0984da783e2160c17c82fd02a6369a71fc02d1c7b073c1144e3b882210fa6d2c16d0982369271cc5e70c211d9603f84c50eca115271bc4c5153d38d626083510fe938ce20a83da9c63225c141883a9083227414188409c5f0f741ff4e2d938e11a2715c41f0a3d38a61c285f90d8936966d285209c4f0b1c0988e23009d38962d486049c47030417d47d385061f4a710c28310e9387e01a82289c3b00cc1144e1b829a03224e9c48d13a538662808e178cf61b1a6c6cd8d000d385616281f705f9384e01d81009c2303f400581009c1f12fc345400f801e0f6a706c4c508a9382e110805d04493826041807d0fc1381e3348e0589862732701c66917052d161638b449c030fc41ef4dff897a2e224e5c9cb0a3d37f63298ae106d634aa6fdc3dd0b0d37e6340840a9bef09ac13781ae9beb19ec67a406b889601ac25d49f1893227c26f9c3151be30a941498131009e37be05d82fe9bdb02dc4fd4deb817e12444e44de9898601f45da4de7836e16fc16a8de58c5a1a2248fc91f1559378e2ff83850d8937862608b8694730c3451c4ddf8ea61d5448c89bd05ae18ac3324ddd87ba34ca6edc099000d376618680bb0201375e186890e9bab040c0a380fe9ba70c340f88227020603fc0a38ace925719244954dd18052001a5b4c3a701522da26e7c1f1061a0be2519c6cf1465373601a84008bab17541aa4dcb8a96372632385669b8f17bc2a88c409b8b0a9c187822092d717bc2a8858282f305e44b54dc38a962c546748c4095732fb46df8ab89a7b0f7469e4dc18a0a1b543614a938c9a2a4a6dfc5f50d86055c36245fd8bfa1e825e8c6230d9610dc5e84dbd853a187a6ddc171075936e641885bf110d36b616b8dad0d1536de2828483091218ec22480c702a61b1a6dac171097e14826d9c6ad13be14824ebc09f13ad081615a875b132a1d1410283a49b630254233420585de081416a4daf82aa03326d6c07b097a11a2610c147029630822bbc1df0aed295667f81b114aa0b726d5c46708d20f344dd49cd939a1a2a6d4c00b002e08924b8c16712e1369e35b8273073936964a287809b4711043dd46f58dea11ca6d0c63f167d367e054815b0201308661082fa9b3b0b140fb83009b37153c2b685690bae0f5a6ccc487090605546cbc069018d0fb61f680fa9b2b104c1ed4d93812e001a5c5c489090e2e2c32181571845361617c82fd06ba02a44cf86ae8eaf36142b343ab87561d5c30849cb939611426c8c44108c9363e2a886449b1b0264235800f01fd362e26784689b130f345644d878c4e187413386049b0b006c1eb4d83829614626c0c16508aa263406a4d7f87aa005c2b54d7d857e0c145ad4d7b82ce03526bcc4130ad526de17389b716cd35de2a585849aeb190c2344d73893a11aa6b8c32b0662045a6b7c3691adb058c1d34d6b820203fc0c180a696f705c45bd47578f2a1d5a6b4c26f04e21b126b3c4290839359613481a5046d2b3e1548ace9ac719b44464d61856a0dac1784a5b8586296a6afc7170f0a03545d785209abb051c0634d5b8862100a6acc4691aaf00641ec4d5589a610b42a44d5380e603320d3c1a703f5354626485010a85353e3cf841318a9353603e82d69a9718b43554d41861604c417c82fb03f22b6269fc2bb060e0bf269ec0bf139134e609883c28e8702b417987430ee611d269bc64d079634742b64d338a0a264a68ec6330c7e11aa4e8c9d10d1d34561a187f69a1716ec0da8d038d12258416a4ced8cba17f2674c27103f5339e0618449145d26b614389ac99271b646764957897e255a0c4c18910f92bb62e78ae98b82102a372c44b058219120c4ca310312229c3ee866b0b4a165c2d3859f1162324c45686e519d2194c32b8ae91a6a339c36b843119f22bb446c46e58b3e165c2d285a711621b94649c66b1806350c42c885110b6152c6494ce98cca1e843d687a30f8626544a98c3b0d12214442d88570b7210c4370861d0a8a2bb42f384f30d522182673ca9b12ed324e329865710c234e442a4c03897e300a372c8ad0dca345433246e58ca61b94574cae911d11b9632b8d371a6a351467385d11a0617d430e843119d222e227cc6350acd062645387dd146219ac2d285970b4e167c69e8189068611645608803101220143fe88070f421e8c37084310f86254c6498aed0d1213cc574880d0b721aa42f3861c88b301fc26284591a49062651885a70b2e169469e866b116213e43728d331a16347433287a312a606243444d0b91621a143738ae91a161992574c6530cae269c46288df0a9610c424983dd0b022b741fc85ef15d134ce1a689650a9623dc4038cef898a2f02372c66b0b4a165c2d3859f0dca33bc67386650f46254c6a0868899cf195c6a28d3519ce340e4bb8cf911b1339e2fa8d3f0b9e17046748ce7117133be0e98965180e152c2a6897711c60f1c673ccef192513e62cf85a70b2e16944588d3d0cd6226c27c8d030cca1e8c4a98d250d1220142dc834d1a66339a6a4c7210cc9351e25f8bc09a3b194c32b8d1c9a8b19645f988731a4621a26a1c4bf177d06262dc866b0b4e1e843e18d4119ce224c45188990862324c32981890c39339e41a8ce7116935062dc85970b4e167c69988ab115e34fe2a585f50b06187430f843704c6) (ReplayFast.packedGroup 6 0xc9440c4d5f8b4e22fa192c3251abe25da192cf4b1abe0c947afc5a70b3e22f27aec5a711250c962a586570c9219c41678f57088219147ad86cf0b9a28cc2fa8ccb0ad20c9430f84e304960d527adc5a70b4a23027abc5a711713d563678cca9abf3d2c6af86550cae2914412881f0882123c241850b1eaa208c2cc8c5b104e102c36785f51ea3174c214861c9abf3d4432a8f57113a238c6af8f598b3e23aa6afc171091e1104324862b07963c6c23584bd00f6357c39c82d69eaf19647a58f51091e11041ee8a2f1326142c7aa859f187221c451985f505ee161a7aac3dd08823c6c26f8c5b08153d4632a865711b23d447a9c59f11ad3d461e58cb91e9f169446d4f4d878a102a7a5c653116933d66e386471972152c63683cf081629dc67a4f4993d61b1c3628511146d3d1e41488c30b4223ba7a2c65311fa234c7a1c081097e2f125c0c62b170136b66d680a90e2a01ec06a4f4180ee12ea79fc19d03f53cf61418dba9e7709dc20f86269e7317d42c14f3786ba29f279ac679081536b6314862b1232254c6d64f3380422dd23d3caeb0f4e203a798c90d09f9258e0e4854b12c52e0e3148b829e5f135c796c4411e353cae221840a9e53152c2e88a929e4f00b41e48e2e8ee319f416487708857204c43a859b10e1009e01383c90856100a792c76918d53c8e58d82209e430f241fc4f1f88ca00642344f1d88360edc06282fe9aaf11942348a3b1aad2cde2a58b1b15fa39ba259c4b30c89263e4c78b3697672ecc16a4bab8aa219fc5d54f1b891e1eea78cc8b90b42235a78bc8ed0b42230278ac3cf1b953c4e1e780069e2310c41fc4f0f88d23c3600c8a76907f20fc42285d111f132663158c9907593c2e314862b1a153c261e584669e0f235c2ec883a931f263c16c4e5591a239544054f0586ca0e9a781c0a91e030b0c17e4eff8f4624c43584efd85063bee1af83a496670b0c5994ef982e60a241d6460d8c1a0e9277bc5bd0d113bd627a84749de712f45fd4ef18386075c4dd4eef834a07ea772c4bd1dc92e060b38b809ddb073474a4eeb85760c1c1734ee9816e0bf2773c1b305b93b960ad85449dc709fc6dd4ee182e61bc276fc4c317813ad615c8eb49dbb26f43324ad584fe2b524dbc09b136d3b6e0b28a2c98bb0ad41b58c5c9b8b07346e2439f8d4a0e7a56acad512aa2ab273cce7911d53b667308e6d009d3b5e42c859f10213b560a080d49da727f449d4ed18f42252417642f391d606d442d42ed85e618ac1764ecf9262115c4534ecd825e2252073c1f7000a367417c80e701913b2e0fb8d9d01c20be2764c81d025e2042763c81d0b3e232a762c98f01a93b0e02e8036975f2ebc3564ec18a8a22aa116c1eb045930264138c0910b93afe42e828710212c9e0e085db164d3af63348a6c9d770ad414f4c7998f221ba75cc3cd013a11aa75bc6290d113ad61b88c5c9d6724644a98a9905ad276e20389da87830f040c44eb187aa1e72757c6250822187a12fc6ad04be1aa2756c5c10ad13aae1658006976f11245db470f86d6219a059c7070e1e02ca754ce6105f206bc135839c9bc7161c2c086390aa628646f181fa9d4f1e845838bdc9d4b0c2c17d4ea38a0a12542a1471f8e3e05d2116c2c90aa606ec1164d618cbe35826b4cd69060132960ef8ca4975708c42e285ef0b6d1cde2608736821f043c5d544f98c7e13e2750c64d1a3a159a74fca930796127468e4e9d969e3a6e32484cf0d453a6618a802f01f1360603f8d80990718cc6414d7d8c8e35f258fc655163d3a5e32b8a9693a711044e94d85897e19a434587b70bcb2c1c71d45df8bbe101c2f2465d8cba3612679c65f19e52f4636a8bd09c7719745ee47438cc61d0a639c65d18e538b60e78e3a93ff0c244ff4c838c7e320a6cdc6511c5935f60018d9a9a8b00146be49b78c9a26da58fcd4516852bf657e8b1e9563125c5584e4b8c9a392a739c3091ce530861ca8c209a9b0adc6a64acb8c9a2b2a127c617049d274e32489d29c531b5c7144e958c8e2902749c54b193931b62e78c9c8b97172c63647b38f662d0a65cc5cd1b9520fe65c883e98b7154462d4df98cfe37e21b0c3a5075a0d840b987049d23127c6ad4e8f834a07f2746c29f0e8a18ba6c0c4c51b013a2e25485189d13025c743c1cb05cd3a166ea80cc9d07016c01d4e8180be00da73fc3cb08d52df65be87869cfb16e43474e7b81fa11ac07f805b079600ea73cc593117939de206843c9ae30cac0a68d709c770f3c7238e3b0ad539d60f88d769c830a9470e49ff83e20f744ff8585054a0a4c73a49ff83e227fc32081f11c812b2e1e58aca9ceb19047384e73941e07b41498e73001a0882739c04b0072283a738c1311846013a737ce0b00720892736c2c303da0e2417c4c8388ca11a400c8c829cd70a94012c0250451093e12785a90bc139a6001800b1b520064114856d04c6152c1004e678aa607ac2c14b5b800a2d6a732c3d908d9398e22480c30915398617e815305f1397e498845a9cbb11343224e5b858e032272cc4cd0975395e22289110c860b9a725caf307aa392c2a68e5589c213442054e5388d611a420983d89ca30d74594408b8582022c1734e4f83da0e4c17c4e4d844200341134b5b858a2d6a14dc29b004a071e0e3822896530b145944e4b95e60274724c63f08d9391e01683cf07f9)) (q (ReplayFast.packedGroup 6 0x23d446e840b02f23262464c20b119219541a588f49193069c32c820b069621dc6048f6a834f082c329834b11f9023632c86570caa082c0678f4b034e18c4338867d0cf219ec04688c9118e233443588d1081637a43ff85a71d8e22dc0bccb151d2607e45fa8179031102367a581a70ce21954315808d126e26445da879b1bd231623cdc79b16152ed632a8f4b034e19c4046893713223a0249bc93711e926467a581a70cf219ec57a808d0ce22ed44c84b818b4e22ea4c8c65711ce23744058b81003e0084461848f1c5d023632a808d1eb202347a58f6d1ebd02367a581a70cf619e431c8655011a16944bb8a93132223ca046cf4b034e19e433d867d0ce218ec31886390cb2195c105808d176b3d8433c867b15ea18c431c8bb4952b1e8c4a987ad132a18ec318895f144601ec54a4bb59eb6159c4c8c5cf0815023657a811d019e21dc46e888d081639541c18bb508da230c03d809d011a00840038b271b3a211405489911641069e7a586590caa082c0d388cd10d630247b8c5a5119d3dbe1ee854b088e1124003840b079e3a4c208856d001a0ff249bc8e31bd2201a0d3c1a70caa3d647a586590b4a219c1058c0911610c9632b8bf31812236a169cc091eb5069e1698f4b0cb2195c32a820b0b4a069c43988d911e625dc1c186d70d8e142c2208f1b064a3d220d3c64d0cae19541058f611b4611040d38f5a85a73d2c49b82d31d01302636b85f514310b4e32c865504160b4c471886f16af0e0c519898f8b4a2392169c20b0696196432a82cf0c563dbc2d2898f117e0bcc403802100fa059c169498f84161b4c7b8807d02ce263c2fa8a3314320df4438886910c600845ab498f80fa0b3c31588c11812263a7b8c8090fea0e0c5194f6f8caa3d647b6c20b1a6229ac61c4d318cae3d4a49bcf4b0cae1954105864d1a6224dc47a88dd0882069c7b5c5a511f124de32c86570caa082c7b689371ed53db63698f1911c62354437838314321b1c2fd850b08153dae32686570caa16946d184411eda22fc7b588069edb082c0d388c110123dae0108b809e33193426f8ec38bae28d249bc6d30cb2195c32a86530b4a378c43988f31432173466585f11d3a24da6f1c3cb0a9632e454988db13c211042678f1a9bbb2bdc2054d318cae1954067834b11ea23745da8c9897db16e467f4be78a9e19120d3ce290dae152c2fa86450b0628640d34a6b8dae0f742fa8de2864b0aac21a8bd8841718ac10583251e4a2072522c5f51b810c961928f4b0cae082c40f85050cb2204c32a8825091a291441386d517cd291610583251e96195c40f8505091a264c52287338b46206a013c40b009e009c003420b864a3d2c10587331eb924a61618a6a8e672fb444a8733114204bc32b88970a0a19644328655113a0f7424984830c7624a429f86c7086627aa399c657112e141432a889d0ce21b4436185f50e652fb632b88970a0a195444e848d13260f747ae4be78bea370436586790cf627ac205842f09a614fa4e9c6d113a5082e3158f250415293646c8d3111b527c62498be684170c947a580cf0b4a27c41058a4d17da3d7c65d85050daa1964220848d132612141f085f50a961b2c2c185a705ee21a25f6c6571ead29362d388c08417195c32a86290c56293436a843117da1414249853f0a8e12f40ad868b0f821d6c4ca820b07592fb632a8657149a1b541678f6b1ea5293646d88cf1bba23ca4f8c5a50cb2195c32a83251e96033c1678f69149a27c464c8655019e0b3c3388bed0cae3c624f8cf690cae19544f888d111ea23746eec4991bb927c632a867113e22fb628286c31d86274e32489d293e3195c32a88c717e6236446d849909aa28cc21889f107262fb457d853e949b3da45268da30a0a3db4468887711ea23e4220848d0a9617d424286cb05ee160a7b6c5050ce2191c36189d31d8723342fa88ce93a71414220848d09aa274c2428f1f0a8601a409580a29b470f7c46c8bbb11b529367b48f6b092629347618da311f1293652688cc9b47124c26a8da29ed7231c46d84991d853da636886d511f13b0e32683cb0862100c1fc8ec307c611042828f2f08d61214005806901453b0e50f8bed001a3b0a192cf4b0caa195c1928b7b9042167c47085a70b4a34d44724325864a2dec7b2889496f70c945bd881d1ecb18ac7924b7b864a3d2c3158f6516f63b1a7b2c6570caa18ac2d28b7b119a293465dc5a7116d2dee0b8808116f6377c65d4a4d918e348c4674325903229341928dad8b3e226a192ca4d064a31646d68eb98b4e22926d6c655115e3d2c32b8dad0c6622a41ee8b8f971e30e26d6c1710cae3a047b284bd115211042478a2f1b5a11a2740c59f11dd357e1e68466949b0c944558f4b149a22425dac4410c9a0f2c24783dd07fe0fe475c8e80949b19540b88bb51abe05c45da86570a963d5c52684bd19323d96314862b0d161f043ad89951b76082e10582d4949b11040b8864d0cb2169c4618de91eca19146fa867d0cf221fc526807b1ecf2bd42364a4d8c5629345ba4f658c9a21a43fe82c5058e001c1ea809d08d932662d388c2976b193432b86550796326447a88d90882123c78d846b097a01ec5da4c998ab2152c50f8a9303623d8464c828704fe20fa7b1c3cd013a119a5e1c46b097a01ec5e14f618c5218ac2a58a1f152606c42dc8d02864b) (q (ReplayFast.packedGroup 6 0x18ac5a886530cae237c105802109aa1924246844102f23c7c4c78553000e339c0d38d5696a33c9446941a78a36330c2cc85a311e2069c462420b9eca229c10583258caa22ba169c6550cae2362105c659064a0b4c7a588670042033c0f8838315b60c245a282f9041618f46048768961716744344ae783e2393453b432585a63d2c010865717e607c41c1830905f218dc31e8643131e0c944c8c59911ad0b4e4488655115e19644338f4b05a617d4010842703e22b6c2c1854b0f3f22b423ec59d11490b4e32c8867084e3d2c0108adb05a619343b442d380423d2c2138adb05a6264447242d380422b6c0b88769004207c4220854b1aee263c2c1863d0cf219ec35e82d315ea0c0403d847d0f3d2b6e0f88441091e339c1ee84830b0a316c2858553000e3c9c2054ab988d20fac2364a9b9ec20f7c6bb498f8a962bcc4c7493d8b3a23aa2aec93d0ab929ae2ce88c294333abc20549f78bea195c5f988dd03e219c43678a330b0e36fc1c983df159e2ae24c8c5a31175263e53b8644930b168c434493786a6210a3d9c7070ef213f23b4c76911da167446047698b46166445e45a1889e24e472a442f9e9a0fe2215c5a3117110462a583cb15262bdc4f042d995ea15b2169c62b05ae1ce449287170eaa2da406a420b8c9a2cda046c4490c890086010881880ef353443e402184160e84046807705b23d2c36c80210caa196409782d307062fcc439886b0a0a13244ad86790bf61b0a169c3a1025e195436c86290c563864213850514fa1b2c33c895b119623342fa8d0b119d0086105808d1e961b6416c802107060e1432c8bf30a0a25a452f895108550086105808d1e961b6416c8077019e18a43158655082234c42828a7d0d9619f421780210102233468585a08043033c105808d00ee0b647a5865508221b6469885050d9629f433e842f0c76166c2d088cd05a600822d0c08d04163d2c36c82d91a62141436585ff0bea3c5c4b48cf8885f24dc47544118db23864213850514fa1b2c33c84110815109e32b88a8882318ec28286d9091a1ecc21385ff12d10b6603b808d04160e8416c86d90cb2168433c867b08221afc1c18387070a2fcc205804f12d21ecc217886b025e1512208c2d90b4219ec33c865500ee023410583a10ed21044097895b119a1b6428286cb0bea3dc2208c20b011a0b6436c87690a0a1b2c2d0867b0cf219f431d86310caa01dc06788c9082202041698021126f17fc4c240218a0a1b644038889031a257c67c873907c222fc38b80208823232436c85050d96233420585ff08222b9a464c48d15ea36423b4c2d90b4219ec33c865700ee023410583a108161da409789368ed301dc32b82d90b4219f433d86790caa18ec318820b011a033c3b488c701020b4c400818d03111da646c8af508ca126454d8f5a8b431964105808d05b21b6403b83a1019e1684097876914fa0e0c46447698cae1da449bc4d3118d1686105808d05b2033c2d0844f126e0df41c2898592d2062249bc20b011a0b6432b86550db229f446c85a50649168632c80cf0b420e0c5f988c990d6110440145a18cae195436c8a7d0d8e1b1446c8769118e14242ff85a109323d5a2d0c9690b4100860108c8d0915109e241853f084e0f82401c48d0a0a121436c8a7d07060e1c1c280c712d201cc6238d5116da256a2d0c4d30a9210bc02742d9811a194c16c8653134e195c46f820d07ba2b6a169c62b05a50b667b288d280ef0234105807705b21b6432a86570cb2168443b88f511ba0e0c2828a7d0c7627c47a347b3891a2d422d0c6590db219c4698850514fa0e0c1c3838510e216844b4804f10d210cc237c4930a8d0bce1ee8db685b3082c04680770ca6167c4784077819e0b3c31586550cae196416c86d905e6020403b86310ce219e433d887711ea237420583830a0a1b2c2ff8969082237fc64944118822103452540778db2196432b846f0db2196432a864706961b4c3b4850514fa1b0c1c1838706fa21cc2a585fb0816132c2238df5097601dc08a47698db2195c32a8bf311b20e0c50c8e1917b51b4e32384d91d850bce32b82f30c6218ec33886790cf6234446e840b15ea1234269846485e71b6432c865705e611be43b8cfb11b90bce36c865905e6274c53e838310d50bce36c8657118e2fcc78c892b0706171c61342d98ca623f40d3820d8b4e23120d3cb4f134e152c32b88df1686124c67a8b1507ba339c63b87b30b8e3c520bcc4d5088212343228f0f1b210236315808d010205e40d3820d10060b4e2628b88841b02046f48b6113ee2b020d3c6590caa082c0d3820d11c621bc5ab88e6841b19540468179041a0b4c16c8f5e85a70204167862b05e60b4c40342d9841a3db40d342d3930a0b62106c1a7011a020432c86570caa082c10688e311aa21bc47383830da619c43238a190d8e17ec285840b0bae28d425e8bc4841b05e404680810c563bfc560816719021dac4ca86f908de083416c41a782f2023404086530c5623a440684c1171105e6105808d02f2069c04088c905a619f460188850ed2257a169c1a70cb219542d388bf05a621a2464c20b011a05e40d386570caa232447188d514d6263a464c08d1e8605e20d3c685089e194c7a288e882f305e4740834b041505e60d3808d089e196432b86550416033c46486310ce219f433c867b10ee) (ReplayFast.packedGroup 6 0x2aa2521c27f14852e260418c4a93fb06cc55789fd19a52bf607b8aa98306284252cc449018601e45548e62949f194417381cb1ca5293618281f10576154c0de8ea893ef19cc6c749918aa62642192c00d00360ff2010c021064924be4fd80ff013218ae53b8a59000d008632c802110cd042e0858078884f2adc44f40278b3a1f7a010c0211e96109c05f8027061a07c417e86410c862ac41798f390ed113e605f84911b190bce31b864103e22bf453b40279032009c0108427092e3ae2013c2f300423d2c32c86290c5613e42138505004e24bc43b8871036a3c2c16a8875124a17d436a8a450f7a2ed433c868b081612f4216853e925f3d2c2138505017e12145fc892e804f196401082f310ce3d2c2138505017e009c242892f8c7629147ad48038b72293445c44f985e600847a586710da213e428286c30bf617fc4bc892f1d4513e617986571ea63d2c368865713ee3d3a179c4f905e6008432c880313df167c43848039d723d2c1ee8da1171d1ace2208649090a13cc23484bd0a4113e669882f38cb20bcc2d385a5163e21d2179c6b3084e00847a5802709f2113c2d382f2804f02fc1ee8ab119ce2c545fc8c5b088e07e40fb8511004d13e67a584f91eb61b3c52744f99562339c58a844703ee278400383cf09f11afe25f898915fd1ace010865918ae1acc43586bf0c6a2ac465d46bf8cb221ac7a58cbb07ba2ac458a8c5b03ee3dba359c0210cb23d2c359864d0d7e21dc40185a710d11afe32c8f4b0d66193433885a510ea17d436785cd17111ace2208ac90c9a152c05f848514ee191433c86b30d7e30646ce89ee959319345644c579e96195c32a88c70b4a368c6f18f6111b9311e2e487ae804300843ee4bc7861a07c41058bc6985b0c340f882fe95930f545644c27817628f260ec1f11be53066326846b08d2307457a4bff8cf22ffa604c2ab0c4d300e0f88bf59be6089a5edc67b0a161b325e7c3d503aa1eba5e2c0bf14b52f0e0188102976b19ec28586c29713152c65c8c410c3a187c51d806580ca10ea5bbc157072d2da60f7804e948f191c0e48a4696c30f1c2b64b5781fa040c05e8bce96a30d9c13e83a49687060c0274aff8c52383a56dc63d0c760bec35f8484956f2b3c4874a9b89c636c2527c6710bea17347a48a158c3a27fe032861e93ef2eec2e68cb907be0fa469749a78122001a308caff0c2126460fb858492d327ac587403d83d2293a00ec1cf007a00724adc04b0335200e314862b08821eec1e58bc28eb32db457a46e18eb20eb21d5c031009d0bce31488bb116e34ec461420b80520c340f882ff05fa2b9c6d48a1301f1069e0148e1101fe284c00b821e82f30e945bb82108043008410581790caa196437086d9034e0b4c439850507060c2436386cb0c7a19e44c841a782f2082c37086d90cb20084067862b100614141d5895b0cb200840bc86e104161b6406788030a0a0eac17988690882069c49548038db2200c5f946e18cae05e410580210ca6033c5a189a711be07c44ff86e113ee23c47b288d3091a11042cc88fb12d639cc4b48a151aaa13fc2054a1593fe39cc4b4830903e21214062841b121e393401c805f0a8d27de18481f1168a27fc59b8b1b1ce6382c31b8e708dc32d0c18489a703e2195c46f8b450dc23c7447d8f230b3223c24c8ce4f1ce218044b482a518990bce24982f2900707c41c1830907560bfc17c85091cb50eae0f883830612306436341a79006193433c81a682f318ac0bc8655132205e432a865910e6082c4d382d30a0a00842468441132612141f080c507561b542188acf0a7e13245ec43ab82f224140bc86550cb221cc10589a705a6141401080cf059e18ac1d589919e4a23321d5c48d088219344c9848507c2030c1e58f2f1e3611ac26984c90146102c2a68af282f318ac0bc83ab0cb2256e792886a875705e45a182cf019e0c6410580210cb22fcc282848d18ae264c1ee895b075621c42cc8875119317d446443ab8a96193459b80050755256e32c8bf30a0a12344c983dd10d2315c0f5857d075624ae2ce8870875711043268af3000e01cc03486451bea353c79a41799e9605e401081f104160eac2828991125617d445885a30c563c9445b492b84160eac2828991137223243b443ab8cae18ac79288c682f305e432686331e9600840f883ab15b624ac2fa8768925700840f881790c66160a1d5c65711ae24ac2c141799e9605e401081f104160eac282848d15b61104242895b0bf617d43b48441034e263a4adc20b004207c424685831a3215444ae8c828757195c46e8a9b11ae0eac1ef859911b617d42c343ab8cae2a6c46b83ab125717d42cc88da8757195c54d88d70b0618e42cc88db0daa0eaa464cc2d1b81069e33d81a6875710c46df89211429069e4ad88c882f300840f8820b0c5605e433886d1034e0e541d5892b0a0a1b0c2fa89911e4a233c4e9c5a3116d264624983dd18ca1612495c1a706ba195c3428021112e27dc46388db0102377c2cc890111ae3c1c3238a548757069c32b820b0d0a008406782cf13a627dc46d842b0da219c449585b909aa225c1ae84991322179c36085430a7e056c20f84330756065c1a98e309323192426a86d10ce21b0c2c185010c7e154455b41a78cae082c3688671146629f43628e1911b617ec20586d3132105e63298b4f0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6442381db07c237cc7878f1509e63c1a78bc49d114d3c56186848b143a190c5b280e89e1f12443ff816d0cca1eb43ad8f05074e22041ae8b329e1700bc0c180f89e0f0c342488a1d16ca03a433282c30f4222043e188f69e0731dc47a4eff98ee23726fac58d10b12d0e0bb8b428f3337d43cc4ec389ea2f8666e8be10cc93a9e01e8acf1ba338fc0034d2b9bbe0e9237ac4c10dea148262dca5705fd1e6642381db0f3229642ca88511bc21ff252cc85b1bc2201a3ccc44f094202fc1868799010a18ae048862a8f33113c25080bf07c203a415986430586122c2798a590b2a21fc336879894b3222433683651a56199247bc66d194503a605f830d05fa03a452c81e91ba1211e0ed884711ee165c4154847912222ac40c81db108e316a751c51d074d316e62d849d12ed316e2cb88cc8e432b043908d8e908f396c751844f108e0c1c15d8ae10f5a1d6c63b88dd017e0bec1ae8c5b19c30e941a68ce09d47211c0ed86650f422c1c5ee86650f5a1d6c1a883391d4620046c688829d47125c4bb4b89898a2e2263ec2c31e0231f417d4e8f84d23a3a142c3a5074e0a1438f4e818ffe3b7c4684e739b622b82029c0530e3d396e75386649cab12f474b477386ca21f20edc77303b607c469f80b7122207c469f80eb14710fc60f88d3f016e0aec183864b041b244417341db8ee6083445188171132167c44d81db1142169c4498497093a225c6c2889483b70c1c15d864b03b602dc07189be83b70c1c15d8d3f05f638540fc8339073a223c18382bb05f6052469f81f91c2a192c17388e901f20d3c1f8802b07ee076c525854b1972171c3018580841b22ac45a820d15c136de0b68e049b4713d466e4d299b462f0463b8d289b473bd446e420d841a36c2685c27f07592fc63d6875b0f421f0c18382bb05f60d7419c8cbd1b1d083624b8db70ee602fc69f81f9060e385424b8491041a2fc45c0cb8110412fc65708307057602fc17d835d0f5a1d6c5f88c5b874e05b46d187fe97e30c1c15d82fb0c960ce41ce888f11d3316c173488f810e364a106c89111561dcc1a888e9105623f4106849d11a60cdc44748e98ee6342c474849d1ce20d4418382bb160e1f0c19b8d5118320d741b282fb17e2220c0548cdc983319a475e8d43118d23a668588e903ee07e43b98351060e0aec0748093094219441738337069a306405b800703ae2b84726c7a10f461f0c4a98d511a9e28ac46b8c8f110d3066049830705760bec60c80f89a1723a40fc877306a20c1c15d80e9012602fc24b82fb01f20cdc1ce834d0092053c01d8009026612f45708be38f5a1e8c3ad895317f620a44468cd3108923a63b98be311d2208433287ad0eb6047419b8d0519a622125f1c7731a7e02fc0548d0b11be2f8c332488f911e19ac6a14d0b95c21dcc69f80bf1b61304644b84f503e22c1c3e18a6d0cda11d4781887a8ee7342c44c88a3108e0c347518897182221ec3368a6d0f961dcc5ee4c119a16211c18681f105863c047308ed9016e03ac55b889f1c162c6c6084d7791260f7c2ce8d771135342e455884703e2393468588610fe605b472d884b0cda0d94739885509ea36cc2608853093a0f7c72a8bf910b939ce18681f1017e125c17e885105e639ca72dc30d03e23c040758a391d86089a72ac3df1aee396a726c84703e239344308ea31d023a8c42a830d03e2128401a8e551472089c3a882771d86212c1b2899f075202a40ad82fd1c2a03e416389a69d870c340f882c31e02398405b8acf1636396c42e4ea3861a07c405f8b451c2a082c0034e81893a21441ef8d771ce7167442c4e718f422b8272dc59910b1395627a8b070f86337464780a91e02212a726c8471a1722d433287a11c9a342a536c4f503e229b4354835d0bce0be4320858296730c340f880351472089c0d8827705aa0e941598b389c9b19943d6875b061a07c405f8b45185a0bf470a835d05660e9c589815b00f637466e880f8908f224442388aa9c7705740b48704908f211c6fa88b49c6f0dbc6b64e2f8f42383e5838dff97ba22a26fac4971be719946d8c7a11a172c1c71d88a8908f211c6858db11b6f08344154db18ff63b7c4594da99bc2368e63b880a9a1734ec4238d0b067a19943d6875b103220d413f83ad02da1fea685c6650f421eb43e1875b1a1622d445384911b1e36860b68f0510f9363e4008c8f0fed36361b28cbc98cb104c6324d0b9bc21fea423cd0b108e363445a88a70922206433287ad0eb61e8419d883504fe0eb44598bc10a3a33b44544d8d916a19943d6875b0f421f0c45384911aa22f046aac87d06ca3c1428e8b9c9aa32374647888c908f342c1a9833f108e34ee4088d318b4e2142423c6650f421eb43e18995108e34ec4154847908e229c2488d311a9f20ec64788309a9b1f0c6474d3b903a20542488c8f103d34c6590887c9a1733ec64988b499f719943d6899506a60cfc67c88611056211e4238b21111d33e633287ad0eb61e8c49887a10f8621f433683651e0a330c3564cf59c2a001a607cc0f1e01330e28e8450992722cc63bc6691a85319665c85cd07ae006c67f4c5b8092052407c8c57801a00ea60cc093066e0b9c1ce800d1831267e27a899f18f53066024803a97f30c340f885850c820bf473080eb156d2ed63348e36971f05b47034aa9903e361440e40e981d2) (ReplayFast.packedGroup 6 0x83417f4c4982f2312401a830d01c633d4315830d006a33d457087a1160e22a427a8cdd0152269e50e89a701fd00760bc80e3003a312468883e3115a34a601a830d007a10041ff83cf000e29dc05b810100c62842688c035061a038c05f8f1b143a31f44028d1110b237844654d11817e11044fd84f898fb0c3401a80bf020234441068a1318fa38fc4fd8f449a230c3401a80bf02020bec17f864314ee07b42428afb1c7d31f61868035017e040416186771666284450980631c7e08a420180a70ac201bc3224c4982f20c3407183e1171637ca00ec17901c6312400e88ac8c570c3405f862b1e350076186803519ea00f40038c7d01220f8c6ea801c99eb02dc04280fe98fb2d9478d4c4981c605e418683e117160cfc4548a610f4235346244c199b622982607c54d0b6d2fde19e882c97e310d42004b8b817e2e2a0bcc8ab02f222424adc307057602fc5fb8f168fd3050423a4179903205e471680e312b60c1c0438093012e026c3f48bf118322b843d08b071a5202a45fbce15111d2fc678188cc8fd32fdc57083070f421eb4583875b181e30646b587e917e1306605f8cf4981f201c6c6888897ef2b8418387a10f5a1eac583875b0f0a2fdc60780a9017e3bd46b54bf7900e233463e89c109ea23624adc179183219944ad8c9317ee1fea60ccae1183238ba52cca591199323e2f386ae983305e403d8e2d01c602fc60c8095013202242208a77000e12142798c8f1a22353c5608cbd0ea21d4c3e189190d5a2a8c33682d71095353e3d687fb0eb632f2688c35d06ca3b2c4444c8f9b66154c2a78f58983305e403d8ae11d9e1e8a0bcc17910312f760eb81c3137611aa208c5a714c2236445c859f082105e6332817901c61e843d687a30f861d6c4a98bdd05760c1c78b8c8f1aa23064701872098331e843e18d5105761e8c4a98c7717f612f460c865108ce0b9c234834d003611147268cf98386001a60ccc1906ca2202647c3510e420d3c0b68d0b1a9d2f763d6875b02f236843fd8e2f0f421f0c0bc80e3017e2f7464988a7088212142798c8f1096344442f4c8f88821eb43ad89950f421f0c64784bd08d219346aa8e7e991f1e8c4a98bfb11652f760718a73114e05e467c46b386a620d20bcc0e302f21acc5704845866a2112359c7a1160e0b0c1838f2682f338b40bc8ae101c61e84583895b17ba1aca4adc7a312a6256a359c7ab0f0a1eb40b68f4b10aa02fc64786b310a53d2e3ad816d1bc20e9c1ae88af114e22a416180bf06022724220857d1b6505e60bc86648823104446b41798f422c1c5ee87fb109e38b419f88a90f46254c3d682c301c602fc45781791e9631dc5fd84bd1e9e272422083dd08d219347af4f4f867620e27a5c33b108905e6395875b02f13c6e05f8b8b1e2e03fc78d83e09e8f298440f4f45858602fc2208f01000e06a46d94f4387960fe2797c75b1a153c9e78b8dfe9e4b19a425f8a9e9ad720040b6834f1a1620ea63ec2c3017e2e2c63e8f0105f60f84002800303e60e2c02783ab067235aa78ec33f0fe53c6e0158a769e2f02fc753c0ff01fa016c5084e7f911a23bc73cc1b5155d38b62cb88189b6719dc32486449b1f193473f41b3836624f25fbc095114d256e70188b2927b0cf441a417984fe06cc685817902b62fda44fc33d0fe1211e2c688ac8f33191c2b646f59dba1e0a071c0e3116908360a4895b0739076e73c88ec81c7038c45540e9874e0e9402b82790e3d00761e7801d1c5a2b3c71f40e3908e0c340ed8799057603a444e86f5017e02dc05d80e301d6227c10688948deb03a40ed889d0f32211c1868f17112e3c3c01a86f5010e025c00381e9037a089237ac49d112a00d427a830d01f2056c49e86f50ff124f601a893c991f13045c840e98f32211c0ed80e9015202fc05b80e315fb0aec1868ec30f95277e3d086648f97236448882e70c9e163446b420d8ca208320bbc7850f5503a63cc884703b603a43e5849d006a05dc46688d909ea2bf4444893d191e277c4034afd919a0ce46c288f482ef211c01a80e905760c340bb84f50b1a235c0e6864f15f905de01a849d02ee19924efc9df13812bf601e888f05cd24f615d830d01262bf407c41778f421eac3e187851b6605dc49e8d8f191e27044404177861a024c1a88f0b01f235440bb8b9d06ba316a6d9c7ab0f0a1e8c4a98337127a0ce46d988d11c061ffa6d9c7ab0f0a27044f9cd85101524f646389c110011f2e0ed88470f320b3c07484a10ca20aec186809b05ce07343e5893d117d1f2e2ca858d13e503a615d8847061a076c2488497143a0bec1f080e90f9613cc2458e630c6a270e4888007012e0b9a3e5c35d114e1f2c403816d098236cc334866d11ea0ce444447cb9d4e1f2c3c2859513853a9e356866d1d4e3c5619c887c9d4f2e7445940e98576024c074479983b61e6444e8ea709ea3c5444b4ea78f32076c44e8847061a3c6c05f80b7017603ac78e889f889e12842c8858d113e3a9c44d4f1b8f3221340ed889d1e361fe478b8f1d112e3c8e2608beb81062faa78dc79903b6227478d8f1d912a12747874f1b8f32076c44e8847089e3c5c2508aa7806a0c342c8858d113e226c01e8aa703da294a553cf07000e02145534f1783b6227478ac4971e1f16544494f0780520244553cf0b154e03e23ccc7991e2e3c1c05f8df29e0f)) (q (ReplayFast.packedGroup 6 0x167c61c840b1b8e23aa032c09b0882194423484d108d6104c2cb8af50796169c45f8f5b0b8217bc30e80650c3d271622088771092026c5c789ee91e7206400e899f0c92110410388990b2e23cc7af859f1dae23ac04d8a2f07ba11a405e8993099e1452479c5970c92110456485a711e6026c234846b099e0f2c57a89e1117e33fc4fb81c3138923ce42d8a4110a11e6e2678af4840f00743cd8207176223ca103c79b040e396c40f4b8196fa1fea103c99f0f360074433836b040e0074433836b0b2e2e0404a8411040a1eb23cdc01d0f362ec4409882917c719945dec66906d61eb43ad8bc11d4637f25d8c86706d608143d68664971f19345c5c87908d11e6e4cf801d113229cc3cd88130fde0dac5bec16d16d51e6e00e886706d61e6c103c16d16fa0e9c3a98919040e2d723cdc01d133e22645398867056a1e6c44c899f08822b2400e864914e6219c15a836b059e0c5c5c0816d074e1d443a989491232358416b80a900f639ea5c0c36b1a9e2b0257ec76308a129ee05e8488934319b475a89a10d592966165894c8b97170c2e5499f933e224212ac25504b20bbe6a582ee94733b4c1d3499f914e28e43fd899f12b62b8452c8a7a954f0acc3218bbd05e129ee3d6875b0f421f0c1b58337069a2f8c1d3851d06d62e746b18dfc94b30d444cfca59133e207463b882894b3296440c4a418c8e290252cc95b06d60d4c33287ad0eb608141d2827f105929061ee854b18ea1974520410b810a042a44cc89911552926325854b1491226644c889094731304502cb9115c127ee041893a9397058c77049a792b22fea44cc8990cca1eb43fd875b12b60dac65e499f92b619943d6884f06d608124adc01d10cd226644c849d170223fc44c48f39026207c41484f511e523fe2488df2913b00541ec48999156226440c410b8596042a44cc891113200743874899913a2262085c0b9021523ce3348dfc913b227465d835115c21eb43ad8c7719c1226644c8890913b125c7394899914e33ec64947678596042a32ec5850b020674674451f86d60d9443141db86d60d9419b8862821711240854179850628b2071c1b705b9007645a80e302f200740ed842785760c3446c87670c55076e28f889902f20c3400e82bb01c6076c4ad81f1112e398427a865d1aee226c01a8599084d076e28f8179113a076c01a8f0e8a3f007415d8179061a038c4798029005e236428f81f11a7e3b64470c0b7149a001a46cc0350052026c32882e7037a07343e5c9bb1ca5147e0bc88f3005e007415d830d01c6147c04380b7142203f228fc0e302f20c34479803507c22e2c00e88ff0a3e238c2c688e08a3f00d401780290f96147c4668595116d147e15d8b0f06ba0c3428f800703d2287476c80a9133e222228fc4f5061a165400388d90a3e28723e5c02905760c340038a1d01be1f2a47fc02905760c340e689fa91e7007415d8179061a038c3b3862b03b6244451c462b813619441738e8911fd1086186876707fe28141868d4c83b7076c0718179061a00743b3842107c634a44828d2905760c343158a05039608a2210c30d017e108478d48d980f6024c6d287fc841b163410648bb839a0b9c04b897a83b7076c47185951175108650e8d9283b7038c0bc830d07c22e2c00e8767134e29640ed88d909ea29ec46688bf11e610844e584c1097e201c1a888f494f716542c588c091b3163446c4a5985760c340e6864f05ce025c4fdc00703d22ca42a78ea9064e06ba4d3c30d0ece0aec315891104511d9e04380b701fd18ae1868acf055202ec5088dd88a3f02a457e420d8b2a22f200ec8ab02f20c34071801d041a228428f81f114b230443db8d77006a269c70187f88a3f2284334817901c6227431587f91c06130c3df87850ece0f8c44b84f51b0a147c2ca88950b1a107c4498f4311351d9e18680bf1e362e2c03d83e11b1a2a7c44a462b913a05e418680e30c560f8c44b8aa70b2a02dc05d8893006a361444a8d5117622412106c01d02f2038c3b38a5913f622a427a820d171d27ee4fd8a7b01523b0c45449fb93f631240548ec2989307c41868c48971f1fcc5c7885e8ecf00743b38df294f7025418680ff01fa3c2c0148a77142127ee77f88c68ecf05e418680e3017e3c6c5c5862b143a01ec1f0803513f61d9c4298f2510bd1d9e6d48e80803b05e418680e3003a213463e81f114b2225c27a8d77006a269c3fc8767112a363405b8a7a934f0c344d38cf514f702ec5368ab714f531f60bc80e3113a31f41f18d6a8ecf130459e87630ece2c1c3c18cdd1b3e14826c6c035061a24ba4fdc9fb1bb535ae2ca8d6b11252a9e2ca8aa7112535ae6948d6a96e719245b949a7861a33d44d34c7d913a0c340718f1b171618ac1f08c7d0c8e35aa63ec0e318fa35ae2c6889a94db2c6c51c420d89ea038c0bc830d03e22b843d08b070f8629b43168b1308ea01ec054820d01f900760718179003a29646b5465d83e20bcc4dc85e70cb935ae0f8830d15c21e8458388a909ea11d40548c49985a287417e81a7134929660f8830d017e2d146168a1d034e001a00ec01d0c8e19246248a59119621646f088048c570c3478d80850c552ec601a8acf158e2ec26aac0351aa30f2c1ff4d4d807a3c4a688cba907ae159a5b9c09516e5007600e858d115d17f62fe8a6094b3163452c420d9e02) (q (ReplayFast.packedGroup 6 0x19b415b86ad0e931d2409b4bbd8bb2181c0d985bb074a181c1438ebf06a21fba3e7c5d90c0e1f3c2dd45d99dba1f745fe830d0c0e16ec2ec81b3133e0e841d28277050616442d18b97108207246d88229177a2f2601a8bc897fb181c2ec81b317fa3bbe1d28edd9dba1d525fec6070b760a1c5fe88150e6219b43e1860b0d552ff6303828705062054407834f17fa3afa09ec3a7074a015c09e4421806a10824e1c3131385268632f89a09dc30084791498f8c9a263a76cc2c31db12c9e3268b26882300842084e8d8cc63a32474c15311d1108621384209db7008430449ef8ca227ba601c30918053a6632b8eda9aaf19246ab43c184060f025c3c021170d2fe624f8bf8911f0c1c44749a186e22682520c64d148113e622084f89cd3073c734418984060622589c02116252d8e24b8b6281cf0b1407346c983221b223ccc54b0f31198633084729b1312746c44bf180662fc2744c3131d1134f62478d3c88bb193422e4bc586162f126f0c18f1d312c9e2a78b26951b00846f0479780421e5a3c3c0210f0d29563278a8c8da71b44369483f8ab220fa44ec41711391f4e1348eee8bb306cc2dd83a10bb21f4c52a808317ee34ac2d18591067a21025cbc30d120a2e5c3b4484184ee0c344208b97106d295633287ad0eb620961d2860d850618323f3c54b148d1f4e2c885990fce1f94332854b0f5a291c3ad87d28bb316942c88599104a208c32383391022020c5fb880f0bb229525fbc2831a55183619c8bf6836716ec1b2836b03661834769c863067e1fd2306c7731da606cc1ae85bb05861644306830d16920cfc4034ed38ee616ec0d987cf8b4a0cfc3f7460d867e1f3a0d9c70f06ca21f430682c303660d742c88eca836716ec33287ad0106265416e81b3103118363b985bb0672213a304c16516d516ee2dd88b283cb079475a45bb916219a4304860d089e16ec767c0cf170116ee1b58e7b10ce0d941ae891d155a16ec2c88ecf0fb22224443830d05e62d22767c35d0b220b0c765c7dd1b9e22ba761c1c510693aa619a882e9cff0cd441a460d8cd239fc304cea90d1218243064ea98f6e1f04751c7c30eb61aac30583a49d030cdc19a87f09cff0d9467786650f46254c7218e7f10961fdc1a688309cff1e8c4a98e43106a0cd44274e7b9cb622c2304c7510f8618243554e5b8b4a206272bc7fb1c9b20d419d887c9c5f0cdc40542858f421eb43e1875b050a1ab270ec7fb1bb70cec41a494d8d02001c528894c9b6317645928a469b5316ac2ab4c7d82c231f2317c2b518d5081615a82050c5d04f609e871e9b4f31044614da183be0842142c27b074e04f41424d9f92aa25f26c9c36f0e3d363631286270b8618126c5cacf1aee07b41104d77959e38740274d6b92a625f26b1c1cd19d12fe624a83df17f1358624f803513ea03fc05f83e29ab70f8c4fa4ce98db633a26accacf12f2354605e81009a9f00bc0814d4d834e29da6a5c10103da25e269fc6470db6173459285668d93127c36449c38c66154c4e14d29893e00d42104d11867221fa67dc573133e0f8c452849f006a27d448243a982d20ea2447c2bb092a02fc78b8a1d111d0ea614083a89177001c2a788ba99d317345928e9499c3005c0034cd5902a0cdc3f74ca58b7a2022649c00b0032356a422c3391089321664383a698fb05bc5ac4c7992921f0c75a8ca50d552a360e18a8c933f267c4554c7790ee0c144144c75867222ca4cfc6a50742113c4cf4c658892030c242499f933e304661b88b2933f22ac6088be306a20ce44cf84c1152d31261828cd4933f05c43fb8365133d306664287a298232e2c4274be3803a1f723e9c7d307492ef62a582f31b4d2ec66658c6519712e3e2a68568971700745c0c66514e71e8c49886b1914e1ac43ee4a4f8c761a0433f8f6694830f2c5ee8a1e803b007445a4a05813228024cec281150923fe1d3805704b232a438f41bb837607ac111401d803a22aa46cc2c1010e0b9a390cccb0b9a1394688429b97520f5a032c6490886362a00ec8910e42019400e88ff140a0a6c46c8be31165236643b886d0cd213d46db87f5066e147c4ce8c788c57194472b429b8626194404d8491088211ac23488d9082604b427684a9176e18ac15e82bf090a0d5c00380bd0536066a502c84f003a23fc4fbc867056a199410387a08c570c4c31549ef85ce073452749db92822b0246cc3130136040c07e802911b202e44d9495b9ab2364247fc8ff12b61c846f98a7306d62e0247fc8ff0e4300744ed89ef10d6225439088d093df276c64947b9856a1ee24edc8a71122256c50284c106d6267c28e8dfd0cda1fec4e2c33f10f9269e25e8452933f2504570406580ca22aa208c9490f862ebc3cb406580ca2242103c8b30cd21bea0edc553059236ca032c01d040e019420881db18322374390cbbd15c1076e43b886d109219a427a86651b6e1e843fa87c303b63af2208c81912b60dac0328207133e165c427809b08221eb43ad833906a232f439048f389c61fea44cc01b000d0196103899f1132110447980651052204404d86511715019647986e7133e081c44c801d088227141b5859700ca0474475885f11ea026c328846908d6276c209840b0952120c1ee8c9891d705b426189a680cb213c032880b177a2b02032c09b08821944234846b0826165c26880651ebe) (ReplayFast.packedGroup 6 0x127c36d83a5074e09dc0ad8a630a8e132c27986af0bce172c31141e583ca22b21c5cdc71562339c1ee84471e22264400383c9081507961c587dd0ca6009c422851b0e4e079457087a10f5a1f0c3ad83a50b3e1c6c446866d11fe1aaa2ecc2590279079632985bb109e0c1c0f285d9060e1ca4457472787161f743298027108a146c39386650f421eb43e1875b132a167c38d88290b1a167447a8b3911851c6e32980b10cd21e2c145c6ab074a0e9c12c8057195205d6145871b02e91c9e427838b0fba2114353c3070bb2079432985bb060e1c9a1c5c7dd108a0e2c3d386a70ca616ec35283a105760c1c0f285d919de23d441487670f9e293405d80b7073a001c5d38e8887170e2c3d3cb8911650e2e1c586a799de217a1c5c2c30ca616ec18381e50bb233bc41488f517f20e2c3e74027914e0dac433836510fa22b4161884506ba009c3ee8dcf0f4e22243538ac3119b1b6c5324889816222c23d3c2c30ca602c41ae8889010622c435387a714de0b723d3c33d0f4d2226161835d06ca3c54058885d0d4e3b5a013c02710891c9e39388ae908b194c35283a1003a267c3f04027804e22b20f2c3070bb20792013c845004e1f74453836b1112212428f88771ca620bc5c4833b86761fd2444c6530b762224459836510fa0d7416186a71dae2e2470e48898ca616ec1b2835d11661e2c4258ed705861a9a422c8890fba0dac1b2835d108a220443582bd0b1a3b1c3e788cc908b0dac422851f1ca63aa2748c035147d394e329891d145521161b2835d1d220aec422478b8b7e28ac0db878a804f009c4564dcf86ba373a013c36b06ca0d74013859d10fe21a46e7c2c30b1a167c2ce88bf1b9e206a444c36b06ba1fac4688877060e0aec2ec81e51ca5211618385d903ca211444487cf102921164228cef1d013a461ae86530576163418381e50cca1e8c4a98a2b1ca723d43e788289c8b220c19b88009ba70aec1838b3a98d313fc6344da580fe36926d9c3cb0c9a07342b68d370a9e26a26d0cf4d08c9366e1e583ff07f2017c01b800d001634da6b0c63f0aa632d26adc1db1ab52a9e2798aa69abf0ae414f4d5b9d5636ca694c48b136212ea5b6c67f16d910963808761084933ee2e7856699ef1a043224cd58d022bd25e6c0ad179931e632f8c78971700845c54a3982ca01f451c4baf8f8625243368baf153932d678f8d9a91d70dac4754cb38a9a3ab2649c3cb140b28845028d3697db2b3c52e4b9f82fe37620f9c1f305fd238604c8d5e91771b6c665489f87aa227a1c5c30d07160e245678979009e00bc5cf8100913f0264233478f8a9633fc2b3899111311a9e24f830d006a2ccc5a48d5a8cc300ac1e78e908aef0d74583878f08ee198405486a70aee0bfa12fc7c304bd1f3644e81328f2700d40148e528e530e8435282850ca6267c15d881917f21d9c6e9802911c11c9e1d086a5050a0c7c66a8bf903e2374c19ac02f1db10a160498087012e1fbc00381f1149a06f47058ed883cb0794459425d812e075c17341e58fba194c2dd82bb133e146c3348cef03ca193c14286650f5a1ca412e8d2d01261e4c17381b10e4d0a1632782bb066a0cdc4038ac10fe21eb43d1872712a606c45f68aac83cb194c6778669133e146c0f2859f110e0d94142866484bb19a412e87f68f27097441847298f5a1d6c3d087c311120d94659889e83cb33bc2cf81e48e4f1cac3ad827f18c6342c13d835d06de014c6d082f88bb31f742cb8653133e15cc15d844f0e4e193c2ec88188e4f165c329899f0b7615cc40c888f07c6108410645ed866e1fea210cd61093e324c21045d9911e073474483e305ce34a404388ba8753194c4cf888f0b2a33ea12ec3650509079619b8804808f09743a883a9074e0e940ae82790de2011c3c987270bb21f343a281e48bb317b4355425d92921f0c75a86ab04ba07942f687290f2502c632980b10cca1e8c49880cf089e1ac42ec4cad83e20c022ecc5d9109d17ae03f8cb48bd305944d68cf70759176632986650bd617642f48bc90f5a1d6c6564e3b90fa19b46684cad920232fa5e4c36510830d443fb47cf860a2d223b3c3051c891d262da81ad0aad17a632985e88dff0c1417d40238dfe008a392c49307c11bbe0b287fa8bd70ce42ec45e9816219943d1893100fe115a2ecc6070ca616ea0d9c0c30ecd02c63298edd0bd202c42ec899f0a36181c0d985bb0bd624041a983a5074e20c4417828904fa0ae4336871f0e922ef22f5cac10fee1e8433687c30d5a17ac09e45e98c0e16ec19f85e88c17191c32588588bd302c43fd4139827232a431682f081633b742d28bc90f9e181c0d985bb074a0e9c5a88283016220544208830816305742d28bc90c0e06cc33685e90f4229842c8860b0d561f343a28a9d03ca1c9c37780b08bd325243e18e3b0e4a17a40f24bc98f9e176430381b30cca218c3d087ad0cda3a8a3e7cedd0c0e06cc3e783a51a92020c30381b30c161aac3168b12972f265449d8866948f0ce442445d99dba1762420c5910b3222243f388868bb3181c0d989010fba176418685bb07420e9413b85910b462e5c42081c9148e08a42a58bc8913f227c4444bfd913e1fda5dec831113f19b409e86ac904b0cfc44f47cf8c0e16ec0d988248bb33b743e785d9133e146c30381b3177a0e941d38cad051209f440a871f027a)))) (q (q (ReplayFast.packedGroup 6 0x9fc40c4139827217ac2f641219166194c33287ad132a267c0588121049617ac689888b0fee212c1a98b09106206c40db8ce9110d092e32986650f5a1d6c09085eb17920e944cf83a70a3632fc13c86850f4624c463e875d098e1142090c6530cca1e8c498844f019e0ce4090421d867e1fea0aec03300cd04f602a872c8273194c33287a31262049e22780cf02431ac442740458c7231b46fc403d808a3ae401e40e98eae15a2022c03d040601143ee80b1004e211435283a11162127c32385cd0db604e42188661164a189c30e8e950496099c1568049032200c43648a630802146434a847f090203ec080864505ca29dc18b403d816222c4074803d023a011401388450742048440c86db1ac636c41aa41218cee22ec25e84d9067204845c388108243173436d8b25024d03a63ee8845004e011401e8889093e047432383a10b9a1b6c2188b250c3a189c2b48267049603a41aa8d6305c20b941568979178503a60d886db093e19dc19c86a3097a3a5c074881110aa00d410e8d5881d3020c4998284807b00f40228653108a146c07486650f421eb43e1875b04f604843f8833d17fa0d943fb41218a36194c19f835310620d945de40e981d200f409085a70ff9048601e827f008a194c19f87731ddd03a601e80450ca602c407488090cca1eb43ad89371012334c14d40e9807a080c02287dd0162009c422851b0742173436d8431119a2c9430e862715823a5412582670f421eb43f882ad0f861d6c68580510e4e09ec6c9403d808a1f7432980b1004e211428d8665007a108409e8255024219b407486db02ba36c4418413d807a194c33287ad0eb61e843e180450fba02c401388450a3604f409085cb0cda03a6421833d111500f63298665008a1f740588027108a00f412a88b10f5a1d6c1d282790f421f0c1d38027108a146c329815d17fa137445d8667195203a212ac6a506ba0d941b5825510ea057428f425584aa202414dc33f1115095632385cd0db62c940ae88150fee34fc1868ba90e420f5c31e8673085a2d246c3415d8db617345928677067e332c3f784d9024f0a6c69f403d8f5a1d6c02287dd0162009c422851b093e04f41d2815d04ee09540938809104e00d4186803d19ea374209ec36506d60954093813d1115095643a88cd0fe904f6093833f1011049e46682550fdd011602288b282170a8c41a4045808a04f4029ceb91031011632985bb0fba211402286530cca2f043d087ad097a1f0c3ad8b9d074e13cc0ad872e808b33bc1b5836506ba01143ee8845004e194c2dd813d0cca2f043d084bd0f86014c085887d06d6127c33488a9024e084619d882e824f194c05f84f10b2e22ba085c81302162052029c6530cca1e8458385bb0fba21143fd8473030e13cc3974045908a146c022836500a621f2085c2c30cc2127c3f7881f030e02fc1c5810b0602001c2a7819d024e173c2e08c690815049e16180bf06023a3c2b4856b0c6218d41958b3f024e0fb2029c36b0fba2114677805304221fd419b8848842333bc353884e80a7194c3348bc1097a33bc09e85bb0ca619943d087c30f4624c43d6872b0eb62c1c1b6836f0fba009c422851b0ff61bec40c8457030e0b4413f8d0b0e5e014c279821108e61aa40ef857511520a2e58a88ae827b04f44594255861a127c3308035173e00f45678007044e02dc6a5413d827a211428d86530cca33bc12a40458ca6199467787a10f5a1f0c3ad8045173905d60148a76827b1f741b5836506ba194c33287a110ce21f4161830d16663b2c2bb88a8827319d426588ba826b156c55641218ca61e843d687c30eb60a2a022c13d008a03a2023c3131d21009e45388ad008e048409a80270b3e1f74422851b0752222409c8ac10b3a233419a41398ca602c43d087ad12921f0c3ad83a5074e015c0ba81390c5a2e6c38f4421901e0d4c3f743a9808e04d40138653108a146c332815d8ca61e843d689490f861d6c1d3813901d1011e09a80270b3e194c05880470cca1e843d689490f861d6c0ae40479112048409a80270b3e1f7432988450b3a16340238edd07510fc642d83dd10a90ea621886db0751011e0238d1103ca2142023c0b10ca619b402343a9874a0e9c13b815b0e52298a090c0270b3e1f7432988450b76048445986530a360954332417580ae1aac654825902e9095633486530f421eb43e1875b173a1aac2ec83a4824316342ce8ce50ca60e9c677882911ea230c24f803513ea0f7446e8e970cca04844fc41e5856a05a60418b1282bb194c1d283a702d2057412a872c826b219c45687dd03ca194c01388450cca1e843d687c30eb6265444481350752167405883f10b960cd21f8c3a50a3606dc13c82d5027a2a8a1d4c0b1050a16740db85cb11490cd63fe8353106d0a1604182dc826b1eb43ad87a10f86146c2cf83a9050a20443f988cd06a62144416830d0ca60e9c074858f026a32a442d866d03e22adc19a884a850b1a941d0830706a21fbc4478285100e0f8c2ca84210ff90a161a887ef060e0a141f843a98b3e1eb43ad87a1160e0ea43d189310f5a1d6c1d38811061a056c38d8855092a02fc67e80fc87531b6c1d283a704ee056c2ce83a914c610c4394c4cb17b10ea615d86531036223c45c83a9115e11dc05487668e4f0e9413f85ca8e37115c0908e968d5f0d3c41a45cb8862) (ReplayFast.packedGroup 6 0xc141f6454591ca3694404436f8d9e33041b78808807f0d740908b4f089e1b4436384f30546192c15d86d106ba3864362847101520bec180830504e200fc0fe8a33116111fe4338657084319945e687a087db07f400281a90c8a12c4226428982de0a24516436f9832298201fc1a9000a3972012c02506be0d741d08161007e215443683ed11b60d44400816506de28b41a78e3087db04843258b4f0d9e1b1c36284f30be20d4440081cb11aa11fc4e041cb8d9e386420585d309b228d201fc161004a213c1ae8121169e29fc1af803f03960a6e0b888aa83970d7414d8121169e29fc2d281cb07da0d4423f87ef00fe1304292860f15110a6e3038121169e29fc43781710b4a204c1a887f500fe0a6c41789090fce240a14dc283151100fe1ae8121169e29fc01f8351190d00fe1ae835f0842072c0908b4f14fe0c7c01f844f019e0d4451884bd069e1a6c36384f308fe148414d882088ff1e043c18931137a11fa14dc2bb053620f479787ac83970aec090864b169e29fc37f8305165202a4061800706a2072c173807b01aa1c5438b89310f5611fe56082bb19020a6a210c121169e29fc43a886f0d9e28cc0b886c71c6a21cc27986550dea148219ac80b09b6239a012c02508fe108419a8848884311fc1ae803f0842217c42a8a7f10ae05c4012884b0c1a2a1223fc57110f90fb62d2882082c300fc459402586ba00fc2a28161004a23e442e83391115009601f847f10fa00fc012807f0aea0ce4717402586ba048401f842105d2009442f88570d9e28cc0b88f4910b6014432a8665145a1eb412b86f907d9009619c835d05860ba401f8577105231dc73686ff1652308c02780c3000e2b3c48880248aef169c2cb859f118623d469188ee82c300fc2bb888d1096058403f88408aef00fc0b0807f0ae215d678e885e8ae300fc63a416190fa00fc0b08a4710ed15162108f6914fa11fe46e845990aa0ce444144218ce219f444643ed82762c0219ec5f50d9900fe01f833b8042113c767413b82763b5201fc03f109d0cd62c885a50b32168c42d881110b221441f88e74841f02b476241278e622c1c3bd403f88fe00fc1ae83ed067900fe107835d007e108419a403f807e049c19d866710c6221432c8d42841f16ec458803f06ba19e433d8127081617ac240820f08b21e8c4a98d250ff5116622c8ac0841f10b427d86d50c7a199c3188639089e033c26d857709e61aec2a2830101520a8c40f818902b6083c34485b90c39083e3e0875b0df20eb410780d88a8b136c2ba834d18da15142b881888a8b207c40788230cae16fc61944fb8c7a19e433d86670742033c3e7830505a6393c33287a312a61a2c34484bd0b7217f448986d50d9613ec2a28c21032e2acc62745fd8a121aec5678bd0890319e433d840b0daa141436585f5090202a46c085b30ff517ae36a863d0cf2199c22780cf122e172c44186570cca1eb43d1875b12a625f43fb89970aee13cc15180a905f60c141a68815106206240ad8d0a8b97245c36a85050b661b2c2e587f68b77049c2dd888b06be21d22ddc03f024e0d7419d85ba8bb319e433d840b0daa14142d986cb0fea172e2fa8d81015212022ddc6d50cce218c48b86590cca1e843d18b0712a625f43fb85b311061dec27985768b671b542828577885a136c27d457589b610b425285490ae324541318eae89f71b2c2a285f91229131e48a84db12a11206282863b14ea2cc201fc03f08ff048445a403f824e0d7419e8335007e1086335847f0cca195c210447f8f46254c68d868a88430aec33286bf053500fe01f88b107db169440c859107af0aec1d4c7cf115d0dbe15d865705a6236c3e785a5103d00fe33582bb089e033c36a836f14fa1b1c3628e1909e617d42f882d30cca1eb43d1875b12a634943458689097a16e41d483ad02b6062462884a5007e20043f78c49054500fe0ad843705c20124205881f007e05721d4c4370daa09dc313438b8d8e13cc28482a3009e02a46b4436f8daa1b1c3628509146d0db63358cd0867b0cd419dc35f10cd0cd6093887c82bb2b3c0ae431792a626f475b866485c3195c2fe42558cfa22d2093c255024d0a6e332865511c61f3c5bd427b8c9e25ea12cc5b31ac9049e093807f098a115454f89310c522ee2093c25906ba048413d8257075a28b43a986290cae254c3448aff0b7a22d433e812684f70964090827b075a28b43a986290cae254c3448aff0b7a0d7414d427b84b20c7c1ae812105060a0413d82e10f7a1efc4de87850cca2c0432b81431b6a0a6e14d812685c30b843458629152d0b8614d831f06ba2c040a08143054612fc09342a38cae2f8214dc67d066e2032142c6d50d89049e45588b51152049c458427b86ba19641b486650f422c1c5c882810de21df41418121097e22ac27d88b511621dec33e81271151096618f8e8104b2095c1d68a2d0ea618a46b542599b020504262812104b209ec1d685710ea509ee262807f06f21d342b8871501b60154383425980fe058632c8cae827319f453e41278daa29f2090c6530cca1e8c4988121024e194c33287ad0eb609ec1d3816102b60e9402b81390f421f0c3d18953126202c422780cf0cd22f0455686ab097a16e412c818908ae01ec3968a2b115a2064329864f039a15a432082e7060a38ea13dc1390ee509560b285ec8497)) (q (ReplayFast.packedGroup 6 0xd9c13c83a482732fcc33287a1160e2fcc48588a8818f0e84067848102a6031c417882d02720d741af8a7d0cfa20c209cc48d0a0a110424280a914720a8c3f8815b09ae1a6a063c0cf0742054c24685050882121405480c706a604e433586890b7a21d4353885c86a7056c0b2869b097a135c652868e82730e840a9848d0a0a110424280a902720a0c2de89d10d1212f4333869b0b3629f43618273122904e643a888b10ba1afc15140c7819e1f043ad80c709ae180409c40c7891a141422084850d36056c0a383a7018e0d740348c5514f9054e2468505088212141a9865113ae16bc2cd895d0cf229f4361892d02a609cc027459b891a141422084850d3614fc0a3859a8c031f043de875b137a2b040b28b41075a0d7c71045af8a0a19f415e8a7d0d8619141c785af0af2180209cc7c10f7a1d6c4de8ac102ca0eb41d3828306ba04e44454481891a1414220848506a634844ae869b090214fc0a383e1086e2da446446c9804a229a35fc67d1e6d1af62e48b8e8d770b1c61446a786be0a8a34dc48d18890a36705828d0441182e57a8cfa8bfb288c4b0895e8b37018c0cb4577837e0882263c1b716b911be3388f5487db3cf44584353891a34ca107c20f12750a8e1d3894b0f2d0486223850b0909009609080251169022e1c6887c804b009432b866505461e84583808b19e10cee3058ce310bd0586379876e804b22a4012833a80eb1cfc3c3402580ea192c327802511de05842cc88f882c301d432580250c9e23bc318863306a6239c0b882a30caa23d42fa816086a729142c688f4804b00942fe41cb92aa1a3a012c075004a193c28288ad0b1a11bc45740258bfa009403a86350c6214145228353039601d431886d514fa0e346e085f90a0a34845228d1707da1954263880687db072c151866502b61e8c4a88953097a288c4cb402580ea192c2bb88ab0a0a009403a864f07da11be3b4863513e10fb601280750c9e2412012c0750c9615dc01285fd11cd009603a864b0c6a18c40128a4508de166c1f688768b3701d431880250c6a29140e5846e8aef00940b885770ae221da237c6d51b8229f42fc859b08de056c48a89da8b3717e428286d507c2122c0a9804f0b3610dc56089db1dca2e422f4c9cf074d16ce03f8e0c88ff10d4313407580ea01fc0b28025150e0e9a0e5c165004a0a8c31481ca86a70d4c24543ed82ca196415143538e4a1212151c02516d5072e6cf83a680eb009403a85b30102072c36888ab02e211fa0e5c7fb039616cc03a844f019e0cfc15183ed18750a8e44281710bd1072e2d9807503960a8c0408025162634ac15b8283104a1fda151c1cb0b66020403a8ac10f5a251c4ca84bd161230ec51a87f7104a06dc66d41cb8b66008403a833f06a6072c1518a6f18750a8e040802517ee20c20e5c0750d3622c426e8a350b860a8c20581cb13d614040c589508d3716cc03a869b00420cfc34a8a6f18d51a6e3fa862f12362b0234ac2b5056e218a2f4c081004a11fa2d9c5b3109d17664f08a810b8623b22e5c149072d16ce66b807489f700cc1fe407580ea0cee19d884e89031b543c8446f8daa10c4282846e88ff377c1d3434d871a0be2142c2b91d19068e76e8c6280eb11fc45987fb004a033c19b80750346195c33287ad0eb60e9c0ad86be834700942d2834d0aee068c46a8e451076236c36a866b18c61d4c4a986890b2e169c40141a38b4a15dc0d18d051a0e1b5428285e909021b1a0d1c0250b4a15dc63188b10ea6254c3aa89bd0cca18a434584bd0b4e165c10186bb0daa14142f4873b0d9617d445f4075804a01d432b86650f421eb43d18b070eb624c41d384570117034423b4075869a01d441a8025062e22c203ac5fd0daa01d435389eb0a0a1b04490881e80eb1b5415d80cf0b66207c27d83050f9e0a1436382fb0be214240648075011619140e681a28b671b542d945bb8b9e187223fc8b30ff611fc19b85d9069a172c2dd88a88bb315dc437869b110916ee36a85ba8b9700942e5869b105e0c5c43a45cb90620c5c44545bb8a0a00942e585d90cce19ec33c86bd08161a542dd85b902b619864ac86888bb3172c28283a10cc1172e53e85d90d36172a35fc44f1caa062235dc5a70b2e34d462c46b1860a20622f4c39313d6131e48a84c712a2133479a85e88d4f0e4c4f5891512a213342f486790d7a24843c6469b8cd619645728cd10f41198636182730be20e5c48a814f0b76198420545b394fa38642d98f348d2b16ec2168a130c4519862238e588c1f19f443e460d82e22daa2fec8ab0aef00942bb4317850616f41d28753062e1d522f5c283116117a636185f1081616ee26d8cde8b3724544a884cd098e2e822bbc17112ae15d61d386291db915c61d38755137a2b92012c121004a22d22a2ca3b0bae372a272c2b51625009619d802487db1ce437b86b087170c7417d436f910a0d7c437434f9cbe1e8a0b0c58d0b3a369c47a403f86be21da012c02502c200fc42742a38ba6139451a403f86ba195c23f8351007e29843d189310546321c5168283069e3252151ca610f5a1d6c15d81210c962d3c238844f0da23864363838b09e6012c1a782a301520bec1f6830517fe17a420587ef0da6166c402403f8c9604845a7847106ba113c01f836f0d8e1b142798545146617e41f680a905450fb615d82fb0602) (q (ReplayFast.packedGroup 6 0x7ea4ebc4bf0d192746261868c939f29dc05f830b1c2127260f585868423084443149c3891e120a4dcc07d1af5267e2478d9a89f710d427d499d83e216123c0c5f9070a1b2a2b9c5730f011de62b98778915f15cc63847498ae61d22380c701115d08fe11f88ae932f3ce445745458a8a22ba4c8cd5b115d263e63c88ae92fb375c45749799ac222ba4bbcadf115d25c62b98d8c92d732b4457496798ce22ba3c7c78f115d258e73388ae92bb15cc6d44959938622ba3b3c767115d255e5a488ae92ab39d445747e78fce22ba4a8ca41115d1e663cc88ae837706ec45741db83b622ba4a5cbb1115d251653688ae8cbb19744574937949222ba497cd3d115d248670a88ae922f307445742d38ae60b4a48ac9b9115d0bce17988ae9227378c457490f95ce22ba485c963115d242655b88ae920b30b44574903949622ba47fcd2f115d23d64c788ae91cf264445748e596c622ba105c20b115d238e60188ae91ab2f1c45740e781ce22ba466cf29115d232659b88ae917f2eac45748bb951e22ba116c22d115d223e55888ae911337ec45748859a5a22ba439c5731b0d21be62088ae90b7367445748579b8622ba422cdc7115d210e4b588ae908332e4457483d9b7e22ba41dcbbb115d20de6a088ae9063339c457482f9d2622ba416ccff115d209e68c88ae904b33cc4574821974e22ba407c57312ed13c627888ae900f2b14457480395a222ba3fcca1f115d1fd651788ae83eb07d445741f983f222ba0f7c1ef115d15fe2bf88ae83d707ac45741f783ee22ba1eec3dd115d17de2fb88ae8bff17fc45745fb8bf622ba2f7c5ef115d15e62bc88ae8aa7154c45741f183e222ba0ffc57303fd07f62b981fc840315cc10045898b1222ba2c3c587115d160e2c188ae8b0b161445745818b0222ba3f8c573120917d62fa88ae8af715ec45745578ae6155a2a8c551115d152e2a588ae87c715cc1f146058ae618121f0c57307c11fbe48788ae8f9f170430e47b383a6153462347a78cd63bda3cbc4c5128915be0ea856e8dc31b845a34791893a35523c6c035062a08a229cc4970a710a1e1438dba8f0700840b881788f0310d402586251c4a11fa3bec0291c7915de0f485768ef31b7415385cd0c3e191c05b8a1712e631341e18605175a04c42038de108fe022407447718882124423447618c9a01ec04c82dd140224942b387bd1cf91d761e5849d14091d5e3678a348e9b19b44ee473f8b7230aa39dca1712e603e2397c08717c91cae5ad89a88e5311b43da83d88bd313cc1ae85e88e4f0dbc1a98cbc807b009401e425f8cd22fec12f87b68e4b0e6c67547218c9a293a20bc03509220c3405f892e87b70084223848315ba142c00e411b896a046a00ac015082e0f6a38fc0ad00422fa238dc02119551c1e0e78e6a8e032b9c5a44487889202e424346f59c22384a378cebd0f8e254c70146d381ba01a46ae46bf8d2a0b52353cc9315e6282234dc371175d19f63368d0c8c2309ac2db460f8cd61bea23cc47907bd0cde19b87f88c0319fc66a45b58b7a1a3a2d7c4350c4915f62208645057e32d209ac7310f6e04d416a437585860be209fc375064604fc3564561856e25b2292c16d075913f672487ae89030aec1828a8a8843339465e4327864e09ac11a437392321e8c570425b86e60c8412d86aa8747101420485e2848f091c19543798f561e140b8852102861c1c3bc87a312a61e8458384fd0cae1c1c3a6868b0cd6242c1bc436f82e2130c1a98bc11b76095c1b787a10f461eac58389530f0a2e144b88525028601643838b010ef23cc21b7c3531b76095c2618bc102e219945308629170636dc3df81430f0a149402c87b286a71d4c3aa8953137a2e0c332433d9d0a03fa0a9c28102a504ce70d8132862f0aec1828e8685371a2c347866b1b7108fe4d58a1e835b051c064416f8ac219120a9c66b0f421eb43d187470eb6254c1908137074a1a24129823f0e5904e60c889730039048615d830305f1031e4338421106a1b2406383a1062e1bac090829b0cb21994240836906ce0d7c3d6899502de181c22084710d4a22ac43e8707109e19f43bc8de9098e13f43fd88ad02a61934725854b17dd048618b86590cca1eb43ad8121199a04e46424121862e04840b88c87066e0dba090c35f06ba194418b8441019e21f433e82bd0c8a0484247833d06a626c423d832b0d9a06b42da85f9046d0cf623c833d07c10d4e1af86590cca21f43d587850882122c27988ab12e217b2090c6510cfa110415e86450cb219943d686f9019e048405489b101aa0cac03d81ad0b6a11a468e826d08262f6c20541219392048445783e11b66211a090c12113921104328867d057a19143b8857d12d635844d4840b0826347218bc6d5091a141432c86650f461ea44a9879506a6056c45885bd0d121a3c33384bd0a82107c18b835d07461842063c0c710cd166e0b882830b7a05e43148b0c884319642104423921a22a20b7c16f1339031e0638423106a196433287ad0eb60fb44554423906a1964332848106be183c21144818f5a1d6c66688aa8847181c1ae86c50d8e17d4279829b02a70da432c86650f5a1d6c0a987ab0f0a2a1445782811156148c38087610b2a108a1a9c65902f222c209cc353066e2212063c8b30d92031c09c88668843108445443538cd60ae41af896682a7) (ReplayFast.packedGroup 6 0x29f25d2c031106d23ee1e5864d11f52e0e2188942957f10c424983dd12862e0c2a484010b62003a4e1cae11169250e687819503022afa16cc64d19660b6247dcc6d159a102c3ddc44309921eea478c3cb1e5a2b345d2442f88820f7421789c2914723ec0128cb1004a228c478834510c123c60408b4f0b2e167c47885cd1996152c25e894297530aec32247cf8bde1f3a59cc441167115f64bc857c974b134c5cfc4c908152e563b8898306792b0632b8a1b94de2aba4fec5010815250e32385690362250a41cc03d10a6220440e89fd107124fe0598b9f112102ce1a280b30ce619d4205884f069619dc49f8b9503621a4448c87a31582286c65d80830b4e2c4c15b887e96ab10b42a44a1b8b2e1fb2348c2d505ba0adc5d240b3816620622eec001000a0762059c34514ce177431c8647193a1a4450d80b3109d286e2ee8639054e2d546e440b386962e540d8893f169e19dc333863917522ebc45b87fd10d221fc4608083143616440598730975f168c4584ba9972a073c0df800706122ea44608595175b25540f88b4507bd2ea633886730c7a0c245d4837f0c0616445d5c1f112292ea62c88956974f04c47524ba59102020c3fb4ba1809a317a5cfc93f169e2e6e01e88a6972b18e43238a670bae15a25c8c03d112124fe339867515ea24fa4cdc11d014524fe31c899b1b9112e649f8a60896712c425944b7896e12e43224b8f804a1f725c6c4bf0b692e2e21981950a8d2e16249848297070f7424983f887530aec0e683a903e20ec41104b7b839a23625b4c4970a0e013c1d5843308012d8e247863312f22d7e1ee8845160a3d32217c431093213fc1ee8845085d2d6e25484b108c9256e220895a969310b4269853e968f10dc52f4a6d893229b259fc54b15252ce61ee89c2966f150c031853e948f291c45585c30d452cce218862696630194234851509a90ffe2008c9107fd2b8e29f85490296065455fc04f157a17dc3124ab7893e064c2a446638cc611ca3bcc3150ef1096e336825a827f19b409f4a8987423032305c4050c15039618a80e4950312745444a478932291a0aec04902b9299618a8ab691c3125c53242a5831e0a9233ec65f0cf91d3632f874c8b7710a42dd48ab89322afa3c0c6d70f0104e602581388dc71274470401d8dba007228dc51b0dc51b9e28d86e68943146c25044a38a36128a0ccc51b0331066e28d819a89db146c27644e98a3613a2273c51b09cd129e28d84a68dd3146c37446eb8a361baa21dc51b087510fe28d843e8873146c21c45158a361452289c51b0a25145e28d85168a8f151c45545418a8222aa2a1c543115514fe29f88aa8a9315244554191832222aa0cac195115505ee0bd88aa82ff05fc4554181830222aa27fc4ff1155133626688aa8997132c45544c9899222aa0c9c193115514c629888aa891b12344554495892a22aa249c4931155127e24f88aa8a5f14bc45545358a6a22aa29ec53d115510de21b88aa8a6714cc455453b8a7622aa219c433115510c621888aa8a5b14b445545298a5222aa283c5071155142628488aa8a07140c45545018a0222aa282c505115514ae29588aa885b10b445544d389a622aa26dc4db1155136626c88aa8dab1b5445544d789ae22aa0c3c1871155062e0c588aa89bb137445545278a4e22aa29bc5371155126e24d88aa89ab135445546db8db622aa368c6d111551b6636c88aa831b06344554499893222aa4dcc4191af1263e2f78ae2803b1b3c36d801c8fdb191c2eb882e8e430f742c241b3854e2a02059c371131d007644888b5003a22ac0d98171004219943d686f90eb61e845838e37199a28b412b836b0ff637fc4dc807d08e2036c02a80b2803b007445988b5115606cc0b880210cca1eb43ad8f05138906ce0108be2803b008400e87dd171622ac01086650f46254c3d689950eb61e84583889102e228b430687ed0d0a22d438d8dff040e2f041b58aad10fa110415984bd10ce376c6858de70486206445682dd0c9a01ec72581b30e422f9c00347ed80421994010801d11561e8c4a987fb1bd2380c3f64b25879612745004a17800a000c05140e592e607b40728a16962b0f746cc4b0d861a2c2605b892895ff09c41004ae7858e3ba256fc2bb060a0b9a56ec2bb06060b9a568c2bf037a0c3c1734acb8bce1622562c1f7035d2b0e15c860e956f063c6a74951893a2542558c2631e7d2a8e0178228952f0aec1838de102620bea1a6c2c306992a3e4a98de512dd2a2e3d687a3132a254c6f3470183e20c241538ba502621c02209c413081e100a544c3cb0c9a324c3c881bf039e0f8c0038441011211aa543ce29009d2a0618a8b9488bb19341e58d3708ba11b253fc54b0c8929f605d86f494eb11144d5845c94db08fc047895087830c441e04a6587ba121a531c5cd1059097618382bb04b9293e2488f16949b17d43614a4b891e1fd2524c54f1dd9291e32489391b4129161e58840948319cc2a885ef0b6d28ee2e38aca946f1b7415385c30bde187a353c49d0d4d28ce36e8b8c945f154c1628644943f01ec57b4417882e0f846f54a0b80fa3cca504c6c50d86187c50a8157150609944f583968fdf07c448787ef05fa007c6464a058c8e171c51a49f9815a2a724fac1f7104e2d7c17c49f181361dc2152c2a51415177e11e85de93bb110432249db84c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39409c8007039e1df4112827705522b3c14a885101763c1c3fe814f01f2056c516414f8132006445b81750ad62a344628aed0c32140c4f58e16827316542c888c10b1a22f418680e50026224c32a8b7b058e02dc428813902ea23145848a3d10fe2b3c11481b1143504e62ca858d117a2dec42880b7058e164446080e50caa0c3420b808913da22e407c814514c22b3c3d68229044e26540d881ed155e013c43f8b0d02710396042801311260c34014802f000e2dec16380b710a225a446280e50362085417f835d02ea02244f68105029e013c1c4887f056e19b419187c5155d03960178029010a001c1638969118a004c4498175016e0b1c04489ed16e200bc18680e5029e295c1104175807a22da072c2c7061a2b3c10c8e60810b0c3416281e90aee3984567401391c603940098035010a06fc106408581ca004c0ba80b7001a001a009c013061a2fd2009c01301ca07b404281e9016e33846604013810a0bdc05f80bb016e004c186844f01ca084c0f4889903da013c47183e30706001c0e787f08707314427d84a082bf0e0c45a4085810a0e0c09880e5077e084c47183b505ca057c2c8885d0ae61654428440f97761a8a0afc085077e004c47180e502be103c0e4834908a71634477440f877e03941728013089e07a4186808516ca2f541bd80170426238c50383590ef20fee2c888b082bf0394172837b03d21a145448b6506b102161df830d02be3404042415f81ca005c0f489a4810b03941df81ed12e60c3410982e50786004c4718b3b010a057c42a83fb19a2314446a885087f721846c2859110be1b7442e4085861a2cec0f6897301ca084c1e181e911c602145b283fb0b221b7440443fb900227cc406408581ca084c18681ed12e6005c0f48cd118a2235400380850ff9057e1868b3b01ca0efc0f6897304260f0c03d801311c6057c6688c510dbe23544618bb51189057e0d884c102be146c19984530ed6265414985911115057e36e88b50982312c46e84f51dc1004e1868a0f12e632d42078013000e2a5c16380b710a60efc0808d0100f602143ff83fb02be0bfa1fdc8d311c6195407281b106f6220415b82930cda30c20afc0e504260c3468081b111c60ba459d83c3118e2c3c469807b0caa0e842c884f5119e1b7446886f11c06130c70387c104be05ac0af899505260dda009c40f141e25cc07288e3061a073c00d801700260efc66080bb017e106c02783e3044e1ec417b8b030a76128427d83fa881f32d407288e3081e1cec0e7820c996b0394186819d1be22972532c3811bdd1cee39d8006881f238c20b83e30e76283c4b9830d093a2b1c6ec8007083629721fdc3e30036005c1fd88cf0b16232a1fdc49d0dc632d453283fb081e10fa65ac1930936040a39dc0b701120efe186873a85270adc16d417581ca0c3410a802f02620bfa072c293061a03940ba82fb076208a2072ccb501ca0efc186802f043234e2668c035093e0402149ccb503da0efc1494cb5877e0c346f88cb4852702ec17b8b03009d039614980e4998325cc1868a6515b203f265cc4c30d1d2c3e62886df19710efe1da83bf02ea0c34114802f161d32fe25485129973340428d849b0b22233a0bac30d02ea08a40ba86370c82238c186841b02fa02ec07c8f0d0ada0a9c3f8491794ee20da471c917061a238c017890f106d32d6186821f01ca00bc69c48d5861a1da42ca8955128a2eac46a82f312ae0f7c01782731a2d287e50f82dc890712342208482995f06440bf804e995b00942278b4f127e009a655c44f00790d5611e8354994b04ac0cb4a838d861b1c4f58a8304e6172a64ec1910866151a64ac28104f21c12649c55303d61c82648c2b5191b19644a7829e990f3b042a184310949321624c8c7d886215225a9c405085a2d4c7604c79893613544c14aab893e2aaa63ac4310c390cde63a832d066d31d668a887a85270a4c4b949c98a962bcc4e4800698e3073c5914c6b8cb237ca634c345102d319e19c834510f51e4642987d5102221443c8885895ff297457f4c59806a127408149df8cb231644ef4c5f8dba2c7262cc4710cb2383a628cd0f03260f0a4f4cd0f13d10236160808c989f12445644c4d803a1ba2624c57f0c41023e3288001000a023c65a846d09320f6229ecd0f0a79311e2df868e96ff0d7c15c8b7e988b07346594c41923a248a619c431080530b629c80bf02722842614c35f0ae1294e0f78a5292130aec0f88e611211309e15f82e6844b07343278313000600a43be825d044a0a541004c239dba3bea54bc087016e2a5a610c1b11c3d2dee327831316f5307632484d50d45251646a80b7128930660c5804e9807159c206861c97ff14045264aa39546013a5fec2a90ae52fe615d8c2697b30a9c5ec4bf789b21a8a5f2c3df0b012f8e32781d310592f862fb85f5073907160e2830503e20a74110436386c635b2241c50509052f6e1ee8b0497a3124c29f4b9d8ca62e725e6c181032a013a5e4c4ff0a7d2c7649f8cca93cb152c0e6864f13ca2c725e3c43108012f0e025843a8a7b10dc29e8d38977b2b3c3124bb389862eca5ddc4cb177313642054bb1927e191c36d894a96d3263c45fc4cb0815067e2a585ef19662b342e0867f0b6e22fc2ee819f11310ac615885468913127c05f828b07ba12240fc8b6891f7152c47d4a7d8092) (ReplayFast.packedGroup 6 0x1fac47e89df16e210c446887cf17d60cec636840b17ea304e218849f12862ed4603c4a90a8d2fae21887cf11a2127c5fc8943176a151c25e84f309522fac19a4bfd83c2152c0ef899717922f8c47e89df1a1e2dc45fcc8a717eb00f44504be383c2152c0ef899717921b6c4ef88b49297152c14588431186191c49f8a631082006c3cd801d10a2023467c479b9082191c58e879b12952f562cf88ac9793167c45685a7114a07842a581df0e4222a206bc0ad01ad2f1e27a8c72976b10c455b4bb38cd2059c27a8e04975b0ad45d94ba39a1e250c3138ec10a062af25c9c5bd1a052dc624c88fa96d72f8c41a4b65838220d25a2cd8f1e12110c50647358e6a2aba5a1c0250fc925964b28834962f154c003460f8042183a587c7e3004a231a39bc2b70e6d2c360e488348fd3297410043358816136419a42f385e6255a27bc4f70fd12c2621886d50a7d2c0e657854695b721642ce885095a70ae41b88aa4948f10c45e48a469327192426a8d910a0a1b444c983e90a7d2a6e6038834929724fc4a5456f8ade20d2464cbad03e2232254bc9e118390a8615088349467137c519432f865e20d253fc2650d8929c6136823504d2160a1a4c34910691a6e220869a94cf299c60e4173891a264a0b1c163150a35bc1408b5882c7058c0b98b5894131dcc45a483d907a17d430f8abd14111a6e246869a94af05ec60c4a3d995e15224ffc08d136510ee4ff843a81ff03f474180fe946b18fc22289ab0ad1288e324863b0ce619d47a6846c943b24fc53b8f2b0fe5286e0df87f4941f231c4ef886a8f9b13cc76045739092277c42a411b812a19242718573030e126c63c811b0f9a2a6a4f9c48d14e127ae1a58890934b11b44d2846693b319dc49f8886934b1104253497185720dc4336832319361d3238cc4c30e3125a62208b1500ca1ff24aec651079a02842354151896a054428949298796240a482c6071066187a474c6dd09aa2e0c642441188821042471c441091a11a23ddc4990f75237e04d831318b123561898e1e884b0094013405980b2109227ec66b0c9a19943d184fd1117254c4c5488189862efa430c6d11e3120ae2a782c90c89203631b8d749013007458e4805927e1fca0d3c49f0096069a400c147009d0efe0f883be8fff343c59947fd8882123c3e247818dae1e045e68ec089fb1e8c4a987ad132a2abc4af8a23036201ec25e84fc8e57191c36884dd146917f61e584411e5a11ac25e807b0bf91ca622084450ca20aec182891105ce026c39541a98576194432284d50da230740d489a912ba157c23641a98ca20aec00280030a9e06a44ec82e30e511fde0fb85530e411fd62a78a208fe7191c53f47c587ba1fd44c981550a291ec60ab8cbe8ef3133c33a84431aad1cee2678ad28d7313546ab4573830e126c26b85428acb1b744b8453b8806123c1f1451b9a1e2f341e1421f82620ed45fe415d886a057201cc30905fe0f0c0d68195028e000400281dd043e362c01c44a1829a12ea20bc5031d810efe18483810262106c5d143838aa216da18bc29d1c3d0866280821589963b02105c597132e30e20d3c04f075606445c9810083470c1c15d8ea6807702ec18382bb019e068c0d3803b05f5069e328864f004d00ee0d1803b01362e6a01dc149034600ec05d83070576033c17388e901f203f4015849d19f2009a0d1c30717f222d201dc30717f202ec02482bb0002021c0d380f901fa00ec24b849f093a0bec1ae8b9b1056237c32b86650f5a1d6c0d18cbd1a11069e0248a10829f00d424f8bc6810b13ec00d8d7680c70c3445480bf143a018c24b808507c207c45a2820b000d02164548063029e0c340428b44829f22a405f830d143a053c003416f856e2c4a0a7c8a9017e018c24881a7042a0c34014816f1e0e053c0ad816d01f21ffc03d8097007a1fcc406892916260adc3fb416f915200a403184910432085418680cf03da0e4c132821f039e009c45a414f9152018c24888a7042a08641ae816f029e1fcc0108b6a829f22a403184970ffa053c2ce880482df22a4031849702de229217bc2bb0ecd05be0d38215151a22a40318491007a02fc0b7848b04320c3417b88610d8216540f885890c822c5a17bc2bb0b2a1d9a0b7c8a900c6190c1868b17010b07c424b808480c70c3445480bf143a0e0c0318487000d018e1c188a9061a0c5c58b81f105ee02fc50880631e2e03b410c8a13143a0f840038449176e19546168adb0d721b040b786250fe10e0e454830d062e0bdc78b80ed0432284c00b8228862f086445480bf061a0bd46a642f7843222a405f830d0202384401a802f14ee2c5c0f681f1062e013a0d3c219115202fc1868495034e29dc58b81ed03e20bdc508804f19a20c5e0ab83e118250bde01781910201069e4548495043202fc1868e11034e064417a8a10843322a405f830d1676190c10c849514ee121470885070322316a10cc8a9017e24142c68219115202fc4828417061a0bfc0f68b3b0c6e19046e980350a722d0c53b8c7110b2201454688ca843322a405f808512090856009889082df08a4201856502dd084e3288ade82eb31c4003411f8f5a26543ad87a10e8e3c140ba811f12bd071e01e88c682eb19b41b28cc4829f025c32783168273194418b40e58052071a042c65500260c342c885950b1a230444988bd010a)) (q (ReplayFast.packedGroup 6 0x6a64488cd10db61d5c0d4802504121f720d4ccd10eae1b6c0d4820983222eec76041a98eae1b6c0d48209114d06a6668804b0ce21b6c52687570ba63324205821914ae06a445383290e9d06a6338892d114e120c24c844303520d52668c757177619c436d8a831d811d5e33886db0be21d5c3614ccf9792224a587c59511491d5e2f88756942b2c3c44b47578db619c428485c3199e1d5c31985b70d8a09ac50a804e999f170c36d85290c3933162cb8828866b047419a4b1985c222a223dc10301f211ec6d7400d8c6e19040068b189983213476688a0997f008432f8848996b00846674c9b916a31ce013889098b7206c2ce8822813f027c3fd4c238e42207a3aec09b1b1e3bc43ae40ff816e03fa588c441091e363a317c3cb0f7618ba0a9cb1106be0ae432c8c2302a6199262cc0fd1c0203e261fcabd18a126fe32789be8bab1b6c2ea8c1c97ff2ffc45a4b0b93be207a4d3c1b716160b6c39c86f708b6269c5da4b0b9616167440d4b0b802613945854c39987222d21ffc497006a21141ee83db07fd30e62ac844f185b109444847e98106038a206c1870ff503d626a8c1d14ce315407a840d0fd130662a48e8b0a8d303625e84c308ce025604a87fa98070d1c3fd48c589962312472c3cf11c91a9e32683cb0d4e02242228d7297fb25cc08048f5804219923a2c9550a9623d4579874497cf135c3fd4b93856e19ac5c94bdd8d661fea0c6c18d0ff52b763f588dd1abe2232569c22b15a50c9e32b85bf188106ae0d58326948f0afc5f3483b8b2a20ea513c3cb0c9a127404d8a27148d264e3268bdd15b9109e24e84268907120c246899307c12fd625e8eb30b412fae3688c1c97cb17444164be38882292a0e4c29903912f0e64988e1000d025e04b802902052a6e32986690bce17dc355835d0a351fce22487f28f2b14043ca472f860e1cba0d3c049034d26366878bb48e4b2f0c310462f96ca1c92093c1270c5d1fbe15383090fdd23c62a48ec109fe1292084c10902b120be24c84310c9a0f2c7a187bb11e22b3420583e30b9e20ba478c64d11e111962f3898c87b3119478f83d9080a10b45a48d830a9128062e88a9b0ace3a8400b8a0084131a9474e8208979f1fac01288d097931f7c01288b68fd303bc2a4447f8fd2089a042c04908fe13ec0428e3288c7118c00c8d94968716342cc81c5116129c6432886b004a1f5a41ac8cb1686226a0e0c1c1106907260e4883481cb039441a423d847a29c218bc317106900e611e803897432f3c41a41c5838a20d241cc23d10712dc611e8ba096d330fc41a45dd847a17720ddc1bb106908b61168834910b221441a4937926e20d2466c8cd10692d9e6de8834864f08f419343a3847a0e8a14dc23d0535091e1238834845f08bc41a40c7847a031a146c28d10691af635e883484b308f412c4047808e20d23f3c7e71069242e485883487370e6c41a4b27964e20d257ccaf910690a3e147883496c3303441a426d847a09b25a5c23d169528fe51f8834940f08f4503424d849a20d2148c2911069010e11e8042846308c441a45e1847a1782124c249106917262e488348bc708f42f14299853220d20ecc23d03b1010611e8040855b08f415642af847a0aba11bc23d046d08d611e8234847308f411c45db8bb620d20eec23d03b908ee11e823a86af08f41ab4359847a0d622e2c5c510690946128883483a3074441a41d583aa20d2122c24510690a7614e8834868f0d1c41a435b847a0d6a592c4950a85093e1278be495130ae40b449598cd622022aac64112b108be2aa822e84672a2441a41e78aaa079c11981ae96470c54026817d16ad2606248844113012b1e1ee8c9311c22b1c0034b1b80c6207c5e288149607026c4714a7986be29e2080c10100d2040a1a0c341106907061cd81c09453193431f8d891649070632687af179e07045144acb8862127c36d84d50136321429f806502fe1462392c7251069291e188809b13562d9a4cbc4d50c92110452342ef87ba161443781df0bce0bba4c6c1df0b0d23f64a487c31d6a1aac0ef8aca91a726ec382c2c70c890d8677c836306c209f438248c589fe150a1dfc3bf05e51ea627f844718ca12ec2a1818102291e5601086650f521e543d6875b050605e4480815b06ba3b04365841f1c71228e324873a843f087c1df425384a61cb2412c64f039a2d82405c5cf1805074e0e988348feb19444ee47b383ae2c8a3bac7b310691d16220844513760f7c58d87f48ba3174441a47098c92126426a8e6485d710c458142098816192426f8756839307243c640818b3e020445641e189b22da2040c5a5116207842a581df132e020445a8bc90cb22b943d087a3160e11dc334865905d61c22040c1e10a962f2423885a703be02047ad88c307be265c2c388c50bde277c36d879a8103169404088b081af01b4166408183c2152c5e481df132e2fac0408be311fa277c6878b71114e0094450408197d607842a581df132e2f2410488a311fa277c5b8843111a21f3c01288a11286020425e80d700fe202c19ac4cd0669035e22a898d01ad020646880251142033c2388c8709e61dec3ba86f90e8a035c4128081111a0cb442f48a383c2152c0ef8997179216944208bf50796228c4694beb83c2152c0ef89971792167c5fe8beb116a2fd658e89df10862eea5f5c54b0cb2) (ReplayFast.packedGroup 6 0x32a047c0cf028a023c0cb81e1114e2cdc2128493019505ee05980cf00221b6c26583510ff606a445a8653163a05ec0f088a7084a01fc6338897030e13cc643815b049a085c39e8a70849b167c40c42178576004433a84cb0166033c0c384f302f61b6c643820f163a06a445a81e10b1a1d9a107c1ad1c36112c25d41878352004436d84cb163a22d4059817b114e109444b83510ff601fc32986f30ede11ca0bdc0b3019e1b6c00884cb0c960d443fd83390d5e06a445a8b1d02f610c4642849902b614fc38884f30a060b8c1728197009635dc40c8dad0ca6342c3a887c311ee21f20bdc8b50ca605ec44d888706ca18220bdc8b511222b843d6875b192e167443f40b38c961b6c00884cb163a06a43ee80b30886126c5818acb07b102ce00886db099606a445a8b1d18e5009e0d488b50db600442658b1d01660784013817b0b3a224c07a8431082e2b3a0bdc8b5028f109445340b381661b6c00884cb163a06a445a802704ee1014533861b1d82140c56780f515c20ab43d681650eb61fec1d2833f06ca046e66c88148167009c36d801109962c7433a87dd00c2110c24d8c850d71018636d801109962c7426c402780c2284c0d488b50db600442658b1d0cea02cc1a880270fba16240cb8145028e052c25d874f0c86111c453842518ce225c08d86ff10c9046e45a866d14f20a12013c0110db6132c059864b035222d458e8caf052a2064013811b01361c4208dc59f03c1009e067849b093e078401380cb8b3a224a059ca13035222d436d801109962c7405980cf195e061c148826104ce098c1aa80cb093603de0f0802718722252065c6db0022132c58e8675035222d4065832b096a14fc218877909b1032e58e86410c6e190c5288f1f03c216342c140b38db600442658b1d0cea06a445a80b3019605140a5853f0976186c31a86a281970184567810b032e0cfc0958065107203d2059c0611426004426586750a6202cc0658acf032e013c18e812504c612ec17f8447089606b207ac89b0b3e205a065ca13028a051c25d8643042e0bea059c531035222d43ee86db0022132c58e815b04ee0ab444d884d10ca167c40b8acf0b3a05140bd88930e9e1fec2498e09041e225a008c1a9116a1b6c05986530ce22aec43984d50c92120c5338c1d085a18e431d86770da609dc28c815b00c203d407b87dd0196046c0088a2d13d50046030815b04ee101c10486490ff6065c0268145002211b44f683d3000e0934357829d055a213444988170d2a282a156c653145909361aa8b4b055a06f40d7c1eb035d0046230841d049a0044020411b8a7e31540a58ca481ef146436980b315761b6c4398c1d0cee1354241883d0936046c6578c550522026c1aa40f58da614640308a1301662aec43984d50db6082433886a90e86200407b80f49003162418e474394262b3c0a3896a8d530be417d81f91001162603086af06a20ab402681968a331b4c0d480b315761b6c4398c1d0cee199c31c84d514ce10b410484830ce21524760849b091a13cc23c85190fba2d4c026804902aa16244ce82fb055a1abc18e4589916a1aa42c481df11961d0a354c8b50ca6179c6a486a8919737f4433474390f6225c4328a790e851b4e36d8abb10e6299c21686268197051c36988e301951cf60568a7905721cf2439c0b3107a1362338c671107b1b6c05981a9116a2c7426a87819722229a3abcc2d114d19c633885c30db602cc2038a6709b119c610680b30db6102c2e9848309b306a445a81e11872229a241c8ab18390ca6657849516ad078644d8425119502ce1d081a90db6181c2418623016616342cb880f0be61764634881d102210c458e864710e60ccc1a584bd196620543fd81b1056e020c49a40b38906188c36d81e10c8e02cc2a28bb10652102a0f0c4830ce213640f0859f0b3a102c194881a83c31b6c0f0882308623d7a338c4830c463b1c0d486db0c0e19c42ec882304123d7c1a2843117060ca455f8bb510b23b04313840b16a6235c3ee84f30a3205541dc812705f621c2338c4830c463b1c0d486db0b3e16741a2881b1dae10c45c18329157e2ed4760840b16a6207c3ee84f30a3205542e9862704120ee417d81271025188e36d84d5163a17cc47486119ebe316a2f9c58d0b2e208a241c6db0c0e120c26a8b1d0be616542c685d9043222f22f9c6db054e28dc55a85f289072aec2418a37054e1b6c2f9c627085a102a241c2a70db6181c2ca858d0bb2086431388bd085a120c20543298db60ca229ac1d90ad114be2f986108907170c203854d0c8e03a2194c431131d08661538b32841318dc31e86a283531d5c10c85d313fa120c0d486db0f022d1c104421986520862241c75717750ca60d4843714be19c436d82090a122a1a10cc6db03520ca460486db03522f3410c8757009e14245dc878086530a5c60a41a98ce21b6c0d48483065213642168b550a5e14d457d86268b1f205c012881c8a6b17e453f86228a5f06a433886db0a862cdc54144838ba60ca60d487570906102c28084cb0651120e3ab89fd17762c220d4c7570352140455a86db0ce206a42938ccb0a5e2fac24188350b1a23fa241c6db0ce220f436d8671093e06a42938ccb041906a60d484310a6a0ca645286db0ce2332c526858f1159082633886c6835319c436d81a90d8d023e19c808f0229))) (q (q (ReplayFast.packedGroup 6 0x321a00fc0cb00c2028c01c80110db6132c58e801f01ba321c281804f041a039e2fb861e81bb032c03080a30fba009c1a280dd0ff603b40ad83bb01ce213c03b87390e2e1bdc06a845701dd039e00886750db6132c10480cb01460bec10785330c4d007e065803900221b6c265802706922c7420480f502b606045e683bb003e083407385f703f2023e11d8274803f032c03081a9116a028c3ee803900221b6c2658027068a03743fd80ed163a213c10680770d2a1cc45ba8949003e023c2cf859d14a6206a07ac03901960f7c03080a3094a004436d84cb004e0d1458e8549190e0f0c30a8503009e08342c381ef03f20c6a065c03901ba1fec0d488b501461f7400886750db6132c0138345163a13fc22384bb020a032c19980f68197009c19980cb004e03d430d8011099619d401c80dd0db62c743d4853d0612184207ac011099600e436d8b1d0c2200e405180dd002213fc22384cb0cea12ec36d86a3004e0ccc07a83e10412032c21b81050ff606a445a87dd068a2c744f4857f1042013c064814d060203de56d80770d2a1cc43a380f7110e21c43368a9081ef21f42ce866d13aa0c8a07ac48b04c226c2065c6db007200442658061014623c40138b1d041a250a01cc01109961b6c218803909fe2f4201cc0110db6132c0138b1d007208642f98431004e00442658ba2807316e406580f50862028c00886db0996009c1a28349163a06a41538701043e15940f6803881eb004436d84cb004e0d1403080a30fba03743fd80ed06922c7407a87130e2a2c1c48c80f71092038c43840f78862004436d84cb004e0d1403080a30fba03743fd80ed163a24ec42c88550b1a1dec5c187cc81eb009c1a2806101461f7406e87fb01da03d442984e510d503d6013843100221b6c265834500c206a445a80a30fba03743fd80ed0ca60d2458e80f70212212443887e90b1a1cc45c18b071d8213cc07a8cdc821302b406a815b1d8213cc0b0877a81ef009c00886db09960d1406e87fb06922c7442a886d11ae27ec0db855c81eb02b442480f710e103be46380ad10d503b603f807d10a5032e051806100221b6c2658027163a032c64385f31705032e0d488b501461f7436d801109962c74013834500c23b1c32984f30666032a06ec34b004d032e4568ed70b3e205440f876d1875028e013834b01461fea064c5031331028e0138345109e1b6c00884cb004e2ed40308349163a028c199887d056e3d7c2ce88b70167020c4d340a38022132c36d8b1d1159018601386db0022132c58e8061176a126c3bc406180c2192436d801109962c74202848d132e256a030c027068a1f740308499109e1b6c00884cb163a009c0d488b506660d2c3fd807700fa1cc439c89490e2e083431187ef011e21f42ce886911720dc475d408f910e235c4fc887080c31b6c00884cb163a009c1a2834b0886192420487790e223c7c2188c85142e028c29f8b8300da155c2594027811e213c44880110db601842028a671992110c32484cb163a009c3ee849b13061de43888f1f000e321403d80ef01da056c0bf8a4317da2062013c1a9116a22440088061004e219c33a844309960ad41b58a3919222b8458987fb0f4201ec19f87470f8627cc4b88882804f018401386db0022132c58e84990166032c44d40b380221b6c2658b1d108e037400886db09962c7405980270192126c04780f50212016a064c49b0886101470d80c90a061d3a084c027035222d424d87dd0db600442658ae10f5a1d6c059849907be10145338cc906ba0e9c1d2815b02ca09fc3fd833f103207c42c38615082e2f8207ac011088619d43248a2f0166009c24c83df0db610145338cc90936023c2658b1d0c820b0c163899d06aa001c18e809d08da227408480f505ea1612084c1ad026503d617f81f9009e295c281810881bb009c0d488b509361f7436d801109962c740478ae10f5a1d6c3d087c3016612641ef8675080a299c66484430ca6012421b80dd1d8213cc47b8847019203d402d86410586267408d40f58092012c1ae839d074e0cfc37740c98936322406480010e11037657087ad0eb6056c298820f03160e9c1aa835d0586211c02dc96b0715009e36d801109962c740d488b5011e009c33a8409080a037406780610c92110c53387790e223c7c6648431190a29dc29f815b025613cc28184b506aa285c0cb81dd0096016c11b832b06ba03d41d387510f86323c31240f59136163407a81f1044503de3b687e881bb06a436d801109962c743ee8113096203745b98c9a81bb004408984b10a061f74059808f03521b6c2658b1d0cea03dc2188c19195e326c32489830baa1c4478f838901ba03bc0f9800681ef22d458e80f6822706a445a86db0022132c58e853f086203de3bc80f68167004427f844701661f7405f8495090902ce00884cb03521b6c58e81130166004426584ff0cea111c25d86db024a150a089c0cf0022132c27f8675088e12ec36d81130a8605140bd4113835222d436d801109962c740898649042d044e0678011099613fc33a84470976023c0d486db163a1a8c6648355022605ec059c493016505ee2a18b37032d02ce45a848d030d023e0d488b50db600442658b1d0166023c0bd42618916398c0628114811f132c27f8675088e12ec1a88405011e231424682178926061e0f088a7084a) (ReplayFast.packedGroup 6 0x2c1c3068171145a095c1b787fb027a22b401288a7021e22a46ff84f7121a09bc1e584fd10fa2c041408dda84df22d445283df1075043e01086650f561e143d189530f4205c451682770c1a0dbc3fd813d115a009445386850742110413a88a504de22d43738207155a2f0438d82b30b7212f443e8b6d0c9a189c20f852309e616540878af5120509d632683cb1e5a2c44566807b17e909be01288a7027a22b432686850b4e165440c890b0bea2eac0634269804219a437d8134827b008433287ad0f461d6c4ca86f912a6379c2cc8269056e21f413782dd036a38740b28edb075a036c09d8257027909be15b887d00fa3872134c0210cca1e8c3d6899512a6379c3d08b130df601f43358e5684c711dc45442618a0a22d212dcad1000d08ee03e89eb0ff5041e12d81070645088e21d861c8323127c01881910205087e2fb826f0b0d086609883b1086e189a10bc49309fe151a107c435181107ce29d83fc83c3153c0e18a2083bb17245d041a98186110425b84b300f21184632411395621c9479f40618fa616da022c0610b4e165c2cf85a517aa011444881a902263d6c46181610dba21042e6879b07a217bc21d87ce8227152c54981c702260f2c42088b282271eec20484050ff20f2c45a88f912262bdc4ef8112838f176457688f8835306a475c41ad931620b20d4c8b50b2e2f54022854b1526056e2dc81da808b01844488045109e169445888b50b4e165c2d28bd502b606a403081ad114a343c5c184310a923b0424981c683b7247c57041c789e62c620d6cd0f0b4a165c25e812f02c210c43e783350ff6020c22a876b132a3b9c150883f166506a645b88cf1a1e10c45c181a90a923b0424984f315c2231c67687a08353004443c88d082b701142cb8bd5116a194c2d2859f0b4e080c0ad819d03522344467864714c60ccc1a581b114de1a420cec54b10be214442e833b0dba1fb442085cd127e298c58e834906960f3c29a84e9033a12ac1458a2f0ae506a60ad88b50ca619943d18931167a1fec1a586530cca1eb44ca87a312622cf43fd834716420cc4446418b89ea38aa0c3c3310ff505ee1a587fa82b722d4092c6530cd2350c45340819092277c1f840458b2e2f542d285a7116a22c4092817b030e011445a83431dbe1fea022c4090b4a22c41a285970a962594327820311a2056c15f81c3008a21dc41381f7065a17dc11c8c2e808b02044ef810911ba223422380451055056e327854b0f66001c0ad887710ae277c46e415b85820c0c25983430ff6056c46e83dd1cc5056e26084f50bca1d8c3bf8c8108aa14843f5807b02b602dc5d280f88313112c25b8079016e030c3f141878a96193c636834509ce2ba42a5864f18da1ecc4b2820314aa240c00382c1081617bc0c3867f108625dc1f487cf0c420f041db8abd1c46276a0c3c5ef0b6e061c1968234830f0a5c134862107d2161a0bdc3450a96193c45a88b7118605ec20284070b9e2954416890311320cb43418d85011a22e20bdc669116e152c327865301d216e434341259d7216944588bd5068a165c45988b5138604945c187a312a60cb47798188824b343c21887cf0a96193c6368c13081501862cf80611159046e32884430cea2ea2030c5a5116222d4092817b173619342cb854b00c20b3c08d892907961fe43d98aed038626ec4d48ba9095a11b208dc64d0b2e169c46181611082046c5314061916a0184092817b1736165c23885a70742061c1ef88c302c221444bb8c4d0f35061e326854b12521fe42e68aed0362217c2218ac1030222320bdc8b5173622d42cb80610b4e05ec4524181858633da0bfc669178d05ee32689290b722ab43de89bd14c10496092886682c3169c7ad81458022230a092c8b506d601840408bd5024a1f744ef85a50b2e169c5cd88b1093623ec4524125938602b47684061916a16942cf85970b4e0e84030812501020dac0a2816103c222f44768441091e292c59c842f0f8a02a42798bdb05da26843a088870f922e74477864912d2076c4c04161916a018409281450b2e0dac2d388a50a96194c33287a112921f0c17741458b4a167c2cb85a71172235c0e3854b11b6244c54988cd11ba16e456a406180c222a2099c4d10ff501862cb85a50b3e169c1d081330d0a0184323893f028a3d6c4a5884114c6067400d889914ee1fca0a2c5970b4a244c45380250fba04ac4584061916a078445e88ed0c921104030848f14962ce43fb87fd10620314598897f0e7504ce45a85970b4a167c2d383a10266078445e88ed11de1104447848f0fee10bc3f288310ffa1c9c0038bdb1ec61fea099c8b50b2e080c5cd84411d720f74447899e82570f74470888f0c6a111c576878e824b22d42cf85970b4e080c434886d10e20f742a5865d14422e6a08dc01b127e152c1e58851038626ec0038ba9058221a44ee89df1171044e43a80171439042632c894f1d69041631f866d11f903de283804e81eb19a43298ca3056e1f0c09a40ef83f2160a06ec86d10d2001c220895c81970f3c2b740a380f601f45f388e280732f3c450401f89fe2c92008c0270666004403080390146032c252802703521b6c0248437032a3062008c0cb01ba00e41ef80610146004436d84cb004e2c7400f83b3190e140c027827304de08342c340dd81460184013801109961b6c55e83bd0a06)) (q (ReplayFast.packedGroup 6 0x2545f3846689cb09541c4842e89c711045f18b39162a0554270c06508ad040e0aa8456805700ac048810289bb06c40db828d16d207bc55144db8866019a26cc405009d120e241840a82930d741ca83910292219443d85470572124c646889689af0edc20b435b8862321429f814b01aa2b3c5bc8f4c823b04741ad4355823a0d521abc11d06ad066608e8198833704740cd44d1823a13a2266c11d09d9065e08e819686b304741ac40a5823a0292053c11d014d010e08e8042808304740204117823a045a08cc11d0231045608e8114894b13743fd448389b61fea240c4cd0ff504b609687fa812302443fd409d813a1fea0c1c1830ff506160c287fa8127024c3fd447789c21fea094c1290ff5043608687fa88e71a94374446f8d4a1b9a1cec6a50739115e352851488ab1a9428b44518d4a18121ccc6a5073110ee3528602885f1b3445a442d8d8622d2212c6c71169105e36288b4880f1b2c45a44058a1222d21f8c6d911690f9e2fd88b487b3143c45a438f871e22d21c8c39111690e1e1c388b4870b0e1445a4393872622d21cac39511690f4e28588b48783144445a43bf8bfe22d21bec37d11690ede2fc88b4876b17c445a43a98bea22d21c6c6b711690e2e36088b487130e3445a43838dae22d21b7c6b511690d9e36788b486c719ec45a43618cf222d21a8c48f13450d3601084fc85530b144fa4085855202121a5c65f0d350d1e32685fc83530b1c0d44189858e06221a1c63514690166000805884330ed410c433f8c9a280219dcd0f18250cd602d88c8866318ac4f74323927e2a5a18ec54b10150bae24f82ea85ff19a435542f5860a2422179c31313c90bbe2478b5e85db191c2a242e58ca215f209dc65102750b8e3408a58815719fc05542e1893a1d72168c64d0c5d0a463278a46851319245194287855216ba04bc313012d0a1618483be84fb152c3d94275839a2352105c2a70ffd0116105804484df127c64e425d86120ea212bc63312f1048e339812283bb15340ee41c78ab2071a120c65113e104e61858a648143028409c42378c9231e2118c64f04b9078e3238a628373170c520413d8c9e120209dc9a90f69048e2e38c0e819b03346a98c7e81ff004445840e3912e0d1442a40db94521a9a02dc06312aa11c41ef4059811203fa02aca570ff5009e02c88b300b622c402a8025114e00841d08027035a20240b88665097a138c51687ad0ff6265438e807d0246090416e405b80b6008433287ad0eb60164480813c80b704ec0b287fb01c6036c10e8a0900b6009445384d700aa1b44430872b140a102c2dc8794836b30d445a413d835a22ca09dc02102f2038e0d680db80b222ca02dc0210cca1eb437c89950eb60a2402c80550ab2009445381711b763334143827d00b6257c49d80db0276219c40c88b313b21bb42c9874480b71e0c02c807d00b5035628088b480ab0354456813d00aa1fec01086650f5a26542b089c51165031606285070909035602a87fb115a1acc0dc405b8ff61acc4594055915a05940108a2d02ca01f40678021059e0e8476d8b130cca0d7412b82b3056a1eb44ca86f905ba038c06d813b01aa06d402a80a90dda1cb4433859300b506e609e88b2835b1acc49e87fb00fa2c4c15b887c82fb2e3c45341638da222d20a8c51302a2013411b832a81cb1934203860a815f106c0be8d50807b229c072884f004219943d087ad0f461d6c498808b015e1a9401e8163035a06dc22b845110ce22b416884bd0df611bc458817916a23bf44e5866e835b213c04588a7151a2f720b1c03d109e008433287ad132a2d74433403d8116229c4278a8d0ff600f435988a7004a1f7401086650f5a265454687fb05c2018c40c8b211389022e07288b2807b039445980e5109e00f427988a7195a02bc0b181ad1162007404586c6835b229c012884f015e058c3ee80e5007a008433287ad0eb62a343fd81ad0b3224041ae85a50b2206e419f881483730c340f882f3069a221a0d6c84f01ca00f44538a8d1cad058e453884f01ca2a343fd816311621acc01086650f4624c4661817882c7229c01e80210cca1e844a48a8d1da606b43c3836702c506b665680af09e6007452681e302c70ad401086650f421bec05786a5004219943d6875b151a1fec359877702c502be65588b4807b229c01086650f4624c401e80af08a2219c28e8c28815f008433287ad0eb60d8c3d08b07004a0ba43ee8e5b00c60d8438680af08ed00f6453803d116a22c445980210cca1eb44ca87a312620adc54687fb0d6625b445684eb08dd043e32988f681cb0394010884e81cb30dc45340d38fc237a442940d191c2155443740c7853a0392055c2310705028e36a88b480b304f40108025114e22b4326810f018e22c433287a10f5a1eac583875b0ebe20bc45281ad014622a423b80ab01a2034c51683a707ce095c02c41ad804a229c09e88ad021e031c458882f114a008433287a312a61eb44ca864d16260b7431681b10b2a06b2063c13d0042199414487ad0eb6265437c80c70ff6059403e89ad1db628b40bc82dd0276095c0dc872316b1031e01086650f46254c09e88ad004a229c342826f0b7a16947218689103222d433380c70b221d12137c0210cca09bc3d0410f804218341b787fb0cca1e8408788b10f0609be72682b70c1d043e01086650f42) (q (ReplayFast.packedGroup 6 0x561b183610815000600486dd169e0ea420b83b3075e0d140bd8349070e2af41c2804f0b5e14640af835d085a187c75786250b861a7402f840b09620f4c1ef858703be14cc0fd8a070452000400d801708f62bdc00a884f1c1201d449d4015925621a2004c6dd0a2e0ccc1a4817b068a01140048f51002a00dc413840b0aa208f40dc403780222aec2058673108a1a8c324853c802b00240228c5f068a05ec1a483330a2e1b742048015157a16bc312804f006e01ac05a858703de07d40208be3091e320c437406b802201ac0f788890a7901ae008853d07ba161c0ef808510960424424403783f2209c1bf808e802b19d40228c5f068a05ec1998011002a05540a6800f0e9e111c01b853d017602f200ac049068a05ec199801100d6110c2238015026214f2035c675008a145c637807d002a1924059806b01022ae205ac3e907de228a059c6dd0e1602ca035c5170cea0114637807d002a038400486530b02190405a866500f201ec035404180820216575808481c3044405ac0090a2e160458b83cd15ee020603d8ae100d7011462f834506921eb4427899515d60b7200ac009008a0d140bd833300221a140358037002901f628688ba802b14f42c08641002901ae1a28049008a317c0bd83330a2e00441ee80370a7a02f40228c5f0aad00de1a2817b0666145c00887010a790026022834502f60ccc28b80110dba17bc2fb8009086a10a430a804f041200dc1ee840b07d20fbc2bf867511461a8c31a8c6f001e0c0429e4037808a1b740048615041217dc28b8435009e10a42f7834502f60ccc0088685081619d435186350c9231bc007806b0a1a00da035c0450bee145c0048435009e10a42f7840b0cea185436e86a30c6a003c637864904120d140bd833300221a1424580378a7a1c0400acea51461003e0aa84a08017102c08880b4801317bc0228c5f068a05ec1a483330a2e004436e80090ba61a4c34e8617001e005404080e1091e03c4005803700fa239c4dd846d1e9a29dc28886450af60c041d782fc806f123c230899b07fa102c035803700921152005c3cd08160ff40058af681e3145c00786dd002205ec1a280450bde00242e986930d3a185c00a808101c2102c2bc83eb08862bdc322807b05662c4c42740e1881601944518443079a266c035806900da2f8c22a804918de052c01b83c308020c6c2bf83008103005400780090c2e1a7434985d30bee17bc0228c5f068a05ec1a483330a2e004436e86e3093a25cc021840b00ca260c4838443122e2c5c0278c6f078603c4070840117c615fc02086950101005600780090d3a1a4c2e98045068a05ec1998517002a02cc24e8dcc8167145c38080110166039e24784e28167145c380804518be0d140bd8349066601f602086951626021403e8aa0810b32fc332891b0d7d01062b98010802b1c042f7840b0afe15e422181b315721914036899b00060b32007c34502f60ccc28b801101661c0400783dd0a79003e28b80b30012185c34985d30bee17bc0228c5f068a0d2400886dd001e0054020878d062a00d41928a06808301042054015810a13ec1dd801502b902ce008817b068a011462f80bd068a317c0bd834906661b744568ed710fa167c15b80b3103902f63ee80ed15c20d3c7634041809e128c223850d0a7634a2004c5f70bde011462f834502f60d24199851700221b74342820f0412189c597804f0772039c0048177001e28c441b84970a79002636e8517069205ec02285ef041e2cbc0738627077a0ee42fb804f04120d1419980110d0a05dc0ce80090082359c05e8401092e28c205ec3f7006e121c05e80a701f900261e4841d00120ff20cec53d106e389c47384a31e42001a0bbc3dd0afe1512073c6490d4619d45118f4d081610745958040808b1b74350804501c70a5c073404581c60d241998045046a06e449c404581c6133c26f8553081628dc2f781b9104e06944338517148a00444ef804481c7229c0088517066605ec1a280e303c606c442083cf0ab21b74350820f0d3e12f41f286850c0e05dc0ce82a7165e14d4401861f07e60fd43ea80070bee0c545fe41778106302c22d876b132a0b6c14982b30d2a20dc3ec40e3914e22b425e817b06920ccc071887d056e05da071c51701c600440bd83dd0aba125c1a285550fa9157658285b109a115561a28ed70a6b05ec00881670d4212f436e8535165d05de36e81b70b3e302c05987dc81c712f40bd83a102ee231c5c380e282ef00441a285170dba1a8410784bd02f60ccc2aa85570fba059c5708177135d155e45685170e0220dc45382b3068a05ec1a486dd0b3e204405988228aab14f4008454f80fe251a2a2ce610a7b14f44ef886b10c61cdc424453d918e21b44418a8910a9003e1fc800f080114ee68b88ba8a6b107c32985228a67154c6024531883e148e50186648103020457582d512321e8c53080448a3b3824589410397c6040c59c45178dba14647af847d0dba146428b88228a33004449f879b0b9a0bb42f782228a2f1b7451b879b11591456546817a8a23386c3a7815508a9143e013884e808b0114611439d85f239846fb839c8a170ea42c345098882123413084848a0f13cc05488ba8a0b2a4c1114501812a1dc227fc38f071207ea27ec5b90b7a2c342b444ed89921c42275c1330e2113a61c4841689cf) (ReplayFast.packedGroup 6 0x6e625e863d0d2e16a420b85e90859069628782bf0582001c0eb86410c6e009457888a6829b0094453850f057e0b0400386370c820744578850f0d5e05d401288a70a1e0afc16084bd05760af40a680dd0f4a00fe01f888c81bb195c32c8bf310e21674434848f01b906763a9875512a626f433286290cb21a2c43b414d82ea01f42ba814c80fb0094453817100f905360ba84bd0a1e0aec06782bd004a229c0ce8be702ca0e9c3a8875312921f0c4a9868b111a21dc56e8659029906760b883a70ea61d544a989bd0d162b9443b4189804a229c5f3853702ca25741d38755137a2b84051876882ef0afc15e863d046a09b4135841682eb0094453850f057e0b0400389a902e71e741e68eb10f3d05661d48416829b0acc17880a90a1212343368aa70d59052e2a5882d0bc20f9c1b081498b0201d41ef413785560e0c1e1412987520e0c20b411982be0fc41e14079800e021c2248189023201e208fc635089205d2088c8e5178503ae07588b280af0adc33683650eb626543a58f05074a04dc4b68aa500ae094a075c0eb0f3d040e2ce88b881d703ac08141098b3222b2081c08f115903ae05280eb01fb143c3ee40eb828e029407588ad109e08740b68e73088203f4081886681fb0dac07e82a28207163444740fd8b1a02a45f140eb814a22b40a3849d074203ac07e858d0b3e298476b881f02060f741ed40fd828e03ac07e81091dad043e2c6859f14c224bc40f410986ca19243d087ad023e1f0c4ca88f3012a31ec73c8b6f103d03f62cf881481d703ac031884f09ea23d43d087c3021e21f2075c86701d619244ef80fd012a2dbc45440fd8a3e194c0b683a71c761d42075c51f09be133c479840b02da0e9c3a887550b1a16643a389bd158e22c453081b911062b4c43640a59166335c07580a511661084008876881e732f41d280110bd503c613f82ac81d722cc1b28f14814b22cc01780a50672335c3b98420814b051c328849900221354455808f0fe2095c0528729175102960a384991156135417288d719ae21c405287dd02ca0ce45bf8886814b1264189809b006a08dc19e408f802202162cc88b080732f6c081402f97aa2062014c2190785006e3c588ac800b0014001c011014600a401783b7010a12a426482eb0006006c5e74003814600bc1db8029010a12a41758481099212b40088003075210c46608039006e085c45384bd011e237443b885f0fd61c7c59a408f8caa04bc42a88490faa02b45f485b2810b2f5c017c029014600bc25484ad17fe0214051840706ba195421885970c4a09dc13282eb1dde205c3ed814917790216014802f014612a42038431070e2af4312407d82ca2f9a017c02f005210c40518a0d0c4a01f41558abd01c21014203407d8b5a01f405185c50b5a16e425e8011082e0d742cf88ef1136072c631407d8146023c126882280732f341c28038805300a42dc84bd00222f4c4594029883201f42e0802880fb22b40518419041a16747af83a9002a023c40d407584c210b2022c26102e500e6687852d00ea2f32017c5c11419000e0228003005e0c3c7168038808b0044459402f800616a420c8011005e0c4c5cf8045114233145cd83a8808b16a420c8085005e184c01c80030626106400884ef095201141db80f0808b2e6c2cb89e6807316e425e80ea805f16a420c85b9097a004420584c9114e00bc01c801b875219542dc80fc8007004400d80f3000600e425e801b01e6229c00180110b7200bc1d486550d1900be3ee80250089000e0018005802216e425e8c2b1165000e2d48011083200bc2f1801b01e6102c2408005014a000c03e4005800a004420c85a9081612b401785e30b7212f403e864f185604242a586e4821311441388dc5198901f62d48011083200bc2f1861700fa0edc1d482011b8a38b2052c64f014a001c0e18c2681e716a420c8b9e803716a420c801b00532e7c453401b883216a4008802f0bc600a430b86130b7212f422780f31a4e314440c84ef04e612a4175859700360ea2079c4190b52021422784190b52004401785e30052184c2dc84bd09de12a4079844f18562fe2079c3b7075203c6175880e8053185c2d4801101e200a2017c341005e17440798109013619441288eea821322442e880110b72051c1d484530caa03f625e868c81e700442d484190b7212f4079402f8ba216a420c85b9097a0044017834101e7102c26488a7106a2e3c4508c2b0b1a0ea2075cc2b075100be2e886170b521064008802f04e217dc07985f2805f185c2d48419002232bc01780eb01e703c411040eb8682174430a85a90c2610642dc84bd0562004424d849f01d6203c1d4402f868217442d484190b7212f4008802f03fe102c1d484c901d7051c022cc2b114100be65783410ba218543098419002228fc023802f009e03cc73f80450a4e055410d40458022185430984190a8e03ac0228399041a0ea2079c09b012603cc60384ee8053193c1148e1f11b200a407e849b136d03f6650827a81e307342f18ec281c30e1c1c2804e817b10c468789e28167127c01a8aab08c630ca047c42d082e14a40ab8bbc810b12042054081814600545ff840a80fb343c0af83c30a3614b403ac3b7080d01ae327854b175101162a38159093604a425784ee808304c41bf83b1086e1144312403782be109200dcc2b02c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f418280a104260cc40de84a70b1a001c06182f684ef16745e442118b7e19644eb88a70ca2027c2ce88a5042211042478b6f08d6163417742118cb219943d08b0708461f720fec6510882123c4378b6308d502ae459802f115a003c045812d0626024c0fe88a70ca218ac055879e83fb12fc62387bd097e261a096c84f036e04b42c681fd10ee0c3403181f1158209ac44641fd909e0a5c263412d951623d2055c8df093a04b4234408b805e22b40458109116233241b3858d05e1022e0178203001e22440458027004a229c055885f1d86347c08488b103fa21dc63b8213038a26a432a8e510c1107f6013885f02e22b9413b894081572244007808b004e1c9c1b6408b91662244017800f115a042404587dd0b3a1634458829d03fa0844149884f0156011c434429382da130c45883a9053a1964149865913a10846010816d098622c42c683a904220a4e2dc85310c41084601089d083fb22c468f884f0b3a0a74149855b055a23d43d687a3132a254c16a8aaf1532084418681fd11490ab65ae829792321e8c47a42938526248c72b42938f7a26f447a408b91620a74453808b097e0a4c2dc858d0b3a2d0c1d48621083e1f7468f804702da21a432c85228527022c453859d1686022c45887dd008e21a432c89d683fb127401a8e1f1bda30340f4ca5d1131079e5bb842c832f0ea40ac87b1085905061d4886e80cf013c1d58066801f00bc00788ad021222c41538140829b168c42840bd876e02f20a1c315173105062c681e882730d044274117817604e40fe82c51d4903761b083e7082d025e2198ab6811f0354205407187e2064c185815f0786094c1ac8b7104aa0b0c52d8197006e02dc08b400f915a023c04b8891005e080c0a6802700fa079c007885f10ee194463b80a10e520374055835704aa0e240f1864507ae2ca43a4800700e20caa06ec729115a0d9424c8a6a801f079c448814d019e22b404b802f0526059414b85bf0a1e0214051800f01ba18a432a810397e619841ae83d681bb0a4c0a680cf012e22b4017889103ce0a5c04280a3001e03742df8165145a1994620827905021e843d68b070eb62d045808143028211d40814297819e143c2cc88b10146003c0678ec30602219a149c1e7012e00bc4568be705260ab4328809f11c6042445882e507be0a5c32a82f917e50b96051809f0ca22f9c24c8c8505ca119c62a8a6900aa0ed41ad852f082d0a5e05185bf188216342ce83a910d20a5c43f42ad9122143c0a6429391220dd40a641e783ce22ca13bc2e90559079e448814d019e22b404b802f06be16fc0f385991162028c007827701bb12642c6843101460ea463a8bbd01ba101429f42779162028c0b2865907be199454287a304ee254c3448667114a165419e41e7812e224401388ad005e213c328807d17ce027c3cf849905ca0d94233844512220f34003859903ce22c402a829286bf196433287ad0eb60dd45a0835f0a1e39fc43e4375804e0db668f884e86cb19445f3809f08d105363ee802f115a166445880a30b1a16740a6435b893200141ad433d97fe0ea44bb8a18864b0424458422981aa3b0204bc89102fa00bc192849504c222b42ce80971162028c4528229052a0baa04bc8ad0b3a00bc1928365092a09845db88a512220cf404b4365909e16642c6859d11620ffc452433d8b1622b2192c8ad005e166445880a3064a11f20a6c3a9114a10c40a643258862085c0a78bbd07c60ea2132c17d112108a621882651665025e1898096829b085c5de409784c200d424f8bc307ba259c1148097029a2aca180c0a1042635144e341df83da077a17cc1f10a150bc61d48b6685cb1264276840b1e9a134c23342dd9cfe0db443e42db81fe22ca158c255007d0ab673f803e84df13cc33141d7885a109413783bf072a013a0cbc255052e0e240eb832a801f09842848441091a2d2403a840b06c613240078543166e065a03ac361076a01d210bc04d042d0a8e24f8c7c8537347c07e429784aa13a2149c0a319090a361c8804e84f709541c784d684e70e0c2d78eaf034902ce059898c84db0ea4413800684d70e241ba4265800a14fa12bc3bf195d094e1858c3f06b202ec52d42358616314210bc40505d508361f8818d02be0c241e182a70836101421284070c7a0d84457895684130a9c0f4c3f103d108062d585a910dd07fe57f861e83f719d474d403781aa00da0fac2a9000d017602e8c5683d30ea43128eaf086e06920f1c38905f5077e1c982f883af096417c41d1860e2b9c39781f90755060e0c1804f07261aa2055cec30ca20aec1828adf135207a4730828c80af23d444880eb115a1e8c4a98aad0b721eb42f78a2b0156167c303805710f9072e22f83d514ee1d620dcc54d16ca2e844698af8834b03840c4c015025105de153827482eb195c32c806310ed053624a840514f5037600285de814b0984212407d8c8618f43208025114e143c15e82c1057e0aec0038175097a01f40a681a50372072c26484d30816037405288ef007e16640c488f902ee000c1da85b681bb0a6c06e891c83970094453819d01ba0eb41d38665050209e428f8379007d06e60d2814d02ea01f401288a70a1e0afc25e82bd0c7a190434284d509be133c052840b0372072c2db823502ee09ac1b3842f09e614843c4875b07d9072e1da87f107cd) (ReplayFast.packedGroup 6 0xf441d483e70bc1006e004854b0c9a0af412a89dc801f15b41e8814a80171564004c8ad00122244005800f0fba004c126400f8012006c448834100ee213a005c00f10ce194c00d8ae10f4238ec033884f056a24f410340098016003c456800901d6051c393816d09861f74701859d0f7a1efc4de8785022e02ac031859f016902ae433800f01d60024475800a80b3004c1858491125e02fc02c892109f10026004800b001e22b405988a70ca622440758135012a02ac427859f04d2206415982b510ce23d418687a1149e383a09ac0b31122006c14d4117801626bc007410f8df2327c52d4109831e2842004cbd5089e002c4568599001103d621e8ec081bf07e42fb8582818f0ce471d400b818e002c059c01b1805002e00588a7018e006c1a080b301be13140078b8915c2153c3ea40df82120b6a059c0c700360d045ea80c701be006c1928233102202cc56d40df818e22b42cc858d0b3a0c9402b8001016620a2063c00f0eae002e5ea800a8157006c68f4067803639fa02bc1451181011e31b880d1e1a3642005c10910320b6c458801b001e22b414e8117021e126c06380ab086200d461983c5079a22442c681bb000e0224023805708161324388880d18aa20840058caf073e150403384f3096a03d4123887c808f043c05588b10036011c42740ab818e043c24d801b11620b6c0ab80df0ca20c4c0558a3e81bf003c32988ad01be0f7c423884f10ce0dac15a813512921f0c62e846505fd037e007849b0cd222b4427886706d60ad42088134818f043c24d801b11620a7418680c7006a0c5c6f681e91865031e087806308e20c3400d849b11620a741ef884712fa07c4063880711ce243c17e80df0f95055e08b8890821f045c0ab800f0fba006c0ac8d1f1cfe2b843d6875b0f42043c28f8b40821f2194087887a82b304e43ee41579162045c0ab8847003607143ee850f109904e609c884e82af1f7409cc0271121045e16d8139022d02ce18a8193016504e600d832f002604e434a800f04d222b208bc1170273006c09c41178fba01de00d800f15c21eb44ca832f00ee300a004c819115a167400481171162055c45288470e02219a0abc4bf124d0026453800f028e055c00d88b102b200241a0885e8013003c00d80090d5e37d20acc01b11421abc4264157903222b42ce81570036003c0a3883302b229cc570415980360564009834910ed0566456889310ca00d42c6897c82af003c0a38ae50f4624c459e801b1806224208bc757001d043e4a489f90696225a00dc1090035041643782010e4209c421d40f39a1e06345f38c84803703cc00d40ab813618ac3c9401b8156006c1a288b2820701fc1a78ae081a30f7406840f3915a394c00740d18f8625241b8874d153a041428340b5821e206a00dc84f016a006c00740b5916202ac423800f001222ca055c00f01d62242042c25306f60d62011c36307a61092007c0b5001e0d04011400f909e021406880ab1bd2003a042c8ad0b3e034408b87dd015622b40078023016a040c408808500260a641d083830b3a214401a81b31c3e03cc23f827104a22412081c59911622064261832f10fa16341c1829902061cd2096c3b70c3d045e3ee8023062a2062081c31507523abc26e8049034903f62a883e70b0502ae05588b281e70ea4150827281a3008c60180b5915a167c05588ad108e008c04283a90706167405a863904aa00540688eaf054e206a06cc63d106d03461d4827310de0a9c40f8829064e205205ac3a902520e1c55e8273114902ae423802300020c92050c81d002621aa045c51304b21392017c383005e09ec1ac402f8616057c4b98137022e013a011c891115a11f44568599001e22b405580a1011600bc45880b501a2008c2df88b280470f940b68203171e229c2c683a912c626a40fe80f309861fac46e8e9914c20a043d6875b0df232f41ae83d710ee0da40568c9500460362079c0f30e4e1f8c32b89d081e705b446e8a610f5a1eac3ad8785197a14841ae84f307ae0ac421740d1915a003c017808b014202ac05a88b107ca05b401a80f3114e130406885bf02ea163417a88770a4628b42b8836901f903ce01a83130136194446f8427093a37545ca8413159e066c2668227009610d45f883a308fe3122068c035016a22c42c683a901a20bd407940fd84f20a045a640f397e61304332819d13ae1eac65e878506ba00fc4e08255036902d645880f3171e229c2c68367169e0ea40ac8963085a0a1c4d48157009e07f45de821f016a144a079c31306ce2d3c0798acf0b1a0ea40ac8157085903ce01a8367169e089c2c683a903e203cc0ac8a5303cd03ce12a83a902b2294c143828c81870f0421240ab811600bc4568599015604b407e40ab916222b4050808b109e0d9c5a788f50f5a1d6c079835d0b1a0562050c8910142335c00780ab115a02840458085007a23cc3248b4f06ce087435185d30b86102c4278027036e16343ec83a9158210b41e987e2815722440508cd7115a0214050800f007a19244798095115a2d3c1b386a30ba6170c6ee847d012a12742758f4c8143022c017800f115a04244588891015622cc2df80fd042202840be858d013e0ea40fe87dd02e2030c3148102818705c43068c410cca28b41ae87a104f20a041eb8b0710da13dc58040a184ee027c2ce87df10d2)) (q (ReplayFast.packedGroup 6 0xb5415983d0834301d403981a1038e181c05a41c7879a038c1c7828703760d3c1af826905e2110c372845c834301cc0a6807480e7038c039827d03c226ec1e882c1047d01ce1ba83cf03360a3c2218af707a2005c0d0807280eb003c03a88b1035b0d9c22a40d780020d1442e407583360f3c1ba81c708862bdc1e8801703420b7c039ca5101ad018e0d68401079e0ffc3578d3a80370f3c1e4839504d2102a007c8670036003c23881dd109d003e198807500361a141ba88a50b4e2064039800f00c60c62198c07500360c5e18b841308d2119c05a431781c60dd421482cb975e229203ac01b10ce196433480750362077442782b518622d720eec39f0376014a03ac66910ce196407186650f46254c4c5834e8037219c32c87dd01c60e3c57287a10f462c1c5618953121a21f4454844100ea095400d864507ae213c165807d1bd2001c448809d02e60df425e8477026604a420588b10b6a077203acae50f422c1c48688a908821964561887d0d0a038c1c7820705660ad418b8645109e1a041988edf013e11b423b840a80cf0e3c07280a300ce020403a83de88e300840d88a6f16b9119e1c780e50146119c00a8bfe88d30f24233407386ea0e3c07182871cde096c0f5821f1376001c10483df0a120054039864484130e3c03384650b01003e1f883750412003a233c413071e038c19781fd05e20d841f3806180c203f2086c9bb01c60d8c09984eb000e129c08683d3097500e601c82ee88cb0e3c071834f04b616a410f85e088c716f40ed432581c6096c19282f086ef0d6418f837681ef343c5718543086e03da230c68107ad117e7ad873288bb0a440034335860a0cd20e5c2f108160934146413b81c60f3c1ba81e104fa074c4dd806b027616b42f040f18fba072c448817101e1072e07186b1066a2062004c1cb0011116e27e800882ef05dc00444558a320022229cca10011047e08f800882230444004406b80d60022228cc5f001106e60dc800888931414004414b82960022072c0e500110c8e191800883bb07740044445905e0022006c00d0011032e0658008838f071c004412382460022095c12b0011016e02d800883c30784004443599660022214cbe50011109e4df800888471d1400440db81b6002219fc33f001110864c98008883b2c440044417944e0022168c2d100110a46148800883ab07540044413961a00220e4c1c9001110465148008880f24dc0044401994e00220e9c1d300110ffe3f3800887fb2e84004431d863a00221fbc825001107060e0800887eb2d9400443ef968a00221f6c77500110fae6c78008866b0cd4004427d84fa00221f4c90b00110f6e404800887af20ac00443d59436002213ac27500110f464028008879f2cfc0044343868600221a3c34700110d361a68008879b24fc00443cb90160022112c22500110f263dd8008878f122400443c59392002216cc2d900110f063e78008877b311400443bb88ba00221dccb7b00110ede5b580088017002c3c8419f833e00221dac94500110bce1798008876729d400443b1947600221d6cc7100110e9e3be8008874b2a0400443a3959a00221cfca6d001108c61188008873729240044399937200221cac7ed0011097612e800887272454004439189e200221c7c54b00110dfe401800885db0bb4004437b910a00221bac7f900110db6784800885170a2c0044369919a00221b2c57700110d7e3cc800886b73724004434f905a00221a5c78f00110cf63b08008827b04f400443318c020022197c39b001108fe11f800886571c1c00443278b760022192c6bd00110c5e5b6800881d303a4004430d913e002217fca5500110bf64d5800885f33a7c00442f792f6002217acac900110bc657a800885df3cb400442e7964e0022172ce4700110b8671f800885b739a400442c59dda002215ecd7d00110ac64208008855b2a4c004429d9afe002214dcb1f00110a5e58e8008852731b4004428f93c20022146c7af00110a1e5798008850b170400442778b920022134c5c70011096e2b68008837f06fc00441cf839e00220e1c1c3001109661e7800884a7173c004424d8bb60022123c5d70011089e2af8008843f0f4400442138ac60022108c3d5001107f62b3800883d315a400441e78ad600220e6c54d001107162e88008837b173400441bb839a00220dbc64f001106d63238008833b0f1c004419b87960022071c64d0011030600482bb0606349c32686531dbe2b840048d0f0cd21e843d187c312a60aa455685b9105a038c48182190a36226417d80c115790606004864d07962cfc24e8acd168905d653e828e82b300242a5864d01ca23342e883df17421e3c53b8977011202dc4f684b7081500de1f88363006d055e004864d1349051e004864d088606020a2c009050a0c2419a41358012026c4a841178012152c1d4807705c2160432182c1057e0f7c62780068227002404d854b0c9a2bcc18981cd16f626cc17340638012152c57989b500c503ae0048a27016b3d6c40c40b38012026c2a5864d15e62dec12d40ab8012152c32685d107522f9407281130b0501de004854b0c9a0ea407280150b02277432283df088a08fa031c0090a9619340e680630ada1fe41ef83d1002a1fd2007c0090a96193400740678012152c07289770101018e004854b0c9a0734416856d0b02) (q (ReplayFast.packedGroup 6 0x3141678017001e126c05a819b023a139a038c02700ce016403b82cf002e031403888b100ea169441440758b4a205405a8b9303620dd200bc0c5001e0e3c1d488270b0201d41ef8375002e060203ac00f0922056a038c077059e016401b8067004e003c071838f0586051c1c482550156277437580dd084a144c0a880bb10b5016603380c5004e39ec071838f075203940e28429104e160400a83fd0372039c003403780ce0314013800f0616057c02c849b006e0fc40c980dd07860bc4273807500e2026c2104075801e0c2c062807502e90166459802700ce02e402c80eb02be022c01080c5116216942de8c411029022e1c780e5031101660af80e3001e0164185838f0586051c12a826b14b602dc05d808b1ae102e6033802700ea046c06280b480eb0f3c128837480cf009c09980671cf622cc01381330216045c03a80671162003c06d8695026a219c033800f16ba02e40d88caf08ca05160f78392826b24943de87a7182d02e61c78287001e036c033849b16ba0b5c0d8807b08ca08241c9896307be001c05c821a8217045c03a80270215045e0138116802f005c0ec413380ea009c4598117059e04cc0a28135116216f40d44135801e038c1c783a901ca16042c1801507be124422089dd0a6608f41668089176e11ac1e982d90816084c2db4133822e042e16780ab1162169440c825501c60e3c143810b08ca06fc0d040ab84aa003c071838f075216042c1810b0266110c23080ab09fe127423c842e82170e3c2c0800f01c6036c143896302160f7a08bc00f109e04d408b82ca828b003c0cd849d079e0dd460685b903621a3c4b086be81d7009c007884f022e003c427811301d501d6459802700ea0c5a055c0e308860b8c23082f5000d01d603a82cf004e02ac4588145033e02d4071838f08b606a601086650f46254c491887c833f02ac458819f1cb506864dd8bee833f038c1c78287082608b44a683248157038c1f483690155056606a84c90a85042e75589dc80eb003c427811306f639ea013c02700ea042c459413381c60e3c072819e821701dc06282cf021639ec007849b018a038c1c7844502b60f7c2c2858101ae07e430a8613000a28f2085c0770216118c458410b818a0b3c071810b02b204cc0adc38f01ca031400780e3017e110424282f514ee12cc16c840b03b207dc4214159818a0b3c00780e3092204ce0ed83df0b72035a085c00f033612741e78c0d0e7d031600780db00b501de007884f026a044c02940759166003c013807500ee056c1e783c9065d01de007849b01c605640e28429017e110406283f5090a042c4c0852b0a52189a03ac075001e009c03b846f026605140adc05b01690516427800f033612741ba8c0d03620fd40ea89bb067a0faa099c00f02b207141b481a080ef038c04d81d31dd501d6459802700ea04cc03b413b8f6e1f0c0fa413382b60b3c071800f00b2004c1e783df01af0d3c2ee834a80ef01dc2dc8027001e038c02c815900260e3c06b849b016a066c1e481c081af194c4e88c0280ef009c00780e300b20564009813280eb003c009884f1032105c75c402790ce22cc3298669004e22441b58075103201dc102884e80ef003c09a8eb880eb22cc334800f01c6044c42782b5040e25d439885b916ba06c41a740278ca639c44338e3b040e0ad4196884e801f1f7406b80271122003c03b83cd0846000409d8247016a01d403b8cc7001e057c06e834901ae0b3c1e6842303360dd42ee840b15ee05ec00b899a82770004099c3cf0169035e00780770fba0e3c06b8133048e09a40e34133801e01dc1e68423079e06a469d40d7879a108c1a280d7013b1694408407780ea003c07187dd116601dc4278021004e22440a288191d720f3c2dc809d0266199204ec7dd001e01d403b884f01c6009c448814510323ae41e7809d049a09dc01b840a80ef038c15d807703f904ce3d687a3132a2a3a08dc0e3071e0e0c1d481c5063a1122033c44500cd0276071800f028a01d408d813b049a09dc1118c9900ea37a40ee8f2b001e038c1c78a2f0c8a0b1c205800702660272111c277049a038c1c7837507ea07544dd840b000e0d8c38241dd86c6102a09dc0e3028a046c1e78c991bd2300a08dc02101c60e3c41486650f46254c08d83fd14ee04ec322836106c609541788a95102904ee22189bb05ce07dc1fa822f0815046e2dc824d04ee248c2058147102901d60078075079a108c40c811b109e3ae41b9823e823701d400780f1871e046c14781a881831694458407581c6003c3ee80c1004e22440a2881900ea3ae2060c8b3001e038c427822301822b843d18953155a16e41e7834f01e20772060c00f109e22cc12e80c1116204ec22f422381c60dec0fec8b102760cd472d41c78816110c08d83d100fa21320d4c3cd068601aa073c0e3071e0f3c0fe80e707bd067e0cf840a813b084404e81568343038c1c780e50852088c0fe83f50bde2264073c1a905e101d61e780638b72076c459400f801e22cc031800f116601d4008801b059501d63ee8867001e22cc1e680e3071e277c45480e713ba229403e889100022eba031c7dd00c601d40d080210cca1eb44ca81c70476289211fc19b06ea0e541d881b1143e102a0e3c0210cca1eb44ca81c7047624ec4c2423b804e08ea0e3c38f050e0dd41ea81b11376) (ReplayFast.packedGroup 6 0x112c7a083d080670eb4021803309b5023e0b183cd0117109406e808e80cb324c045400f8012005c0018011001e019203ac01100c901b60df82bc801f005c001809900ea01b43ee8193002206d41ca800f093e2bbc0bd86df002200240378333116202cc3d087ad132a031c4fd884a818f1f0c3a382b906e219b433e874d0642179c279822b0a86048c45f406d802202d465a801115de19943d087ad132a01b204cc017000605ec00881b5116202640c98333062a031c4c2817b019a305c15c81690299033600489d2818f00241c783ad093e00d45558101014d026600b800302f6002465a87dd01da031c04c800902f603b400888b10cca1eb44ca893b0299031e004817b0fba03b465a86650f421eb44ca806d013321240b7833310c501b64a4800902f603b449d8333109627e403640039166005c04c80811162000c72d4025830e21f2001c099000606dc00b8009071e06ec01b801b04b61054012831305e60ee40f5800704fa00641d38329049d009600480170006026406388a7006e06dc1c781bb04b6105404088b114e200942628e97142a036c20582010199036e004808111620d8c2238291011603362d18cce804b196400488a7036e0e3c04088b108b631042f68337004a1f62063c037036e0e3c0dd825b082a02041f8830f0682052c72080cd0bc1026604c88b28173002405c40998012026405cccef114d026600180838012349c3c040818752028c04c8431064e0f0404040559886009a001c84f000622cc433802713f6131404189328007002400b80550172031c4538891004a1f7420680db0012229c44880250fba39ec1d480a30546000c63a40c78172015400b80c701b7026405a40d7918603462d38828819b038406e40c780e639ea030c38f07ce0d8413b8060817300243c08055109e02e44338cb5056a20644b782070e61031624084828177343c4c6843106760f0424140b9909e02c605888b2816716947a340b187422d8401340639a1e10c415081c50c4d015600b805500c602c204cc0b3013102c605882cb016718c41c783a901460f2c00a40b1859602661c783a901460522031ccb513ee213a02ac01700c6213c00d8099093e00d40888cb510ce015415a866516261e8403d8b0701f602a413140998012213c65a8b8081170e3c13083dd023e2e12031c00900c61e02036c0d110a9018e03180171806082c45884631165019e25584d0802f019c03680170132022c35780b110ca204c0b6827f0b4a169c516829b116102c604586af112205b41258a8481570f341c788b1196205040cb82968117002445384c1071e0ffc16288b11d2e022c538886510da05b414181110dc221a2045c0090116229a04cc06719ae01b2045c4c1124d01b600b8009008d005e00b834500cf219c32c8c11004d005e433801700ce0004004884f056a01b40bd8a8d00df3dc440e406d80020024458806d02f62a344e9406d801205ec28e817b062a006c4b981b500120e3c1d68111006a022c07c80a700da01bc1e8408b998e0f340da80cd070e05542124077833a079a039c3a9070609cc19382ab034901c64c48b8c80cf009c65a8c1080370efc0a240178036005c3298665018e1e82032c8a7116202c444840178012005c023c03d1121005e00d8345008d003e00b800e808f006c0138515109d00e60048264806f06dc0dd834e804f0024453401b801204944594017871e0412007c38f07ba19741a74009803600240788016801301dc00d80c5002e0f34013800f00120ac405a400f802e006c01380e300e2031403b83cd001e0f7c14780d6801f003c071838f0922011c4ee4027879a003c0718443099e28bc1e882c7000e02640b9401b8036005c03b81ad0595006e00b802700360044032803707be02d400784d509360c34008823701c60e3c01c828f069e0dfc44c835a8073003c24d80e3081213b400383c503d606fc05c4037801e005c26a8071079a038c1c789dd048214044c082c906a9009e0558017079a003c071838f092211044ee82f513fe009c00b800f092200e40334027802e009c00784910072019403883cd01c6044c427803708e60bb4039840b04d21a8c1aa88f280e7038c26783550a01019600b800f00ca331c039849b032605641914077802e003c0cd849d072a0ec4451840a80e7019403b808b002e000403980b48117005c663800100e20f34007838f01b60a1c0bd83df05da16140218581087209c415283e701c2013c20583d9084901de00b8065198e0f3400780e3071e12444ee808b00ee091c134840b099e0f4c01189830a021d3c1c3811480ef01c400b83cd01c60e3c3518e9d09be102c1f380dd035616da032c0170002003c03284d50936006c36f81930646152400f88a31cee050c05a4065802e000403280b3018201da059c00f092200e40328017000202d2032c08b002e0394123826900ca02ae635886680cb003c0598001079a038c1c7849113ba02ac20582cd00ca06fc05d40e5800222c400780db01c60e3c1a7837f06b62264055886713be10aa055c00f0112124405540bb92c607ac05cc43b04ce314a055cbb716461382045c333002d01de5858812804f003c248844105ea009a03ac011016901c600b86af07fe10041e780679a76016640c80c1006f007422a4027871e264200bc02700ce00dc02c807700e2)))) (q (q (ReplayFast.packedGroup 6 0x1a144268811007a058200cc0190002000c00f800f001a0f340da8009004e224401e8b9b093e0f1c0b180370036075c2268405145e0eac02780070866096420140198002000c00f800f001a006402c8009001e2134408803d0b4a03fa00cc40100120f340da838f072a0d3c06583f514ee001c1e8844b081622445cd83e7048a16da000c003003e003c0068001005602d4000830b001e00241a480270072064c24f86df007600c4219819108060064053403b871e04c41e182af03f2099c2c14039909e00041748009151a3dc4050402b82f60032013c1b5058e17741e8834f08960a3a006c003001a00ac01c8027001e206401d8231008e012413680c080930c1c15d80b703c60d5a023c231060e0aec0db838f03a60edc46c8249158a001a01dc02700122fe40048027001e2e6c40b8f5d001e009c0048b9b102e19a445384c5060e0e3c01d849f153e169403d88b10322068c06f8ad88077003c01380091736205c4538d850b4a225c09588b0804f08c415d88b3004e057c0908ea503ee2cb2013c653004e003c18382bb106e19a4262803b0d161edc3e18047016a343c155843715361892023c027001e0c1c40c86530cd2131434585a70f6e1f0c01d82bb106e012411880cf036e0e3c6c288b9055202fc5e2807880770c1c33482bb106e063c024823103a2009c262813b0d1500e64598003001a00ac01c803b00120d0402380811162229c2de87650fb9011e15d830302be0bec0548009114e1f7403f81670f2e307a01dc0b9116500ae00681b7000600ac0498d271dd6070c007881904620c1c02382bb071e224401d81830b4a22c41d480370b02013c00380b703a21cbc17d8c5900ba017c046836f0c49011e041800c80570034004817d1a4e2242014c2bb036e07c419a813d060a0a2c645400d8052000c00f8009001a011c04088b1001e396a014c00d00121e02007c05b006a0ed2006c01f0006003400788b300aa004c40880751a61003e006801f0006004c007804b01ae00ac0098009005202140284029802602d40c9830b1a1e07141508028809700240158edf009500ae0098d3a801f0034001801f00260024007802b016202144598051971201ba015c013102200ac0428cb68057004c4088063196d003e006802b001d012e54688d0805722cc0048669098630f4453400f8006007c009806d10bd003600f8003002600ac0c2800d016a057c1858129026e0362006c02b003e000c427800d1166004c05a8669030a0c2c1d082e900120e3c038812f001e0f7c2c0804b046a2a6c10c888b0f8d012e1c785850b0209c418582ab0c2e20dc71386370695003e1858013017e1254007804b0de90036459884f0056007c60186690ca6000c1858013001201cc25f8d8517962fec58d8aa90f6e0adc05f87470f8604fc490800d06ba04c40288106801b02fc0c2830b0d762cec0038091001a03e2039c00305d20024038ccbb014100ae00f8003005622cc01b807302be0614185801300e20fc408c8c0301ba0abc062809680e301cc04584bf116201c4601408b80260024037407580e6004c65b8810805722cc00f818500060c2c03a808b093e00ac05d802701820f1c33486530616004c458881f046616f455687b7160e1f0c15481a7000e0b1c41b408b80ea19a4329801f0006004c004808b097e300c5e58bfb15521edc05f84970f860e42045c00300260024045812b00dd022e0c28003061600241c788c714c205fc3d085e7160e1f0c2c08ebd06ba368c0548ea518b2024453b4075803e000c009881100ea02ec65b4075803e000c009806d902216940048853097e22c409588550bca2bf2032c58f0fa100de1c783bf01dd00ce5468016803f002442780211701005e06988d0801f2f3424a80f68007005c001800f1cb603fa00dc163079a132c06a854304ae10b2007c0170006003c1a28011079a06d41c783ff006e091c134801f02c6006c19c823900660184003827d0816132c06a8425125a172c07a4061879a06d4372828e806706ec1c782bf035d007e001800f0012005c1a28074801f005c0018011001e058c04c8033003e01b4047892d00c2019421e8355002e058c04c83cd036a002425286a304d22244205817d01aa10347604065802e000c00780090066007c0b18099002222c41e681b500ca129435182691122102c0be80d5093e10342a1406182c60f340da840100c2103a036c01f002222c410e80658012229c04e81e50b4a204a00fc163013200441e681b5071e006c00f808f072e24b42e58405085a0f9c20584cb01923b042a1844b087a0eb41f98007037e0d7a00fc163043a006c00480111162229c04c81b5071e01940748269029a007c3d6899513f6219a00fc011116202642d18ccf0816298465784cb003e22e2032c16307fe00444588099196a0f34032806d10ca21b414184b906ba022a036c06502c6087418f8009002222c4453806d14de27ea036c3ff079a213422c828314c212e43d0835d160e09bc2124033802e000c007806d002200cc05a4099879a06d41238bf680db005c001800f0066058c0da8395011e03841c28195086601b479f834f051e132c114406d811e058c1c780fd0b06102c1c58214806705ec1a48163079a06d4004838f00360bb45e6808f070e038420d803300da03a4134840b099603541d7832b000e) (ReplayFast.packedGroup 6 0x126416883ed135234740e54011813e001c17f81e70422043417840078076001c1328023088a014c0008023088a181c00880010032006c3ee865b0cca1e843d687a30eb6254c55685b905fe26a409e801f0e1e2d0200fc0010cb6007a011c0010032008c00d8e2d0002196c4598cd7073626a409e83390a3e2df2011c7dd0032006c3938ae10f5a1d6c0118d1f1dc62062011c00115c21e8404f865b027a007e2f68e3a8037001c44840198fba001c09c4013800202b415c865518c20a7a008c59500ad003e2ca8000801b0bc40f34007800e002e5878000800f00040058011000d002e00d8039001a00640058013109e008c007400b801622c200cc00d003200e400788b1003e00ca011ca8d004e207200fc001000e06f436e8315006a0a9c0ff81b2801b0004003800d002300441fd401b868a001a006c001000e00340bd8019198e0f3401c88b1037a1144107801b01c20f8c25185b109a212a4212401b800e331c1e681bd003d0066000800b07f5003600687dd001e040c453400f82f6001a005c19b0016001a006c0071ce60ec449c82ee80170f3436e81bd05120d6c0fd800e800f22cc00580010b2200042cb8001116200641f18819000e082c00280070862018c1f8800d017a082c1728bcd04a6010c760815d09b1006600383f1092609845c580e1004602941b0840b003622c2005c001001619a432d8bbe8017002c00684c5114d002e00384450075001e00388b2801312740cd833e800f000400684c3000e0b4c004800b003200a67168000803305dc01581c88017009c004800b0026003426188110032300440e401980020034004800b0026001c40f83e30336127400c80010822004c0068591055a22c401781c48033130c70187bf0f0a062c1fc400b804e000400382d300120034005802d10ce00040068009039200d4261800705a600a433485730f72283a005c00107c6033c1f2844f03360e94208800b103e204c53082b513a21eb42dc899515ae0a32003c8b3001200340038001003238b41888497006a02bc13a4019801a0064019c0270059007e10780e10186007a016c811151a207200cc0010caa0034261803503920064014c02900572f7c458402980020c5400982a707060d6413d847e8033000418a82031a8e164442980a111622eb41538c20800f125c20b844105ea001c1858029017e29dc084400780021074044849708820bd41d280190b2e11040718811000e0d1c40a825507ad0066000807b0b2e00ac4084009801222ca00bc3b308d9002600c88b3001a00dc006803300020f540cd800d0986005c1f182d3005a0ba4184800917be22c415384fb05c201043f18007058e011c0ef8e26808f130c1d0866917f61bc427a87b7139a097c3e18ca902d60dda020c00107c637a442a8bb302be0c241ea819b054e0e0c27d82e10786001c0cc804d1c4d00b6000819b09860b4c33287ad0f461eac4ca86f912a61e1401687d70faa0ad416a868f036216e40f3402d8002066c0b38de90e322154424841f015a1bf40f940179166005c00cc32d001a000432a895910f9005e0068037000200b400c800d09860c2400b80411c12164445882a706ca0b8400386bb1896057a020c3090faa00040b3807f0caa19944ac87ad021e212a016c019001a00dc000848f083a0bbc0cd83090082266c14e802d05c20cac20c81f3054e10fa020c0e30d7631941c0815f16b6115a00cc00d003200ce019884e8033003400c8037909e00046f485970fa10066020841d00f6123c177819b01c60034261803705b622c44cd806906a22d6c2668019073216d442781b118350106000831b07f600de20e807b05de0034153884f00560e0c01b802307a60e1c6cb8350806f1c0c266402b9c062e5c3e0400d9a4e22cc006802b004e00dc01dc039116100de1d08445131a10c4687848117b23b22015cd27005500c624c8be7013e0db2015c8b30002165c006884f00622064000818d041a00ac1fd4031831a0e8401b812f007222c42188d0f00623b042a487d1102613cc2498127103d00e62c8800080630e84097818d041610c468785b9006100de0008037103a03cc1fd4037800206341fd820b0862343c2dc800500630a141298ec10816076c06a402b80020c241058d0f054e0a1402083c280530c2c05f8539092e00c44e78ba6804f165c000402581c6066c24e809505f20e8c1f7401f957a04b4027401b8c7218c4149400d916600040068655186d003600688a68033104c1268076801b349c006400f839a102a006c8b30336213c1a6802480130c241ea829908260b841108e41000e07b4713400387aa066c07183bb08da073c4dd4001800600340008019001e00240d680b4801300241a287808033000c000800f001a0f3403582bb036a0d14004838f04fa006407f801f060e127c1e38027010e113417e800700360ce40fb839c804f3bac0d180b705f9007e00485a500c9006600f8001001a06d413e8395080e000c1e6806b05760d14004838f00ce009c3c08037067200a4351826900c20062014c339060e06d413e8395080e0aec1e6838f0d320bfc11e8007016e1b9417d840b071a048a013c00f00120d1445387dd00ca1b2464089310f462b842d280aa803f000466b800c8033001c11c82fd1589003e0078028800300640008003003e003c004800d00b2)) (q (ReplayFast.packedGroup 4 0x229c003c0010b22000400880010b2200042cb8003001a00e400788b10036001c0de884f07b6007425e816d000219545168f3b0a45003e00085911162001c47983db109d001e45980010b2200042cb8003000e003604d88190013000400188b10772089418989b3084d001e00085910036001c004884f004219941a988810a4a1eb43d1862d132a254c16a8243197100260018001116200945874007801e000c45880091149000e00d817d0fba0004001800d00360594003865502f200464588445161d001e0018019003e1abc00988c301a2000400c86af0006007c009800707c2011446e81d300360c0473f80108027000c00c801f00a6000432a8003000e006400f86650f420f8402281d306020b72006c01919ae00344594011911a21dc01f8012801b0064001803100a6006401185ed013e04f443382030036054c43e40038fba00640db8007004e00e4458881903760ef40018367037a3a7400640038036000c39388b280071f74000801919ae000c00788c30022164447c4011813e06dc0cd83a303c2168400b8daa8007000400c801b00fa05c4011809f0caa001c306859b0cca165c51688b104f20a041bc84bd0006055c40c8007043e005400c81b703760ef4008840b044e110c322400380062062011cd1f0031007e0e9819b0792) (q (ReplayFast.packedGroup 2 0x1c0f488b300220fdc30c800d052a2b3c20585030005001601c800480070bac001401184ea000a000c003044a0002007c3b90005001e00382f6801b3094006400b8caa0002002c007003600f40148007173622c400580030146085c0078acf000a2cca007c0030002028c218849f029e14fc13083e2801b) (ReplayFast.packedGroup 0 0x1c8027103222c400281b70016003c0dd843500020024229807b058a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482636 : (runProg 6 (evenMask 217) (s2482636,get4 s2482636 0) p2482636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h52 h58 h64 h94 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2482636 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z969 u67 67),(R Z1869 u116 116),(R Z2855 u103 103)⟩,⟨⟨Z456,Z4056,Z456,Z456⟩,Z1196,Z2214,(R u121 Z3150 121)⟩,⟨Z597,(R Z1393 u123 123),Z2411,Z3382⟩,⟨Z794,Z1585,(R (R Z2641 u116 116) u123 123),Z3759⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,(R Z1018 u116 116),Z2028,(R Z2908 u116 116)⟩,⟨⟨Z486,Z4077,Z486,Z486⟩,Z1223,(R Z2270 u124 124),(R u94 Z3204 94)⟩,⟨Z665,(R Z1469 u30 30),(R (R Z2458 u44 44) u64 64),Z3472⟩,⟨(R u65 Z845 65),Z1606,(R u52 Z2663 52),Z3858⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4012,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1088,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z531,Z4110,Z531,Z531⟩,(R u121 Z1271 121),Z2342,Z3257⟩,⟨(R u7 Z722 7),(R u94 Z1537 94),Z2483,Z3575⟩,⟨Z897,Z1651,Z2780,Z3879⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4033,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),Z2158,(R u57 Z3013 57)⟩,⟨⟨Z575,Z4147,Z575,Z575⟩,(R u94 Z1325 94),Z2373,Z3310⟩,⟨Z764,Z1555,Z2577,Z3689⟩,⟨Z926,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2803,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u52 Z980 52),(R u101 Z1901 101),(R u52 Z2860 52)⟩,⟨⟨Z470,Z4060,Z470,Z470⟩,Z1202,(R Z2221 u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z629,Z1425,Z2418,Z3388⟩,⟨Z798,Z1590,(R Z2646 u123 123),Z3764⟩⟩,⟨⟨⟨Z181,Z3997,Z181,Z181⟩,(R Z1022 u116 116),Z2049,(R u57 Z2919 57)⟩,⟨⟨Z493,(R u33 Z4087 33),Z493,Z493⟩,Z1227,(R u101 Z2304 101),(R Z3232 u64 64)⟩,⟨(R u94 Z688 94),(R u94 Z1476 94),Z2463,Z3506⟩,⟨(R u65 Z853 65),(R (R Z1630 u30 30) u64 64),(R u101 Z2729 101),Z3862⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4017,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1111 94),(R u121 Z2106 121),(R u121 Z2978 121)⟩,⟨⟨(R Z541 u67 67),Z4133,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u121 Z1279 121),Z2356,Z3261⟩,⟨(R u71 Z739 71),(R u94 Z1541 94),Z2487,Z3591⟩,⟨Z903,Z1751,Z2786,Z3883⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4038,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1167 71),Z2166,(R u57 Z3106 57)⟩,⟨⟨Z579,Z4152,Z579,Z579⟩,Z1341,Z2377,(R Z3315 u124 124)⟩,⟨Z772,Z1559,(R Z2589 u116 116),Z3713⟩,⟨Z945,Z1845,Z2811,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3981,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z991 u28 28),(R u101 Z1934 101),(R Z2883 u64 64)⟩,⟨⟨Z477,(R u33 Z4065 33),Z477,Z477⟩,Z1212,Z2253,(R u94 Z3188 94)⟩,⟨Z638,Z1432,Z2427,Z3428⟩,⟨Z802,Z1595,(R u60 (R u52 Z2652 52) 60),Z3823⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,Z1058,Z2054,(R u121 Z2931 121)⟩,⟨⟨(R (R Z515 u3 3) u9 9),(R u33 Z4095 33),(R (R Z515 u3 3) u9 9),(R (R Z515 u3 3) u9 9)⟩,Z1232,(R u101 Z2313 101),(R Z3236 u64 64)⟩,⟨(R u94 Z698 94),(R u94 Z1529 94),Z2468,Z3563⟩,⟨Z864,(R u94 Z1634 94),(R u101 Z2740 101),Z3867⟩⟩,⟨⟨⟨Z334,Z4022,Z334,Z334⟩,(R u94 Z1120 94),(R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58),(R u121 Z2982 121)⟩,⟨⟨Z547,Z4138,Z547,Z547⟩,Z1296,Z2362,Z3293⟩,⟨(R u71 Z746 71),(R u94 Z1545 94),(R u121 Z2525 121),Z3614⟩,⟨Z907,Z1755,Z2792,Z3940⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4044,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1174 71),Z2170,(R u121 Z3132 121)⟩,⟨⟨Z586,Z4157,Z586,Z586⟩,(R Z1364 u28 28),Z2381,Z3328⟩,⟨Z777,Z1566,(R Z2593 u116 116),Z3719⟩,⟨Z952,Z1853,Z2834,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u33 Z3985 33),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1002,(R u101 Z1939 101),Z2900⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,Z1219,Z2260,(R u94 Z3199 94)⟩,⟨(R Z649 u69 69),(R Z1443 u124 124),(R Z2434 u103 103),Z3439⟩,⟨Z806,Z1601,(R u60 (R u52 Z2658 52) 60),Z3833⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4008,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1073 u69 69),(R Z2058 u103 103),(R u121 Z2939 121)⟩,⟨⟨Z523,Z4106,Z523,Z523⟩,(R u57 Z1248 57),(R u101 Z2322 101),Z3247⟩,⟨(R u7 Z710 7),(R u94 Z1533 94),Z2476,Z3569⟩,⟨(R (R Z887 u2 2) u17 17),(R u94 Z1643 94),Z2753,Z3874⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4028,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),(R (R (R Z2142 u34 34) u41 41) u58 58),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4142,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1312 u28 28) u58 58),Z2369,Z3300⟩,⟨Z754,(R u94 Z1551 94),Z2541,Z3618⟩,⟨Z911,(R Z1761 u97 97),Z2797,Z3944⟩⟩,⟨⟨⟨Z436,Z4049,Z436,Z436⟩,Z1184,Z2201,(R u121 Z3142 121)⟩,⟨⟨Z593,Z4163,Z593,Z593⟩,(R Z1389 u123 123),(R (R Z2404 u39 39) u45 45),Z3339⟩,⟨Z787,Z1579,Z2632,Z3754⟩,⟨Z961,(R Z1865 u116 116),Z2841,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3973,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,(R Z1870 u116 116),(R Z2856 u103 103)⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,Z1197,(R Z2217 u123 123),Z3155⟩,⟨Z598,Z1421,Z2412,Z3384⟩,⟨Z795,Z1586,(R (R Z2642 u116 116) u123 123),Z3760⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3993,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R Z1019 u116 116),(R (R Z2034 u38 38) u39 39),Z2909⟩,⟨⟨Z487,Z4078,Z487,Z487⟩,Z1224,(R Z2272 u124 124),Z3205⟩,⟨(R Z678 u30 30),(R Z1470 u30 30),(R (R Z2460 u44 44) u64 64),Z3489⟩,⟨(R u65 Z847 65),Z1614,(R u60 (R u52 Z2664 52) 60),Z3859⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1089,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z535,Z4112,Z535,Z535⟩,(R u121 Z1274 121),Z2345,(R Z3258 u123 123)⟩,⟨(R u7 Z725 7),(R u94 Z1538 94),Z2484,Z3578⟩,⟨Z899,Z1657,Z2781,Z3880⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4034,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),Z2161,(R u57 Z3015 57)⟩,⟨⟨Z576,Z4148,Z576,Z576⟩,(R u94 Z1326 94),Z2374,(R Z3311 u124 124)⟩,⟨Z768,Z1556,Z2586,Z3707⟩,⟨Z935,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2804,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u52 Z983 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u52 Z2866 52)⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,Z1205,(R Z2222 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z631,Z1426,Z2420,Z3390⟩,⟨Z799,Z1591,(R u52 Z2648 52),Z3778⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,Z1023,Z2050,(R u57 Z2922 57)⟩,⟨⟨Z500,(R u33 Z4089 33),Z500,Z500⟩,Z1228,(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨(R u94 Z690 94),Z1499,Z2464,Z3515⟩,⟨(R u65 Z854 65),(R (R Z1631 u28 28) u64 64),(R u101 Z2732 101),Z3863⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4018,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1113 94),(R u121 Z2109 121),(R u121 Z2979 121)⟩,⟨⟨(R Z544 u67 67),Z4134,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1280 121),Z2358,(R Z3262 u123 123)⟩,⟨(R u71 Z740 71),(R u94 Z1542 94),(R u121 Z2516 121),Z3596⟩,⟨Z904,Z1752,Z2788,Z3885⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4041,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1169 71),Z2167,(R u57 Z3112 57)⟩,⟨⟨Z581,Z4153,Z581,Z581⟩,Z1355,Z2378,(R Z3316 u124 124)⟩,⟨Z773,Z1560,(R Z2590 u116 116),Z3715⟩,⟨Z947,Z1846,Z2815,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,Z997,(R u101 Z1936 101),Z2887⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,Z1213,Z2254,(R u94 Z3193 94)⟩,⟨Z641,Z1434,(R Z2430 u103 103),Z3432⟩,⟨Z803,Z1597,(R u52 Z2653 52),Z3825⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z1062,Z2055,(R u121 Z2932 121)⟩,⟨⟨(R (R Z519 u3 3) u9 9),(R u33 Z4099 33),(R (R Z519 u3 3) u9 9),(R (R Z519 u3 3) u9 9)⟩,Z1235,(R u101 Z2316 101),Z3240⟩,⟨Z700,(R u94 Z1530 94),Z2470,Z3564⟩,⟨Z875,(R u94 Z1635 94),(R u101 Z2742 101),Z3868⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4025,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R (R (R Z2139 u34 34) u41 41) u44 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,(R (R Z1309 u28 28) u30 30),Z2366,Z3294⟩,⟨(R u71 Z748 71),(R u94 Z1546 94),(R u121 Z2529 121),Z3615⟩,⟨Z908,Z1756,Z2793,Z3941⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4045,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1175 71),(R (R (R Z2191 u35 35) u41 41) u44 44),(R u121 Z3136 121)⟩,⟨⟨Z587,Z4158,Z587,Z587⟩,(R Z1366 u28 28),Z2382,Z3331⟩,⟨Z778,Z1568,Z2594,Z3722⟩,⟨Z954,Z1855,Z2836,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1004,(R u101 Z1940 101),Z2901⟩,⟨⟨Z482,Z4073,Z482,Z482⟩,Z1220,Z2262,(R u94 Z3200 94)⟩,⟨(R Z651 u69 69),(R Z1444 u124 124),Z2435,Z3443⟩,⟨Z808,Z1602,(R u52 Z2660 52),Z3835⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4009,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z1074 u69 69),(R Z2059 u103 103),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,(R u121 Z1265 121),Z2325,Z3251⟩,⟨(R u7 Z713 7),(R u94 Z1534 94),Z2478,Z3570⟩,⟨Z891,(R u94 Z1644 94),Z2764,Z3875⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4029,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1145 7),(R (R (R Z2143 u34 34) u44 44) u58 58),(R u57 Z3010 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4143,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1313 u30 30) u58 58),Z2370,Z3304⟩,⟨Z758,(R u94 Z1552 94),(R u52 Z2554 52),Z3619⟩,⟨Z913,(R Z1763 u97 97),Z2798,Z3945⟩⟩,⟨⟨⟨Z440,Z4050,Z440,Z440⟩,Z1187,Z2203,(R u121 Z3143 121)⟩,⟨⟨Z594,Z4164,Z594,Z594⟩,(R Z1390 u123 123),(R (R Z2406 u39 39) u45 45),Z3341⟩,⟨Z788,Z1580,Z2633,Z3756⟩,⟨(R Z964 u67 67),Z1866,Z2843,(R u33 Z3966 33)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u101 Z1891 101),(R Z2858 u103 103)⟩,⟨⟨Z467,Z4058,Z467,Z467⟩,Z1199,(R Z2219 u123 123),Z3158⟩,⟨Z599,Z1422,Z2414,Z3385⟩,⟨Z796,Z1588,(R (R Z2644 u116 116) u123 123),Z3762⟩⟩,⟨⟨⟨Z179,Z3994,Z179,Z179⟩,(R Z1020 u116 116),(R (R Z2035 u38 38) u39 39),(R Z2910 u116 116)⟩,⟨⟨Z488,(R u33 Z4079 33),Z488,Z488⟩,Z1225,(R Z2273 u124 124),Z3211⟩,⟨(R u94 Z681 94),(R u94 Z1474 94),(R (R Z2461 u44 44) u64 64),Z3501⟩,⟨(R u65 Z849 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u60 (R u52 Z2665 52) 60),Z3860⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4015,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u94 Z1107 94),(R u121 Z2100 121),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z538,Z4113,Z538,Z538⟩,(R u121 Z1276 121),Z2348,(R Z3259 u123 123)⟩,⟨(R u71 Z733 71),(R u94 Z1539 94),Z2485,Z3579⟩,⟨Z901,Z1749,Z2783,Z3881⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4035,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1163 71),Z2164,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z577,Z4149,Z577,Z577⟩,(R u94 Z1331 94),Z2375,(R Z3312 u124 124)⟩,⟨Z770,Z1557,Z2587,Z3708⟩,⟨(R (R Z940 u3 3) u17 17),Z1818,Z2805,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u52 Z986 52),(R u101 Z1932 101),(R u52 Z2872 52)⟩,⟨⟨Z473,Z4063,Z473,Z473⟩,Z1209,Z2250,(R (R Z3183 u30 30) u58 58)⟩,⟨Z632,Z1428,Z2421,Z3425⟩,⟨Z800,Z1592,(R u60 (R u52 Z2649 52) 60),Z3780⟩⟩,⟨⟨⟨Z183,Z3999,Z183,Z183⟩,Z1054,Z2051,(R u57 Z2925 57)⟩,⟨⟨Z503,(R u33 Z4091 33),Z503,Z503⟩,Z1229,(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨(R u94 Z694 94),(R u94 Z1527 94),Z2465,Z3545⟩,⟨(R u65 Z856 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2734 101),Z3864⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4019,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1116 94),(R Z2112 u97 97),(R u121 Z2980 121)⟩,⟨⟨(R Z545 u67 67),Z4135,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1282,Z2359,(R Z3263 u123 123)⟩,⟨(R u71 Z742 71),(R u94 Z1543 94),(R u121 Z2519 121),Z3610⟩,⟨Z905,Z1753,Z2790,Z3886⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4042,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1171 71),Z2168,(R u57 Z3118 57)⟩,⟨⟨Z583,Z4154,Z583,Z583⟩,(R Z1362 u28 28),Z2379,Z3318⟩,⟨Z774,Z1562,(R Z2591 u116 116),Z3716⟩,⟨Z948,Z1848,(R (R Z2829 u39 39) u53 53),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,Z999,(R u101 Z1937 101),Z2888⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,Z1215,Z2256,(R u94 Z3194 94)⟩,⟨(R Z646 u69 69),Z1437,(R Z2432 u103 103),Z3433⟩,⟨Z804,Z1598,(R u60 (R u52 Z2655 52) 60),Z3829⟩⟩,⟨⟨⟨Z187,(R u33 Z4003 33),Z187,Z187⟩,(R Z1070 u69 69),Z2056,(R u121 Z2933 121)⟩,⟨⟨Z520,(R u33 Z4101 33),Z520,Z520⟩,(R u57 Z1239 57),(R u101 Z2317 101),Z3241⟩,⟨Z705,(R u94 Z1531 94),Z2472,Z3566⟩,⟨Z879,(R u94 Z1636 94),(R u101 Z2745 101),Z3872⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4026,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4140,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2367,Z3298⟩,⟨(R u71 Z749 71),(R u94 Z1547 94),(R u121 Z2532 121),Z3616⟩,⟨Z909,Z1758,Z2794,Z3942⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4046,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1177,(R (R Z2193 u41 41) u44 44),(R u121 Z3137 121)⟩,⟨⟨Z588,Z4160,Z588,Z588⟩,Z1378,Z2388,Z3333⟩,⟨Z780,Z1569,(R u52 Z2601 52),Z3724⟩,⟨Z956,Z1857,Z2837,Z3963⟩⟩⟩,⟨⟨⟨⟨Z87,Z3990,Z87,Z87⟩,Z1007,Z1957,(R Z2906 u116 116)⟩,⟨⟨Z484,Z4074,Z484,Z484⟩,Z1221,Z2264,(R u94 Z3202 94)⟩,⟨Z652,(R Z1446 u124 124),Z2439,Z3458⟩,⟨(R u65 Z840 65),Z1603,(R u60 (R u52 Z2661 52) 60),Z3841⟩⟩,⟨⟨⟨Z284,Z4010,Z284,Z284⟩,Z1076,(R Z2060 u103 103),(R u121 Z2941 121)⟩,⟨⟨Z526,Z4108,Z526,Z526⟩,(R u121 Z1268 121),Z2329,Z3252⟩,⟨(R u7 Z714 7),(R u94 Z1535 94),Z2479,Z3572⟩,⟨Z892,(R u94 Z1646 94),Z2768,Z3876⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4030,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),Z2145,(R u57 Z3011 57)⟩,⟨⟨Z573,Z4145,Z573,Z573⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2371,Z3305⟩,⟨Z761,Z1553,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3620⟩,⟨Z915,Z1799,Z2799,(R u33 Z3946 33)⟩⟩,⟨⟨⟨Z452,(R u33 Z4051 33),Z452,Z452⟩,Z1191,Z2205,(R u121 Z3144 121)⟩,⟨⟨Z595,Z4167,Z595,Z595⟩,(R Z1391 u123 123),(R (R Z2408 u39 39) u45 45),Z3351⟩,⟨Z790,Z1583,Z2636,Z3757⟩,⟨(R Z966 u67 67),(R Z1867 u116 116),Z2845,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3975,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u52 Z974 52),(R u101 Z1892 101),Z2859⟩,⟨⟨Z469,Z4059,Z469,Z469⟩,Z1200,(R Z2220 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z1423,Z2415,Z3386⟩,⟨Z797,Z1589,(R (R Z2645 u116 116) u123 123),Z3763⟩⟩,⟨⟨⟨Z180,Z3995,Z180,Z180⟩,(R Z1021 u116 116),Z2048,(R Z2911 u116 116)⟩,⟨⟨Z491,(R u33 Z4085 33),Z491,Z491⟩,Z1226,(R Z2274 u124 124),Z3231⟩,⟨(R u94 Z684 94),(R u94 Z1475 94),Z2462,Z3505⟩,⟨(R u65 Z851 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u60 (R u52 Z2667 52) 60),Z3861⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4016,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u94 Z1110 94),(R u121 Z2102 121),(R u121 Z2977 121)⟩,⟨⟨(R Z540 u67 67),Z4132,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u121 Z1277 121),(R (R Z2353 u38 38) u45 45),(R Z3260 u123 123)⟩,⟨(R u71 Z736 71),(R u94 Z1540 94),Z2486,Z3589⟩,⟨Z902,Z1750,Z2784,Z3882⟩⟩,⟨⟨⟨Z386,(R u33 Z4036 33),Z386,Z386⟩,(R u71 Z1165 71),Z2165,Z3105⟩,⟨⟨Z578,Z4151,Z578,Z578⟩,Z1338,Z2376,(R Z3313 u124 124)⟩,⟨Z771,Z1558,(R Z2588 u116 116),Z3710⟩,⟨Z944,(R (R (R Z1840 u34 34) u35 35) u44 44),Z2806,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3980,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u52 Z989 52),(R u101 Z1933 101),(R u52 Z2878 52)⟩,⟨⟨Z476,Z4064,Z476,Z476⟩,Z1210,Z2251,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z635,Z1431,Z2424,Z3427⟩,⟨Z801,Z1594,(R u52 Z2650 52),Z3784⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,Z1056,Z2052,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨(R (R Z514 u3 3) u9 9),(R u33 Z4093 33),(R (R Z514 u3 3) u9 9),(R (R Z514 u3 3) u9 9)⟩,Z1231,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨(R u94 Z697 94),(R u94 Z1528 94),Z2466,Z3548⟩,⟨Z859,(R u94 Z1633 94),(R u101 Z2738 101),Z3866⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u33 Z4020 33),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u94 Z1117 94),Z2117,(R u121 Z2981 121)⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,Z1288,Z2361,Z3292⟩,⟨(R u71 Z745 71),(R u94 Z1544 94),(R u121 Z2523 121),Z3613⟩,⟨Z906,Z1754,Z2791,Z3939⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4043,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1172 71),Z2169,(R (R Z3129 u45 45) u53 53)⟩,⟨⟨Z584,Z4156,Z584,Z584⟩,(R Z1363 u28 28),Z2380,Z3326⟩,⟨Z775,Z1563,Z2592,Z3718⟩,⟨Z950,Z1849,Z2833,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,(R u101 Z1938 101),Z2889⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,Z1217,Z2258,Z3198⟩,⟨(R Z647 u69 69),(R Z1442 u124 124),(R Z2433 u103 103),Z3437⟩,⟨Z805,Z1600,(R u60 (R u52 Z2656 52) 60),Z3830⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4005,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z1072 u69 69),Z2057,(R u121 Z2934 121)⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,(R u57 Z1242 57),(R u101 Z2320 101),Z3246⟩,⟨(R u7 Z707 7),(R u94 Z1532 94),Z2473,Z3568⟩,⟨Z882,Z1641,Z2748,Z3873⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4027,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4141,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2368,Z3299⟩,⟨(R u71 Z751 71),(R u94 Z1550 94),(R Z2537 u97 97),Z3617⟩,⟨Z910,(R Z1760 u97 97),Z2796,Z3943⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4048,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1182,(R (R (R Z2194 u35 35) u41 41) u44 44),(R u121 Z3138 121)⟩,⟨⟨Z591,Z4161,Z591,Z591⟩,Z1384,Z2389,Z3337⟩,⟨Z785,Z1574,(R (R Z2620 u35 35) u49 49),Z3743⟩,⟨Z958,Z1859,Z2839,Z3964⟩⟩⟩,⟨⟨⟨⟨Z141,Z3991,Z141,Z141⟩,Z1017,Z2011,(R Z2907 u116 116)⟩,⟨⟨Z485,Z4075,Z485,Z485⟩,Z1222,Z2267,(R u94 Z3203 94)⟩,⟨Z653,Z1447,(R (R Z2456 u44 44) u64 64),Z3469⟩,⟨(R u65 Z843 65),Z1604,(R u60 (R u52 Z2662 52) 60),Z3854⟩⟩,⟨⟨⟨Z288,Z4011,Z288,Z288⟩,Z1080,(R Z2061 u103 103),(R u121 Z2942 121)⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,(R u121 Z1270 121),Z2341,Z3253⟩,⟨(R u7 Z720 7),(R u94 Z1536 94),Z2482,Z3574⟩,⟨Z894,(R u94 Z1647 94),Z2771,Z3878⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4032,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),Z2148,(R u57 Z3012 57)⟩,⟨⟨Z574,Z4146,Z574,Z574⟩,Z1322,Z2372,Z3306⟩,⟨Z762,Z1554,Z2573,Z3658⟩,⟨Z917,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2801,Z3948⟩⟩,⟨⟨⟨Z453,Z4053,Z453,Z453⟩,Z1193,Z2207,(R u121 Z3149 121)⟩,⟨Z596,(R Z1392 u123 123),Z2409,Z3353⟩,⟨Z791,Z1584,Z2639,Z3758⟩,⟨(R Z968 u67 67),(R Z1868 u116 116),Z2850,Z3971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482636 ok2482636)
