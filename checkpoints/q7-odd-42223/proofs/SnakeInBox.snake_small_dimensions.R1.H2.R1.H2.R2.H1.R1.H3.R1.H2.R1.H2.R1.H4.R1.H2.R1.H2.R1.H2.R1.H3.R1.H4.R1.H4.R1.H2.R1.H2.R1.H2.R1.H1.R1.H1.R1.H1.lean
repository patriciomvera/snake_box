import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2462742 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1728595) (lf 3260675) (lf 141839281831940)) (node (lf 33537319477269) (lf 68725718491165) (lf 3359067) (lf 33537319477269)) (node (lf 19864535048) (lf 131407277777123) (lf 19864535048) (lf 19864535048)) (node (lf 12685107373) (lf 811059) (lf 12685107373) (lf 12685107373))) (node (node (lf 95118293082253) (lf 102762974708232082422267924) (lf 3211543) (lf 95118293082253)) (node (lf 12819112095) (lf 1826911) (lf 3506535) (lf 12819112095)) (node (lf 8707709974640019669132) (lf 1941613) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8523341883) (lf 974951) (lf 8523341883) (lf 8523341883))) (node (node (lf 14027071633) (lf 8191327264458147414166) (lf 3424567) (lf 14027071633)) (node (lf 123156108116112) (lf 12986944728738332016672) (lf 3391869) (lf 123156108116112)) (node (lf 1466531) (lf 139104127590605) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 8523833403) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1237015) (lf 14832853147) (lf 3227975) (lf 1237015)) (node (lf 11611185285) (lf 1876069) (lf 1736788) (lf 11611185285)) (node (lf 94905178124557991190806554) (lf 139654017663150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1477229061658411016) (lf 14093884496544902529086) (lf 1477229061658411016) (lf 1477229061658411016)))) (node (node (node (lf 872488965) (lf 14430150867) (lf 3482023) (lf 872488965)) (node (lf 121506572230805) (lf 139103053766869) (lf 3490145) (lf 121506572230805)) (node (lf 10994736874783114616866) (lf 9076870068535266394278) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 139100906021021) (lf 2023603) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1302673) (lf 121510330785941) (lf 3178785) (lf 1302673)) (node (lf 12819095703) (lf 52232909938719) (lf 3408241) (lf 12819095703)) (node (lf 12819243183) (lf 68726792478765) (lf 12819243183) (lf 12819243183)) (node (lf 105015844126878) (lf 2023639) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 10403111059) (lf 1777753) (lf 3359035) (lf 10403111059)) (node (lf 11476983971) (lf 9445746397715736690848) (lf 3506557) (lf 11476983971)) (node (lf 1466533) (lf 1135037413930598604) (lf 1466533) (lf 1466533)) (node (lf 125358554259588) (lf 14020088513050675347516) (lf 125358554259588) (lf 125358554259588))) (node (node (lf 10604437650) (lf 1810525) (lf 3195211) (lf 10604437650)) (node (lf 319523) (lf 13134604253569890156580) (lf 1884262) (lf 319523)) (node (lf 846779546229620890) (lf 974965) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15705260236) (lf 1153061708850118878) (lf 15705260236) (lf 15705260236)))) (node (node (node (lf 13221601413) (lf 14430134419) (lf 3162383) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 123709890928797) (lf 3424613) (lf 8117414155484147122316)) (node (lf 129205167022243) (lf 15638249700) (lf 129205167022243) (lf 129205167022243)) (node (lf 139100905906333) (lf 135255098540210) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1187857) (lf 972894631594852500) (lf 3457321) (lf 1187857)) (node (lf 6509830175) (lf 140202833862815) (lf 3506545) (lf 6509830175)) (node (lf 12819226791) (lf 8389501005) (lf 12819226791) (lf 12819226791)) (node (lf 175926021685280) (lf 2105561) (lf 175926021685280) (lf 175926021685280))) (node (node (lf 46731190509587) (lf 6510288981) (lf 3375425) (lf 46731190509587)) (node (lf 3020202019) (lf 6913024035) (lf 3408255) (lf 3020202019)) (node (lf 103366039732372) (lf 7449960551) (lf 103366039732372) (lf 103366039732372)) (node (lf 1753287) (lf 141304224653533) (lf 1753287) (lf 1753287))) (node (node (lf 50031738724379) (lf 68725718605853) (lf 3391829) (lf 50031738724379)) (node (lf 843815) (lf 1062977070778040484) (lf 102265050841116) (lf 843815)) (node (lf 8389107771) (lf 958515) (lf 8389107771) (lf 8389107771)) (node (lf 15906611405) (lf 17249067261) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 139273) (lf 46734814781461) (lf 3293455) (lf 139273)) (node (lf 6375612447) (lf 139103053717709) (lf 3359079) (lf 6375612447)) (node (lf 130303739125901) (lf 15906726115) (lf 130303739125901) (lf 130303739125901)) (node (lf 516143) (lf 8523800679) (lf 516143) (lf 516143))) (node (node (lf 10035389081661512712200) (lf 103367511432038939215151126) (lf 3326251) (lf 10035389081661512712200)) (node (lf 10625756950164884652048) (lf 53332690051105) (lf 3449251) (lf 10625756950164884652048)) (node (lf 1466419) (lf 68726792233005) (lf 1466419) (lf 1466419)) (node (lf 5704884293) (lf 8389615723) (lf 5704884293) (lf 5704884293))) (node (node (lf 14295408787) (lf 6376087579) (lf 3506497) (lf 14295408787)) (node (lf 6778298373) (lf 15772475619) (lf 3539327) (lf 6778298373)) (node (lf 1396180759026647062) (lf 7449927727) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 5973352457) (lf 140754468700348) (lf 5973352457) (lf 5973352457))) (node (node (lf 120409073868947) (lf 68725987057741) (lf 3359063) (lf 120409073868947)) (node (lf 15436464295) (lf 13208400242012121219142) (lf 126458199326806) (lf 15436464295)) (node (lf 4094009373) (lf 1007715) (lf 4094009373) (lf 4094009373)) (node (lf 794705) (lf 141304291885280) (lf 794705) (lf 794705))))) (node (node (node (node (lf 1335429) (lf 5839167571) (lf 3285391) (lf 1335429)) (node (lf 51129237020685) (lf 123709890978005) (lf 3277151) (lf 51129237020685)) (node (lf 19864518664) (lf 131407277777095) (lf 19864518664) (lf 19864518664)) (node (lf 12685107357) (lf 679987) (lf 12685107357) (lf 12685107357))) (node (node (lf 95118293049477) (lf 102762974726246480931749908) (lf 3277079) (lf 95118293049477)) (node (lf 10671579287) (lf 69825498701915) (lf 3539303) (lf 10671579287)) (node (lf 8707709976289488437388) (lf 7315742821) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 69823216705567) (lf 974935) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 1204243) (lf 9076798002144061571222) (lf 3473719) (lf 1204243)) (node (lf 1335331) (lf 12986944727638820388896) (lf 3416479) (lf 1335331)) (node (lf 1466515) (lf 139104127590573) (lf 1466515) (lf 1466515)) (node (lf 125908377182341) (lf 8255135803) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 5838659603) (lf 14967070931) (lf 3424585) (lf 5838659603)) (node (lf 15369347237) (lf 13134604257418382426180) (lf 1753174) (lf 15369347237)) (node (lf 855787295844221098) (lf 24696963180) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 181426532859980) (lf 14093884496544902398014) (lf 181426532859980) (lf 181426532859980)))) (node (node (node (lf 2483101701) (lf 14698586323) (lf 3514795) (lf 2483101701)) (node (lf 121506572181645) (lf 121510733455517) (lf 3514795) (lf 121506572181645)) (node (lf 102815948431523) (lf 9076843046387410583718) (lf 102815948431523) (lf 102815948431523)) (node (lf 12684992669) (lf 1859795) (lf 12684992669) (lf 12684992669))) (node (node (lf 1433745) (lf 117112149942421) (lf 3375401) (lf 1433745)) (node (lf 14966579351) (lf 12913288357932669026334) (lf 3441009) (lf 14966579351)) (node (lf 11745452199) (lf 8389501029) (lf 11745452199) (lf 11745452199)) (node (lf 139650795946142) (lf 17114783975) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 14161207443) (lf 53332287348821) (lf 3391803) (lf 14161207443)) (node (lf 15235113123) (lf 9445746396616225063072) (lf 3539325) (lf 15235113123)) (node (lf 1466517) (lf 1067481769849749676) (lf 1466517) (lf 1466517)) (node (lf 1630279) (lf 14020088513050675216444) (lf 1630279) (lf 1630279))) (node (node (lf 1269787) (lf 53332555817045) (lf 3244363) (lf 1269787)) (node (lf 6912532515) (lf 13134604257418382180388) (lf 2064508) (lf 6912532515)) (node (lf 1548349) (lf 1007733) (lf 1548349) (lf 1548349)) (node (lf 1679437) (lf 1153061708850118846) (lf 1679437) (lf 1679437)))) (node (node (node (lf 13221666949) (lf 14698569875) (lf 3211535) (lf 13221666949)) (node (lf 8117414157133615890572) (lf 139103322218701) (lf 3457381) (lf 8117414157133615890572)) (node (lf 1417261) (lf 7315742763) (lf 1417261) (lf 1417261)) (node (lf 1564735) (lf 8389566565) (lf 1564735) (lf 1564735))) (node (node (lf 1140957193) (lf 990909030104334484) (lf 3522857) (lf 1140957193)) (node (lf 2214830097) (lf 140202699612375) (lf 3539313) (lf 2214830097)) (node (lf 16040452263) (lf 8389500973) (lf 16040452263) (lf 16040452263)) (node (lf 175926021685280) (lf 1908953) (lf 175926021685280) (lf 175926021685280))) (node (node (lf 46731190509573) (lf 14564384981) (lf 3408193) (lf 46731190509573)) (node (lf 6778298403) (lf 15504023779) (lf 3441023) (lf 6778298403)) (node (lf 1396149972701069334) (lf 8523735147) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1884359) (lf 139104127525053) (lf 1884359) (lf 1884359))) (node (node (lf 10404368998033204142098) (lf 53332555767885) (lf 3424597) (lf 10404368998033204142098)) (node (lf 6912598055) (lf 1044961022799544484) (lf 125354795368476) (lf 6912598055)) (node (lf 33539064438813) (lf 1007735) (lf 33539064438813) (lf 33539064438813)) (node (lf 1712209) (lf 141304359002337) (lf 1712209) (lf 1712209)))) (node (node (node (lf 24740957921293) (lf 102762974726248130400632900) (lf 3326223) (lf 24740957921293)) (node (lf 6375596055) (lf 121510330736797) (lf 3408231) (lf 6375596055)) (node (lf 130303739076749) (lf 16040943843) (lf 130303739076749) (lf 130303739076749)) (node (lf 516127) (lf 8523800663) (lf 516127) (lf 516127))) (node (node (lf 10805715085) (lf 103367511405016791359471638) (lf 3522861) (lf 10805715085)) (node (lf 88521290514576) (lf 53332690018337) (lf 3187075) (lf 88521290514576)) (node (lf 483379) (lf 139104127639781) (lf 483379) (lf 483379)) (node (lf 6778691653) (lf 8389615707) (lf 6778691653) (lf 6778691653))) (node (node (lf 10537312389) (lf 104576584825608357357961242) (lf 3522881) (lf 10537312389)) (node (lf 11611185315) (lf 15504007331) (lf 1277980) (lf 11611185315)) (node (lf 1396180759831953430) (lf 8523735087) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1477229061658427460) (lf 139104060407996) (lf 1477229061658427460) (lf 1477229061658427460))) (node (node (lf 981871590655615122) (lf 68725987057693) (lf 3473751) (lf 981871590655615122)) (node (lf 2617548809) (lf 13208400242012121219110) (lf 139653412798566) (lf 2617548809)) (node (lf 8389107757) (lf 1007699) (lf 8389107757) (lf 8389107757)) (node (lf 6510223377) (lf 3195139) (lf 6510223377) (lf 6510223377))))) (node (node (node (node (lf 1335443) (lf 6107603027) (lf 3350935) (lf 1335443)) (node (lf 51131384569877) (lf 139103322218715) (lf 3318163) (lf 51131384569877)) (node (lf 1400875) (lf 127008828350631) (lf 1400875) (lf 1400875)) (node (lf 16980091067) (lf 111830139851395718072385586) (lf 16980091067) (lf 16980091067))) (node (node (lf 112711552966797) (lf 102762974726248130400518164) (lf 3326231) (lf 112711552966797)) (node (lf 12819095707) (lf 69825498701911) (lf 3285391) (lf 12819095707)) (node (lf 4228243495) (lf 8389501035) (lf 4228243495) (lf 4228243495)) (node (lf 140200551866543) (lf 2089207) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1812127763) (lf 9076770979996205891734) (lf 3506487) (lf 1812127763)) (node (lf 11208532131) (lf 9445746397716005191888) (lf 3441021) (lf 11208532131)) (node (lf 12550824099) (lf 130307497500845) (lf 12550824099) (lf 12550824099)) (node (lf 116561924366468) (lf 2072701) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 5838725143) (lf 14967070875) (lf 3490121) (lf 5838725143)) (node (lf 15369281669) (lf 13134604257418382426148) (lf 1835104) (lf 15369281669)) (node (lf 855787295844221082) (lf 24696963152) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794253) (lf 14093884496544365527102) (lf 1794253) (lf 1794253)))) (node (node (node (lf 4630585349) (lf 14295916691) (lf 3547567) (lf 4630585349)) (node (lf 6936696433977169445004) (lf 139103053766813) (lf 3375461) (lf 6936696433977169445004)) (node (lf 129204227498147) (lf 9076870067985174806694) (lf 129204227498147) (lf 129204227498147)) (node (lf 16980091053) (lf 1859763) (lf 16980091053) (lf 16980091053))) (node (node (lf 1433759) (lf 990910679573217476) (lf 3408169) (lf 1433759)) (node (lf 14966841503) (lf 140202833862875) (lf 3457393) (lf 14966841503)) (node (lf 12819226795) (lf 7315693645) (lf 12819226795) (lf 12819226795)) (node (lf 4228358177) (lf 17114783959) (lf 4228358177) (lf 4228358177))) (node (node (lf 7748434236364146507923) (lf 5973401685) (lf 3522875) (lf 7748434236364146507923)) (node (lf 8338730055520019054755) (lf 6913040483) (lf 3359103) (lf 8338730055520019054755)) (node (lf 1548437) (lf 1135037413930401964) (lf 1548437) (lf 1548437)) (node (lf 6912925767) (lf 14020088513050138345532) (lf 6912925767) (lf 6912925767))) (node (node (lf 32437673631771) (lf 68725987057755) (lf 3260747) (lf 32437673631771)) (node (lf 385063) (lf 130307766132933) (lf 2080894) (lf 385063)) (node (lf 4094124077) (lf 958563) (lf 4094124077) (lf 4094124077)) (node (lf 14832738501) (lf 1153061708849987774) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13221798021) (lf 981902380739747986) (lf 3244303) (lf 13221798021)) (node (lf 2214846487) (lf 123709890863261) (lf 3506533) (lf 2214846487)) (node (lf 11068532865973856010252) (lf 7449960491) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 516155) (lf 8389566549) (lf 516155) (lf 516155))) (node (node (lf 2214731785) (lf 990910679573102740) (lf 3195179) (lf 2214731785)) (node (lf 6509830173) (lf 1008928926708973726) (lf 3539315) (lf 6509830173)) (node (lf 16040583343) (lf 68726792429645) (lf 16040583343) (lf 16040583343)) (node (lf 21475344416) (lf 140753999036632) (lf 21475344416) (lf 21475344416))) (node (node (lf 1243008891726479364) (lf 15101272279) (lf 3440961) (lf 1243008891726479364)) (node (lf 3020201989) (lf 15772459235) (lf 3473791) (lf 3020201989)) (node (lf 1396180759832051750) (lf 7449960495) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 15436792007) (lf 140754468831452) (lf 15436792007) (lf 15436792007))) (node (node (lf 102814874558611) (lf 68725987057749) (lf 3473749) (lf 102814874558611)) (node (lf 127005338427555) (lf 1062975421309026468) (lf 138548935098396) (lf 127005338427555)) (node (lf 68723570860077) (lf 974947) (lf 68723570860077) (lf 68723570860077)) (node (lf 663629) (lf 17249067233) (lf 663629) (lf 663629)))) (node (node (node (lf 24740957888517) (lf 102762089264516544363790356) (lf 3490065) (lf 24740957888517)) (node (lf 10805829787) (lf 139103053717661) (lf 3424615) (lf 10805829787)) (node (lf 6936768500368374268044) (lf 16040943787) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1040447) (lf 1040503) (lf 1040447) (lf 1040447))) (node (node (lf 11879456909) (lf 103367511432038389123694614) (lf 3359031) (lf 11879456909)) (node (lf 123156108132508) (lf 12986944728738600517664) (lf 3219847) (lf 123156108132508)) (node (lf 417811) (lf 130307900350637) (lf 417811) (lf 417811)) (node (lf 5704818693) (lf 8389615675) (lf 5704818693) (lf 5704818693))) (node (node (lf 14295474325) (lf 14967087323) (lf 3547567) (lf 14295474325)) (node (lf 125905692565667) (lf 15772442787) (lf 1409068) (lf 125905692565667)) (node (lf 94905178124558541550665770) (lf 140203773485287) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1477229060987322376) (lf 2089087) (lf 1477229060987322376) (lf 1477229060987322376))) (node (node (lf 981886983952621714) (lf 68725718556749) (lf 3490135) (lf 981886983952621714)) (node (lf 19864535076) (lf 13208400238163494748198) (lf 19864535076) (lf 19864535076)) (node (lf 8389107741) (lf 1007667) (lf 8389107741) (lf 8389107741)) (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569))))) (node (node (node (node (lf 10872832132) (lf 5704933395) (lf 3391749) (lf 10872832132)) (node (lf 86322065875085) (lf 123709890977949) (lf 3408225) (lf 86322065875085)) (node (lf 32438747504683) (lf 9076870068535266394310) (lf 32438747504683) (lf 32438747504683)) (node (lf 103916399599773) (lf 2023635) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 148437157003280) (lf 119311307530437) (lf 3195163) (lf 148437157003280)) (node (lf 14966579355) (lf 69825498701855) (lf 3375473) (lf 14966579355)) (node (lf 11879702695) (lf 68726792478821) (lf 11879702695) (lf 11879702695)) (node (lf 140200551866527) (lf 2023655) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 10403094675) (lf 9076798002144061472918) (lf 3522871) (lf 10403094675)) (node (lf 15235063971) (lf 9445746397716005191840) (lf 3473789) (lf 15235063971)) (node (lf 12550824083) (lf 139104127393965) (lf 12550824083) (lf 12550824083)) (node (lf 125358017388676) (lf 14020088513050675347548) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 1252047977422446610) (lf 999920078253867162) (lf 3539273) (lf 1252047977422446610)) (node (lf 1368103) (lf 13134568224772871192612) (lf 1867876) (lf 1368103)) (node (lf 855787295844155546) (lf 24696946768) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1925339) (lf 14093884494345342271550) (lf 1925339) (lf 1925339)))) (node (node (node (lf 78582687194285503361908741) (lf 14698602707) (lf 3178765) (lf 78582687194285503361908741)) (node (lf 8117414157133615939732) (lf 139103322218709) (lf 3391845) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 15638257893) (lf 129205167038635) (lf 129205167038635)) (node (lf 16980091037) (lf 1728691) (lf 16980091037) (lf 16980091037))) (node (node (lf 11678236816) (lf 990910679573217428) (lf 3424553) (lf 11678236816)) (node (lf 1318945) (lf 140202833862871) (lf 3482023) (lf 1318945)) (node (lf 16040452267) (lf 7315693613) (lf 16040452267) (lf 16040452267)) (node (lf 21475344444) (lf 2105577) (lf 21475344444) (lf 21475344444))) (node (node (lf 1220629) (lf 6510288983) (lf 3350935) (lf 1220629)) (node (lf 1351717) (lf 7181492323) (lf 3383707) (lf 1351717)) (node (lf 1351829) (lf 1957999) (lf 1351829) (lf 1351829)) (node (lf 179227241136199) (lf 14020088509751603462204) (lf 179227241136199) (lf 179227241136199))) (node (node (lf 32437539397651) (lf 68725718605909) (lf 3342667) (lf 32437539397651)) (node (lf 6912598055) (lf 1062977070778040516) (lf 94568469331996) (lf 6912598055)) (node (lf 4094124061) (lf 958547) (lf 4094124061) (lf 4094124061)) (node (lf 15906480325) (lf 1148553160883421374) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 73733) (lf 1744981) (lf 3260687) (lf 73733)) (node (lf 4228128799) (lf 139103322218653) (lf 3539301) (lf 4228128799)) (node (lf 97318390292621) (lf 16040960235) (lf 97318390292621) (lf 97318390292621)) (node (lf 8523341883) (lf 7852564565) (lf 8523341883) (lf 8523341883))) (node (node (lf 5435957257) (lf 103367511432038939215151174) (lf 3309867) (lf 5435957257)) (node (lf 6509830161) (lf 1843297) (lf 3252619) (lf 6509830161)) (node (lf 11879694480) (lf 68726792429613) (lf 11879694480) (lf 11879694480)) (node (lf 21475328032) (lf 8523849851) (lf 21475328032) (lf 21475328032))) (node (node (lf 10537312403) (lf 15101272277) (lf 3473729) (lf 10537312403)) (node (lf 6778363941) (lf 15369789603) (lf 3506559) (lf 6778363941)) (node (lf 1396180759832051734) (lf 8523735143) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 5436383241) (lf 140754468831420) (lf 5436383241) (lf 5436383241))) (node (node (lf 120409073885339) (lf 53332555767837) (lf 3490133) (lf 120409073885339)) (node (lf 11678310562) (lf 1892455) (lf 102266124582956) (lf 11678310562)) (node (lf 68723570860061) (lf 974899) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223437) (lf 17249050849) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 9887797112474236461060) (lf 102762974726248130400632852) (lf 3277077) (lf 9887797112474236461060)) (node (lf 10805829783) (lf 139103053652125) (lf 3457383) (lf 10805829783)) (node (lf 8707709976289488486564) (lf 1071986469458690218) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4228341807) (lf 7986798679) (lf 4228341807) (lf 4228341807))) (node (node (lf 11879587985) (lf 9076798002144061571270) (lf 3408183) (lf 11879587985)) (node (lf 123156108132496) (lf 12986944728738600452128) (lf 3375485) (lf 123156108132496)) (node (lf 1532083) (lf 139104127639725) (lf 1532083) (lf 1532083)) (node (lf 11953940565911115702276) (lf 8523833435) (lf 11953940565911115702276) (lf 11953940565911115702276))) (node (node (lf 14295408773) (lf 14832853203) (lf 3227973) (lf 14295408773)) (node (lf 15369281699) (lf 1053968771944571042) (lf 1523770) (lf 15369281699)) (node (lf 94905178124558541550665754) (lf 131407344877742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1477229061658427400) (lf 69827243663455) (lf 1477229061658427400) (lf 1477229061658427400))) (node (node (lf 1286173) (lf 68725718556701) (lf 3539287) (lf 1286173)) (node (lf 162730271342600) (lf 13208400242012120989734) (lf 162730271342600) (lf 162730271342600)) (node (lf 68723570745373) (lf 811091) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510223377) (lf 3252619) (lf 6510223377) (lf 6510223377))))))
set_option maxRecDepth 65536 in
private def p2462742 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e611c838302ad 0x13f6079835905f5 0x87610e836f0449 0x3c417d838102a9) (w 0xff425b846a844b 0x11c21b7c00103c6 0x103422d44ff8986 0x1406257849288b7)) (q (w 0xff600083ff07f9 0x9c1fd84bd0825 0x31c16f43ff8002 0x10f6267843c818f) (w 0x133c24c450388a2 0x141626184c08933 0x130c229450788a6 0x142e28381b08a13))) (q (q (w 0x106a205c40b08ed 0xf1a20dc027080a 0x1740a8447784d2 0x143e104823e8a1b) (w 0xe42288c4cf08a1 0x12e422045138416 0x1a228ac4d30883 0x134a024c0a30092)) (q (w 0x1332051c49d0972 0x1034223449d899e 0x111e28884cc881b 0x141425444cd87c2) (w 0x145e22881ae8a23 0x130428cc4c3090d 0x122624584888983 0x141c0db451b88b2)))) (q (q (q (w 0x95c147822e8a3b 0xe2c11382f28a3f 0x104c25e8468844f 0xe42234c02703c6) (w 0x29c03d452185ae 0xe9c18783b48a47 0xda426681ae8a4b 0x12e424844cd86d6)) (q (w 0x108425e84348923 0x149e1a183d6886b 0x11c2284c509091d 0x12f421345198a32) (w 0x80c11044218842 0x123e261848e884f 0x14a61b382eb0952 0xd9c23884c30951))) (q (q (w 0x14ae254836688e3 0x14b624984af08e9 0x752263c4af098d 0xf220eac3a70752) (w 0xf52297c3b7066e 0x542298c1ef03da 0x14d60c6853381b6 0xba177c2d305dd)) (q (w 0x64c0b24537825a 0x14ee085811e8a73 0x5940b480a10a6d 0x14f615283e28a6f) (w 0x5a2202c40508dd 0x69c017453f8216 0xfc41ec402f834a 0x150e16b82f08a83))))) (q (q (q (q (w 0x55a2a2c37d0795 0x11ca2a3c39d0342 0x152626284738972 0xf922a5c3c102b9) (w 0x76a1f2c3e706e6 0x30201bc1dd006e 0x89205ec0bd0052 0x3061ce819d06ae)) (q (w 0xfba1f3c3b70791 0x8b22a6c16504ca 0x6740d7454f8416 0x11c130807a8aa3) (w 0x11e62678478808f 0x14ba2a9c0f101f9 0xde41e4452f8726 0x8ac0e2455585ca))) (q (q (w 0x156628381ae8aaf 0x156e1de81950792 0x15761d080f102a9 0x5522afc37905c9) (w 0x11b20cfc0ed033e 0x6ba201c1e30806 0x6ec10e446d82da 0x109e0dd84268ac3)) (q (w 0x8822b0c2510ac1 0xbaa110c2e906fe 0x123c21645638376 0x11ae23581e28acb) (w 0x5422b3c1f90585 0x12e4217456981c6 0x10262048430885f 0x10c622a84410ab9)))) (q (q (q (w 0xf22209c413004d 0x124a2b5c3930656 0xd9a249c2e3098e 0x15b61e484c78a22) (w 0x156a2b7c549043d 0xb441b7455b82e2 0xe3c0a842d1859e 0xe9c27d436f8462)) (q (w 0x154c2b282e489f7 0x6040a84565859a 0xdc42a24571827e 0x11be23781e28a8b) (w 0x15ce1de827b0795 0x15d61d582db0721 0xf8a22fc4b708bd 0x7e41b34577876e))) (q (q (w 0x8ee101823a8af3 0x8661bf821905d1 0x552174c4a5082d 0xedc1e5441781ce) (w 0x9041c382468af7 0x91e1ae83ea8483 0x9c20884bb0851 0x86610c821a8853)) (q (w 0x10e22b7c56f0795 0x78e08481e3080a 0x332202c10b02c5 0x133c224443985ae) (w 0x113622e844c8893 0x9a1fdc3fb0001 0xabc16342e985d2 0x11e04480468afb)))))) (q (q (q (q (q (w 0x14d2044c13b0a8d 0xe8427e45358282 0x151e1cb856289fb 0x2110c3970441) (w 0x101c00740018802 0x100620a8026801f 0x9a203c411004d 0x107401c40278832)) (q (w 0x96e240825a8073 0x96a1c2c4b50709 0x12bc24f425b899e 0x105625784ac8823) (w 0x11f220cc48b08c9 0x122c01c441d8916 0x112e261844a8073 0x118a007c4c3001d))) (q (q (w 0x117421d44638972 0x10ce22e84328877 0xfea203c4bb080d 0x12dc23043fb897a) (w 0x6252800088bb 0x1092013c485004d 0x4c2ab4425889e 0x1e603c8006889f)) (q (w 0x1c03c814702d1 0x11861c7823280f3 0x1e4232c14502d1 0x514003407984c2) (w 0xb541c8447d828e 0x6c0fe80388903 0x5541b9815c8037 0xe609d80ed020e)))) (q (q (q (w 0xd9a083c39d02a9 0x14940f984e7065e 0x159a242c3f70596 0x1394245c277016a) (w 0x12242ae84e9090a 0x115c22c843d082a 0x4ec0ca81af08a2 0x127e27584dd09be)) (q (w 0x12960b7817909ed 0x7bc0e2449f893e 0xc3c16982f305e2 0x127e24f84da895b) (w 0x12be1d383a909f1 0x1294277816d09e1 0x121412884e4894b 0x10f420a855d09d2))) (q (q (w 0x6540d7845108ae 0x137427584df0276 0x121627084a5093e 0x6a24fc3a509f5) (w 0x354007401b8032 0x14c00e81bd002e 0x1004059801a801f 0x18c074800f07fa)) (q (w 0xe8c0ab815500ca 0x122c272825509c6 0x116424484530492 0x114421e84490072) (w 0x65409d8173035e 0x121427084df09b6 0x10d4033400f89ba 0x1b418a8109054a))))) (q (q (q (q (w 0xf8c07680e900de 0x5540af815d07c2 0x10f4224849d0112 0xe741e0855108a2) (w 0xfdc1f884e509da 0x6540c6816f07b2 0x13ac26f84db0276 0x63c1ec401b8226)) (q (w 0xe621e855c803b 0x6bc0af844b08a5 0x1084033405382da 0xa94151804500e6) (w 0x2241f180530136 0x1394276839d0782 0x12741ec83f707e2 0x11b40c78451087a))) (q (q (w 0x1fc09d819509ba 0x6c007c00f09be 0x14e1d783088037 0x7a2036c2430716) (w 0x11a2037c243041e 0x16c049407383ee 0x1b427140d58046 0xf8c1a782a1054a)) (q (w 0x13b41fb84e507c2 0xd9a036c3a707e2 0x5840fc81090626 0x782084c067008a) (w 0xff40fc8017037a 0x108c08480630496 0x9c1748401086e 0x10540da80b70162)))) (q (q (q (w 0x135422d844d0832 0x3a403684d909ae 0x13a403080e701da 0x44c2ae808902aa) (w 0xfdc27281950276 0xfc427683c1073a 0x1c16d8052804f 0x1b4024808f00ae)) (q (w 0x12bc274834f0322 0xfdc27283e3054a 0xfc427683e106ae 0x13c0dc821c80a7) (w 0xcfc18f4061811e 0x9040378105060a 0x184035804902c2 0x138c25781eb00a6))) (q (q (w 0xae420d84e908de 0xa8415282a30576 0xd3c1ad835706a6 0xf841f180b70162) (w 0x13fc22884d3036a 0x10fc21e84410896 0x65409d8191004e 0xf041ce83f709ca)) (q (w 0xf641d883f109da 0x64427080d50322 0x3e007801b09be 0x13aa00dc32f0a8d) (w 0x14541f0400f801e 0xe74076835b02aa 0xa8c1538468804f 0xe641ab83e08093))))))) (q (q (q (q (q (q (w 0x1861cd853c80a7 0x1ae26d80830229 0x65c0d7844700a5 0x9cc237406d8782) (w 0x7e4294406f84d6 0x4cc1b04083865e 0xbc206ac3070616 0x12c2084c2d3061e)) (q (w 0x35c17241578912 0xb4014813682c3 0x5ce0d183e2805b 0x65e1a9832306c5) (w 0x5ca0d1c34f0611 0x5ca0dcc3c1054e 0x96a0b9c3c10136 0x786102826b0546))) (q (q (w 0x7ae0c6818f09dd 0xff4209835508d5 0x16c003420f87f6 0x2c080421d80ae) (w 0x2d40d8400b81fa 0x33c07e424382de 0x64c1f5424b81ce 0xae6125830884b7)) (q (w 0x67a15dc13b0ab9 0x1c40f0419f8276 0x84c0a1839080e3 0x62c02b815083c3) (w 0xc1620e844485d3 0x15f2189c3330ad9 0x86a191c3f504aa 0xd560dd82e306fe)))) (q (q (q (w 0xc1c1b0c13301ed 0x5821ccc3a70616 0x7e42384161866e 0xebe07881008737) (w 0xf3a20cc51106c5 0xe0c11b44218a3a 0x1284206841d0aba 0xe8407882fd0946)) (q (w 0x157418282368707 0xe841c1838106fe 0x10ac1b88038860b 0xe606b85530aca) (w 0xe0e06b832f0ac9 0xaa623582a90801 0x71a20ec1110199 0x104422144238026))) (q (q (w 0x10d6078855d05fe 0x1a2188c2f70621 0x51420244378152 0x158429682ea880b) (w 0x115a222c3970376 0x2c40d84447882a 0x55c1b3444b8336 0x73418241578586)) (q (w 0x11360a08520860b 0x7e412880b502ad 0x111c1b1415784ee 0xa5e14b83d888e3) (w 0xd8a242c2510585 0x7e4242448b865e 0x12960fc83648943 0x6d2257c2a107d1))))) (q (q (q (q (w 0x7fc03944b18a36 0x7fe144822e80e7 0x8da25ac2d90721 0x103c00f44b78406) (w 0x7e4160401f880e 0xd040f683da8583 0x5ec0d741c5838a 0x103e0e681de880f)) (q (w 0x11a225cc32b0ad9 0xf2225dc35b06a6 0xf3a25ec3250772 0x2dc23444c3898e) (w 0x6bc0db844b0332 0x9e41dc845b0897 0x130c2b684b304da 0xeec1e544b386ce))) (q (q (w 0x133e09880f6898f 0x135420684110181 0xe0417e40c189b2 0x11ec206841102b2) (w 0x1a20acc3a108fe 0x3a41ff40ab8156 0xca41e4447b81da 0x94c11743298772)) (q (w 0x9c4263447f8412 0x131e0c5850c84e3 0x4b609681310199 0x12a427f848f0441) (w 0xb92098c1bb06ca 0x8861c9832b059a 0xb961178059000d 0xf3226ac3950add)))) (q (q (q (w 0xe421b5c3cf06d6 0x13041b543cd8636 0x7b40e343cf8586 0xf3a0f6c231045e) (w 0x12ba1e7c27b016a 0x1d404844af869e 0x2dc16144c1830e 0x141423b41fb83f6)) (q (w 0x11de19d83d68587 0x1366144829903d1 0x76a277c3a509d9 0x43c0b441db83f2) (w 0xe162068384821f 0x1072174c14305d1 0xf0c038440d828a 0x5861c9816080e3))) (q (q (w 0xf3a0bbc1770ae5 0xe5c1aa43c382fa 0xf3e1d0843486ab 0x8e2112c3a10449) (w 0xe4c25c42398746 0x7160e281c88747 0x20a0e4c2dd0819 0x13bc1da408381ae)) (q (w 0x68e07381a2881b 0xbf220ec19307d9 0x10a405c443586da 0x9e613c836a8173) (w 0x37c0a84429866a 0xe5c0dd80828973 0x1dc23e853e8107 0x684083447d830e)))))) (q (q (q (q (q (w 0x104c00583fa820f 0xda41b983c88343 0xf5c0f883d886d3 0x6aa1fdc3f106e7) (w 0xd140f441298252 0x104e06d84c6868b 0x131e1a3833f03d1 0x4b409a811b063d)) (q (w 0xb7423280a50356 0x9401081e9005e 0xc23e8187028a 0xcf41a2411b8216) (w 0x1861db8060868b 0x4821d1c1f90745 0x101206ec0dd068a 0x104a08dc1870236))) (q (q (w 0x36c0904345828a 0x11960c3810b0236 0xdd61c0837502a9 0x11f423284c709d5) (w 0x37427343818006 0xc23e810b0236 0x6ac2024465830e 0xa60c3802b0052)) (q (w 0x4740668127026d 0x61c0a2802901b6 0xa616d811b0216 0xae0ad837702a5) (w 0x15d410a832309c9 0x9a413a8153800a 0x54c1cd822282b7 0xcac1c9815b0376)))) (q (q (q (w 0x138402785750402 0x69c1a28571008e 0x36c08e803f02d2 0x1194001847d0702) (w 0x61c0b1802f0236 0xa601481450216 0xd9a01fc12701f1 0x406080812783ae)) (q (w 0xb8c078842b094e 0x54e1668393091e 0x13f409e809507fd 0x10f424c855d0056) (w 0x6d407882cd02a6 0x4f404a81a082a7 0x10b42ae802b09fa 0x6d40a9843f0936))) (q (q (w 0xb8a0a9c0f1059a 0x123c21784150202 0x54c229845508ae 0x64c166839301e2) (w 0x13a2080c4e901b2 0x139c1c981010aca 0x58c094802f0062 0x474090802d0642)) (q (w 0x3740a280c301b6 0xc23e810b0236 0xa60148381030e 0x5ec20385070a5d) (w 0x3761fb82968063 0x7a2080c5190ac1 0xf9a08dc29f051a 0x41a08ec5510a0e))))) (q (q (q (q (w 0x2dc20d41078276 0x54e07185708253 0x1a20adc1950485 0x111c1b241a18422) (w 0x32606480f6834f 0xcac10d8549078d 0xaf207bc3950376 0xf22040c0850102)) (q (w 0xa041b540858666 0x7340ed41ab8662 0x69e0d381b483b7 0xb8a111c3210211) (w 0x14c421142818a02 0x8ba14bc22d045e 0x1f2116c22d0026 0x1f6046809304c2))) (q (q (w 0x11fa046c0ab047d 0xbb41ea409384d2 0xd041ea40ab846a 0x7040f442618532) (w 0xd1610883908647 0x2fa1b2c28903d1 0x23c048809f0076 0xdde2408322813f)) (q (w 0xe6e1ae82d90619 0xf221ffc39d09d9 0x146c0db44058832 0x138c1cf84e88833) (w 0x3f40d184a4873f 0x6ba0d1c409082a 0x17c00344098332 0x2c415e441b80b2)))) (q (q (q (w 0x13fc10c85608847 0x159a10cc1bb091e 0xa3404744478912 0xd601a80b888cb) (w 0xbea05cc1ad0579 0xc7a0d6c37907be 0xe5c21342bd85aa 0xc06284ac85f7)) (q (w 0xf7e16983990616 0xa0623a83790501 0x6ba213c13f0721 0x3141b0447d82d6) (w 0x1192062c30b060e 0x107c02a430b80ee 0x34c06c82070002 0x13fc10c85610436))) (q (q (w 0xc3c1ef40018376 0x105c1844055874e 0xd86285857a81a7 0xd82058c0b10251) (w 0x5e40d7412982fa 0xd8606b801b0a12 0x14ea160c4b10581 0x43c0f443df81b6)) (q (w 0xf92087c14700ea 0x3060ce83570182 0x14a1f2c1d100a9 0x110c20880f1035a) (w 0x20d6c44109a6 0x28c112441184a2 0x14e1ab8053035a 0x554015813d00cd)))))))) (q (q (q (q (q (q (q (w 0x12423780ed084a 0xa9c1518327066a 0x12441aa402b854a 0xac1e384c508e6) (w 0x104421f848703f6 0x9d41db819d04a2 0xdf42ae402b872a 0x1ea029c1ad00a6)) (q (w 0x118c01b4067814a 0x158201bc1b508aa 0x13fc00084890102 0x9d42bb84d109ae) (w 0x422000c251072a 0xe9c06280d50676 0x4a203dc30f05a6 0x6c2040c0b504f6))) (q (q (w 0xe42051c0b502fa 0x19c0b440a5828a 0xdb4175406782c6 0x15142ae40d585ce) (w 0x67402980c08253 0xe4c195811c80a7 0x4760c4830a8183 0x4f62b3851b0365)) (q (w 0x108a05bc0b70369 0x116c2a84145854e 0x9d41ca857b0996 0x62610581fe82ab) (w 0xf8a0d6c01908f5 0x2e61df82a30172 0x46405f80a102cd 0x1dc08e80910042)))) (q (q (q (w 0xf6c1a3833f03d2 0xa7c1a383da80ef 0x46616a82f0817f 0xf9208ec10909d1) (w 0x5b426f84270422 0x115a0b3c2d3074e 0x59c0d7816d8346 0x13a41d3830f05a6)) (q (w 0x37c26e800700a6 0x11b20b3c0e301ca 0xc3c1a184dd02da 0x14c26f84e90212) (w 0x5441c68389027e 0x2d409e416782ce 0x59c0b5818f09b6 0x864295413d89ca))) (q (q (w 0x5b6273839703f2 0x51405c84bb0949 0x12a426880b7035e 0xe5c10c8453090e) (w 0x139c0b680b7865a 0x71205cc4e5027a 0xc3c16982f30026 0x472009c05309d2)) (q (w 0x3c036813d87a6 0x63c0c280bd09be 0xf140a7801302d6 0x139c05b84448027) (w 0x2e402784e50026 0x2de02984e880db 0x1b6272825100d9 0x12ec21780190205))))) (q (q (q (q (w 0x6d40d382a708aa 0x1dc00780af0582 0xf140fc808309ba 0x9a40b384e709ca) (w 0x136c0c7826b04e6 0x13940ce806d04ee 0x14c25684e880ef 0x73c01b40b981be)) (q (w 0x117416082a50092 0xd4c037846b0162 0x6ec098835b06ae 0x139c135827303f2) (w 0x13c10e805b0172 0x1b413b84db00ee 0x139412884e5033a 0x26004801e806f))) (q (q (w 0x200fc0290439 0x8740a984e70056 0x5c426e84df0052 0x20426d815502f6) (w 0xdc000c4eb072a 0x2015c217033a 0x1282000c3c5033a 0x85c00984e70202)) (q (w 0x9dc05a800109d6 0x33c09f8151009e 0x1cc24240138056 0x152c0dc83e1062a) (w 0x12740388489033e 0x114422c843d0892 0xf0409d816f0486 0x2d413b801309be)))) (q (q (q (w 0x12b42734013833a 0x16c1c084dd01ae 0x85c09f8151043a 0x14c274802b019e) (w 0xde000801309b6 0x1cc0e5825103bd 0xd3c1a982a3061a 0xf841f180e701f6)) (q (w 0x127423181070372 0xe9c2288455087a 0x4ec013805309d2 0x43409040278782) (w 0x22c146811b098e 0x2bc26e800f0093 0xb6c01381b508da 0x13a40678217043a))) (q (q (w 0x14e26f84eb00a6 0x7a4016833f0245 0x2fc011828d00fa 0x11b405784dd001e) (w 0x5040138007036a 0x14c0a8838d0286 0x4c26d803709be 0x67401580cf042e)) (q (w 0x139a009c00109d6 0x35c007855d027a 0x137405e813b087a 0x6340c784df08a2) (w 0x13ac009818508fa 0x401580cf042e 0x84c0874001833a 0x27c260804d004a)))))) (q (q (q (q (q (w 0x37c2a1401380ea 0x600084e48047 0x43a013c26f0795 0x14da015c287052a) (w 0xac260808f0042 0xae4084402b80ea 0xcac273830f05a6 0xf841f3834f0642)) (q (w 0x115424e8505085e 0xe9c0d7845108a6 0xac003402d876e 0xa410e857101c2) (w 0x137426d84df027e 0x5ac0bd817102fa 0x40ce802b805a 0x83a016c395016e))) (q (q (w 0xd9c06c81fd03ea 0xcbc0f140378a8e 0x9640228037065a 0xf841f180e902e6) (w 0x67c044815d02be 0x123c20a8197020e 0x115c21e8449093a 0xf040d7845108a6)) (q (w 0xb427540378276 0x1161ba82fc805b 0x1372026c0e10ae1 0x7a41b08053867e) (w 0xdcc06e828509b6 0xfdc0c283d707b2 0x5bc06e84da80db 0x1b426f803702d6)))) (q (q (q (w 0xb400084e7033a 0xf9412a8524806f 0xfdc10b8037016e 0xbea000c001005a) (w 0xc6416f402d849a 0x1b605981b6806f 0x104a037c12b0191 0xeac1cd40718282)) (q (w 0x1de1d5824680e7 0xf7a03ec187021d 0x64402440898302 0x2601980088093) (w 0x19a019c3930aa9 0xe74000409f8216 0x35409381028003 0x115c247842f082a))) (q (q (w 0xcbc06b845308aa 0x2ce0b785510163 0xf741ff802b016d 0x384003402b833a) (w 0x139c1c9802a8173 0x10f41a780d2817b 0xdc426683a7061e 0x154401580b708a2)) (q (w 0xae0ce83dd07fe 0x106c26d82d702fa 0x54c26e40bf80ba 0x5c40bd84df0193) (w 0xac16980b681a7 0x2fc06983dd07fe 0xb0c009402b817a 0x3841b380070952))))) (q (q (q (q (w 0x137c09f857103f2 0xedc060832b02e2 0x62c02e839309ca 0xa2c03e401380e2) (w 0x4c26d407d8536 0xe4c018808109ba 0x13a2009c4e5033a 0x15741b580318446)) (q (w 0x1144229843d0a0a 0x9ec04080a306e2 0x1740a784db02fa 0x1842714081833a) (w 0x1144292849d04a6 0xffc2a880b707f2 0x13941e2819d07ba 0x4c273808101a6))) (q (q (w 0x139a009c02b09ca 0xe1c1da80b30156 0x147c26e84df09b6 0x5340c68185031e) (w 0x95c1fb828f07b2 0xf6a015c01309d6 0xe441058229098e 0xe9c16d80b109ba)) (q (w 0xf741ff80b7036a 0x52c26d80b5033a 0x13ac02e841b029a 0x18601584e50026) (w 0x2d426d829d0039 0x94c27182a50582 0x2060ce82490762 0xe3c10680b902a1)))) (q (q (q (w 0x57408281208167 0x137c008816f0782 0x50c09f8149000e 0x7a425a833f0272) (w 0x2cc11782310532 0x2c426e818d0a6a 0x2d40da84510892 0xffc05b83a7033a)) (q (w 0x1394040818907ba 0x4c27580610056 0x7bc00a81c68023 0x8d41c783db0a1a) (w 0x136c14e818f045e 0x4c27580810022 0x139c030802b09ca 0xd0422783908023))) (q (q (w 0x53c0a5802305e6 0x52408440158836 0x82423f83d10722 0xb4c292801503a2) (w 0x2dc1d3830f00f6 0x13ac1ee83ff0102 0x4401584e50026 0xe142ae401189c2)) (q (w 0x4cc07c4013859a 0x5608881c9063e 0x6b2000c0010021 0x8b41724011802e) (w 0xae16782f88047 0x1352030c1830a19 0x18203dc26f040a 0xec41174061827e))))))) (q (q (q (q (q (q (w 0x2ce16b841a8103 0x136c26e801f09bd 0x34c0be817b02e2 0xeec013401f89d6) (w 0xce41b54027872a 0x99429140b784fa 0x2f60c685268173 0x2fe18e812f06bd)) (q (w 0x306298834105dd 0xaaa069c32b0ab5 0x157c1e3409b8136 0x23a06ac48f0a0a) (w 0xd3201dc0910076 0x141c051409183e2 0x156a051c19502ee 0xcf408c40d98726))) (q (q (w 0x2ce059815281bb 0x16420d8513013d 0x38c0a980b300c2 0x14da030c13f0302) (w 0x37c003403b8076 0x65415d409f81ca 0xce19b80328167 0xb2073c0590ae1)) (q (w 0x94c0e8402d8a5a 0x3e60c683d681d3 0x6da07dc00109d9 0xaa080c0b502f2) (w 0x2fc1f5402b86a2 0x5fc1b5410782c6 0x124c1e341098666 0x1cc2678076821b)))) (q (q (q (w 0x1de289832280e7 0xbfa087c1410a65 0x11a2077c35901de 0x12f413881ab00da) (w 0x4461e683ea80db 0xea08cc27b0211 0xb8a01dc14700ea 0xca093c3930656)) (q (w 0xce282848f01ae 0x40c04b81250069 0x10cc22d81af01fa 0xb6016801a806b) (w 0xd9a042c1750109 0x9b41e340978666 0x1f404741258776 0x1ee1dd807a80fb))) (q (q (w 0x212047c4190acd 0xa0410d4085877a 0xe5c128827501ee 0xbdc0e9412b8376) (w 0x4c616984e8825f 0x31a099c2d909d1 0xc0427440c785ee 0x4f618384e88273)) (q (w 0xd7a0a2c30909d1 0xe9c274414785ee 0x52e18784e88293 0x13a20a9c30309d1) (w 0xd74274415585b6 0x3d607a84e882bf 0x13a20b3c52509d1 0xbdc01f416d8732))))) (q (q (q (q (w 0x5be17b839e807f 0x13a202ac05509d1 0xbdc01b40c5818a 0x5617b8014806f) (w 0x41a060c0c109d1 0x1cc274410785ee 0x2fe17b80be80e7 0x4ac1bd837f0219)) (q (w 0x9d41ca81bb0656 0x2360468244821b 0x232095c18507b1 0x52c179408d84a6) (w 0xecc0b641738262 0x42c014806682eb 0xcec1ea4005800a 0x6e06b801a82ef))) (q (q (w 0x5e6106809f044d 0x5240aa85130009 0x1d603a807c82ff 0x11d41bc8501024d) (w 0x13602f804c80fb 0xdcc1ec833f06c9 0x3a607483b4824f 0x13920c3c3f509c9)) (q (w 0x95c272418987ee 0x65e12a84e48323 0x13920cec3f309c9 0xa44272419f851e) (w 0x69e14984e48347 0x13920d5c2af09c9 0xac427241ad855a 0x6ce14184e48363)))) (q (q (q (w 0x13920dcc28509c9 0xb1427241c58596 0x72e16384e48393 0xad20e7c2c909c9) (w 0xe8400941d3856e 0x77e0be81ae8027 0xfa20f1c19f07b1 0x1040e441f18356)) (q (w 0x27405d40418396 0x8bc020826700ba 0x10610581b30396 0x2760ae84490a2d) (w 0x5c41de81950276 0x41404583db09d6 0x36c0c5811f0246 0x15c003802909be))) (q (q (w 0x3d409b40bb80b6 0xacc271403f807e 0x4c0f4820304ce 0xe2c0aa82dd09ce) (w 0x8401f80cd0872 0x4ec08b8087004a 0xa426f83bd072a 0x654082809c8027)) (q (w 0x861de81710276 0x84090808b0025 0x137c0ca800109da 0x12400e40138052) (w 0x62c00984eb07e2 0x50406d800109da 0x2ec02d8057000e 0xe54190855a8027)))))) (q (q (q (q (q (w 0x15c003802909be 0x1502009c01300b6 0x36c00984eb0092 0x16c000800709da) (w 0x4e26e818b00ae 0x11aa010c2630721 0x65c0e8402588be 0xeb40d583ec8053)) (q (w 0x7940f38348807f 0x21e0a383e88093 0x654045c431035d 0xe204ec1710276) (w 0x6141eb4039832a 0x2cc281846c8177 0xa402a40cd832a 0x1560cb823e8053))) (q (q (w 0x67c1ea40f58356 0x52c0988144820b 0x47e09383d6822f 0x120a091c1430689) (w 0x83400341278806 0x5760f584f4826f 0x10120d9c2890a9d 0x2920e4c3b906a2)) (q (w 0x67413040a585ae 0x3cc0cc8374833b 0x3ce24c843d09fa 0x78a053c0a703a5) (w 0x1942004199830a 0x940df406587fa 0x6fe2ac836a804b 0x72e13d80b50841)))) (q (q (q (w 0x3ce20480f308a1 0x114c21e85050251 0x1f407b412988a2 0x93410181bb0436) (w 0x3de195857880fb 0xbf41a7825b06e9 0xe8421e849905fe 0x45c125811c83cb)) (q (w 0xea40cb83b4822f 0x26404a823883d7 0x2661c980a2812b 0x2d41e584470991) (w 0x139c26d83bd0726 0x26426d41fb89d6 0x4dc0f641ff89ce 0x38c0a783b1040b))) (q (q (w 0x12105c0e101b6 0x13420d810b00f2 0x1e609f81810ae2 0x139c0b883bd0745) (w 0xdbc00381c309d6 0x17403882e90762 0x82c03c84df0316 0x137c0ff84ea8217)) (q (w 0x27401881be83ff 0x7c2758031832a 0x1e426f826903fe 0xf2a085c10b0416) (w 0x5c41de81950ab2 0x3dc06a84a8837f 0xdaa06ac3930656 0x25e19980970a22))))) (q (q (q (q (w 0x38c03c803109bd 0x9a40fc809709ba 0x137207bc4eb003e 0x33c06b84df00f2) (w 0x139c1c980d5037e 0x1e6275826901ee 0x59a07bc10b09b9 0x3ac07f40298052)) (q (w 0x5f405a808e81d7 0xe4c21040ff84f6 0x45a085c17d0656 0xd3c150850f025e) (w 0x7e425284e3057e 0x427780ff049e 0x115c20a8455085e 0xdac19084590912))) (q (q (w 0x6dc229850504f6 0x128207fc17d016a 0x6dc13d84590912 0x23a08bc17d016a) (w 0x45c27080ff0492 0x23e13d80b502fa 0x3fe0fc832b0785 0x45e1ec847709b1)) (q (w 0x7a2071c0e309b9 0x11dc0d3c1b9034e 0x10dc12041b987b2 0xc4409c81530246) (w 0x6ac01f81eb07d2 0x13bc0c484ed032e 0x5ac03541398002 0x86c1348541003a)))) (q (q (q (w 0x125c24a843b0816 0x93406b801b005a 0xcbc09c84e30406 0x13b427383970376) (w 0xf3a00dc0010312 0x9340e68305095e 0x90405481a0803b 0x65c0d5803f01ea)) (q (w 0x4ec0ca801d09c6 0x61426f8029025e 0x624276801b0372 0x6e10b800109de) (w 0xc840cc803909bd 0x62400d84e1020a 0xd2c0018072803b 0x53411a81ef038e))) (q (q (w 0x7414b820903a2 0x78c08984ed09ce 0x13840828191033e 0xe0c480010036) (w 0x5dc17681b303d1 0x4142068003033a 0x6c270819f0322 0xe0c4800109da)) (q (w 0x6342a0833f034d 0x4276818901f2 0x1372001c00309ba 0xfc407d401b831a) (w 0x153405383ee803b 0xb60b28163017e 0x137201cc1410971 0x4d40a3403f8a4e))))))))) (q (q (q (q (q (q (q (w 0x1ce04484dc80d7 0x1372044c3ad03e1 0x38426e40a78316 0x36e06d84dc817f) (w 0x1372070c18109b9 0x44c1a640f58242 0x48629a84dc820b 0x137209ac57109b9)) (q (w 0x15a426e407180e2 0x18603084dc8273 0x137206ec0dd09b9 0x39c26e410f821e) (w 0x246089809081cf 0x137203ac07509b9 0x5fc26e4005800a 0x13602684dc8227))) (q (q (w 0x137208fc11f09b9 0x3e426e40bd817a 0x6d404a84e281f3 0x7641a7819b0112) (w 0x40c1b383630022 0x116c21984ab01fa 0x125c248843d08f2 0x10c1958547091a)) (q (w 0x2fc06d84e7000e 0x3ec0c380cf01c6 0x11c29c401189d6 0x73c22d81b1035e) (w 0x2bc0f984cb038a 0x5f408584c306d6 0x4d400984db04fe 0xcac2ad84df027e)))) (q (q (q (w 0x13ac07d8187072a 0x9fc09440478022 0x4c0c984db035e 0x137c09f80c9020e) (w 0x139c0b3801f013a 0x3ec0c383a5008e 0x64c28b404789d6 0x137c09f810703ca)) (q (w 0x7c0e680f1013a 0x3ec0c383a50052 0x4c09a408989d6 0x156c13f84df09b6) (w 0x224273832b00fa 0x44023819709c6 0x4610b84eb072a 0x812023c0bf026d))) (q (q (w 0x1f602681130836 0x139a044c09d09bd 0x6bc22985050ad6 0x59c057c195012b) (w 0x6441de8171013a 0x3ec0c3801109c2 0x4fc0c8807c8193 0x1f607d83a500c2)) (q (w 0x139a020c1ad0081 0x154c216848f0442 0x1420d8151019e 0x137c09f806100fa) (w 0x64402083a50192 0x3ec0c3801109c2 0x139a008c00309d6 0x13ac1ca802901a6))))) (q (q (q (q (w 0x4ec045818709c2 0x6c07084df032a 0x10607d801102d6 0x13ac00880e10111) (w 0x36203ec0110036 0x29c0ae84f30656 0x13ac1de80ae8117 0x1040c8807d02ce)) (q (w 0x5ac070801b09be 0x4607d81870022 0x1362020c3f109d5 0x6c08f407d80a6) (w 0x5d2020c04109d6 0x70c0458151071a 0x2fc026823309be 0x8c12981d100be))) (q (q (w 0x136c01d80748117 0x38402680070836 0x65409c80948077 0xef40b884db014e) (w 0xee01d84df0082 0xe3c0a1808b000d 0x44a01dc41b0076 0x136a03ac14101c2)) (q (w 0x1da01dc03b00e2 0x1c60b9814b01ba 0x1c403bc09909cd 0x440a080db02aa) (w 0xec020800109de 0x1dc09880708117 0x139a038c00109de 0x9240fd407781aa)))) (q (q (q (w 0x38c05f81370046 0x5f403f83c500e2 0x104008803b04f6 0x3fc27340718116) (w 0x1c02f84610386 0xe3c0a180230492 0x104008808b00e2 0x33c03b40238076)) (q (w 0x18403a800701ce 0x9ec01184df009a 0x427780110076 0xf1400880790082) (w 0xe2c04040238082 0x10604484ea8077 0x124039803d01e9 0x1040168067005e))) (q (q (w 0x36c02e8059029a 0xec20d80cb05ae 0x8c00883f101ee 0x232017c00109de) (w 0xbc01ec38b025e 0xfc407b803b00b2 0x8c00084ef0022 0x3e403e8540805f)) (q (w 0x69405c80868077 0x44020802d02d2 0xb7402e80590046 0x106c0a6803b0196) (w 0xf4017800109de 0x4277802300b2 0x74c12981ec805b 0x44418d83e9015a)))))) (q (q (q (q (q (w 0x54406380bf03ce 0xe2c01180110272 0xb400084ef005e 0x114421e80b2807b) (w 0x1240ad84da8093 0xf407080408093 0x48401b403d8046 0xb401e80f9017a)) (q (w 0x542016c023005e 0x137a017c10f008e 0xb41c840378092 0x4da01ec00109de) (w 0x16070804d000a 0xbe053805d005d 0x1401780370021 0xb42898023007a))) (q (q (w 0x8a002c00109de 0x16002813f0082 0x1400d83f10075 0x28c26d400581f6) (w 0x38426f80a70022 0x8e1cb801b09d6 0xb61a784710369 0x136c1f4841d016a)) (q (w 0x14c0f4811b04ba 0x15041fd83d70642 0x13bc00884eb003a 0x7601180fb0002) (w 0x72011c0b50215 0x138200ec011021a 0x136a00ec01d000a 0xc2017c4eb011e)))) (q (q (q (w 0x138400f84eb04ea 0x4d426f80050022 0x6c1f8803e8063 0x139c07180fb0062) (w 0x8c273401d803a 0x4c13a84db005e 0x3ec1f884e109d6 0xc600e80050022)) (q (w 0x139a011c2750045 0x740098023005e 0xf14008800509c2 0x138400e801309b6) (w 0x10740164023800a 0x14c0f4825d07d2 0x6c1fd85410642 0x136c27580f9016a))) (q (q (w 0x138400e801301f6 0x427780050062 0x87a002c0230022 0xca008c20700a2) (w 0x93c0ed401382f6 0x1b40cd81de8037 0x7622a84c50812 0x136a011c33104f1)) (q (w 0x5f426d402d80ba 0xc614684da805f 0x402019c12d0351 0x114c20340378162) (w 0x6ac276403b8026 0xfe0c184da807b 0x1061c5822b05e9 0xeba023c1ad09d9))))) (q (q (q (q (w 0xcec15e40198032 0x68c017836a8093 0x754074402f84d2 0x5616e8014809b) (w 0x72a028c3250391 0xfc4276405382fa 0x1760af84ec80b3 0x13b202fc18709d9)) (q (w 0xfb4276406187d6 0x1b61f484ec80cf 0x136a02bc05709b5 0xa7426d4071831e) (w 0x16e02d84da80e7 0x12c03480a900cd 0xf40cb8241047e 0xf402a404b89de))) (q (q (w 0x1ac033403d89de 0x82401e405580da 0x11e0238054807b 0x11621f849b0089) (w 0x22034c31700d9 0x2608180fd01da 0xd622d8035036d 0x1a035c07107b1)) (q (w 0xc275405b80b6 0xd3c02f80608007 0x127c25481930916 0x141c180130076) (w 0x4e00184e70726 0x112c229848f02c1 0xf24092842906f2 0x5ec19b83930652)))) (q (q (q (w 0x66c004811480db 0xec0fb843b0866 0x1b425980530996 0x1406b833702f6) (w 0x13ac00984e70726 0xee02b805a8013 0x14273808309c1 0x16403540538026)) (q (w 0x26004805300e6 0x24009803709cd 0x97402a4009800a 0x4cc02e81448027) (w 0xb42704037893e 0x26000800880a7 0x77202dc06300c9 0xb840044017802e))) (q (q (w 0x1960e1800880c7 0x22036c1c10011 0x37c00440718682 0x1d6072800880e7) (w 0x2203bc2ed0011 0xcec004407985e6 0x1fe17a800880fb 0x22040c3230011)) (q (w 0x7c00440838156 0x21e1bb8008803f 0x22044c09f0011 0x52c004408b82e6) (w 0x23e08e8008811b 0x2204ac0c10011 0x5e400440998262 0x960318024813f))))))) (q (q (q (q (q (w 0x22031c0a50011 0x45c00440298052 0x29622680088147 0x2201cc0390011) (w 0x10400440498092 0x19403a80788013 0x48c05280068083 0xc5c09e81d10412)) (q (w 0x22c047806d020a 0x23400280990082 0x48c0e8406d8292 0x1b403980c5000e) (w 0x52404680990082 0x1c403e81e88083 0x27c052816c80db 0x402c83b5009a))) (q (q (w 0x26404681490082 0x5e0de80168083 0x17401b806f0091 0x12604d823a806f) (w 0x9d419981f90985 0x1384275817b072a 0x176020804d800a 0x174014800100bd)) (q (w 0x17c014405d8082 0xca014c0010082 0x19c095800f0142 0x1cc052802104be) (w 0x7a41e280990282 0x2540208149006e 0x174046800100b2 0x55c018806a801f)))) (q (q (q (w 0x1c03a808f0642 0xdc0f481e1001e 0x13840148059012a 0x2340a4805d0002) (w 0x4a007c0990082 0x12da009c00f03ce 0x8623c81270092 0xa600781e7008d)) (q (w 0x6c015800d0049 0x11fc27181cd081e 0xdac1b4826904da 0x126428284630046) (w 0x129c25484ab005a 0x5ec19985790786 0x3c0fc8005042e 0x61406684de801b))) (q (q (w 0x1400080590146 0xb4049401b801e 0x138c282811906d6 0x342bc824f0952) (w 0x6c275801f0666 0x4c036400d800a 0x33426f80bb0256 0x4277800500b2)) (q (w 0x36006804d001e 0x8c2009c015026d 0x64c0224015810e 0xbc18b850500c2) (w 0xf1403f82350122 0x73407883a10666 0xe2c097803d09c6 0xa400a820d0112))))) (q (q (q (q (w 0x17c06684df027e 0x13bc0068191000a 0x20200dc00f0002 0x6c03280770026) (w 0x103400a820d0112 0x137c014813f0322 0x13bc02f8005019a 0x4e0078001001a)) (q (w 0x10bc24c84350039 0x15200ac00f0856 0x56411e82a100d2 0x64100800900b6) (w 0x73400a80630016 0x3c407984e309be 0x30c01e83a1019a 0x14c20d812f029e))) (q (q (w 0x5ec00984ef00be 0x85c00680050002 0x5340414009801e 0x103427581e3033e) (w 0x4004805f0322 0x4bc0254009801a 0x3c006800100be 0x9c05b82d08017)) (q (w 0x132c021801705fa 0xd400384670946 0x54401c80cf00ea 0x27426f813f007e) (w 0x14001817b01e2 0x734270824d02de 0x24006800b09c6 0x3440754007801e)))) (q (q (q (w 0x86c15481d707fa 0x8dc07780170022 0x1264219846308e6 0x13140fa81fd08f2) (w 0x42404b84bf0996 0x140bd805104fe 0x80c0b78003072a 0x138c0e684e1049a)) (q (w 0x3c004800d0016 0x18c01482148023 0x34004805f09de 0x15c01d800b0002) (w 0x82009c011000e 0x21418984bf03ea 0x1ec00984df077a 0x7340088007009e))) (w 0x2c271816f049a 0xc0bd839500a2 0x14006800909c2 0xf0002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2462742 : (runProg 5 (evenMask 217) (s2462742,get4 s2462742 0) p2462742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h24 h27 h56 h64 h90 h92 h100 h124 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3895 u12 12) u76 76)
  have u67 := (R (R Z3896 u12 12) u76 76)
  have u20 := (R (R (R Z3940 u12 12) u76 76) u84 84)
  have u32 := (R (R (R Z3945 u12 12) u76 76) u96 96)
  have u33 := (R (R Z3946 u12 12) u76 76)
  have u97 := (R (R Z3947 u12 12) u76 76)
  have u36 := (R (R (R Z3948 u12 12) u76 76) u100 100)
  have u39 := (R (R Z3949 u12 12) u76 76)
  have u103 := (R (R Z3950 u12 12) u76 76)
  have u52 := (R u56 (R u36 (R u20 Z2666 20) 36) 56)
  have good : Claims4 f s2462742 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2064,Z3323,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z664,Z2349,Z3733,Z664⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z2621,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u90 Z1531 90),(R u57 Z2927 57),(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩,⟨⟨Z287,Z2141,Z3424,Z287⟩,⟨(R u71 Z739 71),Z2382,Z3791,(R u71 Z739 71)⟩,⟨Z1127,Z2753,Z1127,Z1127⟩,⟨(R u27 Z1566 27),(R u57 (R u27 Z3014 27) 57),(R u27 Z1566 27),(R u27 Z1566 27)⟩⟩,⟨⟨(R u71 Z369 71),Z2218,Z3575,(R u71 Z369 71)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z2460 u64 64),Z3874,(R (R Z810 u76 76) u96 96)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2796,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1755,(R u57 Z3118 57),Z1755,Z1755⟩⟩,⟨⟨Z493,(R u101 Z2311 101),Z3645,Z493⟩,⟨(R u90 Z907 90),Z2541,(R (R Z3951 u12 12) u76 76),(R u90 Z907 90)⟩,⟨Z1473,(R (R Z2856 u103 103) u120 120),Z1473,Z1473⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z3233 u64 64),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u121 Z2093 121),Z3335,(R u1 Z36 1)⟩,⟨Z685,Z2361,Z3762,Z685⟩,⟨(R Z1046 u5 5),Z2642,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1536,(R u121 Z2938 121),Z1536,Z1536⟩⟩,⟨⟨(R u71 Z320 71),Z2150,Z3469,(R u71 Z320 71)⟩,⟨(R u71 Z748 71),Z2395,Z3827,(R u71 Z748 71)⟩,⟨(R u71 Z1163 71),Z2762,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1600 u91 91) u96 96),(R u124 (R u121 Z3028 121) 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z424 65),Z2223,Z3589,(R u65 Z424 65)⟩,⟨(R u65 Z849 65),Z2486,Z3878,(R u65 Z849 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z2800 u120 120),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z3180 u64 64),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z2329,Z3663,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z2565 u52 52),(R (R Z3955 u12 12) u76 76),(R u27 (R u20 Z919 20) 27)⟩,⟨(R Z1498 u125 125),(R u57 Z2914 57),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z3258 u125 125),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z2106 121),Z3382,(R u65 Z68 65)⟩,⟨Z703,Z2368,Z3778,Z703⟩,⟨Z1067,(R (R (R Z2696 u84 84) u100 100) u120 120),Z1067,Z1067⟩,⟨Z1546,(R (R (R u121 Z2945 121) u122 122) u125 125),Z1546,Z1546⟩⟩,⟨⟨Z334,(R Z2167 u122 122),Z3512,Z334⟩,⟨(R u32 Z768 32),Z2418,Z3831,(R u32 Z768 32)⟩,⟨(R u71 Z1172 71),(R u56 Z2767 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u124 (R u92 Z3097 92) 124),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩,⟨⟨Z447,(R u36 Z2234 36),Z3614,Z447⟩,⟨(R u20 Z865 20),(R u57 Z2503 57),Z3882,(R u20 Z865 20)⟩,⟨(R (R u90 Z1339 90) u122 122),(R u56 Z2807 56),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3198,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨Z609,Z2339,Z3708,Z609⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z2589 u122 122),Z3964,(R u27 (R u20 Z926 20) 27)⟩,⟨(R u32 Z1504 32),(R u57 Z2918 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u101 Z1939 101),(R u124 Z3291 124),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z2126,Z3388,(R u36 (R u20 Z160 20) 36)⟩,⟨(R u7 Z714 7),Z2372,Z3784,(R u7 Z714 7)⟩,⟨Z1112,(R u101 Z2732 101),Z1112,Z1112⟩,⟨(R u32 (R u27 Z1558 27) 32),(R u57 Z3010 57),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨(R Z360 u24 24),Z2193,Z3525,(R Z360 u24 24)⟩,⟨(R Z780 u12 12),Z2439,Z3861,(R Z780 u12 12)⟩,⟨Z1235,Z2773,Z1235,Z1235⟩,⟨(R u36 Z1723 36),(R u57 Z3110 57),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R u90 Z476 90),(R u37 Z2291 37),Z3618,(R u90 Z476 90)⟩,⟨(R u20 Z880 20),(R u121 Z2525 121),Z3886,(R u20 Z880 20)⟩,⟨(R (R u27 Z1365 27) u28 28),(R u56 Z2813 56),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u36 Z1836 36),(R (R Z3207 u122 122) u125 125),(R u36 Z1836 36),(R u36 Z1836 36)⟩⟩,⟨⟨Z644,Z2343,Z3716,Z644⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z2615 u52 52),Z4142,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u32 Z1514 32),(R u57 Z2923 57),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u56 (R u36 Z2028 36) 56),(R (R Z3314 u96 96) u120 120),(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2067 57),Z3324,(R u65 Z22 65)⟩,⟨Z670,Z2356,Z3754,Z670⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2626,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u90 Z1532 90),(R u57 Z2928 57),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z290,Z2142,Z3427,Z290⟩,⟨(R u71 Z742 71),Z2385,Z3792,(R u71 Z742 71)⟩,⟨Z1128,(R u56 Z2754 56),Z1128,Z1128⟩,⟨Z1569,(R u57 (R u27 Z3015 27) 57),Z1569,Z1569⟩⟩,⟨⟨Z387,Z2219,Z3577,Z387⟩,⟨Z811,(R Z2461 u64 64),Z3875,Z811⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2797,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1758,(R u57 Z3124 57),Z1758,Z1758⟩⟩,⟨⟨(R u27 Z509 27),(R u101 Z2313 101),Z3654,(R u27 Z509 27)⟩,⟨(R u90 Z908 90),(R Z2562 u52 52),(R (R Z3952 u12 12) u76 76),(R u90 Z908 90)⟩,⟨(R Z1495 u125 125),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3234 u64 64),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2096 121),Z3337,(R u1 Z38 1)⟩,⟨Z696,Z2362,Z3763,Z696⟩,⟨Z1054,Z2644,Z1054,Z1054⟩,⟨(R u90 Z1543 90),(R u121 Z2942 121),(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u71 Z321 71),Z2152,Z3508,(R u71 Z321 71)⟩,⟨(R u71 Z749 71),(R Z2406 u39 39),Z3828,(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),(R u56 Z2764 56),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1604 u91 91) u96 96),(R u121 Z3036 121),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z428 65),Z2224,Z3591,(R u65 Z428 65)⟩,⟨(R u65 Z856 65),Z2487,Z3879,(R u65 Z856 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z2802 u120 120),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z1765,(R Z3181 u64 64),Z1765,Z1765⟩⟩,⟨⟨Z599,Z2330,Z3665,Z599⟩,⟨(R u20 Z921 20),(R Z2567 u52 52),(R (R Z3958 u12 12) u76 76),(R u20 Z921 20)⟩,⟨Z1500,(R u57 Z2915 57),Z1500,Z1500⟩,⟨Z1905,(R Z3259 u125 125),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2109 121),Z3384,(R u65 Z70 65)⟩,⟨Z704,Z2369,Z3780,Z704⟩,⟨Z1076,(R u37 Z2710 37),Z1076,Z1076⟩,⟨Z1553,(R u57 Z2951 57),Z1553,Z1553⟩⟩,⟨⟨(R u7 Z335 7),(R Z2168 u122 122),Z3515,(R u7 Z335 7)⟩,⟨(R u32 Z772 32),Z2420,Z3832,(R u32 Z772 32)⟩,⟨(R u71 Z1174 71),(R u56 Z2768 56),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R u124 (R u92 Z3098 92) 124),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩⟩,⟨⟨Z458,(R u124 Z2252 124),Z3615,Z458⟩,⟨(R u20 Z868 20),(R u121 Z2516 121),Z3883,(R u20 Z868 20)⟩,⟨(R (R u27 Z1362 27) u28 28),(R u56 Z2808 56),(R (R u27 Z1362 27) u28 28),(R (R u27 Z1362 27) u28 28)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3204,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩⟩,⟨⟨(R Z621 u5 5),Z2340,Z3710,(R Z621 u5 5)⟩,⟨(R u27 Z935 27),(R Z2591 u122 122),Z3974,(R u27 Z935 27)⟩,⟨Z1508,(R u57 Z2919 57),Z1508,Z1508⟩,⟨Z2011,Z3293,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z261,Z2138,Z3390,Z261⟩,⟨(R u7 Z723 7),Z2373,Z3786,(R u7 Z723 7)⟩,⟨Z1121,(R u101 Z2738 101),Z1121,Z1121⟩,⟨(R u32 (R u27 Z1559 27) 32),(R u57 Z3011 57),(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩⟩,⟨⟨(R u71 Z362 71),Z2194,Z3534,(R u71 Z362 71)⟩,⟨(R (R Z805 u76 76) u96 96),Z2442,Z3866,(R (R Z805 u76 76) u96 96)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2784,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u36 Z1726 36),(R u57 Z3111 57),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u90 Z483 90),Z2299,Z3619,(R u90 Z483 90)⟩,⟨(R u90 Z895 90),(R u121 Z2529 121),(R (R Z3939 u12 12) u76 76),(R u90 Z895 90)⟩,⟨(R (R u27 Z1366 27) u28 28),(R u56 Z2815 56),(R (R u27 Z1366 27) u28 28),(R (R u27 Z1366 27) u28 28)⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R Z3209 u122 122) u125 125),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩⟩,⟨⟨(R Z647 u69 69),Z2345,Z3721,(R Z647 u69 69)⟩,⟨(R u20 Z973 20),(R Z2616 u52 52),Z4161,(R u20 Z973 20)⟩,⟨(R u32 Z1515 32),(R u57 Z2924 57),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u36 Z2029 36),Z3319,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2070 57),Z3328,(R u65 Z31 65)⟩,⟨Z671,Z2358,Z3756,Z671⟩,⟨Z1023,Z2636,Z1023,Z1023⟩,⟨(R u90 Z1533 90),(R u57 Z2929 57),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z293,Z2143,Z3430,Z293⟩,⟨(R u71 Z745 71),Z2388,Z3823,(R u71 Z745 71)⟩,⟨(R u7 Z1146 7),(R u56 Z2755 56),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1594,(R u124 (R u121 Z3026 121) 124),Z1594,Z1594⟩⟩,⟨⟨(R u1 Z398 1),Z2220,Z3578,(R u1 Z398 1)⟩,⟨(R u65 Z840 65),Z2482,Z3876,(R u65 Z840 65)⟩,⟨(R u121 Z1279 121),Z2798,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3158,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u27 Z512 27),(R u101 Z2317 101),Z3658,(R u27 Z512 27)⟩,⟨(R u90 Z910 90),(R Z2563 u52 52),(R (R Z3953 u12 12) u76 76),(R u90 Z910 90)⟩,⟨(R Z1496 u125 125),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u101 Z1891 101),(R Z3235 u64 64),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2100 121),Z3339,(R u1 Z39 1)⟩,⟨Z699,Z2365,Z3775,Z699⟩,⟨Z1056,Z2646,Z1056,Z1056⟩,⟨(R u90 Z1544 90),(R u121 Z2943 121),(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2164 u122 122),Z3509,(R u71 Z330 71)⟩,⟨(R u71 Z751 71),Z2411,Z3829,(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R u56 Z2765 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u32 Z1609 32),(R u121 Z3037 121),(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨Z436,(R u36 Z2225 36),Z3596,Z436⟩,⟨Z859,(R u57 Z2490 57),Z3880,Z859⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z2803 u120 120),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u36 Z1773 36),(R Z3182 u64 64),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨Z602,Z2332,Z3666,Z602⟩,⟨(R u27 (R u20 Z922 20) 27),Z2579,(R (R Z3959 u12 12) u76 76),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u32 Z1502 32),(R u57 Z2916 57),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u101 Z1936 101),(R Z3260 u125 125),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2112 u97 97),Z3385,(R u65 Z71 65)⟩,⟨(R u7 Z710 7),Z2370,Z3782,(R u7 Z710 7)⟩,⟨(R Z1102 u24 24),(R u37 Z2716 37),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R u57 Z2952 57),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨(R u7 Z339 7),(R Z2169 u122 122),Z3519,(R u7 Z339 7)⟩,⟨(R u32 Z774 32),(R Z2430 u103 103),Z3841,(R u32 Z774 32)⟩,⟨(R u71 Z1175 71),Z2770,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R u124 (R Z3099 u122 122) 124),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R u124 Z2255 124),Z3616,(R (R Z461 u12 12) u26 26)⟩,⟨(R u20 Z876 20),(R u121 Z2519 121),Z3884,(R u20 Z876 20)⟩,⟨(R (R u27 Z1363 27) u28 28),(R u56 Z2810 56),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z3205 u122 122) u125 125),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z631,Z2341,Z3712,Z631⟩,⟨Z956,(R Z2592 u122 122),Z3978,Z956⟩,⟨Z1509,(R u57 Z2920 57),Z1509,Z1509⟩,⟨(R u56 (R u36 Z2023 36) 56),(R u124 Z3296 124),(R u56 (R u36 Z2023 36) 56),(R u56 (R u36 Z2023 36) 56)⟩⟩⟩,⟨⟨⟨Z264,Z2139,Z3397,Z264⟩,⟨(R u71 Z733 71),Z2374,Z3787,(R u71 Z733 71)⟩,⟨Z1123,(R u101 Z2742 101),Z1123,Z1123⟩,⟨(R u32 (R u27 Z1560 27) 32),(R u57 (R u27 Z3012 27) 57),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩⟩,⟨⟨(R u71 Z363 71),Z2196,Z3572,(R u71 Z363 71)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2458 u64 64),Z3868,(R (R Z807 u76 76) u96 96)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2786,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u36 Z1727 36),(R u57 Z3112 57),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R u90 Z485 90),(R u101 Z2304 101),Z3620,(R u90 Z485 90)⟩,⟨Z897,(R u121 Z2532 121),(R (R Z3941 u12 12) u76 76),Z897⟩,⟨Z1469,Z2843,Z1469,Z1469⟩,⟨(R (R u36 Z1842 36) u52 52),Z3211,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩⟩,⟨⟨(R Z651 u69 69),Z2346,Z3722,(R Z651 u69 69)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z2618 u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u32 Z1516 32),(R u57 Z2925 57),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u56 (R u36 Z2030 36) 56),Z3321,(R u56 (R u36 Z2030 36) 56),(R u56 (R u36 Z2030 36) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z2074 57),Z3330,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z683,Z2359,Z3759,Z683⟩,⟨Z1025,Z2641,Z1025,Z1025⟩,⟨Z1534,(R u121 Z2937 121),Z1534,Z1534⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2145,Z3443,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u71 Z746 71),Z2392,Z3826,(R u71 Z746 71)⟩,⟨(R u71 Z1161 71),Z2758,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1595,(R u124 (R u121 Z3027 121) 124),Z1595,Z1595⟩⟩,⟨⟨(R u65 Z418 65),Z2221,Z3579,(R u65 Z418 65)⟩,⟨(R u65 Z847 65),Z2484,Z3877,(R u65 Z847 65)⟩,⟨(R u121 Z1280 121),Z2799,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1761 u97 97) u100 100),(R Z3179 u64 64),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z2325 u125 125),Z3660,(R (R Z515 u3 3) u12 12)⟩,⟨Z917,(R Z2564 u52 52),(R (R Z3954 u12 12) u76 76),Z917⟩,⟨(R Z1497 u125 125),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u101 Z1901 101),(R Z3236 u64 64),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨Z61,(R u121 Z2102 121),Z3372,Z61⟩,⟨Z701,Z2367,Z3776,Z701⟩,⟨Z1058,(R u124 Z2675 124),Z1058,Z1058⟩,⟨(R u90 Z1545 90),(R u121 Z2944 121),(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z2166 u122 122),Z3510,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z758,Z2414,Z3830,Z758⟩,⟨(R u71 Z1171 71),(R u56 Z2766 56),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R u124 (R u92 Z3096 92) 124),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨Z440,(R u36 Z2228 36),Z3613,Z440⟩,⟨Z864,(R u57 Z2499 57),Z3881,Z864⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2806,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z3184 u64 64),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z605,Z2335,Z3670,Z605⟩,⟨(R u20 Z924 20),(R Z2588 u122 122),Z3961,(R u20 Z924 20)⟩,⟨(R u32 Z1503 32),(R u57 Z2917 57),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u101 Z1937 101),(R Z3263 u125 125),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z2117,Z3386,(R u36 (R u20 Z157 20) 36)⟩,⟨(R u7 Z713 7),Z2371,Z3783,(R u7 Z713 7)⟩,⟨Z1105,(R u101 Z2729 101),Z1105,Z1105⟩,⟨(R u32 Z1557 32),(R u57 Z2954 57),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R u7 Z341 7),Z2191,Z3524,(R u7 Z341 7)⟩,⟨(R u32 Z778 32),Z2435,Z3854,(R u32 Z778 32)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z2771,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R u57 Z3106 57),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u90 Z472 90),(R u124 Z2261 124),Z3617,(R u90 Z472 90)⟩,⟨(R u20 Z877 20),(R u121 Z2523 121),Z3885,(R u20 Z877 20)⟩,⟨(R (R u27 Z1364 27) u28 28),(R u56 Z2811 56),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u36 Z1831 36),(R (R Z3206 u122 122) u125 125),(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z635,Z2342,Z3713,Z635⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2594,Z4001,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1510,(R u57 Z2922 57),Z1510,Z1510⟩,⟨(R u56 Z2025 56),(R u124 Z3302 124),(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z2140,Z3417,(R Z269 u5 5)⟩,⟨(R u71 Z736 71),Z2375,Z3789,(R u71 Z736 71)⟩,⟨Z1124,(R Z2748 u125 125),Z1124,Z1124⟩,⟨(R u27 Z1564 27),(R u57 Z3013 57),(R u27 Z1564 27),(R u27 Z1564 27)⟩⟩,⟨⟨(R u71 Z368 71),Z2217,Z3574,(R u71 Z368 71)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2459 u64 64),Z3873,(R (R Z809 u76 76) u96 96)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2788,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z1737 u33 33),(R u57 Z3117 57),(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩,⟨⟨(R u90 Z486 90),(R u101 Z2307 101),Z3635,(R u90 Z486 90)⟩,⟨(R u90 Z899 90),(R Z2537 u97 97),(R (R Z3944 u12 12) u76 76),(R u90 Z899 90)⟩,⟨Z1470,(R (R Z2855 u103 103) u120 120),Z1470,Z1470⟩,⟨(R (R u36 Z1843 36) u52 52),Z3225,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩⟩,⟨⟨Z652,Z2348,Z3724,Z652⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R Z2619 u52 52),(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨Z1520,(R u57 Z2926 57),Z1520,Z1520⟩,⟨(R u56 Z2031 56),Z3322,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2462742 ok2462742)
