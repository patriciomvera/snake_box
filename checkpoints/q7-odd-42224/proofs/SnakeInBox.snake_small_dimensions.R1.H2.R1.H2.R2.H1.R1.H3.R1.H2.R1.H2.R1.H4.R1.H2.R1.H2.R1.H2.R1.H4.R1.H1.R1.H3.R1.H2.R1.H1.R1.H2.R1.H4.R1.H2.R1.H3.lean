import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723570860085) (lf 1013430876934635680) (lf 10469212167)) (node (lf 116560313385109) (lf 98531217785703672605851654) (lf 13503516619794991923246) (lf 12214255656)) (node (lf 12819095707) (lf 1744981) (lf 3195139) (lf 15033172035)) (node (lf 32438613270563) (lf 14967087323) (lf 3342663) (lf 32438613270563))) (node (node (lf 1630343) (lf 16980091061) (lf 1062977070777794724) (lf 14227767303)) (node (lf 1253401) (lf 8560262142083443769480) (lf 679987) (lf 548908)) (node (lf 15100813469) (lf 990910679573102740) (lf 3260687) (lf 14362001487)) (node (lf 3691405347) (lf 123709890978005) (lf 3473751) (lf 3691405347))) (node (node (lf 647215) (lf 17114325151) (lf 57731139051561) (lf 10200907800)) (node (lf 32437673631771) (lf 7315497029) (lf 8389615675) (lf 13893009460)) (node (lf 55528357437477) (lf 48934106603593) (lf 3211559) (lf 138552693194836)) (node (lf 101167217803412) (lf 9298167940976811344076) (lf 3408231) (lf 101167217803412))) (node (node (lf 46732801122323) (lf 1613893) (lf 68726792478765) (lf 10469343260)) (node (lf 85837127663781805736230924) (lf 1695943) (lf 139104060407996) (lf 126456051843126)) (node (lf 56628540153895) (lf 6510288921) (lf 3473719) (lf 139654889193596)) (node (lf 12416639157) (lf 140202699612375) (lf 3424633) (lf 12416639157)))) (node (node (node (lf 4630585349) (lf 33538661785629) (lf 1925351) (lf 360455)) (node (lf 47830433718291) (lf 1035945575865442438) (lf 17114718439) (lf 647208)) (node (lf 14966841503) (lf 48933972254741) (lf 3350935) (lf 17046683715)) (node (lf 59927477723173) (lf 1810525) (lf 3244363) (lf 59927477723173))) (node (node (lf 22541666230281) (lf 1564735) (lf 13208400238713586106406) (lf 15033171975)) (node (lf 10330573015638421454868) (lf 745551) (lf 974935) (lf 14227767340)) (node (lf 10699336765825203077155) (lf 103367511432038939215151174) (lf 3277079) (lf 15301640271)) (node (lf 1482805) (lf 121510733455517) (lf 3211615) (lf 1482805))) (node (node (lf 1140957193) (lf 1144019321196298398) (lf 15638241481) (lf 10201096216)) (node (lf 120407194837147) (lf 14832771277) (lf 2072701) (lf 125356405981236)) (node (lf 55528894341157) (lf 53332287348761) (lf 3522857) (lf 126458199326806)) (node (lf 30239992635415) (lf 9298167940976408625308) (lf 3244397) (lf 30239992635415))) (node (node (lf 46730922074117) (lf 55530236715013) (lf 68726792233005) (lf 10469531676)) (node (lf 8117414157133615939732) (lf 53331750395977) (lf 69826438225983) (lf 12482895930)) (node (lf 100066766635142) (lf 119311441764505) (lf 3391803) (lf 100066766635142)) (node (lf 101717040857240) (lf 9371954918371161129118) (lf 3539321) (lf 101717040857240)))) (node (node (node (lf 1105927) (lf 11658617006051033448476) (lf 59930162274341) (lf 12214255623)) (node (lf 84023517438318590189256710) (lf 99135754527523827993837576) (lf 1958121) (lf 15033172008)) (node (lf 53328528777241) (lf 12544182333624451366932) (lf 3514795) (lf 117661166649416)) (node (lf 4228243495) (lf 51133398294557) (lf 3375445) (lf 4228243495))) (node (node (lf 10201669766) (lf 69823216672815) (lf 7047274597) (lf 15435874311)) (node (lf 101715094462613) (lf 1794253) (lf 7986798679) (lf 15435874348)) (node (lf 1351717) (lf 122060287959238) (lf 3490073) (lf 16912449615)) (node (lf 1387141674136125460) (lf 123709890928797) (lf 3514795) (lf 1387141674136125460))) (node (node (lf 1543675923) (lf 1548473) (lf 7449960491) (lf 116558433779736)) (node (lf 119859250970779) (lf 15906611405) (lf 8389500989) (lf 102266795671606)) (node (lf 88255274414894044026257412) (lf 53332287332425) (lf 3391797) (lf 126458870415456)) (node (lf 11437512780695877238806) (lf 105785658228184424664121374) (lf 3285391) (lf 11437512780695877238806))) (node (node (lf 46732801122309) (lf 117111747322053) (lf 16980484331) (lf 117658213859356)) (node (lf 6375612447) (lf 15101206733) (lf 17114710206) (lf 123157785346106)) (node (lf 57727112224777) (lf 123709622493385) (lf 3244351) (lf 57727112224777)) (node (lf 94905178115550791936065562) (lf 123710025212121) (lf 3416479) (lf 94905178115550791936065562)))) (node (node (node (lf 581639) (lf 103916399665309) (lf 1603338648727093284) (lf 13422878792)) (node (lf 118209782161559) (lf 8560262142083443769540) (lf 974931) (lf 17046683688)) (node (lf 123705863954585) (lf 990910679573102740) (lf 3244301) (lf 138551887888456)) (node (lf 3959857203) (lf 53332555767837) (lf 3490133) (lf 3959857203))) (node (node (lf 9887797121270329483268) (lf 12819325087) (lf 7047274537) (lf 17046683655)) (node (lf 7969822190145161576596) (lf 1925339) (lf 206716105719896) (lf 102266661453876)) (node (lf 55528357404707) (lf 999917878962077846) (lf 3359011) (lf 117661971955796)) (node (lf 103916265447573) (lf 139103053717709) (lf 3457381) (lf 103916265447573))) (node (node (lf 15944596496403) (lf 104466222612640) (lf 16040943787) (lf 126454038577176)) (node (lf 33537319477269) (lf 647239) (lf 16980476124) (lf 116560447045686)) (node (lf 30239321546787) (lf 48933972287513) (lf 3522869) (lf 138553766936676)) (node (lf 104465954168982) (lf 123710025195679) (lf 3539315) (lf 104465954168982))) (node (node (lf 117110136316053) (lf 125358554316997) (lf 16980484301) (lf 138548935098396)) (node (lf 10805829783) (lf 6107603027) (lf 1040509) (lf 139650460008506)) (node (lf 1333122667058085896) (lf 1794139) (lf 3227973) (lf 1333122667058085896)) (node (lf 104466155389082) (lf 1013431976714764496) (lf 3383707) (lf 104466155389082))))) (node (node (node (node (lf 1335431) (lf 33539064438813) (lf 1892581) (lf 10470088732)) (node (lf 116560313417877) (lf 98531217821735768159698950) (lf 13503584176538449985582) (lf 12482723880)) (node (lf 14966579355) (lf 48933972369477) (lf 3227907) (lf 15301640259)) (node (lf 58827831877675) (lf 14832853147) (lf 3457353) (lf 58827831877675))) (node (node (lf 1122313) (lf 16980091037) (lf 1892455) (lf 14228185172)) (node (lf 13745439023113) (lf 8560262142083443753096) (lf 1666398940255895602) (lf 13422362668)) (node (lf 15100813465) (lf 1761367) (lf 3358995) (lf 14362992726)) (node (lf 3691405331) (lf 139103322218715) (lf 3490135) (lf 3691405331))) (node (node (lf 9961593105864873607174) (lf 140200551866551) (lf 7047028777) (lf 98966247473176)) (node (lf 32437539397651) (lf 7315628109) (lf 8523833451) (lf 116560312827956)) (node (lf 29139809902597) (lf 5973401685) (lf 3375401) (lf 139652204838996)) (node (lf 103366241058964) (lf 8265136760400524181660) (lf 3457383) (lf 103366241058964))) (node (node (lf 15944596496389) (lf 55530505183301) (lf 68726792429645) (lf 98966515908636)) (node (lf 121508719730837) (lf 1827023) (lf 2089087) (lf 138550679928886)) (node (lf 56628540137507) (lf 5973286937) (lf 3506487) (lf 56628540137507)) (node (lf 101717107974297) (lf 140202699612319) (lf 3449251) (lf 101717107974297)))) (node (node (node (lf 2483200005) (lf 68723570810925) (lf 1892515) (lf 1105964)) (node (lf 30238650343447) (lf 1646665) (lf 140203773485287) (lf 1695784)) (node (lf 1318945) (lf 51132995510293) (lf 3391749) (lf 13422420040)) (node (lf 59926403915789) (lf 53332555817045) (lf 3293515) (lf 59926403915789))) (node (node (lf 40134926016521) (lf 34638576148527) (lf 108203214782563847118569510) (lf 15033491552)) (node (lf 10330573011789929414664) (lf 876623) (lf 974903) (lf 14362001452)) (node (lf 1351843) (lf 103367511432038939215151126) (lf 3375385) (lf 15302516836)) (node (lf 33538661720085) (lf 139103053766813) (lf 3277151) (lf 33538661720085))) (node (node (lf 2214731785) (lf 1564861) (lf 128108541542600) (lf 109961363914776)) (node (lf 120409073885339) (lf 14832738501) (lf 8389615725) (lf 126455917625396)) (node (lf 55528357404677) (lf 5973401673) (lf 3440941) (lf 138552827412566)) (node (lf 11437260579116744491030) (lf 1826911) (lf 3309933) (lf 11437260579116744491030))) (node (node (lf 46732801155093) (lf 55531042086981) (lf 13429720636300764741676) (lf 109961632350236)) (node (lf 8117414157133615939724) (lf 44535388905489) (lf 115457101795695841518534718) (lf 13893058618)) (node (lf 126455045701766) (lf 123709622509769) (lf 3440955) (lf 126455045701766)) (node (lf 1531963) (lf 9371950412022486253726) (lf 3187075) (lf 1531963)))) (node (node (node (lf 73735) (lf 12685107381) (lf 1603340847951945796) (lf 12214919222)) (node (lf 84023517546408279781031942) (lf 99135754527527676485877768) (lf 1958097) (lf 15301640232)) (node (lf 10625756950164884652048) (lf 12544200349672429617172) (lf 3547567) (lf 123158724870216)) (node (lf 7449468967) (lf 68725718605853) (lf 3391829) (lf 7449468967))) (node (node (lf 13422895238) (lf 69823216672799) (lf 57731273498697) (lf 15436144742)) (node (lf 119309428007061) (lf 1925325) (lf 7986798647) (lf 16912449580)) (node (lf 24741763391523) (lf 999917878962077846) (lf 3522841) (lf 16913129596)) (node (lf 1387137825643986964) (lf 139103322218701) (lf 3375461) (lf 1387137825643986964))) (node (node (lf 1812127763) (lf 12685090977) (lf 16040960235) (lf 117657945423896)) (node (lf 1286173) (lf 15906480269) (lf 8389369917) (lf 109963377180726)) (node (lf 125906229436579) (lf 6510288981) (lf 3424565) (lf 138553498501216)) (node (lf 11437512784544503480342) (lf 105785658223678075989245982) (lf 3482023) (lf 11437512784544503480342))) (node (node (lf 83418980732527781374738436) (lf 125908377215173) (lf 139104127639781) (lf 123155772080156)) (node (lf 2080595991) (lf 15101206729) (lf 17114579134) (lf 125356808634426)) (node (lf 1333088032240467976) (lf 123709622493337) (lf 3547567) (lf 1333088032240467976)) (node (lf 104466222637226) (lf 123710025212113) (lf 3441021) (lf 104466222637226)))) (node (node (node (lf 1122439) (lf 139100906021045) (lf 1603340847750348836) (lf 1695751)) (node (lf 118209782210711) (lf 7969930299079227113608) (lf 974899) (lf 12080021548)) (node (lf 15100813471) (lf 120960776315028) (lf 3162383) (lf 139651399532616)) (node (lf 3557187619) (lf 68725987057693) (lf 3539285) (lf 3557187619))) (node (node (lf 1671309) (lf 17114325179) (lf 57731273269289) (lf 17046757502)) (node (lf 7969822190145161576584) (lf 128657491869900) (lf 8523849851) (lf 12080144436)) (node (lf 55528894275619) (lf 122060220711062) (lf 3457315) (lf 123159530176596)) (node (lf 846777897163456660) (lf 121510330736797) (lf 3506533) (lf 846777897163456660))) (node (node (lf 46730922074131) (lf 565315) (lf 1941613) (lf 138548666662936)) (node (lf 85837127663781805736280084) (lf 778319) (lf 16980476092) (lf 117659958689846)) (node (lf 56627600613411) (lf 5973385241) (lf 3359031) (lf 139653278580836)) (node (lf 101167352037526) (lf 140202833862871) (lf 3252619) (lf 101167352037526))) (node (node (lf 117110136348821) (lf 1630279) (lf 139104127590605) (lf 139648446742556)) (node (lf 12819112095) (lf 5704933395) (lf 1040481) (lf 1695811)) (node (lf 1333122667058069512) (lf 6376104027) (lf 3211591) (lf 1333122667058069512)) (node (lf 1548349) (lf 1013431976714764448) (lf 3441023) (lf 1548349))))) (node (node (node (node (lf 1327238) (lf 68723570860077) (lf 1925349) (lf 327687)) (node (lf 1237015) (lf 127008023060679) (lf 16040943847) (lf 548904)) (node (lf 12819095703) (lf 51132995624981) (lf 3252619) (lf 15435874371)) (node (lf 129205167022243) (lf 14967070875) (lf 3490121) (lf 129205167022243))) (node (node (lf 22541666164741) (lf 139100905971869) (lf 13208400242012188368966) (lf 14362001415)) (node (lf 48929945346069) (lf 647245) (lf 1040503) (lf 647212)) (node (lf 1335331) (lf 48934106587159) (lf 3178773) (lf 15033172047)) (node (lf 3959840803) (lf 123709890977949) (lf 3359067) (lf 3959840803))) (node (node (lf 1302663) (lf 140200551866527) (lf 15638257893) (lf 100065759117336)) (node (lf 50031738724379) (lf 100344827939109294114897932) (lf 8523833403) (lf 117659824472116)) (node (lf 55528894308389) (lf 48934106603545) (lf 3408169) (lf 123159664394326)) (node (lf 1499191) (lf 9298167940976811344028) (lf 3506535) (lf 1499191))) (node (node (lf 29139004497941) (lf 55531042054213) (lf 68726792429613) (lf 100066027552796)) (node (lf 6936696433977169445004) (lf 1958095) (lf 8523735103) (lf 139650191573046)) (node (lf 88859811084653856798556166) (lf 123709622509781) (lf 3522871) (lf 88859811084653856798556166)) (node (lf 12416639129) (lf 140202699579551) (lf 3473785) (lf 12416639129)))) (node (node (node (lf 4630683653) (lf 68723570810909) (lf 1925283) (lf 12080021511)) (node (lf 47832447000599) (lf 40136939708425) (lf 1144045712696983758) (lf 14227767336)) (node (lf 18144022470681) (lf 12544200349672429731908) (lf 3416479) (lf 13893173320)) (node (lf 11068532865973856059428) (lf 53332555816989) (lf 3440973) (lf 11068532865973856059428))) (node (node (lf 40134926082057) (lf 34638576148511) (lf 1071984270166769830) (lf 15301640199)) (node (lf 10330573015638421454856) (lf 12175328519692063703106) (lf 8523800679) (lf 15033172012)) (node (lf 11476983971) (lf 103367511405016791359471638) (lf 3408153) (lf 15435874383)) (node (lf 11363464594523139899412) (lf 123709890928845) (lf 3318163) (lf 11363464594523139899412))) (node (node (lf 5435957257) (lf 1564857) (lf 1925227) (lf 10201194520)) (node (lf 102265185861787) (lf 15906480325) (lf 68727732019293) (lf 138550545711156)) (node (lf 55528894275589) (lf 48934106505241) (lf 3522861) (lf 139652339056726)) (node (lf 11437512784544503578662) (lf 53332690034775) (lf 3211631) (lf 11437512784544503578662))) (node (node (lf 46731190509573) (lf 55531042021381) (lf 13429788191944845393964) (lf 13892812828)) (node (lf 8117414157133615890572) (lf 12396576851988690042896) (lf 140203773386943) (lf 116560715481146)) (node (lf 22542605918217) (lf 123709622509721) (lf 3244349) (lf 22542605918217)) (node (lf 94905178124558541550665770) (lf 1843297) (lf 3219847) (lf 94905178124558541550665770)))) (node (node (node (lf 188423) (lf 12685107357) (lf 1603340847951945764) (lf 12483354682)) (node (lf 100615985504407) (lf 99135754527527676485861384) (lf 1941713) (lf 15435874344)) (node (lf 10805829789) (lf 121510330671253) (lf 3211529) (lf 125357748158536)) (node (lf 7449600047) (lf 53332555767885) (lf 3424597) (lf 7449600047))) (node (node (lf 24740957888517) (lf 11732696719070832476190) (lf 57731273498665) (lf 16912449543)) (node (lf 6789122479188201341064) (lf 1794255) (lf 7986667575) (lf 17046683692)) (node (lf 29139809902627) (lf 122060287959190) (lf 3522845) (lf 17046683727)) (node (lf 11363464594523139899412) (lf 123709890863261) (lf 3391845) (lf 11363464594523139899412))) (node (node (lf 82814444134824463330082835) (lf 1548449) (lf 1941739) (lf 123155503644696)) (node (lf 15944730714125) (lf 1695823) (lf 14020088513050138345532) (lf 12214460470)) (node (lf 1368103) (lf 53332287332377) (lf 3473717) (lf 139653010145376)) (node (lf 855785096552431766) (lf 123710025195735) (lf 3359091) (lf 855785096552431766))) (node (node (lf 99516339658901) (lf 125908377247941) (lf 16980484325) (lf 125354795368476)) (node (lf 4228112407) (lf 1008921229322191048) (lf 140203706269886) (lf 126456320278586)) (node (lf 1333122667058085924) (lf 119311307448473) (lf 3178821) (lf 1333122667058085924)) (node (lf 104466222637210) (lf 123710025212065) (lf 3473789) (lf 104466222637210)))) (node (node (node (lf 1237127) (lf 139100906021021) (lf 13134568226422339960868) (lf 1105999)) (node (lf 819742003801809030) (lf 8560226109437932765320) (lf 1007699) (lf 12214255660)) (node (lf 10805813401) (lf 118761551593620) (lf 3211535) (lf 14227767375)) (node (lf 3557187603) (lf 68725718556749) (lf 3359063) (lf 3557187603))) (node (node (lf 647185) (lf 12819292319) (lf 7047258185) (lf 85772107743256)) (node (lf 7969822190145161560200) (lf 1679437) (lf 8389615723) (lf 109963242962996)) (node (lf 29140078370853) (lf 1777753) (lf 3522851) (lf 125358553464916)) (node (lf 103366442524836) (lf 139103053717661) (lf 3539301) (lf 103366442524836))) (node (node (lf 29139004465171) (lf 581699) (lf 68726792478821) (lf 139648178307096)) (node (lf 85837127663781805736280076) (lf 909391) (lf 16980345020) (lf 123157516910646)) (node (lf 30239724216359) (lf 6510288969) (lf 3408183) (lf 138553901154406)) (node (lf 855785096552431766) (lf 123710025162911) (lf 3375481) (lf 855785096552431766))) (node (node (lf 98966516727957) (lf 56630687899719) (lf 1135037413930598604) (lf 360488)) (node (lf 14966595743) (lf 6107619411) (lf 1024097) (lf 14227767363)) (node (lf 1400875) (lf 6376087635) (lf 3227975) (lf 1400875)) (node (lf 33539064504365) (lf 1013431976714698912) (lf 10200743943) (lf 33539064504365))))) (node (node (node (node (lf 1409359877) (lf 68723570860061) (lf 1876131) (lf 1105960)) (node (lf 30238247673875) (lf 1035941177416278150) (lf 17114718443) (lf 13422362664)) (node (lf 14966579351) (lf 46734814781461) (lf 3326211) (lf 16912449603)) (node (lf 15704875170) (lf 122060556427418) (lf 3195211) (lf 15704875170))) (node (node (lf 40134925950981) (lf 1135011022429913244) (lf 13208400242012188368934) (lf 14362402902)) (node (lf 48929945346057) (lf 876621) (lf 974951) (lf 1695788)) (node (lf 2617548835) (lf 47834326425623) (lf 3211543) (lf 15034081376)) (node (lf 3959840787) (lf 139103053766869) (lf 3162463) (lf 3959840787))) (node (node (lf 13825720454) (lf 140200551833759) (lf 15638257865) (lf 102264782405656)) (node (lf 102815008792731) (lf 14027432133) (lf 8255135803) (lf 123157382692916)) (node (lf 55528088969221) (lf 6510288983) (lf 3457321) (lf 125358687682646)) (node (lf 34638307680279) (lf 9298154428528259072156) (lf 3539303) (lf 34638307680279))) (node (node (lf 46731190542357) (lf 46734143692805) (lf 59930162339885) (lf 102265050841116)) (node (lf 8117288054694580748428) (lf 1712209) (lf 69827243663423) (lf 109963645616186)) (node (lf 127005875298467) (lf 119311441764553) (lf 3359035) (lf 127005875298467)) (node (lf 12416622745) (lf 8265145767599913156766) (lf 3506553) (lf 12416622745)))) (node (node (node (lf 78582687194285503361908741) (lf 68723570745373) (lf 1876069) (lf 12080701492)) (node (lf 47832446984211) (lf 48933166964745) (lf 1958125) (lf 14362001448)) (node (lf 18143888220177) (lf 12544200349672429731860) (lf 3482023) (lf 116561655005256)) (node (lf 11068532865973856059404) (lf 68725718605909) (lf 3211601) (lf 11068532865973856059404))) (node (node (lf 79791760605864921497911300) (lf 69823216705591) (lf 1908841) (lf 15301927012)) (node (lf 10330573015638421438472) (lf 1695949) (lf 8523800631) (lf 15301640236)) (node (lf 1368227) (lf 103367511432038939215052822) (lf 3473689) (lf 15436734566)) (node (lf 1387141674136125476) (lf 139103322218709) (lf 3490145) (lf 1387141674136125476))) (node (node (lf 5436088337) (lf 1564833) (lf 7449976939) (lf 13892780056)) (node (lf 119857371906203) (lf 13758931085) (lf 8389501021) (lf 139650057355316)) (node (lf 88255274378863047984037892) (lf 5973401625) (lf 3375413) (lf 125359358771296)) (node (lf 11437512784544503578646) (lf 69825364451415) (lf 3244399) (lf 11437512784544503578646))) (node (node (lf 46732801187861) (lf 97926090784102505085681668) (lf 15906726117) (lf 116558702215196)) (node (lf 4228128799) (lf 14027432137) (lf 17114710238) (lf 117660227125306)) (node (lf 57727112241161) (lf 119311441666201) (lf 3211583) (lf 57727112241161)) (node (lf 94905178124558541550665754) (lf 106389051217826615441096736) (lf 3391869) (lf 94905178124558541550665754)))) (node (node (node (lf 319495) (lf 16980091067) (lf 13134568226422339960868) (lf 1105987)) (node (lf 118208171548823) (lf 114912455614661) (lf 130857723298000) (lf 16912449576)) (node (lf 10805829785) (lf 120960776315076) (lf 3227913) (lf 126457259802696)) (node (lf 3691421747) (lf 68725987057749) (lf 3473749) (lf 3691421747))) (node (node (lf 42334217805837) (lf 12819325111) (lf 7047274569) (lf 16912539772)) (node (lf 7969714099905612644488) (lf 1925327) (lf 974953) (lf 100067638165556)) (node (lf 55528088969251) (lf 118761685827734) (lf 3178785) (lf 17047347326)) (node (lf 1387141674136010772) (lf 139103322218653) (lf 3424613) (lf 1387141674136010772))) (node (node (lf 1220629) (lf 1515681) (lf 15906726059) (lf 125354526933016)) (node (lf 51129237069845) (lf 663631) (lf 139104127525053) (lf 13893025846)) (node (lf 25841275035683) (lf 5973385289) (lf 3506485) (lf 126459138850916)) (node (lf 104465954168998) (lf 140202833862875) (lf 3391859) (lf 104465954168998))) (node (node (lf 117108525703317) (lf 125358017413317) (lf 15906676941) (lf 126454307012636)) (node (lf 6375858207) (lf 5839167571) (lf 140203706269886) (lf 138550948364346)) (node (lf 10920940888539839889416) (lf 123709622395033) (lf 3195205) (lf 10920940888539839889416)) (node (lf 855787295844155546) (lf 123709890961617) (lf 3539325) (lf 855787295844155546)))) (node (node (node (lf 1368199) (lf 12685058205) (lf 15906709733) (lf 1695879)) (node (lf 963857191877664902) (lf 8560262138234951729288) (lf 1007667) (lf 12482723884)) (node (lf 123705863938201) (lf 120960574849172) (lf 3244303) (lf 14228774996)) (node (lf 3959873587) (lf 68725718556701) (lf 3408215) (lf 3959873587))) (node (node (lf 647199) (lf 17114325175) (lf 7047258153) (lf 10200875032)) (node (lf 1269787) (lf 6241755205) (lf 8389615707) (lf 12080242740)) (node (lf 24741763391493) (lf 53332287348821) (lf 3178789) (lf 126458065109076)) (node (lf 103366442524820) (lf 139103053652125) (lf 3359079) (lf 103366442524820))) (node (node (lf 46731190509587) (lf 680003) (lf 59930565189677) (lf 10469310492)) (node (lf 85837127663780156267462668) (lf 1712335) (lf 139104060407996) (lf 125356540198966)) (node (lf 56628003282983) (lf 53332287234073) (lf 3424567) (lf 139653412798566)) (node (lf 104465886920854) (lf 140202833862815) (lf 3408249) (lf 104465886920854))) (node (node (lf 116558702772373) (lf 98530627489893313900199942) (lf 1957999) (lf 12080021544)) (node (lf 10671579287) (lf 5839151123) (lf 3162371) (lf 14362001475)) (node (lf 32438747504683) (lf 104576584825608357357961242) (lf 3260743) (lf 32438747504683)) (node (lf 33539064504349) (lf 1013431976446263456) (lf 10201653272) (lf 33539064504349))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11a423c49705ca181c3418699008e08e442348d587fe042c03585510aae17c42d8852d0b322354189802304c20a8a27fc5eb09fe00022bcc5db0af123ae04380aa8a2f176c28b47ef8fde0c32474c47909b1239e0d888e58f760c3a471c06511c522d621a888b116a1052471c0af0f7e06c2470c19703a1237e34c88dd887e10e446dc75b08061d7a46cc1ff0361235e10f81ba91ab01ac05748d3893e1354299841490df0a14436886e91a3127418748cf832e1492466c08b010e1412465c14510291e76100879c9193099420948c78aa2164c462c1b3100f12841874547900e151a2cac4d50b2a0c3a456c1450eb517d604684b5039d16e613e84288a6717d42dc435f86be22b2289c5130a65147628e8042835b06640a281ad11871efc05748c180f206fa440c881097122fe3d481b09047208c2a3450f8a1e151a446c79909711436286888c917b1dcc20a48bb89520bdc25c87ef061d22e603388ac8b6b16d428685df0972126420c880d062122de25586e48b13162415645b58b6a10623dec7bd0b2522d63fc854491670e64458c35111611fee13287fa9163099418948af81320762456c111115122ae1ac88a9805a02ba453c4a70ebd229603583109147129c1ab88a1886e12e244fc223023a137c16980ec913b04fc0bd489b82ba08ac0e645318b6214c244cc36d112f13f43aa489583fa224e0cc87b0912312cc0b081cc911f12ac1ae84b8911b16d420a488b886a22260b08174910f058421d8176910b19b430184f909fa19ec339823709e6220e1ef804691031dc40d7487f874e0c7a43ec06b036d21ee2fc859c90f308dc0fa4525841606ba067c383019d01ce000807309fe17ac2924877891221d6023824110e70f7c27a477b8ef611c4242849690e311c424b486f88120aea436c3d5066121ae04a804690cf0f5c27740cd819a180c433860310d3102c00248678cee10c43c78674819b033425284a7095619ec33b88658cca218611f882490bb0f6c1c3c48909dd033633684b9019a19ec27d84f90ce619e442e88610c7a0d6c1a7838690c3218433582f310ba0cf43368603024610041d7866f068619c4431c3dd008d218642e866d06ae0d2c1c3c66f0ce20f541c3485d867a217433783af07f60fe409182f30c7a0d8c335485d867a0d6c1ab863d10c219aa066c4b9067a03343388347069e0d2c339863d0cd62174430c2f302460ffa42ec4b9019a19c41a3867307be19b43018046870f0ebc26c847110bd033619e866d10ba19cc1a984fd0cde19e406683e1070e11c424384db049613c21c3c781057620a418b40cd8cda13bc2798487047603343c0838709b2217e23c82ba90bb0f6c336860310b720dc279485981320cd2080c5ed0a01033608080cc90af0bdc1954855898a07b2429c789035d16562f985e30b292146257822f039d213e0cb8680909b116c270484b850a0cea03fc07f037d161e2c382ac9093116c26c484787be13ca122c245008d21161ed84f2905f01dc4174843877a210610e84dc907f0edc26e4225844a137241ec3bd1077088c26e483985e60ddc20048378482011a41ac23703b120ce3dd8310906308740fa482f877a0c6a19cc3db067120b622d838909b120ae26c84050ef520a616682cb09b1209e23a84d8904b1224278457f8ba215fa411c50f0bc920861428336903f17943c387ec903b0e0426c481b847e07622fac5d30be920663e081b2902f0cf425c4815832e06ca409c23f09e120460d9880f8f12106211cc239008d20362dc85d30b2d202e07d80469013020c05a48078a1e1552402c2df05c20a8229ac5130a691dce3b985b48ff317c42da47e386a61fe43f14803847607d2400c22103791ffe11d84f2816f048c05b47fd86861fee17b83108fc70e643f147f98fde12e23fbc60f00091fd62ef84b88fe7182c00247f186221fbe3be85de8fdb10c420c47eb8c461c7c02347e985e610022dbc5e30b6d1f9e30a80048fcb048c3a7432180f20c823f1c35306251f863a7875b0e8e1f7e1ed84ee8f9311cc3e447dd8206033a3edc2cb04ed1f6600287d7825606f2295c55b0bf214aa3eac4070e291f4e02182ad0a3a17b42c347d1877a13723e7c47509b51f361e584f28b5f16c42d747cb80f208840df45658a2615922fdc5e30bc103fe3c985dc813b03fc04e455f8bf6178c2af47c988f60aea3e3c45b09b51f161da83a505751f0e1a787108f83144c2ac47bf8aa21ef62f8852c8f7714442ab47b988721c5a3dbc5d509451ed603d81c28f6712cc21347b1827a06ba3d7c20b0f5b05240d747ab8236011a3d4c5590972144c2f447a780ae06fa3d2c23f09e51e8e0a281ae8f43119420a479f85ee128a288c5110b311e760cc81b08f370e841d682ba8bdf17c42f747998f2217723cbc22109b91e56259814102c2105421385b30f2717e42df47918bf2156a3c7c4070009141600080430a0217b428e450380021414281478d835e1e2e20a87898aaa1e1e2e985b88f0b07ec26d4783832e06c23c0c3a707720aea3bfc085039d1df62f885928ef70e8c1d982ba8ef3015c0e1477780020ab428185db0b111dd61d784d88a13088426d45078002142428347738be2177a3b8c5df0edf17c42a8476d82c2109a3b5c3ab077e0aea3b4c32b0942073a3b3c34706c2194a3b2c739068e1cea3b1c273062d) (q (ReplayFast.packedGroup 6 0x24b627c863a91db1bac476492b890e13c247bc1e511ed24a631f81450cad249e22984f0924b10f425c49238d4e182c481892189f21ad248fc23b09e9247611d81f292370f04186491984f60cda28dc51b0085245e1ab83530e25146e28d85eb0a6d245611d88449227122c278491188061cba487c2e305be0ffa2a8c6150aa21bba2e8c6b108061aba290c5d10a4122de25288b6921b0d4c1ad8654921705143574909832e2242480c35306861d1247dc38303e91e7e25484ab0db517562fc85d50f3d231e3e2866690eb038c34e84f909fa038c1c481970d6a182c35386ad0aa21aac17b834310ea231c33048758d4e182c3e2848710e9239606983c6918f083403788e69133065c255843f028a2202437c08503a11dfe114877e87ef151c0ba43c1860e1062071c3f701c60f023c6c2f7061d167620186e08b330b94170842c8a8b18cc00243c187820e2427c865d0e361a641ab84f909fa1d54091820b027a110c2cc85450972065c0cc85df0dca1be42f881e5046e231c12c806f042a19ea2ccc4f909fa1d5409184a9095623543a686e500ae22640f2809901710f061058389060213241e084fd09f21d5439b863b0cba048c1bb82f307fe0f2c3c6804710de1a641ee81e5027a1d3437282f70686233c2a785570bf216c42ce859906520c3413d83388f1b082c21784490eb61c443c6486f824618ec39b80470d320f74083813d0e9a02e417b834300ae23940db43c1894a12a444487370cba1d34223886f078123ce082804687830dbc142885b0782229e1c0833091131294453486f86ee0a14437885b85960b2414c45e3847a011a2a8c3db10b51516221835711010ce6130829881c7038c47983f706720bcc2a88545032e191436b861302460ddc44183fe8ab70854332455185e604f4388868b0c7e112447d45458992038c1fb88f30672178c179820b12020fb40d7854f0aa217e42f8855b0a8a177c44484490f5e195c3f2875706ee0ffc25383db09720d0c3a34889908e0bcc47d863f0c8a222432c484785ca0b8c36b868b0e5e13d411488908bc7111c20185e28673082c48083890672100c38888470dbe1e3623288d30f19211e10584ab032e233c44083570e2a1ebe232878a8e23052409e86928bc712242f08877055e0b7c15b847d092d178600f802108590ce6105890106721c442f085e90bc615cc2f9855912160d5c423806f0f5e112c48481971219242610587b10d161014484490d8dae184c3408665112a1b44481c23b042a07d406380468f5f082c1c487af093e065c0cc84d50da2116c11d849707e613d23d7c20b0f621ebc345860712121a4c237849707e6240a485c6870da624160cb87b08e23242c38686190da612ac14384b9067a0d0c388884f87b60cc219cc2e5090e213c2a785510bf217c42ad85df120a242c30c86d30e2e12ac0cb8161050e12e40e8833d0686021419c871092170d5c45184b909561b82482c9050d0d213e105890b00de06dc0d8813d109d242e484813d112a233c3688665047608540fa80cb076a0aea484c7c50cbd240621789091202122448587b98f72110c21b869492170b9448349098c7e17fc327843910ee1962483c2f311f5241645186948f731ee4343490192020b7c17983f311fa240e41b84f49203048c48082e30d160ffc22183770e19240621788fb11fa21d247fc83710e523f630384430c3123ee091837707fe0f7c023801b00420a82479c0e311e60f2611f81e5024613cc1f983f1079123ce07183f70c7e08fc279864f07120f6c1c08653068613c424484870cb20aec21c83b51176154e037863c848f091c023454b90f617721e4c3ff05c60f7c023801d003602ea071c4fd01c507de12388f6831b0bdc196417d803a0012071c3f70caa1a4409e80e303ca1b7446785530bc6152c2f983890792132418083c5041605f423288f30e9d05f6393862b09aa13043788215008e0634063817d03ed23ce34880e303ca1b7409e88cf0aa217c42a288f291f3008c0bb48f391e6058447848f382ea05ce21c88f081c70e2434883c9027a132418083c5023a1c9c315820b04b2085407186f1098222542a885530be2178c2a285f309aa116c02388f30dba075c04a8155016a008c0b948f389e2124c24488f311121d42478c4030ea10f261058229047608fc37886dd033e130444a854f0aa617e42f1855b0be6224426a875108ca23c21e2c3c905620f1247bc09503b123c6201874e87ef0d6c03583f7041613f447881b7027a1a42478c38909f21d54393862b0aae16c42cc830f05ee1d14478885a91eb228c38948f3885e125c244869108721d42478c3e5008d235624d849911cd0fde035835b04160e2442385510aa6155c2f885e30b62177c2f98599061e126424e82f70972135427c845b07ee1cdc31d874d10c60d6c1c4806b0aae16c42cc830f05ee1d342a885f10bbe126425c88d50e36110c34c48d585e623521fbc8f107ed23562a885f10bbe0d6c03585570b6216641878499097210bc1b588d487ef10bc47983f7092e0b9442d801d00420cea1fbc2df05e60fdc19a8331003a0e1c14348f38e46189c43b874908721a3a478c2e307b60f7c3138046908f082c1c481b1036e1e7424d849f094204f42ca830f08b6164c2f885df097213e4217884705be0fcc34c84f3047623be12088ed8c2a) (ReplayFast.packedGroup 6 0x6da50dc261062d229603588a49433136c238878109b9285e0a981bc8f031bac3c04a15822202a23edc7db0635284e41482768f931bac3e44a11829a06ca507c261053522960a288a4941b01dc18d4a0b8a761582504c277062d281e1d682f1080128161d083d707f5280e0128063015d236603288d890d707942f1886b03b1280622f895c93ff0bf417f877693fb06840d1850093f702341a7888d03a527e623f842493ef11944ae478d868a1e324fac22d0456010a4f9c43913d927c63aa871b0e9a0bcc1b5840093df1c4c142874493db100c4f5c4070a89064e0c9817493d30694291489b833e226a4dec19f011626f24f3c48709dd2796203858c93c71fe44f0c26d028e10624efc19f1121277623582ad0b95275e4eb874e93b70be418649d9880e16b24ebc4070bd927561b1870e93a7087c33049d1880622224e7c1530fe5273612f825b0619262609884148a37262428d87d2939708fc42249c983c2178c12c49c7938a140c44ec02511391ede3db8046938b04cc0ac8174938707344af81ce93830f6c1fe49bf804a051c0bd49bd845a073a4ddc1e1047e075a4dcc1e1103517ae20685ea936f1ccc15d49b58e3e0aea42fc47510bd26ce17883fc936300a408780ae90bf1cac42f49af88ea1b224d6c4a910ad26ae17983fc935311d435749a7833214ba119c22909e108c611982310a39269609b8414934707840de41a7834e0bec29149a1805a05da4cfc1e1037d26760fd81c293370b04189437f861e0afc188437b85f203141c8837b06fd01fe0f0807e8a37097c12d831086f70be41bd830e80030bdc17d80010125044e28d811293330bec1e249978d160aea4cac3c50b210a7e018829e9327053420c499184ca203c0da438b85f20e2c187498f8452263623f84f0914b10642de85bb0f8214440d984a11149262e0aa808503bd242e09e890a9313005400980aa930f1eec1aa49858a7615524c0c435082922e60338399130222e24c1c5970f0e10624c0c52d0efa22c24bec5490a2625f24bfc6c1057525f60bd8179026205540e081db00ae0214055497b83ae076c082809e92f31b5c15d435586aa019c1cc830e92ef1fe420c497583f61382424c849082915ce201875c8a6f023417b83450aba158c3be85310b060c3c05580a90a420dec01480f102260f442b9853692e7010c2be828092e312cc0b08435085125be220896d84ca10624b5c947036525a605780a9005223324b3c1810a3d2596012817680ab0bec043805492c71a9c42f496183f6137249dc2fb061d14be03581b084cf14e429740358cb2102c2ed4027888224ea007c06d006a099c013813f001d257e0ae8159119925760a0841492b7050445a495984ce0c4a4abc159026605da4aac45b082912be25781cc92a71d3c21f869092a31c341ae8726929f176c1a785d2929b19741b08754929717b41b085da92931d9c3a2834f0ca9251e3b7855c8f8719741b1871a8c47188c3e1864a8c470d2c1b1865283f3090c0fc461f894a22240b385ac8c07197c0a286748bf3065c0e745f1832e07322a8c6eb0aa1148625a85208bdb18ac00245eb8c6e00122edc5ff0009176630980048baf188c00245d38c4e00122e1c603000916c631780048b5b18ec00245a78c0e00122d2c6190009168e30f82ba8b1b1874002458b80420012144c2e105110a1e17082868b0f187c002428385b20a0a140c2d9050109fe16c827e85070974141428184ba0a0213fc25d04fd0ab62d682ac8afb176c2be45858bda161a280c5ed0a0115de2f685768ae717ac2d341298ae604a22a4c5730a9115362b9854c8a4717c4291400f8be2003a2b4c5f10ad1160e2d885a28a7b16c42c2450b8ba6142a29dc5d30b8514e62e9858286ff17e41bf451f8bf2147a02ac5f900a9128e2ec84a28a47175c251437f8b4a0dfa162c58d05890ab62c582ac825314f4094451f8a7204a2285c53b0251015629180548087147c021400f8a16003a441c2e31105233600a88cc91730d4445c48bb868622ea3cac4350f2914861a28520913f0efc44f4945824620e2463c6eb118d250e218841490a3067c4284165802e0592241c2dd09050bb616b82ec89030b7424043d385b60f4a1e8c2db07a109be12d826e805f004c017428380320a0a140c019050109fe00c827e812700540494091802a0242480c2e5008d00ce00d80328063006c01842f585be0bd204fc01d013d05ae00f816a82d3007c0b4476592021d921f4c2e307d10fae17183ea87cf0b8c1f3448d85ca123204ec01d0139250637a84370dcd24fe1ed83fa8a430bdc046832a8203148402140018002040429344f7847e13da49ec08d03a114062808000927709941484939810a0cda495c5e50f0e10722b3c5f90acd23561eb84f290ef0f142ee4875888612e23e2c2f306d60fe23dbc3df07fa0f2624984f4878b17e43db40e381c60f141e48640878b038c43a87c50cc201bc10684c906020f14353860b07120d6c46a84f90ab212e435a88770cfa10e435843c981c621d43e284c906020f1427c83c88f8b24e435384f909fa1ad4356892b0f890f261e486b4927308fc490493786860d6c329493581360762499c1e503b1164e1c084f28ab317a42ef85730be215642c98807900e06c2498c01d003e077a2dfc5f90b7e1092497c0990665075600e801f03a9))) (q (ReplayFast.packedGroup 6 0x2b0c23c8979007603240754ac388e2137a560c48709e921ce2438872957f079c0df4abd805202b255dc4f90dc92ae641b8258956f17a42ef87c115631df44624aaf955e176455886e315722aec1da8ab6957710344bc4ab9955e2ac437183a5156f13f436e4aaf8d6e2abc36c8ab7081a1762557caaf01c61b8a55bc3bb075225e255ac0cb03e9115e22b81f295670eac26e4ab18f2e2abe26d8a4907562ab6238897891e7006c4798258955701ec18f4093820214a40494aa9805a02b20a1c143026a140a0b4c42d0816204c0b44aa788ee11bc4db4aa594962572551c3db06da0fea131c145032e12cc0b081d10aba15843fc850f0a76098c20c4aa1886a12cc0b088cb130a10a254fc10301c90cfe1cc806f05ee0cfc4734a37874e136228ec45b082a097e0a486b48003097c000405580b60152131c43b146d004e009851c84b7096c1314769896a1da2282c0170a09289612f8a24953b12cc3b649fb896a27ea1bdc4c706f516fe25885be8aeb096c2ba49ff84be27fa000c015000123660cc88d8953706944b340558346015254cc433119126b61a189ac8c3f187c45b4a9793a61a6a54ac07b0bad2a4e03a85da95231a9c15d42898dd60aea143c021051105ae0108286825b04b40b547bd8f7a0d52547c2210f9d147601480250a3925ae0cb806b12d60742251c5f50aca128a546c38107d5151e2a381ae942b15240ba42678526099c0564349811a0d2450a45338a661352505c21b09b9264e0b08a0a84d309a44c94a0b8876282a545c73705752a262198414950f09f42df431184ca0c42542c5e3126a011a541c23703ad2a0610e84e094ff088c1df84de94fb019c4594a7b886616e2131c26304d21dda2cac2f7073e019c2ca4a73856629ca53cc4f109de04241f347db8fb60c7253bc01d003e076a53aca750d9a07f43594a758402081434d4a7385720f0a4cfc21f133d29c615782df05c209e414c4a6f82ce076a536c033017529ae1cf878c914b0d6422088a494d301bc03286508cdb19b415d4a658f9e209c0fd838911cd298e1b283af1411298610181ee8b1700142e9858b003a0cea52dc13d0d0129560cb84ab110123be17282e309dd203e03788ba8fd30dc43f44551893615423e4c4ab032e082452d41dd812a07723bdc09906d20cda30ac45b10c5124e341843f028a185432380650f921bc440784930ef612e2431c38909bd124e341843f028a185432387c90de2124c37b833d06b623bc376480f895212ac25286ef0da2272c37c47c986c21f2425c84a714aa1bd23e4c0650ef717a43e08863036d1856341877b0dce203c37686150da2124c37b886311320cf41a5835d0dde1bc409187c88c2b1bac30a886a944f05d4411c823097123be4318a60901f051421f806f0f0309941ab85b48ef7051421f86eb0c2a1dec37884fb09fa1be437b8a65118e1bd425388ef101e12e42ef8a630ff21bb44318a2711321e043688a67890e204a407c145087e0cf41a986ed10c6203c27884870f0129963bd86f1028a10fc1c483990dda0dd4431880e94c7177c3be85e90f8201bc1a988c48aeb13fc2ba826e8ef71dec431c2090d3d1dee37584930dee218c37a844705e61dec4a2486389261bdc1bb8145087e218c53086ec90c7129c0a2843f00de06dc3b785df09720d0c377837702461bac30a82f310c60ffa530c3af101f0c6c18b805704c2203c0db4a5f89261bda52ec13b0a05296e0a4888094b309943fe4a57828a107252ac4b909f612ac37c88610da129261df847909c1045608a804693f30d9c198494188e2136a483c23f04b228cc48048ef8dd623ba249c4f90df21bac30a84930dea231e41b88248aa322f425c44938c2a1bac27e86f109f21be424986ed0846154437788c70dce0d2c4a084a7097217743c986150dd613f437884f90df2108c2a886ef0dce09f44a084a713f2185437584f90df220dc27848ff9496250a463c4fd0de20bcc24986ed06e2185437584f90df21eac44183fe8aa30f6c1b28331050e0bcc3d583fe892713e437c84fd0de21bac30a883709262114377449389fa1bc427c86f911fe1bac30a804702360f7c41b84f509260ff434184890dea10e424388c70aa21b9c253847f04fa228c2df85dc8aa30e24375890714921542529c5dd1145294607f842a91ff13e437c84fd0de21bac30a88fe949f177c526c7f913ed292e3fc87f4949322ec033864691ff011c24888fe948f17bc3be830d093a1352282c15d02b2141251ac7910f26074421480851231282e259808d069a09f451a832d094207445058428946b12cc51a85a08a3b27f428e4a45891210b42058168948712841964a4188ba04dc3bb4a3f8ff2104a51ec0ab1477016c0348500947301642814a3789660584443828d085128d629d84288907064c24148c3918606da519c0f903b1229613288a49463015c18d4a2f84c2104a414c4350ed91f261d783fb062e0f5426c88290f9209da516c079063528ae17b8328941f10640118a0e94530e9c18d448d891a125a1afc06506bd289e41384d90de6116c4c0c14513012896250849913850a462198290944307ec51047a3832e1e8a511c3a709b9167e16884dc8523167c2d087f90a7214ec20c829102da10a2510c38909b9287e110899e8a57074429580aa927b058449e480d882620341864a1d8292) (q (ReplayFast.packedGroup 6 0x15542888787158a185420a48f180fa100c1ad806b094e24443ae451d80fa0d6c03584a50932126c3b0822313a21d6c0a2843f0366155c2aa85110f0e14744318ac4877704c40bb417d888610fc38a407d82fa12ac253807d0e7e218436c407d82fa12ac253807d10c909d613a82ba80fb13f40be84ab094e01f41dd86e310c21d721ddc4ab094e0eec432c75110c21b721ddc83d0956129c0d4849b06c223c40d6871703a619dc016806502220eea0d6c86500ca04442448825102608ec36f86d30da200b40ff81ac91e312ac25484a7035215cc370875703a61d2411f8813087e0d9c279872307c20ee424382ba8ae705a416fc8610f3d01f6253894d0ae6129c478836100fa129c20187170cee00b423a878505bd267e1dc897b88f613624a8c0650cc101f625484a7014206a413984030e920d9c03e494d894e20f42b9417d894a1d0c252875502fa24ae27e876082fb1294254874d014225343aa888902fa1c6c016892b05be20f433d492b83f61f444774169850a12242238168856b0f6c15a416782ce25ea48fc489088e125a3dfc4750f7d169e25386950816169a488c49909362992487c36b050a102437d82711515091e12383e589e60f9402348a58d2e229438c4907920e1c6a452c759114a1d0216fc49b05bd241e34c875b114a1d0a481c81314ee241a479c907102523be33d82090d69238e39d83b70cdd235e1d582ba80fb01f418e48c78e22242c33e476b880a2a2a127c24f0ed5231612788f29183093c55c479b849e1e6a44ec24f15090456127811490d7093c463484d849e21aa3dbc24f0f6d20de12789c88577093c15d45e3849e178a405c24f1015091e1278246848b093c122482b849e20da408c24f12051efe127882a8f57093c3d54239849e08e2023c24f008d1d8e358840915211cde20585ac87071ad4105876081cb0394076838301a11cce50983168e4f07ec42645d988161762391c49b062e0c6c02b826110211c7e1b387628e1b102c2f646fb888e0bcc14c45478936151c0bd46eb93521aca36bc4090eb90eee05787bf03650ea63a0867907760ea44db46c1877a0e9c1dc866c82fb102c1b3817d10411a9e4bb85de8d17141c2c0464f842e07d230dc27d0651166628281d08b0f0ebc3cb44f783ce2302257c145158d0b9603a88d685bf04444714289827a06da127c2e505be093c144849685c70edc54042d58616106215bc21b037d0ad61b28330855f05840e542898d1610bc12782b5056e0b7c17182af05121b5c25787270d4e161c3998ad911de13dc336873707120ebc38f86eb0b3217742f485df0f22144c2a4877d0e1a0b54327836d0e4622ec03785090d810b564e286fb0c360b5444e8067127626c418788478a0208c4512470d85c60b7c1ff825509b51bae19e835b15d5161e47786ea895f23bc27d8736864f067c25742e1864e10a2144c2890c9e0b843868586902f085c26d472f80f6267a2ccc59909711cae0db838912e90b8617082e3067a2b6a386c2df049e1a9c2cc82890c9e10bc15a82b705c60abc25c85e90bbe1f043be8ae50e662b6433684f707120ebc38f806700fe1b0409e88c480ff088403f44f785be0b8c26f825507f90a26217858715d2166427b833d09721cdc2f487c1051213e439945878e4e13ec27b873685131a9c2cc81e5056a0adc15785870d8204f444a8a2715060a222c3c24f0a11107e11b8258849f093c20f85868b33129456a45878e56093c217868b08b60ad415b858712c6166427b8737094a0b7c1718aa509f60cf439383f915d20ebc56f45998e56050421786d7095623bc39b8ae10b321c34223872f02c2250c3ca8aa50b6616f4272833d0f22152457481cb02ee029c327459989561cac157828b100a1c7c53185990e4614c41a585e7097120161ab8265125612e22ccc3af1009161e127842f05c21ccc57286d70956161c25c84f909fa0cf439b872715d2193c1a7884f0e45161e3998ae50b0e1662402c2df05c60fe41fe836506e60cf408587231552193a2ccc5dd0f221664375c4f90e6d166636b891f108e067c37544f785c60b9427b424f8d16093c395843f08b60adc15786a708fa05042cc872f094e250c2de87f90a92177c25c817b067a205c011880512a11666395843f05c20b940b485990e6e055425284fb0e4e289c40bc2df05c60cf453883af07f1093e34584750e66244417182e509f21cdc201891f0e5e13d43758439049e08fc36b819f108e13f43c887270bba205c4874aeb8c9e2ba6091890e95cf1ea446c4ae585c60b9427c84f70e6d161e205858695c701440e84911894e2442570c4fb0e4d2abe557855495bf1c7c1ad864e923f0b8c172891e95bb068c04381d095b70d3c198872294e31c7c19e835714e21c32429c14510a6260256cc121076e0ff2541c15515052b5e203875a95ab0b9417184ef0e6d2b4e364843f0cfd2b4607a80a883a71d5c0a286ca8397074c24d81ca959f1a3421f873c959b1fe44c04acb939a01842804ac98ee206da554c08d1551167e2cf84da895f08bc2574ac78aa206ca562c06b061d24ee02d893a8193032436b861302292aee2fd84b8955f1e1c4a14979887a232240cc8190bd1032655780c909ba1b8a064c6d70c26032441b8aba81932abc36b8613008e03243718aaf0c261b5c27c84fd0dba1edc37240c989be) (ReplayFast.packedGroup 6 0x11de23b8449092d128e0cf84a293670ed44d94b2f887a12e43b988c8965b11e415d4b2b8aa22202568c067073222ea28fc51f0b65164e56884dc88a713c426e85930b3e136c22982ba955b167c55684da95fb11e457e4b2985f20c3a568c8450b3e164c1e143e78266056c54d43858cf20ed43a941f983f2040c1c283e681df03bc56846258e42189250ac54f10f614823eec435130e050450a85bc8dff07d427983850fb9174e02b80930ba5189637f86250fa52c9e3a3875b108a1d3a592c1a503022152520c9db083229042094b2388b626a421f84ae8daf1b5c4db49db871e276a431c863061925be0a0896e964304ac2a24b1f84e20c5a58ec4050f350a7e139829e9637100c14342198d36086433049cb88ea272c26c4b198b3e136c26e8471074e25fa58bc4dd08e20d52521c08d0f2221ec5214b15942e17b2521ca430be92c4e1d7882696231e8c4a38908961f050c0d74b0d89ba0ee41d38b0b92820aea584c43708621c5200bc019002e10a2079c4630825014e07980530029087610e8660960f1ac420587f2959701c4565454786a2151a402c43d10092a962538aa4905312cc41444a3896a128a2dcc4b10b712a9621a8aa490af12c442b449b820a126a440c07d11012ba64218ae8960b051445a42638876098a4b5c07d12d5219600c886494f712c453d472383ca1c8a2fcc07d0bf117c603e85f08fef01d43fb4adf87da2b7a375c40f0dd50b960f382e4954f11d4553421b84361a6a4c5c9fd039d1fee4c580ac8f770d043c187bb0ff514be0cb852e88f711ec5484b038436136c26e859f08e20e8c15d4b01876e210257fc02d02f12bf61d984d895f7025c19a4af984d60c32497c36d125d2bde51f85de95eb10d44ae409385ee0d0c1874015802a024a579c6af15e3101c3f94aef939e070a575c06915d52bb6016844302f505ce0b9895286730ce418644c38986148a575c025015d2ba610e8a8295c313742cf8ae095cb25045484ae191f60f0a558c26b06250b0e3b78ab0857f0afc1614adf86c224343284adb831a2b662bd828095af020c05c48d79282167c46b4a1186a610f42a34165824e0592419c07104da20cc5084ad580e209b450887bb062528460388a10957310145484aa988e20aea2dcc43b0b710b3e167803a950b0bdc17d80908fb3086c3ec4a8389ba167c26d83ab150311c44da4a719492137426d83ab08e225fa532c16108721eca512c161064d0c2621a89090aba1dbc3fc88cb061210621aac3a706a91a2e0378782883b1a2c14042c385861072509c4fd0d2d27ae169803a92ef05044bb49d584da10624e8c6af04ca1a8a4bbc26512ed25ce29184e7084d207e4518265103d067613287ec833706dc0d78419082a066c0ce800d12e514e629c85e490af215c197827d0e1d272e1d383b91235272603c87da805700ac14a49c589fa1d724c3c43513ed25ee1398449053125ce1608574929b1d1c20385d29237101415d491185fe0144196490f84fa10dc2144907880e1d3a479c1530bd90a461328290900f1dbc3be880691e313140cc83c491ab2b5c2d648ad877e2a2a452c4050b45225e24986f290db13041e2486585b225ca2ecc0770bad151e13287f90efa246c458449b81f600cc05a407d8a8e126c25384ab0dc201f432c809910ca22222a3c4ab0a8e1762432c23f1265151e4308546907f08fc0f281d511e520be20482ba8c3f026430f81da8f3f08fc04c89328e6f045c0234723813220d2386c3e109dd1bee1b4882e8d8311cc5484615845211fc1e584f48b4f0d9409083b1127d16761ad89d48a8f129439b451d8e82080437644b78e1a1d4224dc4a709521d2220dc9eb0ead09d6202827487531e2420d435587720aea173c3010d820ea216fc29904e309c415d426787720e9c545407d8b4e099c03e823f0956167203ec07d05be099e25b835500fa1294444875b0952051421f874d05ce099c1d883a10cf60834487871b005a151a173c4a509521d3425b875b087e0514444851d00f9099e25284a90e9a10fc44480a106ca185424d83d510da0cd413d8285010a1c6c3e1802d07f60fe408582e704cd126e25284a90e9a0d94545849b00ae019418c867b058e0484200449b894a12a43a68365028a2224050849b0366155c503890f0a62042c38d87c3115118562048888896f12ac4e8861500fa274416fc4a9094e211416f40e781da039c10a80d086ab01f41aa84ab096e211430ac23f0b3b090430980468ae70dac1ff44b78952129c16fc2df0e910d5603e8355094a22243b0875b0952051421f874d096e14763a1890700d60d6c2da828506d6098437d44b7875e0d94391435593a212ac25483550956129c25b851d108a08fc2ce451d8952129c3cf8749047e204c46a848b057512de1d9897a86ab1b8c4e5874a835b088c41f407d8932126c03e806b06b612dc0d684fd0ce60e7c10688e6835b12ac253835510ca129c03e84b711e214741aa835b095615cc0d6451d80d606a424c849b03a6147433b45738ae60d5228ec98703650d5625b807d00d6129424c849b0eaa19ec1aa859b0f82274445681b2896f12dc28e84ab094e13f4432451d894a225a25bc07d0a3a23c425b830109562444452822310c2032225bc35b00d6129c0d4849909361d743ab81d3044612dc30a49118ae6147230ac1b30aae)))) (q (q (ReplayFast.packedGroup 6 0x8ec493470582921e82318ca2f10fd17ee06b86cb0412082c33b88410eb9128e0fd84a309ba1d722f9c21709b9151e0cc8201035d106e06b86cb08361a540a286330a8e1bd40cc85f30cee07fc21f8881068e13ec3a483e50ebd17ce4e28695083610fc06b86cb0a8e1bd40cc8145107a1cfc1a9888103fa1ac208ac215022a08e412c45478a8e18cc4088b208b5711c440b45878472011c06388308a8f151c10b89c48a8f2c842a384fd161a1d722a3c9c504760fb45704545874e258a1f2c82b07c9146e21e85510a8d139e0cc81490a8d128e06b87c50d95116611184da86fb0da418d40f1887e1a5206bc0f10ea2035c4e2422d923a08ec22c84f481af035c0f386590d2a151437084ab01e21d4411084db06fa177c3fc845b045a10fc4ae86b086fb05bc116c4750ead05be21f8b4a81e303c43ae816f0cee0edc3cb41f587660e8c4164055818601520b7c0f10eba088435885450dc2035c255869503ce196439687cf0eae10fc0a0816f0e7e2c0c1ad80670b6a1bd425c826b0bba17a42ef87910a261df43fc89bd113626c41bd8a010a3505be07885870eb903c627c80f10dea084c3af863303e903c63af85450dc2035c0f386590be61d24046828701e20fb425586950e5a1c14318819f094608ac116816f097217742f4879110f6144c2d5837d005a02b4055811300b2018c27345ab8a8a1b8406b81e70cb203c42f98749011a1a542b985fb0ced0df608088650b560df20b7c5450dc2035c0f386590be61d24046828701e212ac34a843f0f721d5c2fb873f0bf619dc53580670b22166c3c8851302dd17ee06b824d0c6604843db8047074a0ed443982ba8bef0bcc2fb44a38982067c25586950bea1e442ee84b9087e1ee43ab82f309461cfc2fbc37112f50eee1dd81c28be718cc27c875f10562112078c0d703ce19641a7874906c61c5c31983d10fad03be04585e90a26177443d8791015203bc07887688ae7043c55e42a18116043405440d78ae61d4406b865902462bfc31985f30ebe0a8412587b707e213ca150c63301ae19642b987510246220c15045f396aa2bfa2b9caff0442271206bcaff04421d7427e875101ae106a0b7c1d102de02aa150c3ff10560f2206bc5450dc212ac57f82210eba1ac431980d709f21d7c15083d18f5615ca150c46502d61c5c1b184f90ebe0ad4597873e81af2bfc35882210eba11942a286e10956084c37a84c1043e19dc0fd82870e9202341a785950e7e035c1508717124a17a428980ab005a1a52150c1fb06e20bcc15084d5071209543f442a18bee17cc28985fb015612e4011842f0541035e260874908ca0d3c2ca873f050e12ac050819f0e5a18c402b80d70e2e0dc45a2838909aa17cc2fd84b9085e1e2206bc05908ca130421e89250bba177c2b387f90bde13541c980d703e20f44209484793c605ec0ba802902b2211a4b3c15912cd2d5e1cf80928faf13e43af454596ae15140f087d696af15145aa875f047e04bc53d4b5584421e6a590c4fb0ebd2bfe59081bc95fb1d743e2c20b0d611ef63e283d504e211c43ba479b89f21d7220ec7bd0f350ca6195832901121072292c4a7086e09f42924989931206ea2dcc1610b7128f6099813f0eed23c603e88f08a6714cc4c34441888214ce23285329307251c3c1495985fe0bf44ff825b01e502460e881cd01ea02423c4c2f300620a821d4cb35035d06e61b8877515fa11c415d8a2900ae0dc41d784dd05e61dd40fd845b07f2209c1eb83170eb61ad413081b90dca161c3678149032e0ea40da41b986e21dd41d782f307f20f5c35a83d50e9a209c3ad863b08b613743c480790372001432e8167069e1a64552875e8f130dc41d7831704c21dd417983f907ae1ad4413875b00ae13740fd845b0d9e052434c843f036e1e2452b416582da05923dec3db13cd1ea604682f70bba21ec19685210bd2144c3c881d10bea05640b0815d01ee21941408029147a15ea2ccc4ab087e1ea4465458f887e12e2176c58f05da0fba273c19f137a1662034c06912b10d263de8348887710ec57f424589ce0f120fac245008e13cc08181f49193012c089401382c20abc41481d1032a004a30ac98314b11496046887b119216fc30a832e87ef04f40cb816107ee14925a9c21f00f603b25a8c63f03f60884320864303322d3e09e8880969b06640a481fd035d0d26033834896970d8425c492586c624925a4c54911152d1e1b283168afb0ac415c847c879f0d0c17b8b47079e16243bb857d011e0a041964b4786860bdc4d68329011e1072220c44113ed151e21e835186c6220216ac07d04ca0d4421e84b90b6a177c3fc82d50a8d2d161b8831a9687151421885b096831a9c25c490f8952243a53dc1e103ad03fe1a584a701fe29ea59fc403050e25ea59ec4050d912a26032878294bb052454443d18306060412d437d865a0cbc1be83d0829b053452e4b3b8676189a59cc3b5074a168a4b1c47112c52cde1f083348a1710f425c85df0efa1fe428540ff81fe12e2535c06714d52ac625c85dd153b1e4c54e4395872a2ac259ac19703321b42585c59f1615217e238885e9487115415d48c9896a290a416c4db08e60aea1c3c3d7070d142e21e8265119220b41894451884e114428543e387c613ca2b9c2f307b615ca121c24303ad2cce26084a385ee128a598c46513ad) (q (ReplayFast.packedGroup 6 0x1f9c0cf80ed01ce12ac0e286170022096441280b301ae176c30381e9132610e454a87a9097106b607684dc830f03b40c384dd0c6d061e30580ed0242039c02b83ed01a6074c25586170c3a004400184f90b5a245411d862704b2209406b860702c210e41fb860f016a2a5448e8a93129e14dc45d8187144e128c1ce838f089a068c51e40ed842a07ec09080e700ae0fb406981d30956008400187e7033e088c31b84f90b5a087c30787830a9e155c3b787910a62177c07685db010226f415a81ad0c4e253c115808d0ad903b60e9812101ce015c00185d9154620e431386190f76228c0ef40e781da0ae415980450076039a076c0ed008a169c31b822309be27ac07245a7800603b43f3860b03a6011427c82050b5a16ac2d1803b07ae03941fd821f067a183c1c385a68b57000c3f3820503a6011415882f101a21004074833d043e183c2d5862f1132181a2d5c1d30806169e06b860705c704f421c8a5481db000c0c3821501da00ec16985a705c618ec27c86368b4f085448e456d8c3a004405488c90155151e1c78b28816f015c022801b003a01bc03287eb0bfe0dcc05b44a383a6000c0f385db127a181a20ec23b0dfd106e00d801d06da02da108c50304210d06010801b05e60a7212bc021003a0bdc59d40b5823a006c001801d0c1e1fdc0f380b48323023425585f503a206440b08864842315b410841df8c66100c31741db8756168a0eac3b90b45074e00186130682000c0e984fb0bd9074e309841d0c26007c00e81df0836075412b84a503a6181c00185d706b6183c03581990f7e18bc21f8145103212e20eac41b03a6184c00181db0bda13ec2d68257047e20f4430860f03aa170c06b807d03ca181c2ed894b08722b9a0edc613003e00740ed82570c1e01f420d81d30c26000c0f286070bb6182c44a876f0bbe0ebc26e882704a618bc3f489250c31107600183408837184c001863709f20d062d6823f1261095e30981e114ed077e2ff81e503b5074e3098045003e0074476823703bd06b63c885f50c4e169c49640f181d22a545998a9281af1ac406b86cb01e21cfc0d6875d01c6035c36581ad0eba082c0e980f10e7e01bc33b863309f21d7c40886f5033219620d6c0d70d96074c078873f00de19dc20d81ad0ea103c62d5875d0fae03c20e9c54704ae1d2407883410e7d03c63ab80f108361d441d781d306e6251439940f183a6106c3a8837301ae1b2c0a481230eba119427c875f01e2281450382bb090e204c370878b119d095e2a3841b0ea2074c091836d04ae1cfc20e81d308361d441b68123075e10045a382c71072298a12bc1d308361d441b680d70d96151c3ab814902461e243ae825707f60ffc1db82f30cee05ac38b8209125e03c41ab84a284af106c3a8863304ad151e2fd87490d2a1cfc3c485470eb91e6e1ab88748f13106c3a881d30246035c36584f901c62a8c3af469583a6106c3a8836d02461f5c20ec75d09f21d7c20e893e8bf70d0439f87d70eba16ae0e9841b0ea20dcc091863309f21d7c5028a07057620ac2d544a394aa1b821a0c0d70d960d0438b8695027a106c3a884a3112a06dc37a820b041217ec3ae83b70ced128e0e9841b0ea2155c2888093071225121a0c3410516035c365807d0d2a1ee409e8875117617a41c487c1094606da32cc41b0ea2074c09180d70d9620e434a87170f7204f41ab8880883f079420f41f588ca1e2c46987b083a707d439f81d30ebe1ef43cd425787ba011a0e9c1d3049a106c3a886330cb21eac12b465988361d440fa873f0c660eb41d082bb0b57220c560425788361d4431987b683eb074c06b86cb08361d4431981f50eba038c27c875f049a095c3db41f58f42196406b86cb0b561f140fa87888f8b16ac3d0865906b6035c365806b0eae1ac40a4887d03f6137c34a845b087e2b1a2d5c41b0ea219643d080d70d960edc33b88d90dea0ecc1d185ab05751e8606b86cb0cb20d6c03e876f0bbe12e42a380f10ead151e20d87bf0ea1074e06b86cb0cb2106c3a8807d0d2a151c39f835b03a612e421f87570f421efc3ae47a18d2a035c36586590a8e1cfc1ad807d03a612e43dc841b0ea21ac409e82f300d618cc07184f904161d7c43e83d10aae1d242888b570cee048444183fc83a719642a3873f06b6035c365806b0bd2177c3e081d30eba201c3e2867683a717a43e085df0cb2151c39f835b01ae1b2c03586950f42074c1618a2110f91c9e21f84b90bd2177c3e082c3158e21f41c48726900f08341cf88068a8f151c3de875d08361d4441888410f7217dc1398287163a2d1a420c0d70d96196420d875100fa18cc25c84f9069e0d8c3af874907a21c5a418c5e90f82035c36587bd15fa1a5432c87c50cee01940db813d0d611f1634a80d70d9618cc08a86f5112a1ac22a3c0d70d961ef457e875d0d2a1964319875703a610fc3e285e90f8206dc2a380650dea045433b47c581ae1b2c32c841b0ea201f4319892509721c5c27c834f0ebe0f443a447bd8d2a035c365865908361d4403e83af0f8a1dbc2ef87d70eae10fc49284b90e2e0d3c3a487bd168d1f5e20d8b130ea11f1620d8751075e258435880d70d96196420d8751027a22540db86f500ca2c0433b47a183ea19641ad80d70d9601ac2f485590f820e243c4c9a70be61bd20fac41b0ea207ec0fa89608e5b) (ReplayFast.packedGroup 6 0x15ae2aa850f111513b632a848b12a61d3c276873a8a6f20540d986dd03321c8c37844ed8bbe1fe425184e70ce6255422c44e78bd21f0403782890d59135e03e8713122e099440284b90b6a116c2ef806f0efa1fe433983c10446218a245c9ed0e76128c23a88170de2122c0cc81af0ede177c26b87cf0446153c3c887550872228c4408713067a1d9426c8a7303be0bbc1e1838110b2289436e44d7803e112447a44a3827a1ab2248c40909e5123610b87ce891707f4356448980ae01bc3398223113e0eac4164485811a2142237c23b042e1bfa07cc25901f2011a08ac1e70f95000e00181148897000c2c343e580060f921e8c00307a1111e00187d8850f000c143444580061cda123c003048d110600188c0885b000c44e41d580060752211c0031099108600188368837000c2f1440b8006202a204c0031055100e00188108793000c4804239800608e21c7c0030f1d011e0018046870f0d2c4504351828220121a0c35b09710a26104828885a707f427342c983fa066409e82b588860d42064c0c90cc900160018004853b234426a40d7905e035a143c86901ad0a1653780d682cf059c06b425788462222115c91301ad089648f80d682d305a406b412d884604b2102c84b01ad077e211848c83b7209406b41d590d6035a0e9c9ef01ad06b621187b8830f208406b416b850a035a078c48b01ad03b624280d681d7102c06b40e78846112a068c44701ad033e24480d68167102406b404588460a1a010c42302d5007e22280d6803708cc4484011847613c2001c01f01ae011400880b3019e006c31b84fd0c56000c27c85ad03a612ac305860708720fdc30780b70fce067c2608021090e03442d183a10702175c2c58257068621dc25c40d1803618dc0108491091e181c305801f01ae074c0b087dd0c5e10e405984fd0c5612ac00183ad0596175c1a084210c3204c405ac357144d008600d8637003e035c303860b03a605843ee862f004202d445240b78426200a05ac01b0c6e13f4315800309f2219c2d64021803618dc303860b003e035c0e981610fba18bc05984fd0c56000c1d682c90bae11dc30c88a30bba1e443c980eb01da189a00fc0b30712006c31b800309f216b400885c30042007c2018489104a18bc216823b088e1f9c30386190982081c220860a8167000c3f980b5003618dc05984030c5e119405b8606816b006c31b84fd0c56000c27c85ad01a2251409186191546039a059c0d7016a000c00885c3003618dc27e862b03a612ac01080b3097217742ef87910f261df430380eb0c4e03b430c89450bee176c53585d681db16e40e940eb81ae006c31b84fd0c56000c27c85ad03a6245442287e70452277a05ac4390c0d02ce00d8637000613e42d681d3095618bc059846509721dcc05a40e78696189a068c01b0c6e13f4315800309f216b4010833d109e253a05bc01b0c6e13f4315800309f216b40e984ab038a00842018a4510ba111c31780b30c4e18640a0834b117a21d205acaf50c0d020e0cb87ad02922aba00dc01b0169007623884d88037006c23885090006007431583af0bae0e2400885c303a612ac3078083016e034440786270836176c1ad84b90ab208243f940d1803a039c315401d80360ae40e98021000600741f684fb0b5a11c424384db0a12182c0fd860f080a29e431780b3066e052419e8a548037000c05a80eb0bae0e2400d85a307460e042f684fb06a616b42c580ed08b6135c23a862f01a203c4059c003085e02ca078c0030022170c0e984ab097222ec2ef805700ce1fe42ff81e71311034600180110b86183c068880e81db000c05a80eb0bae0e041d185ed04ae0d4c00883890b86074c284860f032e01bc3c288e68037000c05a80eb0bae0b2416583b30bda0d4c00d80030022170c0e984ab097217a43e0859f03a607ec110868b0c1d006e010801b085e0a7447e40eb874e0752073c0d10f7e18ba068c43f0c0d02d630381d30f2e183c0cb88270c5e182c00180110b8608243d685550f0e052421f88488023074c2558003002217b427e8637107a088c2eb835301a2039c06b80ed0bfe02d425c85df0ff22504075882709be182c317845b0292250a076c0d1000600442f684fd0c6e20f42eb83530446074c25584b90bd21f04076894101d503b6001883d0bae074c41382250c1618bc307806b02922052075c3ab077e168a073c40909ba167c0ed40d1800600442f684fd0c6e088c27d85ad085e1f3c059cb4309121782008c1d30956000c0088b39076e0ec431b85d709f2038c2d680b50812121c2ed80d70fbe0d6c31380b30c320bcc06884b9085e2d0c072c46f092d034600883b516720edc31b800309f216b41d885d701c6183c05a85db0076121c3ef8627043e04841c481d3008a17742ef887b0efa14842e983cb01ca08ec56040b386b61494529401181da048402281870166034400880eb056600ea059c1ad0c6e000c27c85ad0c16061c3f38205098203b409082b107ae0e1c01d83fb07fa26ac06b80eb067a186405f8437016608a41e440b383a6067c25581ef157615aa008c1ad0c6e000c27c85ad0c16061c3f3820503a6067c0768121008a168c06882f1136603ac4e0840105a6189c19e8011045213b424b842f0c0e03c45a7860e80230484200833d035a18dc00184f90b5a270431381d3030e))) (q (ReplayFast.packedGroup 6 0x17de344828703721afc11085f70a121f3c352845b154a1ca22f0c437096115b61d183f50ada0faa258c4b10bba0e1a258c4b10bc1184e1ed86248c1f0ebc3cb458d8b1a1afa305c4dd0b3e181e1d182ba8bff0f6c27745fb875e13722fbc36106a6193408a871c8a4b285c00240fd87f2100407e804689470ddc091840088ef0e8c2ed82ba802712cc00941f5827a07d21a6c34d0a4910962588424886704e44b34309828a0c220fcc23b03f10ffe1b884a2870f12c41c340ff886603fa07dc0fb14650bbe177847687db0ebc47143c387da0f0a17ac3ed05e90fa61f683e8825b0ffc09643fd87fa04b21fdc3fb02590fe61fc812c880310040964119823204b208dc11b02590f561ea812c874b0e9409643a3874604b21d0c3a10259048e091812c86cb0d94096436d86da04b21b5c36b02590dde1bb812c85e70bcc09643f587ea04b21f9c3f302590f761ee812c87bf0f7c09643d987b204b21ebc3d702590f6e1ed812c85e30bc409643ad875a04b21dac3b502590ece1d9812c87630ec4096411f823e04b21dbc3b702590fc61f8812c86e70dcc09643af875e04b2090c12102590dc61b8812c8bb703b4438458d837203ae075858c8a73110c1b1802d052614e425c454b8f46261441444258bb6152c1c341b9837217b4352838f0e5210c403e84250b821fe42e387c102922d342fb894283730e3c394843100fa10942e087f903721cc438286a4837301f41c78729086210943c985dd09721cd41e8871d0b821fe40dc812d068e0f9439041b98eea06e422d870b14ba1a921e8c35311460d0c096870b07a21c822fbc5a30dd117b627c87308bc70d8c45045e18f2610922edc34b0c35109616c82dd0849174e2068004896f0e1c54385dc851b221c1468970853b058421d4243873e0a72021c9c702f200a402141f988061bfa0d9c1e1038104b609681b316621ab2096c005080e07e43a7812d000a1ab43488aa501d505ce19884f50042033a096c12d07ca2522096c5ed120e174c0d986ad08ca103c09686c7048601e439d80750ce60e7c02b81f902e61b743488953028222ec28687450aba05a43ca84b71319174e0d986ad08ca04b4363824300f21cec0b986dd09561c4c1a886908b57067c436424383f210240fc81db0d5a1a44121874f028206cc2328173116a1b7225bc229047622440cf86f0848704b436381e70485091e4f984b8848723cc0e041f98ba606ca0b9c173012a011a0b9c1b3025a1b1c0f1881b0ba504b60d985d3096e05cc2d586dd0f3e16ac36e817303661ab410581e5047e1a4409686f1033207e442989d683f32cc40d9412d848613cc09681f882e716ac36e8173129206cc27c82470ea905ce32a81b300fa1ab434884f90eaa176c3b785df02e5176e09e81b3041622540db86f100ca100c33945ab8d221ab42d582290bc2176c3a745e18d5a27b40d983f788720fda2edc1b309f21d540ed85d98416119404145d389f21d522d5c5ab032e06cc356820b0d2204f4482889113da1d3c4a987ae8b5706cc356820b032e15743b787b10d21169e04a8a6c8adb042412c41d3844225020d9c75303661b1c11085ab11ae1d4c2d381b30d8e088435681d30dba13b6210844500fd074e34884ab0ea613b40e9843902c215b425c85dd0bbe1e443fc83270de2205c22d847515ea1d3a0e9c4ed0d2219cc2d583890b4e1cec3a981b30d8e0884547874f12a6174c14581d30e8a22ec02b8067157e19522e9c4ab0e26245c25c89770bbd074e1918691095619cc1c4873b0c521c04392871313da074c3a78953067a0dbc0a084b90caa17742f485df00ce1e442a4877d061e24ec423456d8d22169c39d890d0ba61d3c0d986c70ea608843e3895a83a7074c06888a70ad913b634887530b4e06cc36382210eaa16ac26d87cf0b3e116c3a78aa909da2a943ca876508fe1c322e9c75303661b1c11081e7162916ae0d986c70f2e1d4a2d3c75303661b1c1108b0c8b0f1fc425c44ed87860e0426bc0cf09dd12261b3818683671d4c0d9848909ae1a421f1c40907c6011a273cb2b082e0cf450d44d7874e1ab409e84dd09b2209c0fd821708b61d3c4a98b2b0de20cf444a83170aaa09843c38a5689470d5458f417382e612e2244c7530366128c2448354894723a455484d8821f02bc055810f1199122e19e8880891310342f64303816609c20d9c73b00fa1d4c181806b06b61a440d986dd0b321d3c2518475046e27cc1a041b3860606cc3a942378bd21f042ef872b058506ce348873b06b601ac03e84a3091217a42ef84e70f820b0c33981b30712088c0cc84df0de211e4554823715691226348873b02e60d02181c3030d21112e1048a1c8607195439d807d0ea6128c18183e50eca112c3a78953097207542f485491116139c36e8673044620fa225c745104e27b42448389087222ea181c6550e7601f4245874f12a613b425c833d0eca0c0c32a8223023a14dc36e84a309ae1d54356858708961bc22d1c45b102d161e2d188948a6f079420d8258860701f432a848b12a613b425c87650e760d0c19e84a30e9e135c14587550ce601bc29b854f0aaa1e1c2c386f10b461b7404c833703a61fb418188f08b47153c3c888510ad6162e04281868b0f1954251807d0916254c27684b90eca1cec339806f0a6e15543c3874f12aa205a2b6c85b0785) (q (ReplayFast.packedGroup 6 0x4614583c70e7201fc36c80110d19026e3a08221051d01fe0f083c70e72026c03f87428137206c04d8046878f0a2c1a583c70dba1d0c0f0881b047e021453d8155121e17142c187cd10ad1b8623c83b309b11b761e3807f8dba028427d84f90e82088420d807e8dbb194407582210da90f1e39e86d90d1a03fe0b080fe8187030c062861a80ff078412c812100fd0b2e16583c68cab0e8c26e461f88f22a02147c4db09ba167c238861e8023058421c84a70e1e0084008873d051e21d42f4854902ea0504354428f8e1e0cf41ae859d0ca219541998097008d00460108439094e00442ee828f151e1d0427c874309721c3c19e835d0baf0f6c198428f8022153c36186dd0d5100463c9879102c210e4253828f03a21ecc157819f08fe1bb400884e50e850a3e3c8870f051e1b0c042870f02c21b842f485490bae10ec32845d78bae1bb451283e50e85175e10981e7142e175a370c0210e1e10e425384b9067a0d7432a8332851f1e4c0b08439094e1aa409e86dd0aaa1dbc28785df110e12e414784288dbb04f40cb81af112a233c10486ed0e822ba433746d589f21d0228ec7410a3a0834201866e8d970f7c27946a58f260f7c27a847f0eda033a339c3db09e5193620385d687db0fb426e461f874626d20fac9d903e914b647b804683eb10b432e875b087e07d429684b883eb098c216865d03ea1d0c1a1874d050b079420d88ae83eb1d6c21f8285067a098c27e842d0cba048c07582f303f610041c4861f0d9e07d435a461f82460bcc20083a10c9a07943398079064602e404a83ea850b098c216865d0e360d2c1ab874d0e8602643bd802103ca0a142d6426389fa10b432e86e5116e187c315833d071e1d6c352871b0042228c1c387430e9a2724367893904c51a9632e8123067a0bcc200812d07021a943a183b10cf61afc19183eb020e0c9436786c780f2079c05c432582c2065c0a2820d10a606bc265854f0f220f1419281d08d7f0cf433946a582460cf409683430caa1d32299c4c10a65187e45b84fd085a197430f871b10ea27b438d812306ae1d0c19e86a50d631004356c2f114111a961d683a10cef02cc545461f916e13f4216865d09920bcc1bb8123080204b41c480470d6a0f743a689ed0eb610fc25c83430e860a94367838303e914b6254874d00fa1b3c45b81e30c3d10b633b84f90a5a01f425488b70d9e1d340f0842c8d2b087c090842084f30bcc068836b02d60f44205840110b609e2348c71f080a1a261d683a1151519de1a78361067a028427c87c30ce71d3432cc64d0cab0f74023464d85e618ee1e8812c8c6f13e43a146338f861d3406bc16b13f2034406b462b8872095c25c450d88ea143426d82210d9d143610287430c56143433d8ae90fa20ef435a86f903f6209c09e81990eb618be21f88808c57028419e83610f860d3c17983af0e9a18a626c83f908e20f541ff450d80fa14343b785df0a5b237425c450d80ca0a2435a42058d6a0d6c31486cf04421e5c26d859f0712116c23a84710eb62a2c0a0843f154a0e041d583a30cf6044445c80670e3622ec3a68205010a02a4286852c8c532374035813d00fa0d6c25c85df046e1fe422d847512ba1d6a0a9c3b10635039607680e4800b054c002457984de15e42c4404387ae0aea01ec03d0085043e01e810e8c4f00f44ac43cf807a0f3a312c03d1479187601e8a408c3700f43bb4053807a014a00ac03d0029096e01e825a8a0b00f42824619807a27fa309c03d13e9044e01e81128bef00f44e14231807a08c22f6c03d0fa5175601e89dc855b00f41564585807a1612080c03d0201168601e895e8b1300f42c4458d807a25a229cc06b10320d0229bc2f108010b7609183fa85b7055453d42d98442268a121c4a5111a28920dcc66500de1b62075c4450a6d01061038242802700f42f485130bba1e4c3c8808d01de004c055403f8956175201ec5f70e6213f407581b90d7e129c01e871d0bee0b6c16e82d9007e1c841a18a2b0b4214ec2f687350d1210e4020842b0daa05544dd43d18236011a01fc5f70e6200fc2fb87310a72102430c404181d6129c01e871d05ba0b6421c8161008210ac39a87930bba0f4425c4539808213cc39a44b187be13d2205c16b06d60a6216fc2f305310aa6155812c807b00f42fb84fd0e6100f62c689e50e5200f421f868881af0bcc1b883d502d602cc16f403d81ae17dc398803d007f0f6c30c403d81ae00f4154837306e21934385803f0d110aa6154872085af048c05c42ab87be011a154c0d7007a0a94326834f0552177425c42a9869e17dc16d82d910f60cbc2f68085011a1cd44dc86d4854b01e40f3812301720a4e0838046808317dc2f6403f85b20b5c29c403d85560aa41528041007e00f425284a90c261cd206bc38f0e52035c14982ab05520a94020803f007a102c38584b100420cc431244b1886212c2205c5f70bda1cd414985e105e60fe409683a10576121c20584f481af0a4c2f0861b05e6035c1fc461b8526178450482930bc217dc39883a10576279c30cc4f90e69178617883ad07f10a4e16c82d7067a0d941b983710e42193438585e10e5210f430c85e70a7a0a4c01686888c3312a449245e18bc227b206bc3a101ad185e1ed89e6803b00741ff46078766181a305c3b309bd17de2fb828703721afc11089410c15) (ReplayFast.packedGroup 6 0x17a43e08407006204bc0f0869b03ca19040fc869f134e1f3c53a4421847e04bc0f0869b00fa0794320867d00620d0421c81da880f0944097435f8886268218ac4fb0d6904be20d812e85b70f4412c425580620d6c39841f783ee011a0b3c4070d5d00c633e84210d520d7c34d81e1008e24d435584a905b60b640d989a30d6601e412a86410fe600c41a781670872011425c84fd0bd215243c5815508761a8c1b882f303260c5414d478b86be1a6c16d82d90d6626ec49042db88420d7c34d81e1008e24d435584a90cfa04c40ec80950c82273c1a786af087e0b6c513442186be108434d4789887a10dc2e84421847e1ad427d84f907a21acc11084208ef323643bc478587a2064a3bcc83d0cc11d7627c86b286bf1aa43bc86b30eba1ad41af87630f0a190427d83af0246064a3c2c67d0d521d7435a87790d660d7c35788c7087e13ec1d7837105e617ec26c83f903f6116c4b18b2b0be70f541a786aa86bf01f4351867d0be60794320836310ea17a43e08513107a1984032835f16461bc22f9c6a30cfa01f402387850c820d8c43a85e90f8213ec2f94785822e169c27d837282d70d9c0b5477b82420ec40c947798eba24822f9c3af107a13742f9866103f61a7c46c81990c8206c43bbc3731461114e10b8452863f01f418f831700ae0cf445f475d8d521d74359877714ce2a4427e823f00fa204c23f81db0ce60f441d681930d5612dc35147778d5208fc27983d70eba1dd627e86b28ebb08fc0ed847b102607ec10b84870d3e1d740cc86af0ed628dc3b9c45b10a619f23b5c96315221d961dc84d88ec7209c1dc83a715711d7e1b283168ebb11d44cf8a3715211d5e1d787508eab0bcc1fc475382561fca3a8c37106351d161798371167d04be0eb812f0fe51cc61a18641050a1aaa1f4c3b9074e1d8a0b5c16b030e0cc408383e88d83067c34f454582c21c7a23dc4dd0a8a136a239c47308f5193611184dd0b3e136c1d586c08bdb103c463888a85af0dcc16b45cf86ca0cda2e1c3650661148e3b08a4f03e913863f682610c99120627c86cc8183031406085ec847b120437941dd847a0772261c12306e602f2249c4f90e311206249866684eb0f5413a43cf875e13821bfc3650bad0b861b983b114190b3e4d484da857f1e4448442b7827a110c44042b186d6061a0c9c37105e61002001c4fb03f6000c1d8819309ba29d2124c2b105e20ff408483ea83d313e432d4193876204845a982cf07622aaa001c1c509f607ec0018a1909f21bda001c0030762048402380c701d201ec03b81e8820b0f441fe40b9887e27da038c0710cc61d3c27d84e3038a08840f3812304b2197c06685dd0bd2177c43d85490efa1fe405c805700f2170c3378a1706860bdc0de86610cea0dfc098843f111628040c940b9856e0924082849b06ee02e20c9c0710cc6180433484ab00ae1ff42e18125142e19d452c826d079d01c632f80cd0bba1e4417085f102b2242415f8679032601c406685e90f821d12038c2f7068603342ef877d0bba21ec300866909f612ac1c483b30746024c186866d00e211344f6867504ca09ac1e742e1857e19e406685e90f8208bc333873105c203342f487c10e621372170c4fb07660e8c4a0866c857f064c17b80cd0bbe065c25585228327064c27d866f0ea227b406682458bba07363c98a64832703342ee87930f22177c0cb84ab032610e40b082e11121064e06685df0ff21df42f485490f82177443d81970c0219a427d84ab13da19d4301843f1196064c3a8866f06860bdc41980610986073424082bf15f107363c88159048a0732240c4ab079e140c40285cf09011d4606685e90f8219d43d181fb0bf61d3e27c86788e930bcc24b47458be6198444a8666811f0bfc047832a8a4712ec291473f842e137440b88fb10bd1cee4d784da8e6f085c3e788c68903113c24041c78942071c19542e183a20b844b94735842e194458b88168e6307ec1098663120a1982395c3730635146e0a484650a350e0e2648382821f056408785a100b202b40868504810f27f44c581cd010e0564280472984d6186a392c14712c91c7e03e88e088b31c7c23884588e430bcc08f8377080118be1a9862e8e3f20ec1d588ac8e3b0dc434484008e2f113c25b471384fa2444039470d86ca0c6a385c3b10cf5054e03d81528e0b0e243cb46ff88ce117c37f47018efa1fe4186831305f20bec03683c10dff04e430d46f58eb6209c1d983a30ed51bc61d784d889cf136422d84e68a3b116c28e87410f0a1ba228ec09b0d861d0c264851d0dd3026c36186d90e86152c4c78b108d97052452a44b7886e12da326c2f3053518de3bc80aa8b8b0dac2e2461f8d96011a2c1c04704961b2a07dc1e10426108407d80468137193404d8637013600440678047048213d427e83de8963011c12584b083c7084c0fc409b8136078c3a080110442137426b84db0702187a0f1c4fb0e8501fe1d183b31369004603f865100221c3c0f1833d069e2b7c39c85c50e8613e42c146dd82360f7409645c585e60f6c31d458380fe078c56f809a83c71a3439e86a9154a116c23285090e8101fe0f1874309f601fa0f1c0470d1a160c36c81e303ed160e39e86a902c211143ee874103ce088422043c78bd2177c2a487f9141e05ea03fc09b00221c3c1bb82f3024604b402383df0c6d))))) (q (q (q (ReplayFast.packedGroup 6 0x263c213404180161e4406980310d3a001c35486a10c1201043bd86a30042018411485f10bf2049c04280510b9e01cc05fc34d0d5501860058793017e049c3398060817f21ec018869d09561a8430486730d560d3438940a380621a741b283730d560d34320404193da231a015c0310d3a001c35484ab09fa1dec351802b0bba21d433e402b881213f4018869d095619f407280a2800f1324018869d0956010402b80070d36065c035806f0c82198401584fd09f2038c08f86b5080603a404887210d3e02fc35184c10cfa21d407285dd0ace07bc11480a38d4a011a048ca75062100ae015867c80c3243c355402b83f601040158389060a0e741cb80070d3600c434e804100de1984035864100c2065c3508609014617a404887c1161e0402051c0310d3a12ac43a87210d450246018869d032e12ac43b402b83f6001c34d804100de198427c86b509fa085434f84c10056033c258402b8d4200c434e80070d3618242558197008201bc330806b0c8213f407187210d4622640308161087212e444085dd0bbe04d40a187910efa17bc56585c912121c7c29384d501ea2a14048871708d60b04186400780561abc00389ec805700c434e867d0352010402b84ab0d42182421f84b90bba177c2f7802b0262002c09b80a306160c1c135841101e6140c10881bb03ce19040338101078a053426a4101897a12fc2c440f380b6017c161864081470104015800b026200c434e84ab0cfa10fc25c85df0ff21df4350860901460c341ce839f0c3a198402d82e50c81028e17d80f2805700c434e84ab0cfa10fc25c85df0ff21064018869d095619f421f84b90bbe1fe420a840f13a209941358041001a19f421f80310d3a12ac25c85df0ff20f042ee845d0056028c02d805f02e6190433089d30976079c08e84410d69028e33e80310d3a056443d800709561a8430485070c36160425f8281078a072427c818d0d6a05a4355402b8cfa10fc018869d0956289a003c0310d3a19f402084ab0d4218240b08439097217742f485df0f2215243be87f90146001c01580f30202222a079c0f30c390406018869d0956010433e8161087212e42ee879101461a842f48549000e182401581370a0615c40988793105205e42ef85ef00ae0c1c20884f9020222440e883c501ea065426082348203127c4ce84d4800f001c00581768147068c571402b82f200c434e84ab0cfa10e425c85e70a7a177c2f7877d0bd215242ee87930f220584020860903c6054444881d101ea028c18682f704aa10a40ca81f9012214a42bf810104fe0bac01540a38582028c108c1fb04261354260869e8147015c0df80a303ce19020a8c1e3054e00c434e84ab0cfa10e425c85e90a9206a43508609034227f412a84ff0b9a14fc27c81510905078e018869d095619f421c84b90bd215242ee879102c2010402b8211060e078c0df81e70c82019c33080a303a2067c491869e814710e4018869d02c2015c05183ba84330f6c35a41e380621a74255821303c508460bc80310d3a12ac33e84390972177c3be85e90a9217743c881610082015c35089db061a128417b825503a207e4320809103ce149c0df858503f6113c52341f9887200c434e816100ae019c05189d3077505e6018869d095619f421c84b90bbe1fe43be85dd0352010402b86a10c120c2c182839f02f21abc10c81e38b561a7a0bcc39d0826278426681730c390536018869d0d4218240cf81a10421013e59786a280830534018869d095619f427e84f90d6a013c33080e50972177c3be85ef100e010434d81e30d3d0396217843f088610e435786a3019e0bcc17780e503f1013e27c86b509fa19f4069812108061a7c123869b152e11040f38641009e0e241da83a51522185c35588bb087202ca027c0310d3a12ac30483e30d46110c01688750bba17a42f387910a26152429e889b137a22a4089804f02f20a540b089ed13a10f8e17982ab0209091e27c86b508061a7c018869d0cfa12ac2cc879d0d5e1dbc2ef82468623100c34f42198d360864577414d829a11745794255895610e45584173834626620a6c4f909fa1ad40b9814d099a23420a6c6a10d6a05cc2a3812f0b12175412a8641029a1a7c188869b0246079c1098440862300c434e82258b3219f20a6c40f04aa190422d86a10c12089435189d107c60c4421e85b50d360bec0a6422580621a740cf84ab05e6089421884b90bba17141e282f70d550f8e20786a313a210f42da831302620e7c161c2e50cc105ce2cd87c10b22095432080310d3a12ac26584d10f06048c34d81e70882084c34f819f078a0bdc355836d07b61714204817284ab116c018869d09560f8c16185470efa177c1a084f909fa1ad43c486a305e6095411242c389f20b0c018869d09561a8435a867d0baa103c21f84b90bbe1df427e84cf01260c4c35585c513a10b0e018869d0956118c09786af0efa177c161834087c71174357844f00621a7425583e3097217743c9867d0eda27b21f1c6af058727b412ac4390cf907e61f18a90825f0e744cd4031880e07e435a84f90d6600c437584da806307e435a84f90d6600c409781e10d360794320806b00fa19f412a86af12161c9a0fcc031025e078434d81e50c8201ac33e8255084217a42ef87c103f21abc485843f158e06dc161845b09a608dc35941f98842) (q (ReplayFast.packedGroup 6 0x1a8c4e8843d0fc5021e3cb83ab077e074c548404f8d520d6c018869d044212ac05f86af09b6116c0278221017e1abc018869d0d520a2c07a8101044202fc35784db08b619f421f80310d3a12ac1a085df0ff226941ad89e30efa17a428985dd0f220a2c07a86a10c12021c114879707120b441db83a312762a4433085010456019c4d882310d69021e21f84ab010e073c0e585410aa2057409881650c6d0406042808d05621aaa07ac0a30cf902fe0bc84da814700c434e84ab08720d042ee879310f61e442ef835b0d4218244f18829043211fc0468521055e0f2c11484e909ea1ad2048c64100171d4c005405d86ee048c05e401d8442002c4e786af0cfa04c40f386a306ae110c4e887a70b69002e0f38800800706ec00e86a300161a6c018869d0c1e1acc02e80e50006190427c81010d6a177420480be80bb002c34d801d0d46183c359805d0006190449086a300621a7430b84090d56076c09a824680bb0174005869b0c1e1acc1f984f913ce1ad202ec0910c760074351800b0d36053c32083650d56183c35982470bba1e4427c86b501460172048c0310d3a002c34d801d029e1904351809106ca0fc4355808d01ea1774080424780621a742558387124a1742080c0310d3a12ac57889250d5d03d635583cb01e600c434e84ab0f2221ec3b4832f045209f407a86b309f2076c35a409180621a74005869b003a053c32086a309562bc435789250bba1e440808401075e1acc27c86b501221aac1a6805d80ba076a080c0310d3a053c32084ab0d5e1a8c49285dd07ea03d435984f902021ad43558409069a076a0a7c1e700f20dcc09182d7052604b200ec00b0d36053c0dd82f3003a190409182a5025900760dd80310d3a12ac00e86ab0e8a0d3c04686af0f0a0ebc1d683a10d6607e4548867d09f212e435a85dd090e1e4443d805d03b613d40e3c161055e0f2c0e3423393f61e4443d81c7838e074200ec1bb05e6053c04886b504660fe41ea801d0eb908ce0a781bb05e6024435a83af0eb9086e579811106c212ac0b785dd0bd21e443c985131406086621f84ab02c225c456e827f0af6140409b8a2683df280c2c641bb80161a6c0288774829f002c34d814f00a21aca0a7c4fd06e10176018869d045208ec36085f480a308843cb85090b3e0e9c0dd404187a20aac1fd400b84321ad4028800b00821abc018869d03aa017451b876b090e19f41198b1080bb086435a800b00821abc0ea80310d3a065c3b9405184321ad40ea800b0d6613f43bd866104321ad40f786ab00821abc018869d0cfa12ac192889880831d8c35984fd06e207bc1798b3e805710c40ea400b84321ad40ea80310d3a12ac35180f3086e12e42f487c10f06086c35982190d6a002c001802b12a21902005c2190d6a00c434e81970d4603cc21b8881095612e42f487c10f06002c2ee821b0d66091c02083ad07421984548805d089a185c24386ab00621a7425580f3086e12e42ef87f90bba1e4c3c886a10c12014427784f109fe0f2c114853f084a2424313814e848f1dd410dc6a301e6086435a80310d3a065c255883d0cc21e2425c85dd0bd21e443c987c10f0601943208003074e0ee454883e90042121c10d86ab06d20cdc3bf84f0843700c434e85b90cf9086627c86b30432086c583421d875e1e1210dc4310ec61aba10cc4f90d66086c10c84f90d66091c2f487c10439091e018869d095612e427d833d03260bcc378812307f2258c2f98640843b13e435980310d3a1e0c02b84fb0ead086627c86b30432086e27d83ae84331a8c27c80f50d6508462178437008a1a8c139837105bd07e621f867c83df0d9c179809187b6185c2f0809107f1078e1a18006817f19cc05f81da83930d4c00341bb88aa2a420bcc65508e50036137800d001202ba0b9c82702cf0e8c1d98ab882a710c452587ec829b1a6c0a686a906e2054a0a6c69b000e0d6c3208075029905460b3807702a20c6a0b4c83d0d6613f43bd416786ea1a8c0018151877a1dd41d8414d81a61a6c54b8abe828701d434d87f300ee015c33e8167022700c434e86a9081e16641a9834306ae0c2435582790d45043e2f48513015a02ac2ee8791033e26f444d81d10226018c08740f580621a74001864109562bc435789250bd21f040a1869f01ea13720a1caf102861e5c34d414380621a74001864109561abc49285e90f821de209ac34d0bb903d60fd821b15120872001c00301ea049e0fd847a81eb03d434d8797000503d600180f300621a7425588270d5e10f425c85e90bbe1f043fc878300ae136422d863112c5000e35984fd00621a7425580f50d5e049c079843d0972000c2f487c10eee1e0a001c6b300621a7410680610cc2000c35a41278d36049c35940f58d6603d434d8127945a13f41b940f58d6603d4355812709fa1caa093c0310d3a015c03b8661041a1e0c3b785df070e27b207acaf106d20a2c504828b01e61abc21e80f50d660da427e82f1020313f427c821907f103d61b480310d3a12ac1be83171412015c03c82cd0d3612e42f487c112ea1e0a079c28b067a03d407986b3104e1cca07ac35d075e1acc079c92100e61aa41a586ab06c619041ae833d05160f6c198802107b617fc078812307f603961d6809187422a42039c357000d018626481a9041a0244330405180621a7425581270be2) (ReplayFast.packedGroup 6 0x194225406188be119c2c240518d2e1a3c31f865f0df61a32027c46708be1df421e8265139a1c02025c4390485012610184c514c22c94061404185f20e44186403984ca0d5c189859b0b2e14d43c3819d1532052c09c84670316030c06f403180fa1e6a00ec2230fa20072015caa50cfd00761118a82802720f4001868d01361b0c1118ae9051e1bb41ae81fd0017066415b40078716186a001c02b0c82001c009800b02a21aa400e869b0d460d5c00181fb00621a74255864d0d5e274421e84b90bbe1df401c845b09be0e241db88b10356284201cc357087a2bdc25c402b800e1a8c1b180130016000c0fd80310d3a12ac32687d10d5e1aa4043869b00d6142a009c6b30006004c03089208027002c00386a300e61aa40a8864101e6000c0fd80310d3a12ac34d867d10ea17a42a487b502622bb2005c661000e1a8c00181fb00161aa403986b300261a6c00e864100ce00ac027401380161aa433080070d4601cc359800300de07ec009802b81ea0b3a009c0070d4601cc359835700621a7425581730a161aba005c66100160274359400b8cfa000c106869b03f613dc32080070d4603cc018869d095621d42f4851309fa002c4d8857300ae021404686ab06ca0cd418e82750fb5002e35080310d3a000c0fd80070d4603cc106869b09ee190427e84ab10ea17a42a48513005a002c0558085011a1aac1b2833507b62482005c02d03f6015c03180d9038602b409885a106bd001e00586b309fa004c3548007005607e4357821113d900ae00586b30056248400986a906e20102015c00b0d66028c34f80130d52001c355800303f600c434e84ab01ca0ec4330820d0d3613dc320834f011a00ac25c86b50bba08ec116879110f608ac0e3867c8057002c3ae401380161acc00381e30d55002e00386ab00161a6c00986a9005613ec01c8049007200ac27d817300261aa4005869b05e6012c2518640809700c434e84ab032e231c29c4039805613ec0b981f90d5d00ae00181fb0d6a00e4025802b017e1aba025c039000e1aac00986a900161a6c058804987120edc407866080731ad4009800b0d36000c0fd84db09ba167c01c83ab12c500e60018661078607fc1c087ff0d3d004e005869b000607ec2fd84fb0d6a136c41e84dd0b3e19841d381ff15221cb434f400b800e1aac00581e70c820144018869d0d52013c17b808706921982005c00303f606fc0248057000e1aac14580310d3a1a84304867d0016190401c808d069e12ac21f84b90bba17a400980ef0f22144c14080a9015615ec025802513fa0642024c057000e1aac018869d0d420124357867d087e02dc32080790d521c1445d40b789560d3c04684b90bba17a4077879110f6144c19680a90156128417f804b004a14140e84049881e00e64d48508800f00e419e83670d52001c35980490d36021c01c836b062a00e41b386a9067a001c359800303f610242c9404980720dac00181fb009219840ff869f09f6107435a404980720d9c354836f0c820dac19e80070d66000c0fd8a49000e1acc32686af00621a740cb84ab0d421824024838907562a4422680b7086202ca05bcad500d60d0429c85df02761df4594893b072a186a024c00701621aca01cc0490d6600e449040a38006081c100814d0cc100e601c86a900921acc0e485c4809319f401c86a90092198405b8641017a019c1ad80310d3a0a2c255843f0b32028c1a0869b0bd2013c28981110b1602a205ec00303f60b3a05bc0490cc2000c05b869f03fe002c34d40b7816e01243308039000607ec3e786af0cfa02f434d81e7088d02f6354806f022502de05b8049007208a400181fb00621a7426d859f0b262a4435a822f08ae1a7a05bc229009200e400181fb01620e8c2c98314816325840014049800607ec55980490c8200c434e864d0d5e00e4043869b0d5201ac1ad822480930124018869d010e1a6c32686af000607ec33e84db08b62c140c34049800607ec02480b1113e2b92024c11d000607ec4628259017a08a40a1403982d2198400180390d3e081c0ff86b300a21a6a01cc66100921a6c01c80b70d6a1d7404ec1270005012600181fb041a11ec359403980721fcc00181fb047207cc0c280e50f0900e6018800303f613dc04e81870c821984191828b0d3a1a84304821b0cf9000e024875d00061aa401c835306ae1a8c1a186ab067a1962048c6dd008d00e6018869d00721a6c04886af0092209c27d8166809300c434e80390d36065c00186a909561ad402486ab06860bdc00386b302021984037868b11ce1dbc1c485df097200ac41386ae8203000c35480490d560d0c00386b300721a6c018869d0c9a1abc048c8990cf9012635a80490d660244351867d00061aa41ab80310d3a00e434d84ab10ea22642f486af0f82193434586608123012435985c50cfa00c434e80390d36000c35484ab06a62264357864d0cc20e640378559097210e40ea404980721a6c00186a901c6001c0e4833d06b60f6c16e86408073000c35480390d6601cc00381c90d460d0c35580490b8a1ad2024c75d007314244d480030d5200c434e8091009e021c330806701ea0a2c25586a10c12116c0fc83990222019c1ad83410fc617a42ef826b04da144c29a877d0ff202bc070893b009200e428c84150a2e140c09b802e81eb103c018869d0956))) (q (ReplayFast.packedGroup 6 0x130c38c813100460d2c0df817680e30d0c17b820109721c642ef837705e6050c224877d07120ce2008c00902c212ac04e80c300e2004419381650872080437382170e6e17ec3878343144d00460cb8161087212ac2ae85610ede14ec41480bf0402004438a40bf80221d1a038c00905e602941bb84e300e2048c0a1812d075e0edc1d183eb0e7219c4084810300de193c3778a2503fe260a038c00905e602941bb84e3087212ac0918143025a0e241d783b707460f2c1f580710212040c407864f0dda289411784c5017d030e04e84e3001205840e7882904aa171c2b28327022a1b1435c83430186006208ac1150012029408c80190686059208ac0a502c210e425581d3022a05960b288170ddd04561a181150031073e00480a502c210e425581f9039d074e36282010d79073e27187470d92080438a837705e61f94200812d0442079c2b6411985e60ddc1d7807903260fe4514811907d502760e7874d0012027437881d30de9027622d8475013a1d6a0f9c4750de1073e0e781f3000611d422d8009014a058421c84ab04021e5438a885f06ee0e8c1eb875483e7002437881d303f207ca100c27d14a20e1a0fcc009038d07ce00486f1087212ac39e83431561074e0e2882904aa17041a187f9003214744c041cf82ca136c0048165039e071c3a341cf83f6152c28486c482cb116c23a809d0e8d0026052825506a60d1c27e84fb00121ce43a5874d02ca1b140e781fb0a9625320e7c4db0f9e11ec22d87950e8d05960f38221088a110200cc09b0d8500261c780088023073c3e7400989f609541a981c500121cf400886c31052147456685c0801313ec12a84fd068e0d740528439095607cc04281d30032097413f857b0012051e2b0853b14c9002627e8161087212ac0e881cb0f66067c4fe82290b8e17040b285490ff2051c0bb80090fd9074e0b081d282cb059437941f389f6095427e833d014a058421c84ab1232074e21585c70a920f943ad87610bda045436741cf83f61ec400140a5871e02920e6cac5061e019c1108662837f10e42558822814b06fc0b084390956073c0e981cd0a8617741a081f3067a0d8c1a781f91052171c2b2820101361bf436181d50e3e02945504201887212ac0e685dd039e06fc0e9834103e60cf41b1834f03f216cc100874b0de2116c04e420186c60cf410086590e3108061d7875f04c21fb40a0800283f31d6439e87150e8e03be1d780ee83e710e425584b883a710e425582451695073e0df8439095613f453285c10f26177421681cf03a507563928add003209fc2bd89fd0a02074409b80a7814e05da0e9c4b90bc60d3c38a85c50e8d06fe0df864303a60e3c32b854b0cb6190c105800283a7058421c84ab003e074c2b087910a761774414842b0972223c32b827b067a2b7c3258449053d074e0df8643048a12ac0b0819703a202144488229003e10e425c888f09f60cf41a9876715be192c32e8b3709e21cd424380030c8e0d5413881fd063d06fe12a81bb0cb613f40e986570376196c0ea81bf09f219720eac9370c461d1432841bf8b8a192c0108357037d074e0dd865b105217040e7c7f9130e000a0ddc1d30f2e0e0454781bb039e135c32e41d384422c2a0ddc657006a191411084db08b61e5c1c08003039e1974277847f0f2a18fa01ac01f03e62b7c0fc86570c7e10fc10081bb006a07540e940358c7e10fc328801f15be00d40e7865d1206299c0f084b90c86177c3fc894308b6137c11b824f0aa50806098892905b2190a0fcc1f3003e2b7c23a88170c8e136c4f6863f08722d420f9c1f31396195a0f9c1f309b218fc00f845b03f207ec11082170c86191c0cc885309f6075432e41f989ba07ce1aa801f09f6299c32e41bb842e06ea0e9c65d039f13ec00fc01f0f2e190c0e782170c8e06640fd8003104e195c0a4863f087e220419e81d305e603f20e9c01f0f2e190c0e782170c8e000c31f88950ede177c4138657029206640fd843f1102192c018865107a206420e7c4dd003f181c238801f0a12190a00fc1d3075e19441db863d0c0e29a40e785db085e007c068865712521e0432541cf876e18f41d7865103a60e2431f8439101e194c0e781e386d602420e9c2f3039f192c3038471089a0ebc32883b70c7a0e242fe864909b6205c0fd82210c8e000c3218a69039e00e42028656839f181c23888170c8e136c32583af0ca20d5c4f68657087a2d420e4c60709b1071e41383a30766246a0e1c3570ab2228a0dfc37f0ca106ee5a88646835708fc278847f096d00d6253803483230cf420081930d59061e23882e6830b1d1c36286db11321a3a0bcc4fd0d9905ce51b897e82d30bcc072416786da27220b2c73f0eb105761d9847682a3023451d8ada829f0e94080414d811a0d14055414385e6128a09dc3d107fa0f64023413584120cfa093c161050d044e2598a34820304041d98384820326dc1db866c81eb0bcc15440f387be04b2072c1230259037e0cf822f10a9036619e8361069e1b141ad86c306c61af406c80e501bd03be179862881cb0ebc3628317052e18a206fc33107aa174c1ff40d986c61af41a786c506c212042e286ce8187085c2fd40bf8abe13aa05ec2170e7502de4ef86b880371e4400d40b18cc6088c53840a3877223a204ec7950005021e17980d1081501ce46c889680c7) (q (ReplayFast.packedGroup 6 0x22a401280570a1e1794029400d82a21b3c34c802708ca1d8422c867b000a0d8450182050e86117c2338141087e1c2431c871b001a015c05485ad010a049402d874d06ce122412b815304c20c5c206826680b70d8425480870c3212e42ba861b0bba054c1e6887b0651003638d869906c2280c1028743028210fc38480530bd2177c2f387f90b5e016c03d874d0a9200a40068418810f022402cc0590151003600685790aee0e341e682ec80f70d9c514831d02d609840a9405b894e12a420c874d04c221fc0b540538d3205bc50f88b6804f1a640028361154a0a1a012c699028210fc0148709005a22a41af80ad00ae168450f86e4800b1a64001807b0ec210b42ef87f9000a009402d875a804b05443678699004a01ec3b0842d0bd2021c37c80fb0dca1524062400580f61d8400284bd097e05443678699004e19ec21685e90a26009400180870df203ec372805314061524384863908ca11a405c400582a21b3c34c802500f61d8421680030bd2021c37c80fb0dca177c2f78549004e19ec107800507261354232875b018b059438d829d13d900160a886cf0d32009c33d807b0ec210b42f48513004a000c04386f901f61b940298a030a921c2431c800508ca11a423080b98eb6059438d8443005a22a44ab80590c3500160a886cf0d32009403d8761085a000c2f480870df203ec37280530bbe17bc3fc8513004e19ec10784d50712016c3ad81650e3600b445480ad00ae0012043c69900f61d8421685df0ff2000c04380b90eb5021e03d8761098205443678699000610b42f485df0bde152429a8513004e19ec10780250142059438d87c3005a22a4056805700b200141c4868909aa11342348087018a03740c58aec810f1c2431c862515d90016386874d011a1b9400281b280f70544367860f0049016e57a828680a712ac2f485490bba1e4c3c8870901420d3c1b187c30c66059421c81610eb607544b8402782a21b3c01280270e5e1b92013c1510d9e1a6422c8761085a17a42898025076201ec386874d069e0234056802d0ea21c6a012c1510d9e1a643a1835b040a1d8421685e90a26152457580530cf61a5445b86e5010e0094221802d015a016c046802712ae000a013c699005a08143b0842d0bce14f41ad87090c7214042bd8283004e236a012c121010e08143b0842d06b61c2431c802513e20ed41d28676810f1c2431c803d0005014e34c82050ec210b42ef87f90efa17a429a85130bba1e4c1ad8067073e2d5c45589b1015e02a418783130e9a1c6c011849904c20dac179808705460a6c21c844904f61d6c214897102be05b4029894309a2036a0a8c15107061d8422c88ee82a31a640a8807d09fa1d8422c867b00ca14343ad8145159205ba0a8c1510e861a641028761085a17a43e0887d027a1ad20a8c8d5032a1c6c0a88003034710f416981490a361be45958761042e116c1e741958602054403e8639051605943ad81bf032a035c21881a2837f0a2c03e8639085e068e25c86990bd2177c0a281a18f821fe40cd4195832a0ae417983d10e3906560ca81650eb60dc4179815100fa011414c826104be054a0cac30302ca1d6c1b882f302a20a8c011819511860524001419580ae0194385831882cb0dc4179897b0d222c6a0a8c0a10f860d841a786be829b11643b04147832e2cd42ad80c8827f084c08cc23901e9045609180f78b4e011a07ac44504b1030e00f865a817f0bec02f830e817b0eb415d40b784ca1852045c567009100a6014817a807b12ac0b08439068217743c885e90a921e4c43d800906b60a74513816115ba04fc09985010af600f40e58429011a09fa01ec13302c22b7409f8501032a02dc0e8808b007902de0ca856f0af6067c214827f0a4213a407b823480b7016c47540258bd2144c2ee887b011a1ea40c681a103460a040a8857b029a0094280403f94d600fc2c840a580fa236404ec7710681025e1a386db09f60f9437240798d1e1c8c341407181b2190a008c19f0225002601d8011001202940f3812306da01c4023809714d901c61b68658807700ec052800900220db403c882904aa171c2b280710d9e13e451286cd0d72085c2fd801906ae196435e407180f220a42e3856500760024038801080f300ec052800900220db40b0843909561b2403c85610a7610ac13d809d0bae1b3a04ec4f9038e1b3203cc03b0012004403886cf09f2289436680bd0d7101c63398229047602da01dc147014a00240cb801106da058425581d1010a011c1ee816900420cca008c071002200240528161087212ac09180c300760cf412a403b817e02940f38009002202742648045007609541a1809b00f200cc261403b82460bcc22481430e8a04b414c838110b60b2c023803b043e01d454f40c383a60ddc27c80f50d9d02fe008809d14ca00240528123000612ac21c8161040207142e087930ff217744c384b909f2098c38a833d01e9027603880110d8a10e40528009153a07142ee84f904c6048c0f38583088101c600883f7000500460228009014a058421c84ab00221d2c04e86cd04021c641bb82f3017e1d644bd80710e8102fe41481451692171a04ec74b001202940b0843903ce000c04e87591052050412a85c70686152404d817700f2008c261409d801202940f3874b008a058421c84ab00e2026c03c87450382) (ReplayFast.packedGroup 6 0x2ec0aa88f880f3010c00280a5003611c437885090cfe1a34341868f00de06641a18079080a1a4a06fc40500f21b7a01dc043000a11c43788509014a006c4a081fb042e000c01d84a501be19fc0378b3503621dbc2ef84b906861a3a06fc4710de21a3201dc0df00761b0c3768905128e289201dc03b01de1ae43628343009503be03782890a9e139415f40df8d6e1b6436d8b3514b60d0c44040a5876e088c561408b85e603442ed401d965a022c00e80a504a2137a056c06706f502961d9850912fd00760018b2d099200740fd82090202137a00ec0ef027a2cb40218005094a029400e807f015a007a03fc35b068201ac11b401d803a01fc41384df042e08f2056c08b03ca2cb40218005094a037c25c8881046e01bc0a340a581de04f40cc8881067a029406f801e814b0664077813d008600142528539014a02b206fc1230c0e0cf406f40a581162cb4052807f09be094c06f407f875e01fa06fc5370575022e0778b2d0086001425282bb057a0ecc3058a7f104e07ec10b82210036022c00f80df00e61dbc2ef84b9067a0f4429b40df803e209c110821703f6000c36486b900e2092c06f40c183da29840bf80c081bf010c00284a5097217a42a48141137e037c0eb815502e9022e1d9882700060bc415e8043000a129409181430a6e0ff419e836d06e60fac12481071266061408d86c90d76183435c86bd00321adc1a8826505ee067c117845f0b0e12e4036808b0bb9046e4858b35110103be596850901de19fa06fc60d0d76129435b84b9045e067c2ee856701be060c02440ef85760ecc4138b2d14fe006c305821703f6000c34187110332122c1d988270d26000c17880430a6e0fe4091811b07d6007c16980a50d0e03bc34640438262053423c80430921053e0528682829b04c40e440f3808e0f4407941378862129c47f4131890e0aac27741258dd21a32090c0d3029d047e10f801a819b186c19d816310dd02de110869709fa088434b80930812187a027c04f12f1024e27c800480f308240a481b500f2155c28880b709f6050c142838901261a3a05bc1b50aae1444180840f0352220421884fb028609e41c48093030901e60a482090d0e10f406689910d02066405b807882330d5c343835306860cf417980910d1d042e3b8844a81bb01f42c740db80de112a03bc11f0035016e2008a8d0259009e03b801a800b016c00180270d9e0014104801b01b60532002c8df000a042c3ad400581ba1d0c01386cf0d3204f4002819701b61d844408353038d042e06e8743004e1b3c34c813d000a065c0d7876f0bbe00c431788990686048c4f880270d9e1a642aa850f027a036c3b0800507460ecc545888b0165037606d87610d32001401386cf06020e3c3ad8145087e000c05c87a30aaa143c3c384e704ce17b405940db804e1b3c34c8383000a071413185e90f821e8c46a40cd887a1b2a062c843003502e610480ad803a006a054c3b10035001637280050846197203dc2e10035009e4ec86990eb610fc35a85230442016c01384f70e85009e3ad86b50152006c01386e5116e02b403d8760815b1a640a0843f08ca22f40fa407b800a19740f38699028210fc38486390442046426e84db0b3e1be41c4845b08e2067c545837907460d4c25c85dd0bbe10cc3be87f9017e28044f08729082d009e18080a90d3201ec01340a98eb61a6435a843f08b2148a043c1210035016e002865c804f1d840fa85df004e235200dc05b0152006a02dc05b0cce021c33d82170e9d016e1c78675019a17a43e080a900b5006e33c801b0cde136c0c384dc8153021c27c867a810f02a4043823b08a602b2043c66709fa0e3c33a80cd0bd21f0402dc01b0cde19e402d82e7010d016e1c78675019a17a43e0800308e22d3402d40ad8cf213f4054c65f071e19d406685df0ff202a433c8003008e261c20483df019e13d2054c0a9071e19d406685e90f82006c001846f07da05040fd82210752198a054c7a507b619c4254801b0cde299c1eb866d075a08fc1e881930cd606ac0ed408988ce186a00dc287003619e427c801b0cf219ec27e80030cd21804044863d0152199401e865e815308fc30f40898112198c0f381f70cca048c220865f001211fc2584089803619e406685e90f8202a433380030416221433289050cbd006e00d86630112199c054c00303fa03342f487c11126197a00dca8f00350226246801b8112198c00d86750c0603342ef87f90b46250a044c01b042e19d450588170b3e000c22d84710cda0e8c1a98aa50cbd006e00d865e810f000c5a687970cc5016e28486628037006c19e835306860d5c33886590cd5006e333867508620c04043867b00b61994004819f019a11fc00d85dc80b7016c33340878cce19d421883010096199402dc0030cea016c03d8663033207f4440407b844213b202dc131028a0b6433140538bbe1fe42ee87930bca27a44d281a502b604dc17c841905822a6c228846d055a172a002c0050ec2276434c842d0bbe1d6c013c43f149a000a012ca150a5d00360f0897c800b00143a182050d31001600284590cf6044408583af000607cc0c985fb03221e5c3ad871b03f6068c367400580060014495800d0eb6143434c400d800a0d8434c800d0a62179c3158286801b009c232876108b219ec002836102a21b3c34c8a03001a)))) (q (q (ReplayFast.packedGroup 6 0x1d2a03ac001075a0e8436b407381b2011a006c16d022a13e403983a1070200043a080ef022a13e409e800300021c641ab8115094a0e2400686cd00de08242ac88750d2d01ce1d0811508b60e24000807309f200340c2800300ea27b2039c3a1022a000436a8115000207a4179813d022a0e24000806709f21a5c1e880730e9622ec21c8182822b123c08a816c831b04840c3c119008d0496092873c80eb1c6455386cd027a082403a41858e321d643a0843d06ae099451f85df09721264406417589520bdc3f784b882cf02742e14107813a001203ac389074204f43a0806f0385003600681e700ea0e840ba4075801a079c03a81070006060c168845b0002239427c8aa70eb21c640b38aa506961d2a006c4f90002060c0d4800d00320e8434b845b09f2196c553875900060054552400d830600041808185030e12b425c84f90bd2196c38c85490d2e00b414e800d0dc5061e0c1800109f210dc38c418393da060a0c2c59d06ae192a0c1c00105a2115423e41818c4612e20bfc69700121b8a08ac3810009042608a8046820f0b440008075016e011c24a810706e604244724107824604b41c081070d8e23920bac2d1000201d44728001071e15f203ac11f05b601d4023417181f204a20b6c2d11485016e08f805a82130004292857c80eb04240778075093505ae27c875882d31c4440a80b90ede0d4c3fa41658266013c26f40cb819621e2098c1330262137a0afc0cf02bb03443a441578bd206842ef4151804e02a418c414f88fe04820a6c0cb003504fe067849681a7034c1e140e981a6089a00dc0e9003504f61d2801a823b047400d413b842a006a099c223003501d603a801a82630efc00d40cb8196006a063c0c7003500162778004825313cc002412789e20012090c4f5000904661ef8004822b0904002410d87c20012080c23b000903e611f800481e7121c00240cf819e001201cc2030071030610180c080ff01f403f40bd896a02f2078c3450b2902961cc80a481af035c13c40ef86ee05a2070c4a70bc5037e0d28432811f12d4047406986b201a206cc1e503b900561b18014817b0d3c046823281770dcc19040b387ae0012055c1e101f20762052c0670222038204ec3db0009004e032806b0026006a049c065051101e627e80e30126027403e80310e2a050c2e286570e8e01e41a0409d8bd21f0400087590092000a04cc4fb09f200043ac408b85ea125a044c1e7027d01e60cb812700d602341a2896b02e214aa039c36b07aa04b202dc1e108360b6a027c3ab0035012e090801a8093082c482401586c21674025801507420aec0508623009200141bf8021016501260248492809716943ea80150b3a0cf42078a0880930d842ce833d002a0ebc1c78a08802b0054002849306c21b8200ac361067a012c1ed80490b3a0dfc010804f002a0f441fd404f81e217fa025c0a10c4601261b0833d05e603ca00ac3a10179000600084950029000600083a30275010e04e887c80671bcc3a384850dbd00ae3648071005500961d184d8803f06040c1861a803b0d5c3fc804e802b174c0e4400f82961bfa000c001085e010c0078431035a002c42f82f3080a077a007c9ed0002003c1d98015087e10f44cb808b0d0d0056217815d0d260bcc0be400f8002003c5678043002a217c34984df02fa07ec11082f307a2022c13c81430d920ff415d82490e8e007c1e583eb020e094401281d90dbd0056000800f159e010c21f843d0f2e1a1c56982f307a2022c13c814307fa265c124868f003e0f2c1f5810708f2182c0fd825103b20094340400f875e209c10e817d0d0e10f4349400b886210e43494001803a002c0218005003e00cc4a08003042e1294052801b08e21bc4284844d09920004007867f00321aec30680d90d720d0426285dd0bbe1df4056804902820052024c4710a122cf200ac3410bbe1fe455289d500a6069c044400f85e6010c002801f094a29a4007813d051201fc3b785df09720cf41a780910e71003e0a7868c8003129400d859d097217a42ef87c1000229a446c82890d0500063be85130b3a006c33f80190d721af4025800f00ce00b445489b10156043426c8389039a1e3449d84a100020054099818102ae04a201dc141103d00ce4a08003042e010c00284a5014a006c23886f10a12022c4f6859d097217a42ef87c10ff201cc33f80190d7a25bc364400b803a02cc091801d014a2504001821703f611c43788043000a002c1b68659003611c428480330076012435b86d303722cd41ab82b70da60d5c238850901be1ada024c4a508e2142402486bd0dce01bc11787830a9e1dbc3c885df1212046425c404986ae012402d804b0d71016e33f804980de1e0c3b888a2807711c4284844d0d86188437e86ed0e1e066436c822f080a1cf40418b4d08ce153c2aa85670f0e09a4024403383ca026456b400b803a2504001821703f611c428486f10076079403c805b022a00cc387833d0d86002c3764033803a029400d803b00b6250410b800300f2010c00284a508e2142405d86c506861af413e8033010a06341488b3c8067007423886f10a12029401d805b02460794019880880b7079409180a508e21424378804305e60ddc02d809515ad02ee0f2812300860014252806f027a0a242aa876f0a1e177c25c833d022a0bcc02d809503ba) (q (ReplayFast.packedGroup 6 0x23c05e832f065605640b082fd12ba1064030825b15b100c61d68536804f0424010402386b6051421f80dd0bd208dc3e0845b095d00360a2843f04ca1a9c018400b804e0dcc03d8318800b008c04c803f00161b24002807d0d26003407c80db0006010c32b80930ede177c25c834f164d010e0f280eb008e03a404a8834801b1a4c002875900161b2401f820d0dbe01e439e804306e2002400187110092153c2aa87910a1e015c32b800d05c610e40b080a70a890036179815d001a03f202bc2f306e2061c07240438dbe1a4c002875900161b240cb803f041a1c5400182b7069600243f0403f8132008c01f800300161b2434980870086015c054865703261c5416486f30276005443c4043807e03e4001800b0d921c4434980050eb2082c03e873d01c6036c0128657028601cc38a8155016900fe36f80430046195c0018087007e02a400586c9032e00143ac820b0d261c4415a81930e2900fe00586c9000a1d6401f873c8087008c021407b8a6e09da021c07b0085015e08e83730152054420083fb058e02cc03482ba80871cf400586c90dbe00143ac803f80f21a4a011c00509fa1d62002c00b0d9201f43498057007e1c4400286570046009439e800106c22d2c44085e903321f0437980930189009603e8042800b002c364803f0e22015c01280230122085c37981991102001436f800109f60d1c42f8171021a1d1a002c6930046002c364803f0122085c379871100ae06644408025000213ec1a3885f00121d1c08680048123008c00586c9007e1c4402b8025012203ac36f409180161b2452a800106a61cf4511885e80af009400586c900fa07ec011803f01721c4410481fd0de6015c29c81970dbe032c42f405780161b2401f81fd0de6082401181fb004a01f432b811d083e1b7c000816900ae217c027814c807f26a4012c025007e1bc427d806981e6024201fc02505720acc26d84d90266034c0004025804a0aec01f87650e7900fe00586c9004a0aec09888170de607fc037807d09b20e241d983530ab2008c25c4025804a13ec001802502ca28dc39e800b0d9200fc36f8197026a1d1c0868055821204a201fc03f103a05c201fc4fb0049002e04c869300161d643cb822109b6217c1c080ab0dbe0024002400b89f2002a016c1e7023e047408482588017002c36f802d0d25002e0058657006703e4296402d801213f4084818c8017002c126800b03c21b7c34984f90043049c004c47f0012033a00ac0c7008d002e06c81fb0006084c08f84fd013e1a4c005845b08c211a400a802d004213e40678106805b0bcc0f140158de6067c25584c10e0618b43a3834f011a0054016855d0ac61e442b485310bba15cc25c84f9018208a406d402d8e8e0234379819f038a00cc0e8816102bd00563a3808d069e12ac05087030c5a1c540be8181005a17a408785130ae5002e37984ab09821c0c316800b0e2a005427c802d10ea17a42ef85130bde13541c4839f0e7a00fc3a3808d0ae6043a01fc365013a1784504400b833e00fc005800902c213e423f87e109560d3c04684b90f32074201fc2f30982035c1e880d10e8e03c439e84f90326003409f40218de6067c25581c50e2a0054584802101c217743c8887b007e1cf402a8747006602342fa827d04520cbc2df83cb029d015627c8166807f1c5407085df0bde1df42ee879100420054379819f0956130426487030c5a05ac1cf8067007e01a402a80ad09aa04bc3a38461013a033204fc6df09f203e40ec84fd014205c404e8119013d036e21c80cf031902ae07c80aa81b306f409585b08123042409340298bd2152428985dd0f22050444d80df005207bc2fb8a390c2501d607c8126809701f425c4045805a1fec1af402380160a1a00ec0230246000434b801d008a1c6401d874106e6012c0f280f680970dcc20780e700021c6434b800d0dc605fc07f847f0e96125c1f98afb008d0116145804a8047000403a8023008a1d0203ac0010cb60074253869700bb050421f8719002a21d401685e90a9205ea022c0010cb60bcc02283710121012e000871900461d041d683a1136e00042f54045803a0114000874b0d2e0504011874106e20bcc21884a7069e0f1c25c40238002007421884a70e0e18d41c4830100960acc15c88e500460cf41bb836b0972196c3a585df05ee1df434b8ac5007a1b3402d86e280470004180804b05660ae4472801d05e6008c04880448047000434b814105e610c4253805d0aaa1dbc28787870bbe138425c834100460d0c32d81770e96058414286e280bb000434b81410862129c02e86e3008e058436e8a2706861d2a02ec001010e016c09686cd008e225408186f7027621e2025c04b05e60074000838900ba0cf41a180910e95017634b81410862129c3838635154a054c25c845f08ce09b42ee85e90bbe1f042a4877d01b602fc36680471116289c371815502b6036407d861b0cb602b437b401d8002103c31a838900ea1d0407780cf01da1294025801d0e32035c3a58697068610fc0a084b91176203c2f4805700ce1b342a4865b03ce05ec011805c803b10f41ab801d0fe903be00080750e82103c3838635001a0e2407784a502ba1c640c2843d06ae099425c85df0efa1fe4186831305f20bec00783c081df000403a8741001a0e240ae8719087a0d5c1328175020e) (ReplayFast.packedGroup 5 0x1f045a686f700c604ec0238061018e21e2007c4a7000a10c400480430022003c30686bb00e2190c0b7802b0bba17a42ef845b08ce117c3c985130efa02c40888a03004e1adc03a847f01e6109c0ad80070d86028c0b940078732019c05f8006801f00240218005001e00d401c8012801f050425384310046003c0b74013801200d40284011800a010c0048011002619fa00bc501005d004e25384310c7e0d84032810b0971004605884a70862052431f83611696012c007c5dd0bd2177c05c87930f821fe40db80170026066a004c00500860064004801f008210d4253803706ba13f431a8707005a022437b803300ae058407f8011001e067c43a874b0a3a17741b481128083007c01dca13008500de27e8718803f00240f38221021203d2004c0190086001400481791426050425384fd0e320d7406e81530bba17a43c98549051a00cc37140098032010c002801f01ce00dc35e835d00661adc01d8aa500121b0c22d80a3011500de01b80330073010c0028431041201241ae8aa50b46046a01bc133014203ac028401f80aa19fa007c19f04060d74253843107320994020803708ce117c01c805f00da003c30d801f033a058c28f40558086001400c843100aa1a1c1ae87c900661a0202ac13301d61a1c33f814706ba052416a80b91101006600c8043000a00b402a814100d20224013803300af1b8c02b86d0802305840a0843115ea04dc2d9833d068e13f452f80110e9501a60f38797044202ac0348aad0702042412c8121022e0f22034c50908b622d202ac0431426006405b87970a12167c23889970702015202bc203073614ca00cc01900d200cc1458049004e1ada024c0050282129c21880430412012403580970c22015a035c06b000901a600c80330cfe0824002843100861a042ec87c901061a5c1a9845b024a28dc0518069132d01ae0a4856b0f45006605080330086001400c817900c310c40a4814700c20cf41a380970bb21a5c3a581610226150c44540618292129c2188137097211942f4869716921b8a00cc4a7000a10c402181330192014433f8b190282058400c8353144d014609984c9008600140a3806106a60d1c05c80510f8e214a030c14902661f1c09b404d94fa09942cd85970a6a1e1c0ce841303160624052404185f201042638994806f09941cc8a99101a16cc2de85bb0b6e127417c82fb0ace153428888b300da00dc00f81f101aa063a01bc03705d20b12017c5150b5200bc1e9804d07dd015e0ab84b8809710c409b845b00fd008e035802280930d4c0378399156e012a021c18700a900fe21f84a9069e12e42ef87f91402177443d8141011a))) (q (q (ReplayFast.packedGroup 4 0x40618005003a050c002871904ca0d5c34b843f0282001c2528b40801b13e4003400b800e002400580010901002e00384f9001a002c00480c3000a001c25280630ede177c49280010e321a5c00e843f06821e143a0400d800e13e40048005003a048c000869702861c64006874106e61ac2005c00709f2002c05886cc8017001c27c8007094a001400780090016030c043843f0292000400e80110e82064c02e40118002030c04383010a7200940cc81fb0dee0054040801a8017003c0048077000a000400e81430e3200340058740801f00240008696801313ec003c003050e010c0028009001e004400984fd002e18d432d8707000e1bdc08080fb00421b8a003c11106c2129c0b785e90a26280c2ef877d0a922a9422f84670bba05040a9843103d60f9c003801900ae03e40f081d9008a021402c85748033067c0144017823e02ac06484fd02c2050425384310cb60d84513401380760046007800900860014284845b0f2e11c4008835515be2a92008c50908e2129c218822101561e5c1c4845b0b3e00440dd836102221a143028681132e0de41d384b9026e026c2f485df0bce04e40a5806715a20134289877d0b5e0a84057893b002d004628484710442167c3cb804f132d003e0048043000a003c0bc84a7086213f432d8b4b0bd2) (ReplayFast.packedGroup 2 0x1c1c31a800b05e6035c082874b079600fc4d686e3010a078420d81d8802300240008697000a10fc0078007094a0d042ef87f914020d6c4f1877d0bba05043838635001600f409b86e308ce03ec02d86f7098a014c05681a70c35003e004800b000a030c091800f01360dcc018801d028609dc05d400f8012)) (q (ReplayFast.packedGroup 1 0x743c24011800a00240008697087e05040078007094a0d042ef87f9002225b438c40118022003c002800900021a5c21f8007094a0d042ee887b003a) (ReplayFast.packedGroup 0 0xe3c001800d0012001c00280010d2e003c252805d00160024008809b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h88 h96 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1507,(R Z2487 u128 128),Z3897⟩,⟨(R (R Z490 u66 66) u73 73),Z1788,(R Z2829 u56 56),(R Z3982 u84 84)⟩,⟨(R u71 Z745 71),Z2117,Z3319,Z4089⟩,⟨Z1028,(R u101 Z2304 101),Z3651,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1539 96),(R Z2593 u122 122),Z3921⟩,⟨Z546,Z1869,(R u57 Z2928 57),(R Z4003 u86 86)⟩,⟨(R u96 Z800 96),(R Z2169 u122 122),Z3386,Z4116⟩,⟨(R u57 Z1250 57),Z2356,Z3721,(R u57 Z1250 57)⟩⟩,⟨⟨(R u7 Z316 7),(R u96 Z1589 96),Z2663,(R Z3941 u86 86)⟩,⟨Z602,(R u37 Z1911 37),(R u57 Z3112 57),Z4024⟩,⟨Z877,Z2225,Z3500,Z4138⟩,⟨(R (R Z1338 u89 89) u122 122),Z2376,Z3786,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z450,Z1712,Z2762,(R Z3961 u86 86)⟩,⟨Z678,(R u101 (R u71 Z1997 71) 101),(R (R Z3209 u122 122) u125 125),Z4045⟩,⟨Z926,(R u60 Z2242 60),Z3577,Z4167⟩,⟨(R u96 Z1421 96),Z2420,Z3860,(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1517,(R u121 (R u113 Z2525 113) 121),(R Z3901 u86 86)⟩,⟨Z497,(R Z1817 u97 97),(R u120 Z2837 120),(R Z3988 u84 84)⟩,⟨(R u71 Z751 71),Z2132,Z3328,Z4101⟩,⟨Z1094,Z2329,Z3665,Z1094⟩⟩,⟨⟨Z158,Z1553,(R Z2618 u49 49),Z3925⟩,⟨(R Z569 u28 28),(R u37 Z1879 37),(R u60 (R u57 Z3002 57) 60),(R Z4008 u86 86)⟩,⟨(R Z833 u49 49),Z2191,Z3427,Z4120⟩,⟨Z1288,Z2362,Z3752,Z1288⟩⟩,⟨⟨(R u7 Z335 7),(R Z1605 u87 87),(R u120 Z2685 120),Z3946⟩,⟨Z629,(R u101 Z1933 101),Z3158,Z4028⟩,⟨Z882,Z2230,Z3515,Z4142⟩,⟨Z1355,Z2381,Z3813,Z1355⟩⟩,⟨⟨Z455,Z1728,Z2773,Z3966⟩,⟨Z701,Z2022,Z3231,Z4054⟩,⟨(R (R Z964 u84 84) u87 87),Z2253,Z3591,(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z1444 u84 84) u124 124),Z2432,Z3864,(R (R Z1444 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R Z1521 u32 32),Z2560,Z3905⟩,⟨Z515,Z1842,(R u120 (R u88 Z2892 88) 120),(R Z3992 u84 84)⟩,⟨Z771,(R Z2141 u58 58),Z3337,Z4106⟩,⟨(R u7 Z1146 7),Z2336,Z3707,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z1571,(R u60 Z2649 60),Z3929⟩,⟨Z575,(R u101 Z1891 101),(R u57 Z3013 57),(R Z4012 u86 86)⟩,⟨Z864,(R (R Z2217 u105 105) u123 123),Z3437,Z4128⟩,⟨(R (R Z1311 u28 28) u58 58),Z2368,Z3763,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),(R u96 (R u88 Z1643 88) 96),(R u37 Z2716 37),Z3951⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1939 101),(R u64 Z3173 64),Z4034⟩,⟨Z889,Z2234,Z3564,Z4148⟩,⟨(R Z1365 u28 28),Z2406,Z3823,(R Z1365 u28 28)⟩⟩,⟨⟨Z460,Z1749,(R u120 Z2781 120),Z3972⟩,⟨(R u7 Z714 7),(R u120 Z2051 120),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4058⟩,⟨Z986,Z2260,Z3609,Z986⟩,⟨Z1472,Z2462,Z3875,Z1472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1532,(R (R Z2565 u49 49) u58 58),Z3916⟩,⟨Z529,Z1865,(R u57 Z2921 57),(R Z3998 u84 84)⟩,⟨Z791,(R Z2165 u105 105),Z3375,Z4112⟩,⟨(R u57 Z1242 57),Z2342,Z3713,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z270 u5 5),(R u96 Z1582 96),(R u60 Z2656 60),Z3937⟩,⟨Z595,(R u101 Z1901 101),(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4018⟩,⟨Z871,(R Z2221 u123 123),Z3477,Z4132⟩,⟨Z1326,Z2372,Z3780,Z1326⟩⟩,⟨⟨Z441,(R (R u96 Z1655 96) u128 128),(R u101 Z2742 101),Z3955⟩,⟨Z664,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4041⟩,⟨Z919,Z2238,Z3570,Z4156⟩,⟨(R (R Z1390 u89 89) u123 123),Z2412,Z3841,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z482,(R (R Z1763 u66 66) u97 97),(R u120 Z2793 120),Z3978⟩,⟨(R u71 Z736 71),(R u57 Z2070 57),(R u64 (R u60 Z3265 60) 64),Z4064⟩,⟨(R (R Z995 u24 24) u28 28),Z2276,Z3635,(R (R Z995 u24 24) u28 28)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z2482 u128 128),Z3881,(R (R Z1499 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1508,(R u121 (R u113 Z2516 113) 121),Z3898⟩,⟨(R (R Z491 u66 66) u73 73),Z1791,(R Z2830 u56 56),(R Z3983 u84 84)⟩,⟨(R u71 Z746 71),Z2119,Z3321,Z4091⟩,⟨Z1032,(R u101 Z2311 101),Z3656,Z1032⟩⟩,⟨⟨Z141,(R u96 Z1542 96),Z2594,Z3922⟩,⟨Z548,Z1870,(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z4005 u86 86)⟩,⟨(R u96 Z803 96),Z2170,Z3401,Z4117⟩,⟨(R u57 Z1251 57),Z2358,Z3722,(R u57 Z1251 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1592,(R u60 Z2667 60),Z3942⟩,⟨Z605,(R u37 Z1913 37),(R u57 Z3116 57),Z4025⟩,⟨Z878,(R u60 Z2226 60),Z3508,Z4139⟩,⟨(R (R Z1339 u89 89) u122 122),Z2377,Z3789,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z451,Z1724,Z2770,Z3962⟩,⟨Z697,(R u101 (R u71 Z1999 71) 101),Z3211,Z4048⟩,⟨Z932,(R u60 Z2243 60),Z3578,Z932⟩,⟨Z1423,Z2424,Z3861,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1518,(R u121 (R u113 Z2529 113) 121),(R Z3902 u86 86)⟩,⟨Z499,Z1818,Z2843,(R Z3989 u84 84)⟩,⟨Z758,Z2135,Z3330,Z4103⟩,⟨Z1095,Z2330,Z3668,Z1095⟩⟩,⟨⟨Z160,Z1564,Z2619,Z3926⟩,⟨(R Z570 u28 28),(R u37 Z1880 37),(R u60 (R u57 Z3003 57) 60),(R Z4009 u86 86)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2193,Z3432,Z4121⟩,⟨Z1305,Z2365,Z3754,Z1305⟩⟩,⟨⟨(R u7 Z339 7),(R u96 (R u88 Z1634 88) 96),(R (R Z2697 u84 84) u124 124),Z3948⟩,⟨Z635,(R u101 Z1936 101),(R u64 Z3160 64),Z4029⟩,⟨Z883,(R u60 Z2231 60),Z3530,Z4145⟩,⟨(R Z1362 u28 28),Z2382,Z3816,(R Z1362 u28 28)⟩⟩,⟨⟨Z456,Z1729,(R Z2776 u56 56),Z3968⟩,⟨Z702,Z2024,Z3237,Z4055⟩,⟨(R (R Z966 u84 84) u87 87),Z2254,Z3593,(R (R Z966 u84 84) u87 87)⟩,⟨Z1447,Z2434,Z3866,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1527 96),(R (R Z2562 u49 49) u58 58),Z3906⟩,⟨Z519,Z1843,(R u120 (R u88 Z2895 88) 120),(R Z3993 u84 84)⟩,⟨(R Z782 u32 32),(R Z2143 u58 58),Z3339,Z4107⟩,⟨(R u7 Z1148 7),Z2339,Z3708,(R u7 Z1148 7)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z1572,Z2650,Z3930⟩,⟨Z588,(R u101 Z1892 101),(R u57 Z3014 57),(R Z4015 u86 86)⟩,⟨Z865,(R Z2218 u105 105),Z3439,Z4129⟩,⟨(R (R Z1312 u28 28) u58 58),Z2369,Z3775,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R u96 Z1644 96),(R u101 Z2729 101),Z3952⟩,⟨Z652,(R u101 Z1941 101),(R u64 Z3174 64),Z4038⟩,⟨Z899,(R u60 Z2235 60),Z3566,Z4151⟩,⟨(R Z1366 u28 28),Z2408,Z3830,(R Z1366 u28 28)⟩⟩,⟨⟨Z462,Z1752,Z2784,Z3973⟩,⟨(R u7 Z716 7),(R u120 Z2054 120),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4059⟩,⟨(R (R Z991 u24 24) u28 28),Z2262,Z3620,(R (R Z991 u24 24) u28 28)⟩,⟨(R (R Z1495 u89 89) u125 125),Z2463,Z3876,(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1533,(R (R Z2566 u49 49) u58 58),Z3918⟩,⟨Z538,Z1866,(R u57 Z2922 57),(R Z3999 u86 86)⟩,⟨(R u96 Z794 96),(R (R Z2166 u105 105) u122 122),Z3382,Z4113⟩,⟨(R u57 Z1244 57),Z2345,Z3715,(R u57 Z1244 57)⟩⟩,⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),(R u96 Z1583 96),Z2657,Z3938⟩,⟨Z597,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3106 57),Z4020⟩,⟨Z873,(R (R Z2222 u105 105) u123 123),Z3483,Z4133⟩,⟨(R Z1335 u89 89),Z2373,Z3782,(R Z1335 u89 89)⟩⟩,⟨⟨Z444,(R u37 (R u1 Z1666 1) 37),Z2753,Z3958⟩,⟨Z675,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4042⟩,⟨Z921,(R u60 Z2239 60),Z3572,Z4157⟩,⟨(R (R Z1391 u89 89) u123 123),Z2414,Z3854,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z485,Z1765,Z2796,Z3979⟩,⟨(R u71 Z739 71),(R u57 Z2074 57),(R u64 (R u60 Z3270 60) 64),Z4082⟩,⟨(R (R Z996 u24 24) u28 28),(R u37 Z2278 37),Z3644,(R (R Z996 u24 24) u28 28)⟩,⟨Z1500,(R Z2484 u128 128),Z3883,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1509,(R u121 (R u113 Z2519 113) 121),(R Z3899 u84 84)⟩,⟨Z493,Z1799,(R u120 Z2833 120),(R Z3985 u84 84)⟩,⟨(R u71 Z748 71),Z2124,Z3322,Z4093⟩,⟨Z1067,(R u101 Z2317 101),Z3658,Z1067⟩⟩,⟨⟨Z155,Z1545,(R Z2615 u49 49),Z3923⟩,⟨Z550,(R u37 Z1873 37),(R u60 (R u57 Z3000 57) 60),(R Z4006 u86 86)⟩,⟨Z811,Z2174,Z3412,Z4118⟩,⟨(R u57 Z1253 57),Z2359,Z3733,(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1595,(R u120 Z2674 120),Z3943⟩,⟨Z609,Z1931,(R u57 Z3118 57),Z4026⟩,⟨Z879,Z2227,Z3509,Z4140⟩,⟨Z1341,Z2378,Z3791,Z1341⟩⟩,⟨⟨Z452,Z1726,Z2771,Z3963⟩,⟨Z699,(R u101 (R u71 Z2000 71) 101),(R u64 Z3220 64),Z4049⟩,⟨Z940,Z2250,Z3579,Z940⟩,⟨(R u96 Z1426 96),Z2427,Z3862,(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1519,(R u121 (R u113 Z2532 113) 121),Z3903⟩,⟨Z503,Z1822,(R Z2858 u87 87),(R Z3990 u84 84)⟩,⟨Z759,(R Z2138 u58 58),Z3331,Z4104⟩,⟨(R Z1098 u24 24),Z2333,Z3674,(R Z1098 u24 24)⟩⟩,⟨⟨Z161,Z1565,(R Z2645 u123 123),Z3927⟩,⟨(R Z571 u28 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57),(R Z4010 u86 86)⟩,⟨(R u65 Z849 65),Z2194,Z3433,Z4122⟩,⟨(R Z1309 u28 28),Z2366,Z3756,(R Z1309 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 (R u88 Z1637 88) 96),Z2700,Z3949⟩,⟨(R (R Z646 u69 69) u73 73),(R u101 Z1937 101),Z3166,Z4032⟩,⟨Z884,Z2232,Z3534,Z4146⟩,⟨(R Z1363 u28 28),Z2383,Z3820,(R Z1363 u28 28)⟩⟩,⟨⟨Z458,Z1732,(R Z2777 u56 56),Z3970⟩,⟨Z704,(R Z2034 u56 56),Z3257,Z4056⟩,⟨Z973,Z2256,Z3601,Z973⟩,⟨Z1469,Z2435,Z3868,Z1469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1529 96),(R (R Z2563 u49 49) u58 58),Z3908⟩,⟨Z525,Z1844,(R u120 (R u88 Z2901 88) 120),(R Z3994 u84 84)⟩,⟨(R u96 Z787 96),Z2161,Z3352,Z4108⟩,⟨(R u7 Z1149 7),Z2340,Z3710,(R u7 Z1149 7)⟩⟩,⟨⟨Z264,(R Z1577 u32 32),Z2651,Z3935⟩,⟨Z593,(R u101 Z1895 101),(R u57 Z3015 57),(R Z4016 u86 86)⟩,⟨Z866,(R (R Z2219 u105 105) u123 123),Z3458,Z4130⟩,⟨(R Z1313 u58 58),Z2370,Z3776,(R Z1313 u58 58)⟩⟩,⟨⟨Z410,(R u96 (R u88 Z1646 88) 96),(R u113 (R u101 Z2732 101) 113),Z3953⟩,⟨Z657,Z1958,(R Z3183 u58 58),Z4039⟩,⟨Z917,Z2236,Z3568,Z4152⟩,⟨(R Z1388 u89 89),Z2409,Z3833,(R Z1388 u89 89)⟩⟩,⟨⟨Z478,Z1755,(R u120 Z2790 120),Z3974⟩,⟨(R u7 Z722 7),(R Z2059 u72 72),(R (R Z3262 u123 123) u128 128),Z4060⟩,⟨(R (R Z992 u24 24) u28 28),Z2264,Z3632,(R (R Z992 u24 24) u28 28)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2465,Z3877,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1536,(R Z2567 u58 58),Z3919⟩,⟨(R Z540 u73 73),Z1867,(R u57 Z2924 57),(R Z4000 u86 86)⟩,⟨(R u96 Z796 96),(R (R Z2167 u105 105) u122 122),Z3384,Z4114⟩,⟨(R u57 Z1245 57),Z2346,Z3716,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1585 96),(R u60 Z2661 60),Z3939⟩,⟨Z598,Z1905,(R u57 Z3110 57),Z4022⟩,⟨Z875,Z2223,Z3486,Z4134⟩,⟨(R (R Z1336 u89 89) u122 122),Z2374,Z3783,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z446,(R u37 (R u1 Z1672 1) 37),Z2758,Z3959⟩,⟨Z676,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4043⟩,⟨Z922,(R u60 Z2240 60),Z3574,Z4160⟩,⟨(R Z1392 u123 123),Z2415,Z3858,(R Z1392 u123 123)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z1773,(R Z2804 u86 86),(R (R Z3980 u84 84) u86 86)⟩,⟨(R u71 Z740 71),(R u57 Z2076 57),(R u64 (R u60 Z3276 60) 64),Z4085⟩,⟨Z1023,(R u37 Z2287 37),Z3645,Z1023⟩,⟨Z1505,(R Z2485 u128 128),Z3895,Z1505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1510,(R u121 (R u113 Z2523 113) 121),(R Z3900 u84 84)⟩,⟨Z496,(R Z1814 u97 97),(R u120 Z2834 120),(R Z3987 u84 84)⟩,⟨(R u71 Z749 71),Z2126,Z3327,Z4099⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z2325 u105 105) u125 125),Z3663,(R (R (R Z1072 u69 69) u86 86) u87 87)⟩⟩,⟨⟨Z157,(R Z1551 u86 86),(R Z2616 u49 49),Z3924⟩,⟨Z555,(R u37 Z1876 37),(R u60 (R u57 Z3001 57) 60),(R Z4007 u86 86)⟩,⟨(R u1 Z814 1),Z2185,Z3424,Z4119⟩,⟨(R u57 Z1254 57),Z2361,Z3750,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z1598,(R u120 Z2679 120),Z3944⟩,⟨Z628,(R u101 Z1932 101),(R u57 Z3124 57),Z4027⟩,⟨Z880,(R u60 Z2229 60),Z3512,Z4141⟩,⟨Z1353,Z2380,Z3792,Z1353⟩⟩,⟨⟨Z453,Z1727,Z2772,Z3964⟩,⟨Z700,Z2011,Z3226,Z4053⟩,⟨Z958,Z2251,Z3589,Z958⟩,⟨(R u96 Z1432 96),Z2430,Z3863,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨Z61,Z1520,Z2541,Z3904⟩,⟨Z509,Z1827,(R u120 (R u88 Z2889 88) 120),(R Z3991 u84 84)⟩,⟨Z769,(R Z2140 u58 58),Z3335,Z4105⟩,⟨(R Z1100 u24 24),Z2335,Z3690,(R Z1100 u24 24)⟩⟩,⟨⟨Z164,Z1566,Z2647,Z3928⟩,⟨(R Z572 u28 28),(R u101 Z1889 101),(R u57 Z3012 57),(R Z4011 u86 86)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2195,Z3436,Z4123⟩,⟨(R (R Z1310 u28 28) u58 58),Z2367,Z3762,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 (R u88 Z1640 88) 96),(R u37 Z2703 37),Z3950⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1938 101),(R u64 Z3172 64),Z4033⟩,⟨Z887,(R u60 Z2233 60),Z3563,Z4147⟩,⟨(R Z1364 u28 28),Z2394,Z3821,(R Z1364 u28 28)⟩⟩,⟨⟨Z459,Z1734,(R u120 Z2780 120),Z3971⟩,⟨(R u7 Z713 7),(R u120 Z2049 120),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4057⟩,⟨Z980,Z2258,Z3608,Z980⟩,⟨Z1470,Z2457,Z3874,Z1470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1530 96),(R Z2564 u49 49),Z3913⟩,⟨Z526,Z1845,(R (R u120 Z2906 120) u128 128),(R Z3997 u84 84)⟩,⟨(R u96 Z790 96),(R (R Z2164 u105 105) u122 122),Z3353,Z4109⟩,⟨(R u57 Z1239 57),Z2341,Z3712,(R u57 Z1239 57)⟩⟩,⟨⟨Z267,(R u96 Z1580 96),(R u60 Z2655 60),Z3936⟩,⟨Z594,(R u101 Z1896 101),(R u64 (R u60 Z3057 60) 64),Z4017⟩,⟨Z868,(R (R Z2220 u105 105) u123 123),Z3469,Z4131⟩,⟨(R (R Z1314 u28 28) u58 58),Z2371,Z3778,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z440,(R u96 (R u88 Z1649 88) 96),(R u101 Z2736 101),Z3954⟩,⟨Z659,(R u37 (R u7 Z1962 7) 37),Z3204,Z4040⟩,⟨Z918,(R u60 Z2237 60),Z3569,Z4153⟩,⟨(R (R Z1389 u89 89) u123 123),Z2411,Z3835,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z479,(R (R Z1761 u66 66) u97 97),(R u120 Z2791 120),Z3975⟩,⟨(R u7 Z725 7),(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125),Z4063⟩,⟨(R Z994 u28 28),Z2267,Z3633,(R Z994 u28 28)⟩,⟨(R Z1497 u125 125),Z2472,Z3879,(R Z1497 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1538 96),(R u113 Z2568 113),Z3920⟩,⟨(R Z541 u73 73),Z1868,(R u57 Z2925 57),(R Z4001 u86 86)⟩,⟨Z797,(R (R Z2168 u105 105) u122 122),Z3385,Z4115⟩,⟨(R u57 Z1248 57),Z2348,Z3718,(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z315 7),(R u96 Z1586 96),(R u60 Z2662 60),(R Z3940 u84 84)⟩,⟨Z599,(R u37 Z1910 37),(R u57 Z3111 57),Z4023⟩,⟨Z876,Z2224,Z3488,Z4135⟩,⟨(R (R Z1337 u89 89) u122 122),Z2375,Z3784,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z447,(R u37 (R u1 Z1677 1) 37),Z2760,(R Z3960 u84 84)⟩,⟨Z677,(R u101 (R u71 Z1988 71) 101),(R (R Z3208 u125 125) u128 128),Z4044⟩,⟨Z924,Z2241,Z3575,Z4161⟩,⟨(R (R Z1393 u89 89) u123 123),Z2418,Z3859,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z1787,Z2806,(R Z3981 u84 84)⟩,⟨(R u71 Z742 71),(R u57 Z2080 57),Z3317,Z4087⟩,⟨Z1025,Z2299,Z3647,Z1025⟩,⟨Z1506,(R Z2486 u128 128),Z3896,Z1506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
