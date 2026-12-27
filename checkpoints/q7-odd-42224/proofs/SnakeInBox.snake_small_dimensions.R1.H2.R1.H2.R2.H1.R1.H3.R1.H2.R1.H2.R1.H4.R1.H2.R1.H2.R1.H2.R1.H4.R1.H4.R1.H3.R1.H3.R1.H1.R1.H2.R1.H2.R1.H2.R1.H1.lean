import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 62127843385361) (lf 679987)) (node (lf 2214731785) (lf 62125695639569) (lf 119311441764553) (lf 8523751521)) (node (lf 100615582834835) (lf 101717107974313) (lf 140202699579551) (lf 14228185172)) (node (lf 999887088878043286) (lf 7822338331541218279556) (lf 7047274537) (lf 12483657786))) (node (node (node (lf 10000343173) (lf 139651399532616) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 14698569875) (lf 974935)) (node (lf 3025491222364862709779) (lf 12282405043) (lf 16846135515) (lf 3211535)) (node (lf 88520954929301) (lf 137451504287898) (lf 1013431976446263456) (lf 11543969816)) (node (lf 123705863938193) (lf 3837319128084159971336) (lf 128108541542600) (lf 12080144436))) (node (node (node (lf 1368199) (lf 14227996756) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 4353854988144777773126) (lf 8523833435)) (node (lf 29139004497941) (lf 101716973740181) (lf 123709890978005) (lf 3350935)) (node (lf 102815008792731) (lf 12349472928) (lf 59930162274341) (lf 92369446043676)) (node (lf 8338730055520019054755) (lf 1925325) (lf 62129722662989) (lf 109963377180726))) (node (node (node (lf 110512261243017) (lf 138553766936676) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 6510288983) (lf 16980590812)) (node (lf 99516071190661) (lf 1107986675685277846) (lf 8265136760400524181660) (lf 3219847)) (node (lf 121506572181645) (lf 55531042054213) (lf 131407277777063) (lf 98967321215016)) (node (lf 99517413531813) (lf 15906611405) (lf 69826572574823) (lf 117660227125306)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 941365585509941392) (lf 2023635)) (node (lf 5436088337) (lf 11879686313) (lf 119311441666201) (lf 3162371)) (node (lf 118209782145171) (lf 12416622761) (lf 1843297) (lf 15033491552)) (node (lf 53328528777241) (lf 56630687899719) (lf 62129454227497) (lf 1409103))) (node (node (node (lf 11074117765) (lf 15033172047) (lf 11074117765) (lf 11074117765)) (lf 3837174991453258285064) (lf 414379549934633028) (lf 7986798647)) (node (lf 14161191059) (lf 12550856883) (lf 9224371956933029675162) (lf 3162395)) (node (lf 119307817394325) (lf 68723570860085) (lf 7181475939) (lf 10201096216)) (node (lf 15100813465) (lf 114912455598217) (lf 1925227) (lf 13893009460))) (node (node (node (lf 40134925950981) (lf 125358687682646) (lf 40134925950981) (lf 40134925950981)) (lf 129204227498147) (lf 122610110881943) (lf 16980598971)) (node (lf 46732801155093) (lf 828761849185206420) (lf 121510733455517) (lf 3227975)) (node (lf 120409073885339) (lf 12349472928) (lf 486445941139210276) (lf 102265050841116)) (node (lf 55528894275619) (lf 1925339) (lf 139104127639725) (lf 123157516910646))) (node (node (node (lf 1207006482650996740) (lf 139653412798566) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4228243495) (lf 5973401625) (lf 69826438225983)) (node (lf 117108525670533) (lf 1515577) (lf 1826911) (lf 1409031)) (node (lf 990879889489035404) (lf 55531042021381) (lf 9076870068535266394278) (lf 13087604776)) (node (lf 125906229469349) (lf 663631) (lf 140203773452463) (lf 12483166266)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 6107603027) (lf 2056371)) (node (lf 14026940557) (lf 1466419) (lf 123709622395033) (lf 3252619)) (node (lf 7896026205551489900678) (lf 833265998702641304) (lf 123710025212065) (lf 917511)) (node (lf 123705863954589) (lf 127008023060679) (lf 7584161865) (lf 15033794656))) (node (node (node (lf 13221798021) (lf 16912449615) (lf 13221798021) (lf 13221798021)) (lf 92919941079177) (lf 414379549934518292) (lf 17114783927)) (node (lf 14161240211) (lf 12550824083) (lf 51133398294557) (lf 3178801)) (node (lf 7969822190145161576596) (lf 1423205656064114716) (lf 15504023779) (lf 13892780056)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 15906726059) (lf 125356405981236))) (node (node (node (lf 79791760533807327459983364) (lf 139652339056726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944579064422562) (lf 9076798002144061571222) (lf 16846250171)) (node (lf 99516071190675) (lf 34638307581975) (lf 123709890928797) (lf 3260747)) (node (lf 981886983952621714) (lf 581699) (lf 1044961022799544484) (lf 117658213859356)) (node (lf 55528894275589) (lf 7315497029) (lf 139104127393965) (lf 138550679928886))) (node (node (lf 918828891648401540) (lf 11879702695) (lf 5973385289) (lf 140204511772910)) (node (lf 7822122132367603810436) (lf 31339772715033) (lf 105785658223678075989245982) (lf 12482723847)) (node (lf 4228112407) (lf 117111747322053) (lf 1908841) (lf 117659019165736)) (node (lf 125905692565637) (lf 1712335) (lf 7584210993) (lf 13423370312)))) (node (node (node (node (lf 1409359877) (lf 125357748158536) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 14698586323) (lf 1126035161941164210)) (node (lf 11879587985) (lf 3557187603) (lf 1794139) (lf 3211529)) (node (lf 3246879176145877778452) (lf 34638576050203) (lf 1013431976714764496) (lf 17046683655)) (node (lf 88521223381137) (lf 1646665) (lf 128108608659657) (lf 16912842876))) (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 972894631594852500) (lf 2056315)) (node (lf 46730922074131) (lf 270246767524986900) (lf 68725718556749) (lf 3244349)) (node (lf 32437539397651) (lf 69823216672815) (lf 15504007331) (lf 126454038577176)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 1941613) (lf 139650057355316))) (node (node (node (lf 110511187370117) (lf 138553498501216) (lf 110511187370117) (lf 110511187370117)) (lf 792728653582860428) (lf 1777753) (lf 8389369917)) (node (lf 117110136283283) (lf 4353683833214512447510) (lf 139103053717709) (lf 3342687)) (node (lf 3394471143134332141588) (lf 1630403) (lf 4353927054535982596166) (lf 10469900316)) (node (lf 125905424130211) (lf 14027432077) (lf 1135037413527748780) (lf 109963645616186))) (node (node (lf 1433759) (lf 16040452263) (lf 53332287234073) (lf 1148555360443678942)) (node (lf 30238650343447) (lf 3825639465) (lf 123710025162911) (lf 13422878792)) (node (lf 14966595743) (lf 117111478853765) (lf 7584161895) (lf 138549740404776)) (node (lf 1368103) (lf 1712209) (lf 1007715) (lf 14362894422))))) (node (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 123709085556937) (lf 549504032302579762)) (node (lf 3288473609) (lf 1369155862660497424) (lf 119311441764505) (lf 1024113)) (node (lf 100615985504407) (lf 12416639145) (lf 8265145767599913156766) (lf 14362001415)) (node (lf 1318945) (lf 8412634141899923931268) (lf 57731273269289) (lf 1409091))) (node (node (node (lf 11074084997) (lf 14227767375) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 1744981) (lf 974903)) (node (lf 10134659219) (lf 12550840499) (lf 14832853147) (lf 3244303)) (node (lf 101715094462613) (lf 137451504222362) (lf 1013430876934635680) (lf 98966247473176)) (node (lf 15100813469) (lf 3837319128084159954952) (lf 128108541542568) (lf 13087703092))) (node (node (node (lf 1630343) (lf 138552693194836) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 4353854988144777773078) (lf 17114833147)) (node (lf 46731190542357) (lf 99517816152213) (lf 139103322218715) (lf 3178821)) (node (lf 120407194837147) (lf 1507504) (lf 486445941139456068) (lf 11544002588)) (node (lf 1351717) (lf 1794255) (lf 68726792429645) (lf 13893025846))) (node (node (node (lf 6198790635083801870468) (lf 139653278580836) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 53332287348761) (lf 139105000063196)) (node (lf 117108257235077) (lf 9076626847213796245654) (lf 9298167940976811344028) (lf 10201653272)) (node (lf 990879889489084564) (lf 46734143692805) (lf 128108608413863) (lf 100066832859176)) (node (lf 95119098552453) (lf 14832738445) (lf 69826438291503) (lf 123157785346106)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 1008921229322190992) (lf 2023603)) (node (lf 5436219409) (lf 11879686289) (lf 123709622493385) (lf 3195139)) (node (lf 118209782210711) (lf 12416622745) (lf 53332690051105) (lf 15301640199)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 7047258185) (lf 1695916))) (node (node (node (lf 13221601413) (lf 15301640271) (lf 13221601413) (lf 13221601413)) (lf 3837174995301750325256) (lf 414379549934632980) (lf 7986667575)) (node (lf 10403111059) (lf 12282388643) (lf 1810525) (lf 3178785)) (node (lf 119309428007061) (lf 68723570860061) (lf 6778806307) (lf 13087473688)) (node (lf 15100813457) (lf 128107132035209) (lf 4501501009324950700074) (lf 116560312827956))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 119311441649815) (lf 17114816747)) (node (lf 46731190509573) (lf 99517749035156) (lf 139103053766813) (lf 3342663)) (node (lf 837756402579759250) (lf 12349472928) (lf 128108474179749) (lf 13087506460)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 139104127590605) (lf 125356540198966))) (node (node (node (lf 95118293082253) (lf 16912449648) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 53332287332425) (lf 4686022498755334094910)) (node (lf 117110136348821) (lf 31339772813353) (lf 53332690034775) (lf 1409159)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 109962437656616)) (node (lf 125905424130181) (lf 647239) (lf 1144045712696983758) (lf 138550948364346)))) (node (node (node (node (lf 1597603) (lf 116561655005256) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 5704933395) (lf 1859795)) (node (lf 10805715081) (lf 3691421747) (lf 977398781112287384) (lf 3285391)) (node (lf 7896026205551422750854) (lf 1531963) (lf 123710025179297) (lf 1106032)) (node (lf 10805829785) (lf 7896134315035445444742) (lf 7584161833) (lf 15302230116))) (node (node (node (lf 7231862348606289805445) (lf 16913129596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447402149) (lf 117112149942421) (lf 16577781975)) (node (lf 1220629) (lf 1482805) (lf 53332555767885) (lf 3211569)) (node (lf 7969822186296669536392) (lf 34638576148527) (lf 15772459235) (lf 116558433779736)) (node (lf 6644080675) (lf 8560262138234951729288) (lf 16846282987) (lf 126455917625396))) (node (node (node (lf 79791760605864921497911300) (lf 125359358771296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390292621) (lf 9076770979996205891734) (lf 16846119099)) (node (lf 117108257235091) (lf 2287648496959042666518) (lf 139103322218701) (lf 3342667)) (node (lf 1286173) (lf 680003) (lf 1062975421309026468) (lf 123155772080156)) (node (lf 10773348927598900822020) (lf 14027432133) (lf 1135037413930598572) (lf 139650191573046))) (node (node (lf 9961593105864873607174) (lf 16040468655) (lf 48933972287513) (lf 140204511772894)) (node (lf 7822230220957683957892) (lf 3825655849) (lf 123710025195735) (lf 12483354682)) (node (lf 6375858207) (lf 125907840344261) (lf 62129454243941) (lf 123156577386536)) (node (lf 125906229436549) (lf 1695943) (lf 974947) (lf 1597519)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447494) (lf 14295916691) (lf 2023543)) (node (lf 14027071633) (lf 3959873587) (lf 6376087635) (lf 3227913)) (node (lf 3246879172297385738248) (lf 102816351084699) (lf 8302034753247350751392) (lf 17046757502)) (node (lf 10805813401) (lf 3837319128084159971396) (lf 128108608659625) (lf 17047060606))) (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 990909030104334484) (lf 8523849851)) (node (lf 46731190509587) (lf 252230719546621972) (lf 51132995575837) (lf 3326269)) (node (lf 50031738707987) (lf 69823216672799) (lf 15772442787) (lf 10201464856)) (node (lf 12013838499) (lf 1695949) (lf 62129722712165) (lf 102266795671606))) (node (node (node (lf 110512261111941) (lf 139653010145376) (lf 110512261111941) (lf 110512261111941)) (lf 1062946280693907596) (lf 48934106603593) (lf 563017030879117372)) (node (lf 86321931657349) (lf 4353710855362368028694) (lf 121510330736797) (lf 3285391)) (node (lf 3394471143134332092428) (lf 1728707) (lf 4353927054535982596134) (lf 138548935098396)) (node (lf 99517413499043) (lf 14832738501) (lf 1957999) (lf 12482895930))) (node (node (lf 927837191354318982) (lf 1071953480082866342) (lf 6510288921) (lf 1040509)) (node (lf 47832447000599) (lf 3825639449) (lf 140202833862815) (lf 1105999)) (node (lf 10671579287) (lf 125907571875973) (lf 62129454243913) (lf 139649252048936)) (node (lf 30239321546787) (lf 62127843418185) (lf 1007699) (lf 15033172035))))) (node (node (node (node (node (lf 1204357) (lf 917571) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 123709085556881) (lf 2056439)) (node (lf 5435957257) (lf 11879702701) (lf 123709622509769) (lf 1024097)) (node (lf 118209782161559) (lf 12416639129) (lf 9371954918371161129118) (lf 14362402902)) (node (lf 18144022470681) (lf 8412670172895966150788) (lf 7584161893) (lf 1597612))) (node (node (node (lf 13221568645) (lf 14228774996) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 51132995625029) (lf 8523800631)) (node (lf 10403094675) (lf 12148170915) (lf 16846151899) (lf 3260687)) (node (lf 88520954929289) (lf 1126002723126591642) (lf 1859683) (lf 100065759117336)) (node (lf 10805780625) (lf 114912455614661) (lf 128108541313192) (lf 109963242962996))) (node (node (node (lf 1122313) (lf 139652204838996) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 4353827965996922093590) (lf 16980599019)) (node (lf 29138736029701) (lf 101167217918116) (lf 123709890977949) (lf 3342661)) (node (lf 102814874558611) (lf 1507488) (lf 486445941139456036) (lf 98966515908636)) (node (lf 29139809902627) (lf 1794243) (lf 139104127639781) (lf 116560447045686))) (node (node (node (lf 7379382255801213173892) (lf 15435956326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 5973401673) (lf 16980476124)) (node (lf 117110136316053) (lf 1107986675685179542) (lf 9298154428528259072156) (lf 10470088732)) (node (lf 990879889489084556) (lf 55530236715013) (lf 131407143297191) (lf 102265856147496)) (node (lf 125905692598437) (lf 15906480269) (lf 140203773485287) (lf 125356808634426)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1728595) (lf 2056419)) (node (lf 9731940489) (lf 11879653521) (lf 123709622493337) (lf 3219847)) (node (lf 6715326495144419672198) (lf 101716973658265) (lf 3579091739248066953248) (lf 15301927012)) (node (lf 10625756950164884652048) (lf 98531217785703672605851654) (lf 7047258153) (lf 14228488276))) (node (node (node (lf 11074183301) (lf 917583) (lf 11074183301) (lf 11074183301)) (lf 3837174995301750308872) (lf 396363501956268052) (lf 17114783975)) (node (lf 12013723795) (lf 12282388627) (lf 53332555817045) (lf 3178789)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 7181492323) (lf 109961363914776)) (node (lf 8264866511433774596240) (lf 8560262142083443769540) (lf 16040960235) (lf 117659824472116))) (node (node (node (lf 40133852274697) (lf 14362214486) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 46732801187861) (lf 101167217803412) (lf 123709890928845) (lf 3195211)) (node (lf 981871590655615122) (lf 1597507) (lf 1062977070778040516) (lf 13892812828)) (node (lf 55528894308389) (lf 1679437) (lf 139104127590573) (lf 126456051843126))) (node (node (node (lf 95118293049477) (lf 17046683760) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 6510288981) (lf 140204578824415)) (node (lf 117110136283269) (lf 31339772813337) (lf 69825498701911) (lf 12080701492)) (node (lf 4228128799) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 13892911144)) (node (lf 99517413499013) (lf 778319) (lf 1076488969238724782) (lf 139650460008506)))) (node (node (node (node (lf 873787397950718084) (lf 117661166649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 5839151123) (lf 1859763)) (node (lf 11879456905) (lf 3959857203) (lf 1008925627905540248) (lf 3326211)) (node (lf 1253401) (lf 34638710399019) (lf 123709890961617) (lf 16912449543)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 62129453998121) (lf 15436447846))) (node (node (node (lf 73735) (lf 17046683727) (lf 73735) (lf 73735)) (lf 97318121808009) (lf 990910679573217476) (lf 16577781943)) (node (lf 15944596496403) (lf 33538661720085) (lf 68725987057749) (lf 3244337)) (node (lf 7969822190145161576584) (lf 34638576148511) (lf 15369789603) (lf 117657945423896)) (node (lf 3615787041520735256611) (lf 8560262142083443769480) (lf 16040943787) (lf 12080513076))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 9076798002144061472918) (lf 2072701)) (node (lf 99516339626131) (lf 4353710855362368127014) (lf 123709890863261) (lf 3277149)) (node (lf 51131384569883) (lf 811075) (lf 1062977070777794724) (lf 125354795368476)) (node (lf 95119098552483) (lf 14832771277) (lf 1067481769849749676) (lf 12482797626))) (node (node (lf 1302673) (lf 11745452199) (lf 5973385241) (lf 140204511707358)) (node (lf 1237015) (lf 3825655833) (lf 140202833862875) (lf 1105987)) (node (lf 10805829787) (lf 112713432342661) (lf 7047274597) (lf 126455112319016)) (node (lf 8412490009117514285188) (lf 1827023) (lf 974931) (lf 14228676692)))) (node (node (node (node (lf 2483200005) (lf 13422690376) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 14698602707) (lf 1040503)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 14967087323) (lf 3244301)) (node (lf 3246879176145877778440) (lf 102816283967642) (lf 1013431976714764448) (lf 85772107743256)) (node (lf 123705863938201) (lf 3246987285079943315464) (lf 128108608430249) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 990910679573102740) (lf 8389615675)) (node (lf 46732801122323) (lf 270245118056103956) (lf 68725718556701) (lf 3211583)) (node (lf 10404369013426501156891) (lf 11732696719070832476190) (lf 1876069) (lf 138548666662936)) (node (lf 11476983971) (lf 1679555) (lf 68726792478821) (lf 12214362166))) (node (node (node (lf 92919001391241) (lf 126459138850916) (lf 92919001391241) (lf 92919001391241)) (lf 1062944631225090188) (lf 5973401685) (lf 139105000063196)) (node (lf 99516339658901) (lf 828762948696850582) (lf 139103053717661) (lf 3252619)) (node (lf 88521223397525) (lf 1859779) (lf 4353900032388126785574) (lf 139648446742556)) (node (lf 125905692565667) (lf 15906480325) (lf 62129856929895) (lf 13893058618))) (node (node (lf 1187857) (lf 1450033) (lf 5973286937) (lf 1040497)) (node (lf 47832446984211) (lf 3825541145) (lf 140202699612375) (lf 1695879)) (node (lf 14966579355) (lf 125908377247941) (lf 62129454243881) (lf 12081004596)) (node (lf 56627600613411) (lf 62128917192777) (lf 811091) (lf 15033983072))))) (node (node (node (node (node (lf 1335429) (lf 1597552) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 123709085524113) (lf 2023651)) (node (lf 3288604689) (lf 11879702697) (lf 123709622509721) (lf 925793)) (node (lf 100615985488019) (lf 101717107875993) (lf 9371950412022486253726) (lf 15033171975)) (node (lf 18143888220177) (lf 1630279) (lf 62129454227529) (lf 13423181896))) (node (node (node (lf 10000375941) (lf 14362001487) (lf 10000375941) (lf 10000375941)) (lf 3837174995301750325284) (lf 46734814781461) (lf 7986798679)) (node (lf 12013707411) (lf 12148170899) (lf 14967070875) (lf 3326223)) (node (lf 119307817394327) (lf 33539064504349) (lf 6913040483) (lf 102264782405656)) (node (lf 123705863905425) (lf 128107668906183) (lf 128108407095464) (lf 12080242740))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 4353854988144777674774) (lf 16980599003)) (node (lf 46730922074117) (lf 101167217918100) (lf 139103053766869) (lf 3211591)) (node (lf 120407060603027) (lf 1441952) (lf 468429893160960036) (lf 100066027552796)) (node (lf 55528088969251) (lf 1925315) (lf 130307900350637) (lf 117659958689846))) (node (node (node (lf 7379454313395251101828) (lf 138553901154406) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243499) (lf 48934106505241) (lf 2089087)) (node (lf 99516339626117) (lf 1107986125593821334) (lf 9298167940976408625308) (lf 11275395112)) (node (lf 990878240020267148) (lf 55531042086981) (lf 9076870068535266394310) (lf 11274838056)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 140203773485231) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 5839167571) (lf 2056403)) (node (lf 10805715085) (lf 797232803100295312) (lf 119311307448473) (lf 3227907)) (node (lf 7895918115861830975622) (lf 12416524441) (lf 123710025212113) (lf 15436144742)) (node (lf 10805829789) (lf 98531217821735768159698950) (lf 57731139051561) (lf 14362706006))) (node (node (node (lf 13221666949) (lf 1695856) (lf 13221666949) (lf 13221666949)) (lf 97318121824421) (lf 414377900465750036) (lf 17114783959)) (node (lf 12013756563) (lf 12550824099) (lf 68725718605909) (lf 3211559)) (node (lf 7969714099905612644488) (lf 1423205656064114740) (lf 6913024035) (lf 10201194520)) (node (lf 1335331) (lf 7969930299079227113608) (lf 15906726115) (lf 123157382692916))) (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578930204834) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 46732801122309) (lf 1499191) (lf 139103322218709) (lf 3244363)) (node (lf 981886983818403986) (lf 565315) (lf 1062977070778040484) (lf 116558702215196)) (node (lf 55528088969221) (lf 6241755205) (lf 130307497500845) (lf 12214730806))) (node (node (node (lf 112711552966797) (lf 139654889193596) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 53332287332377) (lf 1148555360443678942)) (node (lf 6641530511650192507012) (lf 3825655861) (lf 105785658228184424664121374) (lf 12214919222)) (node (lf 6375612447) (lf 97926681115943859833552900) (lf 9076870067985174806694) (lf 116559507521576)) (node (lf 125906229502117) (lf 909391) (lf 1144045712696787118) (lf 13422362691)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 6715398561535624495238) (lf 14430150867) (lf 1728691)) (node (lf 14026940553) (lf 3557187619) (lf 1008925627771322520) (lf 3350935)) (node (lf 48929945346057) (lf 67624059232283) (lf 123709890896033) (lf 16912539772)) (node (lf 15100813471) (lf 8486466157489704943750) (lf 7047028777) (lf 1409136))) (node (node (node (lf 188423) (lf 17047347326) (lf 188423) (lf 188423)) (lf 128104984289445) (lf 990910679573217428) (lf 16577650871)) (node (lf 29138736029715) (lf 270246767524986916) (lf 53332555767837) (lf 3178813)) (node (lf 7969822190145161560200) (lf 69823216705591) (lf 15772475619) (lf 123155503644696)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 9224444023324234498218) (lf 138550545711156))) (node (node (node (lf 92919001325701) (lf 15033303136) (lf 92919001325701) (lf 92919001325701)) (lf 130304007577765) (lf 9076798001593970114710) (lf 68727732019293)) (node (lf 117108525670547) (lf 4353710855362368126998) (lf 139103322218653) (lf 3211615)) (node (lf 33537319477269) (lf 1614019) (lf 1892455) (lf 126454307012636)) (node (lf 99517145063587) (lf 15906513101) (lf 1135037413930401964) (lf 13087752250))) (node (node (lf 1433745) (lf 16040452267) (lf 6510288969) (lf 140204243271902)) (node (lf 30238247673875) (lf 31339638497305) (lf 140202833862871) (lf 1597575)) (node (lf 10805829783) (lf 125908377215173) (lf 57731273498665) (lf 11275206696)) (node (lf 8412526040113556504708) (lf 1958095) (lf 974899) (lf 14362001475)))) (node (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 14430134419) (lf 974951)) (node (lf 1204243) (lf 3691405331) (lf 14832853203) (lf 3162383)) (node (lf 3246879176145877762056) (lf 137451504287914) (lf 1013431976714698912) (lf 92369177608216)) (node (lf 10805813393) (lf 3837319124235667931144) (lf 128108474212521) (lf 102266661453876))) (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 1761367) (lf 8523833451)) (node (lf 15944596496389) (lf 270246767524872212) (lf 105181121531399715726917660) (lf 3277119)) (node (lf 87421711769747) (lf 12416589985) (lf 55531981545509) (lf 139648178307096)) (node (lf 12013854883) (lf 1794253) (lf 68727060930661) (lf 13087719478))) (node (node (node (lf 110511187435657) (lf 15301738596) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693858444) (lf 48934106603545) (lf 16980590828)) (node (lf 117108525703317) (lf 1107986675685277862) (lf 139103053652125) (lf 3187075)) (node (lf 121506572230805) (lf 1613893) (lf 4353927054535982366758) (lf 11544100904)) (node (lf 125906229436579) (lf 13758931085) (lf 62129856929839) (lf 116560715481146))) (node (node (lf 1140957193) (lf 62125695688745) (lf 123709622509781) (lf 1040481)) (node (lf 87421443301523) (lf 12416639157) (lf 140202699612319) (lf 14227767303)) (node (lf 14966579351) (lf 125908377182341) (lf 7047274569) (lf 12215222326)) (node (lf 30239724216359) (lf 53331750363153) (lf 811059) (lf 15301640259))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c4b785fd05aa06d418a831902b1112e321899f10c61634094827d06850ede41b880f12f504a6321899f10c6070c15e86390c921fb4407883712320f341168227025204ee4068719106a0bfc18587d30e7e0a6c31181ff03f6012c023896f05ae0cd403986a10d1a1a2c36680010172104c050813b0c0614a41dc41298c86203c41b8919057a26a40e1899f10c6089c0fc822d008a266c410871b0c8a18443068605058e00b42d186d107ba0ec41db844b134e0e5c0948569069609cc2f7444b8c2218141c8844b10d20b8c4af87d28da302cc321880f106e246415e89a91336208421186450da219944b284ab07b6216c1d883b708da26ac4288489072226924d4c3d707aa19922d1c2bd0c220b1c05986430386267c11381f9133620844078837123219144d4888901ba216c3ae846d096e168c42889ab881e10aa2d1c643043e20dc2d149a98c8607e44cf821f1336208441b85a3134d269643489a501e1168e32286430c1a18142d183910ade17bc1398342934f190c39f8475057a184416380b30c0a214416f87d301f604640c18344933f0af4321899b1042203c41b89190c1a172c1b9899e934b184430281f904021f4c17f82e301460b1a4d1c1e906120b124d0c1ef0595266e321880f106e24644cd88630b960af4306866507b6267e2a981ef0f352676061898a9337162c321847106c20af440788371232266c3cd86110ba20b2c33280b3095610c24cdc47106c2190c407883712320f344068719106a19140e180cb0a921d742dc86d0933307843cd469182120b8a347c6230fa5032e4c68547019602ec2fe85290a560004214868f09621a44367c6cf0771265e2dc8995895619924c9c40f085126462938542931f0414229450b8a1604624c6c5470bfa10b24c5c1891313013c08f49738c3e21a215ec643101e20dc48c897f0c8625cc15e4987819210b215ec6430f720af442889870c921fb414a875d064e21f24c3c6430c22181417482ef05f61f4c39f8985820a0b824c1c42b096e216a4c0c2fb10ef032415d42bd8c86203c41b8645057a03343ae88770cca190c407883712fe24621f2c19b0cca0f940b442bd8c86203c41b8919057a25fe2e8879a857b103c22e82bd085925f60928238857b190c32487ed052a19144078837123225f420786210579222644481a90922246a4bec837101e0c9c3ae897b8f3625e643b89778ba2199215ec35f0c72183430182bd038614fc2a988628417082c16f497586fa154a4b9c80f0c8a20dc368c8770cc91a4e1dc86930da125c6037825e92df0a6c07b80f90c460004345868d0d4201cc199c1ff06660b524b6c60f06e2120421a425184ea06f4128496b86f615424b4c0f50231069e4a581eb047e153c2a883dd004a0e020cac195034d259e17482f305f20bf43e987b90e7e0a8408282e292cb199432f86451111229631488a492c70a4c4b0c2ef0571257e2bb8201044d257606482be92b70aa4190495987c216c41e54957814a2556251814c8db70694146887e8d7f193c305862d063e0c84125817d0bda19d2352c6a50db61afa4a9c1eb047d25460bc809900f5253e1be8434929b14c41bb85990aa1252e0f5837f0aa1252620e844c928f040c03d494581c610e24a1c05906f20eca4a0c09904e601ea49fc5270a8924f61cb859d072524ee1c889010c2615aa49cc40f088524de312833705ad24d60d4834a833b12440ce4933848a0c7a498c3770a9924be1c88456925b1b341dc492b89f619ca494c4f7124f18bc3394925828201ea491c60f08a1248626e8417086d06760ce812e923f05d4190491d8c86198248dc4030a45246632286470795245e12081b704852456107807a922714c42a6491183b60b2a487c1db058924362dc84ab0cb9242e0f082c4921318c4170490787ba0f6c32e49058c861972481c5cd0cb924061c8863308a523fe302832091fb0ddc2a848fb84160aac17148f98c6219c247bc01506ae0d641d948f5841e23ce16e860b05c923c6143820f048123be143807a91db075c16248eb854a0b12474c419086d223e32f86650c8a223a46ac6130a6a235421c48e78c5e1142472c3910ad5238e15388e181a20b1a46fc28903c20c2411c48dd85121e5a46dc5cd0cbd236624780d30265235e25b846d08611fd63fa801491ab034c00a48d38fae1bcc00a48d18c5e19ba467c6150aa1233629d8618919705f40a648c980e60ee435086e10d99231e26e8660918b190c32f48c3882e114a460c2a701b20b1a45fc5310b3615a245ec17b0156043245dc41708a122e62dc865e916f08042ad48b589aa13141e548b388d22052458c417089922be069841b086d22b615182c4834f069c03d48ab81d60b2a454c6290ab617fc16c46a78d961a5e03986970d4d229e0cb81ab00f5229610082d49147073415b48a1852a0ae244fc3090685227621086189137001400781f491330004039868b0dc21a8244bc0010d221a3a44ac295056d224e20e845691230a4c15c488f898e13641e5488d81ea0b5a445c29305de0aea444c4c309a60f2a443c0b30595221600083b90d1e1b743674883899e1972440c3c909c921fe187834a90fb033415c487b8c9619341e5487983460d1a1e3c3c7002921de26584df079521d6221860105ad21ce1bb843490e321c442e857910bd21c62c2857510c9) (ReplayFast.packedGroup 6 0x195421189eb0cf627ec271834905d20c0c4f98631114613941ea89fd09561c724fec45908ba11d429084f70e691c763a4871d13e30324368471d8e3a27c439349f38cf627ca4fdc3bb09c60aa41a384a113f2229c272824507c20f8c12d49e188ea27824fcc03f00821c6c31882e693ef26fc339820f13eb184416f49f38ef61fb43ae82f913e3033440649ef801600fc001803d01e604b24f5c6550846271c4f549ed8d0627a24f5c305069521ee03589d910f20a1414589eb09aa21ea495c2fb05f21c7a43dc6830e2601ec403867b10da18c443d892a937726ec03d82a9007e010416e49bb8fba26ea4f5c683105d27a633d886c93cf018409b424b8ca2092c18f49e581920ae24f1c68510ad2786064871893bf073442f406b8d0601aa4edc6510b5a16c44ed867080d701ac3cb48b58cf61e6a035c9d900d61a0c33d88b50f9e0bbc14989df0e9221f43ac4749865a0ca43a449df8caa108c1dd89df050a0a2c389886d114e11524efc65508460eec389886d0c9e0d1c28888a70ce609144edc60b063d22d641787cf13b6068c177829310f20a2414587e90e26201c436877713a60ca445a864b09f60adc19286730cea070c42f86070c5a16b42d2854e93bb0ca419249db93b60fdc1fa8675106d276e0d18879050a0a2c389886d08ab11544e949d98d0a1f8634188568faf20343f146ab80e61a7c36f86aa8d7f179433844558c9e1afc495419d8fae06743f0444f840217842af43c3889e182422a43bb87760f0c27246a5867a1a940394323848a0c76191861106391a3e30e868e93af11b423a8736938b07343c9496385262292250c4a109460c823e3c6210c461f1a492c2ef05f61c921c2c357070901ae341806b0f9d248e207845d019a10aa035c68300d61e5a46ec62f1147128424e86728a2f0cb415b451582a61392287c0cd12c5067624289c480d701ac33d86830d0a12ac32a886d10ae217c28a819d1356145c426419d8d061c4c403882f0d0a215c33d886d019a03243ac873b09aa13140d1887b079606743f48329064a1ddc46e887e864b0a4c17788a2833b092c43c8323050a0a2c492406b8cf61a0c34284ab10da215c417880700d6143c1ea819d10f616e42e386730cea0f2c305862d094613142f6875904ee0cb4192865b0c7a1fa2035c6550d061a1433d886d10ae14542558517109a103c03584910e760276064842a80d7195421186850cf61a0c28b884d10da215c28a8713105e12ac491873b138e148427d89ab019a1d644e9805f00d60a2c04e49d380f626c61428346924703244d545178d06201c417868510ae19ec436829305de12144e281a903461cec3ac80c9139d1456403882f0846116422e8475109a1cec4e389c48757248c339419d900e20bc14982ef0c4612ac28b85150a1e0f544e2887b109a19cc207845d0c0e18b443289b10b3e0eac4d587770166033406482010eb21cec4e9819c936326c42a649d5872211324e9c0f505b12746207845d0851273e19682b8939b073415d49cb8bfa109c2a349c9865a21f248ac2e105be040c48a49c7833606a4271449f893e127422649738c3a25ca4e2c62f09ee14841ea887b0ce5270e17782f90ec527061fb83f50ce923be14688ee937f18c433a867307ee18442d982df042617b233bc105026919d633b86050ce922061e0888089cf103c22244e389ce0efc271495380b6254a4dec0f508a126ee379807a937316d412649b788e226324dac24703810666035819902d11a2636f8689000126ce07d811a93630d7c21449af81ee046a34dc6dd0d3526b631685390c312566307835b0cc2197c24f895891eb0c0c47a49a985120d0a368c6d105711b4e18482cc87731b4c1dc49a781820ae24d2c2a30595267e0fc82e693370a4c16c49998c1210d24c5c0c113070c9c15c497f882e120421b497b898e12a24bcc3ff074125c621c8617059525be16489678c2e10e24b2c0c1023d246617d80c9023d228630282de912b01841d944b5896a10aa447c5fb0855222607c80f7113121a614982ba901b0ca445047d387fa0e8a38cc2bb0da3180421546cd81f618ac16b46a185160a1403d468d88f2262a2f7c0fb0231168e17d889488971a8403943b78c8620dc40780cb108a24644bf888e863303941634315839a030415d42bd8c1e148c1e98434844b0a3c1a3422382fa05420dac5d112e1056610982de8197190c15e861101961dec1848999058904ee308860501a3028c17040cb857a184406582e9058a0b1c01680b30c86266c410880f106e246438d86450c0a0bf439f80dd01a21d7400a81b712ce214422e840f1112260a094c4b70855032e15e8643133e218c2c6880f106e24641e686490fda203438c88350c8a18e430880cb05960b1405982ff06161f4c39f8475025204ec0e7879b0ba225e40e3875d02b206244b2885a82b3047c08c804b12dd04ee116813b044d04a615e8643133e218c30880cb058a0c2c39f82ff0fa60b2c059880f106e246432487ed101a1c6441a86450252216c0ac83b70eb9056623a818911ae047c1b4822502b104a641b880f0369032e15e8643133e218c2c6880f106e24641e686490fda203438c88350c8a070c094844b05fe0c2c3e9873f08ea0edc3ae80cb06d2056442d81b592fe25920acc0c308ea188c14d8189096e047c08c842b0446)) (q (ReplayFast.packedGroup 6 0x4400a4a3f947e1e5a49cc621127129563be85d10b921ea219cc33b0672112a529c5b90b9a1f94528c1cd09c5293e0e38544949b0a8417f82c4949705c408c4a49839a222a503c7310c8a191c50344bf8d2612fa00dc227003608aa2efc68b112e112c2ef86ce948f013c11449f393e60a6c3de4a458a5e1572521c037006a0472520c2a105fe0b1a51fc5cd10bd28f6023811e8dab0d6c1ae86188d2710ac1e7842c897f1a4c36a84be946f214c0f787908d570d4c1a7842c831b1aac0c649f386a627ca3b6c76d146d28ee0f682cc947317043674a378012004c00886de946b16ec294854494671044256842a946319142e286628e1b00243864a2f896210aa4cec0091339285601b80350235141628284528f531ea450a47c38b5a17b237ec7c30026002400886fc8a0b042c282844c825311bc0618128945b003c00380f0945707bc1624a2986be151a139c2730bd9289e1b08546944b12b425983b894471a54354838c944318a410085770a4e157250fc0c905e20aea50ec58f06c22632469c00911a5286e025818b023d1656027859504592866178811f0232012c44440a1882603dc0504a0f8012283a50bc41308552856009801100121bb24dcc7dd137128461528700937328444dc4a13854e0354163445187861144021841d083e004c1ad49fd8b1e27f2508c6610cca191432385d10011283e00880130db9283603183ae8c4b0cdc312829b05e223c44a882d4940f004c00886e29373198433286450c8e1744469c0130022234a4cec01300221b92386c0130e1925460ff895092f71c24274867292a307ec444494186c610c2353c3eb0d4e0e3a49fc5b90a8924ce2a8854f07ba019a147c075051d24b631282d491ff18b42f28566916705ec055811290ff183c21b480f8ff620a4383889885bb179429b85b6848f0c1416e8341050a1a84081824685bb0a2443f424785520b7417086050c6a0c7c123821884970ac412580109017106c21a48078e7e11ec42d48038e0a11ec37148018e7e11f441047fd8ffa22cc39647fd88ca11f439a47f98786114431983948feb14cc30c47f387c20f7421d47f185521efe327831e8f47193c1904769850a0a2c3b447858c1623fa3b4c07b02820c723a5c60f08711d0630b843a8e571d040e687548e1f0a4c16b470d80221bea0cec7dd03391c263158940802b1c4c00a47058e121fe2380c7170fe51b8e371872a8dfb1bbc3df46ed8dda1e8a37dc7010fe91be638287f08def1c3c3c246e58dca1d2a373c70d0ed11b8638d86e08dbf1b9c36f46dd8dd61b72364c6f90d911bd6323893e87e70fcc49943cb8dfa0f2a360c6fb0d810d660218358869b1bd41a6439787e60e5a1c9c3f307250e561f98394871f0fac1c7438d87d60e321c5c3eb07150e3e1a8838e871b0d441c6438b86a20e2a1e5c6f70795004e00983ca801300241e5401180220f2a00ac80700291fe63fe80148fe7202c00a472b8e5600523dfc7bf00291e8e3d180148fe31fe400a4785900600523a5c74b00291da640080148dc3203c00a46df8ed2005236ec78500291b263f880148d831fcc00a43c5878a00521acc35900290d361a6801486b70d6c00a43bd877a00521abc35700290d761ae801480031b0400046bb8d821aea354c6dd0d911a8e370892c8d171b8434540738dbe01ca34fc6df0d5101ce34f80728d2b1a8c03940018d2a000248ac3071229222601b8888834f00240d3446b88d626724a1c45d135523561ae88d49283117c503491988ea246215ec4cd057924ee319893a87cb137c1f2493f883225ea49ec48f128524de2ba893e92670d6449e4911855224ca487c2a5122123c614d893689e30c0c478420980720822103c039040d0db61a7836c89df0fb4278440987da13ba1b7c34f06dd0dae1a7836a80a700d40294051806a01421c7c03b071d0e3601d838c871700ec1c543f787ee25021fac3f512a10e06152890e80cf0d5c1c0403d807a019a031c03d00c5019601e806487e30fc4204440b87e2102a087c03f021d044e01f8112821b00fc0864111807e044210dc0410435086602082188bdb0fdc2f642178082085a10ec041043914161fa850487070d5c1c145eb87ee17aa283c3f50a0d140e1fa8502872f0d641cb439386b20e4a1cac3590729255e13b89b882bf057c4ab48bd807e22f2505c5270ab5282627b851c940f103c07d8442912b0e4444a487d852621f2502c4130c05280e07d82d89403181c2a949ff842209ea345c68b000127f61b0839e93f7080411449f386aa180a4f8c5e1116d27be2c6859310bd0e6e1b0839a93d70d842a449bb88da1c6243dc5ff0a891c7608482e089c7151422ac5ff05750eee123831e867f194418f41c184920702035c06b04b71a0c3cb406b80d612ac43d825b05121c74495833f0e921a0c39d847513e10cfe12d86550846138c142828b07760c4c22a8197067e26ea4e3c63702160b8222ac6550846138c12d828505160eec34189ed0e26115238ec2b308461954271825b050a271c14583bb060a27bc03d810313da18c427d84e59212184433943e3860a0d1212dc65508460eec27184ab13d619ec4fd87490e3a14444fe89f30c6219d433988a30c2213944fc83e107c6229c13b825a93fb0c0c4fe86310ce618444fc82df041e229a4fec73f08ea032417d86d08e3b) (q (ReplayFast.packedGroup 6 0x2cf641b8009167929c6208841300021b2c1dc838b14e12bfe025804715fd2d1e2558428968b025c0314b4386ee10e25a0c5c90cbd118e07d8463140d2bf61008afc967f13042668012967b20dc00980110dc12b761e983f08af715ec1c48add08892cee303854e9673084c31a8acc966f0aa416f40ab8c6e02aa472c6350426167459b88e492a7167c4a94b378c2a181c0ac4acd8b362b3259ac2fb0ec1271e32285c50cbd1f6e0e487da8727010c1c9423f938e01ea04ac09500ca08fa599c2a916490d7621a8437005e028c1ae4b3189be1992597c61708992cb617d82f50f392cae1a18345050e2c3a594c00700422bb401782430aa209c4298821c87ff0ffc1d14b27855a043a1edc439086e0f6c1c142e3807e01041714b25841e0b7a105c2ab04152c8e20d80a308752a2e54584449643084c171417b8f320ca43be40ab815605ea58fc1eb048523b615288ec963b12ac3304b1b87220eca58cc437086a03641ab4b178b6209322b9c5270ae61512083c2ad020e01ea176c7cf05da1ed2083c10705c105ee0bd810e874f15a41d3856e961b037c247843c960b13d43268672807b00f409a4aef8262008409a45638ac60e52564c4bd13552ace1558358952b163c55940958476025411f4a89819a03043994691855a1a424cec53103d607641ac856a8e9b1d344ce4a538d0e19f442d456d8c6616741c8856c9377013c23c811e91d7077c47548e1854e0c2c47044218842029425449b98022002407749b786f225c249fcb0505b124d60e68299016e0aea469c42d0fbb17f42a147db8a8220cc208842c833b06743f186870fd114a62948a8885cb0c3c146828700f6040c172472782022362379c1050c6e120c461419d833a0bec39381a905d20d12378c62d16350676589819d0b0a1fa20cec19d0e4e1bc423a8b18833b06743c0830f051224d2378c0c10de607240e8878115921f7c4dc87dd0de21f543ed84ab09a6130c215843111a6104c208836715dd1bce15d86f30bfe18043ef8545132e10aa0cec19d0e4e03043b281cd05f2163415f832d0fd6030417c86f30f021f7c4f084ab14a61992361c93f110506763b2819d0fb21b0c3ef8b0d136d251e31a8946936f1bcc3f546c3839a16340668361136d06760e682f9033a1f8c34287eb152a1b0c4dd4a95833a1f8c34287eb096e26ee37987de88ab10d421b835f016611542a346f395921e02361c0cd13750dae34486c306d5067624881a90fba1bcc58b832d0f021fac56487df019a0674291851d080e1fa454a867d0fd9067656487df035212ac4a1819d0fda19f43f44b1b8bd219c258bcb0d0fd62c5c58cc7df099e298258bc1cd05f2033415f4b15860e040c09a4b13961a1faa588c1c9112d2c3e0cf818f00f513963188345068613941fb4b0d8d061fa2585c8a5040217fc2ad4b0987121102583c0c31355062e0c5811c913307fc0fd8898960b088408d410d82fe0432581c1c30aa12c0606484b495fb18a407d846707122bf256ac2f115a92bfe552844a95fb0b64300844495f716f40e3888495f318a407d838909cd2bde08d8af58172031c34546098c1210e2272c17702f21392575c18f15d52ace1b08ab295e712ac2154af18b1207341134aef8b522212576c021005a08fa575c6a106852ba6331860d0a9d2b9e229844d02fe2b96051810c95c70e242af406780ce153251cc40f088116ee2dd8a3895c3105c21a4adf81ea0f0a56ec5fd0ab12b6e263843695b30de44a24ad781821a3256ac6010bea29ba033c03100cd2b4e32384c70cc12b3e146834a956703245594ac9959e26e42e48ac895a3191c3304acf8cbe19943228ac98fba131c5644ac383ba07c41e3496f859225bc15382a515852b36298856a9597185c21b4ac989b2234a563c1e90da52b16247843895870dfc1ab427984f219c2560c5f5081e104c2ae8abf8d161b1c1c54abd83a20aea55dc2af07752ae6158814506412ade01680f0956b0aa41704ab385ee073422a81cd0a8d2ac60bb810c955f10dc556c02f070506fe30586150ace15bc2ce81bf042d2aae26084f50a392aa602380bf023d251e18282df05c208544a34aa785560ab41ab4aa5853a0a7c3454aa386ee154430984389543183c2264a9f84f2085a54ec1ef119e28aa54dc2c7059a0a9c15281ef153307cc36e41098212107c4804a9781aa0b2a4d5c45f13552a5627d89d2896b11bc25a4a9385360cdc4524a9188420a9c30c4a8f808e046a1b6c6c506d909ae1358265044d2a36294854286670a6c1994335853603e419a4a8b8bfa1572535c68914d52a26367852b112d29d627b8a74950f0da40e7898c950b0b2c15382a500292a0e043811e950310442144a7f809e0e7a409c47d102529f63a980d501ce1c1253dc04f074129e6478879a94ef0d4c1a78428949f14ac5274a158a6216642a746ab942a1aac4644a75890a1472539c0cb0cc124be319892e94e317742ac46b18d620a0a537c2d512a20b5a536c689045a29ae35681d294d313dc28f4a678a6a154a532c047039e08b2019c06d0065298e11681b10455281e0c48118866b0cd416b48338b8216ec2a083b90002104c05c842c904b20cc009800900221c02386c8250e191cc632386450e6200245034a6193721e0252fc04b030e047a52ec79714b7174452b4a598b96295e41780130012) (ReplayFast.packedGroup 6 0x190c02286850ea617643f140458c422164427875b08f62594022804f103e16642408b1a93b327641ae83150c9e17dc5d4868510a61f8c0e68bb586520ada5d4c35d062a201e321880697272e4c43349d986ba0c54325864d0c86183c30689d91376054c41284db087603a406b870112ea1e6218ac31510762e9e343884097271a1442a44558c42213218ac31508aa1f824ddc37f06fa21761e587d98022004c1ab44558d0a0c561ae87d9100e17dc46384550ea60c544294455918e115442e875901821a3440e485d8b26217406089cd0d1a206242ec5f313761d542a285b911891156463861f08aa21745c987569243004400980090ded1156463861b174e105c2408391120222c44f780f509fa231c5d3841708f6188c4908189177226ec3aa84d908a92e9e310875110922e4e06089cc8fb30d7431186210c3e17dc30d8bb50fb21f44433884f0eb614c420b80c11752260e4c187ea8fb3188c310861f0c362e9c5c987d8974f241442a88470f9214c420b88f90c3219cc2f282ad055613f40048704920b136440dc5cb12091f6631186210c3e186c5d384170cc2136426387d90eae062440d47d98a622ee4060868d0bb21f045d487d897731d343a38bb78bca23e25d3c75115ae20525c9c6210c3e04541598ba70d0e21942988599126221345078417098e2e4a5d3c855108e105c5c984c7174d2ed6463880790b21416343886a86bb187442d884506ba0edc30e850486bb187442d835d0a0b1a14437435d8c3a18844288115100e216c4b9868f0c360d74410804f12ca231c3ae435d882e0d7424083910c32042428282ab098e2674370455586fa173c2aa49878b32261a4eac48513a92ece05180ee9763187c41f8baf955a21725d6c37908792ea63278ba89757004c3644ba985521862514c5970b262072490c4170be6046405980c1124210e43aa872b14512e9e1c88481082e0ddc5c985990872136426e88ff13712e9601f804308a52a563bc8a95103d139627288f8952b218454a8842808300fc02088f2974718743cd49c18bea20ec4e08852974305c408e4b9f8a6207942a8489389fa224a4e0c47313812e7632188da937707343958b9b10c1206e40d8757018226ea5cdc643118d2db64e2875e821b04342264b5d882e2e4a417c82f16d923be41788ee96b720bc5ae4b3f905e2d6a587c82f167d0b9641782e4937320bc4dc4107905e041a11fc82f047d254e417895295d720bc57549d3905e2c3a4a3c82f128d00264178008802320bc008424b905e092a350c82f0d41114641784508ed320bc3b44013905e004a123c82f048d256641789d2922b20bc48a48a7905e25620cac82f03290dd641788a680f720bc03d405b80b60dd458d4b998ec61f2c3e28aad8192273204ac59b0129267621a802f086d241e21a8437120e2ab204ac531133a069c04a4b978bee10dc5cac0b305752e4e2408872939b17dc4e64b919722218255ac0f515692e460e682f70bee21da5c7c85f171e2072031c09300c52e3e54a8840971b0f2426384da971728fc4354b8986ee10f25c3c8490b9a1e3a26dc8430eb6136c26488249607137426384d90e990d7629c86130722120448088b10a0a00fc24e835c930f17d42fb80c9130e0aec1af8b0293830d844c3483785ea1b32417c82f138220da5c2c0010d952df61968b7c9707226416c431986160c625c0c0cd14912dfe17c8295130502ae16f80ab11e5085e0ef81f308360d6a0dec1bd042d25960c48964930b18dc4c24b7d81820afa028c0510d361a525bdc1ef13492de610082d296ef078c013825e956f293455b8a4096eb0bcc5494b7385d6257a5b8c1cd05d608a24b1c2eb12c52dbe14f80f705b124b614d892c96db137c265801296d70c2447648378cfa20da16dcafd1039086e138821a85a70b6c2fb82d296d3117c5b3c40f16cb03ec2224b638bfe17cc16a4a7794ee02f434549b5841a26d25b0c5b9038615125afc6830ef1277e3bb89df0f6925d60ee85cf12e92d6e2e38b5a96bb17442e4801296b7173c00945898aee16244324b5986e2136c21a41678cbe0f84330408f82c6059c0478070925b0cdc4964b5785460b1a5aac4c709b21bf23edc5cd0c8e198a2cac0c9157a1f6c15d4573818e2a1a1b2c0b9142d08262c9804f0b2a08a42b98549149e09fc1b2868b0d5e08225a4cb490fa12d4e1bf874096a3162c5a7c36108e2234a5a6c04b02392d2e3068672867f16c419f4b498d0a1f2259ac1cb038a225a595c30505c12c2e27b84870a392bfe2e78552958303ec1c749b5855e14e40ea89b494df0bac149862904020b620c5c04b0315262e1a98a6e88f3013423c45d985f6262a050c0b90141174e2e983c10bb124fe178893e94df17f456045df87de177a50fc2f114dd25e61498a1e806b00d457f447988f225e243ac62b10e9226601c889895ab0d4c56a4af98c522c2a472c30311c90d76309835c820f002c083495386062caa1b5c34f06d5141631b8504834f254c0d3493585ee24d24cec59b1339116e22d8af893170a544c540a1853e028257ec2f115f92c963188b24931f18dc4c74a97854e2a5a49cc45d12711a9e01d86a68d2318dc3484a5b85fa2cd252cc5c914b5283e2e28a5885bb192c16e48ff8a6e23fa3c5c78b141d158e020856287e7010c1f9439780860e5a1cac0430729)))) (q (q (ReplayFast.packedGroup 6 0x11630d804500b6187c31184b50bee024c3e684f7060619cc105861102fe08fa2fbc05b096a188c02281150bee186c3bd84f70ede1f7c37b86230c36011425a805b022a1dec27b876f0fbe17dc3ba89a70e8d1f7e27b876f0fbe1f44196877f0e8e0a2443c47df8c8624a23bdc61b0ef61f1a11fcb25047e0dd4567477b84260c0c3b788f305be13ec593477588fe068c2688a088edf084c18189f50ce51bde4f287c48ddf190c337466d88ea204a1f9c56f07e615a21d3c5e50a6e0e9a2b6c5e50a6e15ba02dc0450c3612d430f862300b61f34181820b02fe2e4c224c64309c905fe00580030ded016e311862100b6011408a861b02fe211c3e4821306061a444728817012a270211cc751108505fe311805b096a01142fa861b02fe1f1411c8b010fa108e602d86230c36011425a817f0f8a190c37886230dde1f1c2fa861b0ce61404477807b068e067c094874682ff084c18188f305be00fc30884e48213132c26f86fc80b7016c30f86230f9a011418189a90f29024e30f86211095016e25a8045022a0acc30d81090c4605fc3e4821300b60c0c348809501261f8442c417f8d0a188c25a817f0fa2190c0fbc6610cbe1dfc2e48b5482ff01140848213060623cc01f810b11de0d0a049c303042623cc01f810b11de0b7c308820b00b6105c46389a90b7e19cc1a481ad09fa112404989070472136400481f6821312d402281150c361f1c109830305be23cc30882ad021e05fc339405b8426105c2408109072216742b68ba5089a15ac47f84fd0cda185429c86d500b600223b2c4d90e551d5e109820915991b0e2118b0309b512d630e871b12e61a3c022861b04260c0c59b87ed0bb2254c3ae44058996198218ac41709022d6215ec4c7167908261568ab2808b18742fb861b008a1dec30f86210c461dd43b88763041213dc58289290b7e19d43b686110c86193c2f489f90ef21d941ba8329057a0ae4064876e841301143b98685008a18743bd86230ec6187c3ba87790b7e18843b8861b0c8619cc27e81670ed901160228315080a12d410486c28e071c0c32585e50cdd0826035861b160a082427b89290c961c0c3a8c68310811c0e266847f161e0024008835911610826310820910711b0e02284b5080a0c5430f86c30ea2032441f86830e051d4618a8405139a1d3a381c045096a0c5420286c30e0624a430884f70cea188c30e85e917322e3c4fc837514e91d3e341885e8e0718844248aad10711b0e30d8b05022a0acc10484f71252105c23f86750c9628245d2887f03461d3c4dc42098c46188430f861b160a1f1c38187f7109621242df81cd08d6273406080b70ea2068c3618815041211523a7c60f09ee11fc15e87570bd20dd22dfc64b176d08262df8208880b12d440d864d0c96193c3078315008a04541598807080a01ac3f387df0e1a13544b2874e8fcf1334268847f137626e421c4405808a12d4403881b0c9a192c32786110c46187c18a861d0c36244c06487e7110627e420247e7901a1f9a202c4f70cea17a41ba8a690d06101452b491b80220052489c91309ee19d441f87c50e1a17a44fc840506ea147a489c47f13762b82403c80706292416341884c91071a0c3e7481b862a011425a8929100f1a0c22a4757889a146420183948d871334245891a896b27b418ac0450c360c5425a861f0c421b0c433884f0e2e13dc4948b050cea183c32585e9104a0dd415e89d515290af623f82bc8d87190c49486210bee21240e6858d0d8621dc41c46c38c8617cc36144b5808a0c5430e85f710de218c31081cd10a212d443b8844896b133c20b847f172d0c562fb861b0c3e18843118315096a03243ab86110c86193c325864d0fa2219c42787170fd6209427b86750bd20dd42028a6909aa0ae43ebc3270eb5101620283d707a601ec489810b0ac20b9a3abc6210eae1f5c49486210c3e186c3e3884b11f22c142f2846a8faf134c40d44b58c4212d430786430c961934421884f104a26ec23f84cd086912d631084b50eaf24a442744b59252188430d8839120a220c2e28b0508d7002400880130df10c5630e886f076e236c3cd40458bea17dc02280c9062a11ac58089cf0ea511ae25a8315008a03242fb87570c3e01142358baf08d6011406489d908d61f5c25a446b896a188c310861f0c3611ac42a88470f92216432188f90ce6179427e81670e57004400480130e0911ae25a8315008a03242fb872b08d61d5e321864f13061d6a235c7570eb611ac40f475788ea17d433084ab01391cae02283150e56187c2fa81290ead1cae02284750a62261a25ac315008a18742fa885b02521d7218ac045062a03243f085f509690c5602283150e56201c3218b90900f0114395880708462ec2403c72b008a032440389d9939a2182403c72b062a1f5e02284750192188c31085f50bee186c4e688490f9623e433985e509fa0aec04e8b6d095619942e88b5b00220024373472b862a201c395885911b61e42395c3150a0a236c462866102ce0d762e284cb0f150c5602280c90c3a21bc18a89cd10c50c56022861d0196236c5d1404586ba0c54321804510761a14421404586ba0c5432786430c3e17dc4ec8b93008a2c6c3a4872b0d0a03043eb472b8e560ada58dc35d062a190c4ec864f0fd61d6c4b2c0c116fd01161ae83150c9619344dd89d90c9e) (q (ReplayFast.packedGroup 6 0x2a56255894295030f2c5404411882210aa494c9290c5e059c45184e0950300442e04a4b8eb6135442c491b82fa129c28148cb82da292a228c64b0c9a0024228891a8e8f129c46540e781ce1d1a53bc64f1251238e53b85290a8e2bec2a1406780ce153a186c30d0f2d1ece3d983910f590c3618681e107021f1e47187c7059929de2578a8094eb0d84238858b139e0ad44694a718f2e0b14102c1ed11c629a2101c2d505ae0814101888890bb267421a837110b929a600a81db0f2d29863098539144d126624c89ba947b0a8c4554a3b8ca626ea511ca23086d289e4ce8b18944710d44ce80d706ad285e07680d9002920fe1bb859f11fa20fc5514a1381c62eb2504c03106ad27e620c89bb087a038c1ad8739002527d6071801480ab038c02a49eb81da036437149e18b86150a4ecc84f020a1cf236ac3010c6a2c822e0c00900261b52217c3670b8210ba2fac40f0be91dbe314876e93ab033c53b49cf8b1627aa31dc2fb13c115de31485768beb17d453844bf8c7612fa3b7c2f30edd14a61aa85288fdb0c143f6457b8c4e15ea3b2c1eb165115de2bb876485c70c1c17142e58c6a0b924e6c1cd16e505fe01d817e92eb123c56c41a78c16069a1d3c62d074d21462cd8b9e8fb7132c3ed47398a6a25d2387c0410e1d1afe28488508c83133c39c43df8c5a1afa14cc53d171509d62118b8c80570f7c01541bd84ea06f2085c299057100fe01f810b00f517ee55282d6897f18fc32085fb097d27062e785c70f5126e62a789330b9e171c00449138baa16c448949a78b961e2a4c7c01100122eaa4bbc4d312ed261e0f689a492a71d6c06a89528fbb013c115442f8fba10ba4c1c05d026d25ce0ef81f3002920be1a883550ab1056631a815883af20bc0f081d703ce1b72417c75f03da076c36f425d803e10c20b0c161099620bc5ad824904b9254e4a9875a92cb031c51e495381ce1c02116c04f0b2e08b225fc4bf111d1f361c087cc9293079c0eb8014928b03540738014922b0a9c36e491385460c7a1cec39d074615fc1c749078cc21924530490585420c0448548ff8e62174439048e78b9a2ba2472c66102ce128427048d986ce10c244eca3311092256299854e8db3000436c485188f6275c399421786ee085c4a6484b86ee25c410bc217087120fe07188d49037139c363838c9027238c38247f588322b6a103caaf15c106c60d882068fcb033c55e47cd8ea629f450983b5876a0b323e5c0bd142d1f1e07080148eeb038451d4771856222723b7c2010b02157c454838715bd1d961008a0a8cf301d403841cf839e19e23abc1df15311d1e0f682ca80670164019473f8c162cba39cc4c70ec91cd63228b40807300dc01c82d287071924330402b80560e0a38fcb85071911560a484548e0715ac2b381b7153d19e61b4854687b71e4c1b0878686f70f6c018843880670dec0f880328c3b236407183588c3701841bb859f07650d76330816706ba197a1b5c3d106d5082630b8209131d15b60eb81e70e0913b62938a26896b12dc49144558996058a1e9c1db076b07b438241f789da24e20cac19d0fc905fe1f58a22812719ec3db405b968e198a022c6490cbd010e06c80ed0da9010602180930c3e188c3e680450e7204144b9861b060a2cac020861100b623d41da405b8c3e010c31187cd008a1ce404981050c3625cc59583050556184447982790431010e31180450c36187402d817f00861f1c392876309ee121c0fb830f0352282429083d5159e0fc2021c61b0c3a05fc021819509ee1dba0cac0430c3a1884022861b0e6a0c1c40386db0082040c25a404382fe016c30e8621008a186c38f8771020a13dc24388e70c1e06543bb804316bd05fe311817f0f921a1c3e743b58db60b763fa867283ef12241c880610b3a225447f83b507a61bf427e894882ff016c022817f03ee041440387770d0e1dca0d3c6150426069c3ab405b8c3a1884022861b05ba016c2b685f3060a11542fbc905109d17ce39e85bf8d061cea2b6c05b0c3a0b7431180450c361f1c39287d109ee121c0d48a0900d61f14555870288ab04142fb892885bb188c02d8b490c42016c22a804505ba0c1402081050fce0d1222ac8470d0a213a16ec7370d0a1cf20fbc62108aa1a1c423417f8e6e0426343873a80b719e430e86430de20be410f86230be6186c02d84490b7e1f2c2c681cd03ee1f144e680cd0e8e05fc2a287c10b720e44332810905ba06f42b645bf91b61dfa224c3050082112202dc6790c3a190c31180450c361c942df805b02ce1bbe00480130ee919e630e86430c4201143e38735060a139602084e4808713dc37785e500851146325864d002506562f48678808713dc47383c3083a010c0ca8b0b09a60024228468f8b8e154a30ec68f0c3a011439f871b0c42214408288130fcf0c143f380da90271874022873f07c61a3a406c9ed10dd201e183821311e50dfe1bf894485cb084c172405b8c9a016a35fc64b0d7d1fd6280807a8fdb06940c9812700f61f9e10a88f28fbf193c55c477b86fe07c42a940db834a064c03d403381b600ca3bac0110dc51b9e004801100261b9a37bc7910b921caa2fbc61105c112d6109830705c601ec30a83f38bd20fca171c2e3122908fe3fa89ba80ab015409b41a78b36069a0bfc5f306c2163c2a3404585f6011202dc4fd0ce5) (ReplayFast.packedGroup 6 0xabc1588673002a1d1c25380e90fe6295a006c64f001a19d43398077886618b2006c0030fe2001403b89db094e05f452b83e107ba0034405843d0e8e03ac0ae80df068a200c1a3400d80061fc4002807702fa0c6c4ed864f001a09542468513068a0d1c13788ef049a0c440dc88ab084900360028077094e0c6c3278857123618bc20b800d136a09dc38d895684ef29640a4c68510d501de4ed864f0f0a0c843388077055e0e0c4ab886b04aa278a03bc3e11146295a002c7f10c9e05243da82a3067e001433083e10942295a002c2a3067e1e5400588410f9e193c2878a77109a09542e98acf0bae268c1eb83dd06ea01dc13782770de20d0c1a38675072e0c2c0d187470a260b6c0028a0c86eb000c1ba83450a3e0c2c27487090e75095612a82451429143e4f1886a8293000c420864f0a1e1d643ef814910d601ac3cb8abb002a01b40b281410d4221e44f141498fbe193c0a48796900723bc188414980062aec52c80150292132c03681648a1f1fc43e78153019a143c196886b0f2e28fc493884d14921ddc4d4880309560e0a493c62f124e12fc27e8a588fe30aa4327833f12b61fc44358b29094e29723f8c7f10f2e0954327891113c628560018375068d200e1878b070e7508261048105060a2bba371c38b148919e60608a06821b0434229466b8bb613a433545b580061b8c1ab835b08b211d440186790df5155e447865a84e7155c13944338aae16d21f9c3f3086527fe5138432936b155c58249ad960610ca3e1c5570f85253653084328dab1b54219415982b210ca4a3cb390865085e10b84328e071c0c21942e585ca10ca45fc8bf0865069e0d38432900f201c21947e78fce10ca1efc3df08650e9e1d384328fdb1fb4219485190a210ca10dc5570435025604a84328b13155c2c4492f925e10ca49dc9b508651bc63788432837f06fc2194901928e10ca438ca1508651e8e4ff84328e3726b42194717929a10ca389c93b08651bae4808432842b08542194211842210ca2b2c56508650836106843287230e4421945618ac210ca2f4c5e9086517962f284328a7314e42194213842610ca316c62d086518ce31984328b37166c219459d8b3a10ca31ac635086516662cc84328433155c10c45ed8aae17b210ec557043915be2b784328ad315a4219456b8ad610ca2b3c567086517ae2ab85ea8b4b155c43845378a6e10ca298c53108650e5e2ab83968b43155c2d043958aae0e521e5c5570b490036327883e80170a8c3d140038e2e000c3228b410dd5000e006800300161c6c38984c309a60f2a38dc91d168e1c6a389c7050d0e1c4a38bc7170d061c4a5acc347068a0a241884b4d864e21f25a5c3d907e127ee11380830451249e32489268d1f013c4fd426983de14cc347417f81f60bd4311883705b209a4100817e8a171c2407d850a969319fc1db4b478cfa1c4a16dc73b0eee213416d87ce965f0cb4192463f819a1b62301c30f068912fe32786710ce610944ab831f063a0ac43a34425801e0abc3a3832082ab1094301863f097e22140aa80a0932f163438c899709c519de03081050cee23d406d4b298c62190c3394b2793b62312590c08107412c7e18882a9063d049e06d812711e92c6e030830f048519de24486769563197c433c4c715790b7631782dc90cb0c3c1a1405780ae2c7a241c417090610da42ac4cf070506b603b807903591e5615187be88672154219886710ca1e524bbc3330d2a225c09cc1390141232e45e83c290eb03e408c88cb02de21d2490c187169923ee07c8185023122763038b4a90cb25dc43286610cbe130c2e4892090cb191c322892090ab21543438864907f18bc33847d981da0b3236cc4bd128510ce341886482171064219810a8647184433041658646059231dc2951769187659f8a668217184c20d86d906b502de05b810a8a0f161417d80c908de18ec0e881c90a0e0d9c3e5889c8267018424183070c6e041437988fb0c3a04ca111c4a7044500f6577803c840b1e5c10282cc8faf04840518ab08e93185c540437186f20dc43ec461b907e167c30d894b03b20d623a2c7450e921f5a3a2c7b706561d12588c5ad04430f2c009800900220d5c1ad8434836308840d84af7850208aa2a3c63d0c050dae1b585468d9b03ec20784450e120b6436681fb040207fc0b9817f071a012c57b86c6961f0a6c19a8b829283031c4a047dd8b061f7201ac20116f215dc16c826d006928ee3288a3a96170a0413f88c8960b193c18f85b50ce1289e31984170c320a9451340ab81561e12191c32313a5118e06184629603173c2e3801092730efc1e485d48e3f11742078939088203f438f4679899e10d21f9c21107e5077e0f981de8053058c0b48b01005219e20efc1df06b505460ba8150960725340ef81f306b12c0620d841902a12bee31083890afe1572574c2a105fe0b7a0b6c16d17412b7e0228661098e296256dc8c103ad22562e388948e3b0ab438e4ad989d2111a567c3e10bad2b360e88b1095932af432f46d9967e154a204c6d908112af652c87968a0f03242ca88d2894b12942834ab981862b2246cc4b311b11eee14982950f752ace44887ce955f283c42f490d8b160d845a7890d08612ab632587a8955701f4029492992521982551c1290eb12a6633886611146059c32f85ad150116d62da82770bd9))) (q (ReplayFast.packedGroup 6 0x12440134407880e009a288c511004d13e627c802689f713ec01344f589ea009a27bc4f7004d1336266802689ab135401344d389a6009a201c403004d134626880268343068401344d789ae009a246c48d004d133e26780268347068c013448b8916009a360c027099e122c31b86608d6b004c00880090d81190617d88908c6f183c32286470891165631983910ad50e6e415858b073511062cb859487df11042fe83ee8c371a1c41645ab905a177c41a85ab0a4e1e244158b9d0bcf1a0c41845df8cfa20b22d5c041105a15e41f7459588fa29ea2acc46516110fbe1f583ef0ab10af60b386610b920af22c4c1cd16f915b604386b5050505761bb848f02b9151e07689868a730c2c3ba4497878a0d0a22dc4750da1115606d820f12fa23d2217c10511e50f4e144889e876b18cc1c88ae6804f1f8401342db855218c44da42678c6a2cda12fc59f12d5096614d854684a706944c14251834a0f5a0d6c61116550596069843882c314c430c414185b60f14129814102c900f6081803c81cf0bc45494099935a036410b402790ae009c3b982510e6e096441d89d7035a12ac2c9885901321ebc3c880e7013e0a9c0b08a4d152e0b2c3e487530166188c218842b06be17f412f8853173a17342a9885b13e214c212fc2fd0b26188c21585fd0c02223c20888fb14be1c1c3fd882904be15cc21781c71066287c40785df110a099c2d5416181ce027c013877304a21cdc12c883b13ae06b425580990f5e1c1c3fd8829038628dc0b087530186250c423825f0f920bfc31b871c84bf164c17e80c3131a0d9c1b48a5f11f6104451a88991616089a0b0c791035a216426f84cb0e6a1caa073c79101321ebc1e9879104be09440d6825910b202643d780e70e0a243c0b080f081cf1e440d6885901321ebc1da84df0996039c395861116810ed600b80270ee6094439b82fd04b220ec04c87af05fe1f244eb81ad095621643fd88290ea6030c4a18a5f108e0ed431287e30546192447243b584b220ec42c885b019624a212fc0270ee6094439b82fd04b220ec4eb81ad0956216404c87af0ff620a41c087cd0e0a054c061801703da2adc4a182c5115a1f2442386110fc6297c312892910b5094604c87af061623843c8838104a106b60d6885884a309441da425990ae216412c864314a5096642c86610cbe059c26386f6804f02643d7830916d61624128802710ad094604c87af01c2204a013c4550f9202643d7830916d614e441d858914fa054c39b802710a6268c3058617054e03c43b2859b0b3e205c24b8395021a116c423402781321ebc5b5858914fa054c1848539004e16e43c8828912162ddc15380f0804f02643d7885906122dac2c285391076275c2c48a7d02a602cc2b688ad058a0a9c0788021004e1e4446f828904be172412882588adb234c1b483670e0e1fec41481c30ada28d42a2809f0bfa14ac51788848b1302643d78309058e0b34153856c8a732304382856d0fb1115604c87af120a1e4204cc0990f211126320885c8803123c30d425581b604d204cc09910b21cd432081ad8cc2216432181ad10b5061e08f811b030e22220d6c67d10ad066629c863505561862099c133072a1bca0a1c295064e0ada04cc1990ee6026417d883b08ea032442c88570b26050c0d681b4828706643b9814310b106d64ca8718835b16e452888530b9a1e420ccc0991076216442b81990f92294c0648643035a211c58e89aa835b0bec06488911116070c321821f022a18bc41f86730a0213f42e98255068e179c0d6872b036a1e4212ac64305260bec23a80c90e0e1fec414834703061e445ce88530b2a222c3f28919023229d40e480fb01ee211c34582dd0d322aaa0ccc40106060d0a04cc73701321dcc20088648133215c42c8099028707344298791173a294a04cc7371076216433e885b05f211543f1829505760adc3c880b3019a02643a9844910a6066c1f287c909da1cac26581630332050c12a44ed868e0f7c13e895e88ab11243e4888b016603343a9819b07ca1154593872a894312841a2440185121e42175c10311e505c620086a6819f040c03d4099864e1e443a985cd11b62cc43ed86450e55020e1a2827102ee026403d4051856614f44ef877712f21ddc17582b30a7a277c43487770b120acc29e89df09da033c3bb8589056614f44ef882d0e220804175829300820b644b1817112be2dc4131808300a1200e1c3839116d221320c9c3450686064c1e247f981c2238400a47f3882e18cc30c42af855e0ac400a47f190aa215a3f6c4d9098e295a33bc9ed10d5003600687e88007000c33b41278006049a16ec00305b9042e001810a82cb000c0b241df8006077a3f3c00313fd0dc600183708fbf000c504461b8006186a2e0c0030b811efe0018a228f2b000c4a64769800627e210bc003042d1c6e001884a85cb000c17240db8006036a350c0030fcd175e00187ec8087000c02145d3800623ba287c003163112860018aea884b000c4e943f780062a9a1fac00315850f5e0018900878f000c4b743c580061a821abc00306ad0ef600183c486eb000c47b435b80060f1a18dc00306b50b6e001876884ef000c1de426f80061fe2123c003048d09560018958849b000c1fb417d80060fd20aec00311a901ee001807a801b001432789db001a1efc18e860b0c2e) (q (ReplayFast.packedGroup 6 0x902096c1a90c6d049e09386368063083c06d863680070c1c00184f101b606dc018812d0df604044798455045e1c3a096c00309e21154016812d02061b6c03d4031836e11541728307026600c40ea802d03c604b407a81030ba609040fc878f0afe1e1a0dbc455060e06dc48b82eb0ba507560ea848d10e20b941ad820b051a09cc00a82e311f21a02105c4f101b61c3a0eac03110e20b9409984f101b60c1c12a8b1501ea174c48b82410d921be40fc857e80630b94099839710e213c406d8307091e24f458a83750ba6245a001c2e508aa0c1c11b8233110e000c01881d50e4e142410584828a13123c0d4885a84ab0c1c12a420b860e18c4479820b02060ef428141d590821a1c18382e508aa221c00180310352217408081d480630e5c018802d03c61e34247850910f2094c1d783d50815221e22a82e51112227c443845503ab1bec0ea878c913f0c1c15681011212211444cc67d10812226172845510e2222444785a103ca1b72281c631060e27dc1a485030351223e172845503b21682444c2e508aa221e0f585a0910b19fc3cd48798352123409b48718202034c096425591ea0952096c30711ea036c096423188aa0c1c11888f290bb0184248813488ab115431b46818d021b8222ac83308a9216e1838349162a174a2bfc465071215fc30f8a8a819f036c1838253019e04c2403c49d0a050fde01783f687e719f43cd42e587e60694172870f860e0d021f9c63507ae18544038103020a01ec1f982e5060e0d240d484838d0e19fc436411385de1c3a04bc43d15ba01d404b8137025e22bc241830502251f6e23f84170c5e1f6a42cc41b0635215e51f865e880f101c03d485589a6130c52b4853941e197a418c48d10620fc428c484b89ae198241dc83b0871211e07a88269077034c4fa483986160d1241ac49113cd05063ac879702821fa2221c41501fa110a419c28701b520c624788728f130044009878884bf07ac12f46b18a62153a039c0730d611b8e33f83b1860618dc0cb85d30685099e181821304cd03160e580c510d1061e07d80f90d2a1a4435486e2811b024404683b0816b07ec0c38707016a04740c2872e905b2a942fd82d501ee07ec345482b81462902414c1cd0e310af61db82bd0cbd209e020899a9047012c57b458b8c2e0a9c086445b81820cb425e845a8a93167c47e44bb8d0e130a1dcc4c316790876138821c817711c42c583610a862d3c2a48a8d0bfa14ac00e80bb0852000425884bb0771205e267865c9027221c08d41a1834201ea408c4610cbd203e26184d30e19202e28e83d5004d1fee1848343068a065c2e947e786161f8e0cd8344879317541e484e08fc307bc4384497832e125a3edc4f70899128617f84a0893f18cc1c8849e8fb303ec45440778546193c339831f00ee19d20d5c197035601ea3e6c3b711b51f260d183468f8718bc27b86728c830cb432047af88d220e23d3c1b90fbd1e561bb84d1161900f603a803c84130c140d4820913091e4620c84c110e51e260a6831f00f22c5a09fc0e5121d03fe07f813f03011dce3ca87e68737133426086fc830f0e6c0c34753873625da0aac39b02a916ee1cd85ba8a0f0e6c28346d187361b423a2c39b11c51cde1cd888484070e6c1014529873614a22fac39b0be91cd61cd8a248e5f0e6c44c472b87362b52352c39b0d4906361cd818c8e3f0e6c50f433987360ce238ec39b11911aae1cd86aa8d470e6c35143b987360ee234bc39b0d2d112e1cd844a80e70e6c039470787362542367c39b0d9d1a561cd86948d6b0e6c50c462587361892348c39b1111186e25b871888c3118430d468d83521472313c94704261a441c9461b876e191c322867d14ad11862308b4907d1179e2c8876a85c7181430882e2851f01e414745df89b210ea2e5c15301dd16ae33e87b488c3191c32285cb0b9a1e2a1f6c0c305fa1a3201ac39b01f621d401a811a87670c244628343068a0a1c0be87c30ce90eb61c884850759085e17e8988840f105c10340998b32122c04c83770e2e085c1d983ad03d207cc0728b4487d716642988930873720b41cd85e68137147404d85188737177c1cd43e989a619921cdc61b073620d41db88c509ee1ad42d688d087370e6c1f4857910590fa61f5882708c20fa41cd43eb8736209c31383ed07d616ac39784690e0e28e44114707899e19842ef83b68b570e6c2d587a70e0b0c2c252c1a906890fbe1f78661094a05e41a243ef8a220d121f4c62707da0fac1f7439b8bbe20d4321870510220fac1f486610e0e208c238839b0bbe20d4321865f0b8a20b434386b48e0f186c26747058c361b0441185df106a032c1ef86b58cc2059c26186b48def13dc33746f3899e1982366c4910352148a01ac62900690bc617886cc8da30bc4587468f8c561c7a101c6290405156631385588b07160c3474455861e1152224c48b08910bde17b8ad684a70c3c1294003860a000a31bc30306891486245863686270c4c3a24509891e284a270c50909c1125628484948817142420545038a12140a013c521004d146e28d80268a3f147c013451d8a3a009a28cc519004d148e2918026835706ac01341918322009a0cbc197004d13ce2798026898b131401344c38986009a260c4c1004d06a60d480268a27144c013447f88fe009a243c487004d121624280268923) (ReplayFast.packedGroup 6 0xe0c32f83f310cd057e034832d0f320e0c32f86c1011f131c0ff407f882e0de40af807f0dba230406c83090e3607d4047407f8f861e6c20b8031063222f4375877f001e1d1c1e183870ff61d7c03f879682bf105c0188319117a1bac3908743087e0e643bf87830dd210bc184875f08aa1e4c439871b02be01e403a891f04490b8e47081d709b906ee5ba8963065e1ae4354838b00fd056e07a86ea80ff188c0dd406984b61e64034807f0ebd01a6171878d00621dfc034877d05de0c943c981b710fa1d0a03fc2e30f1a00c43bf80690efa0bbc14982b9019a03243a1818d0e4101a60f582e30a0602ec03f80690d0e28fa03fc2e30a0612e405d406985c61e34018877f0a060bd405d81b10e86030c16b83990f061ba42dc8385096e0624061847511ae0d9c1b4811f02b60d94094807f00d217f434e85450d36225c0e3805285af14f41ed88d6836302ec0d884cb09be1e2c322865f03ff1a1c55e41b186ba02ee3c687830dd208cc3c985590b7206c43c389cf03862d4405d80b30e860b2c26b8322836308cc3c980310efe1e341cc857d036203d407d878f090a0e441e1879709ee0fca0d8c2330f2615642dc87fb0ebe1634018877f05ea293c23a8573073215f43c186e9036207fc25583e109ae130c1b2878b0e861a2c1ef80c314be0ce43cd41ff80621dfc48e8a79120d06c62c682f50c4620b416b82d30d5e0a4443d81ff038606c4409457d8a121fec3af455987d2199432f84c30c8a1e2a119c23310211426018877f05ea160423a87830dd215cc2bb844f0bb603ec3848b7909d219a433a879a8a070b8c3c6872111c213740e181d70eae1e4c28180b301ba03843a186dd082706bc382858d0f061ba423688d7096e0da4519842b0bfa104c2a288970b761e5a281c72105c61e3402d830b058e0c1c02c820b09e312440d4813689c70c2c16386110cbd016e47084dd0eae1e4c0eb81c306161e1c238859707b6273c4c685b901660b1c4e5861100b5137618582cd058a038418344b9918a221222ac18908f60bd4554844f8b1a0bd431182010aee28845b7838b0d8e20b43458aa504da071c16c89fb030d10be20583190e42062423d80310efe0bd420b83790f06230416382c50dba1d5c0eb80b3076a070c0d787930b0208042938227046a099455486b480531df42058423005222aa205c617060e0de61bc80ed087109360cb824d068505e648e88c50c861bcc0b384c70f1616b41ef891d0c86102c41f83b30cea201c03a81790449102e03c883f100e19d2203c1ab0a3a148c27d8406870b16143cb42e383d608c61c2879b05c6133c3438230876319fc36043858cf61e64120867f099d097620b847f086d09562458790846704cc26181b483ab1f2c34589d504ba222a0a8c4c31591023e1c282ca80531e340ea877d01d6096c3cc84dd0fea08cc331843d086e0f741bc841b011e054401441d58efa03ac1518a3d04aa07521c2c971054a0a9c1bc86dc86fb231c0f5425589ba0954268437581ba1df4059875f06e21e4c12d81b70f310dc60188a490efd06360cd8602816b047408d829b066a0ccc16c818d017e02d2170c0310efe0bd407d88f105c10d7633f82e0860f0a9448a42e58c9a13d433942418f2e0904171c23705c324743cd428d957a199213dc4e90ab1026e1cc845908ca11f423b878f0e4209ec12d879915c2026c10383dd0cc9026e570841708c20df440b813309e6026c418427b88ee133c0f541258c5e049200ec5fd082627843a240198032007411441cf8972149c2a181cf0cae08243a2427781f6209a129c27d045508d63118581116d082614f8a04836b11843304031836a1e6c33e867b0f3200c414c8810806306d43cd867b0f3200c412982ff0efa0c1439080c906061d7c17482090f2627144cb41b58062094c17f877d060a1c8406483030ebe0ba410482350f2627142c684e3057e1c642dc8659036a1e6211ac66700621e5c34386830f32032c59482350cbd094e1058252849f165c12742558d0a1e620b0c46102c1094e10484a50e4200c41d8834506861d7c0c181ab03460bf4138874311e6030c4b442098062116423a846d0411020e17080830685093e17e8a4680631e5c1f980310f19049e2e9812680631e5c343868300621e62120c6830f3108de33e8796846b13d409942338c1e191432383710bbe1e2a118c64315622472117c5350a91082622e872104121e3a105c6870f2d07de26e87be83d7096c3cc41e38cf61e620eac43710fe10f420d87a7063d06ee2be844e8373230407686dc836f11841ae41338b8a269a096c3cf0cb5049e0d58348824b11fc4614101933a2ecc21b40cf88fe1dca018c6430de5000e22a8003046a0c1c11881250691000e1838031085e00c418382eb0ba6000c22a812704aa03d4080812d0266033c01683bd0df207dc28186e0819f04cc001812d024e0954080830708aa04dc0cd80cf03d207ac37686f9096a1b92067c12704a60b8c18381370336033c22a8255020204cc3ef812d05ca0e5c01882eb0ba609042d083af08160efc1e08277029a078c28185eb04f6256c1274133825a049c172839700620c1c17585d30006108c22a8007037206ec0ec8133036e033c1298b2504f617ac1e0838508160eba0dbc031060e0bac2e9812704aa04841a0413380620c1c17585d3111e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc342802914be248405980f501f60b2c3c781c3082e11fc137858308720dec2798633147608fa014c78300621dfc034800b0f0e026c196877d06561e0415183190e421a140278029023603d407d878f082e11fc13784f7116900a602780b3017e055c165811d03861c1c1274023843e0c2456d86d2801707ac11b805f00161e3c014878d00461df403884ab09ae248c3a14071805229cc3c6405f8f3600a43c680cb00161e3c018877f00461df41778293073201a43c186e9118a19840b385b90956017c0db87930fca0e144a189d1056a02f41b38545126e14a429584eb0d1d017e034874309c20c9c251849d0f021e14339402980461df403486c10cfe1e6c32188c5173619840b38743098e0c9c3c589db0f01008e005878f00621dfc01480590ebe0bcc011830b0e42017c03883b10f3501c6005878f00621dfc01480590ebe0bcc011830b0e4205e402fc0310efe1e3405d81b108c61d0a011c029059a2a6c16386110c2e0c1c011805f0e4225d4278867f09c61e6c48e87e702ce0f2202fc02915360164166889b058e0a943ef875f0c2e0a445ab878100621dfc179800b0f1e0e6431187830dd211a407d82f10f1a0b8416c88f1098e10e426c81f904021e6c1d3878a80b3087c18486d3058e0a9c0eb402980161e3c0598029043e2dac18482e303721c843c680bb0cfe1e6c54a891c80530164059800b0f1e0e64018877f0f061ba43af805f0e4201c4014879280e303ec23482f3006a21d41c6811902361b1c0408047154a05fa02fc0b301ca137447080dd01c21e340e187570e861b74209879280b302cc005878f00621dfc3c180590ebe017c39080e5061603743c68743128612ac25b891d07de1244346405f85e6188c23480fb10ea111408c811b0c02105404080470e5e0b6202cc00b0f1e00c43bf8623043e2dac18481b90f1a117420782e316ca1c82014c2330cfe1e6c48e84ab02f2250c3c6400b80161204244872104b61e64014877d0362002c24288850016120412d87990c8624a2014c00b090a01a40148743064e1e0433f879b0c5e12fa014c00b09021e342448721090a00a412d87990cfe1e6c31783b70ce500a622c825b0f3200a41df81ff166100a612d8799036e1e4c0a980310efe0a4c17a87830dd200a425584cb0f1616a43f280c910ee0724208836511b21cda014c25b0f32199401484fd110900a62dc80c900621dfc149825b0f320bd403486230f061ba43c58abd0b5216142838877096612b439a81d103921aec4698737066214fc05083170411002e0f5800b0f1a01643a1805f0e4211d40618029081a183c5798660805300a432f83b70cfe1562014c5b900e20edc323802880e3002c3c680590e86017c3908071011e149c2ba80310efe188c2a281c30a860da41b3807d0ebe030c23a80690f061ba4086877d05260724089812908561f0c25881550f35044e1cc87830dd217d43cb410d8f1a1d0c061847500621dfc17a8309017619840b382c5031213843058119093a26f2047c07d0ebe01643a1805f00d200c43198391011e1df419387810c92044c375810d117a0ac419041138c92185c453831e811f0e4431983090b160b1416381d7083e0ed203ec00b0f1a01643a1805f0e4201c4061847500621dfc17a8399149214243be80bb031204a408c840d02b501c63c9820b0465017e3cb80590e8601a402f8781064e1df4343870480bf017c03f87970c92016432a800b087e0e6403480310efe1d7c03881b50cbe04cc24f81bb11ba1e6a038c75f0c921d0c3c980710efa197c0b3891280e31e34066837080bf017c02c800b00fa01c203fc8651066180a03ec07d00621dfc32f816712521e2c270879b0b6206a419b8345068e1e04187833f063a0a3c057895480fb00c43bf8649076e0cdc3c0407180621dfc3308907066e0eda02fc797097606d449c866480b301fc20280310efe002c047877d05de0a4c31180590e4201c4446805e80e300c43bf81b70f26002c047877d0f1a0324524875f00e2135c0d1851d068e13e42e9407180161e3423a808f0efa0324018877f05de0a4c0db879302a6195403487830dd201c43cd833706760cc435c86b70d3e0aec519813d01422b32038c0310efe06dc3c9800b011e1df43c680c908ea29243af82ef00fe188c31783850ce620fc28085db0ba60d1c0c1842502321bc41688a0a80bf017c10581a280bf0164390807f00be1f0c26b879b0052199202fc0310efe06dc3c9800b011e1df43c680c914921d7c177829300fe188c3c1867f0f3621dc0e882d503f2017c101807d05ba0a1c1a3405f8b3a1c4a02cc00b011e1df4089818d033600c43bf82ef036e1e4c3af8b6d06ea0f94097878b00be0164038816909ae19fc276879a8227066c005808f0efa01fc0db879301ea1f8c18781230ebe0f943c58113068e197c13e80310efe16bc2d689cd107e18cc1c8879b0ade0cdc1388781037e0cfa089c03102261dfa047c1b10fce1c8203fc3b70c8a191c3c58b31005319f455e400b801600a446386450c8e023a014c069001600a4159817b0f0201fc3298651011f0c543c5407f86fa002e03487430016102c3be832d064e1e643c083830d82023c022400b8e8601a4005878106560c9c3cc877d0f2e05e41f9400b8016192432781e30f35002e3a1815f0efa01fc005879b03c6) (ReplayFast.packedGroup 6 0x9540ae817b801604b40bd415d8c2625d40ae417b8aa61dec0ee8859107504b62e385cf14ad049614982f3139201ac0058347050a05042038b7510d9031643580c50f6a00640bd81fe818b00dc10f80510fd22dd4436857710be031400540518fe22104028885f036a045e4e38854822712ac26b89230ea9040630e800a81c3089c4fd826300e500de01b800b0cfe1a14343886d018b2e74435404580b6204201dc6870f6900de2bb801f8d0e217a00cc1f7018a00ec23d820904021604179862316de22a441782350abe2be401b80f90a4a14bc101826304160e2c0278583038600641178299003e0ffc1af8552803f098c07c803700e5006617982010b0222a40fb8623105e031401d847b0abe2dbc01b80f9046a14bc57c820304c6082c1c58583009e17e4104853d003201143e9801f02250316100858105e61f6201dc1f700761a0c104853d04021604179862316de22a441782350abe2be401b80f50a4a17e42978387003211f408b838b04521b1c0e1868b018a04040058225024a0ddc57f80e0824b1ff4092867b100103861bb825504d2295a00cc2f30b02080401b820304c603e4070838b0d8e1b2c3458697008e006454140e184c603e401b82010b020bcc2c18073008b013c043808b042e0e8c00c80010d121b1435681d301920ad41b783d1025900ee0fb804501c211f401d40e1808a03844048715045f0bcc2c081f70402208c104821f007608d44548399009e1f742c185250a5a03e41e5827f03861a5400581130d52005c00f839d07f624cc2a8889509321c72070c2f30b0207dc10088230412087c311822f007620bc11a83990fba160c29283cb04fe070c4998017022500ee17985810402208c3118b6f105e08d42af88a90a5e00ec101838b01f209fc070422f899e08bc3608395102a1f6c33e8820845f0bcc10f83990b060f2c0e188e700150116104853d03ee0bcc10f82cf008a08bc1cc8583072a070c43584cf109a0f2c20b847f04ba2b9c59d8aaf09e6232c37a40458b0208040fb820904660bcc311804510121c5442182350bfa14bc2968b6f15f222a42af80f9040609f413182370f921d6a11bc0c314be10ac34984b10d550116022820903ee0bcc10f881d0796160c11a81c30a4a0a642a740458412118429e884d090a1f0c3b7886d09e62dd455780450fd108ce23e8225045f21ac267822e84631334412422f909a2d7440e422588ea2102104c1f7041207fa105c6c70d961a2c34b801914350826100858105e6188c104847b16de22a441782350abe208c01b80fb01f214bc101827f0d2a044c3548047071608a41fe801f074508262bb823504021604311855f0a5e17fc38587ff04021604179862316de0b6407d82030c46080417985ff05b203e407d852f0e161ffc13e827f05021a5434886a90f920d1c1c58755030611f455442038fba006c55f41ff8aee217a0fbc1090be507ce15380d903d7268400541e98cc2059c2704109821207420f3c2ad0c3107960058497068907460e8866503a223fc33041e38b92002a0e8c1d109a61cc40eccb410015074626184d30ddd020e0418ae8837f05fc2a941bb9216002a0dcc1f30b3225aa0dbc685090906c60f6800a834f122c43941a18ba2002a0cac38100150646134800a816323143248167097e276c1c1860b0f0a131c3c440a58162029421d418d8b3e079458d417f83de002a0bec0fb15ea206a0bdc30b11c223ac4b987c6823713140ab40ef81f6117c08d40a7814e03ba0bcc7e1001505c60ee800a82bf2d0c5c48617083610641f085c08013004c004801106b1056e23088da82b30794005415782ae134c5254157904a135c3a6413d834e0562044c089164104ce23f83e90d82133c103410188b211ec23487ad08ea1eac23e87a5027a133c5ae87b102662b841af8521022a19742dc81570202264431941578a42133c32e85b90f5a2d743d8813315c20d7c4c887b28203133c570897f0a42105c22688c315ce13cc08083f7089223340fb4155899e2b8431784f711620e9428c413d88fa1e9423a87ab08d21eb423d80930f721f0c325864d0f5213344b641338b0a1ed204ac6270426025200ec58f08e60d842b9801d0851049e27d812682470fe428f4113840218a445b88a90a5e1a42086c04f0b0e11cc4fe8171074503863548694817b190c4628b6b135224741f084e5017a0ecc316810d0da60b1c0f382a701c104360868643153104361a2864309ca02f44d4860b05860434576802104f2090c0be8672821b0a9c48e88c507c22dac070c35b0ba902f65b581e913462b1c30a82a70eca0d5c2a840bb8a4e0d841b385f4814326a4005409b8696023e144800a810317640ca404d809a0e84044811c80fb11fc458407188c2135c48140698322068202fc3f50015016e2e6800a806307641174029924a2cb43914023887600a421e400b8046002c0f5820b09ae0902014c4170929008e018877f05de0bd4179877d05c61c82005c7430016008c3c6825b0f3200a43be805b0e42030c05d82d70f261a1c23088568053008c3c687430016096c3cc8069064e1e0432480cd00520b5c34388568053002c3c3825b0f3211c4119890d0f25008e3a1802304621e62011c069065a1df4014875f061223b40dc8022805301a4196877d06561e0415183190e42002c3c3809b0062)) (q (ReplayFast.packedGroup 6 0x58200ec2ff14822934016863505420344534401b800a1ddc420801b0f9e0bfc1508073001628ac42f82fd08ea201438880770eb2030c25e8ab9003a213440e89e9121201fc07a8a0680ef006c3e784a1001501ce002877705fa21042c0801b0f9e0a8417f8475100a1c440058a2b10be149c2b98077126e16f42e1808b03b607b400a809f010e12bc20880c300e5021e30f85810d461cdc35981fd0ab627ec043408b803629343e74087844e09ac141407780361f3c0e18a4c80e712843ac401b908200143bb82fd08ea2014388862300ee160410080190016006c1cc804f0b061f741e581c304ca02c442f808700e603e40b68b78810f013c043808b042e0e8c059835f119e2682058c01d06c2073a00dc711100a00143bb82fd0c4608042c08b6f003211d405888a516c60b4c14e855d01f603e41c582030d8e099400d868a816320743888805000a1ddc00582fd0c4608042c08b6f00320b3c23a8115056609b405880fb01f22134070801b089e29ac0c3885f0366012c2ae822b070e021c08f80b31342182c0db858a8037259400d808700e502c61008b6f05b20a740588af5151e1a2a058c26d0d7a1b1c2ff829b0aba0e2c384866902e60cf203bc6550cee210403b87590c4600143bb82fd08ea045440287110cce18b4058881d1452013c05c8123109a124c07d870901de0474063818302de05240c5872f0da208ac16982630d49052638484e90a3a25ec26a84508247210423a80050eee0bf403b87590162207402780b914520acc34281a309ee05241b18941074612ac09140b9817226ba0a4c0050eee013c17e8475100a1c443e1834708a209f41e6822d14c629ac1b08744817b0d1c39782528163188c002877705fa11d440287110732011c426868500fd011e07d82f109ce0a7414f838d02fa1b1c07780470d1501fe31684f7090a0e4455087c280ef21044f68685097a030c002877705fa11d4402871100fe217c4f78b07109a13dc543807711f6297c215836508621cac39785570a82038203fc8410a6227b434284bd018611d436c8431109a0d7c27b80770aae16e40df4077865601dc3f4400580fe0014435407f80fe1cec0a480bd02b61d6434282670ff61ed4176832d016105260a4807f0e750526002886b0cf602f40a487b502b61d64002886b02a20cb443682db0161052605e83090291054605e82e905f61ed40a4c1b5115902c60ad875901822aca002c14910da02f4324815b000a2b7c05841498cfe02f40a4838309862af2002c005118902f605e815102b61d643f4807f03b905463da830902bd049e0d48602817b1fa40ad87591082049c14d81d3017a1fea0a4c65f0cca191442a40bd82a22104236867f029221b4184815b0eb2032c18680bd0e76166c2ce80c310be243440e4151838221b433f81c110da07840a887b50c220c2433d886b08c2191442f85a510aa0b142938b610cc905460e0886d0cf621ac0a8866083bb176439d41d383a61ed20e0c1c10fd2049c420815b0eb21fec0ee87b483830704308860b02b61a144358661114607a20e0c84102b607040f087b502920c2433380cb13462314485893903d10786420815b0eb21fa409381dd8536074e19380cd12c107063f4815b0eb201fc39d87fb0381049e0ee815b0eb21fa43e780030e76074c2ec87b503c20ecc4358685024d0786371886c83bb056c3ac87e90f9e000c39d81d30bb21ed436a882b156d074e001873b0fd2056c3ac82a1038317643da412786062c9409389be836b0784005415f91da230450b815e832714ec0e0415b832604fe0ad8abd027d064e435800b05121a143e4415f92920b320adc647080904fe598865f0c8a191c52b4135848a002a092c1930015044e2f08018818b2dec005405180160c2c3ba813f006f23843804027857a002a00cc019004e0c2c0af403382ce0ee2013c051003200dc0d48033090e009c2d587b8804f13dc28e802707aa18bc3e188a31559014609281130cf600dc062821f16ea21ac02887e8824b006401b82930066121c10082f30c4618bc27b82d901ea0eaa089c86d018b15dc341867d001600cc01b8019090e06a4062886f0c5e13dc28e802711460f54412864b0f8503161db815b0f86218a019c01904020bcc062812503a60774019830b0f5a2bc40984033818a19f401983b7006e1bcc00c81dd061604d401b81a90066160431180c50cfa080457181f7001606d42bb881910c620f408989b1080d07de022803283bb00640afc037094904d601985810c46031433e8037003208042488ae30aee20840058b9d103103fe09a80a3026d00ce0058019006e031409281a90cfa21bc427858105e6188c100821f15c615dc40f8861068e06a424888390f6e0b3c10d8285078a101c27d889d0cea10cc2f685b30ce6182c18f87eb02be220401980ff0e020fd40e0415f89220a4c3ca831302bd074e13e8037003206a41a3415f86ee0adc44881c30166154c304874b0b8e057a098c84f10922e1c40841258d0603164268125018a07fc00c80370352188c179858104022b8c40e87b509220c2c0e98841046a17fc16c80f5026202cc06e86d90eb1074e07283c71686106c4b941b58aee1ec2092c0c5109a188c2c0820115c600dc00c881d092206a40da8125108106d62c080190c460804571857710be00dc40e849106ee) (q (ReplayFast.packedGroup 6 0x8b617d845a842f11f410b422b85fa08b2114c6530ee104f6181813c837314c40dc42258c56110a110c8590a1d046e299811a8437130c568415b8546056a10ac30505d5081e00289de802b11f400a409181222d2a0f1c00d0f69055e33086f30cbe059c0f1815683fb05740fe40fd81fa2cd20b2c85902c901a603481d283eb13d401341bd89822092041c2ff0542020a0c5c39f009e1d9a0b4c4f7004d058e30888a082ab10dc565818a826f106424684c1086d04ce0b481d2825b058c0e9411b809605b2071c1bd0b6d029e26581d2806b00d40e940a38236074a02ac4c903a5009631a8003004a036c0d2821507ae185430b856b06fe169a012c0e3060a015409b83d7004a259a00ac0a3103e00544f640a388f619b408a87fd08b204b426782070266105c4ce825d014e16d4051826f09e628c44c740a788c2133c40e81150a6a029c0aa867d004d04ce0fa866c825b0054013812d0cf6207a096c4590cda04543fe841708f605dc096813282ef13344a740cf842a15a2053c0cf082e09744ce80a70fe5005623e847b08b205dc27b821b0cda1f6c1ca801504421304266898e844314740d585e90ce9005632585e50029086e23d817709ee18bc23a84590f860b9430786430c96113410d8009099a08e210dc51908060884386417788d211ec08a87fd02ee1b042fb420b826a06ac09d417788ea1eba088c1770fae09740884209899e203a0abc6550956130c0ab8209101d081658382048413081449187a8840b130c269846a84070034101411b82a6046a101c7b510d601ac42041d98d061ed2075c0eb03a5037e342877881970ddc12a81008067037c0e94027804e203424180cb03b200cc3304027804e21120ffc1590e2d07f61bb840101a6106c56241f789a2074a0fac461118d07c623680cd146501c603881d2804f009c40641a38346074a0f7c41b03bd05563ed847f02aa0e520f6c3fd08ee0e8a0b9c08f02e5076e00d834083a7074c0ed41e9826a1e8a04ec6590139074e0e98758834306841f441d383a6190c46286610eb21a1c32a84c303c6055a0f0c4030a450776341800483b71d6c3418758824b0c1409241d38cfa1d720e7c087055209420e3c3c10d861a1426641bb861206ea080c17102010706076816d0c2a07aa0dfc2fb04ed06de14987ce8367030432041b1800a1dda037c53b00de16da05dc3690175064e3a0818b0875057e07681b1136d056e307815f02b621620c5c07703160b2a0c6c7d1031a1cf2072c0e513d506364278afd103d062e0d88858830f19140ec410d86c204320bec0d10a9d04b61ee83e10869002e096800a82e70634005416f9382002a038c071001505b63bd800a82c314e4005415f8a8e002a0adc3bb001505461e9800a82932144005410b8216002a09fc93b001504ee5ac800a82532c0400541238326002a08bc895001503e63b4800a81cf26e400540e18aaa002a068cb3f0015031e55d800a81631ce400540a9953a002a04fca2b0015022e125800a81130f140054087848e002a03fc911001501de487800a80e70a14005406f8492002a036c2570015012e2e3800a808f01b4005403580de002a017c5cf001500760f8800a80370a2c005400d801a005e39d830b002e0a943fc8204802f1cec1858a70802b18bc37b400d9082006c4358015003a215c002877705fa187c2c08475100a1c442938573005e1f3c100801716de070c0e38897006a21b4462800d027e0ccc19a87590d2a030c52f4035800a1ddc17e861f04022dbc3888805112e288400c858116ea178c3f489a5016600d435a856d040500be29380050eee160452681c3002d007600287771082005400d886b0c92032c3f480e70f9e0bfc5268a41027600b45344015803621ac002877705fa210423a88050e2200743e78623002a217c4f78573005e183430786050c72192406587e905361894496833711e2012c0fc882d106e03d4363884d071e27f440e8803125e19ac2b7402f803621ac32f80050eee210400d886b003a1f3c311801513de217c23a85b9005e103430085fd081e15142a1884d06c2109c55e8633103a24fc40180f51126114c2418484805f210400d886b157a198409f8aa30985005e45c8544802b006c435853108c201dc00a89731522214a00ac841003621ac00e87cf00ee11842988047022a005c05982c1002a1864516884b081a14f4002877705fa11d4216835f0aa610ac557850b083a213200bc4610a6200743e78623000a1ddc17e82cb150a0a8c00b81b90fd220745148333066a00bc0fd892d0f9a002a017c475000a1ddc17e801d0f9e013c05c88050e22225c00086950d9600bc06187591096062c5608478805f0bf423a804f01de085c1c78088802b1184298853d05821864054802f0029011e00d886b022a011c29e853111d601dc03982cd058a251415380f1005f00bc51f855280e723ac0f78973054e01cc163407788c218b4436867f022e1982023c047059a0b1c15382a503620052023c0050eee27bc420885f08ea0bf400e87cf0c4615cc4028711016606544a2875911f6297c02388ad058a1fa414881390ea61c7c39781c701c1011e002877701660bf431189ef08ea297c47d885f0ae6201438881c3005a287400a881d008e027c05180a9109a1cbc37580e1090a1cac0944073805a001400a81f50152) (ReplayFast.packedGroup 6 0x55a012c025013600ac0508024805700940a58309061e1cf40a087b7005602020a6c23f0425052e0ee8024805708dc105813b063e065c30582c30055050604782d4826b06743cf410d848a130420c82770842052c25440f7849a0d12015c23704160c7c18e82b10299009601280f70ef20bf400f810d01061edc0e6802b050608dc12282410fd6209414a887710860adc19381a3172a00d2015c0f7021a020c3db802504ae022416a802b0101043601280f70ef20bf400f858d0fa2188c08c825b0bb60a1c12382d30492098c0d5860d046e09141a387eb104a09f4044829b02d604d41998a651016007c31180f70ef2009412388090e2a21ac08680fb054a07e40fd82c5070e15ac2d38399091608cc421410d909e121423f881f021a210a09ac45908ea078442141198fa2188c3bc82fd10120454274825702d20224427846901f6089416a8347026a24840c187eb15521b4207bc29d004a1a0c07b808302320a0c11b87b5040e1fa419485a28233009434180f701061ed400f802504ae022416a82fd0b1103de00f80f704b6176c08c81ab0f9e006412382630c1a08dc3f4829b02aa1ed40068141091611fc2d38393109a15ac0fc82a482ab096c2ed8019048e098c11b89dd0fd104662ed824900321f3a07bc7cf04ae02241a381ab04c2144c288818305aa05a417e81ff0f6a08545218aa9001a055405980ed14be046447d822101f603dc34a81af0fee225a10ac16908d2213209ac347035608dc09a834304162c7a0ffc1b305a900ae11b807f0511009601581ff04d21f440d48239060a0d2400d808900e60094081821504320aac595419384720c140d4819283ff00ac0ff85be85ab068c1a342cf87ae095c308828283ff079418288828057007c015877904d206a438287b7059e2e04421848d068e022412b825b0a3a176c26684c100320b4c41241e183c207fc28e41e182d207d44278465103e209426681e085a7091c120825304b90b46122824110490b3e3bc81a9068e0794044825704b6176c00c824704a6098c05182450a3a147c412812b07b204ca015c02b0e0a16fa0a0c25b0a3a176c26684c10032094c52b402b853a00ac00f8683165e1ed2015c2cf0056050415ac68300190506167802b003e050414ec683036105060d18683068e1ed410189dd028109b611b82a304c61864190825703ea106c0a641ad84ae0602088c47f0221064e1a4808904ae040c0d68282822305a405b81110a3904be151813503560d1c15a81928057068c015813b03ee068c2468033053a09b4291812d075204ba166c2410bd90b1622284470936105420442c383ea098a147c475039a265a134c1d10e79083e123824104d1058e11b828e825f14740978169116502ae18180030c6e02ac0d5409b8606026c087c303000608e40cb81ab041e23d416f8163055a0a0c0b4810e858302cc096429d83ee1234019829c857b098c1a382b584ae0222154c0c9135503be06482930466013c0774235811e08d214cc1f50505007e3a78861003e086c0c381a10dcd071e0b4825a832708dc12d831f04c610cc1234135854604d2015c0eb053207dc0c9848b005500d60e3803502650a06411828103f629b2152c2f50c46280a14fc345031e02241a14135846e04d2002c67d0009097e120826281bb03741664231854e284210ec2570ba5084e0b4826283ff130411841ed809e07b20edc24704a60904071856e834b0c1401281a503b504160cd83e2804b0f8c1eb82ab055a1c0415087b70c2e04540cd86a10352175c4ec8105096a210c4ba83930049020e11c8082826b04d418f405780060c0c39e82fb0bb219e455a87ea800f001c576821d00ad06fe2c285790b26164443085310ef2207c343829f0e7a07fc0fc820d04261f4417a82a50f6e06fc427848504be211c375425f883e097c18d42a58af2164c3bc829f03fe08342c8881f0b0a21840dc870106120a9c04f429f8b22207c2c288610b2605cc3bc41ff8af2161443085310ae2164440f8595109e164c3bc873d027a1f440ff84690c4214c45b383870ad619f412341ff83fe210a055c2a9041e02ac599429d805609b214cc0eb03ee0552148c06b0e19009e0b4823f004d01f60b4823f00f90a3e11c825c851719b4238872c851306ac1a342878ef200643e842858fa20bbc3db42838472098a13fc24704b909be4e1876105e61e7211ac30f03360d2a05bc41708fe08fc0b4823504dd000605b80c912ba27940e58601000210b4349836c805700ac0994123891a00cc0fb843680df01bc2b0812284f303a442c4277898223a2138c05511d109b601981f7087909ae23389b284d314dc12980270ade05a41c94153812204ca078c15301e103ce0a980f2829b054c0a6414b82a6052a0a7c153029d074e26b81d284cf13540e94265898a074a0c7c18f03a5011e02381d281d303a40e9419f833e074a0cdc19b03a5035e06b81d281ab03540e940dd81ba074a0a3c14703a505160a281d2804f19bc01342638ce6009a12ec671004d096e33a802684af13ec01342538bca009a128c4ff004d092e27e8026849317a401342478c5a009a122c64d004d09063258026847f18bc01342398c62009a11bc64f004d08d624088ba846718ac178422f85f2294201cc0390bf50256001809481f3106c07c41ed8b2207b20bec17102f9)))) (q (q (ReplayFast.packedGroup 6 0x12406f8635084604f40b5816d0d0a21ac40f81ed06be02fc17b81710e02028442c82ad0876186412084da823f0d3c1a887ef002a048a02ac055023e0114404411f808a016c00b812d00aa1cf415987d105ea047c0e1815910d20c44060829e823f0acc08f814786220792096c0550a09016e052805b02c219fc40b41238b2e29fa02ac67b048e01543de8729025a070c0bf815902461e82096c62306aa0d3c1a98351027a04cc3f78015100a164412c87d5073e013c3b38155027e035c07282290699015632a80550386005c0ac888302470acc18889250526145c14f40558d0a005c05282b300aa1a0c032411f848e04f40aa80d70223091416140558266091c09e81f7053e0444188839302aa03940a480550ad608341ab40c5803a05c40ac8247027a1c0c1ac811f018a0424120825301c6015a07cc7e9055e08dc30c40d1817e10e43a5804b0e9101be246813d0066048c0fb81370c2e183c42c80f901ae03440374047891a00cc0fb8129008d027e514809f0361035e06481170211029633d8084813f28a42f340658f9e06cc39d405581ae05240aa81170212023c09e80e500aa051c096818f033e019403d82110479025631a83010129005e00b80a5003f0a8417f809e800f001c00f405180a20a02000c051000101c6038801e82ef05dc00f411b8236007a0cec1fd003d032e065801e803b007400f415982b2007a0b9c173003d04c6028813082bb057400f405f80be007a02dc05b003d05fe0bf801e808b011400f416d82da007a070c0e1003d002e005801e81a3034400f417b82f6007a0bec17d003d05c60b8801e8323064400f4189834e007a04fc09f003d06165a1801e8293052400f4095812a007a0bcc1b9003d05be0b7801e806300c400f416b87d6007a0b0c461003d057e12a801e82b7152400f415782f2007a0aac59b003d052e45f801e827b14c400f41358b32007a099c717003d04a65c4801e8203040400f412583be007a08fc129003d0476533801e822f045c00f406780ce007a07cc0f9003d039e073801e82171c6c00f41099376007a07ac765003d02a6054801e81d7280400f40e59296007a025c04b003d03262a8801e805f00bc00f40c78a96007a062c54d003d02fe2a9801e817714cc00f40b786e6007a05ac377003d02c62cf801e814b07643db403d807a0222026c2450531012609e801e802f013400b80490e79005e0ec804d0d06005a04cc01f054603140ad861901ca28ec3298100812f007c29885530d6226ec0ed8563041d024612282410f51011e0d4848d006607dc09688af008e088c04b851a809b013400f87b70a6205fc43581f3010a091c343809101da042c38082310c3202c41684091803e07cc03b81eb0e02046c0e08b53005e06f2042c67d10d5013614e81d9010a1a0c00f86850132005408a81090a6219ec123826d0f9e1c44514881d0fd2188c02783330072213403e80b7070e03d402680b4810b1a1400f81f701d6068c0968133013214c433d8247010a024428f81f50446029416989ba810b007c1518237059607bc30c4053803e05fc38b4039809e03ec1358921016a047405f81850071014629e801e809301443db402580920e7a008c0110699007e02980c7026a007c17481e4803f009433d814b019202ec04281a3023e031c00f800d03c6074c3328207024a16e455e89cf103a124428e8a49094e0b02064c0bb003e047c0638269029603240f1414b817621aa042c0c7010a04d644c8024810b021409a80c7003e09a423a80c3023e0bf40a580bb1052078a0a5c13504d2047c00f858d0186031c25580bb03c608bc2dc866510d5051633e800c826b047c06380250cfa078c09a8125824a1f3a09ac0cd1492007a08fc0250cfa06c2063c0250cf602ec063886a82130bf41798724818f133c569828c808f21fc063804681d3057c1104047826610f40968047028a0d5a05dc67d0049028606b80e90e01021633d802480a719fc012403b847e09141258262804b00ec34280248077009401d80530a0900de0b0830b032a00da029c025076e061c33080530d0e0032029c6870fd900ee01d80530a0a009202bc2470a6e094c2b4405395a60edc32f8157157900ee012801f02aa00ec3db8843010a1cf417d80a1004a11bc00f877900a61f4411c805680a7202438a846f05f612dc14987e50552062406688d710ee0d840e481d5023e23ec0f88052810b1edc04282f9014307340a540858f6e03343bc808f00060a143e88293010a0ae419381350c06036c12481e8810b11b425b80cd10121c542ba88d701761c6201dc155004a007c05086bf02d6163401d87ab0e661bfc5448085039a062449a822f05762aa417b85ff052e0daa01dc01f014205ac012810905fa032401d4197893a098a050c155004a00ec00f816b014200940e6814b174d05ae0b580248143049417480a104dd02ee21581c9017606c20aac0250a0a0094343815482d71a1c0d8408585f6042201cc6a50072112a029c6990dae014c27780850a1905561db81548193032414741578d0e00920aac65f0cc2029c55e414b88da033430d40f7850608741a4402b849209fa012c02b004a02061db834501ee096c2888660805700941db814d0056074437986610956074c26184d3030e0814386402b861606a401283b7068e022412b8263047e) (q (ReplayFast.packedGroup 6 0xf4245800b019603a2016c03d0916002c00b810b01da036406586de802f0c2400b400b801a00ac1cb803d02be02d4000829d0cf6008426681d9065a1a0c10f892b0e76295c06080bb057e002c0e180be804300f4245815f016a00040c489990252184c307841b0b96008401683af017e100c588825c805700f433d801c804b1784006817f0322293400c839a803b122c20b817702be01f40b4823f04be002200bc1b50062005c303860d0c2a010c1644017836a056a000c001003a00943db800d007a000401588430922068c0b9877910d6160417c8085020a005c3e8828700de08042ed85f100b212ac0518241004e04c422e8993044e0d7c0e180eb04b900ae248803303ee04a2012c03d000200d4248867b0d06080c02c4001807a000401580250e7a0104024c00d043e1f4414385db10d6044c08c825a805700ac01f80250ef100ae17f8a4d0056075a012c049056900060068001007a21ac0a080390cfa008e16a80730112095c14182cd04b5000601e829d043e008c1cc81d9009601ac33d86830002016c026828304820092000c00d0b021c443e7873b100a06dc10084751302072c0e2898b013a0002025c751009302d424581f7019610f413c8434806b066c05a848f006605740c2874b0c1200d4138861708362a0402f80d080830bfc520819512a500fe0588053061202a201cc311053d00be306861501762a02015c2a701aa0b1a008c14f020606b2006c045001a007c015800d00220694182868503520d2400d82cf01110046017802b001a000c00880930cf6210c3bc80cd039e2dfc3f5402f80560414006402b814a004400686350056210c3db873d005e00e4024881f0ef20fb42ec87eb02c6092402b40398c6a04d401c886b0bb21fac3438056805f004401588430e7a11d43db800d014a141402681a305a6028c412802f008200444218135016e100c01c83ad0a3e213c2748257147201ec1c3808d00de0f9a01cc635027a0924067402b80560174036822d0b7d00ae05280110056017434282d3009600be006863500220b54039801b00b2016c249828304b600fc308860f05ce159422b402b801a02940368685009a0b4c0ec806b004b068c02d851f08061a0c52b402394b624ac391401783ea099428e400d808a0032007c0ff01e5003603487d1008e005c01581510ef20bcc3118011001a06fc4048715108600dc09782690fd611d419a83330046003c061813914be207c10b804f0072060c35380250179008e03487d1008e005c01581510ef20bcc311812f0fd60044421800d037e00dc1348333066a046423a802310121c5415981a3014601d428f8059103e0fe4249804f088210fc05c83a30d4e0d8c028400f802205e4017800f01e201da03ac135048e04f4017811102f900be0ab802f026a04f40bf80c9022e05e4123808f06ae00241228a9080d3005c00882b48057005c0088144803b05fc18580dc802f011c00b8069014a007413780750fa20044421887d048e0c9c01587ea80eb220c196887d00db00443a8401d814a01a400b804703ba1f441428011108600741238b4d00ae1faa034c7b700bb004434181e2805708dc01580578356025200bc017014a015c02381a300220a7c18880230096016c02c851f09220172025c26504ce0a440514023827a094c120804b004501660d1805b0a39005e0528057008e068c14f831100b2005c02d851d0a3e0176095815280b7095c04482d480b304f4132826702de02443d482530047038c01140178922147436681f50806005a012c3630049015e11a8005008e0074034813a80a70c240dd8059032a0a9c07a8356808f011401ec6850a0900761238249008d005e16987a88023011400b8011060a015c24681a9069200441828053003a00f202bc01700221a140d2401d80220c14247816b026605c400e806d10b20d040c281210d41011e108814a8047083c09a8056802f016c008813d002e008c246804700ba06a404f806f02da025c0628171018e0594380406f805e012c41240238a0a005e00b805b0045011e008848d048e04f40ce815501ca056402380e101ae01bc20c824503ea130408684a900ea05d41f8851a808f04f40aa80e502b2052409f80d704520d5a011c2470022008c342848d0352011c1968095013e1a0c0058098813f07d4260851c81331fa402e87bb1386004415c80b3026e050c0e18096812b08dc15e408f827a15ac54f856680bb091c008813d091e04d409980c50e0605c400e841906b2015606981848047091c008813d061e05540728159011e035c121823b0832091402e8211041a186403d80db077a02bc05682510301005e02d82470022045409e801700461ef440480990c461f5431e89f280a7000c00840238f42005a008c04501421ca402a805b00a61e840248767023e04cc0b58023019600bc025801d009a0042029c34f06a2014c3f78095002a027c0c540a18be6005c02d80550092008c02682d3014200bc0058683104902860848101002e0bec31a813d02d605b405f81c301421de440f88250e02093c26682ad1646267a050c109017e070c080816d10b218ec34180f880470154024805b01be048c017804b025a1a14435881f104a0bdc0f68419048a09d41af81990142008a096c04b005e18d409e813302e2007442c8685104a1c0412281e68247) (ReplayFast.packedGroup 5 0x90416484570bda01e45724015800e071a008c00d0c3e0004427838901f600542ed8010802b2b6412d401382a20022005c0090002207c3b583090101001600786870009002602380070012064c0068047001206a40038001072a003c00983cb002a002c03e8169047e121c226873f1016184c307841d1502019c2d68026802b003c02287d080170004022800d103e0a1c3bc884f0bb608040054013808e049c0044011801a207c2bd884e801f011c0038683000206c43e7800d040200642ed825b02d22074426800b801a2bec2fe827b04b500260038047001209a40078013013608e400080450016207c3bc80c10bb2085c00887ea80270034023804d047200043db81610342295400e802f102e0f2c033400f801e00a4023800904d200040038003008a1edc06085d90036051a007c047028200e2005c023001900263418001008e001c0d8800904721ed4005881d0e76030400782170023060c04a400f8caa1764589400b801a001c00080470362087c40e873b0796003416a827d011208ac12b81c304b6045c13940098362087c18887b500ca0a7a001c00d072a1ff403e8002800f19ec33e8005808a21aa001c01505161cca000c0450012001401b800d0016001400488090e2a00f400087b7001e1f440038843002e000c066884f10d61de4143845d081e17742168923079e12c43678a6f01fa222a003c15d02be1244065806f02da216402a87008007000c0034005801200f439e8011000a004c3bc80830091004e0098010800b0044004873d007a00143bc801f00910046004873d10121c5401e80010f6e0bec0058011108611d42ec87eb046e053442780210ef203bc3e8823900fe015a010c73d0f6e030400d401d821e0c0c07b401b8fd608dc0a6884f0e7a02ac09d87d1030617ba008c00d0012002c39e87b7007a00040af801d072e008426688250bb21fac065811b01161c02005c085001300f40058705001619ec004400f83520c1411c804d0692021c039801b0112041c0084009801e1a0c0044007801a00f40d48491000202c41878006802f00f40d48491000205a411f851d1016044428a40098002002442087b50c7e2132007c03d092202d40af815d0d0605ea003c061106a001c007401382fe293401f400b8d06002c000884103c608b439d4009807a12140b4823f007605343078241089a002420182030a31002e006803d02be00ac1cb800b004a004c2668683016a00ca009c0170916057c05a8189133204a4074860f08360494076811d005a00c4201801280630ebc0318522805b16b412e4025801a00b401e800b02be02d401884cd004a00ce0c88a568063))) (q (ReplayFast.packedGroup 2 0x176c00581610cc2061c038802709560814104400b801a0004001821f000e003c00283cb0032176c0048395031a01f4013860d048a05fc0734003800a000c0b0818702ce086c009876c8007001c0078005001606c41348001000600243bc81b5061200440b48015029a0034003823f001200041ca86110c1e) (q (ReplayFast.packedGroup 1 0x2438280070012000400780030f821c943e881610cc2061c0b38b550dfa1f1410d80a7032e0fb430581bb0ec5000e006800f000e001413480030032) (ReplayFast.packedGroup 0 0x4801f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h22 h58 h60 h64 h94 h95 h96 h120 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z2030,(R u57 Z2928 57)⟩,⟨(R u7 Z339 7),Z1201,Z2251,(R u64 Z3272 64)⟩,⟨Z522,Z1422,Z2427,Z3922⟩,⟨(R Z754 u95 95),Z1760,(R u60 Z2656 60),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4113,(R u65 Z63 65),(R u65 Z63 65)⟩,Z973,(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z410 u137 137),(R u121 Z1265 121),(R u101 Z2310 101),Z3384⟩,⟨Z573,(R (R Z1496 u94 94) u95 95),(R Z2486 u128 128),(R Z3941 u22 22)⟩,⟨Z799,(R Z1843 u164 164),(R (R Z2694 u120 120) u124 124),Z4020⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4136 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1021,(R Z2191 u171 171),(R u57 Z3117 57)⟩,⟨Z452,Z1317,Z2356,Z3613⟩,⟨Z628,(R u96 (R (R Z1653 u94 94) u95 95) 96),Z2560,Z3960⟩,⟨Z859,(R u101 Z1892 101),Z2765,Z4038⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,Z1129,(R u60 Z2229 60),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z480,(R Z1390 u95 95),Z2377,Z3868⟩,⟨Z696,Z1726,Z2627,Z3981⟩,⟨Z901,(R u101 Z1939 101),Z2811,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R Z2060 u120 120),(R u121 Z2937 121)⟩,⟨(R u7 Z343 7),(R u96 Z1219 96),Z2258,Z3317⟩,⟨Z535,(R u96 Z1431 96),Z2435,Z3926⟩,⟨Z771,Z1773,Z2660,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z994 u148 148),(R (R Z2138 u58 58) u170 170),(R u57 Z3014 57)⟩,⟨(R u65 Z422 65),(R u121 Z1274 121),Z2325,Z3441⟩,⟨Z585,Z1507,(R u57 Z2493 57),Z3946⟩,⟨(R u96 Z803 96),Z1857,Z2700,Z4024⟩⟩,⟨⟨⟨Z157,Z4141,Z157,Z157⟩,Z1056,Z2203,(R u121 Z3138 121)⟩,⟨Z456,(R Z1338 u122 122),Z2362,Z3645⟩,⟨Z635,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2567 u58 58) u178 178),Z3964⟩,⟨Z873,(R u101 Z1901 101),Z2788,Z4043⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4161,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u7 Z1146 7),(R u60 Z2233 60),Z3231⟩,⟨Z484,Z1394,Z2382,(R Z3901 u22 22)⟩,⟨(R Z704 u94 94),Z1732,Z2642,Z3986⟩,⟨Z905,(R u37 (R u7 Z1962 7) 37),Z2850,(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨(R u71 Z364 71),Z1235,Z2267,Z3322⟩,⟨Z544,(R Z1444 u124 124),Z2465,(R Z3931 u120 120)⟩,⟨Z788,Z1799,(R u60 Z2664 60),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,(R (R Z2143 u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R u65 Z431 65),(R u121 Z1280 121),Z2336,Z3545⟩,⟨Z595,(R (R Z1524 u22 22) u32 32),(R u121 Z2516 121),Z3950⟩,⟨(R u1 Z814 1),Z1867,(R u101 Z2736 101),Z4028⟩⟩,⟨⟨⟨Z163,Z4146,Z163,Z163⟩,(R Z1075 u69 69),Z2219,(R u121 Z3149 121)⟩,⟨Z469,Z1358,Z2368,Z3666⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3972⟩,⟨Z884,(R u37 Z1911 37),Z2799,Z4048⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1161 71),(R u60 Z2237 60),(R (R Z3259 u95 95) u128 128)⟩,⟨Z488,Z1402,Z2408,Z3907⟩,⟨(R u7 Z722 7),Z1749,Z2647,Z3991⟩,⟨Z909,(R u101 (R u71 Z1988 71) 101),(R u64 Z2868 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,Z966,(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z368 71),(R u57 Z1245 57),Z2276,Z3352⟩,⟨(R Z569 u140 140),Z1461,(R Z2482 u128 128),Z3937⟩,⟨Z795,Z1818,Z2676,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4132,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1017,(R Z2167 u122 122),Z3105⟩,⟨Z444,(R (R Z1311 u58 58) u154 154),Z2346,Z3601⟩,⟨Z605,Z1571,(R u121 Z2529 121),Z3955⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2753,Z4033⟩⟩,⟨⟨⟨Z182,Z4151,Z182,Z182⟩,(R Z1123 u94 94),Z2223,(R u64 Z3174 64)⟩,⟨Z476,(R Z1365 u155 155),Z2372,Z3757⟩,⟨(R Z675 u142 142),(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),(R Z3976 u120 120)⟩,⟨Z894,(R u101 Z1935 101),(R Z2805 u120 120),Z4053⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1174 71),Z2241,(R Z3263 u95 95)⟩,⟨Z499,(R u60 Z1409 60),Z2415,Z3916⟩,⟨(R u71 Z740 71),Z1753,(R u60 Z2652 60),Z3997⟩,⟨Z917,Z2011,(R u57 Z2923 57),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,Z2048,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z340 7),(R (R Z1206 u22 22) u32 32),Z2253,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z525,(R u96 Z1425 96),Z2430,Z3923⟩,⟨Z758,Z1761,Z2657,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,Z976,Z2117,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u65 Z415 65),(R u121 Z1268 121),(R u101 Z2311 101),Z3385⟩,⟨Z575,(R (R Z1497 u94 94) u95 95),(R Z2487 u128 128),Z3942⟩,⟨(R u96 Z800 96),(R Z1844 u164 164),(R (R Z2695 u120 120) u124 124),Z4021⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1022,(R Z2193 u171 171),(R u121 Z3132 121)⟩,⟨Z453,Z1322,Z2358,Z3632⟩,⟨Z629,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R Z2562 u58 58) u178 178),(R Z3961 u22 22)⟩,⟨Z864,(R u101 Z1895 101),Z2770,Z4040⟩⟩,⟨⟨⟨Z188,Z4157,Z188,Z188⟩,(R u7 Z1137 7),Z2230,(R (R Z3209 u94 94) u122 122)⟩,⟨Z481,Z1391,Z2378,Z3896⟩,⟨(R Z701 u94 94),Z1727,Z2630,Z3982⟩,⟨Z902,(R u101 Z1940 101),Z2824,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R Z2061 u120 120),(R u121 Z2938 121)⟩,⟨(R u7 Z344 7),(R u96 Z1222 96),Z2260,Z3319⟩,⟨Z538,(R u96 Z1432 96),Z2439,Z3927⟩,⟨Z776,Z1787,(R u60 Z2661 60),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z995 u148 148),(R (R Z2140 u58 58) u170 170),(R u57 Z3015 57)⟩,⟨(R u65 Z424 65),(R u121 Z1276 121),Z2329,Z3469⟩,⟨Z588,Z1510,(R u57 Z2497 57),Z3947⟩,⟨(R u96 Z804 96),Z1863,(R Z2722 u181 181),Z4025⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,Z1058,Z2205,(R u121 Z3142 121)⟩,⟨Z458,(R (R Z1339 u94 94) u122 122),Z2365,Z3651⟩,⟨(R Z646 u69 69),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2583,Z3967⟩,⟨Z878,(R u101 (R Z1904 u69 69) 101),Z2796,Z4044⟩⟩,⟨⟨⟨Z287,(R Z4163 u120 120),Z287,Z287⟩,(R u7 Z1148 7),Z2234,(R Z3237 u191 191)⟩,⟨Z485,Z1396,Z2383,(R Z3902 u22 22)⟩,⟨Z705,Z1734,Z2644,Z3987⟩,⟨Z906,(R u37 (R u7 Z1971 7) 37),(R Z2853 u120 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4105,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨(R u71 Z365 71),(R u57 Z1239 57),(R Z2273 u124 124),Z3324⟩,⟨Z545,Z1447,Z2468,(R Z3932 u120 120)⟩,⟨(R u96 Z790 96),Z1813,(R u60 Z2665 60),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z87,Z4129,Z87,Z87⟩,Z1000,Z2152,(R u121 Z3039 121)⟩,⟨Z440,Z1288,Z2340,Z3546⟩,⟨Z596,Z1564,(R u121 Z2519 121),Z3951⟩,⟨(R u1 Z821 1),Z1868,(R u101 Z2740 101),Z4029⟩⟩,⟨⟨⟨Z164,Z4147,Z164,Z164⟩,Z1105,Z2220,(R u121 Z3150 121)⟩,⟨Z470,(R Z1362 u155 155),Z2369,Z3670⟩,⟨Z652,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3973⟩,⟨(R Z889 u22 22),(R u101 Z1932 101),(R Z2801 u120 120),Z4049⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1165 71),Z2238,(R (R Z3260 u95 95) u128 128)⟩,⟨Z491,(R u60 Z1403 60),Z2409,Z3908⟩,⟨(R u7 Z725 7),Z1750,Z2648,Z3992⟩,⟨Z910,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4109,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u121 Z2100 121),Z2999⟩,⟨(R u71 Z369 71),(R u57 Z1248 57),(R u37 Z2287 37),Z3353⟩,⟨(R Z570 u140 140),Z1490,Z2483,Z3938⟩,⟨(R u96 Z796 96),(R Z1839 u164 164),Z2677,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4133,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1018,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨Z447,(R (R Z1312 u58 58) u154 154),Z2347,Z3604⟩,⟨Z618,Z1572,(R u121 Z2532 121),(R Z3956 u120 120)⟩,⟨(R u65 Z845 65),(R u101 Z1889 101),Z2754,Z4034⟩⟩,⟨⟨⟨Z183,Z4152,Z183,Z183⟩,(R Z1126 u94 94),Z2225,(R (R Z3183 u58 58) u190 190)⟩,⟨Z477,(R Z1366 u155 155),Z2373,Z3823⟩,⟨(R Z678 u142 142),(R u101 (R u65 Z1703 65) 101),(R Z2616 u179 179),Z3978⟩,⟨Z895,(R u101 Z1936 101),Z2806,Z4054⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1177 u95 95),(R u60 Z2242 60),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z503,(R u60 Z1410 60),Z2418,Z3919⟩,⟨(R u71 Z742 71),Z1754,Z2653,Z3998⟩,⟨Z919,Z2023,(R u57 Z2924 57),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4095 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,Z2052,(R u121 Z2935 121)⟩,⟨(R u7 Z341 7),(R u96 Z1210 96),Z2254,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z529,(R u96 Z1426 96),Z2432,Z3924⟩,⟨Z759,Z1763,(R u60 Z2658 60),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z2122,(R u57 Z3012 57)⟩,⟨(R u65 Z418 65),(R u121 Z1270 121),(R u101 Z2316 101),Z3386⟩,⟨Z577,(R Z1499 u95 95),Z2488,Z3943⟩,⟨(R u96 Z801 96),Z1845,(R (R Z2698 u120 120) u124 124),Z4022⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,Z1051,(R Z2194 u171 171),(R u121 Z3136 121)⟩,⟨Z454,(R (R Z1336 u94 94) u122 122),Z2359,Z3641⟩,⟨Z631,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z2563 u58 58) u178 178),Z3962⟩,⟨Z866,(R u101 Z1898 101),Z2784,Z4041⟩⟩,⟨⟨⟨Z189,(R Z4158 u120 120),Z189,Z189⟩,(R u7 Z1139 7),(R u60 Z2231 60),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z482,(R Z1392 u95 95),Z2380,Z3898⟩,⟨(R Z702 u94 94),Z1728,Z2639,Z3983⟩,⟨Z903,(R u101 Z1941 101),Z2843,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,Z2064,(R u121 Z2939 121)⟩,⟨(R u71 Z361 71),(R u96 Z1225 96),Z2262,Z3320⟩,⟨Z540,Z1434,(R Z2457 u176 176),Z3928⟩,⟨(R Z782 u32 32),Z1788,(R u60 Z2662 60),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z996 u148 148),(R (R Z2141 u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u65 Z427 65),(R u121 Z1277 121),Z2330,Z3488⟩,⟨Z593,Z1519,(R u57 Z2499 57),Z3948⟩,⟨Z806,Z1865,(R u101 Z2729 101),Z4026⟩⟩,⟨⟨⟨Z159,(R Z4143 u120 120),Z159,Z159⟩,(R Z1072 u69 69),Z2217,(R u121 Z3143 121)⟩,⟨Z459,(R (R Z1340 u94 94) u122 122),Z2366,Z3663⟩,⟨(R Z647 u69 69),Z1659,(R Z2588 u122 122),Z3970⟩,⟨Z879,Z1905,Z2797,Z4045⟩⟩,⟨⟨⟨Z290,(R Z4164 u120 120),Z290,Z290⟩,(R u7 Z1149 7),(R u60 Z2235 60),Z3251⟩,⟨Z486,Z1397,Z2388,Z3904⟩,⟨(R u7 Z713 7),Z1735,Z2645,Z3989⟩,⟨Z907,(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4106,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z961,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨(R u71 Z366 71),(R u57 Z1242 57),(R Z2274 u124 124),Z3327⟩,⟨Z546,Z1449,Z2472,Z3935⟩,⟨Z791,Z1814,Z2666,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4130,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1008,(R Z2164 u122 122),(R u121 Z3040 121)⟩,⟨Z441,Z1305,Z2341,Z3547⟩,⟨Z597,Z1565,(R u121 Z2523 121),Z3952⟩,⟨(R Z833 u145 145),Z1869,(R u101 Z2742 101),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z178,Z4148,Z178,Z178⟩,Z1106,Z2221,Z3158⟩,⟨Z472,(R Z1363 u155 155),Z2370,Z3746⟩,⟨Z662,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3974⟩,⟨Z891,(R u101 Z1933 101),(R Z2802 u120 120),Z4051⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1167 71),(R u60 Z2239 60),(R (R Z3261 u95 95) u128 128)⟩,⟨Z493,(R u60 Z1404 60),Z2411,Z3913⟩,⟨(R u71 Z733 71),Z1751,(R u60 Z2649 60),Z3994⟩,⟨Z913,(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4110 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z386,(R u57 Z1250 57),(R u101 Z2304 101),Z3375⟩,⟨(R Z571 u140 140),(R (R Z1494 u94 94) u95 95),(R Z2484 u128 128),Z3939⟩,⟨Z797,(R Z1840 u164 164),Z2683,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4134,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨Z450,(R (R Z1313 u58 58) u154 154),Z2348,Z3608⟩,⟨(R Z623 u5 5),(R Z1577 u32 32),Z2541,Z3958⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),Z2758,Z4036⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,(R Z1127 u94 94),(R u60 Z2226 60),(R (R Z3205 u122 122) u128 128)⟩,⟨Z478,(R Z1388 u95 95),Z2374,Z3854⟩,⟨Z679,(R u101 (R u65 Z1704 65) 101),(R Z2618 u179 179),Z3979⟩,⟨Z897,(R u101 Z1937 101),Z2807,Z4055⟩⟩,⟨⟨Z334,Z1182,(R u60 Z2243 60),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z509,(R u60 Z1414 60),Z2420,Z3920⟩,⟨(R u71 Z746 71),Z1755,Z2654,(R Z3999 u22 22)⟩,⟨Z921,Z2028,(R u57 Z2926 57),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4096 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,Z2055,(R u121 Z2936 121)⟩,⟨(R u7 Z342 7),(R u96 Z1213 96),Z2256,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z531,Z1428,Z2434,Z3925⟩,⟨Z769,Z1765,Z2659,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z992 u148 148),Z2126,(R u57 Z3013 57)⟩,⟨(R u65 Z421 65),(R u121 Z1271 121),(R u101 Z2317 101),Z3390⟩,⟨Z579,Z1506,(R u57 Z2490 57),Z3944⟩,⟨Z802,Z1852,(R (R Z2699 u120 120) u124 124),Z4023⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,Z1054,(R Z2195 u171 171),(R u121 Z3137 121)⟩,⟨Z455,(R (R Z1337 u94 94) u122 122),Z2361,Z3644⟩,⟨Z632,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z2565 u58 58) u178 178),Z3963⟩,⟨Z868,(R u101 Z1899 101),Z2786,Z4042⟩⟩,⟨⟨⟨Z190,Z4160,Z190,Z190⟩,(R u7 Z1143 7),Z2232,Z3211⟩,⟨Z483,(R Z1393 u95 95),Z2381,Z3900⟩,⟨(R Z703 u94 94),Z1729,Z2641,Z3985⟩,⟨Z904,Z1957,Z2847,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨(R u71 Z362 71),(R Z1231 u120 120),Z2264,Z3321⟩,⟨Z541,(R u96 Z1437 96),Z2463,Z3930⟩,⟨(R u96 Z787 96),Z1791,Z2663,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4125 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z997,(R (R Z2142 u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u65 Z430 65),(R u121 Z1279 121),Z2335,Z3500⟩,⟨Z594,(R (R Z1522 u22 22) u32 32),(R u57 Z2503 57),Z3949⟩,⟨Z811,Z1866,(R u101 Z2732 101),Z4027⟩⟩,⟨⟨⟨Z161,Z4145,Z161,Z161⟩,(R Z1074 u69 69),Z2218,(R u121 Z3144 121)⟩,⟨Z460,Z1341,Z2367,Z3665⟩,⟨(R Z650 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3971⟩,⟨Z880,(R u37 Z1910 37),Z2798,(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z293,Z4167,Z293,Z293⟩,(R u71 Z1158 71),Z2236,(R Z3258 u128 128)⟩,⟨Z487,(R u60 Z1398 60),Z2406,Z3906⟩,⟨(R u7 Z714 7),Z1737,Z2646,Z3990⟩,⟨Z908,(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120),Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,Z964,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨(R u71 Z367 71),(R u57 Z1244 57),(R Z2275 u124 124),Z3328⟩,⟨Z555,Z1457,Z2476,Z3936⟩,⟨(R u96 Z794 96),Z1817,(R u60 Z2667 60),(R (R Z4013 u22 22) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1009,(R Z2166 u122 122),(R u121 Z3041 121)⟩,⟨Z443,(R (R Z1310 u58 58) u154 154),Z2342,Z3598⟩,⟨Z598,Z1566,(R u121 Z2525 121),Z3953⟩,⟨(R u65 Z840 65),Z1870,Z2748,Z4032⟩⟩,⟨⟨⟨Z181,(R Z4149 u120 120),Z181,Z181⟩,Z1115,Z2222,Z3166⟩,⟨Z473,(R Z1364 u155 155),Z2371,Z3752⟩,⟨Z664,(R u101 (R u65 Z1692 65) 101),Z2594,Z3975⟩,⟨Z892,(R u101 Z1934 101),(R Z2803 u120 120),Z4052⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1171 71),(R u60 Z2240 60),(R (R Z3262 u95 95) u128 128)⟩,⟨Z496,Z1408,Z2414,Z3914⟩,⟨(R u71 Z736 71),Z1752,Z2651,(R Z3995 u120 120)⟩,⟨Z915,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z387,(R u57 Z1251 57),(R u101 Z2307 101),Z3382⟩,⟨(R Z572 u140 140),(R (R Z1495 u94 94) u95 95),(R Z2485 u128 128),Z3940⟩,⟨(R u96 Z798 96),(R Z1842 u164 164),Z2689,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1020,Z2170,(R u57 Z3116 57)⟩,⟨Z451,(R (R Z1314 u58 58) u154 154),Z2353,Z3610⟩,⟨Z626,(R u96 Z1649 96),Z2551,Z3959⟩,⟨(R u65 Z851 65),(R u101 Z1891 101),Z2764,Z4037⟩⟩,⟨⟨⟨Z185,(R Z4154 u120 120),Z185,Z185⟩,(R Z1128 u94 94),Z2227,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z479,(R Z1389 u95 95),Z2375,Z3866⟩,⟨Z685,Z1712,(R Z2619 u179 179),(R Z3980 u22 22)⟩,⟨Z899,(R u101 Z1938 101),Z2810,Z4056⟩⟩,⟨⟨(R u7 Z335 7),Z1189,Z2250,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z520,(R u96 Z1421 96),Z2424,Z3921⟩,⟨(R u71 Z749 71),Z1758,(R u60 Z2655 60),(R Z4000 u22 22)⟩,⟨Z922,Z2029,(R u57 Z2927 57),Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
