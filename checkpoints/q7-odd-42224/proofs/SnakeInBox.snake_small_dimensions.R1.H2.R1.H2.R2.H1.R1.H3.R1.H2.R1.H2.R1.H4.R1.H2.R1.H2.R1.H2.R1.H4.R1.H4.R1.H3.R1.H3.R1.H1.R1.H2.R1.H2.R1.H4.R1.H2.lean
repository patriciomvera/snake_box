import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2437688 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 34638307581975) (lf 4353927054535982366758) (lf 1695916)) (node (lf 1812127763) (lf 140200551866543) (lf 140203907735727) (lf 125357748158536)) (node (lf 981871590655615122) (lf 132505178579145) (lf 3285391) (lf 981871590655615122)) (node (lf 127005875364007) (lf 51133398294557) (lf 15436144742) (lf 127005875364007))) (node (node (lf 10000343173) (lf 3825655833) (lf 7047258185) (lf 117659824472116)) (node (lf 46732801155093) (lf 55531042086981) (lf 679987) (lf 123159530176596)) (node (lf 12819112095) (lf 396363501956268052) (lf 3178785) (lf 12819112095)) (node (lf 837765199746654370) (lf 123709890863261) (lf 116558433779736) (lf 837765199746654370))) (node (node (lf 22541666230281) (lf 67624059232283) (lf 7315742819) (lf 131953610063926)) (node (lf 30238650343447) (lf 3837319128084159971396) (lf 7986667575) (lf 139653010145376)) (node (lf 10805829785) (lf 48934106603545) (lf 3260747) (lf 10805829785)) (node (lf 16040452267) (lf 140202833862815) (lf 13892812828) (lf 16040452267))) (node (node (lf 1433745) (lf 34638576148511) (lf 139104127639725) (lf 14228676692)) (node (lf 101715094462613) (lf 14832771277) (lf 69826438225983) (lf 101715094462613)) (node (lf 55528088969251) (lf 119311441764505) (lf 1409031) (lf 55528088969251)) (node (lf 3959857203) (lf 7181492323) (lf 13892911144) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 4353683833214512447510) (lf 1071984270166769830) (lf 15302230116)) (node (lf 1220629) (lf 1564857) (lf 8855513644349823500462) (lf 14227767375)) (node (lf 51131384569883) (lf 132506252353681) (lf 3178761) (lf 51131384569883)) (node (lf 1384489) (lf 68725718556749) (lf 16912539772) (lf 1384489))) (node (node (lf 1105927) (lf 3825541145) (lf 62129453998121) (lf 131953475846196)) (node (lf 99516339626131) (lf 97926681115943859833552900) (lf 2072757) (lf 138552693194836)) (node (lf 12819095703) (lf 4353854988144777773126) (lf 3244349) (lf 12819095703)) (node (lf 130303739125925) (lf 139103053652125) (lf 126454038577176) (lf 130303739125925))) (node (node (lf 110510650499205) (lf 12752216234) (lf 130857723322538) (lf 12482895930)) (node (lf 84023517546408279781031942) (lf 8560262142083443769540) (lf 8389615675) (lf 139653278580836)) (node (lf 10805813401) (lf 53332287332425) (lf 3277149) (lf 10805813401)) (node (lf 1433769) (lf 8265145767599913156766) (lf 125354795368476) (lf 1433769))) (node (node (lf 927837191354318982) (lf 12819325111) (lf 139104396091565) (lf 15302418532)) (node (lf 7969822190145161576596) (lf 15906480269) (lf 140203706269886) (lf 7969822190145161576596)) (node (lf 55528088969221) (lf 123709622493385) (lf 12483354682) (lf 55528088969221)) (node (lf 3691405347) (lf 55531981545509) (lf 125355600674856) (lf 3691405347)))) (node (node (node (lf 1597587) (lf 104465954168982) (lf 57731273498697) (lf 17047060606)) (node (lf 29139004465171) (lf 680003) (lf 1085498367919587536) (lf 15435874383)) (node (lf 990879889489035404) (lf 5704933395) (lf 3244303) (lf 990879889489035404)) (node (lf 468405150323884040) (lf 139103322218715) (lf 92369177608216) (lf 468405150323884040))) (node (node (lf 581639) (lf 101717107875993) (lf 132506789404873) (lf 109963377180726)) (node (lf 99516339626117) (lf 98530627489893313900199942) (lf 138553767657652) (lf 126458199326806)) (node (lf 1318945) (lf 122610110881991) (lf 3244351) (lf 1318945)) (node (lf 3154468903) (lf 9298167940976408625308) (lf 92369446043676) (lf 3154468903))) (node (node (lf 110512261243017) (lf 33539064504349) (lf 68726792478821) (lf 123157785346106)) (node (lf 100615985488019) (lf 12175328519692063703106) (lf 8255266875) (lf 138554572243056)) (node (lf 10805780625) (lf 48933972287513) (lf 3285391) (lf 10805780625)) (node (lf 1417361) (lf 1013431976714764496) (lf 139648446742556) (lf 1417361))) (node (node (lf 5436088337) (lf 12819292335) (lf 8855504637150434525356) (lf 16107724912)) (node (lf 10404368998033204142098) (lf 909391) (lf 1024113) (lf 10404368998033204142098)) (node (lf 1368103) (lf 6376087635) (lf 1105999) (lf 1368103)) (node (lf 33538661720085) (lf 486445941139456036) (lf 139649252048936) (lf 33538661720085)))) (node (node (node (lf 2483101701) (lf 31339772813353) (lf 7047274537) (lf 109963242962996)) (node (lf 29139004497941) (lf 1613893) (lf 1007715) (lf 16913129596)) (node (lf 4228112407) (lf 46734814781461) (lf 3277079) (lf 4228112407)) (node (lf 102816082665643) (lf 123709890928845) (lf 102264782405656) (lf 102816082665643))) (node (node (lf 1630343) (lf 833265998702641304) (lf 132506789388457) (lf 117659958689846)) (node (lf 7822230220957683957892) (lf 7896134315035445444742) (lf 974903) (lf 125359358771296)) (node (lf 53328528744465) (lf 118761685827734) (lf 3211591) (lf 53328528744465)) (node (lf 1433767) (lf 140202833862875) (lf 102265050841116) (lf 1433767))) (node (node (lf 918828891648401540) (lf 1423171021246464028) (lf 13429734148749317144652) (lf 138550948364346)) (node (lf 3246879176145877778452) (lf 1053962173398220994) (lf 8389501021) (lf 3246879176145877778452)) (node (lf 3615787041520735256611) (lf 6510288921) (lf 10201653272) (lf 3615787041520735256611)) (node (lf 16174620817) (lf 1013430876934635680) (lf 102265856147496) (lf 16174620817))) (node (node (lf 14027071633) (lf 17114325151) (lf 132507192090855) (lf 17047249022)) (node (lf 120409073885339) (lf 1958095) (lf 3195139) (lf 120409073885339)) (node (lf 56628540137507) (lf 122060556427418) (lf 14362402902) (lf 56628540137507)) (node (lf 270246767524872212) (lf 1892455) (lf 1409091) (lf 270246767524872212))))) (node (node (node (node (lf 1106053) (lf 2287648496959042666518) (lf 130857454854342) (lf 14228488276)) (node (lf 3025491222364862709779) (lf 140200551866527) (lf 140203773485287) (lf 126457259802696)) (node (lf 981886983818403986) (lf 132506252353741) (lf 3293443) (lf 981886983818403986)) (node (lf 6715398561535624495238) (lf 53332555767885) (lf 16107044871) (lf 6715398561535624495238))) (node (node (lf 11074084997) (lf 31339638497305) (lf 7047258153) (lf 123157382692916)) (node (lf 46732801187861) (lf 55531042021381) (lf 549504032302579762) (lf 125358553464916)) (node (lf 10671579287) (lf 414379549934518292) (lf 3277089) (lf 10671579287)) (node (lf 1053937981860438178) (lf 139103322218653) (lf 117657945423896) (lf 1053937981860438178))) (node (node (lf 40134926082057) (lf 4501284810151336230938) (lf 16040960235) (lf 138550679928886)) (node (lf 47832447000599) (lf 3837319124235667931144) (lf 8523849851) (lf 126459138850916)) (node (lf 123705863954585) (lf 5973401673) (lf 3293515) (lf 123705863954585)) (node (lf 12819226791) (lf 140202699612375) (lf 116558702215196) (lf 12819226791))) (node (node (lf 1302663) (lf 69823216705591) (lf 139104396091621) (lf 14362001475)) (node (lf 119309428007061) (lf 14027432077) (lf 17114710238) (lf 119309428007061)) (node (lf 55528894275619) (lf 123709622509769) (lf 1409159) (lf 55528894275619)) (node (lf 3557187619) (lf 6913024035) (lf 116559507521576) (lf 3557187619)))) (node (node (node (lf 1204359) (lf 4353710855362368028694) (lf 130857387475110) (lf 15436447846)) (node (lf 15944596496403) (lf 12752191648) (lf 1974385) (lf 14228774996)) (node (lf 720662262378037388) (lf 8855378520966094717072) (lf 3227913) (lf 720662262378037388)) (node (lf 22542605918217) (lf 68725718556701) (lf 17046683655) (lf 22542605918217))) (node (node (lf 73735) (lf 12416639157) (lf 7047028777) (lf 138550545711156)) (node (lf 86321931657349) (lf 125908377215173) (lf 1876181) (lf 139652204838996)) (node (lf 14966579351) (lf 4353854988144777773078) (lf 3309885) (lf 14966579351)) (node (lf 130303739125901) (lf 8265136760400524181660) (lf 131951596797976) (lf 130303739125901))) (node (node (lf 110511187370117) (lf 12752216218) (lf 1941613) (lf 13893058618)) (node (lf 100615985504407) (lf 8560262138234951729288) (lf 8523833451) (lf 131956831289446)) (node (lf 123705863938201) (lf 6510288981) (lf 3277151) (lf 123705863938201)) (node (lf 16174669993) (lf 9371954918371161129118) (lf 126454307012636) (lf 16174669993))) (node (node (lf 1187857) (lf 12819325103) (lf 139104127590573) (lf 15435874371)) (node (lf 7969822190145161576584) (lf 663631) (lf 1040509) (lf 7969822190145161576584)) (node (lf 55528894275589) (lf 123709622493337) (lf 1105987) (lf 55528894275589)) (node (lf 3691405331) (lf 59930430971973) (lf 126455112319016) (lf 3691405331)))) (node (node (node (lf 1597603) (lf 101167352037526) (lf 57731273498665) (lf 100067638165556)) (node (lf 46731190509587) (lf 811075) (lf 974947) (lf 16107044943)) (node (lf 2214846491) (lf 5839151123) (lf 3260687) (lf 2214846491)) (node (lf 468405150323867656) (lf 123709890977949) (lf 11543969816) (lf 468405150323867656))) (node (node (lf 1122439) (lf 12416622761) (lf 132506789404841) (lf 12214460470)) (node (lf 117110136348821) (lf 98531217785703672605851654) (lf 1040503) (lf 131955757547606)) (node (lf 18144022470681) (lf 122060287959238) (lf 3350935) (lf 18144022470681)) (node (lf 7449468967) (lf 1826911) (lf 11544002588) (lf 7449468967))) (node (node (lf 95118293082253) (lf 68723570860085) (lf 68727060930661) (lf 125356808634426)) (node (lf 6715326495144419672198) (lf 1794253) (lf 8255135803) (lf 139654083887216)) (node (lf 123705863905425) (lf 5973385241) (lf 3252619) (lf 123705863905425)) (node (lf 1974445) (lf 1013431976714764448) (lf 11544100904) (lf 1974445))) (node (node (lf 14026940557) (lf 12819292319) (lf 1957999) (lf 16912449603)) (node (lf 10404369013426501156891) (lf 1712335) (lf 1024097) (lf 10404369013426501156891)) (node (lf 30239321546787) (lf 14967087323) (lf 1695879) (lf 30239321546787)) (node (lf 270246767524986916) (lf 468429893160960036) (lf 12081004596) (lf 270246767524986916)))) (node (node (node (lf 4630585349) (lf 3825655861) (lf 57731273269289) (lf 12080242740)) (node (lf 46731190542357) (lf 46734412161093) (lf 1007699) (lf 17046683727)) (node (lf 6375858207) (lf 51132995510293) (lf 3162395) (lf 6375858207)) (node (lf 102815948431523) (lf 139103322218709) (lf 13087473688) (lf 102815948431523))) (node (node (lf 1122313) (lf 1531963) (lf 128108474212521) (lf 123157516910646)) (node (lf 7822230220957885309060) (lf 8486430125394151096454) (lf 8523800631) (lf 126458870415456)) (node (lf 10625756950164884652048) (lf 122060220711062) (lf 3227975) (lf 10625756950164884652048)) (node (lf 1564847) (lf 123710025195679) (lf 10469531676) (lf 1564847))) (node (node (lf 9961593105864873607174) (lf 1423205656064114716) (lf 132507057873125) (lf 139650460008506)) (node (lf 3246879172297385738248) (lf 6241755205) (lf 8389369917) (lf 3246879172297385738248)) (node (lf 11476983971) (lf 5973286937) (lf 10469212167) (lf 11476983971)) (node (lf 1974417) (lf 6913040483) (lf 13087604776) (lf 1974417))) (node (node (lf 1712273) (lf 105015911309487) (lf 140203907735787) (lf 13422420040)) (node (lf 102815008776339) (lf 1712209) (lf 3227907) (lf 102815008776339)) (node (lf 56628540203047) (lf 1810525) (lf 15033491552) (lf 56628540203047)) (node (lf 101167217803412) (lf 4353927054535982596166) (lf 1597612) (lf 101167217803412))))) (node (node (node (node (lf 1204357) (lf 4353710855362368127014) (lf 130857454854310) (lf 14362706006)) (node (lf 10134659219) (lf 140200551833775) (lf 140203773485231) (lf 131954818023496)) (node (lf 981886983952621714) (lf 132506252353737) (lf 3326211) (lf 981886983952621714)) (node (lf 8486285992611741450374) (lf 68725987057749) (lf 16107233392) (lf 8486285992611741450374))) (node (node (lf 11074183301) (lf 3825639465) (lf 57731139051561) (lf 125356405981236)) (node (lf 46732801122309) (lf 97926090784102505085681668) (lf 2072805) (lf 126458065109076)) (node (lf 12819095707) (lf 990910679573102740) (lf 3309867) (lf 12819095707)) (node (lf 11611234445) (lf 121510330736797) (lf 123155503644696) (lf 11611234445))) (node (node (lf 79790579942186610048679940) (lf 4501275802401721630746) (lf 15906726059) (lf 139650191573046)) (node (lf 47832446984211) (lf 3837319128084159971336) (lf 8389615723) (lf 131956697071716)) (node (lf 15100813471) (lf 48934106505241) (lf 3342667) (lf 15100813471)) (node (lf 16040583343) (lf 140202699612319) (lf 117658213859356) (lf 16040583343))) (node (node (lf 1433735) (lf 69823216672799) (lf 132507057823949) (lf 14362894422)) (node (lf 6789122479188201341064) (lf 14832738501) (lf 17114710206) (lf 6789122479188201341064)) (node (lf 29139809902597) (lf 123709622509721) (lf 12080701492) (lf 29139809902597)) (node (lf 3557187603) (lf 1876069) (lf 117659019165736) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 855785096552431766) (lf 1908841) (lf 16107536496)) (node (lf 29138736029715) (lf 565315) (lf 16175194349) (lf 14362001487)) (node (lf 990879889489084564) (lf 5839167571) (lf 3162383) (lf 990879889489084564)) (node (lf 468405150323884068) (lf 105181121531399715726917660) (lf 17046757502) (lf 468405150323884068))) (node (node (lf 188423) (lf 12416639145) (lf 132506789404901) (lf 139650057355316)) (node (lf 99516339658901) (lf 8412670172895966150788) (lf 1876149) (lf 123159664394326)) (node (lf 14966841503) (lf 4353827965996922093590) (lf 3326269) (lf 14966841503)) (node (lf 15906218125) (lf 9298167940976811344028) (lf 138548666662936) (lf 15906218125))) (node (node (lf 110511187435657) (lf 104466155389082) (lf 62129722712165) (lf 116560715481146)) (node (lf 118208171548823) (lf 8560262142083443769480) (lf 8523833435) (lf 138553901154406)) (node (lf 10805813393) (lf 53332287332377) (lf 3318163) (lf 10805813393)) (node (lf 1974447) (lf 1843297) (lf 131951865233436) (lf 1974447))) (node (node (lf 2214731785) (lf 12819325087) (lf 130307497500845) (lf 15436636262)) (node (lf 7969822190145161560200) (lf 647239) (lf 1040497) (lf 7969822190145161560200)) (node (lf 125906229502117) (lf 123709622395033) (lf 1597575) (lf 125906229502117)) (node (lf 3959840803) (lf 59930162274341) (lf 131952670539816) (lf 3959840803)))) (node (node (node (lf 873787397950718084) (lf 104465886920854) (lf 7584161895) (lf 102266661453876)) (node (lf 46732801122323) (lf 1614019) (lf 974931) (lf 16107823216)) (node (lf 4228128799) (lf 1744981) (lf 3326223) (lf 4228128799)) (node (lf 8560118005452542083208) (lf 121510733455517) (lf 98966247473176) (lf 8560118005452542083208))) (node (node (lf 1237127) (lf 12416622745) (lf 128108608430249) (lf 13893025846)) (node (lf 7822230220957885309074) (lf 98531217821735768159698950) (lf 974951) (lf 138552827412566)) (node (lf 18143888220177) (lf 999917878962077846) (lf 3178821) (lf 18143888220177)) (node (lf 7449600047) (lf 69825364418591) (lf 98966515908636) (lf 7449600047))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 62129722662989) (lf 126456320278586)) (node (lf 7896026205551422750854) (lf 1925325) (lf 2072701) (lf 139654889193596)) (node (lf 15100813465) (lf 6510288969) (lf 3187075) (lf 15100813465)) (node (lf 1384593) (lf 1013431976714698912) (lf 98967321215016) (lf 1384593))) (node (node (lf 1187977) (lf 17114325175) (lf 62129856929895) (lf 16913031292)) (node (lf 102815008792731) (lf 1695943) (lf 925793) (lf 102815008792731)) (node (lf 30239724216359) (lf 14832853147) (lf 14227767303) (lf 30239724216359)) (node (lf 270246767524986900) (lf 486445941139210276) (lf 12215222326) (lf 270246767524986900)))) (node (node (node (lf 2483200005) (lf 31339772715033) (lf 7584161893) (lf 13893009460)) (node (lf 29138736029701) (lf 55531042054213) (lf 811091) (lf 17047347326)) (node (lf 10805829787) (lf 414379549934633028) (lf 3244315) (lf 10805829787)) (node (lf 129205167038635) (lf 123709890928797) (lf 109961363914776) (lf 129205167038635))) (node (node (lf 22541666164741) (lf 67624193466427) (lf 1925227) (lf 125356540198966)) (node (lf 1237015) (lf 8486466157489704943750) (lf 7986798679) (lf 131956428636256)) (node (lf 10805829789) (lf 1777753) (lf 3342663) (lf 10805829789)) (node (lf 1958063) (lf 140202833862871) (lf 13087506460) (lf 1958063))) (node (node (lf 1187975) (lf 1564735) (lf 139104396091627) (lf 647235)) (node (lf 3246879176145877778440) (lf 7315497029) (lf 563017030879117372) (lf 3246879176145877778440)) (node (lf 1351717) (lf 123709622509781) (lf 10470088732) (lf 1351717)) (node (lf 1080959579624636560) (lf 7181475939) (lf 109962437656616) (lf 1080959579624636560))) (node (node (lf 1204243) (lf 105015911309471) (lf 140203907735783) (lf 116561655005256)) (node (lf 120409073901723) (lf 101553901350691461298487312) (lf 3252619) (lf 120409073901723)) (node (lf 100617059377319) (lf 53332555817045) (lf 15301927012) (lf 100617059377319)) (node (lf 1499191) (lf 4353927054535982596134) (lf 13423181896) (lf 1499191))))) (node (node (node (node (lf 1335429) (lf 4353710855362368126998) (lf 127558852591782) (lf 15033794656)) (node (lf 10403111059) (lf 140200551833759) (lf 140203773452463) (lf 138551887888456)) (node (lf 1286173) (lf 123709085524113) (lf 3350935) (lf 1286173)) (node (lf 8486322024707295297670) (lf 53332555767837) (lf 16912449543) (lf 8486322024707295297670))) (node (node (lf 7231862348606289805445) (lf 3825639449) (lf 7584161833) (lf 126455917625396)) (node (lf 86321931657363) (lf 97926681079912863791333380) (lf 2072789) (lf 131955623329876)) (node (lf 14966579355) (lf 1761367) (lf 3178813) (lf 14966579355)) (node (lf 15906218155) (lf 139103053717661) (lf 125354526933016) (lf 15906218155))) (node (node (lf 79791760605864921497911300) (lf 4501284809600976371738) (lf 16040943787) (lf 109963645616186)) (node (lf 84023517438318590189256710) (lf 3837319128084159954952) (lf 8389615707) (lf 138553766936676)) (node (lf 88521223381137) (lf 5973401625) (lf 3178833) (lf 88521223381137)) (node (lf 1433773) (lf 140202699579551) (lf 123155772080156) (lf 1433773))) (node (node (lf 1433759) (lf 11732696719070832476190) (lf 139104396091597) (lf 15033983072)) (node (lf 7969714099905612644488) (lf 14832738445) (lf 17114579134) (lf 7969714099905612644488)) (node (lf 55528894308389) (lf 119311441666201) (lf 12214919222) (lf 55528894308389)) (node (lf 3959873587) (lf 59930162520133) (lf 123156577386536) (lf 3959873587)))) (node (node (node (lf 1335443) (lf 104465954168998) (lf 7047274597) (lf 16912842876)) (node (lf 46730922074131) (lf 581699) (lf 16175194321) (lf 15301640271)) (node (lf 990879889489084556) (lf 6107603027) (lf 3211535) (lf 990879889489084556)) (node (lf 3837174991453258285064) (lf 123709890978005) (lf 85772107743256) (lf 3837174991453258285064))) (node (node (lf 319495) (lf 12416639129) (lf 128108608659657) (lf 13087719478)) (node (lf 117108525703317) (lf 56630687899719) (lf 1745077) (lf 125358687682646)) (node (lf 8191210140627843104918) (lf 4353854988144777674774) (lf 3211583) (lf 8191210140627843104918)) (node (lf 1433647) (lf 9298154428528259072156) (lf 139648178307096) (lf 1433647))) (node (node (lf 110512261177481) (lf 12550750362) (lf 68727060930667) (lf 117660227125306)) (node (lf 118209782161559) (lf 647245) (lf 8523833403) (lf 139653412798566)) (node (lf 15100813469) (lf 5973385289) (lf 3309933) (lf 15100813469)) (node (lf 1417385) (lf 123710025212065) (lf 138548935098396) (lf 1417385))) (node (node (lf 5435957257) (lf 17114325179) (lf 139104127393965) (lf 16107044931)) (node (lf 1269787) (lf 778319) (lf 1040481) (lf 1269787)) (node (lf 8412490009117514285188) (lf 1794139) (lf 647175) (lf 8412490009117514285188)) (node (lf 1482805) (lf 486445941139456068) (lf 138549740404776) (lf 1482805)))) (node (node (node (lf 1409359877) (lf 1515577) (lf 7047274569) (lf 13087703092)) (node (lf 15944596496389) (lf 1630403) (lf 974899) (lf 16912449615)) (node (lf 2080595991) (lf 51132995625029) (lf 3227927) (lf 2080595991)) (node (lf 1342130966160039970) (lf 139103053766813) (lf 100065759117336) (lf 1342130966160039970))) (node (node (lf 1368199) (lf 12416524441) (lf 132506789388489) (lf 116560447045686)) (node (lf 7822230218758660702340) (lf 127008023060679) (lf 974935) (lf 139652339056726)) (node (lf 53328528777241) (lf 122060287959190) (lf 3342661) (lf 53328528777241)) (node (lf 1433771) (lf 105785658228184424664121374) (lf 100066027552796) (lf 1433771))) (node (node (lf 112711552966797) (lf 68723570810909) (lf 68726792429645) (lf 131953878499386)) (node (lf 1253401) (lf 1925339) (lf 68727732019293) (lf 1253401)) (node (lf 15100813457) (lf 53332287234073) (lf 3219847) (lf 15100813457)) (node (lf 1974441) (lf 1013431976446263456) (lf 100066832859176) (lf 1974441))) (node (node (lf 1319057) (lf 17114325167) (lf 69826572574823) (lf 17046683715)) (node (lf 120407194837147) (lf 1827023) (lf 3162371) (lf 120407194837147)) (node (lf 56628540153895) (lf 14967070875) (lf 14228185172) (lf 56628540153895)) (node (lf 252230719546621972) (lf 1062977070777794724) (lf 12483657786) (lf 252230719546621972)))) (node (node (node (lf 4630683653) (lf 3825655849) (lf 62129454227497) (lf 116560312827956)) (node (lf 46730922074117) (lf 46734143692805) (lf 811059) (lf 117661971955796)) (node (lf 10805829783) (lf 414379549934632980) (lf 3326235) (lf 10805829783)) (node (lf 129205167055019) (lf 139103322218701) (lf 10201194520) (lf 129205167055019))) (node (node (lf 40134925950981) (lf 67624059232299) (lf 7449976939) (lf 126456051843126)) (node (lf 30238247673875) (lf 1646665) (lf 7986798647) (lf 138553498501216)) (node (lf 123705863954589) (lf 5973401685) (lf 3244363) (lf 123705863954589)) (node (lf 11745452199) (lf 123710025162911) (lf 10469629980) (lf 11745452199))) (node (node (lf 1302673) (lf 34638576148527) (lf 130307900350637) (lf 1597519)) (node (lf 3246879176145877762056) (lf 14027432133) (lf 16980476124) (lf 3246879176145877762056)) (node (lf 29139809902627) (lf 119311441764553) (lf 11275395112) (lf 29139809902627)) (node (lf 3691421747) (lf 6778806307) (lf 11274936360) (lf 3691421747))) (node (node (lf 1543675923) (lf 140200551866551) (lf 132507192058031) (lf 117661166649416)) (node (lf 120409073868947) (lf 123709085556937) (lf 3260675) (lf 120409073868947)) (node (lf 127005875314855) (lf 68725718605909) (lf 15435874311) (lf 127005875314855)) (node (lf 30239992635415) (lf 4353900032388126785574) (lf 1409103) (lf 30239992635415))))))
set_option maxRecDepth 524288 in
private def p2437688 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x522cdc59b002916f631780148aaf185c00a45558cca00522a9c66d002915462de80148a9b19a400a45438cf2005229dc5db002914ce2fd80148a5b197c00a4297852e0052282c5330a09147e299852c8a3714cc28f42d18a9a0b42000c54d000113fe2a884fe8a2f154c28b45118aa614ea27cc55709f1016e2aa805a8a1b155428d42d18a860b4202dc50d00b5140e288805a8003140c00044ff89fe0002282c505000105f6118817c8ed300b43b4473d867e1d52156c2290e790a5614a82ac86570d0419542e987520ba2393c1550e351c9620787248977079c25d42a7851a0a9a1dbc2ef076d0aa614682a8854b0a3415240478056011a022c02b00890ad601882b4856700c415942b180620ac217ec2eb05f9032601680c8818f00b4063430b85f21c9a179c2f30615035601a80d481a700d40694185806e0612244c2f90911060e01b8182830f00dc0c343cb85ee0f2a1e4c2f707910af614b82bc85730a5c15c42bb852e0aea0d1c1c103451be601a86f88f9b0c1c03447cb87b60ff23e4c3bd07a50cae18680c306550b2e15b82ca8a27144c02d46d983be1b623e1c311094513e627c80008eef108c21386c48e5f0a741fa46f586961d9228ec3f109f7127c0fb448f877a0c141b183d0875b0f041ea848f09d103c6078800109f61472141c2830dea0eb42c946f58e5e0a0c37a85b30146095c1bd8776875b1cbc14183ac8eef0d4c3e146f58c02158c2fd84f309e213ac303860d0c221bd4394847b0eed0eb63e5831509aa0eb43e447cb84ea1eca3e4c22f05151f0e11387628f8307843db47ab86a61eaa3dfc035006e08523d3c4f10f7d0a0e39787a703a6071c0e887c30f820a0a3e3c227044a1642141c4f10b0a01a427582830da51f1601a803704191f0e13a87c30f821e1a3e1c4eb0b191dfe325877e8f8313c434a47bf89d61b4a3dec05101d91eee0ce82488f7316440b385a68f6f02840fa47b1890213923d5c0a10ec91e5e0b386c48e5f1ec42fa821b03be1e5c27887ab0f6218042fd86f50ac61834275872f0c211ed60ed87168f6713ac30847b18f5613c427587b103a61a523d8c1d303a2161436987af8e8e1c5c14147ad8f160c723d5c7a709e6181a3d4c26f0de21ca23d3c4f309e2074c35e452180b614342aa85208f4b120c272478185ee0bcc1eb464f8ad21e04327440782e205dc203860a8a271544289475389661d4a3d1c34b06a616923d0c1670c1118e625b84b90c711e7e0ef82048f3b086c11385968f3717d40e986408f330c3419f80a3063d1e5e3c485b28e5f11ec39743af820e0eba39dc0a30e751e061b18780879f0f3c0ab86ef0e2e120427447958e0217b2375c1df04361baa3c9c0a1063d1e4605e82088f1f095c0fa478d82ce07da3c5c49d06320fca3c4c2570db105f6108820f019605f21d6c14902aa0eb23a1c12900d10b96259874285930b9417082c88f0f09cc13880688f030ef41eb83070f011bce10d82250bad17762ee842b082e17aa2eec6f30bb91c2e051858e850f07543854285850a0a1c0344785860e0f5a3c1c0cf01d51e0638b84e687630c3419643ad87620b4c1d6477f8ad201a20d1c44703451df61a7874c8ef7014c0a3811089ef155427b80008ef302fc06d450b8aa6142a3bbc28709c91dd623e84028ee7028c3b1c76303e915162a282d08ee3077c104476f8132070e12881f48243084c10881c302410b2e02882ca8edb0e1418f476b89360c7a3b4c0c1017e1b923b3c1df03ed1ba612986e88ecb07dc3b1c4a1063d1d8606184c1040d1d7e0e88747838e01a21abc3570e8d143e287805a8ebb02640fb475b824e04123acc46f09bd1d5e1c3831e8eab0c3418f47538972191229fc53f05a11d46225874f86f6137a091c37b0691021e04381228e9b0fcc24e832086930d243a5c29d06451d2606782108e8f04dc3a2c04301bd1d0e25a86ce8e83089c2a0c0a103ed0ba60a484df05d20442280c2d10a02150239fc17504be0812091c12302091cf6021835b01b5101e15b842f080d1bb625f86ec8e77077c10d81f48e73104c39bc17703191cd605081f88e6709a4125407780ee01a2398c0cd066d1cbe3948279078213a2396c45d09211cae1dc84e28397072c034472983b60734034472780ee06f4034472587b60fc2391c30d065501be161806f058112ee25d8263040d09f613d806901ea09f4125427b833209ec12442838782139a140c281050601a2390c3bd09cd1c7e1c2832284db09ac136471d85fe0f6238dc30506da0f6238cc28b0e2f09dc13c80688e2b09a4108417d82fa01a2389c47d09c91c4615b83388e1f09d42724295852a0a5c165426d84da01a2090c12100d11c36138820c8e170724034470984de092a383c26f09cd0ab616682cb05be0ab2382c15501cd1c0e18683208e03073c0eb860c8dff0e1c1a583228cc3198400a46fd8aee1a2c03446fb824e040237cc123010e034a37bc17707f91bd61d0839305b11bce20c86828de303d41254515897e0ff424f82088a0f14f402d85070a291bbe0a2815700d11bb60bb82048dd7059c0f946e983c207d2373c30907a905be002800f02dd1b96000805b09f2155c28744fd800213ee27e84fa8dc7077c0fa46e1817a081a36fc1df043607da36ec2a10db7000416884fb0aa614fa36cc0a303e91b5e19584a1040d) (q (ReplayFast.packedGroup 6 0x1ff2287c02b0a1d1b5e26086d68dcb00bc3724781897e20ea3bec7810f99034600580d08a6b08b43be428d851a14d2198c42d066104863aa81208c97088c325476f83c21dba041c1eb01050d1610e83448e470cfc39142b580620ad233cc229101514ae230852a857b180433c403980720af215dc03905751ffe34e8009108114f618783110a0a14f42a282b10ffd143e020803d0a1d1f7e0cc824888230f6c20887de849f0674127434582ee0d12421c38f0732004a420c69d0026004429d483788c2137a40dc269041d1df63be81d50f0d202e11385d48bb3058c2ec42b980720ae2400c3a909bd1fc611382210c251df614581c90299193616a864c8eab00d401b82128e37202c196468b8c1e094c2f9464d85ae0eaa17cc2770f6103463c380d100d10bde17c82f709c5034606882108c3b0ee427345c187161d5220fc425083d102605180990b4104762e0861c80ef047403b433b886a0adc20440d38022004c14b8553077a0cec199836501a5192e0b381e5011a07da323c321093a0fba2ecc3ed0d160c3c19043dd87ba20022b4c569039e17da2b4c5690b3202642ec8167044a108c0fc82570cb2026411284a70bee19343d5837b0fe2137a2b4c5d90ad2191c325864d106e2102325c1670846028c2cdc29d0ef915a60b382250ad2194427986590c96166c42246f588f61c3a325c5690ca213cc32c83871089166e05186f48a6b13dc29a82a48ad30db40aa864b0ad2210c12b85f70cb2129c32680a30b360f6438d83d3060e195c40d84ed0cb5166e253864d02aa0dec39e859b0cb613b40e98656908f121c13b84e4908720dc32c8843108b129c326484382ce089405181f89083129c32c430b82c613f20a6c14d027a01a2173c10d02160b9c02c411f84ea0a2c08f830a907f0ef4271412d88fa138c09684e4907b03dc1bc483b8dda05dc24f83fc90731ed4389483789e2195c0e985f6906b0abc194481f81361d52372c17502e61b92095c12b01a50d1625f80c3068a0abc41a450f903e143a41ac20910671284196483188a2058436d482f81b613ee047809f09f1047e08f8210883f0a7427d419582ce0fd2012c41f02ce0632010c021004a0652416c2af08011fae1868328889b11343f5482b81320d5a414c2af07f502ee2828536816b02d400280ba8003000412d41c5838a122227dc0a109f513fe104820509fe046428c80c6904f1254186831107fe209627c8539056107660b581f6839707640e544fb8446059c27d816707e51f361e983d907821f32411c38f07720f4a410c03d012e037a40fc1e903d613e240ec3bd0665121624284e486631dd423e833109d11c0e1a087028eab0d043aa481b87821d1a40cc34d0ed9205e0f382630dd92056130825f0a05204e02c811090230c141b183d8901f0a2c0e88716901b00f406d42a78a6e0a9a39fc1e70e7d1a660f380c10d31202e24e83fe901311ec27148018a7e0f7c27e474d877a200212cc4fd0a5209622a7c2a302d21d3222cc1e70dd90b4622c82d10a9d201e187831c8cfb0d6c33e480580860b1208bc119022e091a3f6c3df0fd9200e13a872090030d8c1e947ff88ea0fea3f4c22b0fd20a2a1d6c3ad0e511ff6102866d040d1fee25686c68ff304dc06c469984c2081a345c455089a0fb42a285050622023c19045738d32004c00480110ae516f634585bc8fef010409a80de8fa31f44295c46908de005634a80130012004400a446388c611a42954723896e1c8a3fac30507a9118e30684630c111fce2f9846f08c214923f8c44b08d6194c3f7c1670a391fb60b083f08bc3059c36f438d8a020e3200cc18d00320642295c46b0d890006000852a8a930b741914501863e0b6c190438d8a0215241c645218a4204ea0f6c1ed02c20f7c3c584a28a67178429947eb88aa14fa299c0090026004429947e984e61ca23f3c44d07ba0fc23f2c30f06fa0c7a3f1c18d02e210122dec0090b7919d614582730ebd18d618687568c3b002433a45258c3a14922aec63500260024008855c8eaf0d3404d87568fc30a641f947df853a0fca3eec37d070615123edc5030a220aca3ecc4bf02ee104c1ed83fe8faf049409683788fab11a426f4139808204e406f4429808610a40c947d3843a037c06c80410ed1020e18880bf01051f46300860d08ce19e600486788f9f0c4418f4525802600440048556832f000429281968cf30044009852c8ceb004c008854c8b7b004c2de466d82ea19b2338c761065609741d984e68cdb05cc3b44507853e0c8a15ac2ed0a0e0ad2201c483080519a624184488ccf09a4117875f01960842332c7bb0021198607c87328cbf078c0f284fc8c9f03f43994617838e074430b462f87ba128a30bc26d00d203d412645fb8b62059c2e445db83be081a2dec0110aa9166e325864e8657130419540158b0a00522bbc57b0bf515ce2c485da8adb15642cd455d8ace16f22abc5650aad15562bb86608aa715e42aa45518b02154a2a6c55d0aa1150e2be854c8a7716342a145338abe14ea296c5630a650b662b982d885eb15c4296429780720a5a15ec2f505790ae617a82b885770bd415d42b585da0ad2159c2ed05650ac617682b0856b0a3c15a42b3851e0aca158c28f05610b662b682d88027004c16c400980120b62008c01105b1005633880148bf7199c00a45db8cea) (ReplayFast.packedGroup 6 0x1563a984b3108e089425c820f0b2e09d443884e70f1e0f1c43684a7094a1efc2d380690e2a0224204858f029a0ea402a486d8012004c4364753896612dc10786390b461c3613a822f0f8a047a35bc30307a112ce3a984b3041e16bc2c684b70d6e033c4408181845e05440c0870c910312cc10785af0ea608bc2c686750c2108c63d386d4841b08c40bf820c90df0f1c034415182a20504034486d802215b242fc0090022004c2a140d38012034a0bec23102f921760678365077a0cda142c07b092105f63aa828502f9051e0268146907301340344147828e03b23f0c493053a10941f9420f844e083a3c7c3c309cd19f61a9867c883f13c43594297871e0a5a13ec4830815083e13e84b50a6612e413e841f041e159c3c78279050d1e3e25c85670c72139c1e382868dcf0e5c1d4855c8cff1bc40344533839e182a229c4b5096e1ac2107c17f04ea08b41074429894e1b3220fc4b30b1a0b943a9827d02fe08b440d865b0ede14d42e8427d896609f42f884b7097217942eb82750e4209f42f384f304fa179c1ac84b30be212e42eb8275096e179425a85eb092a125c2f7887109ce0f0c299841f094e178c050879303ee210c237874e883f09f425285ee84fb114c20f827d0dce19fc25a84b9050610a413a86390c7e18dc1de838f0ebb0a5c24184e288530a0c39084288e3b13c4353429787320d7441c800900220a5c1994429896e10a434f467f88a61b9c13e867f04ea09dc25c86390ace0ef437783d306ba217a33fc4530dce09f433f8721096e1abc42e869e8cff1c84214c4b7096a187431c86b10d5e21c40b3886f0e2a02642e2814f0e3a19fc21488768dcf09f422984b3092e1b240b3878f0dce0e743ae85d08f1f12cc13e86c910ba1aaa373c4b3096e1adc1ae842302ce125c0fb849301121f84192427d8972114c13e841f0dce0a0c436872104ea1e3a436c4b711020e6434f46e78972114c13e841f10da09d413c82770c72159c1de86ef00d21b9c43dc4f10c8121b620f845304fa12dc25a87210d6213c443b478f895618da02ac05502211c761cc83690e3909f6259841f09561aac050878f04fa17423c7c4970f1d09f6259841f09561aac3a984970f6e163412986110cb6074413e441f88a621b444184b7097221ec25c8885077a129c390827504f209dc31e86370ace107c37780690c620c1c443c36307ad221625b84970d5e059c25385410d3d220e229886d0966125c36a86c902ce129c2a086aa90db21b425c84b7094a21ea440c4b7096a18e435882750e1e1874241886e90f7190c40186b490df002400880130aa521b62598869894a1b5240cc0110012004c2bb445390da114c43480a1097212d443d8495103121a605084b3092a2064360445390da21bc229831510d1114e437886d0142114c38a86c688a721bc440886d06a6028425c84b7092a125c38a86af0c7a09d438784e709060f0c0fb879310860dec26f846f08a60044004854290df21bc25286be90df220425c8883094a21ba441c4b5094a1b32437c86f0c85220643680a109661b5425287150d9121fe12981f290eb21f4366486d90da21d435084b50d4a12e431b887309ea1a9a43ec4f30d7521de25b863910e61aca43ac87510da12e425a887710f71aec31d887309e21af243cc1d30c1521de279887590da12e425a84a70d7e190c366886f90de21ce23e870e8aa3004400980090aa121c6241870e90df13d4368486d89661aac25986c1094e13cc36a486b88fa20fa434c4b50d4a217436148678856109c342486585760cca08fc11f0e1d218e36083a30ba1218608c80dc90a711f420248438f42174a095c12b06650bde17b885280eb0bdc03a428785ee0a1a229c2f708a51ed617b87b490730bdc421407785ee01da069c2f701a5034617b80d08a6b0bdc29a414d85ee0532407c2f710711ebe17b87ae8fd30bdc40741cb85ee072a1d6c2f707591ea617b87e88ceb0bdc33a400985ee0022008c2f70021199617b86648ebf0bdc3af461785ee185a009c2f70025199e17b86668f0f0bdc3c3428585ee0a123a3c2f70e8d0a0617b82808e2f0bdc38b43cf85ee0f3a394c2f70f5105f617b817c82430bdc090471985ee1ca2377c2f70ddd0dd617b871884fb0bdc13e426d85ee09b2034c2f700d10416085811106ea041242fc5d70c7a18dc42ec0a10e2b125c3c64601817a1c52155c2ab06490bde30082f690b708843b0460189da180234ec6e504110f7e05185e0838707840e1415987be05620c1c15b03051a561d184de8c03180434a42f785ee1a7240bc21f102d18060e9860080ff01fc104485983d602fc10448578d4602842d34855815a07ea105c6c302ce189a101c20b092e080a284c49f0926081227bc4f70a11214e0cd800d0c2d1e5e2f687970c51114e237846100250fd622983f48bb302840ec85d903ed214604f854e909f023c3e747438e86190425484f10c852136135824c837706ec321484b88420a741a78646909303e4087484588ba137a420c47b09d120ee02080dc833f09ac0cf82488f6b1ed4145474383a617d228cc0f9049511162228248837713cc31d407580660a2c0dd80750e85032628985190191209e0b2815f09f908461178210901708643fec1df097e05dc104429185221ff23b7c2270edd020e04780828ffb127441347cd843a))) (q (q (ReplayFast.packedGroup 6 0x22e38b81ca80bf0784122403180621d4a02dc4f50d9500c601881ef0eb100c609882350b52016c35880310b96155c30e40318262085c01882710c7e08d42d4805b0d62030c09a84bb0caa08cc27886cb019216043788718806300c432a86cf09e21b2c2c081db024d00c636782710c7e04c411a85a900b61ac40618135079a12e411985eb042e1a44335857f05fa097c130805f0062010c06e80db0a42022c04b841a80bf09c431f8131046608d42d484f10d9604d402d86b1018617ac10b81330b96074c02f40318a2600c42a5830a80bf09c431f8131046608d42d484f10d9604d402d86b1019216040a783ad039a1c641c983a100be1542064c3cd0bd6085c12e80c30d2219ac2c0857f0586216c10186d703d6079c0ba865504de09b4367806b076a00c428986e50a1e0ab429180dd012e04ea02dc05b08ca0ad202dc2710c7e195402d825d04c61c84367405b84e218fc32a81e7064e04d427886cb02620f3425c82330bd608d42d482170d2216042bf84eb0d9e0f3c15d86830bba0dc402186a50d321cfc1038205017e1c8438b806b0192016a09ac13109e21b2c11a85a9068e1ac41ad86830b020f3c15a4133826a20ea060c0c102660362232c26f0e410f3e23283cf091d187625786a4835f13c43654131826207bc3ac869d0b021c5c15a41318c3a14cc14585810c1604c42d481c702a104c614581ef0262172c0a7887d0eb104c625786a50bd609c431f821d08460d4c428828b02621a44335809b0fee0364336818d01360d4c21182710c7e214409886910cd616040b087d3035e1bbc3a9c4a910e918760f7875284e308ac2c0811f0d9e13bc27686bb0d9618743d482710ddd1d761458273050d1d6e1c5873c8d3b0744305461d8516073437744b389da1b3a209c199021d0ad627586ce83cb078443f40c9856a05dc064408d811a07921a6c41d044e02841a6841302d6058c3ae82a105ca12ca2e0c3770eb5141e02a81e1099e128a063c209040a0464063432d877a2022146c28d07e50106061830d065a0cac104876102e605dc0ba811b00620acc020882f0a71106e0f386990d390a0604f8506805f106c01741278502170427381270495070612481c109c9017e02f83c110820772135c26b0fbd071639581c50c3912de0ce8616833305340cc884c87eb10741fa447185a60b5c238443388661dd21dbc4b7055e105c1ff4115822a21821aec35d0f910dc61ae881c86170cb41978371076d02c60b5830a815302c4054853a8f3f0f1441e46658c6e187427386650df51e3e1c1837d06361b9a3c2c3a107260b62295c52b0fa21174306475d8142176432347598d9a12a431347538d8612b4313453d8a7a1fec315463986f61f5430345c180d20a043d8455781361702260c3830aad122640c845d0d790b0e260863885370f14273405b85860b1414d805a88cb0c141de8886888f119421b84908383111c0e08488861f0c3c18f472f8b9e0e8435f471585de0bb43f5868c8df70ddc37d4553811202c439e85528dcf0a4c1f946dd8d2a0a4c1f9883107dd1ab625486288d2b0dfc403456d869e108424a81f10c8d151e00580030ad905ee102820702f605e43b44081811a020406c42fd83ce1d8202dc05b0a8e0bf231cc0c310661d82318c4690d29115e22b83ee8a7b1294261c4a90c490f7618683dc892b10843974413844e1eaa16fc4bf05bd0b2e21a82ca87bb125429e438d89860e32149c29307b90b7e20982de85970d9c165412d82a618c2018c0310259176e02a85da899b01543cf40ab815a02aa229c3cd08a506fe11a8854830706fc0c141e583ca07d224dc0bd01cd0e3626584cd09360e32236c46d08be149231bc39f0eb100be0218190805700ac01781908157029c055463186da1e12147c28f05260fea064c02d01910e361c6876a8bcb14a412d456982c61b722aec3971091155e150832289671f9436d449387520e5c436445386b21e8c2d0441f876214e4159406f8696108403741d9814a0762172c0950f9d0b7e0bb87ca82d305a416f41bb81f206ea16fc2a307e50b76304829d0bf90a3616e828c841f0e1c3cc418587521ffa0adc15b03090836019883882b708540ad824883770e5c0864185842a09240df818482fb15a432940ab8156155a096c2ed0fb501be14e87ad0691015602a8453096a12e431f820f0b52033c17282750421015625c820f09660154096806f0c72165c2eb83bd06ca083443581550f920f5c17081d505e501be259812d100601bc25984b7041e168c0ea817c80df04b402a84b3096e083c2c8885d0bc90116161806f008904b602a84b3097206ec2eb863b025a13d432041cb90de139a096c567025a072a106c367056e014421a82cb08060b3416f855d07860cca0ddc4b300aa12e410784930c6209d443980cf041a17b427a85e68303073c2c94055896612dc0c08055037609d44398721083e1ad20ddc0550966060425c820f0c72165c32183bd06ca05543e482830c6e208c3ae4181897201540dd84b700aa1ab410786e7096609d411787c5019e060414546ad8d5a13cc35a46e78b4a19a627985ac8c6312dc43b84f50d59124e2cb85a510e609f627a85aa80ab1d4c2598847044a062425c849300aa1c34252863d0846059c25386370e2a028c2db87e107e218c422582b709be1b9c334818304f9) (ReplayFast.packedGroup 6 0x10b214bc2eb05da0aa42cf833d06aa0d0c1a781bb0d1200c434d80d3894e116a018c2f10d1a0ef419b80cf0d1a0ef419b80cd06ba1a4c018832d01a60a5c35b435d89e21a5c0aa835c855310ac21440bb81760aa2216c4f30d2d0bc61788693082b074c2ff42f185e20f6c34784a509e21a5a178c055085a1a4c20a82f086bb0e6c1ae442d885a075c2ef445b89d61a5a219c1bb09e6129434b442d80aa1064178442986b620121fdc34310690bc617682f107f5106e0b38218837710a40dd86bc84ff0d4c3b141bb89e206ea0e0c27f038110161c5821486630b9400742ad801a0ab20eec3310672069407a83b4837b06f40ee41bb8d7e06ec254862282830504171429b85e60a6c0344077845a09a4399828b039201da0ddc1bb094e1afa0ddc4050c7606ec11386a10142106c3b34405880a179c0dd82270d420d4c05086bf085a1af4213841b086610d220dc4050bce106c35f44358e9e1d92219c44b0fde1ae42358606885b179c11386a106a60284245841b085a1d942e381f706f6078426f865108ce1984244424b84da092a218c4e7078e0a1a0dbc1b700ed06ee0dd84050bcd06ee0dd84290d7910be117828b03b60c2a216c41b014618e43b2442983a6181a0ddc6bf0376106e0b384a50d7106ee24585a50d421afc27686c1044a06ec32881e103ee181c04480a3094a171c38686b902920ba431d841b10320e5c086877b01ee0bf220dc40b08270744179440b8e7209c20ddc26f0e1a18ec36f80890146171c0a482e9037620640998270880b073c3034403817a176a1fcc5ed03de0f943cb821984321ce21e7c7a70da1000e001875c8347000c0d140978006025a064c0030191022e001808a876b000c20943ad800612da0ccc003033105460018150823f000c08f428780060a1a1c6c0030f6901de001807686ff000c29a420b8006082a1bac0030fd10dc6001877c8677000c33a433980061d7a198c0030c2d0c9e00186668617000c3c342fd80061d1a179c0030e2d0b96001872885c7000c38c42d980061bba16ac00306e909b6001826c80d3000c03442cb89e61b4206ec00301b90b0e04c87f8825704ac19c42bb8ea20c8a15bc48104ee13a210ac76b09b900c610a803082670fe409942b5886600c20e0c3f903810ab6429803082b70fe40ad42718f4a00c2130c2cb0061097e19d8030848b211c01842338e2600c2105c80f0061072e1988030835b1f8c01841a1880600c20c3c711006105fe15b803082eb11fc018414d890e00c209dc483006104b623c8030816f05fc0184065886a00c2031c42f00610176218803080b70fe40c34057881600c201cc405006100de23e803080670fe401c402987f20aea006c42d0061002e13784e48007000c2c484f100b5000e02e812d09be12a4006800b0006018c2bd839b0aaa0dec02e843d00ae153401b856b0ae200a42b280b9043600cc3cc85790396151c1a9813b0415018e02e8057079a129c326405d801a000c005805d00c615dc27a805b80b61612031c391073e0b6202ec05d02ea163202ec0030016003402b854d006e0194031805d029a161427a857b0952159410d84a70aaa1b64128877f0a5a09bc332870880af0034001800b00ae15dc27984f509de16242c2853b034202dc0a641a180ca003422e847b0892139413781d3034102de1cb83a905b102ae22d849080af015c1d0805d00061e141d18589001a002c275853b09e216141ce855505061594055854703a6016423d883f0af2053c1bd803700c60cac2a983b3020a09bc420405780ba0034001800b029e015c2b181ad05a608cc29d83b907a60f5402d858505e613c41b4836d0b1212a405b423389da13ac2c286310b1106b6119856305b218dc0d642338ac620dc0d6405780ba000c02b82d50466162441b88128467015c16a805d000613c42c281d31025015e2b18057035b162427881d30b09015e2b180630016015c08281ad09bd085623e872a806b0dfc187403381120194031805d006600d405180990dfa15641b587048427094436c41cb806600d41b28704826b0b8c17940ab829200cc00680350aca02ac11a80e480af0444086805701f20b62096c4610ac5016e0e98562806f159c01b803500b61564117821280b7159c09a81cb025a016c01b8035042a157c1168212842b003400580030aaa159411380a103c212943c6857c841712942be41cb894e04d20bac4ed0b0a05363ea8562826b159c006800300161624275853b04ea1efa096c56704561d5202dc56700ca018c02e8037006a1dfc13482148063016c35d860b029a1b3431b80310faa137c365846102e900c602d86bb0c16053436684a70d4a00c4313837b0746172c3cc86b1025a1b3c27681ca825b04d402d86bb06ca182c2c087af077a04b443241cb83a61b2a0e2c0a30eb5068e11b828b03aa09b2007c4e509ce003c0d18248801f003c37d824a82eb15440e284b282130c5c25184cb071a1b6c084808282771d94191830f05ca05ac2b441358b5204ec35283530062189c05085330bd604d40ba86c3041612c40d7c4230eca1d4428e4175894a1b340a6c879035d04ee09d88790d9504ee2788428826b16a401882270c4d04ce13781c0826309a4124412786ce1e0a06ec0f50ebd016e43c805a812f025c0e6814c812f025c14540c984da19fa04bc1db04d9)) (q (ReplayFast.packedGroup 6 0x136439e83230c0a0e6c16e42f989e2183215bc4510c1207e60fc84ad0be50aa6160844d056e0bbc139c2a905360af20fcc4510c12113c306843f0882112c09685f509721b7c0ae83f7081a10e400686f70ba506de1c48548825b07e430884eb0c1e12940fc861109d6183c17c81b7045617cc1178593014208b42e98217025a18243d081ae83f30be40db822b0be608bc2c980a1045a174c10b812d04e618243d084230a3a07e43b2844b09b610d4307427384e618342788487894a183a139c2f9036e08ac2f9822f0b26085c19885f70f82129434541c389e6183a084c109051504b617c833d06a60d2c09641b7836e09d4308827309da0b8c30641b7891217cc24382f90a4216cc051828b036e070c2fb41b78e6606dc0984521823e1844277803105151226254860f09d61222289c73d0c090be630182f90a1f12bc2f942f98c0612f417c87b281eb00c40a780f485f30be4301847b8c1a13c425e42f98c06143c17c444d856e055c19642f9894e183c13a8055095608cc17c870f0c1211cc23d83db057a13cc119842f02ae0a5c07a8605089a17f2287c603094e183c13a84e709e60b12281c4a70c0512fe19f8604897b129c30744b789e2183a259c4ed0c1912c62578602825b0cfc1a785930c0a04b42fe4487844a089c24385d2891f13ac3074489823e1842243c0030b25120e0a580bb029e0ca2240c4ed0d4d11fe277861088fb014417880ea800709340014479896a1c6a197c373065d11ae276823088cf13b4364446589ea13bc36941538436176a0a1c153028601a2219c2ed00d102ce11a80ad0516043409282e2812f025c25784a7016503d600982eb061102ce0e9868a812f07f42778097094e13ac32c409783ae025c0a7803105c603d408680b3015e08e21dac2f10f790eb60eb85cc874b13b41cac5cd03a616ca0eec5cd0c1a077432b424d839205420d2c7430c2502de11680b7103502760b2809d0ecd03ee12580fb00d10666150840481bb059c3b240a9875a03740cc81d104da09340d280a885ef01543b8427f83a618420c2c2eb02960bc41844127872e0612085c09904ae0e2c13f40a985ee042c1da80a90c5a0e543ff83a50752049a1cac55d072a049e36a82830d55016e0dc805a824302b42194061824e033c030812088bb108c25286c888b71a9c0e98602889b105c414439b85ea0e6a223c26d049110ce0a580ec828b051416c81ba87370bac160838f056e0e6c0dd42e186520b840dd43fd859e139a1f0c14506710d76061851482af05140ab8068819321141ae819f0191017e39f81e1059e13a4239803702ee08241fe80bd07c204bc0cb80ef00bd10be16084e68317095c0c5412d819e08bc0aa80eb009a0c2c3a44109828a0b8a055c12d015500260048108885b0024226434d80120d32214c0090f1d105600486dc880b002436d43fb80121b9a0bdc00902f50a4e004829287bb00241ee43d9801217621ebc0090fb90f5600486e487a7002440a43d1801214821e6c0090f990b4600482d0879700242a243c9801214fa1e0c0090a050efe0048768877b0e1c3b243bb8cbe17921dcc15506510eae2e187b70b1d0e8e27685aa87431bcc0f94357813608a41ab4141828210ba0ffc49f03fe0ffa1cfc25508090e7617f833287370514034439985ea01440aa80eb019a0a1a1c7c2ed02ae06ea004c0090d2e10541c74393859e0b8a1c8c2290e890e3e278869280f30ca403c831286e30b04404436d8342137a1b5c22b023d002600484a90c350da616084e2843b0bc40aa830880830874020417b897e05ea1b2c4bd07f50cc6137833086c7088c4154003845a000a180c301088d0186030815086bb0f341d54337879a0f2a197c3cd079106ee1eb81ba865b0f540dd432987a606ea189c3d103750c261ec81ba82a7054c0dd415782ae06ea09fc13f0375050e0a181ba828b05140dd4307872606ea182c39103750c0e1c781ba82ab05540dd42ff86ca06ea17ac36303750bc61b681ba85df0c240dd42ed860e06ea175c30503750b661df81ba859f0f040dd42c5877206ea160c3bd03750aa618181ba852f0e640dd41e5874206ea0d0c39f037505d617f81ba829f0e740dd414b829606ea069c3a3037502ee1b581ba807f0e6c0dd4031829e06ea009c3690375002601f80310cf60bc402a81e50376004c02e869309da1a6c12282d901760dec1cf8391074600242df813b0f32138c1de868c80270bc4018867b03ca06ec01f805500261a4c276869b048a0b6405d837b073e0e8c2df87990d1a0e44004817f034102ee1b8874d067a1c52009c2f1006219ec0f281bb007e02ec2ef822500aa0c14008801302ea0b6414b8009073e119c40084a50faa1c9c2df884301a6028c21a429787221c9c40880d30e29004e182849105c6119c0a2800907220eec3fa4011825a1cb2004c0130022002417a41e589ea1a4c10584ef0d35062e11386e281a7167c1a9803e806300c42ef80bb839e17fa01fc4a70d1100c617682eb00aa10ac154859f052e0b14160803b007e00c4344829d0e2a1a3c21984a5044a1a5c22d869b01760794232864881770ef41b2822500aa062c19b80bd019e1dc4319403180aa089432e82cf0ade0bbc176831501a61a6c19681bb06d600c4194832f09420c4c05e835d02ce057c05d435d83ee0224382432d894e) (ReplayFast.packedGroup 6 0x182404f84a90be6180c05085e10ba6086c0ef85f909de18442a0816b030e05ec03581c90115012e25485f3029201d4066804b046e024423e404b829204b42fa821b094a18242e9884301560ba407382bd009a012c02c811101a613bc30882f30815033603a8149025a17d425485f304361294304825d051608dc2e9884308461cdc0c34075825a17d425485f3043602f40668075046e03842e982e9057a053412e815309be034c3fe817f04e20cdc199415384ba04b42fa844309ca184413184450bed053609681530be901d60a4807505160a1c076825d01550416276852a813f027c07ac5b300be12bc25385f304ae183a02fc05f091e04140a685f3025a17d407a8160820b13b402fc611020a180c0ab8605067e00d402f41578c22055c02fc60f02de017c2e9416f825a17d40a685f30dd60586252860880bf0414301812d0bea05342f9821b03be07d405180a10b66164c0a4823700bd057617a82c1085e0e3c1794157829a17cc0828603050600d406f833d06a60b041dc8592829b041430184a90c1e024c01a80df0bfa0cf41a9833f0b26181411a814d0c220e6c160838f05e60e640de84e8829b12a4247414b89ea118a0a3c4f50a5504862118221097205dc3ec8859056214e427c816103190416082850e8233055c1948309059e10ca082c4a70c1e13c42558609025a17d407ac6eb07ed0396207841d0416183206fc34b0069007e25f803480370a9400f801b01bd02ee37685d2810f143c301400b8be612c400580310be604b42fa8035067a0d4c2c980ad037e08d41da815d095a04842e987770076087c0c9400b806217cc07a8603006a0d4c2c980ad046a002c145401d810e00742fe809f894e183c27984f101ea1832043c3a70386053a011c21b08060392005c5f3004612bc301800b0952183a011c5f3046a12b40df833d004617f41a7809f0c05008e0a480ed004603a4094814700a209b4173816f010e04141698058815702b42f980af0c0602242e980970c1202ac01a84868157022405780ad0be6025c304812d0bea086c301833f069e18142fe84070999025e09685e10be902460a4823709de184402fc1d505a9007623d84a70039011629584de803b183c2798561025a17d405586050c1e12ac304850f03be027c210821b012e07cc275861102c61b8c00e80890dd6174c15f82b901ae17e405d83250532017c15a85b3055e024427b8044812f183c09685f504ae01fc2d980970c2103be1d983648157129c30782f906c2129c30784f309d602ac30882ef01670bcc21740ab89e613ac0dc8312813f12f43d980930c060d0c302835b0b260d5419e82bf05820ccc01482c106d2053409d814306520a5c18182bc81270d3c01a407f89aa07bc12b807f0b65017e01a860309e604b40f78031071a075c1718239059e120a01ac4d5025a17d425c85f90ac200d4044800b0be6077c10d80a10146029404a85930b6613cc27584f10506052c308860d05ca0e34086807f0bee08dc07784c90ba602ac1d0815f0486097402f82e280ff1a2c0bc400b839604b42fa80710ba607bc01a8089097217e42b0800b02ba00740b0807f06360c6415083e907da024c27e81fb046a164c04d809f094606dc26e409f898a131c1e44093811e024c15b859280ff00d4005801d02ba01c42e984230bf2158400b831d07120e2c20a85b3011e06fc2c94017893a0c4408c400b80e2174c21180350ac21e2c0058695063a0fd41bd8389070a0e2c30685b30166164c04f808f07f5002e09685f500e2174c10f842307ca002c16e84eb0c2213c4306805d006e06b2005c12d0bea01c42e9821f006a12e42fc856102ee106403f801703960f6c08c800b0e71046622b8414801704b42fa84b9006a01c42e9821f02ee106403f85f9002e15840e5816109fa14c416f847307b60c64275861100161bb410484a3023206d42648266801704b42fa81e7001617da00bc017003a063a03fc1eb00fd072e256860883730b04308416987120f6c1f7816909ae031c20a41b7825a17d42fc856103ce07a412c407189e21c0201ac2f903ae00d4278860d09d6184403885b3073e0cc42fb40ab881a108c21584190c1217f401b82eb060202ac15e81db039a0a6a038c4eb0c2213cc278860d0ba6041c01882e50bee06dc2f9838d046a164c038837b03ca0c1c15e83710a2501c609685f5043e12e42b081b90bfa10ac021873f0d32036c1c880c307a201c4302806b03220b1c16082f302ee0ca40e582dc83730bac1c9844c836f13c430684eb0c220b942fb812d0bea174c10f86e882f30b942fb40b3829602ca01ac4f10c1a075c01a84510c1205e438f829903f105e609685f5006a110421f85d302e21144304843d0c1a112c3d98037055a00341428491037209ca0b8c4b908321bda063c1eb0f8500d62758439070a184430682a90b2604b42fa84b90bf2158401a81b70e3e1db439e83c905a20a6414e82a307d60f9c25083110c0a144428b85fd09fa0ac40b880c707fe087c13085d282e304b42fa817102e605e42e9803704bd10e62fc8611006a06dc168860d0552164c21c85f302aa08d41c64439825a17d42f083f78e02174a15bc1bf0b650aa6154803507ed0aa621e844f056e0a6427586110e3e183438183230c0a0dec15443f789d606dc2fc861109e2183416883e509e6)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac27585af00620e3206dc0bb0cd1033e16f84ad0b4d032625585a0818f0b7c2d340bb85be12942d340ab833a0012005c00d04fa129c25285a7030202ac00680bb0416002a05dc5a1001a114c05d85af023e1bd410b822b0b2a1c9422584df086a124c38540bb87b61c9422584df01760dec2c8800d08a6108c2d087c70eca028c3c5858f0a0e124c1d483970b32076c06440ab8f7202ea048c00507c20cea006c091001a16ba048c09109ce104c0024091859e017619c8004801b00341d1401188c20012006c0910176031c01f85a101a6163c0558409019e00440eb840d001a01742d387b90b361672067c03f0b42034c2c7837b03ae1e642d180c7094a169c3dc84110b3a033617a814505c5031e175859d007e1684069858f06f60d3c25484a50b2a169c204874a817712a42ca40ab860a0684436409f86ea001204bc46f0009024e178838e80c30bac03040918faa0012043c4690009020e0b680048103030c27d841e80df0c1c037407f81860d0406d407585d60872037c06f03421cba037c57301a60472030c14303750136067822f04220184026830a80cf1eec00240658676001200bc42506a20a7442880170639017e17d832c809f116430a404b83a6001201ac2270436163c00185b68047086c00fc4a90b69004e0e78004801f1dbc0be400b89de16ba004c79d0fe21652002c00b0a06002c004801f01a6137c22584a50c12004c00285fd001e024200fc00b0122002c28180130142002c00285fd094a1824007844b0246137a00ec35b07b2003a009c593000a002c004801d0c0612a42f985fd00be129430482dd0ada112c26f837b01a60d240f8806e801f0284425400b8c1e017c00584b70c1a01fc3d9400b800a17f40498086801300142fe80f50c06024c307809101ea180c2d980a3000a17f4049860f069e129430482dd08420c8424e82bb07dd0016004860f09e60024307800f0f66001430180130012183c00585f700be04b4137811900ce007c2f982570b660074018828b050e08e200fc0050961003e004860f000a180c02f814f0b66095c28740058012183c002801e8013001430284a90be6129c301800909de008c00484b3001213bc25284a70c0612a42f982eb001e08742c9400f825a17d410d81df0a82075c42140098012001430284a70c0612a42f9800f00470dec06987990b65003e00780090c22129c301812d0bea12a42f9821b03be001430286710b260bc40aa8309023205d413b84850579003e0048611060a0b1425284df08e20bac22640098c22129c30180050c0a12a42f984a5041e16cc00484df028e1e7c17184708013129c301812d0bea12a42f9821b000a181430884a50c12083c2d984b903be19c42c98149061a017c1bd83a9072e1cf415e808903e200241ed82190946174c02882370e02017c09685f5091604cc2fb823d00450026138813b04f20cbc2714005800a0d7c301833d006a183c048800505ea017c00485b304a217dc277861104de003a004c107000a0cf41af8603006a183c1b3859305ea129430480090096039423f404b814204b42fa81df006a088402f84b90bf215842a0816b02c613043f2804b109e1dac058852904b61a6407884ef0c22077c273825d05e61334103824700d606c41df404b825a17d425c822103be15040b1816b014200d4307805f0bf215841bd84df0896191c1f483170946012c26584d10c221c1c2fb404b880a0f2c041851b0482020408980f280130cf401a860f00120b4c0a38800801300d430784a50c12041c09685f503be08842fc856100120dec1cb82bd087a0764050854102c60c3c42784c10809002601a860f09be00241e1847e8013112c050812d0bea077c01a860f0442017c25c85f90ac20af4295843d083a0d342a0838306fa0f5c0b581630a3e191c202825b07d2020c12080c6800b001430780090f65002e02f825504a6002c2d94009813e180c002860f01be0572002c0750b2604b42fa8221013e180c02585b302c2026c1a9800909be0dec191800509520fb421a85f28013112c002c09f0c06012c2d980750b26058400283db081e04b42fa84b907e20fbc15182a1012e174c04d835300be17e42b084a90be6077c0b1804f0eae0c7c0ae838100121842027c2bf0bf215841ee8700800b025c2e9809f009616cc03a816107ca017c096817f00ca12a42f982510bee061c09586f9000a092c0278294812f027c301804b0b6601d42c98161013604b42fa85e1012101d602585b300be01d42fb8251012101d602c804b013e12942e985b30c1201d4048c4a90be501d630180a3012d016612681a2809704b42fa84a500960e5c26f847100b2097428c85f704c6184424684e480b312a42f98059017a053202cc04b094a0e5c26f8471013e182425485f300b2164c0c2812d0bea086c0ef80910176061a02cc6030142025c0eb85d2809704b42fa84a90be6086c0ef84b90096164c03a86e100b101d609685f5094a182404f84a90be6180c05085e10ba601d4069803106520b641434075813e180c1a984a90be6028409685f50436077c2528609020e135402f85f90ac201d4308826304ca096c29485270a1a07dc3f280f3010602c203ac25d025a17d42528609013e12a42f986030142178421885d280b3012c2c9805902ba034c308810509bd016609685f5094a) (ReplayFast.packedGroup 6 0x16c400e85cd0282163c2528353014217242fd81ae803b129425485b5006a008c00085b7019e02dc2d8842700fe163c1a9823b09aa16ec2ad85c90bf621442a083bb0e69000600f8047006a00742118023047613542dd855b03be1bac2f081d9012a015402c800105ed01660b3820103190156266800182e60002023c4a50b9100762d8803500b216c41d68035095216d40ef80230b1e02840fb8353062a0eac11d84d50b76156c25285c903b2007412d85290a1602c405f807b01b201b4023402380aa008c2db405580aa16c4112801e80ab01dc01ac5b9095216d425285c901c200d40f081d900aa16ec2ad81670a8207cc0fb858f012a039c27e808b00d6174425d80e880d71c3403585b681cf108c0f680eb099e16dc38685d0811701540f0803502ce108c0fb878b01ce02542a081d9074a022a074c0d50b6d022e2c784230ba2022c386873f0b6d039e268862e811716ec2ad80ed01d101ae06782450ab6081c12e83d309ce01ac1d9808b01cd03a62dd855b032e045c07440ed8932134c0cc83f281d707b40b9823f02b103a606785d10b76156c27e83c100d60bcc03e823309ce173427a82ce81cf1c8c2e240cf819e173c072c4f1072900d611280350b61033e2528395019e038600985b0819f172406785b701c2059c00f40e1843e1ce2067c0cf0b1e0356117806500860542067c189091608a406784ed0ba1033e08f81c1045616e42da81e10bf61502063c15f077d030e25386d48183077c3cd40bb8132062a059c5af000617c2002c46d000902a61f08004813f02a4002408f84d60012043c24f0009020641b800480ff0c9c002407d85fa0012030c77b0009017e13d800480a706ac002404f834e0012021c1c70009010622f8004807b06a4002402b8336001200cc1d10009005e00b84a90b560b2c01583ce802f013c00b864106d61e9a00bc6a70e0217b41a9866f0b0612e401e84190032010c00b829d02d100662c1866f0e0217b411484b902ee106442c80190dda142410181e9018e0ffa00cc5830cde1c042f68229097205dc20c802506a6010406180190242010e25686c4808305dc42c820903d2010427d880d09f101060da852f0a72127c0f383ff05620cac270811b04cd00f626a83cf0d4e1c042f68229007a1acc19583b3008219c201ec6a706a61c042f6822900c2173401e8685008601ec43384f300620b04029829f05020b1c1bd805e80f7023c3bc40538582010438085ed008612e411483530cde014c03580b280a70f3408a83d5032101060f38052807b12e438085ed04520d4c3378583057e00f435984f302b900f60618041076207a40f582b3010214e403f803d09f1018635387a709e60e2c04d87010bda08a41a9866f095a1b143bb881f0d660b042a7806101821fdc427832307aa08541f6818c80c30954029c7070cad013e25486d08077014c002402f836606d4266402d88ee0092015c155046a027a012c02d005608d40178155004a0bfc0bb8419043e064401d80eb017a1452015c2df005600bc012821f009e18b4275853c809f10bc12e826f009d00ae03e807b09d600b4017802b03be009417f8177043e062425c8209017a021c17181cd05b201840148334810f033c368407d805e077c012821f05821bb412e84e680f700b401781550056077c01282ff02ee087c25c86d300f606ec17580290f220cd203dc02b0da6009401782d905c500ae16f84f109da0014012802f005a0bfc0aa802b0daa0b040dd842f00f60bca015c4a50d9210bc1448374804b00b40bb821f010e02ec015807d046a188401280de80fb0384253802d005608d4072802f01c2106425c808709da05dc416807d000a039c16f86810d921a8c06d81c7023101f625280e0805700b40178155083205dc10f807d032200ec015802d03fa039407580d502520a2a03ec0bb02e20f6c06f402b8832087c25c802b005a035c0bb807d01d2198c00c8171093e0f8c27f40e98832087c017802d02ee064401d80e502aa0212072c0e1083212e4017802d02ee0bc441682df094a1a02042c0eb010a03b2070c005005a00bc04380bb09da1b540aa837506720a241fe40df8d6a129435740bb89e2021e04380bb01ca037c025802d005e055425c821f083205dc41686850c520bc411a84ab0d4e05c424f8209017a03a404480ad0eb6173206fc0df01760384073c2df0c49039605d86b30c42038620c802d005e087c3c0825d046a042205dc087017600140e986b28177012c25c841902ee20b4017802d0d0a0bc407080bb0d4d038616f84ab0d8902ee0ef821f0f120a0c00281c703ba046440b86d2810f00cc017802d02ee106410f84b9010e1ad4368882d0d0e0bc417582df0d8e10dc166803b0321021e04380ba81bf0b7c36240bb85be02ec36240cf87f212943624087819e021c16f84a5005e129c35184c309be036e1bd80d30f321722067c4a505be1aba017c04b005e13d427980bb894a1b42017c2df005e13cc363402f85be12a431284f502ee106410f86c503a61e840c6402d817600b40bb8419043e0d72016c0bb02ee106410f84b910b21454147817108020f8c10f841902ee00b401740c986a6129c34f86ab02ba19f2063c0c3005f00bc00c88248177031c05d85ad01b6037c067859503be087c3c480c881bf033c05d85ad03fa062411c858f09e2)) (q (ReplayFast.packedGroup 6 0x5400486a90c56044c1128167014d002600a806f0022019c22980db0846002430f85a10aea102406b8167026e192c05981f710420d8c24f81e305190026008801500ce036c037800900160424114804f0c6a188427a80c305c618a2004c06f0022036c22980090096025c204804880cf0054037807900cd025e27a862880f3004406d809700de059c0538078812f03540098104802b01bc00a806189ea011602586d0802b004406d8189002a011404a8239016e042403b8061042e002c04f804f0b7a025c055409f8fe602ac29240958032033c02e404580de005406d804500f313d422d4045802201bc022806789ea01e2022c0d7009e002c20d8596802b02d404f804b0142004406d842300de1a9c2c1808f0c520d2c02480a5012a10a43c5831d0542011403380f1002a00fc03b40458b06011426f836f08960a4c1f8409f81aa0044037804b09ea027c31440db80de012c27a879481af089c0058008814302840798217020a02dc14540cf821a03d414540a181e608dc08c828a809f028402740b589ea01ba04fc09f0c81029e1a580a30779021e02985d680f3012c314407781b2039a037c03f005501b6025879480d30bb410e403b809613c43ca4001807601bc00080a701c6170403c405f81c203f202ac0e1025d014e02e80e10211013e1a9804982ce06ba006c00d0b5900fe064805c807b02240364011802201dc363402b81d2009e070805c802300440a580548023009c02a8011012e217c182802b009613b4362402b80fa03a43eb8286804f013c2f48055023618942318011012e217c25386a30056169c42b82230dc61f0431e8653004e021a015c11b00aa129c231804f0bd2035431e84f5007d009e351811b0c4a028406b87330262017c32780ed01fe00f4029802b00d202d41ab86ff0a861a0414c8049004d021e276811c809f015423184f5009d0186067805c80b30434074404f8236189402a8011012e217c2318305009e194c12884ed00fa0de4075805c80ab129c02c81010d46046c31284df01b61abc02a805c80b3018427a805901a6137a02cc4df00b2046c312811f04a2194c043819f003203ea08fc5a706f61a8c1a9811b0c4a089c3b9405980b2217c1b6810189ea018202cc11f02361894090863d00b2040425386a301460e1c26f837301d20d2c10d80bf0ca609443b14121823e04241b984de823f13bc02c411d80fa042208dc07709521b1a01bc473004a00da054c0a9051504660ea810c822f05540dd40ad815a07ea08ac03701cd016e079805a80cb083c354405b845e0192010c003045a16b4113876f0586180432c4007800e016c0104113802617ba088c2830b79003e03d800e821f17bc0128642821b032406280688217190c10d862a821302dc074410781920b8a082c6f30baa087c309410180ce137a076c0ed0e6502ae07884de800300ec000408d811a028439a87b702ca128428283210a020a9a043c0ab05ae021c1248125020103f623980e480af0364007805700f60ae203cc32900f203f4034407380e601ba05cc107017104060838100816b041c05a4103820e040a000c10f000103f609f800081a7034c00040f983ca000207bc307000103d609e8000807700ec00040f382920002053c0a7000102b6056800081e30ea400040ed81f20002075c0f70001003e271800e81d3139c00740e789ca003a072c4e9001d0386167800e81b304ec00740cf878a003a064c279001d031613b800e81870f1c00740bf84de003a05bc275001d00de01b800e816708943f7409d84460272058c227021502be24b81fe813f1c041fc408f8e021e5a039c0730269022e02586ac81030314413407d858a003a03dc2c1001d013e03b86c7011e0064125844700d202ac02780fd06da217a03bc4f100c3012c362403f807e012c23386c4807f1a8c01f862503be087c03b80010102137c0fa80970112215c42f80610f3e01f203bc6d90c4900fe312821f01a600fc00086d90d4501be088800080db0434000406b83061122033c397000100d601a800080b30c1426f405585fe0b643984023802e008a01ac10700dd008e31486d105061a9a00fc4f10c51006e0578000801f008c355801f0daa004c2f8800f006a18b402c86c900aa004426f801b07be218a02cc01f10d1015601186ab006a18b402a80010146004c2f885e1001d015600f86d504fe129409386d30d92137c22580970ffe0dbc00985f1006a18b40b3805500461aac00786770b161b7c05280950fce1fb40cc819480ab007c36a801308ba17c2011c01f0185006e13f8464801f008c01a862d094a006c2f8864500ee02cc007837f0001011e0a780008047006c025846b0f29006e32280470046196c03f801b0b5e0d1c02580c90461008e01a862d03c2008c01a862d044a035425284a70b5e1b2435581670a81006e01a862d013e01fc13480010b5e019c02580990da611ac21384a5094e1b24355854f0035011e0258464803700d43168099084e089433b858b02ce192c0fb849f03c6197c1f883f30a0a112c21684550a6e0dbc3ff836d008e0d8c1ac81370035011e1a580a30fc900d62548022806300c400040238daa007e02587a68003039400085c3094e173a000c0010b9e13c42e680010b9e033c275820b0ba1007626d87928003033c01a8023000216dc25485b5016e) (ReplayFast.packedGroup 5 0x2f4161401186b20084004400b801216b43158099001613d4380400b800a190c11383590ce617bc087880b005e1d9c04e8139018d00260088009003e18ac00280610022006c35482f10062004c2f7822500ee016c321810f08e601ac1bd800f01061cf4044800b01cd006e178801b008e022a00fc0610096004401e82f109d613c4011806a80230124008806100961b44009801d09da014a00ec0050bde190c11c802c8023018401d8189006a0afc025801f008213ac2788053000a10642c186410b5619bc060817706a61d040b2815f05220074008402d805a025201cc10301960152002c06f0009009e3b78026800b01a4002804f00ae02dc27a803880d3013c279805780a6001201ac6790f8e1652015c07d01260162002c06f0009005604280b8800b01240024009801208d4056400580c6001400a804f006a041402b802b0c85015e025887b04ae1b64020c03d00961c7201ac04f002a001403180710c86042c015c03d0d52084c013c02b0cb10056315803d09e2015a002c005009e004c0318031007a012c04a8239002a00d4013806b065a0bc4034403581ee03e40888034802b0364020801480d700c40138328800b013c009800480af012c00b400580c600c402580950472001402b802706520cb4034c0e300e5001607b80f9000a149406c801580d6005202bc2f100d20ca410e810d00fa05d402b407789da0112027c04b009d018e037806189e6018202bc0770a49005602b8063002900ae05f802a811f08e432c80bf0151013e275804e811b190405d85aa8023004404640838022037a004c08300110016002800880c7018c004408b85560022020c041001101e621b800880df1294004406788760022027c4ed0da101262568008807b12ac004401187ca0026024809f013601e40048225042e087c04881a4801300242758010802f005c31440118142013c0378067006201e4008804b0952022c06984df011e02ac225852b092a025c17883290bc20ddc01e404f80de004403c800d0142013c04540a180de0112033c09f00ce026e004804b0901019e033809f00de012c00b406780ce0294008800d06a6026c03c8229016601bc06e80a08167029400680790022108c04d837b00de0284059844b09be0112052c009014a027c02584ed002d029600484eb00f2002427680a1014a02ae02580d50c81029605185e100210286045862a813f0024275806f094e011204bc04b0d0901e6036806f89da0022033c4eb001101262778009801213cc037400980de002425480608073045436840098012129c030806e802b036401c400b84ba032406285db041a126a004c06f0022))) (q (q (ReplayFast.packedGroup 4 0x2e0028417096a0abc1a18479015e08141db825d093a03bc07240078012018c029800700c6002c006800900de18ac3b78013011d001e005806f000e004c00e4007800e002e27880090016018c029400b8006018c004806d031208e4005809500960232005c0050c3216543148613068a00dc0078620801313ac276800780de0112001c06f0092001400b801f002219cc2c3800b001218ac00c8643007a1aa400a801b0006028c35a86d10bde043c19f830d08ea0c843cc82db07020f2440580810dbd000e00180068037001400f800b003600cc17580cc803f012400885ad001600243158027002f01dc008c049002e13ac008401982aa08bc05b811d00fe010c00c805d01a200e2008c03d09e20042003c00500160554178800900ce08dc003401580160554178800900f60ca4170802b075d00460028009002200cc00d86a70c520714359400780a20ed400380148037002c178800900ea0bac03c82c9022e0dcc1d7401789e200f4004845b0096005c05885aa8023002c17a807b071e0162005c04909e6004400584f300920134002862b057e161c0048643021600f4354834b070e028c00985ef083205dc053816502be0a4418f40118d6a18ac004803d00c9002e2798049000a16b41ac80090c56089c005801109de02dc3b7865902b6) (ReplayFast.packedGroup 2 0x24278800d0e02041401f800104ae000c007879b000a05dc012847301ca01ec07082e30d0a002c359400f8e02021c39d803d0bc500060aa80950f36003c05f810d018a0004141804708b5003e002804b0f2a017402f8024801b13c400286130006186431481d70baa04140bb80370016188403d810701c9)) (q (ReplayFast.packedGroup 1 0x18c0038009000600a40008013020a003c006800a801f000403786428017000c03780050d0e043c2f786b508e605dc005400d80f60e72000c063000e) (ReplayFast.packedGroup 0 0x92018c0048053000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437688 : (runProg 6 (evenMask 217) (s2437688,get4 s2437688 0) p2437688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h22 h58 h60 h64 h88 h94 h96 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437688 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1358,(R Z2619 u179 179),(R Z4007 u22 22)⟩,⟨(R u1 Z398 1),Z1594,Z2841,Z4108⟩,⟨(R Z647 u69 69),Z2049,Z3324,(R Z647 u69 69)⟩,⟨Z961,Z2336,Z3930,Z961⟩⟩,⟨⟨(R u65 Z63 65),(R u60 Z1404 60),(R u60 Z2661 60),Z4026⟩,⟨Z456,Z1729,(R u57 Z2928 57),Z4133⟩,⟨(R u71 Z739 71),(R (R Z2141 u58 58) u170 170),Z3469,(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),Z2370,Z3951,(R Z1070 u69 69)⟩⟩,⟨⟨Z158,Z1457,(R u37 Z2706 37),Z4046⟩,⟨Z499,(R Z1839 u164 164),(R u57 Z3015 57),Z4152⟩,⟨(R u96 Z790 96),Z2227,Z3666,(R u96 Z790 96)⟩,⟨(R u71 Z1171 71),Z2418,Z3970,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1565,Z2788,Z4086⟩,⟨Z575,(R u101 Z1933 101),Z3231,Z575⟩,⟨Z868,Z2253,(R Z3901 u22 22),Z868⟩,⟨(R u57 Z1242 57),(R u57 Z2499 57),Z3989,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1365 u155 155),(R Z2645 u123 123),(R Z4011 u22 22)⟩,⟨Z440,(R u96 (R u88 Z1637 88) 96),Z2855,Z4114⟩,⟨Z662,Z2057,Z3351,Z662⟩,⟨Z970,Z2346,Z3936,Z970⟩⟩,⟨⟨Z88,(R u60 Z1414 60),Z2666,Z4030⟩,⟨Z472,Z1737,(R u122 (R u121 Z2979 121) 122),Z4138⟩,⟨(R u71 Z748 71),(R Z2191 u171 171),Z3601,(R u71 Z748 71)⟩,⟨Z1109,Z2375,Z3955,Z1109⟩⟩,⟨⟨Z180,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2748 u113 113) u125 125),Z4054⟩,⟨Z519,Z1865,(R u57 Z3112 57),Z4157⟩,⟨(R u96 Z796 96),Z2234,Z3746,(R u96 Z796 96)⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2430,Z3974,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1580 96),Z2794,Z4092⟩,⟨Z595,(R u101 Z1941 101),(R (R Z3262 u123 123) u128 128),Z595⟩,⟨Z880,Z2260,Z3908,Z880⟩,⟨(R u57 Z1250 57),Z2551,Z3993,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1390 u89 89) u123 123),Z2650,(R Z4016 u22 22)⟩,⟨Z446,(R u37 (R u1 Z1677 1) 37),(R Z2906 u128 128),Z4122⟩,⟨(R Z704 u94 94),(R u57 Z2074 57),Z3385,(R Z704 u94 94)⟩,⟨(R (R Z995 u24 24) u148 148),Z2358,Z3940,(R (R Z995 u24 24) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1428,Z2679,Z4038⟩,⟨Z483,Z1787,(R (R u122 Z2998 122) u124 124),Z4142⟩,⟨Z758,Z2201,Z3609,Z758⟩,⟨(R u7 Z1141 7),Z2381,Z3960,(R u7 Z1141 7)⟩⟩,⟨⟨Z187,Z1506,Z2758,Z4058⟩,⟨Z531,(R u37 (R Z1888 u5 5) 37),(R u57 Z3123 57),Z4163⟩,⟨(R u96 Z801 96),Z2238,Z3823,(R u96 Z801 96)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z2482 u128 128),Z3979,(R u96 (R u88 Z1222 88) 96)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1584 96),Z2802,Z4096⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1974 7) 37),(R u64 (R u60 Z3275 60) 64),(R Z621 u5 5)⟩,⟨Z917,(R u37 Z2287 37),Z3919,Z917⟩,⟨Z1305,(R (R Z2563 u58 58) u178 178),Z3998,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1396,(R u60 Z2656 60),Z4022⟩,⟨Z452,Z1712,(R u57 Z2923 57),Z4129⟩,⟨(R u7 Z722 7),Z2126,Z3427,(R u7 Z722 7)⟩,⟨Z1051,Z2366,Z3944,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1444 u124 124),Z2686,Z4042⟩,⟨Z491,Z1813,(R u60 (R u57 Z3003 57) 60),Z4147⟩,⟨Z776,(R (R Z2220 u105 105) u123 123),Z3644,Z776⟩,⟨(R u88 (R u71 Z1161 71) 88),Z2411,Z3964,(R u88 (R u71 Z1161 71) 88)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1521 u22 22) u32 32),(R Z2776 u22 22),Z4063⟩,⟨(R Z569 u140 140),(R u101 (R Z1904 u69 69) 101),(R u64 Z3172 64),(R Z569 u140 140)⟩,⟨(R Z833 u145 145),(R u60 Z2242 60),Z3896,(R Z833 u145 145)⟩,⟨(R u88 Z1227 88),(R Z2487 u128 128),Z3983,(R u88 Z1227 88)⟩⟩,⟨⟨(R u71 Z369 71),(R u96 Z1589 96),Z2833,Z4102⟩,⟨Z635,(R u101 (R u71 Z2000 71) 101),Z3319,Z635⟩,⟨Z932,(R (R Z2325 u105 105) u125 125),Z3924,Z932⟩,⟨(R (R Z1314 u58 58) u154 154),Z2594,(R Z4003 u22 22),(R (R Z1314 u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1362 u155 155),(R (R Z2641 u113 113) u123 123),(R Z4008 u22 22)⟩,⟨(R Z410 u137 137),Z1595,Z2843,Z4109⟩,⟨(R Z650 u69 69),Z2051,Z3325,(R Z650 u69 69)⟩,⟨Z964,Z2340,Z3931,Z964⟩⟩,⟨⟨(R u65 Z64 65),Z1408,(R u60 Z2662 60),Z4027⟩,⟨Z459,Z1732,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4134⟩,⟨(R u71 Z742 71),(R (R Z2143 u58 58) u170 170),Z3472,(R u71 Z742 71)⟩,⟨(R Z1072 u69 69),Z2371,Z3952,(R Z1072 u69 69)⟩⟩,⟨⟨Z161,(R Z1470 u157 157),(R u101 Z2729 101),Z4048⟩,⟨Z503,(R Z1842 u164 164),(R u57 Z3106 57),Z4153⟩,⟨Z791,(R u60 Z2231 60),Z3668,Z791⟩,⟨(R u71 Z1172 71),Z2420,Z3971,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1566,Z2790,Z4087⟩,⟨Z588,(R u101 Z1935 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z588⟩,⟨Z873,Z2254,(R Z3902 u22 22),Z873⟩,⟨(R u57 Z1244 57),(R u57 Z2503 57),Z3990,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1366 u155 155),(R (R Z2646 u113 113) u123 123),(R Z4012 u22 22)⟩,⟨Z441,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2859,Z4115⟩,⟨(R Z699 u94 94),Z2060,Z3353,(R Z699 u94 94)⟩,⟨Z973,Z2348,Z3937,Z973⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1421 96),(R u60 Z2667 60),Z4032⟩,⟨Z477,Z1752,(R u122 (R u121 Z2980 121) 122),Z4139⟩,⟨(R u71 Z749 71),(R Z2193 u171 171),Z3603,(R u71 Z749 71)⟩,⟨Z1112,Z2377,Z3956,Z1112⟩⟩,⟨⟨Z182,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2753,Z4055⟩,⟨Z525,Z1868,(R u57 Z3116 57),Z4158⟩,⟨Z797,(R u60 Z2235 60),Z3754,Z797⟩,⟨(R u88 Z1215 88),Z2432,Z3975,(R u88 Z1215 88)⟩⟩,⟨⟨Z334,(R u96 Z1581 96),Z2797,Z4093⟩,⟨Z597,(R u37 (R u7 Z1962 7) 37),(R u64 (R u60 Z3265 60) 64),Z597⟩,⟨Z884,Z2262,Z3913,Z884⟩,⟨(R u57 Z1251 57),Z2553,Z3994,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1391 u89 89) u123 123),Z2651,Z4017⟩,⟨Z447,(R u37 (R u1 Z1678 1) 37),(R u57 Z2920 57),Z4124⟩,⟨(R u7 Z707 7),(R u57 Z2080 57),Z3386,(R u7 Z707 7)⟩,⟨(R (R Z996 u24 24) u148 148),Z2359,(R Z3941 u22 22),(R (R Z996 u24 24) u148 148)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1431 96),Z2680,Z4039⟩,⟨Z485,Z1788,(R u60 (R u57 Z3000 57) 60),Z4143⟩,⟨Z759,(R (R Z2217 u105 105) u123 123),Z3613,Z759⟩,⟨(R u7 Z1148 7),Z2382,(R Z3961 u22 22),(R u7 Z1148 7)⟩⟩,⟨⟨Z287,Z1507,Z2764,Z4059⟩,⟨Z540,(R u101 Z1891 101),(R u57 Z3124 57),Z4164⟩,⟨Z802,(R u60 Z2239 60),Z3854,Z802⟩,⟨(R u96 (R u88 Z1223 88) 96),(R Z2484 u128 128),(R Z3980 u22 22),(R u96 (R u88 Z1223 88) 96)⟩⟩,⟨⟨(R u71 Z364 71),(R u96 Z1585 96),Z2806,Z4099⟩,⟨(R Z623 u5 5),(R u101 (R u71 Z1988 71) 101),(R u64 (R u60 Z3276 60) 64),(R Z623 u5 5)⟩,⟨Z919,(R u101 Z2304 101),Z3920,Z919⟩,⟨(R (R Z1310 u58 58) u154 154),(R (R Z2565 u58 58) u178 178),(R Z3999 u22 22),(R (R Z1310 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z1398 60),Z2657,Z4023⟩,⟨Z453,Z1723,(R u57 Z2924 57),Z4130⟩,⟨(R u7 Z725 7),Z2135,Z3441,(R u7 Z725 7)⟩,⟨Z1054,Z2367,Z3947,Z1054⟩⟩,⟨⟨Z141,Z1447,Z2689,Z4043⟩,⟨Z492,Z1814,(R u57 Z3012 57),Z4148⟩,⟨(R Z782 u32 32),(R (R Z2222 u105 105) u123 123),Z3645,(R Z782 u32 32)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z2412,Z3966,(R u88 (R u71 Z1163 71) 88)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1524 u22 22) u32 32),Z2780,Z4064⟩,⟨(R Z570 u140 140),(R u37 Z1910 37),(R u64 Z3174 64),(R Z570 u140 140)⟩,⟨(R u65 Z849 65),(R u60 Z2243 60),Z3897,(R u65 Z849 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u57 Z2490 57),Z3986,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z1590,Z2834,Z4103⟩,⟨Z637,Z2011,Z3321,Z637⟩,⟨Z935,Z2329,Z3926,Z935⟩,⟨(R (R Z1335 u89 89) u94 94),(R Z2615 u179 179),(R Z4004 u22 22),(R (R Z1335 u89 89) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1363 u155 155),(R (R Z2642 u113 113) u123 123),(R Z4009 u22 22)⟩,⟨(R u65 Z415 65),Z1597,Z2847,Z4110⟩,⟨(R Z651 u69 69),Z2054,Z3327,(R Z651 u69 69)⟩,⟨Z966,Z2341,Z3932,Z966⟩⟩,⟨⟨(R u65 Z69 65),(R u60 Z1409 60),Z2663,Z4028⟩,⟨Z460,Z1734,(R u122 (R u121 Z2977 121) 122),Z4135⟩,⟨(R u71 Z745 71),(R Z2165 u105 105),Z3524,(R u71 Z745 71)⟩,⟨(R u88 Z1105 88),Z2373,Z3953,(R u88 Z1105 88)⟩⟩,⟨⟨Z162,(R Z1472 u157 157),(R u101 Z2736 101),Z4049⟩,⟨Z509,(R Z1843 u164 164),(R u57 Z3110 57),Z4154⟩,⟨(R u96 Z794 96),Z2232,Z3670,(R u96 Z794 96)⟩,⟨(R u71 Z1175 71),Z2424,Z3972,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1572,Z2791,Z4088⟩,⟨Z593,(R u101 Z1936 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z593⟩,⟨Z878,Z2256,Z3904,Z878⟩,⟨(R u57 Z1245 57),Z2541,Z3991,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1388 u89 89),Z2647,(R Z4013 u22 22)⟩,⟨Z443,(R u37 (R u1 Z1666 1) 37),(R u88 Z2889 88),Z4116⟩,⟨(R Z701 u94 94),(R u57 Z2067 57),Z3382,(R Z701 u94 94)⟩,⟨(R (R Z992 u24 24) u148 148),Z2353,Z3938,(R (R Z992 u24 24) u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1425 96),Z2674,Z4033⟩,⟨Z478,Z1763,(R u122 (R u121 Z2981 121) 122),Z4140⟩,⟨(R u71 Z751 71),(R Z2194 u171 171),Z3604,(R u71 Z751 71)⟩,⟨(R u88 Z1118 88),Z2378,Z3958,(R u88 Z1118 88)⟩⟩,⟨⟨Z185,(R (R Z1497 u94 94) u125 125),Z2754,Z4056⟩,⟨Z526,Z1869,(R u57 Z3117 57),Z4160⟩,⟨(R u96 Z798 96),Z2236,Z3756,(R u96 Z798 96)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2435,Z3976,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 Z1582 96),Z2798,Z4094⟩,⟨Z598,(R u37 (R u7 Z1971 7) 37),(R u64 (R u60 Z3269 60) 64),Z598⟩,⟨Z908,Z2267,Z3914,Z908⟩,⟨(R u57 Z1253 57),Z2560,Z3995,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1393 u89 89) u123 123),(R u60 Z2652 60),Z4018⟩,⟨Z450,(R u101 (R u65 Z1692 65) 101),(R u57 Z2921 57),Z4125⟩,⟨(R u7 Z713 7),Z2117,Z3390,(R u7 Z713 7)⟩,⟨Z1020,Z2362,Z3942,Z1020⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1432 96),Z2683,Z4040⟩,⟨Z489,Z1791,(R u60 (R u57 Z3001 57) 60),Z4145⟩,⟨Z769,(R Z2218 u105 105),Z3632,Z769⟩,⟨(R u7 Z1149 7),Z2401,Z3962,(R u7 Z1149 7)⟩⟩,⟨⟨Z288,Z1510,Z2765,Z4060⟩,⟨Z545,(R u101 Z1892 101),Z3158,Z4167⟩,⟨(R u96 Z803 96),(R u60 Z2240 60),Z3866,(R u96 Z803 96)⟩,⟨(R u96 (R u88 Z1225 88) 96),(R Z2485 u128 128),Z3981,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R u96 Z1586 96),Z2807,Z4100⟩,⟨Z628,(R u101 (R u71 Z1997 71) 101),(R u64 (R u60 Z3281 60) 64),Z628⟩,⟨Z922,(R u101 Z2311 101),Z3921,Z922⟩,⟨(R (R Z1311 u58 58) u154 154),(R (R Z2567 u58 58) u178 178),(R Z4000 u22 22),(R (R Z1311 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1402,(R u60 Z2658 60),Z4024⟩,⟨Z454,Z1726,(R u57 Z2926 57),Z4131⟩,⟨(R u71 Z733 71),(R (R Z2138 u58 58) u170 170),Z3445,(R u71 Z733 71)⟩,⟨Z1058,Z2368,Z3948,Z1058⟩⟩,⟨⟨Z155,Z1451,Z2700,Z4044⟩,⟨Z493,Z1817,(R u57 Z3013 57),Z4149⟩,⟨(R u96 Z787 96),Z2223,Z3651,(R u96 Z787 96)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2414,Z3967,(R u88 (R u71 Z1165 71) 88)⟩⟩,⟨⟨(R u71 Z319 71),Z1553,Z2781,Z4081⟩,⟨(R Z571 u140 140),(R u37 Z1911 37),(R (R Z3183 u58 58) u190 190),(R Z571 u140 140)⟩,⟨Z864,Z2250,Z3898,Z864⟩,⟨(R u88 Z1231 88),(R u57 Z2493 57),Z3987,(R u88 Z1231 88)⟩⟩,⟨⟨Z387,Z1591,Z2837,Z4105⟩,⟨Z641,Z2035,Z3322,Z641⟩,⟨Z948,Z2330,Z3928,Z948⟩,⟨Z1341,(R Z2616 u179 179),(R Z4005 u22 22),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1364 u155 155),(R (R Z2644 u113 113) u123 123),(R Z4010 u22 22)⟩,⟨(R u65 Z424 65),Z1598,Z2850,Z4112⟩,⟨Z652,Z2055,Z3328,Z652⟩,⟨Z969,Z2342,Z3935,Z969⟩⟩,⟨⟨Z87,(R u60 Z1410 60),(R u60 Z2665 60),Z4029⟩,⟨Z467,Z1735,(R u122 (R u121 Z2978 121) 122),Z4136⟩,⟨(R u71 Z746 71),Z2170,Z3598,(R u71 Z746 71)⟩,⟨(R u88 Z1106 88),Z2374,Z3954,(R u88 Z1106 88)⟩⟩,⟨⟨Z164,(R Z1473 u157 157),(R u101 Z2742 101),Z4053⟩,⟨Z515,(R Z1844 u164 164),(R u57 Z3111 57),Z4156⟩,⟨Z795,(R u60 Z2233 60),Z3689,Z795⟩,⟨(R u96 (R u88 Z1210 88) 96),Z2427,Z3973,(R u96 (R u88 Z1210 88) 96)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1577 u32 32),Z2793,Z4090⟩,⟨Z594,(R u101 Z1940 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z594⟩,⟨Z879,Z2258,Z3906,Z879⟩,⟨(R u57 Z1248 57),Z2547,Z3992,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1389 u89 89) u123 123),(R u60 Z2649 60),(R Z4015 u22 22)⟩,⟨Z444,(R u37 (R u1 Z1672 1) 37),(R u88 Z2895 88),Z4120⟩,⟨(R Z702 u94 94),(R u57 Z2070 57),Z3384,(R Z702 u94 94)⟩,⟨(R Z994 u148 148),Z2356,Z3939,(R Z994 u148 148)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1426 96),Z2676,Z4037⟩,⟨Z479,Z1773,(R u122 (R u121 Z2982 121) 122),Z4141⟩,⟨Z754,(R Z2195 u171 171),Z3608,Z754⟩,⟨Z1129,Z2380,Z3959,Z1129⟩⟩,⟨⟨Z186,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2755,Z4057⟩,⟨Z529,(R u37 Z1873 37),(R u57 Z3118 57),Z4161⟩,⟨(R u96 Z800 96),(R u60 Z2237 60),Z3816,(R u96 Z800 96)⟩,⟨(R u96 (R u88 Z1219 88) 96),Z2465,Z3978,(R u96 (R u88 Z1219 88) 96)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 Z1583 96),Z2799,Z4095⟩,⟨Z599,(R u37 (R u7 Z1973 7) 37),(R u64 (R u60 Z3270 60) 64),Z599⟩,⟨Z913,Z2276,Z3917,Z913⟩,⟨Z1288,(R (R Z2562 u58 58) u178 178),Z3997,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1394,(R u60 Z2655 60),Z4021⟩,⟨Z451,(R u101 (R u65 Z1698 65) 101),(R u57 Z2922 57),Z4128⟩,⟨(R u7 Z716 7),Z2122,Z3425,(R u7 Z716 7)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2365,Z3943,(R (R Z1046 u5 5) u22 22)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1437 96),Z2685,Z4041⟩,⟨Z490,Z1799,(R u60 (R u57 Z3002 57) 60),Z4146⟩,⟨Z771,(R (R Z2219 u105 105) u123 123),Z3641,Z771⟩,⟨(R u88 (R u71 Z1158 71) 88),Z2406,Z3963,(R u88 (R u71 Z1158 71) 88)⟩⟩,⟨⟨Z293,Z1519,Z2770,Z4061⟩,⟨Z546,(R u101 Z1901 101),Z3166,Z546⟩,⟨(R u96 Z804 96),Z2241,Z3868,(R u96 Z804 96)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R Z2486 u128 128),Z3982,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R u96 Z1588 96),Z2811,Z4101⟩,⟨Z629,(R u101 (R u71 Z1999 71) 101),Z3317,Z629⟩,⟨Z926,(R u101 Z2317 101),Z3922,Z926⟩,⟨(R (R Z1312 u58 58) u154 154),(R Z2590 u113 113),(R Z4001 u22 22),(R (R Z1312 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z1403 60),Z2660,Z4025⟩,⟨Z455,Z1727,(R u57 Z2927 57),Z4132⟩,⟨(R u71 Z736 71),(R (R Z2140 u58 58) u170 170),Z3449,(R u71 Z736 71)⟩,⟨Z1064,Z2369,Z3949,Z1064⟩⟩,⟨⟨Z157,Z1456,(R u37 Z2703 37),Z4045⟩,⟨Z496,Z1818,(R u57 Z3014 57),Z4151⟩,⟨Z788,(R u60 Z2226 60),Z3665,Z788⟩,⟨(R u71 Z1167 71),Z2415,Z3969,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1564,Z2786,Z4083⟩,⟨(R Z572 u140 140),(R u101 Z1932 101),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z572 u140 140)⟩,⟨Z866,Z2251,Z3900,Z866⟩,⟨(R u57 Z1239 57),(R u57 Z2497 57),Z3988,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z389 1),Z1592,Z2839,Z4106⟩,⟨Z644,Z2048,Z3323,Z644⟩,⟨Z952,Z2335,Z3929,Z952⟩,⟨Z1355,(R Z2618 u179 179),(R Z4006 u22 22),Z1355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437688 ok2437688)
