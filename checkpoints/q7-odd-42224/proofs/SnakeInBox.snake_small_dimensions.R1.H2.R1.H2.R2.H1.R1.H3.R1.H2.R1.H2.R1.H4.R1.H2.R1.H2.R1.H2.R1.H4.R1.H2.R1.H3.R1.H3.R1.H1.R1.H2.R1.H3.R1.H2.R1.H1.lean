import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2477455 : Store4 := (node (node (node (node (node (lf 286725) (lf 486413501586505740) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 11879587985) (lf 279255615845777434) (lf 6913024035) (lf 3227943)) (node (lf 7969714099905612644488) (lf 3837319124235667931144) (lf 128108608659657) (lf 1736788)) (node (lf 3020202019) (lf 121510599237829) (lf 60480119504944) (lf 3020202019))) (node (node (lf 13221798021) (lf 12819226791) (lf 105180088500219139439820828) (lf 572024230805094494)) (node (lf 1946329107) (lf 69823216705567) (lf 130307497681093) (lf 3342663)) (node (lf 981886983952621714) (lf 5436448837) (lf 16040943787) (lf 981886983952621714)) (node (lf 125905692565637) (lf 8191327264458147414166) (lf 2007251) (lf 125905692565637))) (node (node (lf 110511187370117) (lf 3959873587) (lf 53332690034775) (lf 17249042656)) (node (lf 117108525670533) (lf 46734143692805) (lf 4353927054535982596134) (lf 3228003)) (node (lf 12819112095) (lf 6510223433) (lf 68726792429613) (lf 12819112095)) (node (lf 127005875314855) (lf 6510288981) (lf 2023543) (lf 127005875314855))) (node (node (lf 1433759) (lf 531458844581576742) (lf 1144037465621479582) (lf 3260687)) (node (lf 118209782161559) (lf 1026932878649892996) (lf 57731273498665) (lf 125354526933016)) (node (lf 123705863954585) (lf 14698586323) (lf 8523735087) (lf 123705863954585)) (node (lf 1400875) (lf 119311307448473) (lf 16577650871) (lf 1400875)))) (node (node (node (lf 1089541) (lf 1433647) (lf 53332555816989) (lf 2072701)) (node (lf 1812111379) (lf 549471593488007194) (lf 15369789603) (lf 3309867)) (node (lf 7969822190145161560200) (lf 119311039013061) (lf 128108541542600) (lf 1884262)) (node (lf 2751766533) (lf 9002984002601856041108) (lf 974931) (lf 2751766533))) (node (node (lf 40134925950981) (lf 3288719401) (lf 123709890977949) (lf 572022031244836926)) (node (lf 1677893637) (lf 105015911309487) (lf 134705543946405) (lf 3260747)) (node (lf 51129237020685) (lf 7315497029) (lf 8389501035) (lf 51129237020685)) (node (lf 56628003282983) (lf 9076798001593970114710) (lf 2023635) (lf 56628003282983))) (node (node (lf 110512261243017) (lf 12282388627) (lf 69825498701855) (lf 3227907)) (node (lf 30238247673875) (lf 11953868503918762827780) (lf 127008828350631) (lf 3285391)) (node (lf 12819095703) (lf 12396644407632368042000) (lf 130307900350637) (lf 12819095703)) (node (lf 22542605918217) (lf 5973385241) (lf 974903) (lf 22542605918217))) (node (node (lf 5435957261) (lf 105015642841255) (lf 436900847076180000) (lf 3211543)) (node (lf 819742003801809042) (lf 179227241021511) (lf 7047274569) (lf 102265856147496)) (node (lf 1008894837821505680) (lf 14698569875) (lf 140203773485287) (lf 1008894837821505680)) (node (lf 10994736881380318601250) (lf 1794139) (lf 8389615707) (lf 10994736881380318601250)))) (node (node (node (lf 2483200005) (lf 4228243499) (lf 68725987057749) (lf 8389492828)) (node (lf 10134659219) (lf 16980074653) (lf 1876069) (lf 3350935)) (node (lf 10404368998033204142098) (lf 8560262138234951729288) (lf 7315742819) (lf 123158724870216)) (node (lf 6778298373) (lf 52232641470487) (lf 1007667) (lf 6778298373))) (node (node (lf 40134926082057) (lf 11215841098488869093392) (lf 139103322218709) (lf 9445881521099734106334)) (node (lf 5704425477) (lf 140200551833775) (lf 9003056068993060733092) (lf 3342675)) (node (lf 4228128799) (lf 15906513101) (lf 68726792478765) (lf 4228128799)) (node (lf 10846928735012546469922) (lf 48934106603545) (lf 2056371) (lf 10846928735012546469922))) (node (node (lf 95118293082253) (lf 409620) (lf 12913288357932669026334) (lf 3293443)) (node (lf 47832446984211) (lf 125908377215173) (lf 8781695141208057757862) (lf 3187075)) (node (lf 53328528793629) (lf 1728595) (lf 130307497500845) (lf 53328528793629)) (node (lf 468400752277372936) (lf 5973286937) (lf 7986798679) (lf 468400752277372936))) (node (node (lf 3288604689) (lf 9076653869361651925142) (lf 8302034753247350751392) (lf 3244315)) (node (lf 396334361072549908) (lf 15436677319) (lf 7047258153) (lf 102266795671606)) (node (lf 6644080675) (lf 51132995510293) (lf 139654017630382) (lf 6644080675)) (node (lf 129204361715875) (lf 8255168603) (lf 8523833403) (lf 129204361715875)))) (node (node (node (lf 11074084997) (lf 7449600047) (lf 68725987057693) (lf 16980484317)) (node (lf 7748434236364146507923) (lf 34638576148527) (lf 486445941139456068) (lf 3293509)) (node (lf 120409073885339) (lf 1925325) (lf 7449960491) (lf 120409073885339)) (node (lf 125905692565667) (lf 4353854988144777773078) (lf 549504032302579762) (lf 125905692565667))) (node (node (lf 84122371432581) (lf 450611) (lf 139103053717709) (lf 9445881518900173848766)) (node (lf 117108525670547) (lf 1613893) (lf 61029942616135) (lf 3211615)) (node (lf 4228112407) (lf 1712209) (lf 8389501005) (lf 4228112407)) (node (lf 100616656707747) (lf 5973401673) (lf 9224480056518695862450) (lf 100616656707747))) (node (node (lf 385055) (lf 1499191) (lf 140202833862871) (lf 3326217)) (node (lf 10256777044239291965458) (lf 125907840311429) (lf 1908841) (lf 1245208)) (node (lf 53328528744465) (lf 6107619411) (lf 7449960551) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 123709622509721) (lf 17114783959) (lf 8560118009301034123428))) (node (node (lf 14026940557) (lf 101717107875993) (lf 6913040483) (lf 3178789)) (node (lf 88520954929301) (lf 57729796874311) (lf 860233) (lf 1523770)) (node (lf 8338730055520019054755) (lf 414379549934518292) (lf 7449944113) (lf 8338730055520019054755)) (node (lf 1417261) (lf 14832853147) (lf 16980599019) (lf 1417261))))) (node (node (node (node (lf 286739) (lf 486415151055273996) (lf 1810525) (lf 17114816699)) (node (lf 14027071633) (lf 549473243359494186) (lf 13060772241828668530722) (lf 3309863)) (node (lf 7969822190145161576596) (lf 3837319128084159971336) (lf 128108608659625) (lf 1753174)) (node (lf 6778298403) (lf 9003002018649834406084) (lf 59380607877168) (lf 6778298403))) (node (node (lf 7231862348606289805445) (lf 16040583343) (lf 105181121517887267174711324) (lf 572024230805094462)) (node (lf 5704425491) (lf 69823216672815) (lf 125909316706469) (lf 3162443)) (node (lf 1286173) (lf 6241787981) (lf 9224444023324234498218) (lf 1286173)) (node (lf 1368103) (lf 9076798002144061571222) (lf 2007219) (lf 1368103))) (node (node (lf 110512261111941) (lf 3959840803) (lf 69825498701915) (lf 3162371)) (node (lf 702645114753925252) (lf 55530236715013) (lf 4353900032388126785574) (lf 3342691)) (node (lf 14966595743) (lf 53331750363153) (lf 68726792233005) (lf 14966595743)) (node (lf 127005875298467) (lf 53332287332377) (lf 1040503) (lf 127005875298467))) (node (node (lf 11678236816) (lf 531458844581576726) (lf 1843297) (lf 3293455)) (node (lf 100615985488019) (lf 1630279) (lf 860263) (lf 138548666662936)) (node (lf 88521223381137) (lf 14295916691) (lf 69826438324327) (lf 88521223381137)) (node (lf 32438613270563) (lf 123709622395033) (lf 2056315) (lf 32438613270563)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 68725718605909) (lf 68727664902236)) (node (lf 5570207763) (lf 9224227823600260169882) (lf 15772475619) (lf 3178801)) (node (lf 1269787) (lf 8560262142083443769540) (lf 128108541313192) (lf 2064508)) (node (lf 6778331173) (lf 9003002017000365523092) (lf 974899) (lf 6778331173))) (node (node (lf 22541666230281) (lf 3288703017) (lf 139103053766869) (lf 141304358985951)) (node (lf 5704458261) (lf 105015911309471) (lf 9003074085041039229124) (lf 3342667)) (node (lf 10805813397) (lf 7315628109) (lf 7315742765) (lf 10805813397)) (node (lf 56628540153895) (lf 1777753) (lf 2023603) (lf 56628540153895))) (node (node (lf 756688309946753156) (lf 12550824099) (lf 69825364451415) (lf 3252619)) (node (lf 30238650343447) (lf 11953940561512800755716) (lf 131407143297191) (lf 3309935)) (node (lf 14966841503) (lf 123709085524113) (lf 139104127639725) (lf 14966841503)) (node (lf 26940786647049) (lf 6510288969) (lf 8523800679) (lf 26940786647049))) (node (node (lf 2214731785) (lf 100617327796375) (lf 436900846807679008) (lf 3227927)) (node (lf 1253401) (lf 179227241136199) (lf 7047274537) (lf 1376296)) (node (lf 1335331) (lf 1744981) (lf 140203773452463) (lf 1335331)) (node (lf 102815948431523) (lf 6376104027) (lf 8389615675) (lf 102815948431523)))) (node (node (node (lf 4630683653) (lf 7449468971) (lf 53332555767837) (lf 17249050875)) (node (lf 14161191059) (lf 16979959965) (lf 59930162520101) (lf 3178821)) (node (lf 87421711769747) (lf 8560262142083443753096) (lf 7315742763) (lf 125357748158536)) (node (lf 88255274378863047984037892) (lf 47834326425623) (lf 811091) (lf 88255274378863047984037892))) (node (node (lf 9740061028098951421956) (lf 97318524526761) (lf 123709890928797) (lf 9445881521099734106302)) (node (lf 83418980732527781374738436) (lf 140200551833759) (lf 9003074083391570215076) (lf 3195229)) (node (lf 6375612447) (lf 14832738501) (lf 8389501029) (lf 6375612447)) (node (lf 10847144907794660253730) (lf 53332287348809) (lf 1859795) (lf 10847144907794660253730))) (node (node (lf 112711552868493) (lf 3355738132) (lf 12913288357382577635358) (lf 3326211)) (node (lf 47832447049751) (lf 117111478853765) (lf 9076843046387410583718) (lf 3219847)) (node (lf 53328528793625) (lf 5839167571) (lf 139104127393965) (lf 53328528793625)) (node (lf 468400752277356552) (lf 123709622509781) (lf 7986798647) (lf 468400752277356552))) (node (node (lf 5436088337) (lf 9076626847213796245654) (lf 9445746397716005191840) (lf 3326235)) (node (lf 396330512580509704) (lf 15436792007) (lf 7047258185) (lf 1490998)) (node (lf 2886000675) (lf 414379549934633028) (lf 7449976937) (lf 2886000675)) (node (lf 129205167022243) (lf 6376087579) (lf 8255266875) (lf 129205167022243)))) (node (node (node (lf 13221568645) (lf 12819243183) (lf 68725718556749) (lf 9445872513900345131228)) (node (lf 1220629) (lf 34638576148511) (lf 486445941139456036) (lf 3342661)) (node (lf 837756402579759250) (lf 1925339) (lf 7181459499) (lf 837756402579759250)) (node (lf 95119098552453) (lf 4353827965996922093590) (lf 2023669) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 483379) (lf 139103053717661) (lf 9408965512754617893054)) (node (lf 86321931657349) (lf 46734412161093) (lf 61029808365639) (lf 3244383)) (node (lf 6375596055) (lf 53331750395977) (lf 8389500973) (lf 6375596055)) (node (lf 127004935774371) (lf 48934106505241) (lf 16980549861) (lf 127004935774371))) (node (node (lf 148437157003280) (lf 34638307680279) (lf 140202833862815) (lf 3162383)) (node (lf 100615582834835) (lf 125908377182341) (lf 7047274597) (lf 109961363914776)) (node (lf 10625473221738958618640) (lf 5839151123) (lf 8523735147) (lf 10625473221738958618640)) (node (lf 8560118005452542083208) (lf 119311441666201) (lf 17114783927) (lf 8560118005452542083208))) (node (node (lf 10805715081) (lf 12416630936) (lf 7181475939) (lf 3227941)) (node (lf 84122774184073) (lf 44535120437257) (lf 860201) (lf 125356808634426)) (node (lf 1351717) (lf 119311307530437) (lf 60480388137040) (lf 1351717)) (node (lf 26941055131685) (lf 14967070875) (lf 16980599003) (lf 26941055131685))))) (node (node (node (node (lf 141839281831940) (lf 15906218149) (lf 53332555817045) (lf 16846250171)) (node (lf 1204243) (lf 549473243359494170) (lf 15504023779) (lf 3326247)) (node (lf 7969822186296669536392) (lf 3837319128084159954952) (lf 128108608430249) (lf 1835104)) (node (lf 3020234789) (lf 8117540287063797563540) (lf 1007735) (lf 3020234789))) (node (node (lf 1122313) (lf 1450033) (lf 123709890978005) (lf 572024230804963390)) (node (lf 1946361877) (lf 69823216672799) (lf 130307766132933) (lf 3195211)) (node (lf 18143888236565) (lf 7315529805) (lf 1941613) (lf 18143888236565)) (node (lf 30239321546787) (lf 9076770979996205891734) (lf 2056439) (lf 30239321546787))) (node (node (lf 92919001391241) (lf 12550856883) (lf 69825498701911) (lf 3187075)) (node (lf 954848892909928580) (lf 55531042086981) (lf 4353927054535982366758) (lf 3178861)) (node (lf 12819095707) (lf 5436416017) (lf 110016824868412175078228012) (lf 12819095707)) (node (lf 819750800968704162) (lf 5973385289) (lf 974951) (lf 819750800968704162))) (node (node (lf 1187857) (lf 531454995955236886) (lf 53332555735073) (lf 3178773)) (node (lf 118209782145171) (lf 56630687899719) (lf 7047274569) (lf 94568469331996)) (node (lf 123705863938201) (lf 14698602707) (lf 69826438291503) (lf 123705863938201)) (node (lf 58827831877675) (lf 1008925627905638600) (lf 8523849851) (lf 58827831877675)))) (node (node (node (lf 2483101701) (lf 4228259887) (lf 68725718605853) (lf 8389607532)) (node (lf 3422740499) (lf 12550774941) (lf 15504007331) (lf 3244337)) (node (lf 32437539397651) (lf 7969930299079227113608) (lf 1925227) (lf 2080894)) (node (lf 3020201989) (lf 9003002018649834291348) (lf 1007715) (lf 3020201989))) (node (node (lf 40133852274697) (lf 3288702993) (lf 121510733455517) (lf 141304358887615)) (node (lf 1946329093) (lf 140200551866551) (lf 9003074085041039229092) (lf 3244369)) (node (lf 8117288054694580748428) (lf 6241755149) (lf 68726792478821) (lf 8117288054694580748428)) (node (lf 56628540137507) (lf 53332287348821) (lf 2056419) (lf 56628540137507))) (node (node (lf 900803498022609028) (lf 12550824083) (lf 52232909938719) (lf 3260675)) (node (lf 47830836387863) (lf 11953940565911115702276) (lf 9076870068535266394310) (lf 3342703)) (node (lf 1318945) (lf 114912656949392) (lf 139104127590605) (lf 1318945)) (node (lf 468400752277372964) (lf 53332287234073) (lf 8523800663) (lf 468400752277372964))) (node (node (lf 3288473609) (lf 7010591510958326464662) (lf 436899747296051232) (lf 3277079)) (node (lf 13745439023113) (lf 127008023060679) (lf 860261) (lf 102266124582956)) (node (lf 2617548835) (lf 51132995624981) (lf 131407344877742) (lf 2617548835)) (node (lf 129204227498147) (lf 6241869851) (lf 8523833451) (lf 129204227498147)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 68725987057741) (lf 17249050861)) (node (lf 12013723795) (lf 12483657884) (lf 55531981545509) (lf 3195205)) (node (lf 102814874558611) (lf 876635) (lf 7449960547) (lf 138552693194836)) (node (lf 95119098552483) (lf 52232641372183) (lf 811059) (lf 95119098552483))) (node (node (lf 9740205143287027277828) (lf 97318390276241) (lf 139103322218701) (lf 9445881521099733975230)) (node (lf 86321931657363) (lf 860289795624386718) (lf 9003074085041038983332) (lf 3244381)) (node (lf 4228112411) (lf 15906480325) (lf 7315693645) (lf 4228112411)) (node (lf 10847144912193109418018) (lf 6510288983) (lf 1859763) (lf 10847144912193109418018))) (node (node (lf 253969) (lf 3355738132) (lf 140202833862875) (lf 3178761)) (node (lf 10256632915856673923090) (lf 125907571875973) (lf 9076870068535266164902) (lf 92369177608216)) (node (lf 53328528777241) (lf 6107603027) (lf 1135037413930401964) (lf 53328528777241)) (node (lf 128105521160359) (lf 119311441764553) (lf 7986667575) (lf 128105521160359))) (node (node (lf 5436219409) (lf 9076653869361651826838) (lf 9445746397716005126304) (lf 3178785)) (node (lf 396334361072549896) (lf 1646665) (lf 7047258153) (lf 109963377180726)) (node (lf 11476983971) (lf 414379549934632980) (lf 7449976913) (lf 11476983971)) (node (lf 1053944579064430763) (lf 14967087323) (lf 8255135803) (lf 1053944579064430763)))) (node (node (node (lf 11074183301) (lf 11745452199) (lf 68725718556701) (lf 2089087)) (node (lf 1677893651) (lf 69823216705591) (lf 468429893160960036) (lf 3211591)) (node (lf 981871590655615122) (lf 15705260236) (lf 4501501009324950700074) (lf 981871590655615122)) (node (lf 125905692598437) (lf 4353854988144777674774) (lf 2056437) (lf 125905692598437))) (node (node (lf 110510650499205) (lf 417827) (lf 9298167940976811278492) (lf 141304359002337)) (node (lf 117108525703317) (lf 55530505183301) (lf 61029808136231) (lf 3277151)) (node (lf 6375858207) (lf 5436448841) (lf 7315497005) (lf 6375858207)) (node (lf 100617059377319) (lf 5973401625) (lf 16980549845) (lf 100617059377319))) (node (node (lf 1302673) (lf 34638307581975) (lf 140202699612375) (lf 3211535)) (node (lf 118207768879251) (lf 1026937276964864197) (lf 7047274597) (lf 116558433779736)) (node (lf 10625756950164884652048) (lf 12470404365078758055954) (lf 8523735143) (lf 10625756950164884652048)) (node (lf 8560118009301034123400) (lf 123709622493385) (lf 16577781975) (lf 8560118009301034123400))) (node (node (lf 11879456905) (lf 12416516248) (lf 6778806307) (lf 3326245)) (node (lf 119307817394327) (lf 3837319128084159971396) (lf 7047028777) (lf 126456320278586)) (node (lf 2751766563) (lf 121510330785989) (lf 60480388137008) (lf 2751766563)) (node (lf 59926672416805) (lf 14698569883) (lf 16980598971) (lf 59926672416805))))) (node (node (node (node (lf 10872832132) (lf 8707655931444491223180) (lf 68725987057755) (lf 16846119099)) (node (lf 1543675923) (lf 549473243359428634) (lf 15772459235) (lf 3244331)) (node (lf 7969822190145161576584) (lf 110514274869385) (lf 128108474212521) (lf 1867876)) (node (lf 55528357437477) (lf 9003002018649834406036) (lf 974947) (lf 55528357437477))) (node (node (lf 40133852209157) (lf 3288719405) (lf 139103322218715) (lf 572024230268092478)) (node (lf 46731190542357) (lf 11732412989545260630046) (lf 130307497435301) (lf 3244363)) (node (lf 18143888187405) (lf 6241755205) (lf 7315742821) (lf 18143888187405)) (node (lf 30239724216359) (lf 9076798002144061472918) (lf 2023651) (lf 30239724216359))) (node (node (lf 110511187435657) (lf 12282388643) (lf 53332690001951) (lf 3195139)) (node (lf 1237015) (lf 55531042021381) (lf 131407277777063) (lf 3244399)) (node (lf 14966579355) (lf 6510223377) (lf 139104127639781) (lf 14966579355)) (node (lf 1384489) (lf 48933972287513) (lf 974935) (lf 1384489))) (node (node (lf 2214731789) (lf 531458844581478422) (lf 436900847076180048) (lf 3326229)) (node (lf 118209782210711) (lf 179226167279687) (lf 7047274537) (lf 1277980)) (node (lf 123705863905425) (lf 14430134419) (lf 13503584176538450182190) (lf 123705863905425)) (node (lf 10994736874783114616866) (lf 1008925627905540248) (lf 8389615723) (lf 10994736874783114616866)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 53332555767885) (lf 8389607516)) (node (lf 5570224147) (lf 16980074669) (lf 15772442787) (lf 3244351)) (node (lf 50031738724379) (lf 8560226109437932765320) (lf 7449976939) (lf 117661166649416)) (node (lf 6778363941) (lf 1761367) (lf 1007699) (lf 6778363941))) (node (node (lf 40134926016521) (lf 3288670225) (lf 123709890928845) (lf 140204578693311)) (node (lf 5704491029) (lf 140200551866543) (lf 8707908163813707907236) (lf 3227987)) (node (lf 2214846487) (lf 14027432133) (lf 59930565189677) (lf 2214846487)) (node (lf 56628540203047) (lf 5973401685) (lf 2056403) (lf 56628540203047))) (node (node (lf 24740957921293) (lf 409636) (lf 12913153249393756520478) (lf 3285391)) (node (lf 47832447000599) (lf 117111747322053) (lf 9076870068535266394278) (lf 3252619)) (node (lf 18144022470681) (lf 123159329734800) (lf 139104127590573) (lf 18144022470681)) (node (lf 468396903785332744) (lf 6510288921) (lf 8523800631) (lf 468396903785332744))) (node (node (lf 5435957257) (lf 9076653869361651925158) (lf 9445746397716005191888) (lf 3326231)) (node (lf 18143619751945) (lf 14362935495) (lf 7047258185) (lf 1409068)) (node (lf 2885984291) (lf 46734814781461) (lf 139654017663150) (lf 2885984291)) (node (lf 129205167038635) (lf 6376087635) (lf 8523833435) (lf 129205167038635)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 53332555702301) (lf 17249050845)) (node (lf 12013756563) (lf 1564735) (lf 59930162274341) (lf 3227973)) (node (lf 120407060603027) (lf 181426532859980) (lf 8255299691) (lf 123159664394326)) (node (lf 125905424130211) (lf 4353854988144777773126) (lf 679987) (lf 125905424130211))) (node (node (lf 9740205152083120300036) (lf 1466419) (lf 139103322218653) (lf 9445881521099197104318)) (node (lf 117108257235091) (lf 1144019321196232862) (lf 1892455) (lf 3277149)) (node (lf 6375596059) (lf 15906611405) (lf 7315693613) (lf 6375596059)) (node (lf 96218610196643) (lf 53332287348761) (lf 1728691) (lf 96218610196643))) (node (node (lf 385041) (lf 294932) (lf 123710025195679) (lf 3211529)) (node (lf 10256777031044749778962) (lf 125908377247941) (lf 9076870067985174806694) (lf 94568200896536)) (node (lf 53328528777233) (lf 5704933395) (lf 1957999) (lf 53328528777233)) (node (lf 6789194545579406164104) (lf 119311441764505) (lf 17114783975) (lf 6789194545579406164104))) (node (node (lf 10805715085) (lf 9076653868811560468630) (lf 1859683) (lf 3244321)) (node (lf 396334361072533512) (lf 44535120453701) (lf 57731139051561) (lf 117659958689846)) (node (lf 15235080355) (lf 396363501956268052) (lf 7449944145) (lf 15235080355)) (node (lf 1053944579064422562) (lf 16846135515) (lf 17114833147) (lf 1053944579064422562)))) (node (node (node (lf 13221666949) (lf 12819226795) (lf 68725718491165) (lf 69827243663423)) (node (lf 46730922074131) (lf 69823216705583) (lf 486445941139210276) (lf 3227975)) (node (lf 981886983952629915) (lf 1679437) (lf 16040960235) (lf 981886983952629915)) (node (lf 125905424130181) (lf 9076798002144061571270) (lf 2007267) (lf 125905424130181))) (node (node (lf 92919001325701) (lf 417811) (lf 1826911) (lf 17249059068)) (node (lf 117108257235077) (lf 55531042054213) (lf 4353927054535982596166) (lf 3318163)) (node (lf 10805829783) (lf 6510223437) (lf 68726792429645) (lf 10805829783)) (node (lf 127005338443943) (lf 53332287332425) (lf 16443547861) (lf 127005338443943))) (node (node (lf 1433745) (lf 279253416822489110) (lf 1008928926708973726) (lf 3244303)) (node (lf 100615985504407) (lf 954875284611965060) (lf 57731273498697) (lf 117657945423896)) (node (lf 88521357631641) (lf 14430150867) (lf 7449927727) (lf 88521357631641)) (node (lf 8560118009301034107016) (lf 123709622493337) (lf 16577781943) (lf 8560118009301034107016))) (node (node (lf 14026940553) (lf 1531963) (lf 7181492323) (lf 3211559)) (node (lf 6789122479188201341064) (lf 3837283095438648967176) (lf 7047028777) (lf 1638472)) (node (lf 55528088969251) (lf 117112149942421) (lf 60480387940400) (lf 55528088969251)) (node (lf 216197523944275980) (lf 16846119067) (lf 17114816747) (lf 216197523944275980))))))
set_option maxRecDepth 524288 in
private def p2477455 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8f40c4864a906f02ac41b46c1819e0992323c647000900ee01d81d68d4f15743114317862e120c35386cf0d8121ce21f863a90db1044305486b847209823b1c0810ec52036208860e8a3712240bc44cb8b2a126a028c0510db202ac28d84cb0dcd190e07282708a3702ac20e882e89970a34085c72d0df1014643986f900a221340b2810a86db00140c986430da219e2028c8730df20144085c6e7083a1daa028c8730df22134382886d00a2132c3b5841b081608ec12880b101460db408544cb8b82170c2e385c50e1a1c0c38480e107b211643ac83a10b6e16bc0b7c4cb04ed042e2f5823b0b32183412781710a221c7a028c8730df21dac14b88730df217ac436863900a220fc38685c30836102c2f5823b0f6e094405880a306da1e442cc824f02de146c406886a80a30a5c37c80510476094404d810b025921ce14686e710c710744314871893621be2ca825290db1bcc43688590dcd21b6379828d0df217ac11c85c90ed609443db840b083602c4051836d0b3218341278171101a14a4435c0050906194c34886c290d307b40bc484d88221daa338c0b10c93044400286490ce118e631c884d0ddd219e21f839e81cf1784073827090cb0fdc1fa8634900f0f24403484d909a100c3738863815e20ba430c0490211217e2f2860a90bb08ec42dc0ab04a1201e055880690b302bc392436f86de0dca42bc4850bba135a33ac05b02b6196c3688674874f141c25743a1874216a41d346618d92198242ac3950985214e11c87bc90a308e4397484f86a60ebc1b9484d8806212e3b5828d0df12126299861086df164c1b7849c908f03741d14845818e1e5a421c27104de037c3bb4841830a202241fc2b10566018a41ec0e1020d18e620188388c6f026c39244b58c72169431b44af896a167c257483b86a60e6a3dac0430f6920e629d8610906f162c12848358bca183a419c0c7087e0e8a418c1eb02f120be3c58250905b0d6422083969057179431248298da2190c00246978d9e1a5a413c0c7073520961d283a706ca1182411c0af100b201412848218b7a10ec1c5838506be0f9a40fc5eb103b106430746ab8d560c5a40dc23904c920662d48382902f10ec1c3481588561002409c34306051d86139827104421d821c6c0ab01ed0e161c285a1071920462d2826e901f0124188480d88fe120438f480b88220dd2404c239049d032606580c90e51201e12988058b2e0dd2401c1a303a1200606785d504c51ffe17284c28d1708c4345805a8fab0f343ea465d8cba016a3fec2e50ff711e425f47f981361cb23fbc0a50e591fd61c587f3813609423f8c0dd01311fbe0e0826e8fbb13743ee47ed88260dd23f5c35306e91fa61a0846c8fcf039413947e58d4e0c5a3f1c35306e51f8607083a489df0afc277849e8fbf02bc20987d88fbb11e429b849a8fb712742c983768fb30efc15f83788faf038413847d582aa1f521e3c3c70fab00c407b47d38b5a167428384ac8fa3038413c82708f9f17dc38647cd8a0612b23e5c0af04a11f260dc826e8f8f0b5c25946a98d6e193e18b864f0d5107de10e817503ed1f1601883d101e51f0e16a84b08f8308ec39a47ab890a140c3d542df8f5a067c0ed84ad09620cd400d82de8e6f058439b47bf81c209ca3dec5d3035609823ddc5cd0bca1dfa270c4e1035607323d8c42b0f611ee605582568f6f14cc30647b5833e076a3d9c1430102018a332c0050166190c36886648f630d841c547af890a0b4428084b08f5b16fc0cf82db09611eae0cb84ac8f5302fc1c446a380820b4c18846458c8a1a8c18b47a781c20bb41d247a58aba111431347a388f2126a3d0c6d30c8d1e7e1a385828f3b0bcc28282ee8f37179430647998a1e145424c4147828e0fec230479786a60e623cac30100de0bf23c9c0ab078e18a6128859706ed189e31485850c4d1e462f882828f1f162c2c886248f1b173c14e82628f171644307478988060e2a3c3c2d109551d3e2ae857a822b04543a746a58d4a0c5a3c2c2910e151e0e05e8781887616f41af83868eff1114312477d855a09c2289c1bd055209b20f4c1ff0406144c0f4477b8b660e1a0b2c1650e091de62fc85fb06391dde0de80628eeb065c0ed47738a9e12b23b8c1c103b51dbe17685dd07491db62f285410c191dae2f5860e8997132c31d47698b7e0b4425847678372091c13945ab8472094a13ac5ab04e91d960dc824704d91d8e10d87618282018a3afc5370b051d761b083868eb716fc2d984890ea60e223acc5d907451d5e1f080b702091d5620983c106f11d4e05b80068ea30d4c1d783768e9f0d8c04c474d8c7a1c123a5c29d0c491d2602d83170cba1b4c35247478b660dec258474588620e1a3a1c35f0749042e08582848e83121428184ce8e7f0d7c1d1473d828a100239dc35f073d1ce605b8363070d1cde0b38062806f016c01b865b0da2195239ac185049d1cce0c7824e8e630ae41bb472f8316093a396c23b04a11cae1b485b88e53001402d86470da61972325c0050c93192c32447278476093a392c23904a11c8e215843906391c86156829480bb017402f82b48e3f001418b86490d9e1a9a38ec5eb0c191a2e32d86d10d151c6e0d7855f09811c5e1cc859704c51c4619f841708d91c3e38883b507961c3a388c71707721c4236fc3b5079e1b7a38cc2d10705) (q (ReplayFast.packedGroup 6 0x264e057887c932315040c784ca931f063c27684ca91930ddc2c98498892f125c464835506ed263611c873293171024221846893130d0423348d788f6235a4c3c0db0ead261607085e107ae1d0a4a4c09b04a9212620c88489283106429fc0a5105d14b64c181830322250412880a10c961acc29f852d0fca10362068948928316443c586c31281260e12b824f014202b42c8823d0f16192c4a0c60d081a107c4a04981849e25fe2c8860c92fb1024221846690df0e0c1c382b9013621bc24e497b90521a4c16449798a661e6a4bbc18b04ad25d60c580af04ad25ce20988228ee309e43b848ef85da23ba4b8c27901be041a09fc109027e04121cfc5d9073d25be107820b098125b613985b70eb10bfe18282ff07720baa4b5c18303221b0c3238969814209424b3c24f0b2a12724b2c1830c95258e15f875092c3062c24f406f8b1e0e62036c06d00de160a4afc00f059923d617688f48f0f16fc3c3495d80de01ac235495b91b20e5a462c239118925660b6824e92af179c298860c92ab0b941ce472982b203d20d2c1a7034a1ca24a2c251128a183a4a9c2650986031c17183a492a3174c06783bb05ca09944a7c597073525362e784d3034621aa4a5c407129317a430749478c1e183419584070fc9110622384410e91251604d8403070d250e32e86510c8e1b0c04e82508997132c12749418a5a1f9249fc083061924c622585cd0aba1882273c4e7126124f629485e70c1924ee2b0855b0e9121d612b887504a124e600b801d03b51d3e1a084e50e9d24de3168223056d24d60d184c492671394498c55f0b0124be04380d4925b139417283028ff7136c2e5855d0ff521fe26d887e8ffb17342ae87fc925716343054929848e177c0e18276924f0d0423548258d4e163425f40e787420e9441285b70296039a48fc5ed123d24961a98396915f149c457492386be0e0a490c55d0d4e189c2f6888c923f17bc3a4491d8b2612fa48dc0bf0712006c082491988560e1a48bc5ef0c41245616987a8910b0d1c44243b7819e0edc400859707311f5605287d4913f1014207889e922708e442d491185ca12fa487c34109fa1602486c5370af9242e2c788ec921306640d08006920f12142694905818e10fc36949038b6e0e1a480c3e1071123fe0c8825281d304fc07448fd87be16dc2d18433017a0e1a47dc38311f30e1c00f82e091cb1644311452f8a5e239247bc35906b61c7a47ac5e101c21d0a479c1f302f123c61238249000d11363f2844d0ca113860c3822b09c1167e2df82d10b3e12c2477c4590e75167e2cf85b3071123b62e684450c410aee1df837911560aec3a448eb8a76183228ac5150b3123a6120829d0f790a6614d82990ca112ae2d084aa91cf0d5c1bb48e588f61fb2471c12f027611a2470c69b0595237e10b820f0399237623d849891b71f1409783c691b3164c26148d78fca11f432548d582fa191a354c29d0c451086354842091a714e4305417f88fa05fa398c09b0e6123462ac84be919f122425948cd82aa03c2465c29b04c5232629a8527092e1aac3298357013e0dda463c43f0c49231605282509187171c3cb48c18316094a45fc22b0ddd22f615282a30cb905fe0bf849a9177055c23648978b06225c1a3865c839f00c40e7474d8e9a1c3245cc33f081e119a45bc375064e0dda3d0c7a101b122a62f8813b115104ce09881330c4922d62f884491151225e2c1857d067e225a459c5f1053e158431148b18aae133a457c5350fc922b62ae85cb0c4122ae1aa840506e922a61508624914f054c07843c386a60f0a452c18511151fb60c3849a87870f0c05387ec914717c43bf48a18be21a9a44fc0a301621c7a44ec2bf0939226e202840f0d5522661a1833b1119225e2ad86a4912b0b8c17e477f8b9a1dfa353c5cb0d4d224e328869f05d1224623c84c2911f13dc15f87da911b110c2248748911700c427e81d29113104c234488786ae0dd2277c53709dd221619f874891070e8c1b2831c8a331464344c0050d12079a35ec5250b05113e35e844e9103173c13048158bae15a426647f18b3a16bc1c347e98ad2122c291477b8b3e1dea38cc3cf07961b6a369c3a10746177417846d18b7e121c2dc46b1849a1ac2367c5bf0e311b2605b87f08d8708f411f864a8d7f16fc25946b38c221834206841f0bce1f922d3c5a30b6e0e2a26ac23904c5134626885a709a91ac612580068cf320a432586790fca14fc0c946af87961fa21d8c5d507611a462fd88148ca71a4432946858d221a1233ec6910cf919ce34886728cdf1a4433746678d22199a32cc6910cb1016e35f805a800b1afc00246998d7e1a62326c6c90c990d76367835c8d031b3c340467b8d9e19ea335c6cf0cd51a7e367869e8d4b1b4c35246478da6191a34ac6d30d65198e36986948cb71b4432d44838d86120a1aec6af06b9197e358835c80b7198c02d465b8cb6016a328c65f00b5001632880048c9b193400246538ca60012421c279108521f61d787ea87630ec443e438d87920e3238dc5d30e3520561b088148d470f8435147a389ba1e8a289c2450a251e36120878c90ef0ab443b47af8b7e1eba3d8c5bd0f6121fe2ae84790981107620e883490fb0d4c0678398901f0bb440746618cc2016a43dc0d70f4300143d0866890f3107441148778bb6180c31d4875847e) (ReplayFast.packedGroup 6 0x17fc315862f10ca24a43a947a98b7e1ea2506c12b0db1282e2c2880c83b309e40e081d911e209ca504c279038209b23d4c2db0f5121962df8389070e21943be499985b6068435f44f7831613da3b9c5bb033a1dca49cc3d70f0523562d885af04e218bc1d1477583721dd20b4c05f02d12306368877c896b0a5c2ab843f096922762c58251049e004405188d4807300e4084479d808e018a0ecc03f04f20704136827303b224e43b180fe85bf140c16f4587807e26640828763003a075a27bc58709ee22722cec0b5000d04ae095876e84d717dc31e8630825723042c58a090256161413585bf0f121c2a217c4d70f3a133a135c5c7140a04ac2ce826b0b0a1704381870b141615a42178788941707042c285c10e821e263db8706885f0d7c4f98601085e1e22095c58b140a04ac504c85b0e0104ae2e3859d01d604ac3814a038ad2122c26b48c18b921bca2cec58b10b6167438047c58a8e12ca0ecc1c103b223c22ceca0504d617042e285c70b921f1438487030de60d7c2ce8a030e0d167624285bf13e623042ff86010df21df42ce47c58b8209ac2e287090b921bcc2e3870306be281438585f70b7a27cc3838705079e162c2768251013602a4052809d0dce10ec3c0824f07160f540c182b90dfe194c1a086a10f8927ce28184850f5a23c42dc4949864e0bf2389c4f909da1c4a477c547106f153418e47c585d60bf23c4c3d30efa248a2cec5af0b3a1cb43b5809b0f111df616b831c893712242dc426b8dd6171c2e2826b140a170424d83ab07920f4438487030e0223bc37f449b84d6126c5024745848a1df224dc49b0b8e1c0c22c85c50e1217041af83d30e761d6417182ed018e1bfc01884ff0f8a026c05286e7086627cc180412b8c7a16f422c835f07a610c43a2875913e211cc048812b018509ae135849b906e1c02135c6eb04d6161c4a4870b0e0e062c27a849a93df0b4c1c2494984d61c142df85c90b8e1714502858b0b821c2c38487030de612141af88c10df21dac396824f082a101c04e8931127a1f92460c603048a16e2135c26b0dd5222e04d838a84d709ac3b7c5c50e1109ae502826b0ede1c1c37f818b1116230445f80a510430a4c373476f890a03ac2e485c70b7a17dc2e087030de60d7c2dc8245048e092437c800705b61fdc41086e684d71bac2e287090b92281450383d506be1704176876f0e7611744f785bd0bee170438386f30316252421c831d0ad2122c26b826b0b7127be176835f13de140421c88150639281e2e38702940b170c3864a038b0a1eda397c58b0e5d280606389ff834627f614b826c93f70ae41824097812e10024fcc5b306fa12ca4fbc46d07d6114a4fac35f13dd126e299849a93e70ae41c249f18706007c1c349498b1625241c349ef87aa1b3a460c58b118127b6168838493d711a4191846a93d3031c4f3c24504e5279617289bc8fa3178412287d091770d1c45d49e3815e0dd24f0c6530d41277e04e80a90ca527760bd880893b70b941cb48eb8a721842344c5eb11d5107e29c841f0c210846108868893b3055c23549d782aa11a2443c88704ad27562c788ac82eb05d40e249d3818e0e724e8c0db04e5273e0c282568faf17843eb425f8356097a440c39309850aa6120888084cf0524154806284bf099c2c5825e939b16542c3826090cf1fec45682e310cd20ce419862493970bac4094831837620c23e3c1990aa21f1a4e4c5490aa20c72409c02f1025220614e8880910f02b43614497815623fc24b8252813f027c44345758bde110c310857508cd271e323867f036927161a984450b9a0e5a4e1c35106e9232627982bf078a23224d8c62504321882423c45906ce211a498c18902fa192a32cc6590d41247622c83d908e521de493843f10ed1ef63c787bc9063092c2468195106122c60d188b0895716cc25547a78bc21e9a3a2c35f0e8923ce24788f2906b104441a47178baa1c5a1dbc5d5076d1ff62e8891c8f6b17bc49842df8f6a0b7a3d3c3db0f4d139e11484e689b7136c3fe403b846a00ea021c50700851d162de87448fc317843f048f3849623ca461c3af11851b261b386c88fcf17843f348d18bc226c23f4c5ff0fd12056245881486af0d541ab86530d421aac17388d0938317d42cc49bf85a20e224dec34109ca0bf24ddc251049e02b446a49b983562542217c425085e0c72161c2c3032212724dbc4e505ca24722bfc07300e215fa48ec91d073526d60e085df120d00ee0cd803a8f6b141c3da482181822082483c503120d26ce15c82fc892f060c24b404d80fa01340ed42a9848a06f4154826e912312340dd84ce89bf137c44849b186ce03941d449af868611aa3ffc4df08f21ffa4d6c2bd05861c7a0a4c273029209ba4d5c5e50c4126a6063883a8a3b15640f2851c8f470a4c377401b8036075a199c537031e1e8a170c389070e0ccc17041d983b200640ee47c9848e1f224d3c5b30715236646c839a934b060432549a38a761e6a4d0c55d11d9010e021819f03bd267e14b87a4917b173c45e865d0892189243fc5cb10fd267605e83e10709009e054802701ed1d161e987449337091c0e182729333040c00b810680fb076403e81da932f179440e47e784921f9a4cac19f04eb065c003426d84ea09b2405c2e50b9a111425f858d0c410886405858f1019087e10f822102f1))) (q (q (ReplayFast.packedGroup 6 0x262c2ce406f876a11142c785ed0bde01bc1cc87e5082e238a080c0e102010c1e194897a820317843a1835f05e20e8c1c3838907ea0c1c230814302011dde2fe85bd0b711dbe03a846a8e5f16fc4df459d93d61f921adc3c109ee1cbc15dc9730dcd0ade14884f6846b16ec258405780ae1c320b4c35b010e0e6a08ac19503ae08cc11a806281fb05040b482b681cb06f40eb405780ae1c1206ac6470cfe06c202bc0d504f2015c1d580fd087e111438185e101c20f5c1ed87670e020bc41d488d10b6e0d4400380e50b3903f602b8709075603f406380e10e06045438083e112aa1bfa08ac8c30e0503f602b870901aa09e41d581150dce03f438182bb0e020f8437f84e905ca144e1cb858f0b2618944ff84c285771c0c1d585c081fb0f5c07e8700822b015c38480d504f20eac15d870107ae0f8408a87030dfe1be427482e511460a5c13681a312b50aee02b870901aa09e41b580fd0e060f9402487a5052e1d9413681bd0cc2001c05a851281fb015c38480d504f20eac2f083db0ece1bfc07e82970fa209b413886f9037a09242f888b5053e001c31085630cc21b9c20980af011a0aea330c03f0176144e3b680ff02be018a07ec05707b60bc42f080d50756189407e85f10df2144c2cec6e70826278a289c2790bc2091428987d10556018c3b3876d01ca167208ac279017a1db428981150cc20aac031466184f21db43b2875302be19823b6c04502c603fa072c0bb01c91d4e3bb826c81fb0d442c788c70751039607085e104f209cc07e80e50372198607f803f000d159631586e689ef20d438540d580ae0eac07580d50e1a1bac38287090e16265c41a870107ae0f8438184f70dfd04ce4d8846908ce04cc039867489ef111427b89da81ab015c1d5825901d61c3437587050e1213ac39786e70ea61c0c22287590e020f8437f82e5101602341ce83970aca163c1ad877f0272198433680d48eb3104c4c947538dce1c141d583d712e61c02397c6eb0e5e1e8a39bc8ed09761662397c7c10d2b0a4437c4659888e0e7231ec54f119d18ae4cb870a87431db438342df8e1620d438040578756015c13c870d0e0a0e8437382df0685170620980af0fd50d0e38184450382177c1a1858f0be20e644f486f885bf09e40e085df01c20f5c1ed82730e021bfc16f858b882602bc3ec870687431c14386805704f2162c38183a10df217c41a143a18e1a015c2c582790382177c122826f052e1c0c38282910741162e13c81c10bbe03841eb83db0fce282413982b30e021bfc00382df017600fc38380ff0ec6075c0bd819b09de1bba2c2c6ff05de13cc483870687431eec3854343888a07042ef877f0c420a5c2ab826f0b6a10ba02bc5df07560964075870d0dd61c1402b86e7132e11ec385847d12e61c041eb83e10b7a1c0c37f844509fe02341a18151116a262c4f5846b0df21f9412285fd0bda23b43bf813907320e741a882f70b721e642428706868711ec23e806f13621942046c157135d01be23d85910b1e09444dd83990cd224ba02bc7050e1a1bac1d585df04b203ac09183a10e020f5c1f082ef0e061bfc222805708d227ac235834309ee0e6404688b502721be4037877e811b0234334866d0d2a19844d885e50bde108a27bc59706b60944127818902fa1992037c70d0bca1e1202bc4ff088a13dc02b812f00de04ca02bc0570ce913de03884f70aae243a02bc0571362056c2c8858f0cee09441278399010e24c21d0c7050e1a0eac25b825901d6161437f83db0e0611141b788c305d21a74350866f011a04bc09c83a10bda1dfa2c2c7050e1a1bac41a870b06d60eac25b82f509fe0f941c782910df208ec45a8251049e028c058817d1262194c45986a11396194227bc071005e074c0e8818b03461c1c24284d688fb24c41b2447b847e25a21d0c46913d61014352408d925e0354046825086df11144924365910e093a135c2bf031609aa159c5df133509ae24e8121111e11ec23e889e82430afc1b787d881fb03f4090412b8176001a08ac24501b60452090c1630ec103961b380e50132051c46840658ede17243798065140a170415981c1140e116450680e104f20f644b6407986021e5401940658b921bcc5068079140a171c2e2812b0b82281c070826b056609e40e087e704e6168c2db82470f4e0b7c1b287130e021c1400386ff0e0e0f0400482bf107e01941a0812086cb03841eb891b000d0b7e2d185b503820b7c47842b380f21baa135ca0d140e038403c8a090dd5048617e830505d619640194079825601e4503812107b21b62090ca0700f204ac36c870507ae1c040908a0b0e1505be37386f9025b0a343774121940e01e409586d907b61bfc1eb8701024213dc3834121940e01e409586d907b61bfc1d584ff07ae1c0438285c70b8a162c24285bb049e1cd444e817b0dde1a741a0854f05d626cc2594079940a17242e3858b0b8228342c287030de6116442380e10eb20e842db85af06be0d9431e816f0e021cdc15982ad107e0484135870b0c721f2c12884710dce026c03c812c84d7116413585690c5518f62b582b10c7518ae22c863d0e6e247421a88828b0b161439787068b0b161431587050ea6203438547538c56162c12880af0dce18be39a87a28c57283450285c90b8e170438186f30e020d7c3d485bf090a03841d188f10b72) (ReplayFast.packedGroup 6 0x19b61af83d70f521936383828f031e1bba315c86b09aa05b4471887a89ef23e4491426b8cba19444b5836480b31c0427b8701078209ac075823912e6094412786e70162028c14982910dde1be40c0829d0f1a228c02c43e5878213cc09043a382da06ca0a3c1470da50dbe05888fe85572284384427f8146239a02cc6530c9a191c33680d700b2015447188bd0bda226a135c0410de504ce099870481cf02dc0734163888a0ecc4c4414d90661352099c1330dce18ac0a6870302661b9c02086eb0de608e40b1829d0df20a3c13f4163876a11143bf871702c621ac1f2858f0bda17bc06981a7072e22144ec889283572414312414d84d604cc02086eb0de605340d5829d0df220240c282a68357010437980eb0c6e0d7c1c785bd0dce0e1c1c4840303560e8c37f41ab84720f2c23d8251101200440be864709aa19a40d5413380821bac379826b029a03ac09180bd05561c2c2f2872b0e0611141da813308060e141da836f07470b441d1472b8dd61bcc38585e5047217042df83a28b830d7c4a2870a8557010437987830e060ed414886f90556170231ec3610a1a1df2131c263120a20aa317c2d5095d015e2ae80568c3f24ec48f8622856f0934395426b84d61c0409183c1056d09ae37586e70e0213dc020826a8b8323a4384456391ca098215dc2e30985053638282bb07ae0f840a683ab00821bcc37586e70e061bfc222808d07ca0a94151847d874219421f2c445011a1c5c3bf878f0c4e26240698261042e105c48f42bb8e0a05341d582b785761c020a6c705029a0f841eb83ab00821bcc3758703056e0dbe38587bb01d6111409185e502660a944d5823906de0e8e428870686df101c20a86ff09fe0dac24883411276156c0178645060a1a4c1a1c25100260b3215bc0410dd609ae1a186f2829b1c14375814d00821bcc14e86f9056e1c020a6c3ab008203ac379870110a609ac17a83db0e060dbc174814d0d3909ae1d5886b034e068c429870909aa1c0409183e50dfe13fc135870706861c2c2f2841110da20ac31188e30a1e155c44c885708da0b8c4098674868708e4317427f8e6a1bba12fc9e105d106ae47180d682c706ac27587bd04be273442a415f80e21dba0a6c4450efe17b42f788b90d4904062cc861f09810106020870c818b08f411f8664812712f42c0406f8b7618f202bc4c10b1a22b2020c70500de09e402b804101261c2c1ad87090bca01bc02b85630bc211f2020c06f04f2015c02080938e861c0c1da8342808301bc13c80570e1201043818445076a031437f80930dce04042cd85a90eb21c0448a814d009209e43ab8007133e1d92080c279088a0ed406286ff0b821c04080814d818e04ae4ea83988203012413c8767020a1d5c073c0bf000d024e13c8445076a031437f80930b3616a426e8701108a09e422283b5018a1bfc024810702c6057c4cf87528127012404980c711860e6438083510b7a1372062c4e905ca0402049c27904fe1d9c095810480831c2413c80570bc2038402080e708fa0bc43738049020e053404985a10b7a0e8c380843f07822222049c2790bc2038402b8049020e03140d180e705c6024c0bbc1770e0d1dc628189950ee11d0e0e085df04f203843f38a090ece161c003447d84f2010405a847c8d1f0124289c2d10a0e0c4226ec0bd102d05de23c80fd89ba130a062c9e701fa09b2049c2790092038408380c501fa1d8c04980430eae05da062c27900920384083827104da16dc47881bd07461ecc02140938a0e09e402480e1020e09142fe87d10ec21d8c041804303be0c4c06284a3012616e223ec27901c201043b3812a84ff036c05a81048203274c28940e781c2039a037c70502021c24375805701d611f41b5827f00de1be42f8823b05561c2c4cb872d0ed6093c04d8011080605ec0be818b0ef60e14332870705b6021404488f1000e0a240e183f583c205e2155c6f90f821bbc45a823b0b7a0a4c37383a1049e05ec0c58707090a1ebc2a784b3095a1bfc15c84d911660d04328802f060901be38487430dce01bc315427f876a0f2c38188f50dfd01be13f805704b203ac155870300de0a9e14786ee80df0ed422283a10e6a01bc34785970f1e26c4153813907310aae2de82450bbe03841af88f507ea1ddc1d186ff0556121427f84610e0e10ac0c5886e8e870a44387c28d0e16268c377447d8dd61c0423e870f0dce02bc085470f8e021be43e086ef052613da264c95d03a111f627b83c105220aea1fac5df048a038413b874306be13243bb410182021c121d0c47b08f901062f080e101ce0ca4082804105e10d6e4cb86e682ef09142f080e106be279c00381770eed010602088f0865317840708105020601ec3b0410181d60d6c37587010202026c05e80bf016e1b9c003810b0c56026c12c827f07420ca438143a1848e17841af8777091225dc38341018dd60d6c38084b700ae03ac1d086f904760fd4385872d103e1dac127840302fa062c0c483850e0e19942df82d1010e022c080870f0e061676222839887eb1be42f884b700ae16f4080856287430d6c38083f50e16265c38585e5096e015c37383a10ac7268438143a18e16040414685bf07421bba1fac27f0dd60d6c38084b700ae096407585bd02021c0c14886e706530ed4222847b08fa1a3c03789b10efe23b4153856302a2)) (q (ReplayFast.packedGroup 6 0x142c0f08869098e148a361c3f70d851e463858799051a1bbc378c53b130115060c5870b0a821e6231cc63908661c022a0c9810a8204b2317c0490a0a076a28cc6f9109a1c2a20dc4850f990e964ab841b05c21f9214fc5070c5d03761b380dd074904e620c883881af0994130813901ad03e614f8011053a1e3415487910c46021c0b6851881d3166c40c409181f2024407445cd8de2093a13ac6850a0e1eb413a426384c61bba1d1c1c9074504ae2e6812a8f5316dc1a8882704e50746017822f03a106ae14e81aa8d5317c435447a78dde22fc0e6c18503991e9606082db07091ca6016872884c7152c13147998e4e1be23cac24f04ae08ec05286e583e61be225ac0cf0dca1ff425a839c8df7181437d46ad8bd61be2312c6970d590fd612082610506068c1fa42a185420a1409b862483fb07f42c0478592ae184420a87e48ddb1564376478384761cca3bcc9a70d7d16be2dd85ad0b5e17e43bc87230a9a0e2c38784b28ee71bbc45f88a4853f0a7c14182130c451c3e04d870e84bf0ebc1a988c3072e034412f476f87320e5c06988928e5708ac39547658c42189c106891e89e706e408a4121857e0efc27987db014602c412181208947128c2dc4757827610e2020c1670081190e2e382e509d2130a30fc18b03a50d1619e83450c3d06962a481a4881f0924321437183222592121c40f080a0dc4121407b8ec601ec0ee46f1847208ec37846e58baa1b923a3c1410569114609d84508e8b138c26047438b0211ac2ab88728e5713c40c381cc8d870b8438f449d8b8e249220dc41b0a8618421dbc41b11d50b862f482e08487235c24e41e38486078c3c8431180960c2e058807f831a095a025c64b0d8606041274019888a0eda00bc2d106220c2c03f804b0032005c2cf424d849a001a387c17b04ad14c62a185310d551bf630286d08df7181c3be46ed88fe12fa372c0cf0dc90a2e2e7828a835717c40d5878c8dcb253c40046cd86b20e62364c3eb06b20e5a342c2d10a0e051e3b481470b3d1a0605f89ee8cdb0b6c05f83848cbb157427284be82670d843be8385017e001c21e831c805300a40994039817e00e2326c6850d99158e32686ec8ac315840d3856287f3140c1fc464d89b2138c27686fd07f21bea315c291051e1b921abc35306ad04861df81208b1316fc31541d98bbe0762133c24504cd1476295851c875b0eb44e245718a0a15c2037c19900dd10f62df843c86af16241ab42218782088202bc5cb00ad023e2e5808e8c57177c4f941d98a0607622e0c5d1136d14762f9851c8b43176c46a457187b6203a2b2c0651035038e12480e2823b121408e455387c22452289c5d10ffd13762df874689ab16844fc443d89121f1a21cc06509a910ae032886a80b316ec02c440b8bb61d1210ec5d7140505d610e817487f312143b943f781460fbe11f825086bb17843df435b8d0206c2089c1730365038e071811301310b86205860e859f061c3ee42ab8bbe1fba145c2a91162188a135c2150981098e2a9831c846b1bbc147810a83e70a4437340f592ba03d20f5c6c306ba16620eac40f067e11b20d2c48709590536361824e808301043864147817e1d6a099c02f034901060208704811f15744124059890e1f12020c0410de6016404781330e161eec14e86f9132e1c3c3734133826618dc38582390e06051c14b829d0df2053437f81d50b7e1c1c155828d06b507561af8389070e245416882cf0e0e0aac146843d07f20fdc35886c9051607ac003414d8e1617944cb86e70b8216fc38384f3132204b20a3c70306be1c2c2f281470b3605320a3c2390e161c0c1af82630c6e0e241c382d108061c1c0a3884b0ac9051e4c686ee82671c2c1eb89970e061b9c3dd829d0e1e1be2047c08f0e06111402c85bd00821bcc09983b5046a07cc0ea829d054a0a8c37c81470dfe0b841a884dd07120e1c37382d108061c1c233846900e609aa170c0410de608e41da824f00920e5c17185130c99092e2de8361123107560478703076a01043798445026621ac3bf86270346163c2ab839705c612f438484d10a0a075211ac0410c6e1bca0f9c05907c2075637f814780821bcc0478703076a111411c805906d603ac128824f0022051c14e82a505461be414886e7011a11ec32e864703020a9a0a3c011088a21ac26a862702da034406982170cca191c046865c823b140c11a408f80821bcc11c87f303aa01641eb878306be16f402086f306d604cc1c48387085610e418e85f9028e012448a82d1020a04fc38380dd023a023c0038297053a1be40f9824b0515051e02c85bd06be0f5c1c3843908560c742fc804102661e0c20186f30dce0e3c11c80eb0dfe0f2c128847b015a093c315817b053a1be4336814705c2001c2a384870f5607cc4798523036e15c20eac0410de608e43f980410de601641eb835f0b7a08e41b5813307120e1c2158439063a07541688707011e0a7437c828f05571ccc377408f871e20240c88183031e1bbc14786f90be20aac04787090bba0bb4245894c811f08e423c859909aa189404783ef0ca6197a155c50505550756020813300b216f41eb878306be0e1c2158439063a100c37986e7071e08e407586ff0796094423d80ad049e05ec315829d0df219b41708547090e051c256800703aa23ca0a3c35f07ae093406e81470d91) (ReplayFast.packedGroup 6 0x11140af444f8c9e113a2f1c5070ed115860b4866481c71ab407080410ec1036e06d80b50eda038c0314015802a004c12b431187ee0c42274c5bd09c310c430d408f8aba1ff40478a01098911be0ec80db0ee110d62748910869310fc19c846e85f710d430d42c989c208ac0c384ed0a6e0bec2c1857d03a6237c297849f06820cfc007856705921a64365410f8456061c276853705f615842c181d30fda127c1a0833f068e003c2c682c90cc622f2086c10d021e1c7a17dc4ed0a6e061c11581d3093e160c036800f05f60d2216cc56d05b111861fd84608b5f0d8421286ce8b4b02944e743ff81d6026c17a84f90682249c1f380ef13f60e121e2c6970fc90d2e2ab84cc852f17f437c880d052d0b660e08740852f16bc2fe82970dd61c0437c823b0f821bbc12880af10410a5e1ff85ad0b5e1f3c2fd85f90bfa178c2d285bb063a1c042a684b30fa6106c16c86ff06960f1435382970e121f24381840f000d0ffe2d685af0f9e17ec2fc85fd0bc616ec18e87010a9a12cc3e9841b05721bfc1a582790f261b621a5c6f90d1e1bca061c123018501c61a5830c805700ac07980f7018e01c4401827287fb0ff41ff85b88d73157c11385808d3f1aec35c869f0d4a0b9c37644f786be13da3c3c501090a1e1a3b7c5cf01f1097e2ea825e8e13172c38447298baa1dba146c3bb05190a862f882a08ac3173c2b0468587c21a1227ec5d113b5074627e81d08e0b0f34394465d8b961972340c3db0ffd15062e7854088c70f8434043e788c60f9a320c4630c810d3e231834e88c3118c230445f88c6117a238c4710e0911d623a870488e711cc382446f88de1c120b3c1670e0905860b08704885310a43824427884e1c12212c4250e090f4e1e9870487b30f6438243e387c61c121a5c34b0e09116e22d870488af115c382445588aa1c1222cc4590e0910d621a8704886710cc3824437886e1c121efc3df0e0910c6218870487bb0f7438244d38bba0bb4269480f8b7e067420d41938e4a093c00881928eb70194310428b853a0a2a2d7c5fb0bf21df42d746958dce094411d869487eb0a741fa44df85a20f843ad44bf8316260a0a6c53303162602058c875126202c40a6435b88f2139437684df097e1f9410b835a901b05ec393420784f2036c20541f783ee081a312c24913a10d2619082c90c4a0d22405c55709ad1f0e28387c28d1f0a74353468585a216fc342868f032e067c179800706be02dc1c4459f8912001a26ec5bf05a2167c26e838a900b12142dc47ff85da03723f7c5b3096509d61f082748fd714dc4c741cd84560732384c55d09c60b9449a87088d53157403286a88fd309e4155462f84f2070431747dd81be018a3edc35f0bba16e2359c8090e4a1acc0c680a100951f6605288cc8e130b94274855d0b82031c4fe808e8837106c384462f8c5e1c22145c28b0e111f46448870885570aac38447cd936a1c221fcc3f90e11047608e87088b0b161438447718ee21c22159c2b30e111d063a087088f972824384421d843a1c222c4c5890e1115c62b8870883b30764384442f885e1c223e3c8310e111f163f487088f5f205438447ab8f561c222efc7af0e1106fe0df8708837706ec38441c383861c22176c2ed0e11131e26387088ad715ac38445698ad21c22246c48d0e1107060e087088baf175c38445dd8bba1c22281c5030e11141628287088adb177c38445018a021c2225bc4b70ad9135e26b870889a3134438444cf899e1c22269c4d30e11133626687088917122c3844485890a1c22179c4b705e5142625b850885e312dc178450b896e142a07ac15901e91efe05488fe8197032c45347bd810e0e62326c64d0acd1d2e12880b101461d2a3c8c40d127a107c1d087e481f317c407c459d876a1672035c06b06051d960d084b2811b0d044be8163088a105c235808d02a224ec3b2858083f707ec2c1468f87c21a3a314c0b10c52005412b474b80960e92378c3c112e51b0e20988048d5b0f6c41e465f8a7625fc128463d86be0f5c1c3428984760a220f5c06503d501fe054807e828f0b441f081468c7317a4203860a8ac30a8c2b045418be21d2a28cc29d05091446292879a896b0b4421d899c87db16fc1c188cf00b20d8441b43179392233a146c5c509d20b9425a41e18d5a18320bec6890df102162a08707010a1c140be83c103c21c020bec639010a1c142a0817d0e020a3428c417d82460a3438385bf06d61c14032870b0df21e6411d85eb0e5a1dac0bd818902fa183404d8403082a101c1f682d10dfe197c381863d0cca022c0b4859905ca144418b463d85a216fc075808907ce1c7c31e89448cbf0dac032838f06be0e1c1eb86d90112194c38f865f0a22166231cc70b04221bba0f0c5bf07560f3c1da83cb0db21c0c37f80bd06be26fa042c08503c202ac385872d0df2084409641e1810a0fbc0f081890152095a1f7c17d047a093a0f0c0850e16118c10881e087db16fc1c585b306c2272435f4211830a1bc20f0c70b02461bbc14686f90ed617ac11d893d0112183429c842107da0a241088284811302741f740858e1618e423185410e0e071c09186d90f2205ec0c2818902fa1bbc14686f9047617ac30685250a7214a4396860f01361b0c380866508420f7c47e85bf070a1dec042808907d21e943f882d105ae12b40038289063a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c05d80bf0dce1c0400f86ff007e0f640208703001209e42f080e10ece008c00380bb0dce02fc380803f07b2104c1d5801f0dfe0bc402183a9087e2622021c3d90012026c37384130756270a01fc70304f2178407087670046001c00f86ff001202fc38080bb0dce00fc04d81070086161c0a081bd0382018c17881670fc20efc20989c28087038413c87d70f9616dc17887e0803f002400f801d007e038413c86ad07b6014c38380430a0e0a7c3b1808106261d4c198834f02c1014e13c803f0d5a002400f857107b6007403280e108f2014c3eb826d0b6e068c3f082e301f9014e01f82790b0e1d8c0a081a3037a077c03184d901060aec18640238e0601942f080e104f209243f38367081e068c0e0802300921ab41ed80e30ec21d8c06e85a101060b8c0bb850703be0c4c25484a280471c0c00480b70e0202d437382790fce07040d185e106ce092404d806501c21bfc17887e107520eac1ec843f0826138c110870b0fbe1c1c2dd82970b7211dc26181470ea9002613c85e101c21d9c004800704921f9c2078329037a07041ed82f1013100262f080e104f2002401f80ff020a0eac1ec83db07ae1bfc380802300be01840de87610ea608dc10d81d703ba05ec0cf84d90e0e0afc1f2825504fe090a011c0e104f200fc08283d70e020f6c37f83d90cc21b9c011804183b2162a011c27901c219843738041048a16dc01f810507ae1c0405783db07b203fc2f082f10752050c3d9806300ee014c011826c80a700fc13c826900f6057c0eb404181c209e401f810507ae1c0405783db07b203fc03285e106ba1f5c3b08763008201dc205802380a6067c01182b90ea9014e37c823b0e0e09540bd818f00461bbc02982dc813309e419483d901c20d9c06d809911a205141fd84610816047a029c319066a014c0fb4203861e12bc19c86bc83ff190c289848106d9039611980e48257171409541638be223b20afc19f0a1104ae271855d0d4e163426041018202001a047c4e500ca0b941dc808e8227141c26e41018b7e067c16d877881eb059c0b08062810b0d8c003406786220e9202ac48d0376134a014c3df08621ce200cc3e310c100062e483b5088a08e400c80eb00aa0dac01489ab132e000415282a300b61054203824f04a21e6c008850f0d56199c059808b0f7900a6014870a80b707fc33a846880ab00a4385805502021c0202ac9970b9211144d5811308221c0200cc5c9076a00041528445003226ac4cb805b00ce1b7406780f500aa0e640898359082a24ea033c01900521114095815f0201016e36c86370b920ed422280191356155c4cb8001071e033c02a856507320e7417a811305ca068c1a882e307ce100c03340198b920ed4014800105460a94222838f0dc6033c1d880f50aca0e641ce871500b6068c1a8858f05c61a0c476855700aa12f417a83e70032019c04d85ab074603ca033c3870ef6166c26b4057810a1b9a02ac445019e03d41ce844500ce0a8c152889300aa12e425e805682bf0ed424e884f028f0bdc233412b87621044371411380020a8c1528445076a172442f846903fe119c28786750676033c36687488203179400082a3054a11141da85c906a6104403383ad0e6e0ed424e81ff112501a61f086ce80530ed42e48069020200a400082a3054a0a74222812b068e11ac0ab86e480d304040898069088a00a40b186eb02f6136427c84ed0dfe1c1c1fc81470dde057c380416382f61b5427c84ed0db61b841fc85df0dae1b740afc18d0302097a034c1010052000415182a5088a0ed42e4806911da163c2f785ed072e057c0ff84f905d21a7435289eb065615fa0afc893123e0be40af40698b920ed42228001020200a415182a509f201a4449882d02c501a61da844500020a7408985730af201a411786e90406158a117c3b5088a15dc235815700d215cc2bc82030c5508060cf87c283ff17f4234411389f6044a0b9c4850959044e2e483b5020200a4304800105460a94222812b099208bc1a3825d0b02119c2c188c30732143c19583590c9e1adc089412b888a04ac4498729105a242c0b1c55b127622140afc9eb08ce105c33a412b888a02342fc411388ce11ac0ab8422820300a400082a3054a11141da85c9019e019c1cc839d01ea09942c7835905c6224c0d188ed0aae134426c8101006217ea080c445019e17241da839d05c600040338265034600a41cc858f11da155c26884d905460a9407a805b0d06224c1ac81b3022605b40b1893b06560cb444b82010d15034637585030e0d019e2cb825b0731015e02b826480ab11142c98055072d015e440810080ab163425d88ec8053000422283b50256138c12e80568033100c0b14001803211141da85c90e2e1dfc313878f01a603442c785ef0bda155c13083970346085c17184bd09a2221426c846700aa196c02d8729123e19543418327060a00a401980010365015622285c9076a1dfc2f786270bda1c5c069878f04c2085c2c78397097a2214233846b0346155c17184d109b203443dd805502be25740ab8067060a0c9c32786450fca160c35b86c508460afc16085450c9605b40b981fe80d3019c034846a8bfb01cc233405580aa11141da877f02be163c2f785ed072e221417484670d3a1a9419585828bf70d044c4893b064e0c122fcc675124d132622284c902bf) (ReplayFast.packedGroup 6 0x18842018348820b11e415f82c506ad00be1af802e82031fdc37c40d1878a0b32066c3590b320fc427e408387a61cea040c443122d01f6202837280d30864135402f87a606aa016c7850c1a012c2c8818d049d009e016806900fa00bc21d8617004e07e414789dd0df208ec39184870dfe10c41e584030b7e12cc25682b907021364404810b01020d043b782fd08ce1c34171843f073d020626c86ff04b21c0c17780010e1a0f2c0a0402f80fa01a437f802d052e09642df836b0c36008414782930df21b9c27c81430e4a0ae404d80a5070e1b641d5863d07be1734381834102f60bf418282e508361bac1d081c9005e0a64215407d80d21bfc01682970b7e12441b585b30b6e0d8c1b0807d0c3600840fc828f0526266437c86e7000e08ec23d825102d610f40cc80ad063a192c4348809034610ac1b681d1053101f61b18069005a10ec30b84d51212009a034c02d05a204142df82d102861c8c4ee8058805b0dac2a786190a8e15340b1831d0dce0d8401682d113ea057c03487b10e061b7c36c809b019e2332016c5bf0c32151c2a6831d06c201f431b85470a9a0c741b0836b0a9e058c37386ef0a4a0a5c2df838b0eba0b6c25284a10102020c14a86b10eee1f6c2eb802c81070f7c46286d8810316f43ae86ff04b202041e983df0e061b644dc89510dd6068c13d804c810316f43ae83ab06c20e2c15c84f9068208e4404884104a211ec0c0818d014a191c1828657006701b4019407d8e1e129c1c54027804e1b9a016c70d00021c0a013c9dd052e16f430d8723090e100c37f84e90dde12b426c84910472202439a8181031a034439280a106821abc32586b902a2055c328402182c61b9c2de86ef0c2e18540b48707004e1bfc01084f904721c9404d80a5014202b436c863d1082093c38186eb02f606041dc841b02ea191c17282b90cae01e2013c5bd05a2009c1f086d9014a1e544e7817b074e1baa013c2d113da1b3c38787ee80431b9c14a86f3048a019430985bd0dde1bfc27c802706be17842dc86fd004211dc17889850db202942d283d104a216443ca818d005a157435384c1042a0202016c6ef0f2a063437385a5052a1bcc386874d02aa020c43b40278dce1bfc27c82950c2a184c30b85bd0dde1c0c17783b903b21c343a687210bb60d0403e86d9014a05543ca87d9004e03dc3a18181019a00b4113894280fb1bfc1a0870d0bb613e41dc86ef00fa0b944de82b903be09e43e48207000e02fc08041df8dd6142c4e784ab111501f6377807d0dd60e8445f87a70d8e16042c182170a56159a0ecc4f900ca0ee42de86ef011a076401483df0cda001c24481df00fa15b40e186eb09ae0e840c288bf0e6a1e9c2ab81d30b0215f42c88623005e0cf42958621042a11320efc3b905ca1c2432e82790b2a1cd437541d980ca1b6405285a504a21e54375859502f6106c2ae843482830d040a041cf8be20fd2087c10f059105a63f586ee82c71bbc04387010dfe0a4437c843b0ff2058c25a87830e0d058e11d87350dd61b643c187950e0e05ec0894137847617c428c40ef845a1e7a076c19700ed03862ae8162810f021c380408b84561d7a043c6ef05221be404580e10db20f7c21d80bd070a1fc412589390e0616f4014823b02461e0c38387a50efa001c2a383b90e6a05ac2748251049e1bac3a680110f56157433280870b810386377808b00ca0a4437c823b0b7a0bd409183d10f821e0c375870709f2093c0bd8181031a0944044809b13be191c34d867f01de1c0c1778137026a03b4172841b0f9a185437980cf01c21e34386413584760c540f285f305120a0c09a8648826f1c1c15c834300b21ec407ec31f063903b617e8301067a03b447b839a81df0f4c3c0408b85221be411d85bd0876048c304808b0db20f343e087830dd61c1c1a084f904a2093c054809d02f60604323864b0d3a1ad407e838f06be1fd415c82fd060a0bac01680ef0d721abc235894307d6108c09e81370a7a07ec00f40fd813613e41a086d9079a16f417a870307ce0ffc1258387070a11142d482b90e1a03f417e82e50835022e11d85bd05ea048c07589390e060bbc04587330e0d022e1d987350dd601941a084f904a2093c0bd801103021994043808b02d21674172870d0bae106c07f811c839717c4145417787a2125c05588c882eb16fc3f787f482cf0d7c1e9838682bf0f742d7414b8a2e14520a3c4410e5105162bd820f0d15050e11c87f482830ae417e82e5043a1ebc2eb80ff0a0605d43e2411f8b46240a083c3410af6083c181806d039600cc32a865b01a61962082c5b313ba1afa07fc525094a12841a5857a81fb17dc29286150af6155c31886330296117a071c49911ba11e42b340e18472033c400828d0aca08540d940dd8bce17a43f240758afa01d42bd40db89fe073a023c297004101061a983e300be011c0208731021101d603a868a8133091c24d408380ca155c25b84c10412020604480d5047a256203ec2790ada140c0e0862504ce265403e407b849e259c265823d047e005418340558a0a015203bc4890bc500862dd88048037008400d40718916148a029c3fd080100e61f082d3127e00e2021c2ef09ad0106031879d02ce01c408382e3135100fe2db85a91085008e2ca858d0509007e1408591050d002638182790bc203843b380090046)) (q (ReplayFast.packedGroup 6 0x95c3dc807b014a015c04382a681630f7c05e8103070d007e157801f0e0202bc058870b02e7004c127813384761b9200fc2af09f603ac03281730386007c1d583d707c20fbc38186ff001604cc050808d0c8e0c8433f81ed0e4e202437c81b5054d07be29284ca836b096c0e6890f11be06d20f6c17b03160614383822f090a0be4141804711e2009c379413386d60314009c1850521002e009800b0165007e0b981c30b7a13ec1b582af013603ac00f83390e720e1c08f838502660ae4062896700161c1c05989ed0dfd007e0e1801f024b1c1c3f58292803f13ec0b983a103860abc04d8485052e07b420187230a8e1e1c37f83cb0d5e22ec0a881250ca208a4487855711be08641098523030a007c0f786f883db0a5c12585bd0e720e1c08f838502661df439385470df2186c01082a683871c2c3c8805682e70abc04d83df03861c2c108814d0e0e1e442df810306960d5c39c811f0fe219b43be825f000e09740b9828b098e07c20e1c3df055e026c27d80290b7a10c41c3811f070a0ae409981ed0e0e070c29b896083db0f7c12582850042070e12782a704761be2099c17b0316061438381330cda009c00386f3038607b428d437b817a18f2157c257030a094411d86f9055e0dce153870a855f1e4409640c1818202120e2c2af055a0712180c2e507760c021b3c5250a7605d4256435d85ee02ea1acc0b90182001a1abc2c50eb90d5614a8702869f0ab4196434b817a040c1c24349832a089e0cd800681770cc4113832e816b02ec05a80068247166c2d188430562018a083c5d5020d046e091811a868710dc373433b88521b9a05dc0bb0dcd030606086e6867310ec37340b5816a1b9a05cc0b90dcd046608c86e6822f045c37343378c3a18fa19ac61d0add0cce31d870c866318c4386432f8c6a1c32196c6330e190cae22d870c865315a438642af855e1c32158c2b10e190c9e22e870c864b15ac38643238c5a1c32156c2ad0e190c862eb870c863f180438643198bfe1c3218bc5d90e190c562ed870c8627180c386431187aa1cfa020c0f50081064e11c8192839f173c0e7430f8792208a051c0af014503362e880cc861b16a43d441658ba20592010c36b00410c2e2e8843482670d8c09942c18b8a1d12142c297058102ce27c80b2808b09e4022408b89e2022a0efc4f103bd01f60cc8284807b0d5403e4039807a00e2183c5e50c450ade30382b680e3181403840dd8b7e0372166c487059900a62de8028860b0f4437f427583fa09d2181c0090f9a0e3c17742f98b660dec35f42f788aa1c32174c30b07ee269412742e389021d12096c12d0dcd031612b80c5049d01c60f7807085c30c84192849e85bb116438642d58b622042043c0a50156021c37342d386c20f7c2128386859b091c14142c98bca23b2162c42d0dcd0b0647784e883cb16a42d985f103c900be2e4802e82db24f4044860f105e18443c5858d0bd202a429c824f02da130a0a1c2d50285059e04d80a50206059a15dc4570e790aa602b86ea82ef0ccc383416585ca2362097c35f07aa1cba06ec2d102be0372065c1650dcd02f605e86e6819314e420a861080db04bc21c4037819608e412987bf02ee125c0c180ff00da032401b80f280db0564036838c854b0b542b842758b7e0b4413a80b706c6240202ac5dd00a901de3e68503090a16243d6807682130f8c02489710081040e21986e6808b03d40848103008a1f72151c8f70b310a7e15c829587662792149c2a7042d0a463d186e682ff14dc0c3872b11be14bc0bf864d0369085e37c818b0e4d03fe10b857d04160834215407f8572225407f402d811201fc016428f810a24020b6c16d0e3d02ce1a083cb0609000e00180b2851b1b2421083231291088e2e188b280ab0154340800681630fdc17083b7127a02c43f241fb857215c2020c04100c505c611180f4827705c446b836c81bb06640fd404b8276114a016c02d12ae012c06e89468517123c0f685228483090447188ca820b0b1c082428785da1c0a142c25f095907e619a8337070500860fc8020810f07e404340e581ca1bba141c9990ddd0a0640786ee84d71f1c377426983f21dca133c4f30ddd07c60f886ee834b0694377413382661bba132c3f90ddd045608a86ee80df01bc377425f93921bba01dc03b0ddd097648486ee84b707e445f405180a21bba119c2330ddd07be0f786ee83db07b4377425583f21552124c54b0ddd091e2a486ee83eb07e40fa42438aa21bba117c54f0ddd081610286ee8337066c3774195832a1bba0d0c1a10ddd03762a1804b01b9089e11184b683e3123c434409d8472093c4a58251030202744ef85310059028e0518670836f123c0db81f102f108761eb835f0e7227c40034217842e0864215421b827a1d5a107c5dd0d020bb428280550d46001a103c6f300121baa0fec5bf0b66154c26f41fb862e1bba0fbc9f708d5079615486230346202a0b4c88503fa05a20efc22b1219063e29b818f10e107661ee86ce83a31784041407786be0d8c04282ef132a01da0e4c30312be0bf20ccc1990ddd06ae2468006833b174c4a94175833a1bba0b4c8850af501ce23f851c80d701cc0354163880e15d431c40e9882a234a048c49107a60d7c43388ad0b361784074843f02ce13dc369832f012211c20a1c7650ddd05062f2860b0af6) (ReplayFast.packedGroup 6 0x8ec01286ff07c2012409f8987028e018c1338039000d009637982790e0e11e41da81c702ee0bd41a080cd052a0b94321892d057a14240d1802506b6076c312816b044d006e23c83b5038e05dc27682390e360a9c37c872708f606440c183710d1a027c24c801b12f60cfc20b8583117608c200dc479019a0c2c2ac89ac800b0e3c36c81c702ee1c042de84ed0f9e0c8415386f9000a1bcc01582790382041431286ff068200ec2178557065216042bd8723044a149430d83230fd223c400d85a68077070419085b5091a001c06f81490076018a002c23b076a13b4404847b0322060c1b880050d8e1a0c04f80ff00e206cc2b2826101a60a6403a815701c61c444bd409f8a4e14d424988af11ee2702038c34101fe160c2bd81b3020e159c2b283930295015e36c80370116043c0e380330e0216f438384ed00821c0c103831706be0f5c11c805708f21c6c0ce81ad00e21be439387250322026c050863d07120dc439182b90d0e143424c81e70a6a22bc08680b280e30a9c08740578db21c0c1eb835f038e081c2de820f0dfe0f2c03886f90e4e1c9423d81910306026c329882907121a8432a82b900ad01c62de826b00e21c8c10e40378522043a019c7070082043c04580330782071c05580370522104c3ac87d90eaa201c04f88e3058e060c3d0403781560f04276803680670104383810f0116071c36c8033040e1d64148414781be03940cd88f08243238c2238796820b09e40e08625069218ba019c3c109da00cc1488413015e0dd41bc81050b5502ce2fa82888067071c1e086d904720dbc01986ff0522104c3ac80af06f207ec3814033878213b415f812104fe00f4059818306e220a44578655006501c61248070821f01040878706828b05142c1410f8e1621240b3408b8dd60104383810f030e13d411582cf0a6e15f4045817e821f0534149870680e30ca4038408b821e14dc27a83c101160b3c27787ed05c20c8423b85930dfe13d4297872b0116077c0d181a7068e155c0a3828709ad010e2d9835f008504160c181048233070c375410983f223ea080c32106320ca419640f581ea002413c810881bf0c5406f404182ca05c4385874d0f9e010414884e9054e098c17b86910232040436c411988620f7c0148118808305c4385870100821b640aec29102470a9c080404182e21c2c032870702ba071c14880af02f21bcc1038353075e264c1bb8403057e1bfc1f18049031201040b08970808309e4091805f0081062618a874d0f9e186c102826304920d74317417982e21c2c42c829082e305c4296870681bf06f406f41778b8e172410341718e0e059e299871d02dd0576375870702ba1e44385874d0f9e062c27a89750e0207bc27440998e9a1f3c16e809908e605c4197415d82ba05963f58706829b0534385415d829a04ca03dc31300f50536375814d0e0d046e29d86b281f70c5412282ad01f609bc06381a302c9046623981610235045604382508217172436040fb862a0ab413840df856209ba06dc37d05b623c44604055854a0152009c0130dd5026616e83170661020e16e8317010501ee18a834e80f30c7c18c831c80af0bac03c4031825a042a015c70f038e09641038279017e039c47881b90062007c01586ff04e60acc1dc8709062900c601880570dfd00c607381b9017e23c412c81c7040e0e3c05b82790e1e0bd4177807b006215b415581ab09ae05e410f8521066901ee07381b9017e23c413c870f01360c541378767055a0ac407d86f903b61364344870b0f9e01ec0c7870680f716f404c851b06fe01640fa405781ce1c3c07681770c5d00c612c81c7011e081a015c0df01f6099a00fc1b907c2012408a81d701be25c43b1826c802f0d7c1e9831705ba0c443694013803e1b64009870709ea062c00b802b0f721c02015c36b00f5005e0098707031613d400f86d9049e00c442883ef0b2a08fc30f80db0586082c4e340138232071c00f827d0db2005c01587870dfe00c40f680570df21fdc009813385221c2a009c01f0db2071c13e80130232005c01587870dfe00c403281ed00ae1be411d84ff07de16fc24284910bd61c9c396817b0312277c0b386bf0d421c0c15c82ff067a24f424182a280af12141418057014a04b202bc5bf090a03cc12b872504a2031c0bd86f3046e0acc35f856d000e021437d82b7118100ae0e3801f002e1244009827d0db21c0405584fb07de1ee442d891310ba21d402b8185046e1bcc37c8677078e236c2b6802b054e057443c870a8233071c00f852502661c1c00b827d0db206d437f803102321c0405587b910b6244c42e80f3030a08dc37986f9018e08bc2b682b304e609c4385879b038904660da852502661c1c00981ed045e097c38583610f361c7417b831f084a1e4437c8119080107b637f801f04d21b620dac1c7003e14940998707002e0fbc00986d905ea015c38083dd02be177c12f870f0b4a040c4f64057811202ac3dc885b0312165c3298377116e238200bc6d907560c141e483bd0a021c0438182ed002d004e009852500ae1c1c099c4f50316132a02bc013036a015c11781330e6906d6009801f0db2250438585a5045d004e00f86d9079e06d438380130e0202ac361801f0db206d438380130e0202ac34a805680271e1c37f87d500ae004c3ca41b589ea062c127823b0df2))) (q (q (ReplayFast.packedGroup 6 0x4c3a68071064205840218125003601b403b82b500ba1d1c195833106520c7421382bb08ea11cc1b4834d02960c24003809f021d01b6379806d03e501c60b0804300e20bea03bc74d06420584197810105ee0c72032c06500aa01dc00b86f304721c0442c81f30df20a7409b872d03c6150415083f3014501b642c80170e010156036870b002e1c0402a86f280db1c2c00b80510e01015611c874a8003005c380800100da1bc40098043002e1bcc38083c10642015403c86fe80ab060c00b86f304721c041e081f312260fdc314824f0df21b640bd818100aa043c32981350e060ae444d884e80db005c37982390e021c2c3a5841110c61dac0b7406384360a6c036892680370c84192801a8003018c379801300021c0c2ee80170e0204940a286f103961b92031c2df002f005c03f806280ef060c0094063806e005a00dc1bf027d005e03b801b0e1605f408c8313064200ec092814501be005c082809f010a09342dc4017824a133400b803b0322037c3e8806305dd01de385801b00ee046401d8125028a06640f0409787961bfa03bc321023200ec092814501be05d413580b9056e001a031c24d0fb5006e0968013002e06440c94017802e01fc00d403980e2018a00dc039002e006c009815f00ee0c4c082880d0df1006e0098039002e04940e0814500ee05d400d8095863e036a01cc017007201fe0b08077002500e601c89a30e1500e6385807f00ca005c01c86ff0026057c099817f0aae0cdc177852509f20f4c0a0403982ca048c06e808b01a6063c01c407f8db2025438c80170ada00ec38586ff128200b4154817500fd02560b285250f361c2a00bc037002d01e61a084f9101205ec03c407f868213e403c4017802e1c2a03cc145024a01fa031c0cd0639013637f8239022900de01386f2802f182400b89dd0de5005e04e812d006e09ec00981230642049401d814501be013405981bb00c60214003809705de005c03c80950b71025e0a28321024a04142664037813a04b413d801302460c84092814501be013405c81bb063e0d8401b842505ee025c003409d813a1bca016c94b005902764ee827b047204b404e87f3022d027604e86d8822f1b6408c8941024604940a280df009a02e40dd808500760c7c1628357000e0f9c08b8327080104b6379870b0026277401d8511025904160a28125007604b4059851f00c6095205cc03b01660414072407f825a01fc0594039810a010401d831d000e05744cb80b90071036e072831d01160382002c0db000906661b38004832f167c002405580aa00120cac2cd0009050e0a1800483270c0c002407f80fe001203bc0770009064613a8004825f04bc00240dd81ba00120c7c1a1000905d60ba8004831707f4002418984ba00120c3c22f0009060e1328004801300240e4417f850200120bcc283000901f603e800482ef0664002417183b200120b3c203000903b60768004808f011c00241658f0e0012068c00901a1009e013800482c30a5c002415f85b200120aec15f0009055e004836c8227044c002414d88de00120a5c201000905263428004828f00240c941458a06001209fc741000904ce3e68004825b106c0024125890a0012091c5df000904764f68004821f0474002410d87da0012084c25f0009041e4678004820b069400240f98cda001202cc059000901be037800481eb1dd400240e58efa0012071c6d10009038635f800481bf1eb400240d3848e0012066c547000902ce2588004813f065c0024091833e0012046c0090595022e121800480e31534002406385ae0012030c4ad0009017e257800480af12240024053890e0012021c5bb000901061688004807f141c002403b8b7e001201bc0050b7e0c7c17b842506c2014a004c491000b015c00480050e0e00dc12c803f0076010410b86f901c2081a01fc057006e096400480050b861c1c01f81650ada00ec02082170dd6081c0e08105071e0ed437f8585011900de37980370e16010437c80050b8608e40b2872701f21c9201fc165052200ee01b870a80730b141c540098012059409680050e0e1be401c85f10f6d00e60048165026500260048701007200ec0578725000a1c1c00486eb0e02170c0b286f3040e09e41d789630ea21bfc163804901ea08cc0de80e503ba05ec2828253003e21fa01dc70702ca12fc149870a80730014004870102ca1b6420e802f82461c2a00fc591047a08fc353821501a9002638380390012049438540098dd60014383800900ae25e400283dd02ca1c2c218802908c6001c0ca80410df200bc13c801e805f001c37987250d52026c0d5811f039d002602b870700721c4c1ef81650e1616f421882a70df200bc002870b086205941ef8063054e16f437f8707001200ac26d8045070e1fc42b681c100be018401f84e9126e010a017c0050e0e088c11d85f10dfe170c379803b053a00bc3c6854105de1c0c454839103ca0ee422583950b3221bc1a2849505f9018e2de816504c60d840844057806e1c2c36c816502b901060b282a6807700142f887070d5202443fd86f505ca1bda01cc979000900de00285e50f1100ce0a9815908ca0512012c1ff01ad006e190848b0652133a002c7070fd6043c0028123006d00160198701021e022c02087070db200dc02b838f000a0bcc00d86f3062a00ac13c82a70df2) (ReplayFast.packedGroup 6 0x81c022827907720b940de80b3061a0c54158838707120b54002400f8002004c2e2823902361c940a380ad014206b4012400b801a0004009800300760b4c1ef801d0dd617141b580910162040c1a587030b6e0d8c07c80e5000e0ee4172816b013e06dc02286f30e4a202400885608007000c005800f0002004c11584eb030a273c39a87c106ca07340e980ad014208f434381a9105207a432a804f024e04a43578034801f0034000800b0006071c01d81c3030e005c04b850b0dfe015c1a080e709ce003c20186af1176054423e400f801a000401d863d001e0a7c3814017801a061c01d80410316050c03780e7051d002e0068013017a000c1b581c305220ce40c2801f018a1bfc0058256801f00ec02a80168007003400085c5003a138c1e5802300fe1bac00186f3040e003c13c817b01f61e62001c003004e1c2a011c0010dd6000c385801d0796138c2e28175004e003e0068001003a0d04001870b0dd60dac379820700560b944968295105a1bb415c800f01a21ec402c80fc803f00341f0811c801318dc01586f2800718240e1800307960072001c00d0002138c01d8003027220e449e80c91296100c1bd836b003a1c0c322869300020d0403b40038c120074045801d06d6000400680130682138c49e80c912961aac32286670cfa1a4c00482e5040e1c940a3800b0005007600680010dd6052437f401381d6003600980230db2007c052800d0cbe1c2c0b0874d00e200740218701061e100c30d8725019a005600a86f2803b007c3a6807102c2008401b80cd002b0c54061831c801b004c36c800d0e02218c017400d8026008c00f80150e161e440064015807605843a6818709c1003600086d90026029401184e30e4a094411e823f105e095c49e840d083e100c0ab86ab003a003400a866f060a1bfc07b80f30602053c06c4013809a008c36c801f00261c04016806700b900b636c801f0046004c01887008027000427185c506d6040c00982f1060a1bfc041870305ca1bb4146802d006620e4385402d8002138c2e2829102da1c2a011c00109c6171436c801f079e008c380802d02aa029c1e1871108261abc45580f10d3e012c4eb402d80461c0436c8053005a017605586950e15014e01187010db202ac14882210e15008e00f86d90046014c00083cf09c604e4385816102aa1c442e280a50fee1c943ec808904a2095c37c86f3018e08dc2ca823d031a0c541568277034613042ab855906661c7c21f840913ad014e4a0802e8047008c026c2a905221bac03686d880471b64011802d0e160ce400986ff0067021c34a40238002013437f834105221c2c3208175038e1b641e784e30b8a007c02e831500a6017c21f892708ce00cc0a98159080e105429486ab0e92022433982090abe044425b858100f608344b780230df1014e18a831901a600040ca805311e2038407182b906be0d5202fc001003e02ec2d6809480bb071c36c86f3010205ba026c1750082004c01f805f058a0422010c161004213a200fc6d9009a0174000855d014a094439285950582273c12b818d003d017602686d90fee1be402e870110c60dca02ec6d9009a1fdc37c837300021b6402680a50aba250429f8403013a094400e859506161bfa026c04d00ba1b644d1870b0dd601b60c28794809b017436c89a30e16013438080ab0d29013602e86d913461c2c19c81c70112013412c80130dfe021c12b818d00d3094400084e30aba172c2c88595047a1a9c160806901a9004e0768012809b1bcc036804c80bb017438086d9006302ac018405d85220aa400086d905221c2c0e3805d008e0bc418286ff0002172c2ae84e30bca1d6c21f86a706d601e412c81d10e061ed4172830b0dda131414684811256085405481b080f3000437980cf01821c0a02ec6d900020a44385855d05921c0c1af85e509c61d6c224843f038e017437985e101460bc437f83a90682031c2c0870500f21a2a051c0ed06b204ba02ec0010bca0f3c07485cb0aba138c3ad844902c6017429486ab0cfa028a067c3d306be00ec37982391289030e000831b06b9030606785c080cb019449240b38002023c04e40a98cfe14e435240a3800217140a381ad05c5027600085e50aba171418388ad081a24f420f813d089d024601d810306f5022e00083cb0b8a0d04271870b0832032449e894b103a22ec236858d02a21d244b78932806700041a084e3124e00cc2334081800208e42f5872d0e4e217438e80c9127a252c0448947015219e409d81ad021607aa03fc0010b96157404083410e9e160435c853d0a5608b44908749111a04c449340798002082c106812a80af015c0bb806080ef0b9400440758002172c2ae808109c608ec45a822300e605a4127406d81da0ce4009c3590025017607f8074803b0f740208171023a16cc1b1809b0186007407082510a4a25fa02ac177020d011e01d804107ba040c06e838501820e0a00bc03b071616cc1b0808502f20654045831c802703b4020803b02260e2c04880848003000402e801700aa00042b686d90e020f24055806d0fee1be4122804706a20ddc15c80130f7205ec087406d8db2005c38080ab0d2a0152032c45110750156000805500bb004c0c980490299015600b87010e16218c00b87010e161b6405580670061006e17b833b08e50006000805500ca)) (q (ReplayFast.packedGroup 4 0xb94357806b02b5005e006800300260ae437f808d007e01240b381d5045a056a008c00d0006004c00083c107ee18a400886f1038e138c2e282070472202417481810d7620a432386530d261a7433480d7035e005c37f834103e61be4031865103ee08b4049806a802f0034000801300061aec0e382070782138c2e282f505ce1bb444d81f30df20904328805b01de114c29e808d0079004600186f103e601d437c4009800e00240068003052202bc0c381610086071c008874d0c36100c43e8859040d0046001800d052202bc0e3800b075e003e39282068017000c05783f70c5221640344009800e000c3788290800f1c2c00380670005001e385805100050016172806480071c04006800100060f7c01d8005038e001c04d80bf016e039c3878197001210c408680410a1601844e781868013003400380bd000a1e443854007801a000400281c700060f7c01d82d3000e10c400f80f9070e1dec28580850072008403e4007801a0004001803b05a600140e3870b0f22084405880470b660d8c28581890171001600686eb000a001c0158036800f003400183df086200a407c8007013e043401d82d3023e03940db8045006d001600686eb00120034000800b000600ec16983df0e16007437585c5127a107c20687e50cd619ec1b2800f0de6) (ReplayFast.packedGroup 3 0x3000e00043758173015e273c00186eb02e602bc11a400180060044004800702c2010c0e38001000a0ebc4c9800b08061d3430d8071019a216400a40058006003405781c7001d000600680030002058402181c70b8a0d0c0658017075e004c3a680710c3607cc06686f9063a08ec1f4801b05d20f8c35d80050dfd004e000800d038e005c06580130de609e404786ff007e012400c80f50169005e00683430e06081c1ec8013062e0262009c0010d521b92008c009000e000c000801307820fdc31486f109c61714008838f05e607cc37c823b00e60ba4127867702f6060441486530d26226c3f18121002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477455 : (runProg 6 (evenMask 217) (s2477455,get4 s2477455 0) p2477455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  intro h26 h28 h32 h56 h58 h60 h64 h94 h96 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477455 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1101 u30 30) u150 150),Z2325,(R u121 Z3143 121)⟩,⟨(R u71 Z368 71),(R (R Z1468 u30 30) u157 157),(R u57 Z2503 57),Z3501⟩,⟨Z594,(R Z1842 u164 164),Z2676,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u26 Z869 26),Z2154,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u26 Z869 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1172 71),Z2351,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u26 Z446 26),Z1569,Z2573,Z3651⟩,⟨(R Z651 u69 69),(R u37 Z1906 37),(R u101 Z2742 101),(R Z651 u69 69)⟩,⟨Z909,Z2218,(R u121 Z2933 121),Z909⟩⟩,⟨⟨Z182,(R u57 Z1248 57),Z2383,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨Z484,Z1727,(R Z2616 u179 179),Z3769⟩,⟨(R u71 Z739 71),(R u56 Z2028 56),Z2771,(R u71 Z739 71)⟩,⟨Z952,(R u60 Z2235 60),Z2999,Z952⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1363 u28 28) u155 155),(R Z2432 u103 103),Z3386⟩,⟨Z529,(R Z1761 u97 97),Z2651,Z3954⟩,⟨Z791,(R u121 Z2096 121),(R u56 Z2815 56),Z791⟩,⟨Z1023,Z2264,(R u121 Z3041 121),Z1023⟩⟩⟩,⟨⟨⟨Z35,Z1129,Z2333,Z3158⟩,⟨(R u1 Z392 1),(R (R Z1472 u30 30) u157 157),(R u121 Z2523 121),Z3524⟩,⟨Z598,Z1855,(R (R Z2694 u120 120) u124 124),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u26 Z878 26),Z2167,(R u57 Z2921 57),(R u26 Z878 26)⟩⟩,⟨⟨Z157,(R u56 Z1189 56),Z2359,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u26 Z454 26),Z1590,Z2587,Z3666⟩,⟨Z670,(R u37 Z1911 37),(R u56 Z2755 56),Z670⟩,⟨Z924,Z2222,(R u121 Z2937 121),Z924⟩⟩,⟨⟨Z187,(R u121 Z1277 121),Z2392,Z3321⟩,⟨Z496,(R Z1734 u33 33),Z2636,Z3823⟩,⟨(R u71 Z748 71),(R Z2033 u39 39),Z2786,(R u71 Z748 71)⟩,⟨Z973,(R u60 Z2239 60),(R u60 (R u57 Z3003 57) 60),Z973⟩⟩,⟨⟨(R u7 Z338 7),Z1378,(R (R Z2458 u64 64) u176 176),Z3424⟩,⟨(R Z540 u67 67),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2655 60),Z3983⟩,⟨(R Z808 u96 96),(R u121 Z2109 121),Z2843,(R Z808 u96 96)⟩,⟨(R Z1049 u5 5),Z2276,(R u57 Z3111 57),(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1143 7),Z2341,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u65 Z415 65),(R u94 Z1536 94),Z2541,Z3613⟩,⟨(R Z621 u5 5),Z1868,(R u37 Z2706 37),Z4107⟩,⟨(R u26 Z884 26),Z2183,(R u57 Z2925 57),(R u26 Z884 26)⟩⟩,⟨⟨Z161,(R Z1203 u32 32),Z2367,Z3258⟩,⟨(R u26 Z460 26),Z1597,Z2591,Z3706⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),Z2762,(R u7 Z713 7)⟩,⟨(R Z938 u3 3),Z2227,(R u121 Z2941 121),(R Z938 u3 3)⟩⟩,⟨⟨Z287,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2406 u39 39),Z3325⟩,⟨Z509,Z1752,Z2643,Z3866⟩,⟨Z762,Z2064,Z2798,Z762⟩,⟨(R (R Z995 u28 28) u148 148),(R u60 Z2243 60),(R u57 Z3013 57),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z342 7),Z1390,Z2483,Z3445⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2660 56),Z4034⟩,⟨(R u1 Z821 1),Z2135,(R (R Z2857 u103 103) u120 120),(R u1 Z821 1)⟩,⟨Z1062,(R u37 Z2290 37),(R u57 Z3118 57),Z1062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1149 7),Z2345,(R u94 Z3204 94)⟩,⟨Z436,Z1564,(R (R Z2562 u58 58) u178 178),Z3639⟩,⟨Z635,(R u101 Z1892 101),(R u37 Z2716 37),Z635⟩,⟨Z897,(R Z2193 u171 171),(R (R (R u57 Z2929 57) u58 58) u185 185),Z897⟩⟩,⟨⟨Z178,(R u57 (R u26 Z1239 26) 57),Z2372,Z3262⟩,⟨Z473,Z1712,Z2600,Z3752⟩,⟨(R u7 Z722 7),Z2011,(R u56 Z2767 56),(R u7 Z722 7)⟩,⟨Z945,(R u60 Z2231 60),(R u121 Z2945 121),Z945⟩⟩,⟨⟨(R u7 Z314 7),Z1341,Z2414,Z3359⟩,⟨(R Z519 u3 3),Z1757,Z2647,(R (R Z3945 u32 32) u96 96)⟩,⟨Z776,(R u57 Z2076 57),(R u56 Z2807 56),Z776⟩,⟨Z1018,Z2256,(R u121 Z3037 121),Z1018⟩⟩,⟨⟨(R u71 Z364 71),Z1428,(R u57 Z2490 57),Z3488⟩,⟨Z573,Z1824,(R u60 (R u56 Z2664 56) 60),(R (R Z4050 u32 32) u96 96)⟩,⟨Z859,(R (R Z2143 u58 58) u170 170),(R u56 Z2866 56),Z859⟩,⟨Z1076,(R u101 Z2311 101),(R u121 Z3136 121),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1102 u30 30) u150 150),Z2329,(R u121 Z3144 121)⟩,⟨(R u71 Z369 71),(R (R Z1469 u30 30) u157 157),(R Z2511 u33 33),Z3505⟩,⟨Z595,(R Z1843 u164 164),Z2677,(R (R Z4071 u32 32) u96 96)⟩,⟨(R u26 Z873 26),Z2164,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u26 Z873 26)⟩⟩,⟨⟨Z87,(R u71 Z1175 71),Z2354,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u26 Z450 26),Z1571,Z2577,Z3661⟩,⟨Z652,(R u37 Z1907 37),Z2748,Z652⟩,⟨Z917,Z2219,(R u121 Z2934 121),Z917⟩⟩,⟨⟨Z183,(R u57 Z1253 57),Z2385,Z3317⟩,⟨(R Z487 u90 90),Z1728,(R Z2618 u179 179),Z3774⟩,⟨(R u71 Z740 71),Z2029,Z2773,(R u71 Z740 71)⟩,⟨Z958,Z2236,(R u60 (R u57 Z3000 57) 60),Z958⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1364 u28 28) u155 155),Z2435,Z3388⟩,⟨Z531,Z1765,(R u60 (R u56 Z2652 56) 60),Z3958⟩,⟨Z795,(R u121 Z2100 121),Z2817,Z795⟩,⟨Z1028,Z2267,Z3105,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1135 7),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),Z1499,(R u121 Z2525 121),Z3545⟩,⟨Z599,Z1865,(R (R Z2698 u120 120) u124 124),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u26 Z879 26),Z2168,(R u57 Z2922 57),(R u26 Z879 26)⟩⟩,⟨⟨Z158,(R u56 Z1195 56),Z2361,Z3240⟩,⟨(R u26 Z456 26),Z1591,Z2588,Z3670⟩,⟨(R u94 Z690 94),(R u37 Z1913 37),(R u56 Z2757 56),(R u94 Z690 94)⟩,⟨Z926,Z2223,(R u121 Z2938 121),Z926⟩⟩,⟨⟨(R Z188 u67 67),(R u121 Z1279 121),Z2394,Z3322⟩,⟨Z499,(R Z1735 u33 33),Z2639,Z3824⟩,⟨(R u71 Z751 71),Z2055,Z2788,(R u71 Z751 71)⟩,⟨Z982,(R u60 Z2240 60),(R u57 Z3010 57),Z982⟩⟩,⟨⟨(R u7 Z339 7),Z1381,(R (R Z2460 u64 64) u176 176),Z3425⟩,⟨Z546,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2656 60),(R (R Z3984 u32 32) u96 96)⟩,⟨Z811,Z2117,Z2850,Z811⟩,⟨Z1054,(R u37 Z2278 37),(R u57 Z3112 57),Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1145 7),Z2342,(R u94 Z3188 94)⟩,⟨(R u65 Z422 65),(R u94 Z1546 94),Z2548,Z3632⟩,⟨Z626,Z1870,(R u37 Z2710 37),Z4108⟩,⟨Z887,Z2185,(R u57 Z2926 57),Z887⟩⟩,⟨⟨(R Z162 u3 3),Z1209,Z2368,Z3259⟩,⟨Z462,Z1598,Z2592,Z3743⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),(R u56 Z2764 56),(R u7 Z714 7)⟩,⟨(R Z940 u3 3),Z2228,(R u121 Z2942 121),(R Z940 u3 3)⟩⟩,⟨⟨Z289,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2408 u39 39),Z3327⟩,⟨Z512,Z1753,Z2644,Z3868⟩,⟨Z765,(R u57 Z2067 57),Z2799,Z765⟩,⟨(R (R Z996 u28 28) u148 148),Z2250,(R u57 Z3014 57),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z343 7),Z1391,Z2484,Z3449⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u60 Z2661 60),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u1 Z823 1),(R (R Z2138 u58 58) u170 170),(R u56 Z2860 56),(R u1 Z823 1)⟩,⟨Z1067,(R u37 Z2291 37),(R u57 Z3123 57),Z1067⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1163 71),Z2346,Z3205⟩,⟨Z440,Z1565,(R (R Z2563 u58 58) u178 178),Z3641⟩,⟨(R Z646 u69 69),(R u101 Z1901 101),(R u37 Z2719 37),(R Z646 u69 69)⟩,⟨Z902,(R Z2194 u171 171),(R u121 Z2930 121),Z902⟩⟩,⟨⟨Z179,(R u57 (R u26 Z1242 26) 57),Z2374,Z3263⟩,⟨Z477,Z1723,Z2606,Z3753⟩,⟨(R u7 Z723 7),Z2022,(R u56 Z2768 56),(R u7 Z723 7)⟩,⟨Z947,Z2232,(R u121 Z2977 121),Z947⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1353,Z2418,Z3382⟩,⟨Z522,Z1758,(R u56 Z2648 56),Z3948⟩,⟨(R Z779 u32 32),(R u57 Z2080 57),(R u56 Z2808 56),(R Z779 u32 32)⟩,⟨Z1020,Z2258,(R u121 Z3038 121),Z1020⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1443 u90 90) u96 96) u124 124),(R u57 Z2493 57),Z3491⟩,⟨Z574,Z1831,(R u60 (R u56 Z2665 56) 60),Z4059⟩,⟨Z864,Z2145,(R (R (R u56 Z2880 56) u64 64) u184 184),Z864⟩,⟨Z1077,(R u101 Z2317 101),(R u121 Z3137 121),Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u94 Z1120 94),Z2330,(R u121 Z3149 121)⟩,⟨Z387,(R (R Z1470 u30 30) u157 157),(R u121 Z2516 121),Z3506⟩,⟨Z596,(R Z1844 u164 164),Z2683,(R (R Z4072 u32 32) u96 96)⟩,⟨(R u26 Z875 26),Z2165,(R u57 Z2919 57),(R u26 Z875 26)⟩⟩,⟨⟨Z141,Z1182,Z2356,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u26 Z452 26),Z1572,Z2579,Z3663⟩,⟨Z653,(R u37 Z1908 37),Z2753,Z653⟩,⟨Z919,Z2220,(R u121 Z2935 121),Z919⟩⟩,⟨⟨Z184,(R u121 Z1274 121),Z2388,Z3318⟩,⟨(R Z491 u90 90),Z1729,(R Z2619 u179 179),Z3810⟩,⟨(R u71 Z745 71),(R u56 Z2030 56),Z2778,(R u71 Z745 71)⟩,⟨(R Z964 u67 67),(R u60 Z2237 60),(R u60 (R u57 Z3001 57) 60),(R Z964 u67 67)⟩⟩,⟨⟨Z334,(R (R Z1365 u28 28) u155 155),Z2450,Z3412⟩,⟨Z535,Z1773,(R u56 Z2653 56),Z3961⟩,⟨Z797,(R u121 Z2102 121),Z2824,Z797⟩,⟨Z1032,(R Z2270 u124 124),(R u57 Z3106 57),Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1137 7),Z2339,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z401 1),(R u94 Z1534 94),(R u121 Z2529 121),Z3547⟩,⟨Z605,Z1866,Z2700,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u26 Z881 26),Z2169,(R u57 Z2923 57),(R u26 Z881 26)⟩⟩,⟨⟨Z159,(R u56 Z1198 56),Z2362,Z3246⟩,⟨(R u26 Z457 26),Z1592,Z2589,Z3691⟩,⟨Z700,(R u37 Z1914 37),Z2758,Z700⟩,⟨Z932,Z2224,(R u121 Z2939 121),Z932⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1280 121),Z2395,Z3323⟩,⟨Z500,(R Z1737 u33 33),Z2641,Z3825⟩,⟨Z758,(R (R Z2060 u103 103) u120 120),Z2796,Z758⟩,⟨(R (R Z992 u28 28) u148 148),Z2241,(R u57 Z3011 57),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),Z1388,(R (R Z2461 u64 64) u176 176),Z3427⟩,⟨Z548,Z1799,(R u60 (R u56 Z2658 56) 60),Z4001⟩,⟨(R u1 Z814 1),Z2124,(R (R Z2855 u103 103) u120 120),(R u1 Z814 1)⟩,⟨Z1056,(R u37 Z2285 37),(R u57 Z3116 57),Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1146 7),Z2343,(R u94 Z3199 94)⟩,⟨(R u65 Z427 65),(R (R u94 (R Z1547 u90 90) 94) u96 96),Z2551,Z3633⟩,⟨Z631,(R u37 Z1885 37),(R u37 Z2712 37),Z4138⟩,⟨Z891,Z2188,(R u57 Z2927 57),Z891⟩⟩,⟨⟨(R Z163 u3 3),Z1220,Z2369,Z3260⟩,⟨Z467,(R Z1600 u96 96),Z2593,Z3745⟩,⟨(R u7 Z719 7),(R u101 Z1937 101),(R u56 Z2765 56),(R u7 Z719 7)⟩,⟨(R Z943 u3 3),(R u60 Z2229 60),(R u121 Z2943 121),(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2411,Z3351⟩,⟨(R Z514 u3 3),Z1754,Z2645,Z3940⟩,⟨Z771,(R u57 Z2070 57),(R Z2803 u120 120),Z771⟩,⟨Z1005,Z2251,(R u57 Z3015 57),Z1005⟩⟩,⟨⟨(R u7 Z344 7),Z1392,Z2485,Z3469⟩,⟨(R (R Z571 u28 28) u140 140),Z1818,(R u60 Z2662 60),Z4038⟩,⟨(R u65 Z849 65),(R (R Z2140 u58 58) u170 170),(R u56 Z2862 56),(R u65 Z849 65)⟩,⟨(R Z1073 u69 69),(R u101 Z2304 101),(R u57 Z3124 57),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1167 71),Z2348,Z3211⟩,⟨(R u26 Z443 26),Z1566,(R (R Z2565 u58 58) u178 178),Z3644⟩,⟨(R Z647 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2722 u181 181),(R Z647 u69 69)⟩,⟨Z903,(R Z2195 u171 171),(R u121 Z2931 121),Z903⟩⟩,⟨⟨Z180,(R u57 (R u26 Z1244 26) 57),Z2379,Z3293⟩,⟨Z479,Z1724,Z2613,Z3754⟩,⟨(R u7 Z725 7),(R u56 Z2023 56),(R u56 Z2769 56),(R u7 Z725 7)⟩,⟨Z948,(R u60 Z2233 60),(R u121 Z2978 121),Z948⟩⟩,⟨⟨(R u71 Z320 71),Z1358,Z2420,Z3384⟩,⟨Z523,(R Z1759 u97 97),(R u60 Z2649 60),Z3951⟩,⟨(R Z782 u32 32),(R Z2086 u33 33),(R u56 Z2811 56),(R Z782 u32 32)⟩,⟨Z1021,Z2260,(R u121 Z3039 121),Z1021⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1446 u90 90) u96 96) u124 124),(R u57 Z2497 57),Z3496⟩,⟨Z579,(R Z1839 u164 164),(R u56 Z2666 56),Z4060⟩,⟨(R u26 Z866 26),Z2148,(R (R (R u56 Z2881 56) u64 64) u184 184),(R u26 Z866 26)⟩,⟨Z1089,(R u101 Z2320 101),(R u121 Z3138 121),Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1125,Z2332,(R u121 Z3150 121)⟩,⟨(R u1 Z389 1),(R (R Z1471 u30 30) u157 157),(R u121 Z2519 121),Z3521⟩,⟨Z597,Z1848,Z2689,(R (R Z4073 u32 32) u96 96)⟩,⟨Z877,Z2166,(R u57 Z2920 57),Z877⟩⟩,⟨⟨Z156,(R u56 Z1186 56),Z2358,(R (R Z3235 u64 64) u191 191)⟩,⟨Z453,(R Z1574 u32 32),Z2586,Z3665⟩,⟨Z663,(R u37 Z1910 37),(R u56 Z2754 56),Z663⟩,⟨Z922,Z2221,(R u121 Z2936 121),Z922⟩⟩,⟨⟨Z185,(R u121 Z1276 121),Z2389,Z3319⟩,⟨Z493,Z1732,Z2627,Z3821⟩,⟨(R u71 Z746 71),(R u56 Z2031 56),Z2784,(R u71 Z746 71)⟩,⟨Z970,Z2238,(R u60 (R u57 Z3002 57) 60),Z970⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1366 u28 28) u155 155),(R (R Z2456 u64 64) u176 176),Z3420⟩,⟨Z538,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2654 56),(R (R Z3965 u32 32) u96 96)⟩,⟨Z802,(R u121 Z2106 121),(R Z2832 u39 39),Z802⟩,⟨(R Z1046 u5 5),(R Z2274 u124 124),(R u57 Z3110 57),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1139 7),Z2340,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z402 1),(R u94 Z1535 94),(R u121 Z2532 121),Z3609⟩,⟨Z609,Z1867,(R u37 Z2703 37),Z4106⟩,⟨(R u26 Z882 26),Z2170,(R u57 Z2924 57),(R u26 Z882 26)⟩⟩,⟨⟨Z160,(R u56 Z1201 56),Z2366,Z3253⟩,⟨(R u26 Z459 26),Z1594,Z2590,Z3701⟩,⟨(R u7 Z710 7),(R u101 Z1932 101),Z2760,(R u7 Z710 7)⟩,⟨Z935,(R u60 Z2226 60),(R u121 Z2940 121),Z935⟩⟩,⟨⟨Z261,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2404 u39 39),Z3324⟩,⟨Z503,Z1749,Z2642,Z3854⟩,⟨Z759,(R (R Z2061 u103 103) u120 120),Z2797,Z759⟩,⟨(R (R Z994 u28 28) u148 148),(R u60 Z2242 60),(R u57 Z3012 57),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z341 7),Z1389,Z2482,Z3430⟩,⟨Z557,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2659 56),(R (R Z4002 u32 32) u96 96)⟩,⟨(R u1 Z817 1),Z2126,(R (R Z2856 u103 103) u120 120),(R u1 Z817 1)⟩,⟨Z1058,(R u37 Z2287 37),(R u57 Z3117 57),Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1148 7),Z2344,(R u94 Z3200 94)⟩,⟨(R u65 Z430 65),Z1553,Z2560,Z3635⟩,⟨Z632,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2714 37),Z4140⟩,⟨Z894,(R Z2191 u171 171),(R u57 Z2928 57),Z894⟩⟩,⟨⟨(R Z164 u3 3),Z1235,Z2371,Z3261⟩,⟨Z470,(R Z1603 u96 96),Z2594,Z3746⟩,⟨(R u7 Z720 7),(R u101 Z1939 101),(R u56 Z2766 56),(R u7 Z720 7)⟩,⟨Z944,Z2230,(R u121 Z2944 121),Z944⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2412,Z3352⟩,⟨(R Z515 u3 3),Z1755,Z2646,Z3941⟩,⟨Z773,(R u57 Z2074 57),Z2806,Z773⟩,⟨Z1017,Z2253,(R u121 Z3036 121),Z1017⟩⟩,⟨⟨(R u71 Z362 71),Z1393,Z2488,Z3471⟩,⟨(R (R Z572 u28 28) u140 140),Z1819,Z2663,Z4042⟩,⟨(R u65 Z853 65),(R (R Z2141 u58 58) u170 170),(R u56 Z2865 56),(R u65 Z853 65)⟩,⟨(R Z1075 u69 69),(R u101 Z2310 101),(R u121 Z3132 121),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1169 71),Z2349,Z3226⟩,⟨Z444,Z1568,(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨(R Z649 u69 69),Z1905,(R u101 Z2729 101),(R Z649 u69 69)⟩,⟨Z906,Z2217,(R u121 Z2932 121),Z906⟩⟩,⟨⟨Z181,(R u57 (R u26 Z1245 26) 57),Z2382,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z481,Z1726,(R Z2615 u179 179),Z3756⟩,⟨(R u71 Z736 71),(R u56 Z2025 56),Z2770,(R u71 Z736 71)⟩,⟨Z950,Z2234,(R u121 Z2980 121),Z950⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1362 u28 28) u155 155),(R Z2430 u103 103),Z3385⟩,⟨Z525,(R Z1760 u97 97),Z2650,Z3952⟩,⟨Z785,(R u121 Z2093 121),(R u56 Z2813 56),Z785⟩,⟨Z1022,Z2262,(R u121 Z3040 121),Z1022⟩⟩,⟨⟨(R u71 Z367 71),Z1447,(R u57 Z2499 57),Z3500⟩,⟨Z593,(R Z1841 u164 164),(R u60 Z2667 60),(R (R Z4067 u32 32) u96 96)⟩,⟨Z868,Z2152,(R (R (R u56 Z2883 56) u64 64) u184 184),Z868⟩,⟨(R (R Z1097 u30 30) u150 150),(R u101 Z2322 101),(R u121 Z3142 121),(R (R Z1097 u30 30) u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477455 ok2477455)
