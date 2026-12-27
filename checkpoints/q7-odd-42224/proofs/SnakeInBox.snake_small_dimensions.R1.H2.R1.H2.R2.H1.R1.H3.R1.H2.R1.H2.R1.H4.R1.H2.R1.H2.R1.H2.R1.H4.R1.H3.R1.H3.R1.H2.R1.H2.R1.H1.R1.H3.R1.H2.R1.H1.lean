import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2456849 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362992726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4362592305) (lf 108203214782563847118798886) (lf 3473689)) (node (lf 963857191810515078) (lf 647239) (lf 132507057627309) (lf 3424613)) (node (lf 127005875298467) (lf 48934106603593) (lf 2007219) (lf 15301927012)) (node (lf 1499191) (lf 69825498701915) (lf 114852675792889672658419804) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 46734412161093) (lf 66527500755017) (lf 3522869)) (node (lf 4228128799) (lf 101553901283135817486237712) (lf 140203907735783) (lf 3441009)) (node (lf 15906250925) (lf 66526963769369) (lf 958565) (lf 1597464)) (node (lf 532505) (lf 9371954918371161129118) (lf 115457138711701987074490430) (lf 126456320278586))) (node (node (node (lf 1433735) (lf 136354475212896) (lf 1433735) (lf 1433735)) (lf 1035941177349128326) (lf 7449976939) (lf 3490121)) (node (lf 53328528793629) (lf 14698602707) (lf 111225898279995991999184944) (lf 3187075)) (node (lf 1450033) (lf 16846151899) (lf 7986798679) (lf 13087506460)) (node (lf 105565599924380) (lf 123710025113761) (lf 70927023611969) (lf 139650862661696))) (node (node (node (lf 10403111059) (lf 139654620758136) (lf 10403111059) (lf 10403111059)) (lf 1925315) (lf 62129722662957) (lf 3424599)) (node (lf 1008911880453062800) (lf 103367511432038939215151126) (lf 958547) (lf 196615)) (node (lf 12953460881) (lf 123709890978005) (lf 8389615723) (lf 116559775957036)) (node (lf 140200686117051) (lf 15369789603) (lf 3449251) (lf 17046683715)))) (node (node (node (node (lf 1597587) (lf 15435874383) (lf 1597587) (lf 1597587)) (lf 12953575601) (lf 131407277777063) (lf 3522845)) (node (lf 10330573015638421454856) (lf 1695943) (lf 9298226494919463764140) (lf 3359079)) (node (lf 1908903) (lf 53332287348761) (lf 1859763) (lf 16107233392)) (node (lf 105015642841255) (lf 69825364451415) (lf 14020088513050675347548) (lf 126456051843126))) (node (node (node (lf 9739988966106397196292) (lf 138552693194836) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 55530236715013) (lf 66528037642313) (lf 3350935)) (node (lf 6375596055) (lf 132506252353681) (lf 140203773485231) (lf 3539313)) (node (lf 4228259887) (lf 136904298930391) (lf 16712114389) (lf 14227767320)) (node (lf 11585104751532957909018) (lf 53332690018385) (lf 140204511707326) (lf 139650460008506))) (node (node (node (lf 1187857) (lf 131956697071716) (lf 1187857) (lf 1187857)) (lf 99135754527527676485877828) (lf 15906726115) (lf 3260747)) (node (lf 53330676293661) (lf 12544200349672429731908) (lf 132507192107241) (lf 3416479)) (node (lf 62125695672337) (lf 68725987057755) (lf 8658034793) (lf 117658213859356)) (node (lf 1564735) (lf 1013431976714764448) (lf 70926889525345) (lf 14362894422))) (node (node (lf 1736850) (lf 5436448837) (lf 68726792429613) (lf 3359067)) (node (lf 1417379) (lf 119311441748119) (lf 974931) (lf 12214919222)) (node (lf 1466419) (lf 123709890928845) (lf 8523833435) (lf 126455380754476)) (node (lf 140200686117039) (lf 8634112179769926238370) (lf 3514795) (lf 14227767368)))) (node (node (node (node (lf 73735) (lf 16643981391) (lf 73735) (lf 73735)) (lf 581699) (lf 1071984270166769830) (lf 3457325)) (node (lf 50031738724379) (lf 53331750395977) (lf 69826572574823) (lf 3506535)) (node (lf 32438613270563) (lf 53332287332425) (lf 8389599349) (lf 17046683655)) (node (lf 104465887019158) (lf 123710025195735) (lf 16980549853) (lf 139650191573046))) (node (node (node (lf 42334217805837) (lf 126458199326806) (lf 42334217805837) (lf 42334217805837)) (lf 116561924366530) (lf 136905372803303) (lf 3227973)) (node (lf 12819112095) (lf 5839167571) (lf 9372022478413690945710) (lf 3252619)) (node (lf 7449468967) (lf 136354476007636) (lf 1135043461982748884) (lf 15435874328)) (node (lf 12953542813) (lf 106390194929471084095537184) (lf 70927023841401) (lf 116561118134336))) (node (node (node (lf 10805715081) (lf 131956831289446) (lf 10805715081) (lf 10805715081)) (lf 12175328519692063703106) (lf 9224444023324234498218) (lf 3375445)) (node (lf 123705863954589) (lf 12544308438262711230532) (lf 1085498367919587536) (lf 3539325)) (node (lf 12953460911) (lf 53332555767885) (lf 136905574121688) (lf 136349911810076)) (node (lf 69823350956063) (lf 1859683) (lf 70926084087873) (lf 15435874371))) (node (node (lf 47830433718291) (lf 14027432133) (lf 132507057873069) (lf 3375457)) (node (lf 1368103) (lf 122609976533143) (lf 1007667) (lf 589831)) (node (lf 3959840803) (lf 123709890863261) (lf 17114833147) (lf 139649520484396)) (node (lf 140200551866543) (lf 13134604255219359170628) (lf 3227913) (lf 15435874376)))) (node (node (node (node (lf 1122439) (lf 17046683727) (lf 1122439) (lf 1122439)) (lf 1630403) (lf 66527500755045) (lf 3391797)) (node (lf 1279039888305635340) (lf 62128917192777) (lf 69826438291503) (lf 3211631)) (node (lf 59926672416811) (lf 48933972287513) (lf 8389566565) (lf 12214255640)) (node (lf 450585) (lf 140202833862815) (lf 115457138711704186634747998) (lf 116560715481146))) (node (node (node (lf 1187975) (lf 139652339056726) (lf 1187975) (lf 1187975)) (lf 98530627489893313900199942) (lf 16175145189) (lf 3375433)) (node (lf 12819095703) (lf 5839151123) (lf 62129856946225) (lf 3449251)) (node (lf 16040452267) (lf 14967087323) (lf 8121147447) (lf 17046683672)) (node (lf 12953428125) (lf 123710025212121) (lf 70927023808625) (lf 126456722931776))) (node (node (node (lf 7674638256168252833928) (lf 136355548954736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1925325) (lf 62129722712109) (lf 3490133)) (node (lf 123708011454621) (lf 14564368581) (lf 1085497268139327664) (lf 3441023)) (node (lf 16174686381) (lf 53332555702301) (lf 16712007896) (lf 102266124582956)) (node (lf 96111964126363120197550110) (lf 7181492323) (lf 3252619) (lf 16643981379))) (node (node (lf 100615985488019) (lf 15906480325) (lf 132507057823949) (lf 3514795)) (node (lf 15503515811) (lf 999917878962077846) (lf 111830139851395718072385586) (lf 14228185172)) (node (lf 12282388627) (lf 9298154428528259072156) (lf 17114816747) (lf 13087719478)) (node (lf 7084410014100092207262) (lf 15906709733) (lf 3326223) (lf 17046683720))))) (node (node (node (node (node (lf 1204359) (lf 15034081376) (lf 1204359) (lf 1204359)) (lf 4362592289) (lf 108202919607636519910162470) (lf 3490073)) (node (lf 2214797335) (lf 778319) (lf 139104127590605) (lf 3457381)) (node (lf 127005875364007) (lf 66526426882133) (lf 2056419) (lf 15435874311)) (node (lf 4228309031) (lf 69825498701911) (lf 14020102025499227619436) (lf 117659958689846))) (node (node (node (lf 40133315338245) (lf 126458065109076) (lf 40133315338245) (lf 40133315338245)) (lf 55530505183301) (lf 66528037642341) (lf 3359035)) (node (lf 6375612447) (lf 132506252353741) (lf 132507192058031) (lf 3457393)) (node (lf 1941677) (lf 66526426767385) (lf 958549) (lf 589848)) (node (lf 991297) (lf 9371950412022486253726) (lf 115457101795695841518534718) (lf 131953878499386))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 44535120453701) (lf 7449960491) (lf 3539273)) (node (lf 53328528793625) (lf 14430134419) (lf 111225344864161882050265136) (lf 3219847)) (node (lf 62125695688749) (lf 9224371956933029675162) (lf 7986798647) (lf 10469572636)) (node (lf 138551351525548) (lf 123709890961617) (lf 70926889590897) (lf 589891))) (node (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 1925339) (lf 68727060930637) (lf 3473751)) (node (lf 2886000675) (lf 103367511405016791359471638) (lf 958515) (lf 1105944)) (node (lf 16174817457) (lf 139103322218715) (lf 8389615707) (lf 117659287601196)) (node (lf 106115691372719) (lf 15772475619) (lf 3457285) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 15436734566) (lf 1597603) (lf 1597603)) (lf 12953575585) (lf 1071984270166999238) (lf 3440927)) (node (lf 1269787) (lf 1827023) (lf 1957999) (lf 3408231)) (node (lf 15637815463) (lf 66526426882121) (lf 1728691) (lf 16643981319)) (node (lf 105015642742935) (lf 69825364418591) (lf 14020102025498824900700) (lf 131953610063926))) (node (node (node (lf 9664798854) (lf 139652204838996) (lf 9664798854) (lf 9664798854)) (lf 55531042086981) (lf 132506789404901) (lf 3506497)) (node (lf 6375858207) (lf 1080987069898670284) (lf 140203773452463) (lf 3359091)) (node (lf 7449485359) (lf 136904298930389) (lf 16980549861) (lf 14362001432)) (node (lf 11585104749883086422042) (lf 70925010329633) (lf 140204511576254) (lf 13087801408))) (node (node (node (lf 5436088337) (lf 136354743648356) (lf 5436088337) (lf 5436088337)) (lf 99135164195684672269221896) (lf 16040943843) (lf 3342667)) (node (lf 53328528744465) (lf 12544308438262711230546) (lf 132507192107217) (lf 3441021)) (node (lf 62126769446929) (lf 53332555816989) (lf 8658034777) (lf 125354795368476)) (node (lf 69823350956091) (lf 1013431976714698912) (lf 70926889525313) (lf 15033983072))) (node (node (lf 14228357266) (lf 6241755205) (lf 59930162339885) (lf 3391835)) (node (lf 1876131) (lf 122610110881991) (lf 974899) (lf 12483354682)) (node (lf 450611) (lf 139103322218709) (lf 8523833403) (lf 131952938975276)) (node (lf 140200686117023) (lf 1876069) (lf 3522821) (lf 14362001480)))) (node (node (node (node (lf 188423) (lf 16644694136) (lf 188423) (lf 188423)) (lf 680003) (lf 1071983720075411622) (lf 3178801)) (node (lf 120407060603027) (lf 62127843418185) (lf 62129856897071) (lf 3539303)) (node (lf 58827831877675) (lf 66526963769429) (lf 8121131109) (lf 17046757502)) (node (lf 100617260679318) (lf 140202833862875) (lf 1139548161054703836) (lf 105565599039546))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 125358017388738) (lf 16175145191) (lf 3211591)) (node (lf 14966595743) (lf 6107603027) (lf 1974385) (lf 3375481)) (node (lf 7449600047) (lf 1794139) (lf 8523817079) (lf 16107044888)) (node (lf 16980123835) (lf 106390194929471084095471648) (lf 70927023841393) (lf 117660629778496))) (node (node (node (lf 14026940553) (lf 136354877866086) (lf 14026940553) (lf 14026940553)) (lf 1695949) (lf 1941613) (lf 3391829)) (node (lf 123708011454623) (lf 121510599237843) (lf 1085498367919587504) (lf 3359103)) (node (lf 16174686383) (lf 68725987057749) (lf 16712106216) (lf 138548935098396)) (node (lf 69823216705591) (lf 6913040483) (lf 3195139) (lf 15436636262))) (node (node (lf 47830836387863) (lf 14832771277) (lf 139104127639781) (lf 3408225)) (node (lf 56628540203047) (lf 999917878962176198) (lf 811091) (lf 1105992)) (node (lf 3959840787) (lf 139103053717709) (lf 16980599019) (lf 102266795671606)) (node (lf 140200551866527) (lf 13134604257418382426180) (lf 3162383) (lf 16107044936)))) (node (node (node (node (lf 1237127) (lf 17047347326) (lf 1237127) (lf 1237127)) (lf 1728707) (lf 57731273498697) (lf 3424565)) (node (lf 1279072873654468620) (lf 53331750363153) (lf 110620845065368920025317422) (lf 3342703)) (node (lf 59926403964941) (lf 66526426865689) (lf 8389566549) (lf 12482723864)) (node (lf 991287) (lf 140202699612375) (lf 115457138711704186634747966) (lf 117660227125306))) (node (node (node (lf 1302673) (lf 125359358771296) (lf 1302673) (lf 1302673)) (lf 98531217785703672605851654) (lf 16712016101) (lf 3408201)) (node (lf 14966579351) (lf 14430150867) (lf 70926084202577) (lf 3473785)) (node (lf 12819226791) (lf 14832853203) (lf 8523800679) (lf 100066027552796)) (node (lf 16980123821) (lf 123710025212113) (lf 70927023808609) (lf 131954281152576))) (node (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 1794255) (lf 59930565189677) (lf 3539285)) (node (lf 123708011454609) (lf 9003002018649834406084) (lf 974965) (lf 3473791)) (node (lf 106114751766673) (lf 68725987057693) (lf 136905574121688) (lf 105564659515436)) (node (lf 106115691405495) (lf 6913024035) (lf 3285391) (lf 16644595832))) (node (node (lf 118209782145171) (lf 15906611405) (lf 132507057823917) (lf 3539297)) (node (lf 12282355879) (lf 999917328870719638) (lf 2056437) (lf 14362402902)) (node (lf 12550824099) (lf 9298167940976408625308) (lf 17114816731) (lf 12214403126)) (node (lf 9371810785588751483038) (lf 9003074085041039229124) (lf 3490065) (lf 14227767375))))) (node (node (node (node (node (lf 1335431) (lf 15301640271) (lf 1335431) (lf 1335431)) (lf 4362477601) (lf 108203214755541699262988326) (lf 3522841)) (node (lf 1677910025) (lf 909391) (lf 139104127393965) (lf 3506533)) (node (lf 8486322024707295297670) (lf 48934106603545) (lf 2056403) (lf 15436144742)) (node (lf 3691307031) (lf 53332690001951) (lf 14020102025499227619420) (lf 123157516910646))) (node (node (node (lf 40133852209157) (lf 131955623329876) (lf 40133852209157) (lf 40133852209157)) (lf 55531042054213) (lf 62129454227529) (lf 3440955)) (node (lf 6375596059) (lf 123709085556881) (lf 140203907735727) (lf 3482023)) (node (lf 15906218125) (lf 123709622509781) (lf 16980582645) (lf 647192)) (node (lf 991257) (lf 1843297) (lf 140203773386943) (lf 136351925076026))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 40136939708425) (lf 109412288176133265261609002) (lf 3195211)) (node (lf 53328528777241) (lf 1744981) (lf 111225898279995991730552880) (lf 3375485)) (node (lf 62126769446959) (lf 1810525) (lf 7986667575) (lf 13892812828)) (node (lf 138551351525532) (lf 123709622460577) (lf 70926889590881) (lf 1597512))) (node (node (lf 14295474323) (lf 1053962173398220994) (lf 68727060930605) (lf 3490135)) (node (lf 10699552943005631823907) (lf 103367511432038939215052822) (lf 1007735) (lf 10470088732)) (node (lf 16174686353) (lf 123709890977949) (lf 8389615675) (lf 123156845821996)) (node (lf 106115691372703) (lf 15504007331) (lf 3482023) (lf 647240)))) (node (node (node (node (lf 106663500726406) (lf 16107044943) (lf 106663500726406) (lf 106663500726406)) (lf 106115624206496) (lf 1071984270166999206) (lf 3359011)) (node (lf 32437673631771) (lf 1958095) (lf 62129856929895) (lf 3424615)) (node (lf 127555161342088) (lf 48934106505241) (lf 1126034062429536434) (lf 16644104312)) (node (lf 855784546461073558) (lf 105784551419033653416149022) (lf 16980599021) (lf 136351656640566))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3522881)) (node (lf 86441664369572614550798358) (lf 1008921229322190992) (lf 8855513644349823500462) (lf 3506547)) (node (lf 7449468971) (lf 123159866687700) (lf 16980549845) (lf 15033171992)) (node (lf 9224227823600260169882) (lf 106390194929471084095537232) (lf 140203706269886) (lf 12885491776))) (node (node (node (lf 5436219409) (lf 138553766936676) (lf 5436219409) (lf 5436219409)) (lf 99135754527527676485877768) (lf 16846282987) (lf 3457357)) (node (lf 53330676293657) (lf 12544308436063486623812) (lf 132507192074417) (lf 3473789)) (node (lf 11215908654132681342992) (lf 68725718605909) (lf 113643749955258445950943320) (lf 126454307012636)) (node (lf 69823350956087) (lf 1013431976446263456) (lf 70926889394241) (lf 15301640259))) (node (node (lf 1736860) (lf 7315497029) (lf 132507057873125) (lf 3277151)) (node (lf 1876141) (lf 122610110881943) (lf 1007715) (lf 12886007872)) (node (lf 483379) (lf 123709890928797) (lf 8255266875) (lf 136350985551916)) (node (lf 105015911309487) (lf 107598678076773038304280644) (lf 3547567) (lf 15033172040)))) (node (node (node (node (lf 319495) (lf 16912449615) (lf 319495) (lf 319495)) (lf 811075) (lf 1908841) (lf 3211569)) (node (lf 837756402579759250) (lf 62128917192781) (lf 69826572574767) (lf 3359083)) (node (lf 837765199746654370) (lf 53332287332377) (lf 8121131093) (lf 10469212184)) (node (lf 104465886920854) (lf 140202833862871) (lf 2089087) (lf 12482838586))) (node (node (node (lf 112161730035853) (lf 136353804124246) (lf 112161730035853) (lf 112161730035853)) (lf 1630279) (lf 16712016103) (lf 3227975)) (node (lf 10671579287) (lf 5704933395) (lf 70926084202605) (lf 3408249)) (node (lf 12819243183) (lf 6376104027) (lf 8121147495) (lf 16643981336)) (node (lf 12550774941) (lf 106390194929471083827036192) (lf 70927023841377) (lf 123158187999296))) (node (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 1679555) (lf 62129722712165) (lf 3424597)) (node (lf 106113677893777) (lf 121510330785989) (lf 1085498367919390896) (lf 3383707)) (node (lf 132504104607919) (lf 53332555767837) (lf 16712106200) (lf 139648446742556)) (node (lf 69823216705583) (lf 7181475939) (lf 3219847) (lf 16107044931))) (node (node (lf 47832447000599) (lf 15906513101) (lf 139104127639725) (lf 3440993)) (node (lf 10846928735012479320070) (lf 999917878962176150) (lf 811059) (lf 1695879)) (node (lf 12550856883) (lf 8265136760400524181660) (lf 16980599003) (lf 105565330604086)) (node (lf 140200551833775) (lf 13134604257418583777348) (lf 3211535) (lf 16643981384)))) (node (node (node (node (lf 1368199) (lf 117661971955796) (lf 1368199) (lf 1368199)) (lf 1859779) (lf 66528037642343) (lf 3473717)) (node (lf 1810589) (lf 62127843385361) (lf 132507192090855) (lf 3375473)) (node (lf 1351139265060642828) (lf 66526963769417) (lf 1024117) (lf 12885426200)) (node (lf 4362526745) (lf 140202699579551) (lf 115457138711704186634616894) (lf 123157785346106))) (node (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 98531217821735768159698950) (lf 16712081641) (lf 3424585)) (node (lf 14966841503) (lf 14698586323) (lf 70926084186193) (lf 3506553)) (node (lf 16040452263) (lf 16846135515) (lf 8523800663) (lf 102265050841116)) (node (lf 16980123805) (lf 123710025212065) (lf 70927023743073) (lf 136352327729216))) (node (node (node (lf 10109185075051814371347) (lf 139654083887216) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 1925327) (lf 68727060930661) (lf 3359063)) (node (lf 1008894837821505680) (lf 1761367) (lf 1007733) (lf 3506559)) (node (lf 132504104607917) (lf 51132995575837) (lf 2056315) (lf 11543314476)) (node (lf 106115691405487) (lf 15504023779) (lf 3350935) (lf 16912449603))) (node (node (lf 118209782210711) (lf 14832738445) (lf 139104396091597) (lf 3375461)) (node (lf 15503581351) (lf 1777753) (lf 2007267) (lf 15033491552)) (node (lf 12550824083) (lf 1826911) (lf 17114816699) (lf 12214460470)) (node (lf 9371806279240076607646) (lf 1892455) (lf 3522835) (lf 14228774996))))) (node (node (node (node (node (lf 1335443) (lf 15302516836) (lf 1335443) (lf 1335443)) (lf 11806492703664705503264) (lf 108203214782563847118569510) (lf 3490077)) (node (lf 2214797321) (lf 1712335) (lf 8855504637150434525356) (lf 3539301)) (node (lf 1450151) (lf 53332287348809) (lf 2056371) (lf 16107044871)) (node (lf 30239992635415) (lf 69825498701855) (lf 14020102025499227553884) (lf 125356540198966))) (node (node (node (lf 40133852274697) (lf 136353669906516) (lf 40133852274697) (lf 40133852274697)) (lf 46734143692805) (lf 66527500738633) (lf 3211583)) (node (lf 4228112407) (lf 132505178579089) (lf 140203773485287) (lf 3506545)) (node (lf 3288719399) (lf 136903762043093) (lf 16712114405) (lf 1695768)) (node (lf 11585104751532957909034) (lf 53332690051105) (lf 140204511707358) (lf 138550948364346))) (node (node (node (lf 927837191354318982) (lf 126459138850916) (lf 927837191354318982) (lf 927837191354318982)) (lf 44535120453641) (lf 16040960235) (lf 3244363)) (node (lf 53328528777233) (lf 102762974726248130400632900) (lf 111225898279994892218925104) (lf 3391869)) (node (lf 62126769446957) (lf 53332555817045) (lf 2039929) (lf 116558702215196)) (node (lf 138550948757660) (lf 1013431976714764496) (lf 70926889590849) (lf 14228676692))) (node (node (lf 1278098) (lf 1679437) (lf 62129722466349) (lf 3539287)) (node (lf 1368227) (lf 122610110882003) (lf 974947) (lf 12214255623)) (node (lf 132504104607889) (lf 139103053766869) (lf 8523833451) (lf 125355869110316)) (node (lf 140200686117047) (lf 15772442787) (lf 3490053) (lf 1695816)))) (node (node (node (node (lf 1170973287317045253) (lf 16107823216) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 565315) (lf 1044962122311188646) (lf 3211559)) (node (lf 32437539397651) (lf 1712209) (lf 69826572574827) (lf 3457383)) (node (lf 32438747504683) (lf 66526426882073) (lf 2007157) (lf 16912539772)) (node (lf 104465887019174) (lf 105785658223678075989245982) (lf 16980549869) (lf 138550679928886))) (node (node (node (lf 24740957888517) (lf 125358687682646) (lf 24740957888517) (lf 24740957888517)) (lf 125908377247941) (lf 15638257893) (lf 3547567)) (node (lf 10805829783) (lf 1728595) (lf 9372026984762365821102) (lf 3539315)) (node (lf 4228243495) (lf 136354476007638) (lf 16443547861) (lf 15301640216)) (node (lf 12953542829) (lf 106389051217826615441096736) (lf 1148555359906676926) (lf 13893107776))) (node (node (node (lf 82209907429036952849055752) (lf 139653278580836) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 99135754527527676485861384) (lf 16040943787) (lf 3178833)) (node (lf 106113677910173) (lf 12544308438262509879364) (lf 132506789224625) (lf 3506557)) (node (lf 132503030849709) (lf 51133398294557) (lf 136905641238745) (lf 131951865233436)) (node (lf 69823350956079) (lf 1013430876934635680) (lf 70926621089889) (lf 15302418532))) (node (node (lf 1237015) (lf 100344827939109294114897932) (lf 139104396091627) (lf 3342687)) (node (lf 15302230178) (lf 119311441649815) (lf 1007699) (lf 1597575)) (node (lf 3959873587) (lf 139103322218701) (lf 8255135803) (lf 138550008840236)) (node (lf 140200551866551) (lf 13134604257418583777378) (lf 3383707) (lf 15301640264)))) (node (node (node (node (lf 581639) (lf 16913129596) (lf 581639) (lf 581639)) (lf 1614019) (lf 62129454243941) (lf 3375413)) (node (lf 1286173) (lf 53331750395921) (lf 69826438324327) (lf 3441003)) (node (lf 1417261) (lf 66526426865737) (lf 991349) (lf 11543085080)) (node (lf 532535) (lf 123710025162911) (lf 69826438225983) (lf 13893058618))) (node (node (node (lf 9961593105864873607174) (lf 138552827412566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 56630687899719) (lf 136905372803301) (lf 3342663)) (node (lf 12819095707) (lf 6107619411) (lf 62129856946257) (lf 3424633)) (node (lf 16040468655) (lf 104576584825608357357961242) (lf 8121147479) (lf 16912449560)) (node (lf 16980074653) (lf 106390194929469984315408416) (lf 70927023841345) (lf 125357211287616))) (node (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 1794253) (lf 68727060930667) (lf 3473749)) (node (lf 123705863938193) (lf 14832836821) (lf 1085498367650955440) (lf 3408255)) (node (lf 12953460909) (lf 68725987057741) (lf 136905574121688) (lf 100067101294636)) (node (lf 69823216705567) (lf 6778806307) (lf 3227907) (lf 16107724912))) (node (node (lf 84023517546408279781031942) (lf 14832738501) (lf 139104396091621) (lf 3490145)) (node (lf 12282290339) (lf 972895731106496662) (lf 679987) (lf 14227767303)) (node (lf 12282388643) (lf 9298167940976811344028) (lf 16980598971) (lf 12214362166)) (node (lf 140200551833759) (lf 15906676963) (lf 3244303) (lf 16912449608)))) (node (node (node (node (lf 1630343) (lf 123159530176596) (lf 1630343) (lf 1630343)) (lf 1613893) (lf 62129454243913) (lf 3506485)) (node (lf 2214846491) (lf 62128917192721) (lf 140203907735787) (lf 3408241)) (node (lf 1450157) (lf 53332287234073) (lf 7852564565) (lf 548888)) (node (lf 8120705079) (lf 8265145767599913156766) (lf 115457138711704186097745982) (lf 125356808634426))) (node (node (node (lf 1302663) (lf 131956428636256) (lf 1302663) (lf 1302663)) (lf 963883583311200390) (lf 1117024664621465828) (lf 3457353)) (node (lf 1318945) (lf 14295916691) (lf 111225898279995991999184976) (lf 3539321)) (node (lf 16040583343) (lf 14967070931) (lf 8523800631) (lf 105563585773596)) (node (lf 16979959965) (lf 123710025179297) (lf 70927023743041) (lf 138551351017536))) (node (node (node (lf 1237139) (lf 138555109113976) (lf 1237139) (lf 1237139)) (lf 1794243) (lf 62129722662989) (lf 3408215)) (node (lf 1008911880453079196) (lf 103367511432038939215151174) (lf 958563) (lf 3539327)) (node (lf 132503030833297) (lf 68725718556701) (lf 8523849851) (lf 13892943916)) (node (lf 106115691405471) (lf 15772459235) (lf 3416479) (lf 16913031292))) (node (node (lf 819742003734659206) (lf 663631) (lf 139104396091565) (lf 3391845)) (node (lf 15503646887) (lf 53332287348821) (lf 2007251) (lf 15301640199)) (node (lf 20670480434) (lf 53332690034775) (lf 2072701) (lf 13893025846)) (node (lf 1581121) (lf 108203214782563847118798918) (lf 3326231) (lf 14362001487))))))
set_option maxRecDepth 524288 in
private def p2456849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1404e837786f6095c1bb49a787ba266a251c6eb008d03f627e80fd094610324a1c4fd1285269615b837f05bd268e2af85b50b3919fe35b86b50d721b24365867f129d18c6358863081c3159407049a1912605fa4cfc1a50e39267603782e28be31ac42f846598cb219e4367858a9337128420542f985ee0be416083a09333221c3624997887a15624cac56513270d6c2c2464b8c9609424c8c2b112f925463648950931f0d9c1a1498d85360932058c193032204ec058498b8bda0fba4c4c2b10602261611282cd11ce0fb24bec51b06a60b2a4b7c0f1032525ae112896e92cf13dc16549558a36162448dc92f059523ce194855490ff13ec2ec4689887a10ec344885c90d3160c3f0c8b1098d1aae07b88ba8d1311744274683846e101230cc14d10d200da302c5ed07d917be06283b68bdb23cc34145e5863e25d22efc4fb0bab0cac2aa44418a3211742c140cd8ae213ec06689550aaa2182066c571019a211439c896712fa20aa098c5ed0c0903362b8895510c2259c415813101990b660d087c0826313ec16c8554819b15c43f1881b12ce20ac27d898512aa21844b5843b109e10d442b85730aee1ea448d816d087a21743fc8739019a21fc13387e10e2220642ae850505b60c9c41c82370a8214841e98299063e05fc30b86190c3a17bc2ef85e50d121aac31d86730d060ffc20284f9049a0fbc0988441056e009c25a8251076a19141c285d50beb17d401b498791be0fba4c2c41512d715c44aa896b10c1260e13884d8930308dc4bfc3d307fd03362b880cd0e7125ee0e4820c819b15c42b987e31036246c4b3882b10fe033442280bf12f625f61958959834a2182066c0c5019a25643aa497b8a0a13ec1e7827105b525e607f818e92ef1534436c86d127525d614c83b692e7239c166497180f6064a323c64704a125be1e983ec92cf15c42bb87a909f605b4291895510c21fe42a9843b109e089446f843510ae10ec42783d3082a0fc2465c3d30562150416688cb12ce19424b6c523059925ae27d855292d30d5448582ca92cf1b543554965844a10941fa496386aa256a4b0c3d308c20fba4afc3f109e60b324adc31112b5257611288d492b708941644959837a1f024abc46103761dc24aac57112a7069439c48e391c61ad2324c0f7031d176e12885db0c91180e33c860283fb10541fa415b807a056c0fe820c92a3146433f86c7129f0fbc276858291f7146447d494d8a4e10dc2a9494b841a0e640aa465d8daa1972228c42308ba15344378582822b15c41ee84a708e610342d4845101f203f40f080ed0229252624f894788de13420a9c153008d251623683df07f5250e07f840e82cf128407f840c82ab059c0aa80469283160449fc4ef059524f624883830b3d24ee289887892730a7c26349378abe160a070c16d02fe224c2c140df81be00ec070493585620b822d0c4f70599167e2d084e50b3d24ce2b581a6926304f409b810c925f1b2c496c6b90ca924ae06c820c9253124425f492791b6131a303c64504a117a62f4860683e705b40bf41f183e207cc023492582da242a491c8a102fd077e1ca85aa83bb07740ef49218706167248fc1ef032124760e48206923715cc2ba8264923322ac3624917837a217a48ac1e903d6011a489c3d307e1039e073810c922317241a983b691832304344490f83b60642486c5230a3a20a2485c89d02fd24262918826920f07dc0c8427984f209dc2c949058ae2164a481c5270aad24062908523104123fe00380ee91fb177c35a854c835b15f40d648fb8abe11a42c148f99112101247bc5650b0923d644483f091e71a9436648f181ee05dc0c948ef87a610641f848ed87e2237e46f868291d7079c2d441df83be011a2adc5250ab523a616588e78d061a9432b48e581f6078c0ca40b18162011a471c5df0c3205fa470c15101f6043246fc17f0bca1872304c5ed0c111846352861090db21b433f48dd82a2011a46dc69f11b31b2433f48d7821a039c07748d585620b32469c35f0b1123461db88b5916a194a467c71701da1cba466c7ef01da1d723e3c7c70019232e158851f09f1232637c87fd008d1a0635c8680918f058c26b48c58b3222ac33848c3864e1552460c6d50d3922fe01b82510bea1b0c32248bd817616aa45dc18f032602e4040462b8c5619de33c867691730ec445bc6c7116b1b2433948b385760bda458c88f0d3d22be455869c915b06743bd468d8d721a32455c6d50da522a635c86b6914f1a2420048a587ba10bc20648a38db2198635c8660861f0c3c3f548a18bda188244fc2bb05e52276448861e9137149c2a946378d5613e22fcc6370bbb00dc2ee85f891330d6c1d8489781a6036c023489583421c8a449c5e10d9522462f48658911f1b24363488d8a521552445c2a90795222633e88878daa1a22442c05309b1220e00080370ba61b0c2fa45d9887a154a2ebc0010bb2175a440c6a50d0518b62f6862c90ff0d9c1b9826490fb066c3bd41c183ce07bc0e0487b8d92194a43cc3d307dd21de00082510bae1ac4323461b86d6164a2f0c5e10c3521d62b2858290e70aa40b284d690e3177c33f83ee90df1b1c436c6c90d6921ae364861890d317cc360861290cf15e42bd826490cb10cc07f810c85a31e543cf8799044a0b1a130c26100190b2616484e105a103ce07984930801) (ReplayFast.packedGroup 6 0xfc24f7c68707e127b643d895a93d7111c25649e9831e064c05c89e580be02024c7c77f00160024347498991b61302490c07d07420bca451c31506aa0b2a441c56b0f911f8e2b587c68fbf102c207813d095d1f6e2cc87d791460b7a09bc13709591aa649186a88fa708941f847cf868e0d4432547cb85360a4439047c98a7a24823e3c53b0922166a3e2c3d308091eae112895e8ef314ac425474183761db2390c381070e22fa072c11107b6039237ec0090c991bbe00580090cf11b9623089648c0317f430046d5852a22fa364c4310aa51b0e455859a8d83002c00486968ccb002c00486648b43002c2d046b98016002434a46b1821e220a2fcc2810bf208f2357c147098d0c8e22384ae809f00b414d804e861f0aa426c425f84be0c3c391425f86160c8c39541ad8a5e0f7c286417d82ea07bc0d6417b82fa05ec12f45a180121aba228c5c308a1045621781148a8b15142d0400d8e120032352c6fd0d491a8e38786a28d2f1b8c34b46958e1a1a52347c6e90d1d19e637686788d5f1be43e3466b8df619aa334c7050cd1199637286648c9b1c0432646358e2618d2314c6f30c511ab62ba898e84cb1bd41324219803e086211fc289047d09061448240847b0a0411e423b850208ea11cc281047108f6108823c8477084411d4239842208e2132c6ef04c9002e005826480130024132400d8fae0032352c7cb00191a8e3ef800c8d2f1c8400646958fb60032347c779001919e63d5800c8cd71f2400646698fa60032332c741001919363e7800c8c6b1f8c00646298f8a003212fc25f0019086610c800c8437086c006425584aa003210bc2170019087610e800c8bff18a42ff462f8d6218d2303c6c30c0d00063618000806f1b0401b405d8c5e0172007c62f001d18f635c863c8be71b242f9404f8cf2013a2f3c6790bcd190633c86648c7f19e4320426f8d4a09ba2f1c6a50bc5183635286a28c171a9434745fd8d4a18fa2fbc6d50bed0cde36a833681cb1b5407244f98d5a13e22fdc6af09f1111634b84448bef1a5422243378cd20cda2f9c66b066d09be326826e81cb183407240ad8c1602b202ec5fd00b9013e2fd804e806f17cc01b45eb8bee00da007c5eb001d178e2f1800e8bcf179c0074243860e090a465c51f1195114628c845092bf147c4af46538a36194a128c28504a1191628f898883fb14840fe45a1860a1912271c4e30b41259628f8964927b16f449e40f38a8603ca4c7c2bd131d24ee28e88f691df106449d449b8a2623ba07ac01501e90a8613f82a0871f0a1424d438d85060e3a116c283071900a6107822c80230044014423d802e08f211dc017047508e600b823880ef004c03b40fd886603f22e9c1ef0ba5230e29488c28463085c118402b803200aa156c28705590aae14382aa8103006c040407f803601fa256c28d0959041600e810487430a2c1d04233842e08ca257c28d095d0fa610e83e887470a2c1d1439f85160e7a11fc219047d12c614684b08483086412049b189221b1e1e984008d33069438a465583ce0832322c2b100ea0b822e9c57d0b5d00062e980008c471b54311463780f60642310c6d1077b18bc31083798a3a07ca0afc6d50c6d053e0af814f008d0946128849b0c8a1b0c34c437191561aca04ec371013a0dde0d28716823f0df4179409d90ce027408f899e831b01f40c8411f823e063218dc5070b5506362bf82c506f20ddc18d86c713620ef432a85ad0b56141c0c6889713af04f40c749c9831e03ec44b49b18636083219ec33d067216aa363c51d0d8e16540d789d7034a1b444ef871a8d8f0c6c2bf82c506ee1b1c4a9820d077a26ec2d580fb0da7141c0c746c7863615fc162837906ee08341de8953139216ac00d850703210c6e18d81e70cab16c44a9431b83b6079c0e4857f058a0de41bb83450a3a275c36286c70d961b5436486b90da61ad432a89530abe14cc2cd89d509160df44f489e513620c5c18d8722936314740d2873313620b2a4f2c0db13c927a64df89e7834a1b8a4f2c2a910e60f3420a82fd0a99278e2e185b110b9278636889df8c5e18840f9418d803600740c644a38f2e128a4eec1e703290e2e29a841d0a990e261c58389117d090e1d6824305bd01ae001806a93af0d1428e88f713ad0de6129825b06f10c4e189831b0e59276e29b85390f0527663ce87a907061e6a0adc03b01b606bc0ad49d78b0a157c3d449d58abe1672453c6d5114d274e24f89d188e213524e4c3bd01b6225c48a84a50b59270e2af858486e306941b889c90e72270c4e8496792ce05fa4e8c51d068a157c2c286cb0d7219544b389a0939f14740bf49cd851a0a2420849cb927e161247ec8fd0d8d27262d88738938f03ec0c7491b923616124e2c2b10595270e18b872293830724245859a86770cec19c82f286070ac418182ca937f07940f18046937b0e5417985050b4d0dee146828b0b590dc61bd81a5022e15fc43387210e3a1b8c39381e7137a0dc42d549bd877a0e6410688dd82c223724ddc5ad0b560a34283844d031e03fc25649b983ea07dc02349b783361dfa433c1a513690dc62be886706e2071a4dac19b0e3126ce146828709ad038628e80e0936313a42a686b788521c8a329c6b70d6a1ae436486cb0ca626be2c284ef058d26b60b0804693570ac417149a988d21194424437b8afe)) (q (ReplayFast.packedGroup 6 0x16cc5378a6b8d021b2c49b4a13899e1e6c2aa85270f3e13fc2ac841513b21e9c3d083d3132e1e8c22e8a130cfa29fa509c8ab0f4214ec4ec87a70abe16cc24885991512047a267c4cf06021e52495c1e711d623a60c7848b1425133e3c985550a4e15644ec87a70f2e1bac535879d11d20d141af873d01b20f3c56387a3099e0aa44df892a958f27643d382b10aaa149c3cf8a6508ba29bc34288910f2a2b1611282cc93e716cc49b48e985621554293879f0ab227643d38a6513e61e8c22e88e914dd2b0e21a879514e729cc3d049f38f3e105453289f294d71e7c20a89d90f4e29941a98ac30f4627ce21887a10f2a29ac1e989f2958727643d3879f08ba2b0c32b888114dd2b0e4ec89910f4d21e620b8878958310544ec87a714ca10d421d87a115621e7a2b0c4570ac2160a55fc495091e22fa45cc8b90b09296e4ec87a70f52157c5328a5b116e161255ec299083e24a255dc43508212ae6078840684430a641a9855f0b021b2c36686cf125a183433b84bf14620edc24a848f0186088255bc45d044a28aa55ac45d084a21a2559c45d053225ac48886770d092ac622e89811333266449b424d883e08dc1264aaf8b0222dc1d64a4d882e14ec248897e9363105c4d849818a7a12444c0433984ae0ce45264aad94ca14a43cc83530b150c6e18d8190955729841724aa989fa1542553c6d7111e24da2fdc9230bf52a9614c83b495470bdc17980bb00be01fa550c7c709da0ffa54fc237080d2a7611883fa952722d4163496f82d225ba2b3c56715252a6e15882de953309241ff88870c712a5e15d82da952b12443e3859f0ace1c8222fc29907a6117c111892911b60fb2549c569117d2a461c187210bf22a3e111824895072a0c36b4a8d89e60ffa545c17902ee0862544c6eb04811b5614f86d4950b106c1e98a8493b3276438d43b381920eca543c4350aa527664ec8a7183421e4a536c37d0b4d27c646083fe93b329a45368a710f3a29a421a87a113b20a643ca49d98e3629c43ce81bd0e7a03144f8879b061227642b88a8693b31e6c2a0879d14ca1ea44ec85bd09220ed4338867b115622842cc84f102fd2a1e4f8879b0a821c6c0dd875914d21054532843b0f3e1e5423083d3046e0fbc33e888707fe122c0cc88eb0ee52a1632f8a8391b20fc2540c3ff0d221a3432086d905be13bc5214a7f94ca0fba4f8c8c313e21e62494c5bd125127c6534843b0f3e1e5411284350f420f4c20a8a710f3a29940de873d06aa27c44ad4a7d85620b2c16f8a7b90f6197a538c5250aa6149453b879f11e61e6c53887990f2a29ec53984350f4129ee53b879f14c606ec3ac846114d929e6292855494ef10ec5344a73883629ca53ac3ed11ce0b1a539c3d30c8929c629285d494df25943ca4a6d887a1e8a531ca630f2529ae15882c514ca1e5418082d094d314942a94a678876154a532ca650a2e1e92532ca65087614843cf4a658a1e154a531c1a10e352986320869094bf291c2d34a5d87ba103a52dc79d05fa0c9c4ec83b0937b0c9c44f495f827604f42d4415382ca054a226c4150e1e113421e885b086a10ec3fb88550482213418c83d3044a12dc41b8329137a29644318a5506fa23cc28081a10f7e296c43d88d912bd296e29d868b0dae10040788a51031e07240ed85a30ad61e9a4e4c9c9041929561948a5494b30ca452bc39514ab0bcc27f88f2937b122c24889bd10c512de112851f07a60c642a082370c8a23543288657110e17f41ff84b70491294e0d087be921f05d4487444d889a10f442d444d889a10ec426444d83321e3c4218355018a0c543fb823989660a644ad892d0cea1132115c239045618ca528c1990f1d293e20084f31145113642d83af076e0df42e885bd0f7e218c0f385ab0b5a141c226818f081204f42564a4d84660b6a4ffc45b13fd292e0bb8179042d22be2cc88af097d12a625485a8949324dc45884c0948f122c1ff4a3b947611a4522c8810d9a160a521c53d07061662520c583116212fa110c311059227f411088be947f1614365892d12b528f62a98501032128ee23483ee94730fb427982c6946f0df416f48c5918a0eb251ac83d11e620c246ac30511a928ae28d831506a628ac2c04a33860a2712518c315053e032c4884a2f8a36117411285830d961a041fa4a2d862a25f2515c6cb125a0b22514c6cb125a0b1a513c12b04a128961ea83ec8baf127c2bc85a687af191c1eb85d694470f94080840c94431c1c3ea88be943f079c0c8422b940208ac22f8606943b205c00580090d45286e0dd87608b431ff42d04a158a5611dc2c946fd942a1bf250cc06f12dd285e23f84850019285623b8483001b203c005800900191bf6424880708fa002c37e4a1381e21002360c7270ae615d43604351818e0eda10ec6770769086e10d821d0a190d3e14a8351075909ae165826b05990cde1598091069e0cd419b4a11866a08b2109c213041e0b3219ac2b3066a0b2a050c0a1014616724fdc56b070e27ea507c56b03aa12542cd422b94020fd41158606941b1b6c30583fe9417072c3f14a0992461b7a503c1b90ea528161be8a03892214ec2cc4a0188aa27fe1ea83ee93fb0acc1a382ca93f7075c2ce49f9837a1d1a4b0c7570f0e25843c446ef8f5e1bba4fbc7b506521eca490c92105ed27d646c863a93e708944f8c6571102) (q (ReplayFast.packedGroup 6 0x26423dcc1a10f712ca60d087b6964f14942ec48cf8c2e05fa45ec46508ba233a0b2c16502a626e445e8190964b15940ae40838a7a0e0c0414b2384c60dd2481c51908ba292232cc51b06be196416548b586be246a041c2b1116a020c481897c916b0c2445a491b8a36246a590c45d16061a1434088910d962502535c51d08ba29ac5814b1f81da20ea58ec3bd0dbd2c3628e8b0c963705e433c46a382f21a8a58cc1b102b92b8627b89918a462b840bf490394f624d245ac991116a240a58bc4f702fd2c560cc87909627066439d4b1183321e02587c1990f092c3657083788033006400e810c96170a3c1d64b0981fe0902583c1b90e2e06c4234815d0aca1622582c1e7031e083407d8a5a93eb07a44fa41b5836a1c52581c51908ba21e2580c1970e392bde22e855f15ed26c629d89b095ff06843dd4afd8a4a294a57dc1a10f6501e60bc807895f306643c14af78b022b9e29d8ae680f326fc03c4af583421eba579c1a115c61dd2578c1a10cf101e603c8046922b011c48a820d016616aa577c1990f1504f626c84d7027a2bb622384b095d70d6c06288b895d303741064ae789221b144438ae587a6105c2004ae383321c7203cc0790321295e17e8723048226f452b872906221cb205ac0b501010ea6366860d0d8a22ac20b849112520ea42cc49d592322752361c55f0a76124449b8a490d8a08043614ae18c3e178444886cb13952b7e3948add83421ec256dc845108616cc41f4ad9950e140421a80ff1286156456bc01f15ab064c177823e95a7119407049c586aa2712568c1a10f69264e2af8992959f068439f497182f225c2549c0ff086a2aec20682ef0a12064a10cc3dd01d6086420746658e8a1992540ca9307591f6e11b853d060e0e0c54084ed09e61f6a566c81308e6120c35c4acb902611f423786b895930a3414585a6958f0b3427983ec95870d2c1c083b095830a641d643d787aa0f5a559c3ef09ea05fa556c15d14561e924c5c98b11f52a8e1a5838107592a2624f88ea94ff12ac0f485a88c3714b430d4a738256049c2004a71885629be1ee8a658a560fea52dc0d514b5298e0bc818e94b7033c02349a78856269a51dc4a10b4e02f42d44a2b834a1c6a4fac4a50b512766447887b058e13bc2c4415d82ba1dcc0cc871a93330c9c2ab45d58a5217524afc0bf041922c629483270aae10d412088b086db08dc172427186da036416d83cf04e208ca481c31506a60ec2458c2bb064e2a8a438c23713551f861a688be8f4321c4345479d87da27d412446eb8ac6269437585848c0b162c27986048f3710ec48147598abe160445889288dd7223c32f437f870a0dfc45f44cd8c16195a204c37d14bd0b864cc840482bb298c0ae87990a5227643d3855506561c6c3ce840905c21d640dc873d06b603143f081e702ae0832170c40902ba1e64294855506561e743ca88c30f361c6c2a9841505fa27643d38a650f2e1bac3d087a903ce08340a084cd0f46172414c8465098e21a434e86a709ca1574277865d0cee16ac1be8aa501060b82266c1e702aa133447585ad0a0e02ec483440988121d643d087a903ce257a3d0c15d0f3214a42aa832b0f3a1e54461879b0aa610544ec87a714ca157c2da8a2b0f462534218879f0f420f4c51d4a2b93b21e9c2da8ac092bf0c6c204815d0f3214a42aa832b118627643cb86eb038e0354023895f0a0e15ec0c7839f027a16b24afc8c312be27940ca4409817e05743cc85290aaa0cac3ce88c30aa627643d3820b03721cf41ad87e10636037401e8a1311d616ac1cf826313ca10240ca4a138a0e15e42bd818f073e16b4204c409087a12b218dc0af01660c6a3f0c32b0f3a27643d387a90b6a296a0aec15d0f3e0b462938a6683bf1f842c5415d8f2a27643d3815d0f4611740ef82fd044a284c194871b0f3a172416884ef1455284e0ae87a313b21e9c22e86eb0f3608fc5398913886a244a168c225084a11741f582c514ca0d4c2e482d10cae24b444086cb07da13b42c0415d82ba1c6a489c9430aa5222e20d891282bb29c4445843d03be27643d38a650f2e1bac2a9894d09f61e7c0ae875908d2284c2c5893706a61ea44a5879c82bb25343cf888b087a077c4ec87a714ca1e5c3758a6f02ba079c3d4855f03721cf41af858514271b2c4968a13044a1e520aec15d041a015409184d894df05742a98501137e28f4106818f015e06e402380dd027a0f1426b488b8f2a077c21e888b1426089444d879e94270bf44ec87a714ca2354164879b06a60ca43ce488b8ca229c432e879503be0bf416289d90f4e1e5c37585530a0213ec509879d06521e6c11f82b112961ea42af853d14de0df44458191031e01bc4d5823701fe1e82445c1e5137e055406d82a909b2222c229834512a929be29e89d90f4e157c2a984fd1156197417082df00de08dc51e87a10392102c24585a29297079c2d583bf1295284e1d285b5065a1ea40f385ab099f0bb40c841df8ab210d44cb81df0f4627643d385cb0aaa149c3cf845d0f42156420a8a650dd61e54120896b0d021b2c55689370f3a1ea45618a570f35077e2aa85270f3e13ec2808559082a27643d38a650f26133c3cd8a130f52079c47581df031e1e74204871b0f42265c18a87a302161e5410680bf1565284e2aa85270f3e15644ec87a714ca284c21887a308ba) (ReplayFast.packedGroup 6 0x10c0a88ae8847308e40b0810b008e02ec0ca423983ce26ec2aa8553041a0c6c11c8507099e284a11cc1e7041a0c6c4dd8a870aaa154c47584ad04c60e7c1768109032902a625980330a0213ec294852515920a4c054870f15fa1fdc414819906321e3c59a81e711d616ac0c8818f017603fc02384ad02c2098c10689c9160a0e7c05f88430ea60bb41aa82390ab10a4e27d8ac90a52140401982d10e022ca40cc8787166a079c2d581910176011c0b08b0500d902a627d8ac90a521404287803308ba02a43798b330fd206643bd8b3503ce16ac0c8837d0176011c0b0820d13922c1405f87ed0e860d4c2e48315117213bc32c40a988ba13ec56485290a0200cc05486f915ba2c4459a81e70b56064405d88c902c22724582881f0e8e071618f81258532172459b40df8b121b2c4968681147102a61128033063211744b280938d0e1a14450889109c6143c0bf403385a21b8c391872f0152143c27e84fb0a5214943948737044a00cc38c819715c6024c21a855905fa02c4399842508ba037c205848b024a1cb452c872b056225cc22e896483871094112892d0d022b1a092c29906a6172425f89d90d3d037e22e8723084a0bf43718235047e0ca4175872d0b4e0a642e4848b0f3a13b452040b19336128411f82eb0b4d024e168872f0e461ca411286e30e62090420d83d30a86024c39983f102c61b8c39389f5122a10f42ac82d10e5e0f4c391841b0e5219f43428681110e224436580b106521cb41a98963160e1c52058c7230e560cb411b8a4710e5024e168872f0e46106c22e896b0d021b2c04985c90e5a037c52c8293046e1caa049c5870b060d7c2b28b190e2900ce05485250e6e14a439484ff09f6140428782d10e5e1c8c0198733084a11740498193032203fc0f381ef0e621c740ae896b0b96159452240938152149439b82d10e5e143c28084fb09fe14a4019873308ba1c8c21287290dc601bc04984350e6209041e9896b0cfa1a0432e88870d9602c4495871d0b962cc439680df14b221c439540b189ca15042c1872b0b922964396409385a21cbc22e84250ab20bf40498b2b031e0bb407880ff0e561cc42a0823705262c92049c55905a21cbc0f381ef03161c740ae8ad70b96159448986ab0e6100ce59a872905a21cbc39187270dc610f40b28121006604940f381ef0316070c0868123110900ce3718727166a10f4090855902ca1cdc39487230326064407f80f703ce07bc120871d038a070c05880330d2e0aac02984d709b2274c2d2848100120bec049832d06ca0d0a155c05902460aa4269832d0b4a0bea092c06f0ab20bf459585a9031e0bb424584a101e21cac3988541046e26ac20d83d314c21002090c0471372241c05d8b2a81630b4439787270dc6048405880af008d048621e855900aa014426b84d9021a2194245845301e21cc420d83d312d619f434088870d96100c200823709ca1cac2c183290b9a1cb206fc7230dc60bf418085590e5610d41ca8a5681532a1c39885d905a21c8c0548737096a12ec38e85710e5e0f4c2aa82fd0e66154c20a872314be1cb414c80df08a611842c98717068a06fc38a80c9076e19c433d8673110e18b443d89630e52230c3958541046e0ffc24584b9123a16a206fc7230e661cb414c871d0ae21cbc1e9855505fa154c20a87270dc629b4581872911861cac2a08237167a122c2d485a7017a0df41cf825704c60d9c1558593090e06fc0908125032e1c5406f8719019226e45528059165e19d259ec9f1097d2c0e28f896a94db0a6434286810cee1a8426384bf040a122c5368aa494bf15542a98415065623cc394872b046e150415882250a3e15c41e982fd0c8a0b3422986510b26221c1dc8a5e89770b443978a870e62176425d8732896b2a1c39885550bb21ccc2a9841505a21cbc25a872d0ba21c7425dc4bb03660574290816d097b237c43c44bb88c206ec38b44b587a60bf419588f30e521cac1128541046e0a4c25a84bd15310a4e112851f07a60a4c4b540a985a21cbc543873107a6155417e85d90e66154c20a87230a32117405485c90e5a0cac47987290e5608944b58541046e0a4e33e879d110e12ec1ff40a98bb21ccc168872f08ba1464543873107a6155417e8553082a1c8c054872d05261ca4461872b0a8208dc2b085830aba13bc2b2815d160616ac2d4837d09160b7c53083fe960707bc0f087e196021c622b0c6cb0d022c0a149c51906a62cf44b540a988ba14641e982fd0e3e1b84392832b11e61ca4395822512d60ac42a082370cfa1a14340879d0cba221c44886cb05260a7417182df07fe0b1c2b080a909261f8245bc35b019222da598c29906222cc24d7c87b111e26ba598c35303be161c10286cf0cee2442592c54107a62cc4202806f0d16064444781ef164a160a59ec5ed0b0d2cee1a9891a95e3000c0028af09673006c00e8192966f03141ad88b7876e22b645b858682fb22b43d6406180c205f259ac0fb03ea063a599c1a10f592cc62a0845d07a610143458691111e19042c184ef05c52cbe31e802104991aae22e8a451605174e2be81ef02ea174c0c7819101f60ba4256844b0a1919260bb86aa8b1705dc32445878b1613742c34b2d8aca2552595c55309f616aa041c3090b6a020a570cae11235264618a8990816b119449b406180c202d24c8c16d06a6)))) (q (q (ReplayFast.packedGroup 6 0x1564019850f0a52149c028807f0652021458a8b1101262c3c2da855f06a606643bd8a3f0f0d021621e855900fe0ca401985270a4a14a428787230e721ca439b872f0e5a0d4c2af85b5147d01fe01980510a4e149429484ff09fa10f40b180191366156443f832d047e01fc205840f01fa127407c8897041a021402381dd017a02dc0ae80a905460f0c1a1898f0012066434b40a98a4a14a42ac82fd09b20f2c229834501521ce439487370e5615ac1588954815314a458a8b1115f215ac15889550127149452840858076056c15484d90912095c13d83a3079501fe0b1807f021a00ac01e8873055212c422384d880ff058c09e83c50552083409d81050056039a028c501087a058c00c89b30ab2014419489c9047e26fc4898085055204f40c940518a52140421e8163003226cc2ac832d00a201fc177808500fa244c106818f027a03ec02a8046810b13f40b180191366078c4df818b021a103c02984d915da135a03fc4ff0a02064c58482fa80a3149c2928501087a058c00c89b30ab20bb417588e5147a064c48981e5137e04f41d082a704c612c42698123091100ce019805100fe10f42ec855909f614a42928afd15921c3c0cc878f03ce252c5958a3d05da0cb203fc051010a00cc42d852500fe08e4577407f810a2bfc0194051810a00cc0288aff05a200cc0288b290a3202a421e85d90ab22bd45798b3315e22b4427e850109f614a417e80b1166a04840b28add0f720d4c112841b07a601fc22984d309b2122c029810d01e20fc433e8685110e224420084e9058d01fe168803300a22ca457885d909fa13ec21e855901621ee41e98b33083614a456e822505fa146404983ec80a302a4168817d087a176443f816313ea156400c84fd09fe14a4564891501620cb4120819d09b2135c02881e716560bb451e405180a2048c07740518076001c073807f00a20bec2d2820c833b058c0298055021a039c32a810482fb0b4428e80a9010a00cc577883f0fe621240f38239063e1404294818f104a03fc11288510126222a054c0a9010a00cc0be8aef0e12203c0f382390a022cd40c789c90556042c2ac417d887a176443f816313ea156400c85291592225c48a82fd12960ca4106887305520c3c5888af903c216941e58453056205741a28b2c8153021401982d116522bd45798b3315e22bfc21e85d90ab213f428084fb0a5202c41948b3502ca2b743dc8afb02420c3c20d83d30a8208dc439845309162c0c44483fe810b00cc16881251652049404280a90aaa0bf42a98415150e12cc019836506520c9c0be819d16660ee4568815d0aca2adc56e419d8ba607bc0ba84ce82fb0ee422e851902fa09840ce8353156e089427684ef14e9112e2be81ef0b510d960428125015215541b2832b0772117428c82fd0aa61054543803315e62ccc3dc8ad115f60f4c2a082370532158459e85830916157427785a7089628da1dcc5c90b961ed21b2c12500662ccc01980a9024a2b7457d8553082a2a1c25b87b8824b021405485550aa6105454384b3006608e41dc8365024912f60cc8788824b0ee409284bb83321dea092c125161d1236171864109f1111624681130889049622e855505fa154c20a8a8705a2049458985c908ba14640d881b902ba15942c186cb0d0206644b043b985a20ee2149c2b106be2552042c0a9096600cc1688085052608e41dcc1990f0d0a4e1688085165200ca042c033052612ec0428af2833b1e140ce87b484c31e040ce87b0810b02a4543803305a202142b8855505fa154c20a8b330f722bec1e98329064e2b444808add05320894130824f010e0ee42298b030d0e1a144508891162e0b321dcc225053215c42598593068a256c32b892d110219d41f683af076e11841be85d10b56169c3ad81f5095a06fc12c8b2284c3089431d887b11b20fb42298593068a256a042c5710152155417e8553082a2a1c01982dd16661ee42a0823704c20df41dc832d05ae164c229844b05ca0b7c04284e10c76236443c444b846e15041e986670cc6228430583ff091616a40f7815d05a714840f94261806612cc0548b33150e1ee411b854107a62bc42b885550aa6105416885ab0b4e07d424584ad07fe112c223868b0b2621ec169850d02ee05e4130408585fa021412684b705322b741958ad085a70d1417e82af05a624041658adc87730df411b854105fa0cac1dc8add0b260ac422982df09722c0a25dc29314a600ca25cc6410d090a4e05484b3006608e414981e102ba294454381bb03321e243ab84038a4205b41cec46109790d9619588f316222be40cc877b096e1e22149c4b3015208e42aa803306ca0544106839d0ae206f42d583bf05250e76528803286cb16541b280cd14a10d962598a8706ca155417e8553082a2b242d585a906fa122c256825904c6111c20187f710aa1e3c1e984b5106e0c9c1ce8829008e11340b0875314b6083225ac543046e01d455583fe88072b242a98415150e15542c981bd03760ee41ba8b0f11860e7c57c803b122a05040cc877b0f121d5c14c83d30a8208dc23089f109850d960cc86e88473079c11c831b803600740ca423983ce15541b289bb0516154c18d823886cb079c02188e5166a141c0bc85ab05da020218dc55511e60aac02188e5166a05e404042ab83ce26ec14583bf073226b432a4293807a) (ReplayFast.packedGroup 6 0xd541db86710ce6221c43d8a4e843b19ac04182ab01fe08ac00e824101e219a410e466b81060aac07f86150a4a2152334c42505320c7c2de83a50b2a14ec24885d30b4a2b94345869110f6236433b84cf0cd2031433586838a520d92335c9f9105119a6552837d137a18b650d8828899f10943d5421d8456109404182ab01fe007407881a1063e0e942ca87b915fa14ec248821d15ca0d9434587b110f623643d5408385a2157c15580ff0456007412080f705320c7c2de84cf0a52196414d8353108e14ec24888c506fa18b4041882e8cb30a644118821083e1582267c2d10abe0aac07f822b003a090407b8299063e16f41d28595099e087430a83650a7612442b0882106a623141be862d833a193230aca87043a08ac15583a50b2a1c143dc83651046150c53388468a870a6418f85bd053609ec42a81bd0e99087654384cf034208ac155821d0f660a3c3dc421d83420a6418f85bd0a8610ec2e987d10e06202441888470a7a0e0c290862d043a1da430a8855037a06cc3a6815d018a05b41da864982fe228433d46158a420a6418f85bd0abe2abc47d88af06ae0d2455a86cf029219dc55f80c3154908762908831070614f440487d105320c7c2de8117037621542af8aaf115e0d5c1a4848f092a181c30a8ab5126e053436780cb043918b622e846110aa06ec3b445d385320a3c4178561106e16940dd87628b4b11841dc88db1251158629084910b7a157c22e8a408a87150c2b0828f0df6077433545618a861c140ee86688a870f145348299063e16f400185431062202c42a853d070601e42af851d009215843a681b102ba157c40487030fa216f40dc876908ca22bc5578937091e12541ab83490d8a22fc45589fa8ac31474575454394d20a642de8491051e20dc2af851d14821174232882f01da1d8a27ccb391175133e20a855289870f7420587df04b2111c54e44bd803e08fa1e2c03d00562382187c9bf031a011a0f6c17501f607b40c742cb831e142c179422b85560e942ca86f316660b2c3fb852514d210ec21a87ef0fe208ac3f483650fd60c3c33e83b903761d721dcc52108c221e2187ca69086a1fc4248853b08761fbc44388ab15ca24f407881c9061d08ae534843b0fde10d43f883d3092214ec29085250aaa0bf420a87c30fca0e94162832d05ba08ac0dd830f0eba03c423087a115c90c3e534843b0fde10d43f883d30a4210540c7816903761d74175c461130d08ae29085bd0392076c0ae87e30dae1b6c43d88d90c1627f41158a4c859716f42af851d05d6140429485270fd21fbc18a808306a611741dc87eb0b021fc436286cb086a03fc455892d02ca063c165848b039213a42cd42eb95b216541d286f3061e1fac1b287e90a3a09043f882eb092214ec1a9855f0b7a160436288ab00fe1f1c1be81c9033a162c31443b986a614742de8b2086cb05f415d8327087610d41208339937a0ce4490430f8abe1bcc2de82dd047e0bac1878a43091612443f880ff15750c3e28e8aa685d7117423288cc85570b8415584ba85c306640d2878c85570bac1558a6901260664170851d0abe16f42c082ab14d2024c28e8299063e16f436886cb0d9e22844968677075a0e0c57c817d12ce2c42175c1990eee1b9c3be86e9055629a4049855f05320c7c2de835306ae0d2458888b115f20e0c17586c50d9e22ac33b8a43076a030c0658abe85d7066417582e188ba0b843c342eb8a3a16f449b42e188ca03b43ab42d986a614742af8299063e16f429d8491083e1f1c3ac88c50dae1b7436d845708c621ec33b860b0c1a25f451884c509e629cc39042ab85320c7c05485bd087610d425e828f15f20664374878711622c4414d827b012606f439d42a787a62a0a14dc5bd0abe2ada147c41f092216f43ed427b818a0d54468896284c324643f1423988361f120eec0070c910676161807b05f505f6294899882cb03fc5498aa90819056e14d83b4827b019434b405188360f4c341401980a20064054413b844608a443b4121844a147c1f840f9846e089428f841b07a6048200cc01902b210f42ac805100660b442ec850f0a0213fc2948525010a021c07e815301f202e4078813b0e461ce4397872b0e621c7439b871708360f4c29e82370b6e11a4170413b96521ee457d82d916662b74112841b07a614ec11b81218242101205cc1930172063a090c68b10f6235207ecaf10dc503e6120815300fa063405e82fa810f2bd43934085922603fc56b4019887a15640288019010a2a1c28080a9122603fc56a4085887a00cc042828f05a2021a054caf30fc1021626c808509ad021e21e8559010e0ca419582fd00a200cc48080a90916134c22980fd0e461ca4397872b01f21cc207ec90115f62ccc59487b915ba03e6112823708360f4c3ce40a981f22bec16c8b3316521ee40548adc81f31c8c39c87290e5e1cac39880a9844a14f411b841b07a62a62043c43d0ab20bf4028803305a2176428785290a4a02a426984d909160a3c07c82d914a62ccc5948ad10f722b742da822506a6106c4d7863b0ce6093c04383b681f31c8c39c87290e6e1cbc39687310e3a157c2da822506a614ec4d786730dae0edc101859a815310f401982d1010a135c13a82ad00a6048c46b405180a21762049ca510e6d021622384b1007a00ac498407f8abe16d42cc4051887a)) (q (ReplayFast.packedGroup 6 0x26ca244c80f04ba094c37e84890df21ebc0d182d110251c160d287268dfb203c12d825d0dfa1c8438287970e02202c1e98453050e0a344638415087a204c289816d130d1c860d987058b1e1ebc2ec87038346204a380c43313991be621c816313651bd62128299124d1bce146828b0b4e206a373c4610772105c4c446df82fa12f236cc4350ab11a364b284250d021a8414c84be8b6f1a3442e85b70f751b5630e85e111021b2c4a7468d8b9616cc3e0411f910e22ac5268a03046a047a327c84b10b2117442f462f8abe1f22313c4d704ea134a240c3530751037e11280de88e321ec447868c875311a4150c5650a3a0de4449858884d311bc4c7424386be0ac4180891a847712042388a1c82cb033429683670b2504ce29d83a881f3150407c40a78b66189a025c5cd116d00de21a816480270d4c28d85b50abe161436288ab14860bfc32e82b10a7a0e0c16f86cb125a0b1c367867704861f240998935014e0a1400983b1075a012c2f5862f047609a401b864f09220a82361c5bd15291ae62d986c2875316f41d444c38a4e130a06fc51b01bd04ee107813a896b0c3425a46ab85061f2a354c51f158d070e29081c28d1b146c4a04683850a2afa33dc27f0da919ae28c8ab486ff0a0c1bf438985060e22334c5b314910cde2b783368cb30a0c39046498b66240a321c5190d55189e28c8af684f70c6413d4079800601e225bc41f096d18564068a20809f031c02746138b6629aa0eec00503b9180620b898081cb05c407245ff88362c0a2fcc5bf141517de00b85f88ba7065c571456188ee29c22a1c475142d090640986b8803f007c12044e182ba1e92266c4cd0599137e2e48586899f0a6420f824888bf148411483f088ab0a3c41743d5904e0aec41a42ef87a6106c1f742ab883e08dc32e8887151a0b8a10cc2ab00ee06840d287bd05de1e940ed81750432162c11fc19100f61a5210cc2ab00ee069410c823f10950bbe03b81a50556086442582ef047d0e9e032875086cb13840bf423f906a1c343fa823f051e214c17cc0ff01950bbe17c856b00ee06941558219109616f41778853044214ec2488a0301e21b7c36d88a10c1605b40bf84df0802107c3fa42f980ee0694155821910961c341be8383106a0bbc11080f70d2a09040ce42ef81fe088607589710d2908660d288110e161f640d087bd04320a64212822106fa0e0c41a82ef07fa03fc11587a506ca0be43b6436588c20e1c2128299063e14842de816d074e0f5425f84c7092a05241b28a9087ab148435443a78ad6118424783d51402044c2fb867c86cb1484491864285f30e0c41a8299084a0df417780ff025d0bbe3868853048216940ce82b581fa1db2110c2190b7a08840d2831f0dba19dc55280c50ea206843de81b10f4a05b42908a08844306940d087bd0b7a08843b681af0f4a15ac501885301fe0ad40e482d9910604bc41a42b58b7a06bc3d2856b14060a6e429824581fe07660c7858b03b1088610c8425053206940d087bd0b4a214c07f82210f4a08ae0ed8175031d0886230831f0b7a08ac1108aa4845705b42908648844306940d087bd018a1d440708916843b05dc0ec4219834a1fd20ecc1790d2905363a0885e825f25c407ec0e90d29032e2178a5c810710bc10c4077834208ac03b86150a52149c0418b2915fa0a6c3d840838556020c03b86150a02064c59c85270a5213f411580cb086a103c11f843505de1562065c8230a86211a03bc22b05560e942ca841f043a0b4407e85d300ee14a4193836500361bd400f803f05f101de20f83fd0532240403b88210cb220a42d28a1a80ef0054147841f092214ec0d08299063e06042de80cb042604bc1e9845f044a133c4ad82a7059a2a6449484c509de0ad41408455024e16643e78721070e0e9c2ff802700ee093c3008088825f107c2e984910a760ff414c831f030216f438088050df2090415784ef09e604bc42681bd0e9603141aa83b705922314338867b06fa221c09882fb07fe01bc1228088825f0c7c10989fd002a107c248853b03420a642de835305b2088422b8463118a04bc30383870c4e2c340ec40cb802a107c2488299063e16f432b892d1102183433a8929098a049c2b088050cd2030c06280cb006e1d2c30981bd029a1194426466992220edc42683550dcd15861e987d281fb0b44115828f083e068414c831f055616f41d2859501fa2ca43d985610b4a1efc57e875b06ca1ec413d81bf159d133e34f887b11b2133a10ec22b01060aac33582d1034216f410e84910a76006c3768701032a243c57281c902ba1a3436c87e2843b0a3c20f81a105320c7c334882f100e1edc10e816102a226fc023807d032919a61fe8241051e107c248853b03420a6418f83a50b2a15843348ae515fa1ecc345836511b2133c3d8421d874a165441787b70d06124429d85bd1202208437c84ef09e61004348868d0cee1b642cd81c9041a02fc488821d0de51be651688a30de72134373c1bd0e9519ae115841f092214ec0418299055616f43288657110e22ac3068ae5080224a41e884ed08a6166c0e4858b031e065428081790036193421d821707f508761aa88a3076e13cc453867081070b44115866b051e107c248853b0106007407881a105320c7c15585bd074a165410e882f0f6e213429281bd06ca1d2c4808821018a) (q (ReplayFast.packedGroup 6 0x1f9e1b987c48fc31cb42e287368fbf281c3b747c580161f123edc0850a6601dc39c45af88260bc42d747d390ba14f441947d18af60e6c2d347cb81d61a523e2c0090d2d1936004800b0c99021603b80850e691ebe268805780ae134a3c4c101081d021601980848a7f1cac2a08730810b021403b87390a7e1c62042c077010a1cd2122c435003d021603b8ad90e7214ec3984077810a0694170807710c206843de81e70b1609143c4823f843a08fa122c1a5010a0b8403b886103421ef40f382448f5703fc4b880828f4b03fc0f386d30b551e8602f86948f3b12f420947978866128420847898f1214d429b88308f1320d42a088528e8b079c2c5817b837603ba08ac50901fe2a2c207406385760f7429787890f1e1ba42b881bd022a1d14286898f07361ab40bd80628f1303fc0f380cb031d1e0e2e480e0816f03b43b640638b5602dc031477f8efe212421387f28eff10a421187ee819703fc54580ca8ebf03ec02342658c3a22041f9406380c60252117c22f04ca002400582168eb30d1449d474d894223aa3a2c52f06e6120c48243e187c2143236cc175123d021603b84e90db214942938529010a0064019885d10c6213c3fc845d0e89021603b8435010a00cc58a46d9806601dc54386d91186154c3a6875f10c61a243ac46d980661b623afc03300ee2a1c0d087c110ae150441c88c30ff21764168875910ba255c427475980ee13a416887448e9b00cc3fc474590ae213c41587278bfe239c08347058ba225d236cc6d910ad1bf607886f38392065236cc54110711036250840c820f0c64083461b8a8220ca022c04511b901e60228078861f01141874531808a296a0a9c04502a5002602280088017011400542b5808a26fa138c045137107c602281f0829f01140a74155808a0552023c045008d01de02284eb0a6614ec29f853d00ee214c41a878d01fe09c428089711672063c36c81a10f7a078c4df88970c36217c0418531139e14fc299878d0a76214c07f853d106a25c42f086cb056a14f4299883509ca136c192852f109623ec23485b30b1221641a282a9079d0a1e143875084e314fc29980770f1a14ec42980ff0a7a20d427484eb0c36217c3fa89710106212c1388319020e196c45089ce84e314cc03b853f0f1a14ec42980ff0a7a20d436c89710106209c1ea832503421ef413880668db314cc03b861b10be210436c84e10b6a188429e8533106a14fc3c6853b10a603fc4b8885f0106212c47d82b48db314cc03b853f0f1a14ec42980ff045619fe0d087bc8c3714f42998077106a14fc3c6853b10a603fc4b881a10f7a06f403344cf86ce0dcc120437b85b609e411940778a7e01dc267837b0f1d133e29f8077099e14f43c183270f020ca43c282fd0c350dee03b853f0a760dec3c445df91020fb203bc4cf05fa14f429d85df10620c9c1948823107a186c03b88548c3713a4272861a80ef14ec2ef84cf0a7a20c4194883d0a6629a410c80768bbf133c21a80ff150e140456b8942899f133c29d84e909ce136c36c88230bbe265c4288a7910aa11742ac87f1082a0c644c2461b8b6a2cea2fcc05300ae0432267c53b0a7a14a446184ce8bbf1e6c42344cf90620d4621a8556851b0e9c34a428b83721d42144c5730aea0902143c1b90ed9096e42f8843065220da129c1750325021654385590a020212083c22512d901de429843d10a1011603b8045102e0a1c14582531006041c3fe832b04b5041e02288170a4a2a1c4058289099e1c9c083843b100e12dc3f3425384a60a34405875906a10a3614486fd05190a9e2ff88db097d0a264008727008a205c292867f10060a24543880a85131f9c0838299083e0a2414589bd0ffa0a3412987af0b7e011440b82d1100e147c112827b054e1d142fc81b70f2d094e1468045102e14940838a871016094c2ef88010cfe0b4453487e71006201c20a8299037616943af45df808a205c2928a8710160a34083872705a2201c3f3828f100612dc3fe85df0c35133e0228a69102d097646c83b884a7011440b81070966097412981bb05a2121a1bdc43514d10d463bf81970f5d0a360228817103615c43794125846e133a07cc29f06a1021e44789c2808b011403bc7051025011604387af020e0114092881a808b011428e828d1016041c2af85b30f8e1b5c447874c808b01140e4837b103603e407881830efe06540c7817900ee200c33f808080ef07241bd881b020e01dc39340f9851a202c083872700ee1f9c401867f0baa0b4440087fd01f2201a37ec6fd020d0a36144828d086a102c27e8a868efb08dc16f47778aca190a043c1ff010d1d6607f843513991d362c1845d08ca201c076875e8e0711942c147018362138237ec28f0fcd160628d822508ba0b1c49785808df306cc270467f85120a2c52a454385622a1416f448980de0b92083c489101e10f4083880f050e0a3426844898e06041c4078287051a1ebc0b184d488f719fc2a6425b86d60f1a11dc3d3046e23e42ff4107901e041c0ac823b102610f44d9423b901e041c12d854304761be44db847b100e114c380880b0a32122437e85830e431b2c34088ee8df3203c0838159050e0a3437c46fd8aba157c379448985160a342e385b10f5e206c0f385ac820f12244078287051a041c3d781630df3042426b41078e061224407843d020e) (ReplayFast.packedGroup 6 0x166a0c6c71d034a06322cfc25704c6121a2b3c8e709090b2e44388ab136229343e38a0301e208d40e4837d059504a62cc859f0252159a3d2c35b0b8a139a3cbc6d30b51059e21981668f1302bc04047798a3a1484426463782f218da3b9c45d10411d7e076884a8e4311740e2470581fe1e5a37ec81f064e20b237ac57114291bbe23482ee896b122c25a46eb85820e6c17a434186820e8a36ac6d50a4a1de236ac85f0a4e213235cc78d0a4a1e3a332c45d044a10941f684ed088224bc33246af808e09c425585a88d531fb44b2883a889f05ac0b6877284f309e42418a6e8273113c09c84ac8cf70a0c33d46a788ba109418c872709de16ba34ec7d90e1620441208267117d19ee1408a9b0ffd05c63b880330ed904460b881111265085610a83f0810f0d1404346698a26109c185854c8aaf000c34b44eb8346004a0dac1b50e2d0fce27a83f2885b157c220434d869a0acc48d40138342004a16dc06f01e213aa14ec0f11361052e0a5829d0cd5019616d8065042d0ce6294832705760ce213bc51908d2262a009c0130e6904f6248841f07fd004e09e801314f21cda009c13d00c6004c394852904ee1cbc21d855684ef04f403180130e5214a42ab8351087a1cc43098732827b018c0098729027a1cdc195872d0a522c9c3998669150e1cc209ec06300261ca4195872d064e1cac1c182fd04ee1c5421681dd027919a6193872b051e1c8a00bc017002a1012332c45d0cc918be0318012899b146433440858b6a021222cc51f099908ee2a0823a888b116422242ff85fe18ba007c229001d0946142825086930d243754669883e2ac2266c30109990a9e20f82a686f714b41bd43718b720dc21ebc53b0cf5085610a83d689d71504275456d8a321b5211dc41b04750aae2a082aa888b15b422245a5882e1692161c515058518be29189c486bb16d44c943038a2a0c0a118c541046101462a08050862716d4317409b874a0c4a018c35d0062026a071c0e31265100611b865d133a1002332c319044a109435446498ae615d433240138342004a2e0c4d709b211bc258400f805e009400789ee8b7f162c11f45af8a36117411285830d9624b434086a889cb109451744dd81160d0a242c30109c9004e009842d83fe02a2200c88707a608e44b7815e86e31f1c1b8838a85870c5c2a64211842208541ff423185620c043be40138026068c39a40138026148c00c87330e4608c439b852514f22a1c47982d105fa1cc439584cd0e5d08c61188ad90e6108c639180190e66107c45e86b88407124420b864883db124433441d191f611a4390401383fe0b1400941cf858601ec17a41cd89ba24fa009c013036e1ed20e5c4850ddd06de38e81a504322bfc0c6c0190f79004e56f86af00260684064c0190e65004e064890d0d5e06340ae81cb0025063606486af031a07240e681a10e5a1cdc38c835302ea0b4456c872f031e1cc407880a6831b032448686af002706842df872d0e6e157c00983530e56270c36288ab0b361f1c2458731006e02a2064cadf01921b9a0a3ca1504621582064c1a10b821abc392871f0dc203240e481cd039607440e7871902ba05d400c820104060c6c0c781ed0e661c8c07880ff05321cc4248828f083e1cac262818d0d3a1a9c02388870cee012420085af0bba0f643e740c98d5e051c05480190e661c8c0df83110b82148c38a8ad901920d5439885af0ce219cc455887b127e1f1a0a3c6af0e2e051c38a81b70e3602a400c87330e46148c2e0816d0ad610b4397879b065a28243e3859b0e62122c01b41478b8203241aa8b270e661c8c18881468dcf068439646af83461a3e0d087348ad3145c48443818ad20e042ce431386420c4c394467b8922221c4558aa0846708cc54b462b884a118414c86ae840f10644bf4147828e1c1431582068c4f1244373442d88c2051c37a86e487eb0e0c183842c852f14841fa42518cf60e3c128869b052e1772307c367045d177e28e851710bd16be18887048a73195c27685de8937089424d43e587ca209a282c5150a262082272c51f12b9122621082370911020e07f8082891312242a641fb8036007401f80410636094c0fd44898d66197424484e489d701441838237155513a63b1875d051e1daa273c8fd0b0913361588225099a180207ac43b087a20ec300883e8003000430780f489cb22ac32e888705be13bc279859d0dfa101210dc2fb033a142c27f85051672086a261c31b0ebe06521f2c51f109509de2e083e482b71acc2a640c7818e056a118c27704621582216c5bd15810f96064808484d310b426140858abe0d6c28e88b880ef0f943c44063810a018c29a80770e61018e042853900ee1c643ed806304d20e543d284e680c7021429c806300ee1c6226dc0eb0d1d018e031808500ee1f8413480630fb6021403b84e509b603fc27381e7032a063c3d585090a0e1cb439b872f0e46200c3a6873308ba0a64520848b0b5d139e042807705d7068c38e4269810a14dc03b872a80c7021429c88010fb6276c3bd878504d21e2c214857f09ce13ac26d87fd0eea06ec0de87570e76018c175878680c7021429c87db13b61dec18e84e909d6136c03189690f0109a63748571094210cc51d81530c4e1f4413484d290071054206877e90031f6c042853700ee1cac3fe871d0f561d123fec1a30109))))) (q (q (q (ReplayFast.packedGroup 6 0x207c2f682250d0a273c44884e289e31fb407a84650a3a0c9c25e84f10be71a0436589f30be513c621280f508ca14740b483ef07a213c237ec83f0fda109407a84650afe15b40198ada8df7185444d88408de7006442046e78b62270a358c1990e59103602081fb08191aa61ee85a88d23147443a46658a3a234a08fc5b3023d18e611288ca87af0f742d3415b87ae056a138c42f02c611bc21884d283f3044435841f187ba10bc2d485a709a61ebc05e81f1026a09c40fc40f581ea1854420461b87a61eea30ac1a50e590f5e4438491083a08dc55c83d681eb1b9c42180f5103e29dc3f6883b0f6a1494253841b07a608940d9815d04bb05b440340f5908617cc3f6854700261ed429281bb0eca0b14253852505a220ec2a985550dfa176407a883f04ba1a2a2f9c033108917b622e83eb0d510406080843f097327040c744058a3219942f6842c86cb08dc2a089ab097217fa0b4c52105dd01ce162806f0df61bcc17e832b10661ccc3f984bd107e01cc03a87030f16105421d84131092186c382874f02d200cc42e416987a6243c3d182370dd207540b4865d110e26943be840507fe13dc0788497032a0ad402486150446201a0b4c23703aa15ac06283d30c2e18e433880270be6125c1ff87d70d22072432081910efa05a41b241d58ad6075424c87d68be71c241d782910c2a0adc4d280910be6197a384c34b06b21852013c02713191c1642486f3106606f442d81b90a3a1dac4d4880f05de03c433e8195115607240f3831310b91c0e29485528df7223441246f3864e05f412288b28ddb14741ae46e986fa0e0c4de88328d4b0e0c401400380061a92032c00300c9011600180448163000c058430f80060c3a298c0030a6118160018a4a82a7000c0a942178006085a12ac00304a90ad600182b484e3000c13841f1800607c20a7c003029d05560018154808f000c02343b18ee62092050c38701420ec21ebc23708421244155806f0b721bcc1eb44f181fe0fa21fec4a503d216b20e6c35f0a360ff40bf861f0bc2224436581cd0b110ff627884f712a900e61a985c90a361094112845d0c0a00e21fac5c30e610e161fe83f4826f0ff409b413987fa04e20fec38503f91b2636481fc8dc7202c0fe416782ce07f2206c40d03f91abe1fe89ea8d4b1abc0fe46358e0a07f213cc27903f917061fe85c08b0325e40fe42f985f207f20a3c14703f9020e04181fc84d309a40fe4561914a07f2065c0cb03f914fe1fe853e822b04540fe45578e9a07f203bc07703f914e63ce81fc86a30d440fe4037806e07f227cca7f03f902c605881fc89632b640fe44ad8ac207f2255cabb03f9129e54381fc8947244c0fe44a1947607f224ec9a703f910fe51181fc8207040c0fe4101820207f221ac4ab03f910ce25381fc886312740fe40ff81fe07f2217c43303f910ae21781fc882710d40fe441187fa12b2082c3fd0209103e20981fc881710440fe43e9881e07f21f1c40b03f90f7625081fc86370ff41f4425387c607f20fdc3dd03f901ae1fe84b080d30ff421f401f87fa007a020c42b03f900fe21881fc8073089428f83110b920d4c2c08539058d001644789f28007000c00281990aad00760f087028037058c21c84d880071ba40028003003600fc00e89e70e19007601c801d0a5a001400185d50d4a155c2ec82190e11007600d801d0071006e374801b0b2a07ea00dc005000618d400d86e8803b06f4035401b803a001400d855703422774376403f8c6a079c18d40398dd21c3c3dc86e30dda00e400285570946007400d800309f2065428081e70aa61c4c2d9843d0e1100e638786e30f721bec4f3870d0dda1ba400d801d032a079c38981c904a61594020803f007200140018069119217543528b1d0f9101a600182c500d11ee600280030f7219e4371c1a10dc51ee637186e9003a001400d8003034a064c0ca870d0a02079c2ec88f30e261c2410c86a48ed30df44d144a3834a1c32129c6e9008200fc01c801d0036094c251473188520b0a381c57d0b511a0e2b2870287eb04fc25841fd8e620fd441e81a50f72214c2ea82d1003200cc3f88823108e214442b82250d0621542928a69146a12140fe86568d07109418c85b30abe16ba1fac731106221ba0fec88103761da423081fc876b15c40f385aa82530a6455183f507060d641da80c701821a0c09484c485ff242c17f456382d6273a1a6c563069920c6398883110ca2142409c51d1025219610c886490e7242c4b1487192c622741bc48318e620694418486f834a214a432c03310ad178e01185e29063006442945678ace1b921f6c51908ba10941f6481b90de161a40bc06302da15ac0af480b886604544bc480186b6172440047d79016168c27987d68d6315ac0d48933011a023c358481386261b5c447835c901f014444482ee901728342d1475b835e1382254c57909511986170847590ce1cd20e5c1cb0eb50e16250844a815b0e1404682e50cc202b20e5c47503951eee1128806831b06343dd4809836e1ec2403c52111d9200e0628084900311942c347fd8a3621ec44789ca800f001c03347e787060b923f0c8ff00cd02960eb81a9014a16721b3c3670fcd1f6e00987cf83421ce20dbc1b70e3a06942ea87bc836f1ed43e781b70f811f3e38e81a500661ef23d5c99f0f7904b60ea81a7025a) (ReplayFast.packedGroup 6 0x280414b81bd044608a429e875081fb12cc2f985f4813f00343e5407781fe04bc07f821d13d100ae12984ae804303fc42c842f004203f408a897113d100863b68859085e03fc39a870b0fb2018c04f81a10f7a176c0b184e10fea0434371816d004200ac0e481e700922184077897103261f2c34a831f109601dc21f8521046a122c0bf856b0c2e187c31188ab0c7e24cc2d1810f022619643558223049503be0ee84bd05f203ba0c9c325085e03fc4b881150dc6082c34a8193061e01dc2fc82f101e9027e0318859085e03fc39a870b104e15a40d087bd0bb6058c27087f5022a0434371816d0632064c010802b0392079c037817f0092218430b861f0ad6188c4558603112206a40d38089013e043c089822f0cde1a6c1c7859b0b46084c19a83ab045918a6131839e8c330da41b183c28c2b03fc29c461393be1a4a2b7c11701dd12361e388db077101a61548068856f0d7c13ec55f15c104862b782b7091902f61e9841b024100d601a827d0179181e1af87fc873b2174427839d0ee117d6270885f0c9e03822f9c5f310c216cc42f45f38b72278c431436d86da20ca05ec25705460f0c05e83a28a8b15141a987368bdb07e450a4289851219b22f5c31d0a991776290817e8023117c00845db81fe08aa273c5c5063a109c27345d583661ea22e8c35b115a2262187c2b5138e0c3a2d7c52d0652164a254c357050a0bca081c003008e141c081818e81af035c0234135826a12a2198c36306620cea2d0c30b0b760e0c1e74577808a08322b0c62300fd14f604780910839053e0a784d48a6f034c06d80468013002450a44db8a6e19a2215c3570b55101e14284bc828f07e40a340678c62019a0fcca770011002e11b8507110e0aac50c84068013002400587aa80ff01fc0fc412980fe04a220ec07f10ed085603f821487f701fc30c413b80fe04ea1c4c07f0d850b3603f88be851301fc2ed425580fe181a11fc07f0c9508be03f85dc843f01fc2fa406780fe191a02dc07f0bd5002e27580cc801300240dd81bd04ce019c2b480cd0aea15cc2bb855d0a0e03ac12a805b043e002c27088270eda1d4442c87f502da018c0bf86170c3a188c443822f0392074c3c6818f047e00340788835083e124454f422f80fe1c2c3ec81a9034e04440468091021e044c34e8877005a089c2f1400b8016087e2c685030872058c4c18a648017019c0668577001621f41178429043d08be2278533043e16e411788e30585087e0cd878a801703ac12a800b042f0694399400d85f203fc4b884bc80170334299858d00ce15c42b985770aba141c28185b9001613dc0b687990f2a0c5c21482c30d6a21ec0d282cd0712087c532400b801607240f184af001a042607f8560801b16e450487c6801716e429985810c6e064420e849100de097c2a681a50d661c8c155872a8013019c2b4858d019a15d42b9855d0a0e140c29585a10012002c144821707f610ac21c81090c52003418b8371033607240c784da871310ac084818f03920dc4399421384260ac41358388845f066c3c040678ae615d4117850300ce16345324067887603ac084853d06720694033453d8a0e1cd434a805f03260b82033c1090e6a14f404b850700ce017c0cd81930e3114f629585730aea08bc28181bd0c92120c1fd843b099b1a643a844c5834a1c8a249c49302861312265c0d3008d12261ab85d6885b0a142aa44058996169a200c54108010f3e29d8488815b030405643cd884a16ba0eac54103a904b62b5812c814b15ac0524001802a00020a5c5cb02950f2e2d984cc804f0c7c01343c98a7a1f9a1e3c5d10c5504f629d813c874b16cc2164331874a0cc206ec3a501b90dd61d28374865f0e94197432d874a0cb2156c3a505590e861d283a0873f0e941cf40f5879a03d21e1c3cb01e90f061e480f4877f0f1c07a43bb879e03d206dc0db01e9034606880f481a7034c07a4391872203d21b1c36301e90d861b080f487330efc07a4325864a03d21cbc3c301e90a9615280f485530aa407a4395878203d21c9c3bb01e90dbe1cb80f486d70e6407a4369872603d21abc39501e90a8e15180f486a30da407a432b86de03d206bc0d701e90ca61b580f4850b0ca407a4283865603d206cc0d901e909fe218894680ff01fc1a8881080ff09fc209807f14d2205203fc27f0826018c16888050ab2129c17e84fd09f614a43fd807f01ea0ca43f287ff0cf629ec242407f8ab209fc141828500c60d4c3f2803912b6203432880b1115601fc40c427f86ae20141a8881100c61c9400c8033101a20643f2821901ea175413f87fa86af0d4416888108503089447a427f86320a14140827f07a6106c1128a9886a30694392429185220d5c1db4339834a0baa126c30d049903d63968b0f0e5a03d42bf86151082006401984b10fda007c41f8adb108a0d4440f85ed10760ce4266882c86a303d41a88405163d0b3e11282cf09e60fb22f6c0ed06a1103e245840e83a316c40e8454f897a18d2278c51d0ddd138e1de868686a3185442086f309c61fb4278883b107e1cb407a857f0066211456d8613080a0d44294881e89e31e6c42044e38eca1854379884109c61fb4278843b107513c62a780f5107e11942788169094d13c607a84650a3a17ca271c2fd0eca1ac430a86f3107e21043c280f50df620ec3f686fd09e2)) (q (ReplayFast.packedGroup 6 0x1afc35a88a111b22aca05bc1491271029e05381bd0f61029e0de81b681330c7c18e87348113001c3c6408786b617ba042c4270bd627b435a404d8982013425f407f844e1072026c04d07f501e60bb83e080c3160414e818e80ab0ff429b83c2807715e4544403581e21b1c07f402f86ee1db401780190ed500be3ae80610ece00bc01a876f0eda00e43b08529094e230c25984e902e100d63b68525006a1d9c38b8055094d00d653b876c805f1db401d876f0a4a00bc3b6803b0ede149438b855302e210ec01a876680771d743b6803b0aaa01e43b6803b0ab210ec3b3845d0826091438b84ff0a521d8439385ff096e13bc33e87630952047c3b8403b8eda0b4403c87170ece00ec3b682850ec60a0c3b0875d080e1c5c25b84a280f31dac00c876c80ef0a0c2aa406583ce16ac2d685070af2275c208406185a21db202ac03502e100ee0cc8756806b17642aa876b006a086414240358eba1dac3b184e908b20a0c3b0402f894e1db2016c02f005a05bc03f400f80c21b62003c0b9001e0154003803b13ca00d2003c0b9000e03dc07d807880ab079c2df4035843a287a007c07701fa02e40038035104e03dc07d873510c2029c007843900ca01a402a80870b7e0212043c0090b820dcc156405580d210e443085bf010a083402a85c0810b217c39a883502a20a32032c8610e6a00d4007801f0fea209c07b818903160ad4109831f0d2a0afc042885f00ca0cbc17d837d10060e9a032c8b300ca20d2042c1f9001206b4267406590c20e0c0e4852f00c6217c2ef822902a2268c3a886d7010e0192007c86101e21c2c3ec884b0a42021442f81bd037606cc3a8876d09c215ac0f9861701ca1fd429081f30c3a220430f85e90c2e188c0b683d3083605a4007880708b609b429e81ab0352046c0e4895f013102161e98861104e03ec07887f5003e02242da808500be0a1a044c0f10a6e08340c581db09c2022405b8834811301441de8692810b1fd418f801f0b6a1484031815106b60314042835d106a0f541be86c50da21b3c17d8887026219dc03782390112091c1db40a780ee03f405c800701f603c4053885f03760382086c50b057e0aec3c4819081c303c407d8035014e217c42c8861104e1db407082190e69038629680fb065201a40d9818909c2100c42581f90b262b3415e83f70a19029e42c88610a3a157c2d980a703b606bc3b684650b061b144558a030b7e20d41c18068814f147427089e110c22164036884b0b66029a05bc3251165029e34180b680db2b9c1d2403581e21cd4070885f00da216408688610be600d41828835025e138405381b915a61db2053c85f0ea2071c1af80a70ebd04be0ed85be806b0adc3a881b9006a1db2086c06d01c2217c39a80fb03ce21644dd820d06fa02fc29885370ea20c541a985c90ffa19cc44c406d858a03ec08686550a6201b2086c86101c2217c39a80fb021a0c541a985b504f9043629b820d056a076c10984e110961fd407ac16d0219038616281bd00d901a602c84cb0419001e3fa80fd017201dc00388270ad208740c782b50e6a03840e481e703b6138403480f5109603b43b6804902da218438587d902fe185c30f81bd0c461d4403f802f044e00942f340f590b2100c3a0406983b613840b682b500d2212c08687f481c3076c270816d03ce0ad40e4885f0fea0c6407080f5109604361e9841b0f7503d610982291321038642f88610ad621642f9822d079a1d7c3b6405f883609da01ac465036203842704007817203f403b8735000e00d40ec405981b6083201ac85f0e161f640e482b503ce076c024886109c200d402c81bd0fea1d440dd876d00be212c034c43908ee17e426c405f82da0f4c290841b02fe003c2b0861680b3079c430821910b100d60ed84e102da079c430856b056a07940e480db065206f40dd876d00be043401a88590806212c0fc83f90b5d00d615483bb00b20c9401a405f86522184031805307760f0c3fa82fd064a0df441a83410b5e114c02f88590012212c29088df02d1017e11b84910b461b7436d86410c1604f416f4007817203f403b805f0eda001c0e481e5056a079c0f181db10c203d409780db00d20f0c1dd8325106a0e8c3fa826300d6053a09ec4f30279053e07681231096053c1e5885880d317e40768068825f1db4097835b051504be43085b509c204bc3b640f583b613840f388610eda07241a282d701ea16d4097c93b0d8a22ac16c40f5868a079c430855f03b6138415a81e50392018c1a8836101b6090407a893b0d8a22ac0b0859b10b2122c15489d081eb21842d98859055203d409783a2800f017c3b681950372001c3d0415186121a9202fc1511096064c0ed805e832705444258221106a14bc28e84e10326072415a81e710c208a41168859042603ac197831310261f2c36b8751057e223c3ac8064845b0984341422990c216d42d98859042710e415484d709b2111c1c2419382a2212c02fc19500be1f2a0b0c1c903ce1f8c430415188d208ac27084e302d21fd207ec7350cfe01140f2858b02c2054403cc0790d2902e633f873480ef1cd433f80770fe9027e07f804502a2079405c81950a1202ec03e8539076a0c8a03bc29b013e008403b876d0bb613840f388610ad60724425842508c21c2c3ec816d0a4203f416986170c3a188c44081110352) (q (ReplayFast.packedGroup 6 0xfac211859f00b20bf42a5840303e603fc30b861d115622041f7809f07a213b413a83bb077e034c06d820b06fa000c261873907460bc42078598813f219c07f8733090e111c22488eb0e7214e409a82330e51016605880550e6a06ec017803f0e66108c06881670b26114c43381b30e36145c031840301c2027c2a685b90e720ed40f3836b00b2040a0b3c0b100aa1cd40dd802f10ce06cc38d80d10a2e018c01f87330a0e07e406686c10e5e16e4211846102ce0bf40c5c0e10a99059e0dd802f0806160410582b5054a0eea068c0b106521ca41a280550e6a145c0d9871b02da0344395890b0605034602a873510ce05b401f873301a21ce435b851702fe04d62dc806310d61ad407bc2c30e45035e2c5869681a30d5c1da40b180aa0ce439a409d87a6034202ac0550e3a13ac041c0330e71015602a82d10e5d01560988a7905060a143958723007e1ccc2b38728807f015439c84eb0e3a00fc391852503661c6c0b6856b0d9229e417e828505061cac394894d0c721cba01fc0550e7213ac38e803f037600240de87e0807f00fc0418734807f027405883290e52015439c84eb0e3a06cc38d803f0a4607cc30e8881129a1cbc05e8722807f00fc13f409d872e020c53c87348107164439180b108de0ca4394832b068a027406b808307be1cba04ec0550e7213ac38e82710161020e391872901ae1cbc21c8a9c80ab03dc02a80b108de127c4a484d30f5e0e4c1cb8135008e16b42ad81eb03ee059a02ac571142a1cbc04e847d08de1f141b483d707a6114c07b858f03160efc02a873501060a0c391872b0e52106c068c5ff045a19f202ac09d08fa11bc3e283690316015438e86190ae211fc0cf87190b4e16ac25280d10381062e23e846f0f8a0da42b8840482cf1cd438c819f0e3902762b88a150e5e2414292809c81ef15c407b8a150e5e059c04ec7350e460274330415382a613520b3c0f70ae21494482847d08de13243e283690b4d03de19480b10e5212243958723060203dc39a8437007e175c397853f046e0df428f82250a8503de058849f0ae203dc38c825d0b5103de3918b010a8e00ec23a40b186c60a3204ec18b04ba03dc03180b10842007c04e81fd0d6a223c289816708d200bc0fd871b132a1c540dc833883f7018c0588421003e02740fe86b3110e0f4c0ba88e90895059e0318421003e21b40fe40f780c602c404e825d03f615e42bd87c5054615f438d81670e6e108400f81fd0d6a223c0d1893b0e3a0d1407b805484bb079c19c41fd8a260a6c2a682c305fa097c44f872883f7144c2d585a908560a6c245872b0d6608dc143409d813a062e39b816785d600ee2b880b10842151c0f383b5007623ac245816703161f1419f839b067a1cac19786f5046e0dec3978517040e1ca41e98280831702c4210847d04fa1ca40c586f50e5e06cc1e9822504ba1c6a0c5c47d04fa1ca4058827308fa10840d9871b02da058c26c84390c361cba0b3c0f7076902762e385c50e3a079c01d80f70b5615ec3e282a300aa0d4404e872881ef0dac0aa81e701ee1e5c07d806881ef129403440b18162140c0b340b183fa1c6c14587370aca144403185570d520f5c38e85c701ee114c2c186cb11520a6c397840d008212740fd847908da062c05884bd0dd61f1214dc4270cd217ac1ab872a85170a2c2a7428d86561f12145c3dd0fa20a34237828a851b15c407b428b88fa1f12025c29908ba012a095c4c7025612fa143c887040f14d4103427d8a5a0dcc4824269801212b4307814684c30064412422990ba004c0c641bf837e00ba0eec57d03c216aa082c1a10e5d03be3fb810510b60a642de82dd097a0e0c2ca830701de1e3c16282b104d2213428f8225150208a432f8544820b0b744cb86c90a520cb2077c1050fee10f442d843b109a1cdc0778753089a20a425882dd03ba0584147886300ca0df435181e7143e0b6c0c74105820a006407241058a8e1cdc25885530daa14a441484b70fed03be07781b102ba025c2a387df04c204140b1855310b6100c36a4261887610f4426885b0fee0ee411b867d0066221c5268862820b03bc0d8815d020a154c1068501138e14c2082c16d0a82151c0f3855310c6143c36a85290ad60f4c41482b10bf503be16e81b901dd019e033802e81cf03b4017403d855a17e401e805301ce0412125c5b50a360d4c2af85850d9624b4125872f12b61c8a125c3530f360bf413e4247848a05f2107c3d908890426034820f0b55032e08480ff019612e211cc4290bd508d60b781d31265020e1428550801b0034041423188ca0622014c457005108b62a082370cba221c2048230845321ec2424227882202ec31442218166083210ec75b005d084e1a283ba841f0dac02241f186b60eca0f2c1af005d076629182fe831306e4017413d8d321d443a5813d0eaa00cc3a8417188c204c209ec13d0ea61d0c29284a702e206243a48193850a29e20c4c6010d1623641dc813082e3149425382990b4a04c209ec13d029d05862948076829f00cc3aa413d82da0e9436888a10bb904c60dd802e80cf06bc0dd87a68053083c0338028825f0c9444f411f8e520c94395411b88b611ac12a40fd868e0b1a07bc4a107ba10bc0f8804509a50396534885a804300843c640d7844a0c5c16486571102126a068c0d101ad015e02b82ac81c3) (ReplayFast.packedGroup 6 0x2182041c73901060b444ac4083909e020c3c8873901ba069401380070326058425887f9107212dc415409b8baa1f02041c73912b21ce44318019004e1e4404182d102c2213c41587f90d4e12c2041c791015e1ea404188630136001c00c82d102c2009c2db884f10561fe42588417044a1ce4063831903120124007409b93c6037439c40838e7225643c8809b0f821ce406e8131015e1ea40b682d102c212c448080828137026c3c840af8f2202bc0d987c10137068c04d8006815f1e4443180e10f8216dc0d180ae81c3218c39c80dd004e17cc16881e502c2213c41580cb0ff1036609887c0813b06f40074061837e003a02fc0d9001d015621385ea803b08bc337400f899a003c39f85470026053a007c2d10e9600643a7813d0e7a003c3a181e5003a104c0b08a690e8e1d4c0658714803b0b443a580190e9e04f439e800f03ca00743a183d300321d3c23081610e8e17fc33e88870c021d240c987530b66017a00ec2d10e9600643a7800f0e86109409e873d0eaa15f40f08055085605843a4874703ca118404e400f85a200643a7813d0e7a03843a182d100321d3c09e873d0e96117401c874701ca1cec25881db02ea003c3aa806111822af2007c0191186007409c800e81cb1d0c168874b00321d3c01c87470a52109409e873d01ca1d540ee84a7118600741be871507a612d43a440e58e2a006410c874e81c306cc3a940dd80322562034c16308720f1403440d18f5206c43aa40cb88d2089428d80cb020e13dc2798265139d032e234865b0cae228444083f3139d031e1e9822508d2201c27b87268183004438c40bd83321cba059c5c9004d02c60d280af8032001a056c237056208941e982c70ca21974443840102be26ac02881870e31029e1e883ec813f04143db409b8a8e1f6a04ac1170b3d020e08b839c80f3045c46b402f82ae00ba039c117038d0196091802e80bb05640174059862e109c11286530585015627c8108807f04fc20840278e66009c0d28858804f009c2a380330451009e39982d11092151c01f84e1004e01543f98319044a06cc42d835f0592195c4408199035e1e2c01784f10bb500fe01380550fe60c6401f802f01da212411280490376216a024c52306be2494164403f80aa009c3f9803f10b60d7c1d482d1109100fe2a380270a4a012401f84a680ab1d3c5778547036213843f9802705a212c401fc0f51091009e2a3802709c209844618833036606c4399885b0e9e00cc42e815102c1009e130805911861e2c01987d310ba1ccc41987f3061a12f40398529094e0b442a98161046e212420a80550dd20f4c0ea865f0cc623642fe860b004e0ffc24b83d3046e151c3ea870702da148409082ef07e200fc136802f059a06e40eb80ad0e9d015617283c906fa015202dc173011e0ae402e866705c501660cc873280ab019442e404985a2216201fc59504521484234885b036613844ef88590b2a08a423480630d0e199c42d8525094e039453c824505fa1fcc05e826105060c9c374807306d900ee074802e80630c8418e87228023002439a808300121cd459387330a4a000c27585bd0e3a29e416884a70e5e12443918299051e1cac193872902e20a9a004c0630006004404d87290a2a002439985cf03461c7435b854d0d7e22840d981f30e3500260d1871d037a1c540d9871b00121cbc00887290a2a000c0f9861f1122258c391400983461c7400887290a2a151c0018477001206f439181470076007c0b184390e72168426c872b04e60cc41ba40118a8e00440fc800d007e1ccc21c800900620d9c16a8605035900fe00185cf03461c7400885170e46018c11c86bb0c1a1af433b88a908520c740fc81b30e3614b401f87390ad6027c1b882bb039201e431b8696807f000c14c81f90dc21c7c47583b5037a06ec245837d0e2a00bc25f8aa5018e0eb4249820f08ce03041a582cc806314b4004894506cd004639181a30e3a06cc38d80310e7215ac00185bb0e5e144c031831d084e153435986b50d7a188c45588d90c7e19dc01f873302c606f438a8055009200442178115020205ea008c00313f615ac38e86e10e3e0f4c02c81c9070216742cd8499092e1aac02d82cd0be2088c008824e80b3000c4fd86e10e3e06ec106802f017e2b0c0b68169023604b410f405582c60ad410686e3021a037400f85a1015e02cc17d872a807f018c0188739000616ec0d1871d03661c6c39784270a260c742a686b3115627ec35d860d0d7a19dc31f82c5141e04c400182990dc21c7c23080a7157a12fc2638715091e05240948aa30bee08bc547823e8063068c3a2871c8007015433080550e6a0ce400184fb0a0200c439c81e7166a0422018c0550e6a00fc39985b900aa1cd401f8733000614ac39784230a5a1ca428b8063037600bc23080e101ed000e02a8735007e1ccc05880d110ce06f40d981bb005e059c2c980030e5e120c23987c502061ce438d856b0b720254199816d0e2a145c031871f013e0b741c882c100b20d0c08f808b0e4610a42a686b30d7e1ad431188ab0c1221ec0d580cb014a280c0188a1102260a2204fc72b0e4612f404f82f882070da41da409f8852145c03185b902b5025617e825f00b30e4416081cf06860f040698094800703440b3859308a602c402a8735037600bc43381b30e36145c031803f0e66)))) (q (q (ReplayFast.packedGroup 6 0x6643c3808d005a122c1be82ab0ce20eba037c82f00de01d43c3815b005a06541cf810b0441008e011864d0176208429683730b260334072884b003221243f784a702c2230c22a40bb8afe02ec087403f82be00fa087c0230c9a02f4087811102270394425411183661e7c3c3816d0a4600642aa855310920bf420a80f30656064c2c9882f0fde104c248800b119d043e05e878700461934066808d005a164c19580e510960b142aa8019094e1044081c32d05da2392011c02301c302f43c3402381c215d404e8103005a05940b48821105e06cc011879e8207038407bc0e5109603ce00c884904321cba070c5750afe0d8c2c980bb81ca1b52048c0d5008d023e0b8818e811b056c0c2408b82f60112042c159030901e60ad820c80d7069439b405782da05ac3d385db0f1d0126112804880ab05d40b9804680a7206c2a6404f8a66152c0d2873713aa0382020c2b503c60824154806b09ad00b60ad8186804310bc01080cd02b20614098817502aa05cc023804109ae014c03c402382da0762010c041010a14b406c80190966018c02a87d90e16212c3fa8521036604c404e84e102da008c20a802104e2133c02785750b26114c0bf833303a615ac30b861d0c4622ac3088235035200b40888113021e022c047808d023a04ec356837d0b46289c128835904dd013e00c8271036613840e9816302da15ac098809d0a421c2c3ec806301b2047c12084d304ce122c0bf86170c3a188c4558235035200b408885a30226043c04780910a7a196409d85e280470154020801910961fd42598021036613840b68131013a148400c870b0fb203640bf81d30ad6185c30f861d0c46220411a81a9022227fc087808f011a024409d829708d6046410a80bb0046013a02ac0f300aa1312020c0d903f204a423b8041024610c402b40f384e204a4072c1a50e5d015606c85170b76018c02a86bf114206cc067c1f3155902162598085098a045a042c0850032209c0cd81a500121e02042c019028e03dc08180d9013a258c32b88810cb62284072822500c607cc0bf84f507e21be42a480848177087c166811b1449029e2458491029e055c0c2402b89221b143668887115618340798a0300561f1a030c2f70176067a00ec01d101100fe1be8186803b2b8c3ba871d05a21edc3d68225031a00743d984bd090a12dc32b841301fe220453483e9014e1efa00ec7ad05a21edc0c6801d007e14942538555019e0a1414c85bd04f6018201fc3190f7e157c2d983cc803b1eb416887b7031a06b401c87bf0a4a1554253801d05da23c401f86370cf100fe3d682d10f6e06340d680390f7e14942aa84a7003a0bb447881570f262c6c0d5401d858a0334292818d0032061c00e803f02ae05c4357825904c61e4c2c98097080601820d6c285020e10b427f8559048a0bca0d5c2d10f6e0b140c680190a4a0334534842d0aaa129c1228403035623c410d816905ce072c28685930636018412c8096835701ec17482ed0a1a00fc1f38678832306441768186807f007401f8186819f063423085ff0cfa1a0444386a10c022af44fb4097812e0dd2007c0cf001d035606a800e833f16541d0406b8b2a01aa0c4c595095d00762d3801c830f16ac00e41858b5200720bec5ad003905ee1b5801c82ef10cc00e417583d600720b9c1e9003905c60fa801c82d30e6c00e4167886a00720afc1e10039056e0f3801c82b30f7400e415783de00720a8c5790039053e2be801c815b1504056400b8a82002a080c1770201052618583ce810b147c042413f8a26139a09ec51b059d01c628887a480b701c402d4139860a0a4a02ac51300a904d62e681f08253006413440fd856603f2092c30106c9048e2958278824304c456f411f80322b2a059c0190165045e3fa80190fe501f603e836f05e90326064873480e7025c039411581621cd2086c4b10f0104262e58461078e10944a8869e820f0d5c00e410381621cba07bc50507c9015e02b84d081eb0ad410482a909b103b610c872881d3066c3c740e586aa0272070c5110dcd0376275899e81b3000c058c01901620b82068c185047500ce317801d00660ce405c40bf817e1792061c5110b861a0c21488fc815f0894290817f100e187c2798891158902ae380800e8137006401340878fee0a3c41b40838a4a14a4414402b81560132014c2471379007600e81990e7100960c4800e803b00743e787c0803b026c43180830e72037401385c90ff20c7c14c801d004a187c2f086770d96036200ec0830f221ce406e80270ff20a6418f80af0136218c2e4871110560d4c01c87fd069a213c339869f0f36021c4888a31075a0034196800f0186107c16e8231071a04ac00e4025815e1e4439c80dd004a03fc20983c50dbe0fa401584aa804b0b1407080830e72037401387f905320c7c057809b10c6172428e806301a205f441c82370692093409280250052003c0d883790f5100a60e2872108c600a2070c0830e72037401387f905320c7c04d88630b9218ec31e888f0cea036606c8087001d03463fc80af0136218c041873901ba009c2e4843b0d12213c0e2877701a103660c4809b10c6020c39c80dd004e172428e868310020342063c1b1001d026e4a9809b0fb6036204dc7f9018e213c3c88953000e14942538019004e020c24684030135031e53b80af92a6) (q (ReplayFast.packedGroup 6 0x89a01ac021026200a2019c021004a00a2018c85f0032216a007c00f01210086010800b00c600d42a380330052000c0d280310cc21cdc0ad84690b8a1b8c3bf8038804300d4019802900421dfc00580630a26000c01384610b9e00fe018818a806b011401a800b006600a4001805f0136129c209855908c213ec29482fd00ae020c39480b306b60a8406285d1007e138202bc2fd039a015c03c405f806a017c02240798a4221cc0e687f680bf002c29080330052000c42f808902d6017c270814f02be021401389a11001017e1ad83a8808b00d400580330052000c02a84a7018e14a427080450e52012e2588b10808b129c2808481008a160404940358066012402a40338006002c01a804b00d600c4019404b806a011e0d28011136900d600580630052000c025804700aa026c20b83b90cfa1a0444386cb1002100c27080930456029c01a404780aa011c04d404b8052002c02f804b004d01d625d872280bf006402ac0070cc100ce23485c50065012e0d984031559011e20180aa805300a404040338a26106429a89768053068c01480030016068406480a9002200ca01cc51308f500ce39b81090e4500a604080290ba6068406040298102068439b80810052068c04d868e805302040d1800b0052109439140298102002c22e80030072065c04480a90e460a6401984e1036a0d6c02584df060e1b3c395867700520df409a403385321b8438f845d0b9a14640b6856510ea052c520866b0d8a1b34367848b028a080410286230c1a19dc0d380330e56190c01b403995be00e444a403385320c1c5528291097e110c1bf402f8f1a00643c54003806600bc06680d9004e04c40d98aad000614dc10580470806002a001c033005e033402f800300aa002a02fc02d011601e202ac1b3155a04c406c802708060b84024c41314d1000e001802e808f059c0c2402f806600bc0ad804700e900be005802f01d2217c04d8161105206b43fb8837012612c425b8736808b056c049402f80660154024807f008e01e40178073029e01140bd81868093219c0244055806601240ad854705c200cc0ad89b50093002c019804900aa001c17080330016012439a8055803201540ad8047005a12c40be820d02a204da02ac1ad013611740b0801900aa05f40c384fb0aba05442538555026e105c17e820d00be023c04a81391621025640e87eb06be037a047c5190e561ca4391835f015901560e4815f00aa13842b2808f035a026c22e816115f22c4405e81390049023e0d6856501b612f404d845d02c2146404f872b0e521c8c38c82b1011e08940b78413094e025427e84fb09fe0d140e183e3078618940bb82a5035213743e24049806605ec0228049008e01e2024c049006605ec0228107001602ec106839905c2026c0b0855908ba105420983d315f22c440cc86450ef502ee024800b01760b8405ec16116220664065877a817700cc0af84e10aca0124083800b004a0b8457c8199013605843c0845d02710126083800b00921cac39a80c902c21ca42b38722813f027c3954049801600cc0f284e1020e1cac012809f0e6a058439480490e45027e39a81610e520c04391409788061382019c339006602040d081610e6900ce040803315bd02565148588811f034409240818672007202dc0fb011d010e296852910bd008e0018736803b00743de400b80462134021800b06b6016c3bc809f01ca212c00c809b0e5e03143f781c50bca26a4339888f11ee0202005c1130086038439787ef00462134005855f013616cc0b084b11042007c1218319116a20bc30382af050a0bcc36b8a04810307943cf406f808e01e4017804500e605ec0a7802c808f056c069853701f623940c786d302f200b408380808017044c070804300461de442680630136058441087ef09620d7c20f809f02b6011c397882f063228cc11b865114fa0df4016817d0916002a023c107085a13ec016404380de03dc037805b01c2010c011884d013e03940ad884b0e5e006404d80470fde26a42588821063e0a6420f835308e2025433980be80df0384011884d00861de404b855f09d61edc072805f1096006404d87ef096226a403785b3083e1b140f688ab028225ec3e3409781c201fc04f404781c2056c02d80430046213400c809b0a52230c4d485530fde105414c809501aa003c2618047010203ec5314095804621343bc820d018e05043cf856510d101fe02f815b00eb08340b1804502f6061c0be850702a204dc2c0406f804621343bc8849135227ca021c1050085016e011884d0b8a02cc4254043804a1eda011c09f01ca008c2bf884b0daa006404d84a70262025402d806f1042230c417858d017a1e1c3f7828f005a02341cf80430d5d01be02d857f0daa212c253801900460b142c680bd0f0e03cc2aa802d011a040c357405b82621cbc2bf86d51096129c04d80230f9a1bfc0c987ef105e0584410890103321e1c0d985550f3e02742c6816d00de05fc186823700c6016c15886170c3e178440b8891041e0f6c19b88d504d601fa037c02d02b60e640bd85768047039442581b30f3e05b401185730afe1b542c98345013a098c12c872f00de20844808097032620bc4858a3280df1cbc42580230ae615fc36a8593068a02742d787ef018a0064424857304c60a6418f84a7118620bc1478a6900de) (ReplayFast.packedGroup 6 0x1982009c013004d006e0d280990e45000600d8000804301a4000401d8bda000200cc2d10001005e2368000802b03ac000401388720002006c4770001002e293800080130034000400381ce000601080230002000c01d8009003a18b2000c0250046002400180630026005c000800b000e026c2de80190922105c014802b0abe0d6c376820300da117436286cd0d9e005409381331156183433b80a1009900ae294809b0002000c00f8087064e0aec02d805704ae08ca00cc003004600ec00c8006804b000c0118001004a00ba014c0230051009601980250006008c01d80090262002c04d8417000600042de83d30046004c00b800903321cdc370855f0dda117401540338046000c0008033005f1c6410c802e80670074012819900921cda012c003004600fc00ec00b0a42000c00b80010dda1b4445080cf00060074011c00301ba00240d280430002000c29980170066002a00bc003002e00ec00b83388033006407f8413078a1b7c1f4840b04a6062200ec4eb00720072010c2c50042000600480010046017c01180010e520024022882700c6000c275801d04c2006437b800b076216cc0f287e90f3210940b686910d8a1b3431188ab0c1a04b4052804d0922012a011c00309d6011400e80090016013c01b80230136009402884b1026211343fb8559096e096a028c0230136066404986b90ef6064c25384b715f100de004804f000613ac022801d0016157c04d85b308ba00941af86650d8a1b2c4968681027a1c8c0cc877b027200dc3f582850595013e02a80458672005c0228001034a1ca2022c03506be000c2d8853300160164262403b8026007201cc00903c9000600184eb0012000401c801d007604c40494039806a000600080090006002c22e85b30072007401d80630cc20794294815d089e129c3488417092201b410186c50d9a0054093862311561834052804c807705840034039800614cc2a380010b66002c22e855f0012198419c81a503ca1c6c34884510d8a0bf412f82cb01fe25c4004803b0d2d0006001800109d606da000c09b00aa00e400185b10a66009c0058519013600240d2871f0e46109c0cd866103ca1c6c0b6804507a6013c39584db046e052435986b50c46221c455881711b204b402882070572117c2cb80e30001013e004800b0e46109c022801f03ca1c6c00185b10a66017428c80d9064a0aec45982f300fa01ec1be80610a9a035c0e4820b056a013c154821280c30df400185b10a66157c35986b51156223c2cc859d0d22122c0e4845302a60e541064045885e1b8c03280f4806318dc0ce81c90ed10086010804506a6000c2af85330062002a02fc1211051016e19d805780c20bca022c02100ae0694022405781ba000a022c009008704c439b40218042000c02a809b01da010c0014021808a000c04d802900410116001803f89d60074004814c8053002400184eb0262007200bc0250013000c0148009002e16e4259877f0016118413b856d09ea273a014c029006a005a014c0090006005c2dc84b30efe14cc00584610a2600fa010c2190e6d005e02a80030016002400b855f0b6600840b08643005200dc272810c806f12c43bd40298302066403a84e50e51008602a800b0006005c2af80090b66190c290846100520084212829904ee290410c83d109161c6401b861480870864125401780aa005c29480770006015400480170a52002c02180030012008610c8722802f002402a80570016118400b8045004220a43fb878f0962008c393831909ee02ba022c021008a1fda010c0550006004c00e80090042002a021c2990b4a129a010c5250086129a00bc0170332008a00bc055002e016c378802080b70124022c00b0012000c14c85a50b7a004c00e805500ae148423087dd105203bc11286e50d1a0c443428681092a123c31f88910cee1a8412480fd016e0112010c0550fee1f0c2928021094d015e0058417084a01243fb4045847a17dc3198387069e0952021c1b3012d005e001853b0016002420b83d309220ee433e8887002e084401040298006157c004800b0b66110436888a10ac5008600180090b7a002c2d2862707720a7c14a81430cfa221c45589b103060e22004c029001600842a38003001215fc0e883390cc2176c0394009801200e60108035834a008a004c021000600a4299800b001200ce2af835b0063069402140098042151c0d28661001201aa014c003004214cc2a3800b0052157c2d881d111f61b1445580270cc210bc080856e805300840138339013a02c439b402181360152001c035006200840148003001600cc0d28039043a0d6c22e862109bd00e60588026806b00c401080290006002c0198035008a159401c404580c60d6c021c13f0e4500e60f28aac806b00c4001803306b6002c28c8021005207fc01a87290dc21cd406480b30a5211742c385550aa61c8c36686cf05fa105414c860d0cee03e41d6812b03be0edc05183fa806b0084014821d0062000c0058035004e11743c14035803221c43fa4031806200d40354031801600e401a80210052217c39b80430062148403184a71186105c41b87f703321e3c033861302b608dc1e9805107fe03c424586d3011900e601980350e6e0694414800300521cdc42f844d0032154c2ac850109f6024c0ad808d005a160402d8a3d0322))) (q (ReplayFast.packedGroup 3 0x602a80470012145c00085cf00360e2c35a888f000e01ac40081e5132a28aa003c0090002006c29a80c7098a000c0d2873701861c6a000c00f000e0034000400f808e000600a80090a2e004400d8661001e085c262842100d6002429a85c506b601c42a680530aba1af4229802d0cee00041be8b0a801f198410b801102b6004c0b1820d078a003a00ac11510b1004633081810112005433081a5002100560048661000e16ec28b853b003e005426284210b4217ac35988ab034a1cdc39580310d2d003600480270026003400e816309b209cc01e400b834a1caa004c0090826002c2a9400588ca001435a40098012) (q (ReplayFast.packedGroup 2 0x2e2001c0810003006402a8001006a0004001857f0cc201bc3308003000201fa001c001006a002400385b90006002c16e825f0a3a00141c5400b8016001c0008003006a00242dc85170a6a007c2af80b50d8a1b2c45588a9098a069450183f506fa04bc3944007804e0004009866100420024020801701e9) (ReplayFast.packedGroup 0 0xc0d180010032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456849 : (runProg 6 (evenMask 217) (s2456849,get4 s2456849 0) p2456849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  intro h26 h28 h74 h76 h82 h84 h94 h100 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456849 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1611 28),Z2616,Z3436⟩,⟨(R Z541 u76 76),(R u37 (R u7 Z1971 7) 37),Z2795,Z3778⟩,⟨Z958,Z2225,(R u121 Z2934 121),Z3928⟩,⟨Z1341,Z2385,Z3179,Z4041⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1723,Z2655,Z3570⟩,⟨(R u7 Z713 7),Z2034,Z2837,Z3828⟩,⟨(R u94 Z1117 94),Z2242,(R u57 (R u26 Z2955 26) 57),(R Z3947 u76 76)⟩,⟨(R u28 (R u26 Z1406 26) 28),Z2432,Z3236,Z4060⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4150,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1814 u100 100),(R u37 Z2703 37),Z3658⟩,⟨Z762,(R u121 Z2102 121),Z2881,Z3866⟩,⟨Z1182,(R u101 Z2316 101),(R u57 Z3013 57),Z3967⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2470,Z3274,Z4078⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4166,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u101 Z1899 101),Z2766,Z3719⟩,⟨(R Z810 u76 76),Z2193,(R u57 Z2917 57),(R Z3895 u76 76)⟩,⟨(R u84 Z1225 84),Z2356,(R u57 Z3110 57),Z4008⟩,⟨Z1583,(R u121 Z2523 121),Z3333,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 Z1634 94),Z2627,Z3458⟩,⟨(R Z568 u10 10),(R u101 (R u71 Z1997 71) 101),Z2804,Z3784⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2230,(R u121 Z2943 121),Z3932⟩,⟨Z1378,Z2394,(R Z3183 u30 30),Z4045⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4138,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1728,Z2664,Z3613⟩,⟨(R u7 Z723 7),Z2057,Z2847,Z3832⟩,⟨(R u7 Z1137 7),Z2255,(R u121 Z2975 121),(R Z3951 u76 76)⟩,⟨(R Z1470 u30 30),Z2440,(R (R Z3259 u123 123) u128 128),Z4064⟩⟩,⟨⟨⟨Z334,Z4154,Z334,Z334⟩,Z1839,(R u101 Z2732 101),Z3666⟩,⟨Z774,(R Z2139 u10 10),Z2886,Z3875⟩,⟨Z1198,Z2332,(R u28 Z3070 28),Z3972⟩,⟨Z1553,(R Z2484 u128 128),Z3278,Z4088⟩⟩,⟨⟨(R (R (R u74 (R Z490 u66 66) 74) u76 76) u90 90),(R u37 Z1906 37),Z2771,Z3733⟩,⟨(R u84 (R u82 Z891 82) 84),Z2200,(R u57 Z2921 57),Z3906⟩,⟨Z1235,Z2366,(R u57 Z3117 57),Z4012⟩,⟨Z1588,Z2537,Z3337,(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4126,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3531⟩,⟨Z609,Z2022,Z2811,Z3791⟩,⟨Z1028,Z2234,(R u57 Z2947 57),Z3937⟩,⟨(R (R Z1390 u92 92) u123 123),Z2409,(R u94 Z3203 94),Z4049⟩⟩,⟨⟨⟨Z267,Z4142,Z267,Z267⟩,(R (R Z1760 u66 66) u100 100),Z2678,Z3635⟩,⟨(R u71 Z739 71),(R u57 Z2067 57),Z2858,Z3854⟩,⟨(R u7 Z1148 7),(R (R Z2275 u76 76) u100 100),(R Z2998 u90 90),(R Z3955 u76 76)⟩,⟨(R u94 Z1529 94),Z2458,Z3265,Z4070⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4158,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u37 (R Z1888 u5 5) 37),Z2748,Z3707⟩,⟨Z788,(R Z2143 u10 10),(R Z2906 u128 128),Z3879⟩,⟨(R u84 Z1213 84),Z2340,(R (R Z3099 u123 123) u128 128),Z3977⟩,⟨Z1563,Z2488,Z3284,Z4093⟩⟩,⟨⟨Z497,(R u101 Z1932 101),Z2783,Z3758⟩,⟨Z917,Z2214,(R u57 Z2925 57),(R Z3915 u100 100)⟩,⟨(R u57 Z1253 57),Z2370,(R u121 Z3132 121),Z4016⟩,⟨Z1594,(R Z2565 u18 18),Z3353,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2649,Z3564⟩,⟨(R (R Z673 u10 10) u30 30),Z2028,Z2824,Z3820⟩,⟨Z1080,Z2238,(R u57 Z2951 57),(R Z3943 u76 76)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z2418,Z3232,Z4056⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4146,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1787,(R u84 Z2686 84),Z3652⟩,⟨(R u71 Z748 71),(R u57 Z2080 57),Z2863,Z3861⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),(R u57 Z3003 57),(R Z3959 u76 76)⟩,⟨(R u94 Z1540 94),Z2462,Z3269,Z4074⟩⟩,⟨⟨⟨Z386,Z4162,Z386,Z386⟩,(R u101 Z1892 101),Z2757,Z3713⟩,⟨Z800,(R u74 Z2158 74),(R Z2911 u128 128),Z3883⟩,⟨(R u84 Z1221 84),Z2344,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4001⟩,⟨Z1574,(R u57 Z2499 57),Z3322,Z4097⟩⟩,⟨⟨Z531,(R u101 Z1937 101),Z2791,Z3763⟩,⟨(R u84 Z947 84),(R Z2221 u123 123),(R u57 Z2929 57),Z3922⟩,⟨(R u121 Z1277 121),Z2380,(R u121 Z3142 121),Z4037⟩,⟨Z1600,(R u82 Z2580 82),Z3390,(R Z4113 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1612 28),Z2617,Z3437⟩,⟨(R u28 Z552 28),(R u37 (R u7 Z1973 7) 37),Z2796,Z3780⟩,⟨Z961,Z2226,(R u121 Z2939 121),Z3929⟩,⟨(R u28 Z1346 28),Z2388,(R Z3180 u30 30),Z4042⟩⟩,⟨⟨⟨Z154,Z4135,Z154,Z154⟩,Z1724,Z2658,Z3589⟩,⟨(R u7 Z714 7),Z2051,Z2839,Z3829⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2243,(R u57 (R u26 Z2956 26) 57),(R (R Z3948 u76 76) u100 100)⟩,⟨(R u28 (R u26 Z1407 26) 28),Z2434,Z3237,Z4061⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1819,(R u37 Z2716 37),Z3660⟩,⟨Z765,(R u121 Z2106 121),Z2882,Z3868⟩,⟨Z1186,Z2325,(R u57 Z3014 57),(R Z3968 u100 100)⟩,⟨(R u94 (R Z1548 u90 90) 94),Z2472,Z3275,(R Z4079 u100 100)⟩⟩,⟨⟨⟨(R u65 Z430 65),Z4167,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u101 Z1901 101),Z2767,Z3721⟩,⟨(R u1 Z823 1),Z2194,(R u57 Z2918 57),(R Z3896 u76 76)⟩,⟨(R u84 Z1226 84),Z2358,(R u57 Z3111 57),Z4009⟩,⟨Z1584,(R u121 Z2525 121),Z3334,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4123,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 Z1635 94),(R Z2641 u123 123),Z3463⟩,⟨Z599,(R u101 (R u71 Z1999 71) 101),Z2806,Z3786⟩,⟨(R u84 Z1003 84),Z2231,(R u121 Z2944 121),Z3933⟩,⟨Z1384,Z2401,(R Z3184 u30 30),Z4046⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z4139,(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,Z1729,Z2674,Z3618⟩,⟨(R u7 Z725 7),(R Z2058 u100 100),Z2850,Z3833⟩,⟨(R u7 Z1139 7),Z2261,(R u121 Z2977 121),(R Z3952 u76 76)⟩,⟨(R Z1472 u30 30),Z2445,(R (R Z3260 u123 123) u128 128),Z4066⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4155,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1840,(R u101 Z2738 101),Z3670⟩,⟨Z776,(R Z2140 u10 10),Z2888,Z3876⟩,⟨Z1202,Z2333,(R u28 Z3071 28),Z3974⟩,⟨Z1557,(R Z2485 u128 128),Z3279,Z4090⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u37 Z1910 37),Z2772,Z3735⟩,⟨(R u84 (R u82 Z894 82) 84),Z2201,(R u57 Z2922 57),Z3908⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2367,(R u57 Z3118 57),Z4013⟩,⟨Z1589,Z2541,Z3338,(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4127,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3545⟩,⟨Z632,Z2023,Z2813,Z3792⟩,⟨Z1032,Z2235,(R u57 Z2948 57),Z3938⟩,⟨(R (R Z1391 u92 92) u123 123),Z2411,(R Z3205 u128 128),Z4050⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,(R (R Z1761 u66 66) u100 100),(R u84 Z2680 84),Z3644⟩,⟨(R u71 Z740 71),(R u57 Z2070 57),Z2859,Z3858⟩,⟨(R u7 Z1149 7),Z2276,(R u57 Z3000 57),(R Z3956 u76 76)⟩,⟨(R u94 Z1530 94),Z2459,Z3266,Z4071⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4159,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u101 Z1889 101),Z2753,Z3708⟩,⟨Z794,Z2144,(R Z2907 u128 128),Z3880⟩,⟨(R u84 Z1215 84),Z2341,(R (R (R Z3100 u92 92) u123 123) u128 128),Z3978⟩,⟨Z1566,(R u57 Z2490 57),Z3319,Z4094⟩⟩,⟨⟨Z500,(R u101 Z1933 101),Z2784,Z3759⟩,⟨Z935,(R Z2217 u123 123),(R u57 Z2926 57),(R Z3916 u100 100)⟩,⟨(R u57 Z1254 57),Z2372,(R u121 Z3136 121),Z4034⟩,⟨Z1595,(R Z2566 u18 18),Z3382,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2650,Z3566⟩,⟨(R (R Z677 u10 10) u30 30),Z2029,Z2829,Z3825⟩,⟨Z1086,Z2239,(R u57 Z2952 57),(R Z3944 u76 76)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z2420,Z3233,Z4057⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4147,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1788,(R u84 Z2688 84),Z3653⟩,⟨(R u71 Z749 71),(R u121 Z2093 121),Z2867,Z3862⟩,⟨(R u71 Z1172 71),(R u101 Z2307 101),(R u57 Z3010 57),Z3963⟩,⟨(R u94 Z1541 94),Z2463,Z3270,Z4075⟩⟩,⟨⟨⟨Z387,Z4163,Z387,Z387⟩,(R u101 Z1895 101),Z2760,Z3715⟩,⟨Z804,Z2164,(R u57 Z2914 57),Z3884⟩,⟨Z1222,Z2345,(R (R Z3104 u92 92) u128 128),Z4002⟩,⟨Z1580,(R u57 Z2503 57),Z3324,Z4098⟩⟩,⟨⟨Z535,(R u101 Z1939 101),Z2792,Z3764⟩,⟨(R u84 Z948 84),(R Z2222 u123 123),(R u121 Z2931 121),Z3924⟩,⟨(R u121 Z1279 121),Z2381,(R u121 Z3143 121),(R Z4038 u100 100)⟩,⟨Z1603,Z2588,Z3397,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1623 28),Z2618,Z3439⟩,⟨(R u28 Z554 28),(R u37 (R u7 Z1974 7) 37),Z2799,Z3782⟩,⟨Z969,Z2227,(R u121 Z2940 121),Z3930⟩,⟨(R u28 Z1349 28),Z2389,(R Z3181 u30 30),Z4043⟩⟩,⟨⟨⟨Z156,Z4136,Z156,Z156⟩,Z1726,Z2659,Z3593⟩,⟨(R u7 Z720 7),Z2052,Z2841,Z3830⟩,⟨(R u94 Z1122 94),Z2250,(R u121 Z2973 121),(R Z3949 u76 76)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z2435,Z3257,Z4062⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1822,Z2722,Z3663⟩,⟨Z771,Z2117,Z2884,Z3873⟩,⟨Z1191,Z2329,(R u57 Z3015 57),Z3970⟩,⟨(R u94 (R Z1549 u90 90) 94),Z2479,Z3276,(R Z4080 u100 100)⟩⟩,⟨⟨(R u74 Z473 74),(R u101 (R Z1904 u69 69) 101),Z2768,Z3722⟩,⟨(R Z833 u18 18),Z2195,(R u57 Z2919 57),Z3898⟩,⟨(R u84 Z1227 84),Z2359,(R u57 Z3112 57),Z4010⟩,⟨Z1585,(R u121 Z2529 121),Z3335,(R Z4103 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4124,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z1657 u92 92) u128 128),(R Z2642 u123 123),Z3477⟩,⟨Z602,(R u101 (R u71 Z2000 71) 101),Z2807,Z3787⟩,⟨(R (R u84 Z1021 84) u92 92),Z2232,(R (R u121 Z2945 121) u123 123),Z3934⟩,⟨(R Z1388 u92 92),Z2404,(R u94 Z3193 94),Z4047⟩⟩,⟨⟨⟨Z261,Z4140,Z261,Z261⟩,Z1737,Z2675,Z3619⟩,⟨Z728,(R Z2059 u100 100),Z2855,Z3840⟩,⟨(R u7 Z1145 7),(R (R Z2271 u76 76) u100 100),(R u121 Z2978 121),(R Z3953 u76 76)⟩,⟨Z1499,Z2456,(R (R Z3262 u123 123) u128 128),(R Z4067 u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4156,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1843,(R u101 Z2740 101),Z3675⟩,⟨Z777,(R Z2141 u10 10),Z2892,Z3877⟩,⟨(R Z1203 u20 20),Z2335,Z3073,Z3975⟩,⟨Z1560,(R Z2486 u128 128),Z3280,Z4091⟩⟩,⟨⟨(R (R (R u74 (R Z492 u66 66) 74) u76 76) u90 90),(R u37 Z1911 37),Z2780,Z3754⟩,⟨(R u84 (R u82 Z903 82) 84),Z2203,(R u57 Z2923 57),Z3910⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2368,(R u57 Z3123 57),Z4014⟩,⟨Z1590,Z2562,Z3339,(R Z4107 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4128,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2647,Z3546⟩,⟨(R Z646 u69 69),Z2025,Z2815,Z3801⟩,⟨(R Z1070 u69 69),Z2236,(R u57 Z2949 57),(R Z3939 u76 76)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2414,Z3211,(R Z4053 u100 100)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4144,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1765,(R u84 Z2682 84),Z3645⟩,⟨(R u71 Z742 71),(R u57 Z2074 57),Z2861,Z3859⟩,⟨(R u71 Z1163 71),(R u37 Z2278 37),(R u57 Z3001 57),(R Z3957 u76 76)⟩,⟨(R u94 Z1534 94),Z2460,Z3267,Z4072⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u101 Z1890 101),Z2754,Z3710⟩,⟨Z798,Z2148,(R Z2909 u128 128),Z3881⟩,⟨Z1217,Z2342,(R (R (R Z3101 u92 92) u123 123) u128 128),Z3979⟩,⟨Z1568,(R u57 Z2493 57),Z3320,Z4095⟩⟩,⟨⟨Z503,(R u101 Z1934 101),Z2788,Z3760⟩,⟨(R Z938 u20 20),(R Z2219 u123 123),(R u57 Z2927 57),Z3920⟩,⟨(R u121 Z1274 121),Z2377,(R u121 Z3137 121),Z4035⟩,⟨Z1597,(R Z2567 u18 18),Z3384,(R Z4111 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2652,Z3568⟩,⟨(R u94 (R u74 Z697 74) 94),Z2030,Z2833,Z3826⟩,⟨(R (R Z1102 u18 18) u30 30),Z2240,(R u57 (R u26 Z2953 26) 57),(R Z3945 u76 76)⟩,⟨(R u28 Z1400 28),Z2427,Z3234,Z4058⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1791,(R u84 Z2691 84),Z3654⟩,⟨(R u71 Z751 71),(R u121 Z2096 121),Z2873,Z3863⟩,⟨(R u71 Z1174 71),(R u101 Z2310 101),(R u57 Z3011 57),Z3964⟩,⟨(R u94 Z1542 94),Z2465,Z3272,Z4076⟩⟩,⟨⟨⟨(R Z410 u10 10),Z4164,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u101 Z1896 101),Z2764,Z3716⟩,⟨(R Z806 u76 76),Z2170,(R u57 Z2915 57),Z3885⟩,⟨Z1223,Z2347,Z3105,(R Z4005 u100 100)⟩,⟨Z1581,(R u121 Z2516 121),Z3328,Z4099⟩⟩,⟨⟨Z538,(R u101 Z1940 101),Z2793,Z3775⟩,⟨(R u84 Z950 84),Z2223,(R u121 Z2932 121),Z3926⟩,⟨(R u121 Z1280 121),Z2382,(R u121 Z3144 121),Z4039⟩,⟨Z1605,Z2594,Z3410,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1630 u30 30),Z2619,Z3456⟩,⟨(R u28 Z563 28),(R u101 (R u71 Z1988 71) 101),Z2802,Z3783⟩,⟨(R u84 (R u82 Z997 82) 84),Z2228,(R u121 Z2941 121),Z3931⟩,⟨Z1355,Z2392,(R Z3182 u30 30),Z4044⟩⟩,⟨⟨⟨Z159,Z4137,Z159,Z159⟩,Z1727,Z2661,Z3608⟩,⟨(R u7 Z722 7),Z2053,Z2843,Z3831⟩,⟨(R u7 Z1135 7),Z2252,(R u121 Z2974 121),(R Z3950 u76 76)⟩,⟨(R Z1469 u30 30),Z2439,(R (R Z3258 u123 123) u128 128),Z4063⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4153,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1825,(R u101 Z2729 101),Z3665⟩,⟨Z773,Z2138,Z2885,Z3874⟩,⟨Z1197,Z2330,Z3052,Z3971⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z2482 u128 128),Z3277,Z4086⟩⟩,⟨⟨(R (R (R u74 (R Z487 u66 66) 74) u76 76) u90 90),Z1905,Z2769,Z3724⟩,⟨(R u82 (R u65 Z840 65) 82),Z2197,(R u57 Z2920 57),Z3905⟩,⟨Z1228,Z2361,(R u57 Z3116 57),Z4011⟩,⟨Z1586,(R u121 Z2532 121),Z3336,(R Z4104 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4125,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3500⟩,⟨Z605,Z2011,Z2808,Z3789⟩,⟨Z1025,Z2233,Z2946,Z3936⟩,⟨(R (R Z1389 u92 92) u123 123),Z2408,(R u94 Z3202 94),Z4048⟩⟩,⟨⟨⟨Z264,Z4141,Z264,Z264⟩,Z1755,(R u84 Z2677 84),Z3620⟩,⟨(R u71 Z736 71),Z2064,Z2856,Z3841⟩,⟨(R u7 Z1146 7),(R (R Z2274 u76 76) u100 100),(R u121 Z2980 121),(R Z3954 u76 76)⟩,⟨(R u94 Z1528 94),Z2457,(R Z3263 u123 123),Z4069⟩⟩,⟨⟨⟨Z360,Z4157,Z360,Z360⟩,Z1844,(R u101 Z2742 101),Z3689⟩,⟨Z787,(R Z2142 u10 10),Z2904,Z3878⟩,⟨Z1212,Z2336,Z3092,Z3976⟩,⟨Z1562,(R Z2487 u128 128),Z3281,Z4092⟩⟩,⟨⟨Z493,Z1931,Z2781,Z3757⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2205,(R u57 Z2924 57),Z3914⟩,⟨(R u57 Z1248 57),Z2369,(R u57 Z3124 57),Z4015⟩,⟨Z1592,(R Z2563 u18 18),Z3341,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2648,Z3563⟩,⟨Z652,Z2026,Z2817,Z3805⟩,⟨Z1076,Z2237,(R u57 (R u26 Z2950 26) 57),(R Z3941 u76 76)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z2415,Z3231,Z4055⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4145,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1773,Z2684,Z3651⟩,⟨(R u71 Z745 71),(R u57 Z2076 57),Z2862,Z3860⟩,⟨(R u71 Z1165 71),Z2299,(R u57 Z3002 57),(R Z3958 u76 76)⟩,⟨(R u94 Z1536 94),Z2461,Z3268,Z4073⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u101 Z1891 101),Z2755,Z3712⟩,⟨Z799,(R u74 Z2156 74),(R Z2910 u128 128),Z3882⟩,⟨(R u84 Z1219 84),Z2343,(R (R Z3102 u92 92) u123 123),Z4000⟩,⟨Z1569,(R u57 Z2497 57),Z3321,Z4096⟩⟩,⟨⟨Z519,(R u101 Z1936 101),Z2790,Z3762⟩,⟨(R u84 Z945 84),(R Z2220 u123 123),(R u57 Z2928 57),Z3921⟩,⟨(R u121 Z1276 121),Z2378,(R u121 Z3138 121),Z4036⟩,⟨Z1598,(R u82 Z2574 82),Z3385,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4133,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1712,Z2653,Z3569⟩,⟨(R u7 Z707 7),Z2031,Z2834,Z3827⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2241,(R u57 Z2954 57),(R Z3946 u76 76)⟩,⟨(R u28 Z1401 28),Z2430,Z3235,Z4059⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4149,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1813 u100 100),(R Z2694 u100 100),Z3656⟩,⟨Z758,(R u121 Z2100 121),Z2880,Z3864⟩,⟨(R u71 Z1175 71),(R u101 Z2313 101),(R u57 Z3012 57),Z3965⟩,⟨(R u94 Z1546 94),Z2468,Z3273,Z4077⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4165,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u101 Z1898 101),Z2765,Z3718⟩,⟨(R Z807 u76 76),Z2191,(R u57 Z2916 57),Z3886⟩,⟨Z1224,Z2348,(R u57 Z3106 57),Z4007⟩,⟨Z1582,(R u121 Z2519 121),Z3331,Z4100⟩⟩,⟨⟨(R Z540 u76 76),(R u37 (R u7 Z1962 7) 37),Z2794,Z3776⟩,⟨(R u84 Z952 84),Z2224,(R u121 Z2933 121),Z3927⟩,⟨(R (R u26 (R (R Z1313 u10 10) u18 18) 26) u30 30),Z2383,Z3158,Z4040⟩,⟨Z1606,Z2615,Z3430,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456849 ok2456849)
