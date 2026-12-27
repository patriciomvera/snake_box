import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 139103322218653) (lf 15435874311)) (node (lf 3288604689) (lf 68723570745373) (lf 4353927054535982366758) (lf 125355869110316)) (node (lf 120409073885339) (lf 3837319128084159954952) (lf 576521232422928432) (lf 14362992726)) (node (lf 6778298403) (lf 14564368533) (lf 141304359002305) (lf 6778298403))) (node (node (lf 10000375941) (lf 1450033) (lf 140202833862875) (lf 14362542166)) (node (lf 10403111059) (lf 140200551866551) (lf 128108608659625) (lf 17047142526)) (node (lf 720662262378037388) (lf 1794243) (lf 974951) (lf 123159664394326)) (node (lf 1324083581831888902) (lf 53332287348821) (lf 3195163) (lf 1324083581831888902))) (node (node (lf 84122371432581) (lf 3422855189) (lf 4722803383716452892704) (lf 117658213859356)) (node (lf 954848893111279762) (lf 565315) (lf 68726792478821) (lf 1572943)) (node (lf 12819095707) (lf 647239) (lf 2072701) (lf 12819095707)) (node (lf 97318121808009) (lf 123709622395033) (lf 3162443) (lf 97318121808009))) (node (node (lf 95118293049477) (lf 4501275802401721630746) (lf 6778806307) (lf 14362673238)) (node (lf 84122774184073) (lf 117111478853765) (lf 7449960551) (lf 15302418532)) (node (lf 123705863938201) (lf 1008921229322190992) (lf 140754603065566) (lf 123705863938201)) (node (lf 1053944579064422562) (lf 68725987057749) (lf 1376263) (lf 1053944579064422562)))) (node (node (node (lf 1597573) (lf 4058562945784431853606) (lf 139103053652125) (lf 10470227996)) (node (lf 14026940557) (lf 69823216705567) (lf 130857387475110) (lf 1573046)) (node (lf 981886983952621714) (lf 8560226109437932765320) (lf 974899) (lf 15435874383)) (node (lf 95119098552483) (lf 1761367) (lf 141304291885248) (lf 95119098552483))) (node (node (lf 13221666949) (lf 97318524526761) (lf 140202699612375) (lf 16912679036)) (node (lf 46731190509587) (lf 140200551833759) (lf 1925227) (lf 109963645616186)) (node (lf 990878240020267148) (lf 6241755205) (lf 7986798679) (lf 139652339056726)) (node (lf 100617059377319) (lf 5973401673) (lf 3211559) (lf 100617059377319))) (node (node (lf 110512261111941) (lf 4093943829) (lf 141302345474265) (lf 138548935098396)) (node (lf 1237015) (lf 1614019) (lf 8389501005) (lf 15033958496)) (node (lf 8191210140627843104918) (lf 1695943) (lf 563017030879117372) (lf 8191210140627843104918)) (node (lf 1044928033423917192) (lf 4501428942933745877018) (lf 3342667) (lf 1044928033423917192))) (node (node (lf 9961593105864873607174) (lf 12752216234) (lf 55531981545509) (lf 16912810108)) (node (lf 720660063086346376) (lf 8412634141899923931268) (lf 8523735087) (lf 17047249022)) (node (lf 123705863905425) (lf 6107619411) (lf 2105473) (lf 123705863905425)) (node (lf 97318390292621) (lf 68725987057693) (lf 1491079) (lf 97318390292621)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 9298167940976408625308) (lf 12483493946)) (node (lf 11879587985) (lf 140200686117051) (lf 57731273498697) (lf 1491023)) (node (lf 3394471141484863324172) (lf 745549) (lf 811091) (lf 17046683727)) (node (lf 125905692598437) (lf 4353854988144777674774) (lf 3227907) (lf 125905692598437))) (node (node (lf 319495) (lf 97318390276241) (lf 9371950412022486253726) (lf 12215091228)) (node (lf 5704425477) (lf 141300197744817) (lf 4501501009324950700074) (lf 123157785346106)) (node (lf 6375612447) (lf 14832771277) (lf 8389615723) (lf 139653010145376)) (node (lf 127005875364007) (lf 6510288969) (lf 3326257) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 12752183462) (lf 9445746397716005191888) (lf 12483625018)) (node (lf 100615985504407) (lf 55530505183301) (lf 68726792429613) (lf 17047224446)) (node (lf 1297054836638056464) (lf 5436448841) (lf 2089087) (lf 1297054836638056464)) (node (lf 58827831877675) (lf 122060556427418) (lf 3211631) (lf 58827831877675))) (node (node (lf 1695889) (lf 4094124077) (lf 468429893160960036) (lf 12886310956)) (node (lf 972865490711117960) (lf 98531217785703672605851654) (lf 1144045712696983758) (lf 123158724870216)) (node (lf 2885984291) (lf 51132995510293) (lf 1056895) (lf 2885984291)) (node (lf 1062946280693907620) (lf 105181121517887267174711324) (lf 1572999) (lf 1062946280693907620)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 53332690001951) (lf 13423018056)) (node (lf 1812111379) (lf 140200686117039) (lf 860261) (lf 15033876576)) (node (lf 86322065875085) (lf 1794253) (lf 2072789) (lf 125358553464916)) (node (lf 1026915284114751620) (lf 122060287959190) (lf 3178761) (lf 1026915284114751620))) (node (node (lf 1368199) (lf 417827) (lf 53332689952801) (lf 13087506460)) (node (lf 86321931657349) (lf 140750441922720) (lf 1941613) (lf 139650460008506)) (node (lf 10805829787) (lf 13758931085) (lf 8523833435) (lf 138553901154406)) (node (lf 92919941079177) (lf 119311441666201) (lf 3195205) (lf 92919941079177))) (node (node (lf 86321394720901) (lf 1531963) (lf 9445746397715736690848) (lf 13423149128)) (node (lf 118209782145171) (lf 97926090784102505085681668) (lf 130307497500845) (lf 14228676692)) (node (lf 123705863954585) (lf 123709085556881) (lf 4722938507100450177086) (lf 123705863954585)) (node (lf 102815948431523) (lf 53332555816989) (lf 1245191) (lf 102815948431523))) (node (node (lf 927837191354318982) (lf 68723570860061) (lf 1892455) (lf 13892943916)) (node (lf 10404369013426501148690) (lf 8486466157489704943750) (lf 7449747505) (lf 139651399532616)) (node (lf 11476967587) (lf 414377900465750036) (lf 8658067553) (lf 11476967587)) (node (lf 1062946280693858444) (lf 139103053766813) (lf 14228185172) (lf 1062946280693858444))))) (node (node (node (node (lf 1106053) (lf 7449468971) (lf 139103053717709) (lf 15436144742)) (node (lf 5436088337) (lf 11658900734477227884572) (lf 130857454854342) (lf 126455380754476)) (node (lf 120409073868947) (lf 128107132035269) (lf 576520132911300656) (lf 15034081376)) (node (lf 6778363941) (lf 121510330671253) (lf 141304358772929) (lf 6778363941))) (node (node (lf 11074117765) (lf 3288719405) (lf 140202833862871) (lf 15033630816)) (node (lf 84672462880915) (lf 140200551866543) (lf 128108608430249) (lf 12886425658)) (node (lf 8117288054694580748428) (lf 1925315) (lf 974935) (lf 125358687682646)) (node (lf 96218610196643) (lf 48934106603593) (lf 3244315) (lf 96218610196643))) (node (node (lf 92918464454789) (lf 499749) (lf 4722803382616941264928) (lf 123155772080156)) (node (lf 954846693886673028) (lf 581699) (lf 8389501029) (lf 1695936)) (node (lf 14966579355) (lf 778319) (lf 576529479968325724) (lf 14966579355)) (node (lf 128104984289445) (lf 1008925627905638600) (lf 3195211) (lf 128104984289445))) (node (node (lf 112711552966797) (lf 4501284809600976371738) (lf 7181492323) (lf 15033761888)) (node (lf 119307280507029) (lf 125907571875973) (lf 8523735147) (lf 15435874371)) (node (lf 106113677893777) (lf 5839167571) (lf 140754603065534) (lf 106113677893777)) (node (lf 1417261) (lf 53332555767837) (lf 1376391) (lf 1417261)))) (node (node (node (lf 1204359) (lf 11879702699) (lf 9298167940976811344076) (lf 1376408)) (node (lf 10805715081) (lf 106115691405495) (lf 1908841) (lf 1491011)) (node (lf 1286173) (lf 8560262138234951729288) (lf 1007715) (lf 15436734566)) (node (lf 125905424130211) (lf 4353854988144777773126) (lf 3162371) (lf 125905424130211))) (node (node (lf 13221798021) (lf 106114751783085) (lf 140202699579551) (lf 17046896766)) (node (lf 5704425491) (lf 7084410014100092207262) (lf 7449976939) (lf 13893058618)) (node (lf 990879889489035404) (lf 7315497029) (lf 1056857) (lf 125359358771296)) (node (lf 127005338443943) (lf 53332287332425) (lf 3309867) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 32988704571412) (lf 141302345474257) (lf 139648446742556)) (node (lf 47830836371475) (lf 1630403) (lf 8389500973) (lf 15302393956)) (node (lf 1318945) (lf 1827023) (lf 576529479028670524) (lf 1318945)) (node (lf 1044931881915957384) (lf 14967087323) (lf 3178845) (lf 1044931881915957384))) (node (node (lf 1187975) (lf 12752216218) (lf 59930162274341) (lf 17047027838)) (node (lf 972865490711134356) (lf 8412670172895966150788) (lf 110621361574202983892762670) (lf 13422420040)) (node (lf 123708011454617) (lf 1744981) (lf 8658083965) (lf 123708011454617)) (node (lf 130303739125901) (lf 68725718556749) (lf 12482723847) (lf 130303739125901)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 1826911) (lf 1573016)) (node (lf 14027071633) (lf 106115691372719) (lf 860263) (lf 1695926)) (node (lf 3394471143134332092428) (lf 12175328519692063703106) (lf 811059) (lf 17047347326)) (node (lf 125905424130181) (lf 122609976533143) (lf 3252619) (lf 125905424130181))) (node (node (lf 581639) (lf 106114751766673) (lf 1843297) (lf 102265050841116)) (node (lf 86321931657363) (lf 141300197630113) (lf 16040960235) (lf 125356808634426)) (node (lf 4228112407) (lf 15906513101) (lf 8389615707) (lf 126459138850916)) (node (lf 8486285992611741450374) (lf 123709622509781) (lf 3326269) (lf 8486285992611741450374))) (node (node (lf 7379382255801213173892) (lf 12752183446) (lf 8302034753247350751392) (lf 1573032)) (node (lf 118208171548823) (lf 55531042054213) (lf 59930162339885) (lf 13422362691)) (node (lf 88521357631641) (lf 6510223437) (lf 69826438225983) (lf 88521357631641)) (node (lf 32438747488291) (lf 1810525) (lf 3252619) (lf 32438747488291))) (node (node (lf 1433759) (lf 4094124061) (lf 486445941139210276) (lf 13087637548)) (node (lf 1269787) (lf 127008023060679) (lf 1076488969238724782) (lf 125357748158536)) (node (lf 6644080675) (lf 414379549934633028) (lf 8658083937) (lf 6644080675)) (node (lf 8707655931444491223180) (lf 123709890977949) (lf 1597575) (lf 8707655931444491223180)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 69825498701855) (lf 1245263)) (node (lf 1812127763) (lf 140200686117023) (lf 7047258185) (lf 15302312036)) (node (lf 121506572230805) (lf 1925325) (lf 1876181) (lf 126458065109076)) (node (lf 1026915284316102788) (lf 118761685827734) (lf 3162383) (lf 1026915284316102788))) (node (node (lf 1630343) (lf 417811) (lf 53332555735073) (lf 109961632350236)) (node (lf 117108525703317) (lf 1153027620231053472) (lf 7315742821) (lf 1572931)) (node (lf 10805829783) (lf 15906611405) (lf 8523833403) (lf 139653412798566)) (node (lf 128104447402149) (lf 123709622493385) (lf 3227973) (lf 128104447402149))) (node (node (lf 95117487743109) (lf 4501284810151336230954) (lf 9445746396616225063072) (lf 1376335)) (node (lf 118209782210711) (lf 97926681079912863791333380) (lf 139104127393965) (lf 14362894422)) (node (lf 123708011454623) (lf 123709085524113) (lf 4722938507099913306174) (lf 123708011454623)) (node (lf 129205167038635) (lf 68725718605909) (lf 1245319) (lf 129205167038635))) (node (node (lf 1187857) (lf 4094009373) (lf 4353927054535982596166) (lf 116559775957036)) (node (lf 87421711769747) (lf 1646665) (lf 7315529777) (lf 14227767375)) (node (lf 11476983971) (lf 414379549934518292) (lf 8658067553) (lf 11476983971)) (node (lf 1433647) (lf 139103322218709) (lf 14362402902) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 4228243495) (lf 121510330736797) (lf 16912539772)) (node (lf 5436219409) (lf 1564735) (lf 130857454854310) (lf 139649520484396)) (node (lf 981871590655615122) (lf 128107668971721) (lf 1007735) (lf 15301640271)) (node (lf 6778298373) (lf 14832803989) (lf 141304224555201) (lf 6778298373))) (node (node (lf 13221601413) (lf 3288702993) (lf 123710025162911) (lf 15302066276)) (node (lf 1220629) (lf 140200551866527) (lf 128108474212521) (lf 12482797626)) (node (lf 990879889489084564) (lf 1925339) (lf 8523800679) (lf 126458199326806)) (node (lf 100616656707747) (lf 5973401685) (lf 3178785) (lf 100616656707747))) (node (node (lf 92919001325701) (lf 499733) (lf 123710025212113) (lf 125354795368476)) (node (lf 954848892909928580) (lf 680003) (lf 7315693645) (lf 14228652116)) (node (lf 14966579351) (lf 909391) (lf 576529479968325692) (lf 14966579351)) (node (lf 792726454291169416) (lf 6241869851) (lf 3244363) (lf 792726454291169416))) (node (node (lf 918828892453707908) (lf 105015911211163) (lf 6913024035) (lf 15302197348)) (node (lf 88520954929289) (lf 8412670172896167502018) (lf 8523735143) (lf 15436636262)) (node (lf 123708011454621) (lf 6107603027) (lf 140754602934462) (lf 123708011454621)) (node (lf 59926672416805) (lf 68725987057741) (lf 11543830572) (lf 59926672416805)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 9298167940976811344028) (lf 11543969836)) (node (lf 11879456905) (lf 106115691405487) (lf 7047274597) (lf 1597622)) (node (lf 18143888236565) (lf 8560262142083443769480) (lf 1007699) (lf 16912449615)) (node (lf 125905692565667) (lf 4353854988144777773078) (lf 3187075) (lf 125905692565667))) (node (node (lf 7231862348606289805445) (lf 106114751783081) (lf 8265145767599913156766) (lf 11275567132)) (node (lf 1946329093) (lf 9371810785588483047582) (lf 7315742819) (lf 116560715481146)) (node (lf 2214846487) (lf 7315628109) (lf 860249) (lf 126458870415456)) (node (lf 127005875314855) (lf 6510288981) (lf 3326251) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 105015642742935) (lf 141302345474209) (lf 11544100908)) (node (lf 100615582834835) (lf 1613893) (lf 7315497005) (lf 15436611686)) (node (lf 53328528793629) (lf 1958095) (lf 17249050861) (lf 53328528793629)) (node (lf 1044931881915941000) (lf 14832853147) (lf 3211615) (lf 1044931881915941000))) (node (node (lf 1302673) (lf 104466155389082) (lf 486445941139456068) (lf 12215222316)) (node (lf 972861642219094152) (lf 1630279) (lf 140203773485287) (lf 13893173320)) (node (lf 123708011454609) (lf 51132995624981) (lf 8658083965) (lf 123708011454609)) (node (lf 130303739076749) (lf 68725718556701) (lf 12483354682) (lf 130303739076749)))) (node (node (node (lf 873787397950718084) (lf 12819226795) (lf 69825498701915) (lf 1245251)) (node (lf 14027202705) (lf 106115691372703) (lf 7047274569) (lf 14228570196)) (node (lf 88521223397525) (lf 1695949) (lf 549504032302579762) (lf 117661971955796)) (node (lf 125905692565637) (lf 122060287959238) (lf 3293443) (lf 125905692565637))) (node (node (lf 1122439) (lf 106114751733905) (lf 53332690051153) (lf 12886179868)) (node (lf 117108257235091) (lf 106115624206496) (lf 16040943787) (lf 126456320278586)) (node (lf 6375596055) (lf 14027432077) (lf 8389615675) (lf 138553766936676)) (node (lf 8486322024707295297670) (lf 119311441764505) (lf 3350935) (lf 8486322024707295297670))) (node (node (lf 7379454313395251101828) (lf 12282282134) (lf 9445746397716005191840) (lf 1376323)) (node (lf 118209782161559) (lf 55531042086981) (lf 130307900350637) (lf 13423370312)) (node (lf 106113677910173) (lf 6510223433) (lf 4722938507100450308190) (lf 106113677910173)) (node (lf 10994736874783114616866) (lf 53332555817045) (lf 3187075) (lf 10994736874783114616866))) (node (node (lf 1695903) (lf 8389107771) (lf 15369543845) (lf 109962706092076)) (node (lf 10404224882845128286226) (lf 7896134315035445444742) (lf 1144045712696787118) (lf 126457259802696)) (node (lf 6644129827) (lf 414379549934632980) (lf 8658083937) (lf 6644129827)) (node (lf 1062946280693907596) (lf 139103053766869) (lf 13422878792) (lf 1062946280693907596)))) (node (node (node (lf 10000343173) (lf 16040583343) (lf 69825364451415) (lf 1695896)) (node (lf 10134659219) (lf 105015911309487) (lf 7047258185) (lf 15436529766)) (node (lf 121506572230797) (lf 1794255) (lf 16913301716) (lf 138552693194836)) (node (lf 1368103) (lf 122060220711062) (lf 3211535) (lf 1368103))) (node (node (lf 1122313) (lf 3959840803) (lf 4722803383716721393744) (lf 10469629980)) (node (lf 117108257235077) (lf 1153027620231053472) (lf 8389501035) (lf 1597632)) (node (lf 12819112095) (lf 14832738445) (lf 8255266875) (lf 139654889193596)) (node (lf 97318121824393) (lf 123709622493337) (lf 3211591) (lf 97318121824393))) (node (node (lf 95118293082253) (lf 4501284810151336230938) (lf 6913040483) (lf 1695912)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 1135037413930598604) (lf 15033983072)) (node (lf 88521223381137) (lf 1008921229322191048) (lf 4722938504900890050622) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 68725718605853) (lf 10469212167) (lf 1053937981860438178))) (node (node (lf 3288473609) (lf 8389107757) (lf 4353927054535982596134) (lf 117659287601196)) (node (lf 102815008792731) (lf 3837319128084159971396) (lf 576521232691560528) (lf 14228774996)) (node (lf 93469629776035) (lf 121510599237829) (lf 1056865) (lf 93469629776035)) (node (lf 3288719399) (lf 123709890928797) (lf 15033491552) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 7449600047) (lf 139103053717661) (lf 17046757502)) (node (lf 10805715085) (lf 69823216705583) (lf 127558852591782) (lf 12483739706)) (node (lf 981886983952629915) (lf 7969930299079227113608) (lf 974931) (lf 15302516836)) (node (lf 10773348923200854310916) (lf 990910679573102740) (lf 141304291885280) (lf 10773348923200854310916))) (node (node (lf 11074183301) (lf 1369121227842879504) (lf 140202833862815) (lf 15436284006)) (node (lf 1946329107) (lf 140200551833775) (lf 128108541542600) (lf 13087752250)) (node (lf 990879889489084556) (lf 1053962173398220994) (lf 8523800663) (lf 138552827412566)) (node (lf 127004935774371) (lf 6510288983) (lf 3309861) (lf 127004935774371))) (node (node (lf 110511187370117) (lf 303125) (lf 141302345490653) (lf 126454307012636)) (node (lf 954848893111279748) (lf 811075) (lf 7315693613) (lf 14362869846)) (node (lf 14966841503) (lf 1712335) (lf 576529479968194620) (lf 14966841503)) (node (lf 1044931881915957412) (lf 6376087579) (lf 3293515) (lf 1044931881915957412))) (node (node (lf 385041) (lf 104466155389082) (lf 1876069) (lf 15436415078)) (node (lf 119307817394327) (lf 7822338331541218279556) (lf 7449927727) (lf 16913031292)) (node (lf 106113677861009) (lf 5704933395) (lf 140203706269886) (lf 106113677861009)) (node (lf 3984766962290204639244) (lf 53332555702301) (lf 1490951) (lf 3984766962290204639244)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 9298154428528259072156) (lf 1491096)) (node (lf 14026940553) (lf 106115691405471) (lf 7047274597) (lf 13423263816)) (node (lf 18143888187405) (lf 8560262142083443753096) (lf 1007667) (lf 16913129596)) (node (lf 95119098552453) (lf 4353827965996922093590) (lf 3195139) (lf 95119098552453))) (node (node (lf 73735) (lf 106114751766697) (lf 9371954918371161129118) (lf 94568469331996)) (node (lf 5704491029) (lf 9371806279240076607646) (lf 7315742763) (lf 117660227125306)) (node (lf 4228128799) (lf 14027432133) (lf 8523849851) (lf 138553498501216)) (node (lf 127005875298467) (lf 5973385289) (lf 3178801) (lf 127005875298467))) (node (node (lf 110512261177481) (lf 104465886920854) (lf 141302345441489) (lf 1491112)) (node (lf 118207768879251) (lf 46734412161093) (lf 68726792429645) (lf 16913006716)) (node (lf 53328528777233) (lf 1712209) (lf 140754468831452) (lf 53328528777233)) (node (lf 1400875) (lf 14967070875) (lf 3318163) (lf 1400875))) (node (node (lf 1433745) (lf 12550750362) (lf 486445941139456036) (lf 102266124582956)) (node (lf 972865490711134344) (lf 56630687899719) (lf 140203773452463) (lf 116561655005256)) (node (lf 1335331) (lf 46734814781461) (lf 70927023841377) (lf 1335331)) (node (lf 792728653582860428) (lf 68725718491165) (lf 1572871) (lf 792728653582860428)))) (node (node (node (lf 4630683653) (lf 16040452267) (lf 69825498701911) (lf 1597592)) (node (lf 7674638256168252833928) (lf 140200686117047) (lf 7047274569) (lf 14362787926)) (node (lf 88521223397517) (lf 1679555) (lf 2072805) (lf 123159530176596)) (node (lf 1026915284316102818) (lf 999917878962077846) (lf 3326211) (lf 1026915284316102818))) (node (node (lf 1237127) (lf 483379) (lf 53332690051105) (lf 10469531676)) (node (lf 117108525670547) (lf 140750441922736) (lf 130857723322538) (lf 138550948364346)) (node (lf 6375858207) (lf 15906480325) (lf 8523833451) (lf 139653278580836)) (node (lf 97318121824421) (lf 123709622509721) (lf 3178821) (lf 97318121824421))) (node (node (lf 1155085) (lf 104465886920854) (lf 9445746397716005126304) (lf 1597608)) (node (lf 100615985488019) (lf 55531042021381) (lf 139104127639725) (lf 1695939)) (node (lf 106113677910169) (lf 6510223377) (lf 4722938507100450308158) (lf 106113677910169)) (node (lf 102816082665643) (lf 68725987057755) (lf 3219847) (lf 102816082665643))) (node (node (lf 1695919) (lf 68723570860077) (lf 1062977070777794724) (lf 11543371820)) (node (lf 10404368998033204142098) (lf 8486430125394151096454) (lf 7449976913) (lf 138551887888456)) (node (lf 11208532131) (lf 396363501956268052) (lf 1056893) (lf 11208532131)) (node (lf 1062944631225090188) (lf 121510733455517) (lf 1695879) (lf 1062944631225090188)))) (node (node (node (lf 11074084997) (lf 8781505959783715651750) (lf 105785658228184424664121374) (lf 14228324436)) (node (lf 10403094675) (lf 105015911309471) (lf 860233) (lf 16912924796)) (node (lf 121506572181645) (lf 1925327) (lf 1040503) (lf 139652204838996)) (node (lf 56628003266595) (lf 1777753) (lf 3244303) (lf 56628003266595))) (node (node (lf 1188959098322862084) (lf 3959840787) (lf 4722803383716721393696) (lf 13892812828)) (node (lf 117108525670533) (lf 140750441808032) (lf 7315742765) (lf 13423345736)) (node (lf 10671579287) (lf 663631) (lf 8255135803) (lf 10671579287)) (node (lf 128104984289447) (lf 119311307448473) (lf 3227975) (lf 128104984289447))) (node (node (lf 112711552868493) (lf 4501284810151336165402) (lf 7181475939) (lf 14228455508)) (node (lf 88520954929301) (lf 125908377215173) (lf 1957999) (lf 15301640259)) (node (lf 106113677893785) (lf 941365585509941392) (lf 141304358887615) (lf 106113677893785)) (node (lf 1053944578930204834) (lf 53332555767885) (lf 10470088732) (lf 1053944578930204834))) (node (node (lf 5435957257) (lf 8389107741) (lf 4353900032388126785574) (lf 123156845821996)) (node (lf 102814874558611) (lf 3837319128084159971336) (lf 576521232691560496) (lf 14362001487)) (node (lf 1351717) (lf 121510599237781) (lf 141304359002337) (lf 1351717)) (node (lf 4228259887) (lf 123709890863261) (lf 15301927012) (lf 4228259887))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c42a0836b111601ac30986530fae08c42ea484d83b200522eac84d00ba057441f88590662102c1e6889c80d7216c336857700d5166e13f82750c650476082826a80d7183c2cd806b07a61a2434788990d2617a42a0836b10ea0474327822f056a0afc3c7844b0892012c42c80f101de016c44b411d8d2617a4346889f0d261a343b081db023a17540f784b909aa05fc409869a913f08ac119878f113d224e14882688bab1d840ed811d03e916961b783728b37216c33685770d1215041b583d30c9e183c43a8899045e0ad415f82910b0d05461d783ad0de1047e03481510b3617542d2406b90b61a24035811f0c1d1db627286b4823f19b42a0836b078221d432788a70d1a08bc02880f10eda027408f874b018a001c0c78021039a071425284a3036a084c0f9833b09b9047e028822f023e02e415a8015112608643e64445888a1592454c34b068e1162453c037006a1db2452c2751085228e44187608d4f0f4c3d086a70d7209fc450c52f0a8d103e18a831d081d225e04e80c480d7183c42d866d0d12225c035489f80f203f413681d903d222762a4812080d71a242a0836b00d6226e43a82b491331e84343406b80d6225e117864e80d701ac2f4854106d621d444587b7112b161c15f406b8a820dac2068875109a01ac0378233009a017404b833108160f3409080b301720054327889383121ed43e681ef09461d5a448c51f0d41223e1d68622911b0eb41d2872091170c5418e840a9113148c34b48878d621ae420b86ae85d70b2417546a78d4e1d8431948858d46220e0ed8268910309fc2a5411d823a09ba1b7c51106de11c243fc05d10b121f60c8847690f703541cc47b184a6094406887b090f306a41284877819a02cc074487582be05ac2064873804e0312438c0d500a21db2437c493093e1bd2436c28509be155a404c51f101121ae06a83b900a203ba434c295052601e23c0c2350f01219e15382a900f12196028886381aa03ba430c5230a421b1c366885f835a1fe242dc3d310b52176177885090b709f42bb884490b3012c04b474b86361d2a42bc2cd10ab151c429c50d06e521461b1838e909f09f4422484d862e0c84205484b8f421942424c3550a05211e0d584ef090910462bb87a0881b104418c840c908b132c2a548438a5e15ac2a348418bda01e21acc05d107e0054021818f012e07bc1ac81db064d20fe0c481d903dd20f60ec817c907703fc0924839809e072a41bc05d02ba04aa2c5c5d50b1600022ddc5d30b7520d62a5854304921fea419c22f056d20c629a882f87d2151a416c5c906251e1e12a825304321e1a3d0c2750f41152605c80b30029143e287854890570144185482988c611943a6482787c20dd2412c50d06e9208e1aa830084cf03f41334821846608ac03c45af844e16bc034459d8b3a01a240fc2ef08ba11ea0a1c14302111ffe26d87fe903b06b4128481b86c60dd22c9c0010b22164c2e284bb0625206606c8254902f1714189481581aa0e6a409c2d3093611ca408c0af07c62032407c4710a220dda406c3ab05a60dea405c2cd06f52026290873a900f0354129426181e6073c13048058306092a401c0e5038920060d282508fff018c0fc47fd842605ec0f047fb8a1611ba3aec1590eb91fe606a82548fef12840e347f58a4e14bc3e147f388de142c2a2419b851609aa0cbc197000e066a3f8c167046a0af23f7c4c30a891fb60488078832b06540c680148fd7034c1cc47e981a201e23f3c04705c20c2a2e0c091042201e22c6c58d0b820c4a3d3c0d50f4d1f9627284170ab51f8e22e846e8fc30d5c28147df85f2128c17a47dd8a5e15123edc23704ea092a3ecc3630719157622e852508f9156e2ae85050ab51426284850f0ab11f3611787cc8f3f05ac3cf47d78fa601e407e829f04d51f4e0eb87d28fab139427e45c38b860c4a3e9c29d04d11f4634382710cd91f3e15182a500f11f360c481c48f97076413747c9853e094a3e3c23704e6092a3c7c28d0f1d1f160eb828d04d11f0e20b85588f5f09ac137813d0f5d1f0611480788f7f0a8412947bd83520a7412747bb82be058436447b98afa1b223dbc299053601e23dac1cb02ee07323d9c28b04a51ec60d480788f4702cc3d147af842a01e23d6c18b03911eae15482528f5306b40e447a785e60e6a3d2c52f09a215123d1c1a500291e8629a85468f3f161415f479d8efe1b2a3cdc1a504a91e6614b85628f2f0a5415a4795802a1e4e16482cb06151e4615f82b5052e161a3c7c28f00f11e160d487848f1b00543c5c1a5049d1e261078787827a01e23c2c293049d1e0e11681a903951e0611680788eff117424784708efb0c34185832f05d51dee17984868b43175c2d04779898e12642394777877e02d4076477587c60eb41bd46d98db200523b9c363074a0dda3b8c6a70bda00523b7c57f0d911db61e0816b01dd1dae329816b0cc51da627384e10ecf01a4189859d0bae170a3b2c4a109091d8e07f826e8ec30ffc1f983268ebf0fb42a3475d82d201e23adc0fd04d51d6602e81f88eaf05ec0da4755859a0dda3a9c1f903ea05e40f0475180021d3e2c985908e9b000418985910ba617123a5c325081d1d2629a85448b5f166c2ea85ae8e8f0b4c1b94745864600521f3c35307ce110a3a1c3a70c411d0638a83a70e2d1cfe24c84930e65) (ReplayFast.packedGroup 6 0x17cc450872910ca1be20a8c39f111a21940a845a78c5a18ec32188710c8112b631885490d0d0c4e272845d08f905ce2cd817307da02bc0c3c8250a8d05ce2cd86330c1218c43d08535046e18b431e86370bba078c1f083db07d6190c2f9864b0a3e1fbc32281910c5e201c32083630a2a05cc05880ab1052191c0d687f682e714d411b87db06c6147c28a87dd02e612b42d383130b9e171a0b9c3630ee6145400c8173030d18be28f863f050a21a402581c5035a16b432345f3852e17562c182bc8b93160c21184548b8b046c09182b505160a4431886a104fe0fb4450419584fe1d7a0b0c2f31055046e091805b06d6046c30782b50c3a05840ca431387b60c4a2c7c3670a290656149829510d20174093812b013e030c0848007004e0c940ca440d8e16096e250848283c3163c000419583c207ba0b8c043038905860b8878e8237048c02d82b5050a046c1a386930cba1d8411b853504ea1fbc0b0870682370ad414285410236096c434829705260a5402e8837024e02cc05c80f302120c6419283210ea6005426e819503de073c0bd85a30cd61944297823704c5096e2a0811b056a0a143278687046e09d429a87ef0d3605860c8825b0a8a073c25c81f082370ad4145878f0c9e1a3402e8837081a046c05980b902c10c4e1f583128b5b13942ab45a380961f322c8c44d0d6112be1f08542889b14d413a8544864710cc2c3416190b220fc0c88333002a0c8c26e41238aee048c34485f10d86058404882610c261ec432943c58a6a0db2130c0910f11058609186890be21b0c130861302c2194a1b6c3e10a8d09861b6863507da098444b436d8246083c34485f10d86016c2a0836d0d92184c329823110ce01e42c481470282115422b83c106be0cd4093436d84c2111c35142618246083c34485f10d860a7c03c82310ca5048e09186128407144c237417581b2094a0b8c05d023604ac093802701fe030a091c577089a1a8c09184470f76168a091c44d0d46168c329844d0d4609d429a82370d121b0435d85ef10c2151c2a283eb02e20f6c09180b101560db428a8829103a1b32091c4b9089a1a8c13a8535046e1a242f886bd00b61f6c0bf820302ea017402581230f460712101c0610172048a0bac5f10d861ec2091c12304c207ca0b8c53504ea151c1f58545046e1b0435d85ef050a097412d83c5095e0c4c0b885c5016202ac1b685d30a2a16440ba800082e30a1413a8535046e17c436186c10d76078c12d85450fb6073c25c84af02fe05c40f9831300ba172443385b50da216b42ab820303a9168e31a854987da1e82226c5770d1217c4361844d0ca6152431a827f0b4605a43ae829d0f61168e36185f10a9218d41f686bd0d920eb42ea87b104a60944043808b019a037c0d28015031e215c016454982ba1f5a226c6890be21b0c226863504fe0fb405786530baa094c3d880d500961b1c2f9881a889b1a242f886c30d7a016c32987d700ba20dc41f8548889703fc13544478af20aca222c1d904d1103602e883703ea02cc05c884c85670f843d040f781ee0996000874f0b45046e093806b84ca07ba02dc36b0a820f4c42d806b00b619c408d862f081a09fc30682b307a6216c035805b088e19c2159c5690b062284342411b8c1a112c22682b307a6046c33c85e50ce6193411a822d088a01e405980b901a21e32226c60d07a6046c1b585411135112e30683d3088f046c1b5854110ea0ae2222c235045a01e406880e9067b06f4127411b852e0a2c34288a50cdd016e035811b00b61114117833d0c15103e06d8252867b0dac2a08445045621d41e982331082103c223889f00f10cee19d833d03e91116222854106d6103415a844d056d111e0058037000600d406280e8888b0a2c14b854106d6103c3a5840d0aee1a9a02dc6130ca6016c035811b088e17c42a0836b081e058611887b080b7194c035811b088e17c42a0836b081e1034309805b02d21ec202dc06b0236111c2f8854106d6103c3d8806b0a820dac08d840d088e18d413f85f10d7a05841298251019a069400a805b10b2112c222416187a605822f9c39f074a03bc06a86c68bab0a8445086d0888f111c45586a2888f046c31a827f00d60f4c150816190861b4208dc06b0baa05844558763045e197408d439781aa0e5a08dc3d302ca1d8c1158233108217cc03c82b910fe1124223811a8be717cc45185ec910b00dc01c824e823703440a4811b01d52106145829508221aac420476382ca1d8c15a487f8c22185c451476382ca0f4c15f856908961e843b0c28b0d5617b4308865110fe21a20b0c5d50d861af43b088850d8617540b0820f0d7a1d8403583d3115a01743b185f10d7a076c150826f0da203fc44a84b9098607dc0ca86ca915b17c4361806b07a6219c03c86d1053e15ac44b41618baa01ac30981610ca51d8e20886a286b3014407841618aee1b0c35e87610be20fcc1e9889702c2076c3eb876306b1221644288ab8aee229e1e987a0912b15dc445c52f0a851756035836b0a82222c2ea8895045e08ac11985e30c1601e4434889f81a2094a44ac5d500d60dac2a088950bb621d43c848958baa15041b5888b00d6225415a887502c60554305887900f1227614b8256912b15041b5888b052e21a40b18894913303bc02688688bab0f4c36485790baa225e3d086a28bab)) (q (ReplayFast.packedGroup 6 0x10fc284843d0a1a14e40a6834f071a2164064805701d2029412581110302061404d826501f1233e06a80e901de02941dc83b50d52203435645f38d5617b41cf83b1075a0e9c35486ad0d5e014406a85f2919b0cf435888c587d215e413f84c30a9517ce46280ef02ce21a219ec6510d461a1c30888cd0d6e09fc2bb816b119e0cf42f986b911a314bc2ee48cf873e0f041de86a90d5a0b4c1f68854919b1a8c30886870ca2042c467858502d61aac2f6833d057a233443448cf8c220edc1e083bd0d5e1aa445e86ac919b012c07880ef049a02740e280270a32031219ec6ab0bda08d4116886900f2034419e88c28f3f08bc3cf43d987b2105421e48c787c6231a2dbc58b0b6e0b62465c4c70cdd232627782990ac5231e28c86ac918b01441df80d501da1ddc3c580bd0ee1230e06880ee918303c409d80ec83fb08040fe847c917f06043a848bd815e22ee169877280ff058c0aa807880fb01f403f85029173057c15f48b78bda22be3cc829705720adc45784f4916b21041c545cd85de0e4220fc5cd083d22ce1eb85330a8d0cb62a38545065a0f5c40b48b181920952457c13b04a522b62b687dc883b107429384e50aa912f625e85310a8922ae27484e30ecd229600e80270391228e1aa8495018d226e0ce848091331254273850086271234189481f8a4e139440f48978a16150a446c355088121fe2d6850b08f50376078809d01b921f629b887c8abb072c0e6819d035a064435a855d0d651d3e25d874e90fb14e43b348758a2211ea3eac5390aa907561ab81d4818f15d43ea40c181820014063487182c61fa611a82be83bb084c0bd81dc836321a4128825303621fa2432c527082e1552372c52707161b942aa42cf87560dec37482cf0ecd2186236851106e5216e26585448ed3140c27f835706a61da242bc3ed1085213605287728eb308cc3ac458f86ce0dda096c12d026a10fa11fc23f0b1d2106288847e9057205c230875090530d941b947e7844213fa3f2c4e30aad1f8e14282528fbf0cfc1a1843c8f870b1416083728eab0cfc1a284fc8ea702943aa43298a1a14f429f8329105917463a08753098a165a275c5d109d51e8e14b82508f270a5c129478d8e1e004c00480110bf51e262098558878f1bf41e3477d8a461f623b7c14f08851b5e28186d706ae16723b1c7630b02161439847638ede1b42303c33f068a140216dc5bb05b5157e416858d0abe16dc11ec23d0c0e0b6a3b0c35307be10f2194c37506520dda3aec2c505820dda1e4c5170d9504c61b283d5082a0f22097c12f026215623abc4e30aa90a2629d841b05111b5e28184ff06a61b5a143c53b050e13a42ab47538e8211cc16a85968227044c1bd8057059a00b23a7c4c5102d1d2e27285250aa91d0625d845f08dd1ba61b283d506e90a261448558878f00241e346e7857e0ae414a88208ce71b0c33946e585da137c24146e18d26004c00480110bf11b7629d86d48db714ec2d64211842213c236cc2d308e11b5e27185968dab149c3e145ad8a4a16b22cfc0690b3e0bc2302c0090c091af620a841b0ecd1a9e1f1843e8d1b0d9c1ba46738026004400485f48caf138c3a645ab898e204a0eac3530ecd000600085ab03a9181600980110ee10f1e009860481ef0f1c07b44ed89da120a322c13f0142037231ec1d9031206940be463985160ad444f88208c6f08bc15a46338762186211dc101033508e611c823b0ea1025e15082688087010c04b4267845608cc133461788be1452303c4610a29099e3c7826700f10f762a5854507ba0fbc29888168207040c1904605802217922ffc1d703b20c9c03c45fd8d86076c00486c303b2076c00885f4802b17f400a45fb8c0a19122edc5db0c2d17e62f4863c8beb17c431c45e58bf21b622efc5fb0c6d175e30186328ba7177c2eb45cf8bfe174a2e1c6070b9d16fe2f185c28b7317942df45b58bea16e20d0c34903410b2e01d82ca8967087425944f3807213ca17ac34905e905ce1a4817282a30d240a843278bee16d2178c34105860bc2009c013064d002600483268023004419340158dba0052322c6e70029185e30b80148c7b1a3400a46398d7a005231bc6db002918ce37280148baf18e400a45d38dc200522e7c6e90029170e32b80148b7f19cc00a45b98daa00522dac6d700290c86190801485970b2c00a4317862e0052164c2c90029157e2da855e8b6716d42d945b18b6a16c2000c5cf0001167e2e985be8b2f175c2e141e18bae07822cac5d70b7101a62cf806880031654000455f8b2e0002259c55f096610b2317c3a5103517762bb87ee8b8f1e4c3be45c58aea1f922e0c4a110f9169e1df87e68b37123c3f141a185961f7a018c03103410b6e16082da89d70d14275441f8686107a16cc2c105b100fe017803e85e300cc17844f5869a1702173c2c905cd015601a805480a700d4029435f868e0d7a1b0c34706c10d761a3835c81bb00dc06e44f384261d5a0d9c039036513c61a684f2836b00e40da44ad911a1d02217c34b085d0b9616482e485d30b241744431869a13c2216c34d09e90be61a5843085ef0d2c21642f585960be20b9c2cb05e9054616582f682470d3c280411b8246046c2e2817302a218242a4861082a30e941d683af073e166c25685a707da054432e86610cb2035444c880682a30e941d7839f02a2) (ReplayFast.packedGroup 6 0x1c62a8854104b6161c2bb86c30cba17dc18f834706960c5438384dd09861f7444a827d04fe09d41e986790c7e1aac117816508a6046c37e83b307761c0437688f50e161f2c28e806100e202dc41d4397845e046a159c27f0bb9096e12d85770d86016c159870109ee1c0c30e8347069605ac22b42b384b615dc36186930c3a0e5c06a83b70f661c0c15986aa84b71bf412d87010d26237c30e425b8a5e1b0c32e84510e16096c38385dd04fa09fc33c863f045e22e430e425b8cba0d241a6825a88a323d437684e50a5e15dc1a3834b10ca1c0c1dd845107a6150c261851b0e0d23d627284930a3e14bc2bb83a905de0e3c24085ad01920674142824f0d2523ce177838a87df13242a5431d89920fbc2a541a1863e0c7418a81a106960d34148856691e314d413a85dc91df15c436e48df86920d2c41f48a986c6228605783749127057c15a439786920d2c1cb488786960d342b348718a1a1d2a1c8c0c9072120fe06a839c8bff063c450432784fe0fa44214021831e00840fc40718bee01d403883270bfe06240f847a78a3e1e9c389483182d622a23e0c16508ad1476093812b01fe02fc19342cf89fe0b3c27e44458a2e1c1a156c5810f4d083e438878f11bd07b602d86c4831b23bc0ec81ed055a1504107818d0a390cee222800d041e001c00781d903da099c47782ad0a820cec09580c30c72224c3e0811b0d29102e169868e86770cec2054445801a01fc14684448f8315042bd88868c8b0ee432242ad855a07640f6826904de05043e08652855b003447781d903da099c41f81f511e619a2107c1ed041e1f2c15647cf8a321b3a0f6c1ed08891f2e0d38830855b00340ec82ad03b207bc0bb865311c6193a3e0c00d107e08c43e0420f841e111225bc1f503de12e40bf846e841f07b428c820f11de07640c684b703de05fc329828b0d3a1a7c45b869a896f083c00681d90559083e0f6800d107e08c410788f50f950ab61338652831b06340fb84d511e107b60ec800d11de018c02e80130f1e1f3c13781410fae0ab410a821d03da12da47ac14100f123ce26d84d7002523c626c801291df04043e548d3851a09b2455c363082e149c1c548a180c207e2445c559040e155241ec40507ee1b8202cc16300b204aa418c18910791da602580e88adf15b4445455f87c215bc45044f98582157a167c33f09f10b1616282ce8daf15d436b46078c0e1da235ec3451155075619f81d48bc70d0c35e44af8af212ba005c00b0bc516de16085b6883b14e420e481f8af20db23c3c0370f0d1df62b688d28edb12843b646d984f220c2246c48d103d05c611881708093129402441318a7204c2302c3a50ef906863558604807700ec0d042f580760bd20a8c03b02a105ee0bd81b287970f2c17c449188ba124436c48ed83b609ba43ac57b0a9513ee1aa849505f913e627d84f8871f12541778875071d239e0d688e68b7f08d42df4171831e05c23bdc1ad09461dea475c1b7056923a646f887110d1239e250848680a70a1436e401f8f0606a41168053003e071a0b9c03b02e5014e03780530f052396434840f00f1238e145825091c306a414e825091bf0adc15c822d00fd1aa624a84e50aea1aa246ec0d90739051e0a3839c8963032442841d189c2074425848db898e060c2cd4037806e00e412a48d983520a9c128484190820e3a466c4cb0fb904fe145825304a206a4466823500f204fc0cd48d789ca2192024c04911ab064c0e648d38a5e16b227bc3a107c2105c2978543087a13dc43248cf89861f72466c07f0569231e14582b6916f130c2cd488b8986222a189c5250625178e43485e300f11e9e1a6834b0ac11dae22e848d08f9178e06b8252858b0b1416083788b7f013c0e644f983aa13e425841af8c16193c06a81af0ca60e7c2b487a70732199c2df80d50f2516fe209866b09ca1f8c2ad41af8c1619641cf85e3075e193c1d8865f01aa1dac40a80eb02a202f405a85bf035e095202ac05501dd0076075801d01dd080e101824a910f1cc42b6872e811b071c04681c8905f02bc30f482b84fe1b3a3f6c52f105d1db60c9818b0596121a354c2ef0a4e105c23d850b0aa904e609c87ec842b085410c817c8abb02bc3174531904a150a260c531098215121bbc377067b14442364057867a1ac42be80570c2103e60d6825480af1944351805704f619bc11788cd0d0e1aa4028882b110e157425186b508ba03e22aec1cb0aba06b43b640f981f208bc272847d033a07143e6818f0ee222760668254910f1adc35c8581116d20ae245848f039606b435a46a9867a1ac446686b70d52146440886ac8d4b0d5421e45f381c6095222fc45f1055015e46686b7067a1ac446380568bdb08d4116886900f2095e06882568a2703343bb450981aa0ed41cd426580a2129a02bc6510d461a1c30880f90932015a07cc5210a46147c35a86af0d7206b406a889c80af1a1c3088057100e1a8c328833d0d621a1c30885f300ae233435b80f9029610fc2098887022316042b240f98d46194419e86b10d0e184402b86ab0bda03e40888221045e08b43378079098e140c1aa818301a21aa423780510a2603a4052824a82230ad435140f98d46194402b809b846a0ad202bc6a30ca20cf435886870c2217cc35585ed0bd61a941428869052e08d40b3804b0d72233c35788870daa))) (q (q (ReplayFast.packedGroup 6 0x1174247847e861b01442528747061a0c2c1718795019a03bc049834c8e03035404588150f3602e416546a9819a02cc07645f78d5216d21c8c3910bed04ce099838c8117035407680eb01160d32376c25d0fd91b9e46b86c68dbb02142204147828e1b42355c189038a08a411880788d27236c342463b8006011418f8229031e17360d481c4885714ec2ab4147828e1b2214fc0b9016600520a3c42b028e104c20b86c701aa0ee40a8839c828f10ac366839f028e032406a86c7053e1b141df85cd0d7d0a7e30286c6828f15cc21586cd073e0a7c31a81470d8e18ec36283bf0d7e125c17785f78716143428885590bee11fa31dc6c7073e13b20a3c3b5028e1b1214fc5f10ae610ac3668653073e0a7c36283b5077e18ec36386bf0d46125c17786dd050a093c0ce88b4853f10ac366865306d6051c36383c300a21714142878b049e06a42f8831f0bea02cc14f41478ae61f8c0a3431f808a02e414fc63901d2054c03c414788560ee40a88653073e156418f853b0d46051c31a83e31141051e01b87bd100e0a7c03c879b0c72051c385463b817618e43de863b053e01e231dc6390f92187231cc04b02ba03a20a3c0b9028d18764428693049d0c7e28687890739051e06a803704a6095418f821901d2012c0a38078842709a4128817b842605ea2aec3e30ab90f2640883c88b930bbc31d429d853a093c2d2c21304d100d601a8712821304240a081208b3f105c30245058a6a207a276c3e3115110a63638417035a10a428688b1071910ae36486d10ca6217c3638417035a095412880c9050a10ac1df86050d8910ae36386c90ae60f0c28c87f50d9d10a60d686d5050a0942211c5190d890db61a0859e86930b4c2d2880c867715d4352431f81ce0c7a197c0b30172177a18fc15d0699002600486ed0a421a7431380d510121e4c0048638847703541da850902a201443bb80ed017a01663cd85d680131ebc00480591112183c3278423076e0cbc11d858302d6172422c83310fd20d7a11dc68900b310ac0d684290ff20cea00fc7f10819002600487af1112183c327832f00b21a6c00f869906da1a7c2bc8505063e130c2a286e70e0d01663d780090c1e193c1b6869f003e17a425088470f0e08ec34c85790a36016434a423b84ea08ec1488686847709f431b866c803f1a24004c36d0f5e10a4004823b0f72035414b87a70cd215e4331400988520db43d78505085606b41a48297049e221406a801f0c52189400487ee885710a43d7860b01aa1e4c32944298f5e148c33081ad0f4618721b6c36d0f5e2224307864f0bd21a242c088c90f0e10a414d85ed057d10a63f8839588561592197c3b905e60144251816109da0c3419786e108520e521b6c7af00260d2619d861d01aa03e4329433b8f5e182c35586128477188c2bc862880b314141b64009852e09d413f827d0c221824306823b03360cec441844b0fa6221400480fd0bb60d2403f84bb0236016430f4013852e221438040098012004c3b547af8a3e18ac29187291122035407c866a8f5b161426e47a7835a093a2a4c1ad0a9110ae21580788f1f06b42a481ca8f0f059c0ab8078863f1a6c347831f0d291e0606a87b28edf0134078476b8022176a206c037081a0eca3a3c1a50f590c7e1d5831e808301040784713809a01e2387c045003a03b4130802703891c2e05985f48e0f09fc318401f835a20643bd84a10eda007c046851c8077122401d84848e0700e435a47018b0222ba37ec6cf04ea1a8a09fc6a304e618d201cc13f0072238a376c5210a461c92373c5e904ea09f437386870cda02fc117818f00c207bc0ed81d7107a01fc09546e784ea09f4343866d05221f2c22585f88d87146434f46ab835a1e8a349c1a900f1016605f840500b119e628b87388cbb004400980090bad18fe17083868c731484366461d8a461b1a2fbc19d041f0a14127407180e2083a0c6c07103190cee038833a8bdb01c43c0413980e204e22a4c0710bd904fe038813e801701c4005451d80e22392283c07111d101fe038807e836301c40d844dd80e21b9a004c071001100460388010897701c4410426780e2099a009c071002511460388638888b01c4434426180e20982206c07110cd0f3603887b6876701c43d8434d80e21e1a1a5c0710f5d0d2603887d6868f01c43c7407980e201e218fc50707c21d1a084c12102560f340844315898611ba156c6cf04fa19c212ec82b0c6901d625d876680e301d4038870f0f4e147c38985810d8501d603a86c2834314ec12e407580e21c3c03a82ad0e2501de1ab876e80eb0684142865d069201dc03a834d0aa215c418a86ab055e1b6c38581ad09110c560d0828b0d2506860d0869284bf15c436d425b82be18da0d0c0710e1e221c38981a10e161394128819d0ed611120d0c81d0cb901c618a825b0dfa15dc361865d00e214d413a861d0a8e17742a280bb02be0f4c38384b9099619e411781910c6e07c40928285039e03cc12f407180e21c4c0d086c2862b0c5438180710e2615dc361863f0db2068218ac25b0dfa01c438986c30b0618741de883084b701c438986c3034215dc2a4863f0f4201c438986c3068e0d2c1e983e10e06160c3e040718d86150432e8349068e0d2c1a6855104b6161c038861d02d60c5437e805b08a60edc1e087010dda23d420643158a36) (ReplayFast.packedGroup 6 0x1c613280090e360eb42be80670512106c35a80710c8e0f6c313407187c62022033c2650e360eb42be80a500121c24371868300e219e437480c30d6a1b3441e87390b021cec27182c50c4e019c20d8761100a165c29b8756900b16f417886a91061019e30086e30e12189c1d680090afa1ba40338805082e20c2402c7611089019e0338804908b1af42ad84fe89c7131c41d42c586aa0eb42be86e90e121b8c300850309fa08841118225058a106c446814b056a0a2c34e42c589c60b141ef86bc8187099438d80a501861a0a33cc73f04ca1c6c3418679107b15f41f0884e87030f8442240718d061b3433382650e360e0435a80710c4d20ee28b873280e3180c03886470aba20c639285058f021a72061c2710186141433c4805844a1b5a1e2c3b910c50e06132871b04e215f41c083c50e710e060528517018709c411b88050e6501ae0608115013e03f408c80c30976009c03582ba822b04541c04829857e0ae411983468eb709d413e827f0d6a1a0c32383db816602e41ed42658eb61ad411b8627017602d405e86470bae09cc36686670d3a069428d80a50e66092c0bf81830d0608bc3e68265038d1d6e3ad86268f8b0a2c400475b817a02d42eb84330c061a743338009034a154c0a3828b0f16034406f85ed0569150e28c8738879b0d1c3e2875a872b0f341ca42c3858607340c988770bad14ce14588928897011446a42c3834a0b0a0fac05d00c20d1c22585d6822f01fc1c081d7022e07d2298c4c30a610f5e29983d70a852086341827784ee216a40fc4c306ed204e2bb8308901b14d429786b505221cea2b7c3ed0add0a0614088ac9013053421f47f58c5e1c923f9c2bf05720a542f647ef87da18ba267c1a5099e103207dc0cd0c721032008c101002100ce39c827d04fe09d436686830c8e1ad40b283fd031a00cc2eb80b701f500ce03080328fdb16142a747e38702049a381c8ad050209dc381864689db1bf4156818d09da0634095812500c203fc2fa41c980a2128c0e442cb80a20ed406a85090f360b2c07642e3894a0b8a0a1c3cf02851dae00482370a7614521cdc0cf07351b7e1f4857b061117fe14b80cd04a5015615f82b702ce0d1a00ec01d00a904a608081288b77006416c4197832e05dc01d44e189c219c2293c5270ed5162625c85fe89c3135c2dd430989960a042a5412382460c220f2c1e50a010e162a583e5102d02fe27080be870301fc0eb88d2812f146436783850702002401380a502fe194c3098689016a02ec2fa81790f36037c04b81470b121f6c22a86df0d45025e04b87db0d45156e2aa855b03fe21f22a3c3e90a8d0eae0d2800c86930b4c1d5849d101e02ac058833906911d2636586cf0ce21d2435147d789a21fca3e5c5350bb91f26367867104ee1a8a2a3c5790a8d1d2626887488da715dc2a344fb82d21e1c0a3447f8a460bbc24b847e8587062c0e342c185860b0436984fb0dc50cb640b853306591f060c288be86730f7c1ea837106711d6e3ad80788f73225c23747b785ae1d32387c18310251c1e1ef87068aa70a841284217896a085c27843ef87d60fba1a5c5330aa50ce622f8470825304a4092805d0695009619c802487b706342eb42ff87b620a2008c683031a00442eb40bf88c611ea019c0bf025500be019802f05fd18fe05e863e892b139424a847a859300ac1644041817a0102373c0b7017e176a36fc477079e09ba36ec72701aa18a2163c2c1058e1b7436f433d85aa131419e434987560d220e8c4bf03a11aa61d088aa82c3128c0b046a78d521a9a2d6c5710b590e6629283988d571494373445f858e117a001c0030e1d0e3e294838e83a314f40e8431f80060c7a006c00d0d5505861dc816089ef15b427b43a38a520e8a1b6c03306d91da60b387688ddb10cc37642e986720ba2267c04b03890ffe1f584cf0a850de616082c708d903ee07f812507e60ffc00840d781ae03ec051433d867a0de23d8c7a704c203ba3d7c04b01e11ea616182c708f50e8e1b183a311e5154e1ed854683bb0e4424b82ef0aa6120208ec1dd064a04723c4c4cb1159009601282e68e8f051c309470b840a11f22ddc4db0ce50b662dd82d883b7135c0ed81f08e0f0b541bd435387be0d4c22147018a7210542ac46ed911e187a373c4e510fd051e0a386888dbb1264238458f8156163a354c3450686156a2f8c193031617e224dc0b50d5111de13485f104dd0b8e1718476873313941cc42fd89360b4c17e46a78d7a21f42ab468d81561a322f8c1410209004607f88ed0021171e176847e8617171c015830a85d3009417444ed81721c2a214c0810db9051e0a386d0873311f4285874a828f1b243298147073217c42b984290d9e15cc27686ed0c6913b6366852f0ae6194c0a387010dcd0b2e3bb80bd05950e6632981470be215cc1cc84298e0e1b1c1d38428873315cc32981470d9a0e6436386a70c6a15cc20b83a707221afc27686c50e8e03243b5c87107191d1e028879b01da1ddc354c0bd0be91a9e2b98417074e0e4435f80510d4e032430284228723125c17783908d4f1aa43cd80ed017217d21ccc14701aa205438081510c6a0144077814b0a320e643628413075a1a9a247c48f0d951c4e0d684a10eda1ea2383c1ad01aa205440c87a70f361c3c1654701811602cc38042df80a20b7c252830a891f)) (q (ReplayFast.packedGroup 6 0x1b343018445113d00ce39c800b0e5a189c366816b0c06016435a80330d06114434e403380161cb4366862702d6004402d816f0342073c39d80331199073e2c1842708a9068636686030bda199a0b7c00b0e5a189c366816b0c06046c34184cb0066002c39686270d9a05ac2a287dd101a175439d40598a6a2084005872d0c4e1b340b58603072e199a019c00b0e5a05bc39c803300b21c6a0b7c00b0e5a1b342c281a10ccd00460b780110ccd016602d827d04fe09d4341864700b21ad2008c6cd0c4e002c39681a10b0a112439c875b0021068631386cd00161cb40b58603057e0ae42f6822f051e1a0c13886b482df1b34005872d0c4e199c1de871b0c0605ac0b78739072e1a0c34e84cb0e061cec2c188ae82df002c39686270cce1a741de871b0d9a05ac301858502221ad411b85070c8e02bc125800b0e5a189c34e86030d9a05ac3d68683030620ea088c055057208d41a3405980161cb431386cd02d60f6c02c812a818314d413b406784fa1e22005c6270d3a002c1e987090dc6180c2be86cd0cce044439c805b0e3608ec17a8725074e05bc03386f510de0d543d0844301821ad40a584510d0505be2be800b07a61ccc39f84c30f72090c43a41118d9a0444009873a8223180c366866702221bd40948725074e15f400583d300121b8c300841702de0324302871b080e100c1fa86470cba12a41c6843d087e14341b4814d111607520b7c6030d9a199c094872500a2002c1e987850f0e03a407780a506fe18bc38d412980a203541e287850f0d0446366857d00160f4c17d83550762054421e841302221cec20b883f0e49044614b8110810311443e9878680eb0df41c180f080e30a2c1344059831a180c0fa40118c0609fc13a827d02de191a005c05900ea191c00583a70762189c39286f50cce03cc366400b8afa002c39f80750c8e1ccc21980110a821b3431386670d3a057c038868304fa060c3eb4071845e1e42008c0110a861c6a008c00b0e7e1ccc008807107be0cf2038c00b0e661cfc03a8647029e1ce4040801100e206040c286e90e121b8c300812906ee163c2c9412980ea191c39c8009086615443a3817f00161ccc0c186830cce08bc3ff8181030a016430182d308d611a437a81a109ae197409486b50ed60d8c31380f30e49068603a8647001210cc2a8874700161cfc2be87090dc6180c300875903e20f340e786b50a760a1c144823f0cae0b3a079c15f00a20ee4078407180121ba421985510e8e1c24371880f0ba20b4c2de82f100e21aa4392401180161ccc39f814f0e7201d43238081001210cc2a8874700b21c243018601015602c4313815f024a04ac079813100220dbc19c837305aa117c237876b098e05be35a8683106e0f32008c0f30e6609240c182410d06199c030806304b6004414281a10d69053e2be83e1098620d40a740818e760204366414f87c214c203ac00b0e7e1ccc02c816f0e360eb41f180af0d9a1a3431788110dd20cf439286f500ea1cec31387330e7e231439c85810afa0ee413283b90e661c2437186030c02052c0a6814f03fe07ec3b7839483ff01a4195876680eb0eb405783e3001215f440886f50c5e1c9419e86e9104a1c2437186010c4e0ee4161814d029e0b1435e84390a02155c27e81ff00e90b0e2be8265887e104c43d869c82df002c39988c50a85045626183e9110103062be84cb0a0613f4111827d07ae12f43ee854b07ca165c275406b8f0e039c3c24067877e0b7a005c00b0a361c6a005c66700b20dac03386470866180c31386cd0d3a057c005806b00a2012c1e1844501d603442f6889280d7002c0af860301d203c406883c30bda1294161406780b20f8c05786cd0c4e199c34e87f50017180c06a87690f361e143c3800b01d201142eb405984ca019c02c848b0d9a1cfc4378667032208bc03580c1018701440e6406b80b2199c033873f04ca1c6c366857d0c06145c39c8397088e045435a40598cce01ac39d82650e36016432380c10aba1b3439280c30a0a1ad2061c57d0db21ce4040c0130d390166035873b04ca1c6c1d68067014a01643928363104e1ce431386cd045e160445c406b84ca1c6c1d6857d0186105c392808100d6110c1f186470cce0166313869d01aa02cc05c805880e3203c34e82d30dea199c313815f10d501ae1328009086615443a380670afa1c6c1d6807100d61ce406184170e4a029437487090dc618041ab84350d1a05bc35a828703aa01a441d832b8f821d020b7c69d0f02189a035c71b075a15f400484330aa21d1c05286030a820f840c387a10b0e1d6c35a806b03361a72040c2650e360eb4004857d014a030c21b837b0d1a10e403886e900ce1c2437186010c4e10ec32383db017202cc35a85d7050e1e840b7811f0e72020428b86d70a021ccc255832b0f6d10ee132871b075a029400480c3086e0dec412814b00e210cc2a887470dd2019c0a7800903c615f438486e30c02199c31b82850aae13a435e85af06561b5a061c07104ca002421985510e8e1c6c1d680a50afa1ba403387090dc618043b080c302960b1431386670876053c323443b80120f6c35a853b0ab20a1431b42c58d7a15542ad882508761402061c57d04ca1c6c1d680090ec201c421985510e8e029437486e30c0210fc22083e306ae191c35e85550a761ad434e80390ccd) (ReplayFast.packedGroup 6 0xe162138004868b1084002434387fa00121a0c40100090cfe1de800485fb0fec002429f8afe0012146c583000905960b280048343161400241498776001200fc01f01f61bac11d861b00a21b041628690828f090c0d040fb8cb60a3400286c1028e1bec30d829f0e1a1e7c33b814901f61c3c38240fb853e03ea0a4c4c702910a7e360828d000a186c0b581470df6196c2bb82fd072e132c33b41498a2e1c120a3c14709720bf42bb8148828f1b0424f828d000a051c28c870d0aee1d520a3c14709861c341fd87ec851b0a3437d829f028d0bf624f8754853f0a3437d8345067e12742be84fd09860522146c3b106820cfc14682fd0e090a3607d83b107c215e43ef41498a321c320a3c51b0e0903ee28b870c803f051c388865b0c361a443608297003e1b0430d81470e221a4414b80fb0a2200242c180050292201c37f414986860d041d3838a828f03ec2858343068a00242b8855481f700242498341068a11ea07bc4c1070901fe2098148808309fc42140158862055403f8395051a0ada002c6630c461a6436480f70c860104004829f01f60f740af8533056a00141be8015034a168a07dc0cd016618e407d80790c3a0a4c0a3429f87ba03dc3218041001201cc0a980d1063e106c00a829f01f61e5c0a3441b81a206243c584cf052a051a1eec041045e1b2213cc231045201e207bc6230d321b24020822f04f21cac0c8831d01ee15dc1cb851b0e2d0c7620181a910061e1213cc62301ee1a64020822f0aee09e4398829707ba177429a86b1063a0dfa1eec27f01ed09e607b85410aa2233c2c38279118e1ac218ec4350aa50426453812a800b001405c806102110b663fe81f2803312642bb85450a1611b4237854b063a0f7400c83ed05b107260d381c884ef14d42bb8276823b059c3d74071823a01c2020c67f0082106a23bc56b04fa1e92167c23b00a20b12020c6230d3219fc02082cf019a198c23b847f0e560cac23c82f488ff03dc0d6827d0d92238c3e586b088f301440b942cf80820b3c34c447781aa0b3e33182cf052e1b22020c6c901ee15dc34c862308ee19fc07b827d0996198c14b880101ee152c22686b10aa600e420685ff086a190c00a83ed0e2e0efc02044778c461a6407b867f04fa1bc423c85690d92132c24187210a8a113428586b108ee11fa241c0f70f02164223cc6990c46198c36482970fe20dda23bc19d0aa5106e07b84cb04fa22b4398426784ce0e540f480fd083511a6121839a81ef1cbc28c80f688930b34223c1830ef111161fa82b48597100c07742638596016428440f781ee1b22105c34704d504e61458269033600cc463820b027103de22486230cc603dc1fa869905e60a54068824f0f56111439840f78d32015435882371172190c07b8717015e098c15e8285052e1cc412f844684c7100c3c281a901ca07140bf824a81ef09cc02a86b0800308dc05880af0156000407b82628893198c31186990ad21b243978763088e1c5c00484490e4212b41b184510de20144222845f03961294395845d11b61dac33f80810d61117e158825707e91116397819d06261112228c4e509260bbc44d820e88931e0435886db050a201a223c6c90e2e1a640d881ad02ce012c12a82c501aa08fc11d872107861cac37880f105a62132222c5170e5511060d681c88877034403c443990da094221bc58f0162117a21ac5a50805063611a8858801f003c0ec818d08ed00ce01987f2822300cc0884129806604a2040c033010101ae019806a886300cc41441178066045a20dc0330fc5101e01984fa859300cc1644055806601521cbc033072d0cf6019833c861b00cc18642f380660bca201c0330f0d0b1601982c487eb00cc2f64139806604e21edc0330a390f36019850680ff00cc03f41b1806606c21d9c03309b9040e0198102872b00cc25d432180660c821c7c0330f290e0e019874484cf00cc133431780660c5a1bfc03308a1046e019811a86fb00cc2224261806609821bbc03307650da601984f4868f00cc1a34079806601e21afc57907c2152a1abc41b025e10fa107c2ef092e13941c780c90ae2083c355421787da02bc13f850f0495065e0cb8268842311e4108419788f2085a005c197001507260e4800a858311e4160433d8f62002a19ac81d00150cae473800a842711e410942f58e26002a179c54900150b7e3b2800a859f1e9c005416182c2002a162c78f001503e607c800a807700ec005417b88f205ea161c77b00150a3e3b6800a84cb1b9400541b18362002a12dc5c1001509263fb800a835706ac00541a7834e002a121c2f300150906277800a835b06b4005423f8942002a11dc4a3001507ee23c84f2836711e40d941f588f213c20dac479036907c6244800a839f121400541a1890e002a0b7c4830015054623c8430828711e439f409f88f20bd2036c479094d016623c8150806f0cd41af4033806e17a2008c09f0285002e333869d0c4e1b34008856900161cb40b586030fe50046005872d0d9a00442c2862702d6180c34e87f30ccd0046019871b0e72189c02c81a10d3a199c00880a5016a02f42eb806d034a1b3431386030516111435a804b038a05fc3ed406d8c4e00cc38d80bd016a20042eb401180161cb4366862702d61a7433380110c0603ac07880cd009601142eb84451001016634e806d0c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x194183834f0596032403a87a30afa0b7406385df0562170a063c57d024605fc005818906060a1414580c704be131c34284218a421394277425f8e6e097c35940c78b36031c39b430382ce0ad216ec37d06c2200418b4075801604a404f83bf060e0d6c1be825080cb144c1df84a50252048c0dd81c3059a0b2418182dd02f2062403a8065052e2002032c1290016048c0bf857d00ca059c201837d043e137c134877f0e6e1c8c35983258a762192032c43d017601940c682ce85f3236c33e4075801605ac27d88c300ea02ec1f9840100ca0a3417c818d064a0df403c8151043d014e0058123018204a4252802b03761c5438c80530841020617c840080a7048c0bf800b0afa166c45b84c70e3a19ec04081890d5a179400980cd0e3e014c12744218016048c0608129094a00ac0b5831d019a17940c484f48057027c0158027031e13d4198c3bf084213ec08e830706620d8227ac71911b619ea060c1230376002c06084f50a0a048c005850d0bc913d600580cd049e1e4c142828b0e3e083e12f86ac8183002c02c81230376070c28484f10a0e083c27a83210b860a5c036824f11c6064406887710b7213e42b48581018217ea27cc2970aca0af417b816a841f141c278800b00b2142427c8123041e14342ef420f8016048c0dd83a9041d14360c5806c8a0f002c0918505832601b227dc16b067e03c227cc1230dde13c427a85b50326125a27ac1230316125a278c0cd016a11f224bc06d00150b2e3c282ca88fb1e1420180e88373048c0dc804b06fa093a222c49309ca16b4285847c863b01441e080ee8247048c18e8032881b17dc2e14399892615f41cc431d89820c72162c3a905de125c290884082470b140d4840d024510ae12682b48247048c16281a9080603bc025837d06ed103620180d1049a11121c8c403023a10ec075432f80960b3e1be82b4858b117c16281c4837b15a40de86f703420ac61d384170a4d06f61d482cf07220682091c06b073e15a40058123076e0a341e0833f034206f415a828506fa0a2c02581c5039a0694126848b01d2029416782f3065e0ac437783490e3d0cbe3be84a085631fbc15886ab0c950bce39486db0d5d0ac63f785c8837b08d41588376824701ac005812305e60fd411a845f01a2103410681a5037a03a41e180bd037d0bce005812300d60ad41be829700960c8c0e6851700d906fe02c850905e5048e0058129013e0efc028806b073e15a4215822107ea08d422f80d1081a06740d281bf01d2029427887290e2a0cbc24984e50c82048c1f1880a89e3002c2498569073110ae1df812900a2002c0358569056a030c0e2837d052e093424584a5033a06943b4842b07330e6438f84a109e110ae215872889e7130c43a44f18aba192a275c39908570c4c3914399882e0e620eec1a103b90bce05a85df0b6a0e442e141dd900e0e7c2b48793049e0c8c0ce833f0e3e1c7437787150a5e07742d642cf8e7a1bdc1a48726858b012c1be831d0569002e0d682f300160b140e2400b80160b1602581b0801706c40b382c509160bd40bf81ad066a1fe4142829709d6062400584df059e146421544e38e6a1f6c359442b80660024162848b05ea12ac2b48323067e03c405284e309de1ae43ed873c859f12ac16784f5001210ac27984ef8aae1fec29d88ca88571cdc35984ef085513ae0d687f9066a0a5c0048255019a0a140d8816700de0b1424582f502fe0bcc25582cf09d6009c011818f008603c41a784f109be10b418d835d067e13d427e84f90e6e10ac35944f9801213cc26385570a7619ba27ac4ef0ae213ce37c871f0b561a12278c1ad007513be2b88736862b0c5439e86dd0e3a1adc29d8363046e1452275c383085a00ea271c7350d66030434044dd82d2056403c44cf813e0bd2002c16906b600120d3c1a7028d0d661e08358898308b42014083810610fa25dc5190cbd10f602883bf01e1020e041843c890f0684019848702b60fd415b44ad8af62122255c1ad11c512a616a8482841b0df443c83da836b08340da44a78932207a251c3c501aa101c1a640d7819a02cc31c80d700f1128605c80b30b850bd607c80cd05e9125606880e8891315dc26584fe8503132c1404391875215cc20b8390890f0df40b68032828b05141fd445b82b605b403c43f187e2116c2e5441b81aa05ac077804d06fa201a07bc3cf0835007e00f80f6865b007c1964019803e006221bc01f086d07fe00f81fe890b007c3a74339803e0ce2241c01f0e99047e00f811e88ff007c2d74329803e0ca223dc01f0ecd11e600f84f888d3007c2e8445b803e163222cc01f0b2d115e00f882c88ab007c2ce4453803e205a034c01f00d106ce0bb81b288a30cac0d6881902e5113e0d682de886b0d6c1834187875a15e41f081868867147c2aa401f803e196a0eec52503b900662618018872314941c843498a4a114207dc0fb069110c63e48748885f131c38744278a4a1252212c3b908d106360b3818c880f01bc2034421877e18fa1e1c43307850d86219836086bb10cc1ae441b886610ba17bc43305ed001622c80048803114c00243fd88ae00121fdc45500090fce22d800482d305a4002416d82da00120acc1590009056e0ad800487bb0fcc002416b82d600121dbc3b700090f061e08004877b113c002435b86b600121ddc4250009) (ReplayFast.packedGroup 6 0x140c10084fc826712940c880c2822f016c25782670972045c08d41298322010a091c57d03aa13f2088c46303a1041e22781ad0871040e24f84ac81ab1064099404d81aa094c3c984a3009a0df207cc88b0106115207bc3b300850396318800b0c11038e0218059045e1622043c01301bd01c628b8139051609440ce80130956050c2b4848700e213ac06f40718516066c12881a9027200e43e283db081e08d40ba82b5020a01c40438103031e15340fc40df801618aa06bc4150fa9032e1ea8372818f12ec33440b586e60d9c1b2848280fb081c3854031840a00c201fc07d007d028e0528202813f1a3c0058658812b08943f0409389ca0c92048c65f0d8a187c045c00b0d29015602a84c1022102160ad8369056d007e261845d116e152c1eb846d07ca16ec00f40758926181a037c4df0fcd01b629a86d280b313fc02c84fc80d71fec2ee4043808619b2032c46908a900b61b183c100de0134016875301e1017e0b583c108360ae415f8297052a0df404a800507960fca01ac1ad047600d202cc08508fd010e021867080a708ec0d3404380861932022c3630742105c13240438016183201ac29506fa0fd441c402d80f200d40b4843501de0bb4258402b8832032c302402988b2107a013c04b02d203ba001c05301aa03e40058053005a03543cd802b0bea02e431a80bd0d8a000c1db83e3073e009c35f8059073a104c2be86a48007002c02980d50f3600ac2fa8027100e000c0d680591029009e0168029004e011406a800b078a0ee402186cb00921294171826101220c3c30e833306c20562021c045078a00b401481610772009c00480d508ba201c022800304c204f40ce81a9039a01e424580930b8e0c1a015c0530016002406a881902ea06740d6802b00a20f141dc834d04c20e6c04982ed091e12940e68475061d00ae0058053005a02d436280b30c6a20640d680a500561afc02c8815076e061c1e486ce805b03543cd800b005a17d440c8175011606a40d683b900b2017a016c0d5008a03a4016806f069900b600580d5063e18d400580d5008a03b41da86c5015e0ee41db80e9001200ac3fc8807069a098420380870f7e010c0c9802d059a1dd2021c6a3046e1b2c125817f030600b4338804305c9017e04583b701aa035c05188dd02820f3c07b87bf020d00ae06a800b00561a8c40387bf04aa0a14368819d00ca06b2015c0d50f36002c12c8271027e19c4015863b0be9014e00586c680870c6c19b805f05b100ae3fc81a901ad008e11485cc8017048c00581c103720394197400b80861fe402180c107ea00ac0918023059603240668053075a01ac00580a5004e0c842ef83630b3e209c2e185fb0b0213e2005c06b0056014c01182cb019a048c078815f0016064c2ef855d0ba5002e011811d01e2057c0a5839102460b2c066806b059200ac02983ad0016027c02180c107ea072c0368307069e0d8418c831b062e04140c7807509f216042b4844307c60f8432440758526054410f820b03bd01ae02980230016027c02180c107ea00ac1b58123000e05e40c5806b00ea0e4408e829311b2087c0a8831b05d60d841834075808603041fa81cb0246062c0c4802b00a6008c16580cd09160dac005817f01be21cc15a8533050a0a5c12f857d08421a4a035c1230316010c06083f5092e072a029c02300a601ac0b5803280d700ac02180c107ea072c091816b01e20b2c066836b10e614cc0c580a50916002c290817f03420a34271845d0629014e091802302d603c401382cb019a002c04f804301820fd4015817f0592177c02985cf092216d4183835b059d014e01583a50246009c06680c9008603041fa81cb00161484252885d0b69008e0218053113a008a029c12303160624035804301820fd40e5800b00da0f0415a8285052e0a2c12f857d05e61714349402380d6010c06083f50396002c0918053059e064c011830500d9014e02180c107ea0c84029856909f215c42e140538bbe01ac1cf804301820fd40e5848b0056002c290812300a60324071885105de16d425283590332173c0a7859f0bf6170c2c083b280a7002c1278285052e0a2c2e186db0ee1010e09181a9036e100c21580528047008c0214053834a0674005847d014a014c142829700ea01942504075850a0674005806505160a5c091817f0c961f1c35c40658a421112029c1230352100c475402b80a61e0c20180c700ca00ac2f280cd08fa03bc3c9812900ea093a094c71f00160a14145820e80eb048c0db819d0f26002c40382bd0e2a0e6418e81dc8057014c03287830806048c0058193004e008c23e839101a203541fa80790396010c12687f1077a00ac1e14065818e1e0c20181230016098c03280750326009c011818f08fa13ec06480d107ea01e40e58043033a09343f8812906ba0c6418d82f703ea159a094c12905f21c8a094c2c50cea1bcc37c84770379031e09181770f6a0fd4060c29504ad01d603a833f00ca13c4005826302460e0c2ef80c1036e084422f8799081903060328075067e072c0ce84f10016098c2ef85b5058a032423e8793037d01d603284f10016098c3c184030596230c06483f50f6a072c2da85df033a0b12032c00b04c6027c278878308060efc2d388c3071e0fd43da40538016048c24581c30376030409484a5013e00ac02983bf0a26)) (q (ReplayFast.packedGroup 6 0x99e03180d88093095c024824e84cb083433940b3817202cc2fa412186ee042e1168078818b042c062410582160412072c12101c9049e09380e484c70d04072426187ba03920a9c15301c905560aa80e480bb0174072406180c2039205cc0b901c9058e0b180e482bb0574072415f82be0392059c0b301c902de05b80e480c7018c072425f880a039212ec40901c9040608080e48233046407240fd81fa039207fc0ff01c9096e2a882ae84b3154421640df8ace037a12bc56101bd093e2b280de849b158c06f4243870a037a120c28d01bd08f615180de84670a9406f42318536037a117c29901bd08b615380de84570aa406f42298482037a10fc29101bd087614b80de84370a8406f42198b02037a016c4dd005901d62be8074810302041f9421787520d220f9c52903e504f61f5813c829f0eb40a741c189da0972065c49f038102261b280ca800b0f040024037811200da109c00306560e240b94211868a037a00bc3e10af6215425e81df065a005c16d400d877e0032107c00b0d35045e2bc852f064e045a034c3d500d1020614f8080822f045c072412b82560392092c12501c908361fc80e4840f0fdc0724205876e0eec3f5420185a60b5416b847883f3140424481f883eb14bc0fa41f986aa1bda0f6c1ed0d9d07de46d86ca83eb132c25741f385de21020f7c3ed102507ae3df80de83d308740f841b7830606da0b0c1610d2d07963dd80e483c703cc15f413780fa04dc02c40bb817603920efc4c907ca21d20eec3c100a2230c016402990a20fbc1a5802883b70d0c07241d980060e241e08051099e0c320ebc4dd01e203ac025843a834f230c0d340df8cd61a8406f86d083a30eb405786e883870d44280416582ca03920e0c35507620c02021c0f3008503960728634837f14f430b41358a1614fc2548470805b00b403c4029826a00a20dec55106450396072862c837703dc2018293021a0ada0dcc0130c5106de2688216835f000c34b41338bb2179c2f7800b0bc102a61b380a906e902d63a08473101e11c4262833908c202d2021c1330085045e08b80428047008c021400f801e010a0d3c2790085068e12d804283330eac021419383c610c20c8c1db0085063e0f182ac831312dc021417182e2010a0bcc833008505de2fe804282eb18dc021415b872a010a0acc63d0085055e1bf80428237046c02141519106010a098c7cd0085048e0f187d080bb0174021411383d6010a088c1e9008504361158042821308a4021410789ae010a07cc4d500850186030804281eb076402140f3845e010a077c1f7008503b60f9804280c7018c02140e389b2010a06dc4db008503660fc8042819f063c02140bd8312010a04cc2310085014e1198042809f0a2c1094049843a07d201cc3970085007e0eb8042802b07bc021400d884a090c028823b00a60052004c3a707620eb41cf80090072021c01e86970d2a1a3c3278051001a090c11d8053084a00562d3838e801b00241cf83ad07620e9c01c8087007a193c34780510d2a1a5c00a800d05c202f428d851901e203b4460869b0d3e100c1fa80990086063c0e2821b04320cc446883930ace1a82006c009073e0eb41d883a70072021c01e86970d2a1a3c32780150a5614b400680d3019e17e4043803d0d1e01441fa87b5094a1a6c34586950a32007c34f400d80a203bc3bb840302ae17e411681a30f6a0034252804311b61a6a01ec0030cc2013432c4039802a0ec430c86130e86183c30580130c5200f430880390f660a2c30480db01b220041f483f50bb601242798624807b183c3a180130c520ec430c83ad0c3e14ac01e86d90c1100f630780130c52184c30582c3009e010c01e8099830622da027c04f0dce08340b1805d0211013e40081a5041a0a54027800c802b0e9c1d680150132031e314809d8026183a04cc0c70006020e361869480e3000c33087810ca100561d383b104ea09f413f80710086020c00a80878d12000c3294015802a000c07286970d1e02ec07940158c5a19840d780150ca1020e13f82750c26183c308860b00721822038c3a7075a1ab436286ed0e2a1e0434a406986ca105429c83110a3e15d42aa84e902620d5c07c86e9019601c4041843f00d216542d08017021a02643a8823d01e901c61d8833a80cb14dc3f2403d8a361892010c0ef013a03c200dc11f06a5004e09f85d90c2a002430985190c3e15f430580710c22004c0108151003618ac29d82870512041c3128335050a0df4380807b00c9006e28c861f0c26182c00980710c2216041e6801a8043184c3058087027e15f428c861f0926004c309860b00e2184400485d90c2a14ec143828909ca024c36d874b01ae188414281751002176c010811103aa048c28084cd044a178a010c0710c221764071801b8c1202bc3e340138c26182c0388611027e15f428c861f0dda00242ec861502fe004c2498087050e0a2427280930db6035c310828502ea20042ed803d0086016411784b901c60ad401081f90c12052c00d83e3015e09cc089403d892615f408881d503ca048a009c0710c2204fc01e80130c5500f60a8853b0079054624f80350c3100f60d6817f0afa002408386250306010c11781c7038a08ec01e861905a6208a049c57d0125050e1be82b6827f183c30984870c1500d601a8334827b0b5442983fe8273) (ReplayFast.packedGroup 6 0x142b8813d024e131c3fd8045028e1b1a006c16b001a0c740a2802680c7057c037402b87be134c0444009843a03cc3d984ab03360ad409d80f5079e028408240058056001409388c50011007e4628126801300ac004801f000a049c04e80630c1603cc05388f10c21029e10f820b0569018e26188f102be029c0318651043e050415a86590442040a031c15f00c5029e32f86ad043e05d2031c175017601bc0d2806306ba01740c6409d824e00ac002813d029d026611d80c280f308740ba815502c608f403c402b803e00ac04e801f001208640dd864f0432078c0bc81670349022e005869e80d703cc0be405982aa0962015c0810c5100260048127030600ac31484d104fa04f4035402b8012049c0c1801f027a131c3fd808104fa1772004c02b003e086413d813d024e060c00284c70afa00240998203015e02b405382c7088e11bc04a846103c201640a6810f08aa088c0f340598132016203dc08b0cbd00ae04e801f0056057c327821d00f5026e10f809a8173087c15a407b84320ae203ac8db024d01be05d843c8057057c10c82b9046a05f200fc61300561464093801f0306194c00286c5027a131c2be85ab0d7e014446d823b0d1206b40e5806f039d00ae00f81270d9e1264263818f030601aa00fc01f0056108a02cc3e70b6d00ae00283ad024e12642be86bb0bde007c329861304d61a2404383630aba00fc35f8051017a117405c86a3046e06fc28a853f01c2039c11e80df0056060403d859b0f3a092c262837100ea016206fc2d7030a1dfa03dc07d09ce067c0e981fd041101d609684190fb1016623d81d500f6110c03c814b092900ae1b183ad0afa126422e82370a2a14fc0df80f102fe091c01187070ee60ca4241846b0b6200ac03a81fd044e016403d842909be01e4209822b01bd03c611b824b015604d2073c2450c5e0f4c078823d01ce03a409580d104a9038605980e10f35032e0ae815300f102f60d6889d017a110201fc8bb016200fa044c2d510c100fe1d684990afa0b4c07d858f0112032c0c087c10b1612142cc803e81330d54446825d09f9007e0028127003e194a016c151024d007e0b686c50d9e15e408a86130176130c24c8579089a1a8c016801f02d2018c04c805d07a6081c0bb8897031105b636781518932053a05cc00f02a202cc05c8169805a099a0a0c0bb077e00b43b7801e805b057400f4005800a00b4042c24102da06941208085049904f624c8126820f04f41fa8243020d04f61208048824309dc308410b84ee1a1a008c05d04ca00440954085810a0ae2083c241049d03762268650810307dc34f402d8c160014120816b005a193a024c165057500de120816b005b087415c402780a20f0406e831c800713740ee8002800b184c329826d000900660f28196800b1b14329868900060e941b1802d024e006436780050ec609ac01388db0465009e00183c10826090c1c680c9063a009c11684dc805b049c00286c5085e1afa00cc6c50ca609ac0028541003215a409e86bf0d12021c1d2819311c207ac068802c8033049c00285410d8a194c3448019036e01441e081e506b2230c0f680b307e620041ad810a803304f435f400580321b3c21180190d9e1d8c34486130462194c09380490d7e00dc12780050456042a01bc0190d9e184c09386530d1208c402486bf078200dc05783a50712090c1088107024205a41ad8080820f0f4c40d4049917a00de3b1826303ca153c270810704220f440248257049e0fec1fe8101028208a41e08037055604ac0d685f284db0cfc344809704d9006600c86530d12184c04b833f04db075c11ec1a9047903b63fe80ec84d7148c04340198d8a09ac13f86bb024e04f400c426b8d8a194c0d3c6890c26079409e85770d7e046c1e08051034d08ce12b824f000a08a41158078827f04fc314401f803e08cc03c42678256007c119825484bf0a2c0ba88e108b50946019821d10f2116a10dc0d102b5026e470826b02c6026a0f9c21b03d60944064819d03e508be1208165043a08ba107c1650482087c15c415184360542105c16302aa007c03c41db81fa04420cbc1db067e02ec0cb4127841e1b2a00dc28506fa01ec00d86a682270404105811281b7036c1334113820209940938347022609b2105c1630415083e312820f0cc9018e12f8063025509ae10580fd00f1050e07b815502c6056c0a1425982c601e20b6c16d0fd108d611a81a4847b08b412842338466096200fc23d003d096607e826a84ab017403c4231810e184a117c2bd07ea090c12740e781ce05741a640f181e223040ae8120842f157438e4215843a090415e41f7801619a20dac1b50d3d007e00f8268836b1b3c0058628800f001c45281b50895065e0cb82e9025507c602581a5846208bc03c4027804e18720bec15f057d025e24d81a5012e038412a4097812e07dc35f4097893606940438389012e0bec0b9826f042e0cd40f8817d042a12d412c426f89360694128821b0d4609dc3e741f7812e146c0fb8440842f085c04340e181a203840cc413d8d960b4c1d784c30aee12742f784a7027a0bfc21b846c84cb01740934111824e044413641978176076c1c340f58436065c132400f81ea003c080826e84cb086c06f425d89be104c12b40ff81fe17d205cc25d04c9011e02380b901e102f605e80cf0be9))) (q (q (ReplayFast.packedGroup 6 0x1a7a044c00d0d2a1a7c2af8275022e1a1a031c043001a017c079806900c60b9a041c02501b1015e0d58056802f09f426585770025001e016803d0f1900060038000800b001400b407d8426000203ac1d9000101c609480008087010c000406983460002032c2f50001018e225800080c31144000405f847e000202bc2df000101561248000808b17c4000403f851e000201ec0f9000100ee0c58000805b038c000402b8a2e0002011c4a50001007e000823f025203cc0e681f10579006e13b86a28027151429a8650801f087c083400d8a360002002c46700030004007800500f61b12002c00d001e004c005800500a9004e00286c2801f183c00281b8801b1f3c002c00f003e000400686c50a32001400686cf0a5e003c2b980130c26235c0434013801a003c32980050d9e14bc0098573035a006c0438389082e10cc26f803a8037003430940138d120036000801b001a004c00584ba801b006c006800f000a06f40a1401b8036146400086948037183c002800d001e193c0de806a8003001428f8127001e0eb42b9849900020f8c03b87c301520744057855d0e0e0dd4412851106ae006c09986bd03fe155c143807d00ae08c403884ab0c15006e09384990002003c00285730a3e0eb41f180af104a0d5c1bd82cd06ea1444383855d1022074403b87c3015204cc35e81ff0aae01f430780450d1d00060008005024e003c006813300361aec3298613010e00fc2cf86bf0192014401186a3012602f2011c159053a02cc06580e88037000401181b9001a000400281330a3e049c00783ad0ae6057c00581570caa194403482870512006c15a805302b603040ce83130361000634480050a3e049c00783ad0ae61264099800d005614ec14382890d1601a4016817f0302183c327815f02ea0a1436d80650ab200f42058000805b0014093800f075a15cc24c813300561a2c016800d0c9e203c30782cd05a6057c0ba809f050a1b6c4778160805b003c1d6812709320014034853b0a3e02ac05882470e820dbc10080b4805704cc006802b005a017c0bf86870c9e03cc0c880db0dc20834080860f02be05d4132834680bf049c00783ad09321ba4383875d004600343a0880f08a6115c16b82390b660a0c125402d8266091c307815f024e003c1d68499058e02c405580a5001a02d432782d302ea1a3c343834700ba04743b4864501c900ae34f8023805a003a00cc1db02b5003e00c8091004600340158653034e001401586530046147c093800d0d9e15c413186130d1208c40f2800f07120d8c351853b0ed611740d680e1007604ac26f805d0aae0a141bb400f801e02cc02f402b800a00ac2b5802302ca003409384c3112a0f4c030811b11e2014c0ad865101fa0d1c0884061805600142b5802302ca003401c402b80460594006806100de04fa011c02b0046006403d861e805700ac031813e80e7094c10d82b480c700ac006802300c601be0b5800b0cd2068407b406382d60186327806f0d3d00f607980988047194c002861300321b1428f8127001a1a2404380af074a22ec35f8051000601cc011819902fe033c3e385f50d4603343de402b800a15bc09340198032194c0938019005600140b5800d0a3219a42b684c30c9e055c06e402b8c16006600c802b024e01842618541000a00f403186fd1159018e01e805102920034031809702b2144c0eb85f5019e008a031c03d0d1101863e7803d80c601d4002852f0566049a015c613027e01843078127098600640a4800d000a22b4478889504fe17ac1e9803d00550186006825f0c1d00660308019024e1f3c002852f0a820cfc344809703ae177447086fc80330184093801900ea130c002827f115901d6006816b011601be0d081e280c304fc002856d024e130c006860f0c26097c226861080bf04ac092806101fd00f609380050a3e12642b684c30a5e003422e84e50efa04dc3a5402b82ca05d40d6837d00ba05c4008812b080202dc04781310ee1009e0f281c08003163c002853b001a049c0008707101e0614241400d801a001423b8126801b0034013813f004e049c0c185ab005601ec02f8027024e060c2d5802b0d8601ea015c2fb000a049c32986c50d12025c043833f03ae0e2424681a902e607a419a4027824e00142b8851f030604f426383b106aa1fec1bc84470e82025409c82d106aa04cc2f1888d025e047c1ec847a801b009c015800d0d7e1964347800b027d0036093800d007a04fc03d805f8016015628c8668807b049c36786530d8a0bf40a48613012e11241c3400d8d12193c34f869503420bf40a488db001a183a015c027027e00ac04f86be805704fc0158075007a002c33481a100bd00f63098653047606b41b580050a3e021c22083c100a20e9418581cb05da12c419e402b824e04f426386890c9e1a7c09f81a1030605ac02a83590246028a013c02700561bdc32c868f0016004a015c027000a147c09384c70306166c015806f007a020c009866905861c9a01ec03d010501be09384c7000a15c40c1859b027a147c20b83a70ff610cc27486d508de0254288838b01aa0db2015c0c7024e04f40c184c7000a0eb42378461088e0b5c166874106f200ac2cd813300d211a424185bd01560bc410186a904e201c4022c1610c9d009e35f8653024e131c0c1859b0d9e08ec34481ad0846) (ReplayFast.packedGroup 5 0x64012c2410c1e09443054019803201040074019801a003c009c3ed0c3d004600880190025008602780068023001c00780110042002c13f8327043a151c29a865111c605ec13440218c9e003c00886df008500660088019000e1484026869e8033004400385210032013432740198af2003c1f483090085004e393800f001a085a008c629001a003c30f827f105e061a007c00f0cd2003c045802c801f009401685770022132c007800b04fa22b41078012801f004426583c102ca003c327827d00b6008c0288021008a030c1fa88ad048609041fd400f801e0046003857707820594021800d0cbe046c00c805b021a014c0ad8651002209d429a88ad0c9e12e41be80c101a205ec0d980eb01de1d2c08c807e805b18a4012860f007609f43058789045d003e327827d0aee132c4568545001e14d400686ac804b00940168047107a07dc012802d008e20f434f4047804a010c327802502be050c0de821d00e500fe2088650807b00644254039801a197a012c629004a00ec01c83e104fa01b4308403b8c1e182c01180f300e2071c2df81a906fa01640ba40398c1e182c019c09b11c201640de8032806b088405c4025801a187a003c02b000e009401c80350ca500e603e805100c900d60128007001600e401d86690016003401a803d006d00d613f800d00f602bc0c3816b006a085201dc039004a001c00586690ad614bc13f800d0ebe01ea01cc007004a002c01c803b0482083c0a1801703ed00ee0128007001600e4006803b03ee00f62bc827d0702197a01dc007043a00ea01cc025000e07dc033856b001a01ec0af80388077057c01a82b48073046c01ac053036100b6006807a804b184c01280070c160cd403081ad00be0df401f808c804b001c30980350c15001e0158006803f008406240078c9e0094003869f001a00e4307868902d6090434a81ef003d009634f800704fe003442b86948023059412083fb02ca0904121801102b606940244007800e193a00ec3b701a6007200cc05b0236014c1a38018800f1a2401c80070482003c307808f00d5001e344803b0072001c307869f00ce059402f802501e601c40358175096601540d5816f04b608140b94007807200ec00380670d3d001e0b2800d01e6020c016803d00c6001c1e38577023500ee34480390c1e059402f83c100a20084023838f00760722031c261022500e601c868880af132c1af40398056193c006806300ae1a5434f83e10af2183c201884f0071015e114805680c700ac0448688804b003402f807101e601a403181c7004a0c6c0764083801a01c4079808300d1022600680890d2a07d434f408f8216)) (q (ReplayFast.packedGroup 4 0x15c400080110cbe046c029801d02b500460038175050a1df2007c00f0056019c314400f801e00ac00686290a5e09fc00986d2801f0024305802b001a18a407981650ae2046c30f4009805600440078009002a005c01086690afa1b643284017843a006401080170cd100660af8072802b182c004c0110afa003c0058015036a1b7c00486d90c210056008800b001e00cc03c81210c510046015800f0c1e193c0008015026600640af80110d3e132c13b8687006a040a00cc007076214841608355092615f40da827f07d2077c25e88b30a8e01dc221850b029a11ec0fe8898802b000404f4011800e03cc038815f02ea0694025805d038a07ec00a400f8056004400c800f03ea0202007c1bd0032007c334800f00d5007e0088573037a00641f0832702be01ac01e40198022006441e86288033183c0de860b001e050a008c02b0072001c0008011001618cc2b9852509ca124c0de87a901ae003c0a1861903f20d544518223044a00bc26584cd097e178c1f8833a8023003434a400f864e06d2000c02b0022003c006866900160002008c629001f0064011801102d6003c0068037003d0006003801102d60f04000800e80470064008816b001e003400f807b05020fb40058157007d007e00383c10c9e0006011805106b2000400f40198022) (q (ReplayFast.packedGroup 3 0xd240f286bf02360424001400580021b3c0098001000e002c2bb83e1075a1e8435186bb092608c4344862f03e6091400240138016002400086cf09ee021a008c001001220ac013400f8002194a005c00d0121002630980018012000400580370c9e00240008084801700240128001800e00240008013001e004400b8007001615c424984e502d6148400087a90d3e068434782ef083a109c35580bf090211941428031057a16a411081c308b100460048013001e019c0b5802b002a001c0008011002f19641d483490c9d004e004800f002606bc33040138026019c0158080802700ac009801580de1a7a009c00d02d6) (ReplayFast.packedGroup 2 0x7802b00160024000800709261b3c001818f000a019c1188689074a01d435f81f30035001602b800a800700340048001000e002c367857703da1aec29080050022000c1188689074a01d435f82ef074612f40144003800e0004004800b000a1b3c2bb85210a5e08c43448195074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h26 h28 h32 h56 h58 h60 h94 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u28 (R u26 Z1398 26) 28) 60)
  have u20 := (R u60 (R u28 (R u26 Z1409 26) 28) 60)
  have u12 := (R u60 (R u28 (R u26 Z1410 26) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1139 7),Z2371,Z3929⟩,⟨(R u7 Z342 7),Z1520,(R Z2619 u179 179),Z4011⟩,⟨Z635,(R Z1844 u164 164),(R (R u56 Z2884 56) u184 184),Z4117⟩,⟨(R u26 Z873 26),(R u122 Z2159 122),Z3294,(R u26 Z873 26)⟩⟩,⟨⟨(R u65 Z66 65),Z1182,Z2411,(R Z3952 u12 12)⟩,⟨(R u65 Z424 65),Z1592,Z2677,(R Z4049 u27 27)⟩,⟨(R Z699 u94 94),(R u101 Z1898 101),(R u60 (R u57 Z3001 57) 60),Z4140⟩,⟨(R (R Z938 u20 20) u27 27),Z2224,Z3443,(R (R Z938 u20 20) u27 27)⟩⟩,⟨⟨Z178,(R u26 Z1296 26),(R Z2460 u176 176),Z3972⟩,⟨(R Z489 u90 90),(R u37 (R u1 Z1666 1) 37),Z2758,(R Z4068 u32 32)⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1971 7) 37),Z3158,(R u71 Z745 71)⟩,⟨Z1008,Z2267,Z3661,Z1008⟩⟩,⟨⟨Z290,(R Z1472 u157 157),(R u57 Z2497 57),(R Z3991 u20 20)⟩,⟨Z574,Z1753,(R u56 Z2807 56),Z4092⟩,⟨Z797,(R Z2061 u120 120),(R (R Z3258 u123 123) u125 125),Z797⟩,⟨(R Z1075 u69 69),Z2341,(R Z3899 u20 20),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1151 u151 151),Z2375,(R Z3939 u12 12)⟩,⟨(R u71 Z364 71),Z1569,(R (R Z2646 u113 113) u123 123),(R (R Z4035 u27 27) u32 32)⟩,⟨(R Z651 u69 69),Z1867,(R u57 Z2922 57),Z4122⟩,⟨Z891,Z2170,(R (R Z3312 u120 120) u124 124),Z891⟩⟩,⟨⟨(R u65 Z70 65),Z1209,Z2420,(R Z3958 u12 12)⟩,⟨Z447,Z1598,Z2700,Z4053⟩,⟨(R Z703 u94 94),(R u37 Z1910 37),(R u57 Z3013 57),Z4146⟩,⟨Z948,(R u60 Z2231 60),Z3500,Z948⟩⟩,⟨⟨Z183,(R u26 Z1305 26),Z2473,Z3978⟩,⟨Z493,(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),(R Z4072 u32 32)⟩,⟨Z754,(R u101 (R u71 Z1997 71) 101),(R (R Z3183 u58 58) u190 190),Z754⟩,⟨(R Z1020 u92 92),(R Z2299 u173 173),Z3670,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2551,(R Z3997 u20 20)⟩,⟨(R Z593 u92 92),Z1761,(R u56 Z2815 56),Z4102⟩,⟨Z802,(R u57 Z2076 57),Z3264,Z802⟩,⟨Z1105,Z2345,(R Z3906 u27 27),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1165 71),Z2381,(R Z3944 u12 12)⟩,⟨(R u71 Z368 71),Z1583,Z2650,(R Z4039 u27 27)⟩,⟨(R Z677 u142 142),(R u37 Z1875 37),(R u57 Z2926 57),Z4130⟩,⟨Z903,(R Z2195 u171 171),Z3321,Z903⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1220,Z2434,(R Z3963 u27 27)⟩,⟨(R u26 Z460 26),Z1641,(R Z2722 u181 181),Z4058⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),(R u57 Z3110 57),Z4152⟩,⟨Z961,(R u60 Z2240 60),Z3551,Z961⟩⟩,⟨⟨Z187,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2482,(R Z3983 u20 20)⟩,⟨Z525,Z1724,Z2771,(R Z4078 u32 32)⟩,⟨(R (R Z779 u12 12) u32 32),(R u56 Z2023 56),Z3211,(R (R Z779 u12 12) u32 32)⟩,⟨Z1032,(R (R Z2325 u105 105) u125 125),Z3820,Z1032⟩⟩,⟨⟨(R u71 Z322 71),(R u26 Z1505 26),(R (R Z2565 u58 58) u178 178),(R Z4002 u32 32)⟩,⟨(R Z598 u92 92),Z1788,(R Z2853 u120 120),Z4107⟩,⟨(R u1 Z817 1),Z2135,(R u60 (R u56 Z3269 56) 60),(R u1 Z817 1)⟩,⟨(R Z1124 u94 94),Z2354,(R Z3910 u32 32),(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2389,(R Z3948 u12 12)⟩,⟨(R u1 Z392 1),Z1588,(R u60 (R u56 Z2658 56) 60),(R Z4043 u27 27)⟩,⟨Z683,(R u101 Z1891 101),(R u122 (R u121 Z2978 121) 122),Z4134⟩,⟨(R Z915 u90 90),(R (R Z2219 u105 105) u123 123),Z3351,(R Z915 u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 (R u26 Z1244 26) 57),Z2444,Z3967⟩,⟨Z477,(R (R Z1655 u92 92) u94 94),Z2753,Z4064⟩,⟨(R u71 Z733 71),(R u101 Z1938 101),(R u57 Z3117 57),Z4160⟩,⟨Z999,Z2258,Z3633,Z999⟩⟩,⟨⟨Z284,Z1447,Z2486,(R Z3987 u20 20)⟩,⟨Z535,Z1734,Z2798,Z4086⟩,⟨Z791,Z2052,(R Z3234 u191 191),Z791⟩,⟨Z1054,Z2333,(R Z3895 u12 12),Z1054⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1510,Z2594,Z4007⟩,⟨(R Z625 u5 5),Z1817,(R u56 Z2869 56),Z4113⟩,⟨(R u65 Z843 65),(R (R Z2142 u58 58) u170 170),(R u60 Z3276 60),(R u65 Z843 65)⟩,⟨(R Z1128 u94 94),Z2365,Z3922,(R Z1128 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1145 7),Z2372,Z3930⟩,⟨(R u7 Z343 7),(R Z1524 u32 32),(R (R Z2641 u113 113) u123 123),Z4012⟩,⟨Z644,Z1856,(R (R u56 Z2885 56) u184 184),Z4119⟩,⟨(R u26 Z882 26),Z2161,Z3300,(R u26 Z882 26)⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1186 56),Z2414,(R Z3953 u12 12)⟩,⟨(R (R Z436 u89 89) u105 105),Z1594,Z2683,(R Z4050 u32 32)⟩,⟨Z700,(R u101 Z1899 101),(R u60 (R u57 Z3002 57) 60),Z4141⟩,⟨Z944,Z2225,Z3445,Z944⟩⟩,⟨⟨Z179,(R u28 (R u26 Z1299 26) 28),(R Z2461 u176 176),Z3973⟩,⟨(R Z490 u90 90),(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),(R Z4069 u32 32)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),(R (R Z3179 u58 58) u190 190),(R u71 Z746 71)⟩,⟨Z1009,(R Z2270 u124 124),Z3663,Z1009⟩⟩,⟨⟨Z293,(R Z1473 u157 157),(R u57 Z2499 57),(R Z3992 u20 20)⟩,⟨Z576,Z1754,(R u56 Z2808 56),Z4093⟩,⟨Z798,(R u57 Z2067 57),(R (R Z3259 u123 123) u125 125),Z798⟩,⟨Z1076,Z2342,(R Z3900 u20 20),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1158 71),Z2376,(R (R Z3940 u12 12) u20 20)⟩,⟨(R u71 Z365 71),Z1580,Z2647,(R Z4036 u27 27)⟩,⟨Z652,Z1868,(R u57 Z2923 57),Z4123⟩,⟨Z894,(R Z2191 u171 171),Z3317,Z894⟩⟩,⟨⟨(R u65 Z71 65),Z1210,Z2427,(R Z3959 u12 12)⟩,⟨(R u26 Z450 26),Z1600,(R u37 Z2703 37),Z4055⟩,⟨(R Z704 u94 94),(R u37 Z1911 37),(R u60 (R u28 Z3071 28) 60),Z4147⟩,⟨Z950,Z2234,Z3524,Z950⟩⟩,⟨⟨Z184,(R (R (R u26 Z1313 26) u58 58) u154 154),Z2475,Z3979⟩,⟨Z506,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),(R Z4073 u32 32)⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),(R (R Z3184 u58 58) u190 190),Z758⟩,⟨(R Z1021 u92 92),(R u101 Z2304 101),Z3742,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2560,(R Z3998 u20 20)⟩,⟨(R Z595 u92 92),Z1763,Z2832,Z4103⟩,⟨Z803,Z2117,(R u60 Z3265 60),Z803⟩,⟨Z1112,Z2346,Z3907,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1167 71),Z2382,(R (R Z3945 u12 12) u32 32)⟩,⟨(R u71 Z369 71),Z1584,(R u60 (R u56 Z2652 56) 60),(R Z4040 u27 27)⟩,⟨(R Z678 u142 142),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4131⟩,⟨Z906,Z2214,Z3322,Z906⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1222,Z2435,Z3964⟩,⟨Z467,Z1652,(R u101 Z2729 101),Z4059⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),(R u57 Z3111 57),Z4153⟩,⟨Z966,Z2250,Z3604,Z966⟩⟩,⟨⟨Z189,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2483,(R (R Z3984 u20 20) u32 32)⟩,⟨Z526,Z1726,Z2772,Z4079⟩,⟨Z785,(R u56 Z2025 56),Z3231,Z785⟩,⟨Z1034,Z2329,Z3854,Z1034⟩⟩,⟨⟨(R u71 Z330 71),(R u26 Z1506 26),(R (R Z2567 u58 58) u178 178),Z4004⟩,⟨Z599,Z1799,(R Z2855 u120 120),Z4108⟩,⟨(R u1 Z821 1),(R (R Z2138 u58 58) u170 170),(R u60 Z3270 60),(R u1 Z821 1)⟩,⟨Z1125,Z2359,Z3914,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1174 71),Z2392,(R Z3949 u12 12)⟩,⟨(R u1 Z398 1),Z1589,(R u56 Z2659 56),(R Z4044 u27 27)⟩,⟨Z685,(R u101 Z1892 101),(R u122 (R u121 Z2980 121) 122),Z4135⟩,⟨(R Z916 u90 90),(R (R Z2220 u105 105) u123 123),Z3382,(R Z916 u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u26 Z1245 26) 57),Z2450,Z3968⟩,⟨Z479,(R Z1656 u94 94),(R u56 Z2754 56),(R Z4065 u32 32)⟩,⟨(R u71 Z736 71),(R u101 Z1939 101),(R u57 Z3118 57),Z4161⟩,⟨Z1000,Z2260,Z3635,Z1000⟩⟩,⟨⟨Z285,(R Z1469 u157 157),Z2487,(R Z3988 u20 20)⟩,⟨Z538,Z1735,Z2799,Z4088⟩,⟨Z794,Z2055,(R Z3235 u191 191),Z794⟩,⟨Z1058,Z2335,(R Z3896 u12 12),Z1058⟩⟩,⟨⟨Z334,(R u26 Z1517 26),(R Z2615 u179 179),Z4008⟩,⟨Z626,Z1818,(R u56 Z2875 56),Z4114⟩,⟨(R u65 Z849 65),(R (R Z2143 u58 58) u170 170),(R u56 Z3278 56),(R u65 Z849 65)⟩,⟨Z1129,Z2367,Z3924,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1146 7),Z2373,Z3936⟩,⟨(R u7 Z344 7),Z1553,(R (R Z2642 u113 113) u123 123),Z4016⟩,⟨(R Z647 u69 69),Z1861,(R u57 Z2919 57),Z4120⟩,⟨(R u26 Z884 26),(R u122 Z2162 122),Z3306,(R u26 Z884 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1198 56),Z2415,(R Z3954 u12 12)⟩,⟨Z440,Z1595,Z2689,Z4051⟩,⟨(R Z701 u94 94),(R u101 Z1901 101),(R u57 Z3010 57),Z4142⟩,⟨Z945,(R u60 Z2226 60),Z3469,Z945⟩⟩,⟨⟨Z181,(R u28 (R u26 Z1300 26) 28),Z2463,Z3974⟩,⟨(R Z491 u90 90),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),(R Z4070 u32 32)⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1974 7) 37),(R (R Z3180 u58 58) u190 190),(R u71 Z749 71)⟩,⟨(R Z1017 u92 92),(R u37 Z2285 37),Z3665,(R Z1017 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1487,(R u57 Z2503 57),(R Z3993 u20 20)⟩,⟨Z577,Z1759,(R u56 Z2811 56),Z4094⟩,⟨Z800,(R u57 Z2070 57),(R (R Z3260 u123 123) u125 125),Z800⟩,⟨Z1089,Z2343,Z3902,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1161 71),Z2378,(R Z3941 u12 12)⟩,⟨(R u71 Z366 71),Z1581,(R u56 Z2648 56),(R Z4037 u27 27)⟩,⟨Z653,Z1869,(R u57 Z2924 57),Z4128⟩,⟨Z897,(R Z2193 u171 171),Z3318,Z897⟩⟩,⟨⟨Z87,Z1213,Z2430,(R Z3960 u20 20)⟩,⟨(R u26 Z457 26),Z1604,(R u37 Z2706 37),Z4056⟩,⟨(R u7 Z710 7),(R u37 Z1913 37),(R u60 (R u28 Z3072 28) 60),Z4148⟩,⟨Z952,(R u60 Z2235 60),Z3525,Z952⟩⟩,⟨⟨Z185,Z1384,Z2477,(R Z3980 u20 20)⟩,⟨Z522,Z1712,(R u56 Z2769 56),(R Z4074 u32 32)⟩,⟨Z762,(R u101 (R u71 Z2000 71) 101),(R u122 Z3195 122),Z762⟩,⟨(R Z1022 u92 92),(R u101 Z2311 101),Z3752,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1497 u94 94) u125 125),(R (R Z2562 u58 58) u178 178),(R Z4000 u27 27)⟩,⟨(R Z596 u92 92),Z1765,Z2843,Z4104⟩,⟨Z804,Z2124,(R u56 Z3266 56),Z804⟩,⟨Z1121,Z2348,Z3908,Z1121⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1169 71),Z2385,(R Z3946 u12 12)⟩,⟨(R u71 Z370 71),Z1585,(R u56 Z2653 56),(R Z4041 u27 27)⟩,⟨Z679,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4132⟩,⟨Z909,(R (R Z2217 u105 105) u123 123),Z3325,Z909⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1225,Z2437,(R Z3965 u32 32)⟩,⟨Z470,(R (R Z1653 u92 92) u94 94),(R u101 Z2742 101),Z4060⟩,⟨(R u7 Z723 7),(R u101 Z1935 101),(R u57 Z3112 57),Z4156⟩,⟨Z969,Z2253,Z3613,Z969⟩⟩,⟨⟨Z190,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2484,(R Z3985 u20 20)⟩,⟨Z529,Z1729,Z2786,Z4080⟩,⟨Z787,(R u56 Z2028 56),(R Z3232 u191 191),Z787⟩,⟨(R Z1046 u5 5),Z2330,Z3866,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z331 71),(R u26 Z1507 26),(R u122 Z2587 122),Z4005⟩,⟨(R Z620 u5 5),Z1813,(R Z2856 u120 120),Z4109⟩,⟨(R u1 Z830 1),(R (R Z2140 u58 58) u170 170),(R u56 Z3272 56),(R u1 Z830 1)⟩,⟨(R Z1126 u94 94),Z2361,Z3916,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1175 71),Z2394,(R Z3950 u12 12)⟩,⟨(R u65 Z415 65),Z1590,(R u60 Z2661 60),(R Z4045 u27 27)⟩,⟨Z687,(R u101 Z1895 101),(R (R u122 (R Z2998 u90 90) 122) u124 124),Z4138⟩,⟨Z917,(R (R Z2222 u105 105) u123 123),Z3384,Z917⟩⟩,⟨⟨Z141,(R u57 Z1253 57),(R Z2456 u176 176),Z3969⟩,⟨Z481,(R Z1657 u92 92),(R u56 Z2755 56),(R Z4066 u32 32)⟩,⟨(R u71 Z739 71),(R u101 Z1940 101),(R u57 Z3123 57),Z4167⟩,⟨Z1002,Z2262,Z3644,Z1002⟩⟩,⟨⟨Z287,(R Z1470 u157 157),(R u57 Z2490 57),(R Z3989 u20 20)⟩,⟨Z545,Z1749,(R Z2800 u120 120),Z4090⟩,⟨Z795,(R Z2058 u120 120),(R Z3236 u191 191),Z795⟩,⟨(R Z1072 u69 69),Z2339,Z3897,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z340 7),(R u26 Z1518 26),(R Z2616 u179 179),Z4009⟩,⟨Z628,(R Z1839 u164 164),(R (R u56 Z2880 56) u184 184),Z4115⟩,⟨(R (R Z859 u89 89) u113 113),Z2154,(R u60 (R u56 Z3281 56) 60),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1135 7),Z2368,Z3926,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1149 7),Z2374,Z3938⟩,⟨(R u71 Z362 71),Z1568,(R (R Z2644 u113 113) u123 123),(R Z4034 u27 27)⟩,⟨(R Z649 u69 69),Z1866,(R u57 Z2921 57),Z4121⟩,⟨(R Z887 u20 20),(R Z2165 u105 105),(R (R Z3311 u120 120) u124 124),(R Z887 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1203 u20 20) u32 32),Z2418,(R Z3955 u12 12)⟩,⟨(R u26 Z446 26),Z1597,(R (R Z2694 u120 120) u124 124),Z4052⟩,⟨(R Z702 u94 94),(R u101 (R Z1904 u69 69) 101),(R u57 Z3011 57),Z4145⟩,⟨Z947,(R u60 Z2229 60),Z3495,Z947⟩⟩,⟨⟨Z182,(R u28 (R u26 Z1302 26) 28),Z2464,Z3975⟩,⟨(R Z492 u90 90),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),(R Z4071 u32 32)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),(R (R Z3181 u58 58) u190 190),(R u71 Z751 71)⟩,⟨(R Z1018 u92 92),(R u37 Z2291 37),Z3668,(R Z1018 u92 92)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1494 u89 89) u94 94),Z2541,(R Z3994 u20 20)⟩,⟨Z579,Z1760,(R u56 Z2813 56),Z4100⟩,⟨Z801,(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125),Z801⟩,⟨(R Z1102 u150 150),Z2344,(R Z3905 u27 27),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),Z2380,(R (R Z3943 u12 12) u27 27)⟩,⟨(R u71 Z367 71),Z1582,(R u60 Z2649 60),(R Z4038 u27 27)⟩,⟨Z663,Z1870,(R u57 Z2925 57),Z4129⟩,⟨Z902,(R Z2194 u171 171),Z3319,Z902⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1219,Z2432,Z3961⟩,⟨(R u26 Z459 26),Z1605,(R u37 Z2710 37),Z4057⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),(R u57 Z3106 57),Z4151⟩,⟨Z958,(R u60 Z2237 60),Z3545,Z958⟩⟩,⟨⟨Z186,(R (R Z1388 u89 89) u92 92),Z2478,(R (R Z3982 u20 20) u27 27)⟩,⟨Z523,Z1723,Z2770,(R Z4077 u32 32)⟩,⟨Z773,Z2011,(R (R Z3208 u94 94) u125 125),Z773⟩,⟨Z1023,(R u101 Z2317 101),Z3756,Z1023⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2563 u58 58) u178 178),Z4001⟩,⟨(R Z597 u92 92),Z1773,Z2850,Z4105⟩,⟨Z811,Z2126,Z3267,Z811⟩,⟨(R Z1123 u94 94),Z2349,(R Z3909 u32 32),(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1171 71),Z2388,(R Z3947 u12 12)⟩,⟨Z386,Z1586,(R u60 Z2655 60),(R Z4042 u27 27)⟩,⟨Z680,(R u101 Z1890 101),(R u122 (R u121 Z2977 121) 122),Z4133⟩,⟨(R Z912 u90 90),(R Z2218 u105 105),Z3327,(R Z912 u90 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 (R u26 Z1242 26) 57),Z2439,Z3966⟩,⟨Z473,(R (R Z1654 u92 92) u94 94),(R (R Z2748 u113 113) u125 125),Z4063⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),(R u57 Z3116 57),Z4157⟩,⟨Z997,Z2256,Z3632,Z997⟩⟩,⟨⟨Z247,(R (R Z1392 u92 92) u123 123),Z2485,(R Z3986 u20 20)⟩,⟨Z531,Z1732,Z2788,Z4084⟩,⟨Z790,(R u56 Z2031 56),(R Z3233 u191 191),Z790⟩,⟨Z1051,Z2332,Z3868,Z1051⟩⟩,⟨⟨(R u71 Z332 71),Z1509,(R Z2590 u113 113),Z4006⟩,⟨(R Z621 u5 5),Z1814,(R u56 Z2862 56),Z4112⟩,⟨(R u65 Z840 65),(R (R Z2141 u58 58) u170 170),(R u60 (R u56 Z3275 56) 60),(R u65 Z840 65)⟩,⟨(R Z1127 u94 94),Z2362,Z3920,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1177,Z2406,(R Z3951 u12 12)⟩,⟨(R u65 Z418 65),Z1591,(R u60 (R u56 Z2664 56) 60),(R Z4048 u27 27)⟩,⟨Z696,(R u101 Z1896 101),(R u60 (R u57 Z3000 57) 60),Z4139⟩,⟨Z930,Z2223,Z3385,Z930⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u57 Z1254 57),(R Z2458 u176 176),Z3970⟩,⟨Z484,(R (R Z1658 u92 92) u94 94),(R u56 Z2757 56),(R Z4067 u32 32)⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z3124 57),(R u71 Z742 71)⟩,⟨Z1003,Z2264,Z3645,Z1003⟩⟩,⟨⟨Z289,(R Z1471 u157 157),(R u57 Z2493 57),(R Z3990 u20 20)⟩,⟨Z573,Z1752,Z2806,Z4091⟩,⟨Z796,(R Z2060 u120 120),Z3246,Z796⟩,⟨(R Z1074 u69 69),Z2340,Z3898,(R Z1074 u69 69)⟩⟩,⟨⟨(R u7 Z341 7),(R u26 Z1519 26),(R Z2618 u179 179),Z4010⟩,⟨Z631,(R Z1843 u164 164),(R (R u56 Z2881 56) u184 184),Z4116⟩,⟨Z864,Z2156,Z3293,Z864⟩,⟨(R u7 Z1137 7),Z2370,Z3928,(R u7 Z1137 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
