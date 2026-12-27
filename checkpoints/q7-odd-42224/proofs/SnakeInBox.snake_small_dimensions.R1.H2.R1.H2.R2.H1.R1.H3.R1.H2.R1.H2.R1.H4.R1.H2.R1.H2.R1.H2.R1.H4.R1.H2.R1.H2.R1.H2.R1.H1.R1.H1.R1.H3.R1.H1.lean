import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1222287 : Store4 := (node (node (node (node (node (lf 155655) (lf 11215841098488869093392) (lf 107598678076771388835266596) (lf 11274616839)) (node (lf 14027071633) (lf 35738356211743) (lf 16175194289) (lf 12214362166)) (node (lf 10404369013426501148690) (lf 1794243) (lf 3227907) (lf 10404369013426501148690)) (node (lf 56628540153895) (lf 48934106505241) (lf 3539273) (lf 56628540153895))) (node (node (lf 13221568645) (lf 31339772796951) (lf 1071984270166769830) (lf 15436144742)) (node (lf 10537312403) (lf 11806208975238779568176) (lf 2056403) (lf 16107700288)) (node (lf 10805829783) (lf 1827023) (lf 3326223) (lf 10805829783)) (node (lf 31338833174565) (lf 14564270233) (lf 3473751) (lf 31338833174565))) (node (node (lf 40133852274697) (lf 1405154423445192728) (lf 15638241481) (lf 139648178307096)) (node (lf 47832446984211) (lf 55531042086981) (lf 8389615707) (lf 126457259802696)) (node (lf 123705863938201) (lf 1744981) (lf 3375401) (lf 123705863938201)) (node (lf 1044931881915941000) (lf 123709890977949) (lf 3408231) (lf 1044931881915941000))) (node (node (lf 9887797112474236461060) (lf 35738221912093) (lf 68726792478765) (lf 116559507521576)) (node (lf 31338296188949) (lf 1646665) (lf 14093884496544902529086) (lf 16107880534)) (node (lf 55528088969221) (lf 52232775721031) (lf 3211577) (lf 55528088969221)) (node (lf 7449485359) (lf 15101206689) (lf 3449251) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 3959873587) (lf 1062977070778040484) (lf 12214919222)) (node (lf 10134659219) (lf 34638576148527) (lf 958515) (lf 116560447045686)) (node (lf 51129505521691) (lf 6241755205) (lf 3350935) (lf 51129505521691)) (node (lf 100616656707747) (lf 119311441764505) (lf 3260747) (lf 100616656707747))) (node (node (lf 13221798021) (lf 93696104730989123407855638) (lf 57731273498665) (lf 17046757502)) (node (lf 10268876933) (lf 11806208974138999439392) (lf 8389566549) (lf 14362001475)) (node (lf 12819095703) (lf 1728595) (lf 3375385) (lf 12819095703)) (node (lf 89464347826477860678582308) (lf 6376087635) (lf 3359067) (lf 89464347826477860678582308))) (node (node (lf 92919001325701) (lf 94905178124557991190806554) (lf 15638012073) (lf 102265050841116)) (node (lf 100615582834835) (lf 125908377215173) (lf 16846250171) (lf 1835215)) (node (lf 8265006124671624741008) (lf 102762974708232082422267924) (lf 3195179) (lf 8265006124671624741008)) (node (lf 102815948431523) (lf 121510330736797) (lf 3539303) (lf 102815948431523))) (node (node (lf 112711552966797) (lf 12685107357) (lf 13429720636300764741676) (lf 138549740404776)) (node (lf 84628054252200188107210760) (lf 8560262142083443769540) (lf 17114718399) (lf 15436873830)) (node (lf 11611218085) (lf 103367511432038939215151126) (lf 3350935) (lf 11611218085)) (node (lf 12819243183) (lf 7181475939) (lf 3391869) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 3959840787) (lf 108203214782563847118798918) (lf 13422878792)) (node (lf 1220629) (lf 105015911309471) (lf 974899) (lf 16107618358)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 3178761) (lf 8117414157133615939732)) (node (lf 100617059360931) (lf 15101272277) (lf 3391829) (lf 100617059360931))) (node (node (lf 581639) (lf 12752183446) (lf 132506789404901) (lf 100065759117336)) (node (lf 14295408773) (lf 680003) (lf 8523800631) (lf 15302418532)) (node (lf 35736342749213) (lf 6107619411) (lf 3522841) (lf 35736342749213)) (node (lf 89464347826477860678565896) (lf 16846151899) (lf 3514795) (lf 89464347826477860678565896))) (node (node (lf 110512261177481) (lf 1126004373065261226) (lf 7449960547) (lf 15033663516)) (node (lf 100615985488019) (lf 8412634141899923931268) (lf 14020088513050675347516) (lf 15034122324)) (node (lf 11476967587) (lf 117112149942421) (lf 3522861) (lf 11476967587)) (node (lf 90673421238059478307651620) (lf 52232909938719) (lf 3285391) (lf 90673421238059478307651620))) (node (node (lf 1433745) (lf 16980091053) (lf 69826438324327) (lf 109962706092076)) (node (lf 119307817394327) (lf 8560262142083443753096) (lf 2072817) (lf 16107995236)) (node (lf 11611185285) (lf 119311441649815) (lf 3522881) (lf 11611185285)) (node (lf 16040452263) (lf 15772475619) (lf 3539325) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 1343636) (lf 131407143526599) (lf 14362402902)) (node (lf 46731190542357) (lf 35738356260921) (lf 811059) (lf 15033909306)) (node (lf 4228128799) (lf 647239) (lf 3211535) (lf 4228128799)) (node (lf 8486285992611741450374) (lf 14564368537) (lf 3539285) (lf 8486285992611741450374))) (node (node (lf 1630343) (lf 35737953558569) (lf 15638257865) (lf 15033630744)) (node (lf 47830433718291) (lf 1859779) (lf 1908953) (lf 16913031292)) (node (lf 35736342700049) (lf 14295916691) (lf 3391773) (lf 35736342700049)) (node (lf 128104447402121) (lf 68725718556749) (lf 3457381) (lf 128104447402121))) (node (node (lf 7379454313395251101828) (lf 35738222026797) (lf 16846282987) (lf 100066832859176)) (node (lf 7895918115861830975622) (lf 98531217821735768159698950) (lf 16980353213) (lf 139652204838996)) (node (lf 1017906985415508131) (lf 990910679573217428) (lf 3424567) (lf 1017906985415508131)) (node (lf 8707655931444491223180) (lf 9371950412022486253726) (lf 3391859) (lf 8707655931444491223180))) (node (node (lf 10805715085) (lf 35738356244535) (lf 132507192058031) (lf 16107536428)) (node (lf 972861642219094152) (lf 12175328519692063703106) (lf 1843393) (lf 17047617662)) (node (lf 1368103) (lf 999917878962077846) (lf 3342663) (lf 1368103)) (node (lf 35737416622121) (lf 59930162274341) (lf 3441023) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030849705) (lf 107598678076773038304034852) (lf 11275395112)) (node (lf 7674638256168252833928) (lf 69823350956087) (lf 8892402629997261095088) (lf 13087719478)) (node (lf 102814874558611) (lf 1925315) (lf 3252619) (lf 102814874558611)) (node (lf 56628540137507) (lf 48933972287513) (lf 3162443) (lf 56628540137507))) (node (node (lf 13221601413) (lf 31339772698647) (lf 1071983720075411622) (lf 1966087)) (node (lf 14295408787) (lf 11806208975238779568160) (lf 1859795) (lf 13422362691)) (node (lf 12819112095) (lf 1958095) (lf 3162391) (lf 12819112095)) (node (lf 22542605918217) (lf 8265118743802991411352) (lf 3490135) (lf 22542605918217))) (node (node (lf 40134926082057) (lf 94905178124558541550665770) (lf 15638241449) (lf 92369446043676)) (node (lf 47832447049751) (lf 55531042021381) (lf 8389615675) (lf 16107765832)) (node (lf 123705863905425) (lf 102762974726248130400632900) (lf 3424553) (lf 123705863905425)) (node (lf 32438613270563) (lf 121510733455517) (lf 3424615) (lf 32438613270563))) (node (node (lf 9887797121270329483268) (lf 68723839311917) (lf 68726792429645) (lf 117659019165736)) (node (lf 84626873552489231146975240) (lf 99135754527523827993837576) (lf 14093884496544902398014) (lf 138552827412566)) (node (lf 11342749859) (lf 52232775720983) (lf 3227961) (lf 11342749859)) (node (lf 7449468971) (lf 8302034753247350751392) (lf 3187075) (lf 7449468971)))) (node (node (node (lf 1597573) (lf 3691405347) (lf 1044961022799544484) (lf 12483354682)) (node (lf 10403094675) (lf 34638576148511) (lf 1007735) (lf 117659958689846)) (node (lf 85837127663781805736280084) (lf 5167947789) (lf 3482023) (lf 85837127663781805736280084)) (node (lf 127004935774371) (lf 15101272279) (lf 3293515) (lf 127004935774371))) (node (node (lf 73735) (lf 93696104703966975552176150) (lf 57731273269289) (lf 85772107743256)) (node (lf 14295441557) (lf 12953575613) (lf 7852564565) (lf 14362894422)) (node (lf 14966579351) (lf 5839167571) (lf 3408153) (lf 14966579351)) (node (lf 89464347790445215167578120) (lf 6376087579) (lf 3277149) (lf 89464347790445215167578120))) (node (node (lf 110512261111941) (lf 105016045559979) (lf 8855486620552901755048) (lf 13087506460)) (node (lf 118207768879251) (lf 125908377247941) (lf 16846119099) (lf 1966159)) (node (lf 8265006124671490523280) (lf 102762974726246480931749908) (lf 3309867) (lf 8265006124671490523280)) (node (lf 129205167038635) (lf 9298167940976811278492) (lf 3228009) (lf 129205167038635))) (node (node (lf 647199) (lf 16980091067) (lf 132507057873069) (lf 100067101294636)) (node (lf 84628054252200188107194376) (lf 7969930299079227113608) (lf 2089213) (lf 1966304)) (node (lf 11342749829) (lf 103367511405016791359471638) (lf 3375425) (lf 11342749829)) (node (lf 11745452199) (lf 6778806307) (lf 3416479) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 12684927125) (lf 108203214782563847118798886) (lf 1695879)) (node (lf 46730922074131) (lf 140200551866551) (lf 1007699) (lf 138550679928886)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 3178765) (lf 8117414155484147122316)) (node (lf 127005875298467) (lf 123709622493337) (lf 3424597) (lf 127005875298467))) (node (node (lf 1122439) (lf 12282282134) (lf 15638257893) (lf 102264782405656)) (node (lf 7822122132367603810436) (lf 1614019) (lf 7986798679) (lf 15436636262)) (node (lf 35736342749209) (lf 5839151123) (lf 3195163) (lf 35736342749209)) (node (lf 97318121824421) (lf 1810525) (lf 3375461) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 1126004373065261210) (lf 7449960491) (lf 126454307012636)) (node (lf 118209782145171) (lf 1630279) (lf 14020088513050675216444) (lf 126458065109076)) (node (lf 15235063971) (lf 119311307415701) (lf 3178801) (lf 15235063971)) (node (lf 90673421238057828838834188) (lf 69825364418591) (lf 3309935) (lf 90673421238057828838834188))) (node (node (lf 1433759) (lf 16980091037) (lf 69826438291503) (lf 117659287601196)) (node (lf 119307280507017) (lf 647245) (lf 2072801) (lf 16108011622)) (node (lf 15369347237) (lf 999917878962176198) (lf 3547567) (lf 15369347237)) (node (lf 16040583343) (lf 15504007331) (lf 3359103) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 12617810068) (lf 1071984270166999238) (lf 1835015)) (node (lf 46730922074117) (lf 35738356228145) (lf 679987) (lf 16107651130)) (node (lf 6375612447) (lf 778319) (lf 3244303) (lf 6375612447)) (node (lf 8486322024707295297670) (lf 15101272265) (lf 3359063) (lf 8486322024707295297670))) (node (node (lf 1122313) (lf 35737953558553) (lf 15638257833) (lf 126454038577176)) (node (lf 30238650343447) (lf 1613893) (lf 1900760) (lf 17047249022)) (node (lf 10625473221738958618640) (lf 14698602707) (lf 3522845) (lf 10625473221738958618640)) (node (lf 1044931881915957412) (lf 68725718556701) (lf 3506533) (lf 1044931881915957412))) (node (node (lf 1155085) (lf 35738222026781) (lf 1941613) (lf 11274838056)) (node (lf 1253401) (lf 7896134315035445444742) (lf 2089087) (lf 15034138710)) (node (lf 1351717) (lf 972894631594852500) (lf 3473719) (lf 1351717)) (node (lf 8707709974640019669132) (lf 15101321437) (lf 3424627) (lf 8707709974640019669132))) (node (node (lf 10805715081) (lf 35738356244511) (lf 9372026984762365821102) (lf 138550008840236)) (node (lf 972865490711134344) (lf 1679555) (lf 1144052859925168320) (lf 139654889193596)) (node (lf 30239321546787) (lf 999917328870719638) (lf 3375433) (lf 30239321546787)) (node (lf 35737416605737) (lf 107598678076773038304280644) (lf 3539327) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 128108474179749) (lf 11543830572)) (node (lf 1204243) (lf 69823350956079) (lf 974965) (lf 109963377180726)) (node (lf 981871590655615122) (lf 1925339) (lf 3285391) (lf 981871590655615122)) (node (lf 56628540203047) (lf 1549287205854937160) (lf 3195211) (lf 56628540203047))) (node (node (lf 11074183301) (lf 93694038668630720082395158) (lf 1908841) (lf 1966215)) (node (lf 10537345173) (lf 11806208975238779502624) (lf 16779067602) (lf 13423370312)) (node (lf 10671579287) (lf 123709085524113) (lf 3211543) (lf 10671579287)) (node (lf 31339370061863) (lf 6376104027) (lf 3539287) (lf 31339370061863))) (node (node (lf 79791760605864921497911300) (lf 94905178124558541550665754) (lf 16175145161) (lf 94568469331996)) (node (lf 84022336846697872777953286) (lf 97926090784102505085681668) (lf 8523833403) (lf 14362001487)) (node (lf 8265006124671624773784) (lf 102762089264516544363790356) (lf 3457321) (lf 8265006124671624773784)) (node (lf 10994736874783114616866) (lf 123709890928797) (lf 3457383) (lf 10994736874783114616866))) (node (node (lf 95118293082253) (lf 68723839311901) (lf 68726792429613) (lf 15033761832)) (node (lf 84628054252200188107210772) (lf 119310502125705) (lf 14093884496544365527102) (lf 139652339056726)) (node (lf 11611185315) (lf 52232641372183) (lf 3359035) (lf 11611185315)) (node (lf 7449468967) (lf 1859683) (lf 3219847) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 3691405331) (lf 1892455) (lf 1597575)) (node (lf 14161207443) (lf 69823216705591) (lf 974947) (lf 15033876534)) (node (lf 85837127663781805736230924) (lf 14027432133) (lf 3514795) (lf 85837127663781805736230924)) (node (lf 100617059377319) (lf 14564384969) (lf 3342667) (lf 100617059377319))) (node (node (lf 188423) (lf 93696104730989123407757334) (lf 57731139051561) (lf 92369177608216)) (node (lf 10537312389) (lf 565315) (lf 8523800679) (lf 1835075)) (node (lf 14966841503) (lf 6107603027) (lf 3424537) (lf 14966841503)) (node (lf 89464347826474012186542088) (lf 104576584825608357357961242) (lf 3318163) (lf 89464347826474012186542088))) (node (node (lf 92919001391241) (lf 138001528627387) (lf 7449976939) (lf 109961632350236)) (node (lf 100615985504407) (lf 125908377182341) (lf 9372081034554964132026) (lf 1966287)) (node (lf 1335331) (lf 102762974726248130400518164) (lf 3326251) (lf 1335331)) (node (lf 1417261) (lf 1826911) (lf 3309933) (lf 1417261))) (node (node (lf 9961593105864873607174) (lf 103916399599773) (lf 132507057823917) (lf 102266124582956)) (node (lf 84122774184073) (lf 8560262138234951729288) (lf 2089201) (lf 16913268860)) (node (lf 15369314469) (lf 103367511432038939215052822) (lf 3408193) (lf 15369314469)) (node (lf 12819226795) (lf 15504023779) (lf 3441021) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 1540260) (lf 108203214755541699262988326) (lf 14228185172)) (node (lf 46731190509587) (lf 9371810785588751483038) (lf 1007667) (lf 139650191573046)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 3195149) (lf 8117414157133615890572)) (node (lf 127005875364007) (lf 14564368585) (lf 3473749) (lf 127005875364007))) (node (node (lf 1237127) (lf 104465886920854) (lf 16175145191) (lf 13087473688)) (node (lf 1237015) (lf 1630403) (lf 7986798647) (lf 1966147)) (node (lf 35736342732825) (lf 14430150867) (lf 3277083) (lf 35736342732825)) (node (lf 92919941079177) (lf 68725718605909) (lf 3391845) (lf 92919941079177))) (node (node (lf 6198790635083801870468) (lf 1126003273486385306) (lf 16040960235) (lf 16107405340)) (node (lf 118209782210711) (lf 56630687899719) (lf 114852565098911132447113276) (lf 16107864148)) (node (lf 11476983971) (lf 121510330671253) (lf 3359031) (lf 11476983971)) (node (lf 90673421238059478307602444) (lf 12913148743045081579550) (lf 3482023) (lf 90673421238059478307602444))) (node (node (lf 927837191354318982) (lf 9298023808194401632412) (lf 13503516619794991923246) (lf 15033794604)) (node (lf 720660063086346376) (lf 745551) (lf 1974497) (lf 139653412798566)) (node (lf 15369281669) (lf 999917878962176150) (lf 3178821) (lf 15369281669)) (node (lf 1450033) (lf 8634112179769926238370) (lf 3383707) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 12617810068) (lf 1071984270166999206) (lf 1835143)) (node (lf 46731190509573) (lf 35738356228129) (lf 111830139851395718072385586) (lf 138550948364346)) (node (lf 4228112411) (lf 909391) (lf 3260687) (lf 4228112411)) (node (lf 1384489) (lf 123709622395033) (lf 3408215) (lf 1384489))) (node (node (lf 22541666164741) (lf 31339772715033) (lf 16175145189) (lf 16107372568)) (node (lf 47830836387863) (lf 55531042054213) (lf 8523849851) (lf 117661166649416)) (node (lf 123705863954585) (lf 14430134419) (lf 3178785) (lf 123705863954585)) (node (lf 1044928033423917192) (lf 68725718491165) (lf 3539301) (lf 1044928033423917192))) (node (node (lf 24740957921293) (lf 68723839311931) (lf 68726792478821) (lf 13087604776)) (node (lf 18143619768341) (lf 8486430125394151096454) (lf 69826438225983) (lf 125358687682646)) (node (lf 55528088969251) (lf 990909030104334484) (lf 3522871) (lf 55528088969251)) (node (lf 8707709976289488437388) (lf 15101321377) (lf 3506547) (lf 8707709976289488437388))) (node (node (lf 11879456905) (lf 69823350956091) (lf 9372022478413690945710) (lf 102266795671606)) (node (lf 972865490711117960) (lf 1794253) (lf 3187075) (lf 972865490711117960)) (node (lf 56627600613411) (lf 1777753) (lf 3457353) (lf 56627600613411)) (node (lf 35737416605713) (lf 107598678076773038304280612) (lf 10201653272) (lf 35737416605713))))) (node (node (node (node (lf 1204357) (lf 132503030800529) (lf 1062977070778040516) (lf 12214255623)) (node (lf 1812127763) (lf 69823350956063) (lf 958547) (lf 12214460470)) (node (lf 1286173) (lf 1053962173398220994) (lf 3326211) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 14564384981) (lf 3244363) (lf 88859811084653856798556166))) (node (node (lf 13221666949) (lf 93696104730989123407855654) (lf 57731273498697) (lf 16912539772)) (node (lf 117108525703317) (lf 11806208975238511067168) (lf 8389566565) (lf 14228676692)) (node (lf 12819095707) (lf 132505178546321) (lf 3277079) (lf 12819095707)) (node (lf 89462576903014139050622984) (lf 6241869851) (lf 3211609) (lf 89462576903014139050622984))) (node (node (lf 92918464454789) (lf 94905178124558541550600218) (lf 16175145129) (lf 100066027552796)) (node (lf 84023517438318590189256710) (lf 97926681079912863791333380) (lf 16980598971) (lf 1835087)) (node (lf 8265006124671624773776) (lf 102762974726248130400632852) (lf 3522857) (lf 8265006124671624773776)) (node (lf 10994736881380318601250) (lf 123709890863261) (lf 3506535) (lf 10994736881380318601250))) (node (node (lf 95118293049477) (lf 12685107373) (lf 68726792233005) (lf 16107503656)) (node (lf 84628054252196339615170568) (lf 128106595131529) (lf 14093884494345342271550) (lf 15302656100)) (node (lf 15369281699) (lf 103367511432038939215151174) (lf 3391803) (lf 15369281699)) (node (lf 11879702695) (lf 6913040483) (lf 3375485) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 3959840803) (lf 61029808365607) (lf 13422362631)) (node (lf 945840594210685075) (lf 105015911309487) (lf 974931) (lf 126456051843126)) (node (lf 121508719763613) (lf 14832771277) (lf 3547567) (lf 121508719763613)) (node (lf 127005875314855) (lf 14564384921) (lf 3375445) (lf 127005875314855))) (node (node (lf 319495) (lf 12752183462) (lf 1621353597059530792) (lf 94568200896536)) (node (lf 14295474325) (lf 581699) (lf 8523800663) (lf 1835203)) (node (lf 1318945) (lf 5704933395) (lf 3473689) (lf 1318945)) (node (lf 89464347826477860678582280) (lf 14967087323) (lf 3342687) (lf 89464347826477860678582280))) (node (node (lf 110511187435657) (lf 855787295844155546) (lf 7315742763) (lf 117658213859356)) (node (lf 118209782161559) (lf 7822338331541218279556) (lf 2072701) (lf 117661971955796)) (node (lf 11208532131) (lf 119311307530437) (lf 3457325) (lf 11208532131)) (node (lf 59926672416811) (lf 69825364451415) (lf 3211631) (lf 59926672416811))) (node (node (lf 1302673) (lf 12684992669) (lf 1957999) (lf 13087637548)) (node (lf 119307280507029) (lf 8560262142083443769480) (lf 2089185) (lf 17047486590)) (node (lf 125905424130181) (lf 103367511432038389123694614) (lf 3440961) (lf 125905424130181)) (node (lf 12819226791) (lf 15369789603) (lf 3473789) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 1540244) (lf 128108608413863) (lf 14362001415)) (node (lf 15944596496389) (lf 1581121) (lf 811091) (lf 13087752250)) (node (lf 2214846491) (lf 15906611405) (lf 3162383) (lf 2214846491)) (node (lf 6715398561535624495238) (lf 119311307448473) (lf 3490133) (lf 6715398561535624495238))) (node (node (lf 1368199) (lf 104465886920854) (lf 132506789404841) (lf 116558433779736)) (node (lf 30238247673875) (lf 1728707) (lf 7986667575) (lf 1966275)) (node (lf 35736342732817) (lf 14698586323) (lf 3326235) (lf 35736342732817)) (node (lf 128104447402149) (lf 68725718605853) (lf 3424613) (lf 128104447402149))) (node (node (lf 7379382255801213173892) (lf 1548349) (lf 16040943843) (lf 94569274638376)) (node (lf 6715326495144419672198) (lf 98530627489893313900199942) (lf 14020088509751603462204) (lf 138552693194836)) (node (lf 15235113123) (lf 990910679573217476) (lf 3408183) (lf 15235113123)) (node (lf 8707709976289488486564) (lf 9371954918371161129118) (lf 3359091) (lf 8707709976289488486564))) (node (node (lf 3288604689) (lf 1564735) (lf 132507192090855) (lf 126455380754476)) (node (lf 972865490711134356) (lf 876623) (lf 1974465) (lf 16913399932)) (node (lf 8412490009117514285188) (lf 972895731106496662) (lf 3211591) (lf 8412490009117514285188)) (node (lf 35737416622125) (lf 1876069) (lf 3408255) (lf 35737416622125)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 1044962122311188646) (lf 15301927012)) (node (lf 10268876947) (lf 35738222010417) (lf 2056419) (lf 15033958464)) (node (lf 6375596055) (lf 1695943) (lf 3293455) (lf 6375596055)) (node (lf 26940786663461) (lf 15101272217) (lf 3424599) (lf 26940786663461))) (node (node (lf 40133852209157) (lf 35737953443865) (lf 132506789388489) (lf 138548666662936)) (node (lf 47832447000599) (lf 55530236715013) (lf 8389615723) (lf 15034024008)) (node (lf 88521223381137) (lf 14698569875) (lf 3227943) (lf 88521223381137)) (node (lf 1044931881915957384) (lf 12839352759550854397980) (lf 3359079) (lf 1044931881915957384))) (node (node (lf 24740957888517) (lf 68723570860061) (lf 59930565189677) (lf 109962437656616)) (node (lf 48930482233367) (lf 8486466157489704943750) (lf 14093884496544902529118) (lf 126458199326806)) (node (lf 55528357437477) (lf 990910679573102740) (lf 3178809) (lf 55528357437477)) (node (lf 3288719399) (lf 15101304993) (lf 3252619) (lf 3288719399))) (node (node (lf 14026940553) (lf 35738356211759) (lf 16175194349) (lf 105565330604086)) (node (lf 10404368998033204142098) (lf 1925325) (lf 3195139) (lf 10404368998033204142098)) (node (lf 30239724216359) (lf 48934106603593) (lf 3490121) (lf 30239724216359)) (node (lf 35737416572945) (lf 107598678058756990325784612) (lf 10470088732) (lf 35737416572945))))))
set_option maxRecDepth 524288 in
private def p1222287 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b428e854b0a6a071407f82488c2b059410a45218142085a169c2d306f109660fd825886330e6c31c42d98632148416c4613847208ec316460d88a61c72302c43307da180e205840906260b3a2ffc63f09e618e22fec4b1044d17d635686c70c36140a18bc31706260d722f5c3eb0a211796250835a802f189400b45e38c3a178a2f0c6270bc1177e2fe85de8bbb18242ee45db8c2a1a5a2ecc6190bb5175631085d88b9717fc2ea45c58c3e172a2d8c6290b8916b630185b08ad318142d6431f8c2215a2183c613060d0ad601c82b485bf0c7c16f42db863e0b6a16ec31f05b90b6618c82d885af0c6416b42d9855e0b6216bc2af05ad0c1e3068306802b0054183400b80160c1a009c013060d005e35b80168bc71abc00b45e18d72005a2efc635002d177634180168bb71aac00b45d98d66005a2eac64b002d172e35880168b8b1aec00b45b18cba005a2d6c66f002d15a6352801686030c0400b42b5856a005a15bc2b7002d0bee17d801685670acc00b42b98572005a001c569000515362b4854c8a6f15a429b42f98b5a0be2036c5ad00d916a62ef85ca8ac7177c2b1453f8bbe14fa2b9c5e50e8113fe2f284fe8a2b179428a45178bc6145a2a3c5730a8d15462b985508a3f178428f451b8bd6146a2b3c5eb0acd168e2d885a28aff16c42bf458b8baa17122bec5d50af90eb62fa83ac893b177424e451f8bb6127228dc5d909390eb62d483ac85f3162c17c406d8a3e01b228bc51700d9141e28d806c8007141c00144e78966139a2c2c02d0ee1153e18e858488f708e4390404580560112040c0810a9d11d61048746818b00b40624187805e061a163c2ad058d0f5e18e847487ab0c6c1ea42c5855a0b1216cc03105b10b5e01882d6818f00b406342cf85660b3a02cc03300b10156019805480af00cc02b40d9806a036206bc03501ad066601b8198832f00dc0cb419b806e066a190c32107ad0b4615982d086470c8c23d41538572054a1fac2b907e90f6619083d885bf0ad416f42db856a0b6a23ec32308f90b7615a82dc8a3b147403644ff89fe000a2e7c5670bd617da2b2c5f50ac914462fa85108b0b0be423a85850bca173a3c8c3cd06e51e3e06a8230846f00d401b82368f1b1d24269478b819e0de23c4c3d3079e1c7229ec06d0a2e178c29e45d1897a134a28ec5d10a391e1e25e84e28f0b00ec07c437581960dd23c1c323063e108239cc231045e033439c478186560daa3bfc4650de11df605a83748ef702d41e6837486770ddc1bc833b07ad1a5637a84b50d2912de37284b70d2916362c682f88ef3099c10d47778976111427d477581d2165c1544725846608c40f787248ee714c41fe4771817602dc281472d84ba1cb23b0c2bd0ec11dbe13782148e931d241a3476d83121c6a395c0bf096e08a22dcc2d5082910de21b806c8a631cac2dc452d8bc214b2287c50f0a61146628c806c8a8b02bc10b450b8a1615123b5c18f045d1da604482168ecf1bf40d845438bc2150a390c20904f206043ac8721035d1d960d882a70dfb1bf42a1476381a608ca12dc25b0ec5161e2c382f88ec704d4151476187ce0fea3afc0cf06ed1d761d084ba8b570e0c02180ea8b130624117425984b20a82282c5ab05f214142c4428982fe0a2411345978dfa14b209ec13d0b2d1d6e06782328eb312d40c082268e5b130c13c84d10e060a82127c2ab049609d2092c4a70e590416128824f099604940824757830210ac0d6459b8bea166a3aac44302de06f23a9c28305411d462aa85e68b0711642524203840601d227ec4fd0b060be2273c229044e03040c281830a05052e25e84d0828b0514037814a89cb139c24584e48e9f1314121474d89221254271474b89a61c0c15247498bda164e2f085928a9f04842a7474789620a3411447458592101a3a1c3ef08111d062c282f885230a4403a473f8dda098c33a473d82da086239bc25304aa048c39b473b837e053c0e04739831a01d20ebc1c903ad1cde0f680748e6b0fb4203472f82ca1cba29cc5eb0a711cce0b4820503811cc60c781bc8e5f09c410a472d897a119426847018e020ffa2a7c3e1028d07560ea854f09a11cae2ea85ee8e53062411947278b7217542ca4725824601d229dc50f0a75153e2f785d50a9d16d62f585b48e47058c10a45338bca14ca353c09f042d15262f285488d2f1a9c00b45b78bc216da305c6970c16005a291c5e30a451c862aa85408e3f0fbc205471d80da0be428c85e50b091c6e1178233025203621a7c4a3069e102a38cc3c506b112e638182a8880b12e4202835a8e2f0e6425d4715866a0dda384c0a3042d17ce27087090be5170e2f085c28abb143c2ae47138bea17ca388c33909491c3e2fc85598bc21562386c18f045e107c21083f103e611ea2cfc5e10b3d1c2e19b84a48e1317d42b54707866a0dca2ebc3bb09a5165e0a180748a23175c24e404580da011428b85e30a2115e6057821a8a4315e4284c06d0a121482236c46d02e61022286c50d0b2d1c1615187038ada17a62f585e88e0316cc2dfc5f50b7d1bfe113856b0aab17d42aa415382a60fd237ec5e10add140e001806d09fe179428c45018006140c28045918baa16e22b8c50f0ae1154e2f58590890f000c17c85010bbe161a21bc5170bc6154a1a6c437031e06fa181c303002d0d161a284870699) (q (ReplayFast.packedGroup 6 0xa6c14f84f109da07dc0fe86ed0dde119409284bd095e179c2f687130b6e138427183cf07a6141c03685a90ba6127c217872107ad127e25583e708e2100416087a286df13d427c86a086331a7c11d868c85cb1e6c10b4291806600dc0df4051864618f2025c04b063215da025c44903ea070425d839b0f821f4c172804b037601443258291065f0dbc34f429184761b6c197869b042a086413480b3011200dc364868d031a0a44118432f8da20cac376868d065e062420cc79b0431097e254825e87e309bc10e43ad89ea1a321b7c4f70dd50c8e27a863885cb0df42bb4051889201440e042b9841209743ac875109a504760c98232818b1c4c2cd84bd095e0f3c1d6836f0f0e0474062407d837601f40de42ab831e10ec20c82ab008e12040df408d845e07cc2748233011a0aac2c1832285570fc411784e906450a4e0c786b90f9d011e019818f08761e0c3e7841f093e0fcc119822f068e04a40f9804700e907a621d84bb031e1e0c119822f006a04a40f4829306e21f3c20f84e903e6127c1f9870d00ea0d1c101804706990a4e0c78233006a10ec25d871b0eba03cc16d8731083e05ac0b182b883d3063c1178233025200d421d84bb0f06022406980c90432085c1558169052607a40df82e50f9e13ac3e642e585ca0b6a275c43b031e08cc01a87830192034c155822f011208640b48217052607a40df825702da04a4147826b00ea014416d87cf0e1a11bc27a86ef045e09dc37684bd09d613843f6c4af0db513ae2fb85e90dce049433a429389d60a4c13a41e9831e08bc1198129040607a4044821701a610ec386829505b609ac3a084fa8fbb00a415b477382ce085225fc4bf08ba134224cc773024910c61db87dc87d310c41f4447788ee0fc420e44138eb2060424c84128ab7086400e80568a070e1c25d449b866a0e1c1ac4461897e1184268417f82fe05ec281422b896a02fc1c082d50fda0dac24d84970456156c20a47ed896a16942d0855d0b1608ac24c84148fd70cd41c382d70e2a0cec095835906430ebc19047e989c21c3c11647e7896a02fc3f2c2d50f011a960578718850309bc2bc427f850209fc11e855d0a8e06b40d7816102ba07fc2c285190d4a08aa3f1c09101c51f8622184ba8fbf10ec25d47dd8982134a3edc43309751f6604887d782b608623eac285050e1c723e9c449072a12ea3e8c2a30b2e03a23e7c43b08411f3627481f305291f061c685768e3f0e2c25d469b8f821a6a2e3c0ab02e6086226bc3e70432085c0ad825707fa14c426b4517887a1c7a289c14b05061c12203c26305410dce2e3836c86770ddc1b9812b0112035a096c379067604b43c742cf8c4a0b3c20340618a2e144c03047cb852a08c23e4c371083d15ee2df857a8f8f0cd41ab47c5814a085a3e1c49708010b3e01482ce8347109c1f3859d0b4216d42be858b07fe0b8c0d184148e4f1c9c1a147c189ea1a622e3c5a30b8d136626c82168ecf1bf40d747498ece0aa2305c25d0c1515de22484ba865f12a404c83bb0e92097a16bc3870e0d081e247832b065e105427f857705ad080e10382028f7f05a413382148a2b095c10a40638216043408e80630a2a14622adc58b0ab51ef61ac802705a1121e01e809701d5117e24a84e084f7117c13d433386620ccc24343d186d60db419985010b0e0f4428340bd817a02e428146a58416083427f464989460d6a305c25704c609943368649042a059430582168bdf1a9423285910bde13423ddc0e901d602d40488233043205e40ad81a68edf05cc3b747a9895202641dd87a904bd1a9623286a48f73107c20d81f183e2065a1fdc3fb092e0d0a3dbc675042a085c0b2879a8f6b090c122844f01fe14dc2c645ab847e026409a85aa865b12a419683b50f4e134a3d9c4410f630e6c25d47af82e605d40b387ad8c8a14842b4446d8ca602b423647ab84de028410d467f847a08fc33f4795842a085c0b881650f2912e625c84d28f5317b42c983448f4f17b42c983428f471b1c3d1446d8ca602842ea43e987da11b213dc3e90d49045e13d811705451e76108832f0a35097e261825f0bad045e08b8244851707842a7428984120a2205dc20901760a2a2e6c1f9050a0a822a4c5490a3111a63ce824285f311a417c85cc8f4b188c35a871c8f47186c356871c8f4307fc09c82a88f3f195413786788a0b19441378674877f14141df479b8ca2028405685e287d70fac3cd41b1807a05840d8428b851608a23cec2110a011e6e0ae83fc8c170284056860a803306a400c81ae8f33028405685de8f2f09f412c45eb805a00ac0744347856e0ae425242c78b1a13f40018575041e17ac1634309868e0c241a447958142005a3c9c13304f60a8a3b8c32d074a0d1a08cc1190236138a26fc31d0636137a3b4c46f08391d1e02180e68e830e6c2a542ab845e08cc38d82ab0ed11c861f483fc8d7709f412d46b986e208ca35bc0b90a01035606a83768d670a1414385068d63067c15446af83f619d2355c5470a1e039a352c15f07f9039e0d881af02b605e410c8233012202d40734697845e08cc09480d981120362341c1350ca119be02186be8cbb13cc325c4f10dd518d60a7819881ab035419083728c5308c411981ef033118961f684330811187e20d841f03e20c8a30cc2bd07fd152e21c84ba8a6b06041f384148493) (ReplayFast.packedGroup 6 0x1cda261c3970e1901d61cb8074877f118c1df402786ae009c1ac44c18a1606b225fc7c9046512d622386f2892310ec38b448984e61f120cbc16b032d120e13787c483bb07d40ee440581561c5c10c84050903059c0ba847d86720ada0cbc0a9043905560aa819686db02d41b6445984c60c3a22bc26b042d104e0b9877887f70604112433384120cca1f1c1fb04c608e414183e30ea6122437f43f584d608521cbc3970d990f8e3a9870302950e5e27a86c886f70e6c1c5818c86eb098c203870302490dce1368614845b1554112c22d09220892178c39f07c50bae17882eb08720b3a1b8c16505010d7633386f108521bca1a6c6f1085a1b0a19dc38f07420632199c28d0bf90c8e19e837486070eec195837f07ad093e1cf84bb084a13d42778213015602a4052809f006e1f6c12782670602064c1f981ed89aa08bc0ac81ed05290c061a3830306021332127c257006e093c2f082b7056a172c2ed85b1063e17142b484bd0efe1d7c1dd82bd0bb20dfc191424f83260fcc117824f02b1075605281d4827714f409d432f829e178213fc3e70962060421484150b92170c2ae85f9035f1d343ac400b86b2002c21740d7830212d4021827f035d001e19a8707067604ac217800701ad06be0c084b5008615742a38759045a1d5c0d7820b02c207fc0fc8584865b05e43b442b18e8a0b241cb8648840f0ac4103429388760a4a163c2ad058d031619880c4840f125c103432389520fea0f3c4b303cd09e611c827886330e041b9417f805e05fa05ec4b5082500b601680bc862f0c6c3c4430f894e17ba186c2b106650c2636587a4824f00dc392400f801e049a182c37f0fcd0bfe137879485f7130419642ef847e1e82126c23d04990b7e25384be85bb109c27c415381b6054a16cc03105b10b6e0528798859f00e416f42b980720b72148c1550331079e1bf82d5065612ac1f38427057a0ffc2d985bb0b3615fc286836b05c60d2405a803b012203e20cdc0490eaa07040f3819a84ab02a40b582188397072c12a408180a603f4177808101f109e62618279057109360c0842b045508161f3842707f906f601b871a83670fb420d861f05fe1154167418d80720b6a0a9c01d0d2208ec350401d89ee13d4191801d0631049e008876c803b007427a84f7088e0dbc02584bb037a0e8c2d184f500b600dc16d844709ea13c40238219042e05b40b4812704d2054c0c682fd066e0f0c168835c831b06341d986bf0dce19d437484a708ca109c26b418d831a06cc2668711068d06ce17f830305a20ce41ae418d89460fd41ae82ff05a1054e0c783090841049e01b844703d209d4093833902a606cc1ae82d105fe0c4c186818c836706cc1e54153860a132c0a9870a83670bfc18b830f031b054c252824d045e06340d9847d0905049e15982fb06020adc1e5835c808f028c2f1401d89ea111c28186d109ea016c27a836f0dde011c13b858909ea111c11880370f1e034c36485e304060072023c4f500961afc27a84f7088e0dbc02581bd008e0eec328879b0432085c0b582690bc60cf406982330462023c0c68057824e0a52023c4f109ea0cbc025836f09ee0c8c02b873f088e06f430e84bd0952134c2f38713008e11bc14982dd0dd212b427183cd0522178c0b5834d043204d43cd4057888e06f4399820502d21efc00e81bb0bc6015c0c680d300de1f2a1a6c16b003a14540fa874a808f0c8c1c184bd088e0dbc02584e509c20f3424784ad008e0a4c31082dd05220d340dec163031201f603e81bc869b17540b582190a2a06d42364291867a034c1bd401d82d60072023c4ad088e12041488047069a06340c4847d08b2115c252833d0baa13ac00ec219003a07021a6c1bb037e08cc00f816301a61752023c447069a063c25d823301a60dc40234293852612ea2dcc26d0206044a2d4c42707ce16e22d1c16b016208622adc223082906f62ad81bc8b070e4431c44d5846604a4117425384ae09a4129449d86d6168c24e4373896a0b5405f837308210fee26a85ed0b2616dc1fd44f989561d82276c339043213ae0b1816b056d002e1e483c30015094e12984d0885f0d6c1ac831105a100de01a803704650eb60c4879a86df13bc27686ea864f063c1194309845e08cc09487cc853f12b4142847309c1094e261869a81a3148406887230bc5034605680d083ab09a410b41b581320eec1eb4145873615da070c4c704d6094a068c16b0439012e025808386de0cba025c04b01061be427786ea8107012c27a84ed0ddd012e02584490f62016e32586ec80970a7c25784db052e012c22484cf097a0eb4253805104761ec427d868d0c3a1ab436486c70c3612ec21787d306fa056c0b1816b02d21b442f186750e7e0cac232812503aa179c2f885ed00b61c4c2b885510b26074407082a504ee09f4118822f0d36022406881b5031a06cc10b807504d20c9c0a2808281c30a7409c80e10232138c27087710612078c30644e984c604921d6c051075a05b424fc6f109ea1b9a1d6c23b053e10bc1d68690885f12f43e084490976086410a87d306fa0e6c04882570c3a1b4419583d7077619443cd80a10ed90f5e254878c853f1f04036c6e109ea1b6a025c449009612ec3e0839b0db6112425d839b02da1b9c22484bb073605a43e9815b05c20674363861b0da20cbc37586750956))) (q (ReplayFast.packedGroup 6 0x2ac11c828303f607c41ba83e30ade1b9c22d8543043206fc0ad86bf085606a2101c6ed0d3e080c3bb86be8407129c11c828305aa107c13f85c90b820f3c1e985710bd2173415385d105be080a158c69f0cca03bc346817f0da2192c15884ef0dd10ac637684a903020c840e6849b077609e434c8267042e085404f80a90561126e32885050f890c8637684a904720a0c33a873f03e215ac2b685550bd20ccc2e88699014f0eec0ea8650804302ac01080a68257126c1ad82c905720b5c1bb812b0641029e19a849b06b613bc3bb83110572029c1e545b18bce134a053c3af05ad0086053833509361ddc20281e70042043c10e44d98156136424d45a38aaa06bc3bd83fa8b43155438982290ef61e1a2bdc1f10f2e1a72293c45704a2085404f80a902a21772292c1650b95147626283330e1e138a286c5f304b113fe05280f68397040c0e5801285a70b4c20a41d782ca075a249c161092505fe1cc817e883f06042d4417f883e03bc34f86d10ca205fc254805a82ff0e8435f838f0db61994346823905061b4430d86ad0d8e192c3768265077613ac2e881b3026e04c42f385f1013a02542aa857102fe07041058500854f07fc09b82a689e307ec13082a089d712a413287050ba112260b98214883f0e6420f402380460b4220fc10701de1a34332869f050608e41d0833b09121bb405282170a0a09a405e81fb0d3215ac1ba82090aaa1b9c3ac841f0dd1125e0fd837488e717c42b881f0883f10cc24b41f183f6101a08fc41f0836053c0f840c782ea178a05ec2570a1a141200cc5bf0aaa0a0c0c08759035e0fec05e820b041a047c23980c70a4a149c00c84fe892f0fb43dc841f0012053c302417f844e08a4060817e884311bc0bc842089270b0c1ff41af8aaa1c4c0d7447d850609f433e40198a3a07fc00c41e7885e00a41ad40ef8dde03bc0f384bb088e192c27d436d887e0db401a443f80a6012401980ab0432058c0b6847d085d0f7606480f9824e03da01ac0ab01f2086412a803502c613ac159835a849706242c483ef03da092c0ac436d813e032407c41e781de199434f861d0c961bb425e84bb09de1ddc21284fb0dd21afc15c843d025a1b9c36d83e708b219d417384830ca2079c36880ab042e0ad410c41e783ce1f6418142e784ae09943e28650852b1b8c25e8294856b099c0b88165085e0ce418042958dc6198c36f86dd0ce60f9c1874123891200dc25d80ab09b2115c10c835f06b200a419c82b7029e13541178295024601c407e82e700b103d62cd836d01e904b6067812c856305942f14273819e01ec096811d013e02a415a423584ce19ea101c3bd0f4507062e683dd054613c4154407b819e03e407b807b024d06fe21f82b081e715ec17140ef81de09cc1c783a107321ba436d86bf0da203cc394823302f205bc11a821882df056c0b686e709560f9c21382bd0e0216a2079c38f0db60e8435f82d507321b4430e837d016a032406680f30f0216842c5814702de080c375416f8e7606fc0e085e302f205bc2d486e6828f111c37541238246051c14a436782c605ac2f14235813e02a42f1413b85460a8403b81f7027503d6389859b0b7e0d9c249849709c608d420a40ef81de1bba078c0c90c5103be1c783a107321b6c35f86d101de192c12b86ed097a03c410c8091014a0c0c32840f18c961bb425e80ef04ae09cc374838f0db60e8435f82d507321b441be85a30776194428280f101ea02d406487810b3a17a409286e702ea059c2f145a382b612a419586e905aa199421584d30b46179c373859b02ce1e0405a86288b470f9c15e872707fd03be10a8217013e02a407785a30bc503d6118823303de03d22d1c14f046516161cc86ce8aff07ac148453d85420a8c0ff813a809f00cc027450d83f60a82285c6e30bb2098c0b8867281eb0294118806f01e913c60ff86b287bb04c409b850684e707cc139406f814a075410c8295003e01ba139c2730dd61a7c21a84f107320cec1d0838f06fa1bbc36d86bf0da21944376832b097a12a41dd826509a617b42c9834305760af437383ed0e6a11fc20d427387320cec1d081070f8a0294139826901e21a7c10c815b0dd610d41ee86ef0cca1afc36885050dce1bb4255842d057a119427484f98a62100a1eec3dd043200dc1f6817508360c04064823101ea1f34037c06f00b107ce0c7833b087607ca0d9c4bd060504fe21981b281e303c409f812689ef08640b5842e89df12ec21a84fa87bb0fcc1ee44e58db212bc36740118022139225bc6fb09621a4a246c6f9089f12bc3704021866a029c07e835b004210ba20bc7ed0ddd0f760c9841e828f01c40a3404f809e01d21bcc695095a12c43474307896e12c4257868a83731904258863081f70e7c3ef80cf0f8212ec15c837907ba1d6c0dc80fa859b10ec22482b883e7107c2108233045e03240f982aa85971234242842d0c3105263ad84170ebd048622784ad095e1b7a089c641095a18ea002c00d000a175203cc1110226048403c8148802b0b3416583070026005415944e5832606f201cc03500720dda227c44f0de908d60bc82770469113e25986e485f3113c17c43978d820e0436f4007866a001c1bb400b872e002a096c3970259080e1cb820280270e5c0094015872e005226bc3970e71049e1cb8126827b0e5c09e44cd872e) (q (ReplayFast.packedGroup 6 0x134c2f68593012202a40768303069615a433882bb03220bac192807480b712f414c828304fa09dc022869b042e0854012805b0d4e0e7c02f85dd02ca19aa02fc6a7042e029410a8025012208c425d822f019e04140a781b70bb207ac2e58303052210e418f405b804a18c4317823102ca02242ef404580b6011402f868c808b136c14b80ff001218e404786650136011409d82690d32041c25e84a904ae1ab4363820900c215ac2b685550aca17a423a80bb048a134c26880b7074e0ee43da406189b60a5c07f80090c72023c332809b008a04ec1348699041212f4254817f0cea095c30d86c7080e0a8c3c981f703fa14242d780610aae17dc23a872b0f0e024c06f83d507520ed41eb4061897a159c2f4874f039e134202fc08f0cca136c14b80090c7203fc04d80450276041c0bf867500be15b42f484e90dce05b4125841880bf136c14b80ff001218e404786650136011409d82690d32041c25e84a902fe19d412b86ad0c361b1c203879303ea07dc0fe85090dd616bc22384bb06fa017c0ad836702da0214373812508ca179c2f885ed0e2615442db878709c2018417d81bf08020f541dc8451062d018630d86c705860b042fa80610386074a02fc219075a06ea022c17f0cea095c363827704fa0a0c14282870d321a3413582690dda194434184a9097a0eec04c84d30be215c4287853b055204340fe805f046202d407280e3070601120bfc267044209f434c40ff81fe016a0bdc6510d0605fa07fc201011e199426d8297001218e404d80d10275026e00e86ea811f016c26d8297001218e411f81e502f6088433a81fb04ae1ab436384cf095212f409d840706ea041c134856b0ada15bc373869b0aaa159438985e90a5a1e1c27082530ba2118422d8467076a1bac2b9858d087a023c3cd821902ea178c042809b0d1a082405d87b48137116c047879b0a6e1a6c11f86ad0c361b1c26d82970976015c1be86db07a61ed407f820f048e000c0f1809b02721462110c27104de04ec376421d8aaa1c4c199832d09c105ee26d829703ca002431c823f0c961bb425484bd0276041c10e869b04ba05ec2bd81fb044105ee26d82970c961bb40048639047e079409d81070f6d021e11f85e7010e15540bd8332810f082412e84bd047e179c2f885550aca1c4c2b88475051202ec3a782450f0e1384177808708a60eac124421d852e136c0048639047e079432586ed0276041c25e84a9043a07ec0f8826304430dd42b686e70bd2134422d86eb087a0b94047c1670e8501e608180790b72023c03484a1067e072a10ec675052e136c0048639047e079432586ed02760dcc08382e483cb0a5c26d80090c7208fc13e86990402095c135826704d21bb433a86510d0612a425e81e484030a0c346827703c107960fd83bb0971078610a8231042e08bc0128089029e178a0efc025065d015e01b821902ea059c18080d30ec60cf402b82308337099c244416b84ae098c13283110c160854031802502d5065e1c6877682d71efc39187ac821f077c0f087e88137026c08740dd84ca18ac131860b062218bc1b982da8127026c04980dd0452089424a820b09c207942fa416382d6058c00b4057811e07bc02b418b82a619620b7c0a1015a005a031c6430cae0dcc05080ad0b59006e04c823f0a5614b429c85530ade04341a282a905461734177801b061607ec031414784ee0a0c13e86310d3608c4117826b08ae0854044814f004a177a09dc6510d0604661dd84ea821f00f407540c38b1614ba060c4370401002600486ee814f02941f840818592086c240835a8013008430e864b001202ac10e84ed073212440cb8359059e020204ec4650a25002632586ed0d3e03bc01082a70db600243758447097500263468283097a1b4406085e70e26138423785ed0b260cac254837d07420cec35f809d00121ba421d841b07ca0fb428f86e704120af434c80a7068503060cb82e7095217441dd86510a0a0294274873d0dcd002635f82d5081a1b44195868d0b361e040a38221044614440cd816f07ca1b9c3018009021d02761d086bf06760df40cb84a9097a0a0c06085550e26027427086e908de10ec3e7841b02f2062c1f6833304aa1b9c34c85e3057a1efc0ea809f0cea194410c84e908ca0eec0ad826081830b9c25484bd0506186c36380db0ad6179c3a982a30ba2052c1dd86510a0a075409d81cf0d32046410485cf0e9d02761d086bf05aa0df419582e7095212f4141861b0d5a1b1c2aa859b0e261e04270829f0186030419183bb060613ac04e813709ce082c2fa43238506186c36380db0ca214140ea813b0d3215b41048333081e146a190c42109c1066e16a842707ce146c24e85c10ab5065e39181970d4e178a087c443033502061bb80530892020408780fc8623095c10b421d81560e2419a835b06b20c84188821d021e0f2c1d7832307c5087619a835b043a1c24391816b00720aca13fc27f0a0500d6055843f006a0ce41bb43e3887e00d21bbc21902da13da190c0ab087e03f2158c7bd0f8d0a9e1c784bb04ff111c27d4261837e17b2101c723032e12ec2238016837f16dc2c987c30685032e19e80cb09760b341bb41a9813e17720bfc26105450086077817f0d1a199434f861d0562192c376802105ce1b6c27786e9035219d424d85c704061b9a0d4c6eb0302) (ReplayFast.packedGroup 6 0x1bc41f3830f0cf205c4045c165002d018602280610116026e3d986c28117199c1ae8061012218f405280a9013e022c3ad822f04ee1bdc07684bd0952000437886550dc20f9c1dd808d065613ac2f385ed0a2204c409b87130b261d3414f84e106960f3c23882c10611022e37b809b01161bca04dc2650a2a053c2e5408b82f2022c10a814f002d022e25e84a90002188c36586b50de2195400b83e7011a053418785e70be217b433c85bf0ae216dc13381c109261a6c280820704221442030c061012218f4052875b0dee195437082650365018602282e1015a199c048863d014a02a404f8061042a1dcc0b985cb0bc2026c2b440618c7a095c37b82e1057202dc05280910196195425e8045011a179c04584bd006e09dc13e82310d36066c03040cb8caa026e25e8001011a026c2f8857103e209dc11880cf0dc102b606680a1873e18f2000c04509e6000406d80450196007402586c30002036c02280cb003a0a5c11f823b0316136c01b80ff02da1f8410c821504960e2c04886f70dc212f404d865504d20284056830081ff136c022800101960a5c11f823b0316036c00e802907061bcc37b86f102760af433c87bf05fe1a6c3d48654819708fc02e408f832a064c09e8177003e03f2037c4bd00dd016e0a080a501f90006022805b0002023c1cf87df0215023e04780fe80030434085805b0002011427a839f019615dc36140cb808a13d406581270de601141cf87e1008a13d40a184f30ded050e37882bd06fe0cac25e806f027602643cf87c481970b8415c8045073e12ec25a8045073e1f8427980cb09ea080c34886f70de212a425e83e7027619e43cf87bf011a1a6c2f382090e26144427183290f2104ee27484650bda16dc16e412789ea1b82086c08f0217016c02284f502031a4411c866681ff184c31840f787720c5a066c4bb09ea112a042c39f0fb5016e042805b016e03fc076404f873a04f407b80fd019a013a07fc0450e8203ee27a86c281db0114070c4f50de502de02280e1016d03961cf87e081c30e7c06fc4bb0fbe12d205bc0b7008a0316279802a816f02dc022839f09ea1f6c37940bb89d211940af84f880df12a403740b785c201141cf8037097613d422580b70eb601ec0a48193012902de14b804505c2133c1cf84bb09ea112c25e84db016e1b84195837f00b2026625486f10caa0af4037c3bb0f4e023202cc099006e0e7c0ea814109fe03f4064801f00b20c04038819300de08ba05bc091014a1b8432a809b84ca0c0a04cc215049e086204ac0a9013e0ada049c463062d023625482650bad016e042821f000201141cf84bb09e613d402d819d01f615dc3f082cd0482158437b804509ea12a40b586e106561b2c35a86f10d86022c15e837f0b1e179c17d834305be0ee42b9405b808a13d427986f70002021402d804509ea103425484bd0de21ecc36182b9011a195413283bb011616c2046c4f5073e050405284ff043203240b38175002d022e25e84f5073e166c3898787079a1e2c370837f05aa022c3c08143016a049a045c37f05aa1e0405a84ff01ee1954048830280bf09943d7851480b7011427a84f30dee01141cf84bb081a13d41fb844b05c20f9c2558425097a199c22c86790906195413283bb09a6179c2df87130f0e0f3402d86e10eb6033c0bc82d280b712f402284f5073e12ec21284ab07ce116433c84830caa09941dd84d30bce1c4c27084710bda16dc249829f0f0e17c42b885bf0d6a1b2c311832b079e016c1b08415034206941fe82a508c604dc18b405b89560eec26985ed0b26179c1a183d70582024404a8217058e099c34d404d831e1f7c1c5837b0f9e02340de402988761f7c1bd84c280030a0c13b8001005211f4318869304d6131c29340298002016c0e6827d04ee0114026805f046e08c41cf822f09e6033c06484bb029e13d40db85e1015205d400f80fd07c204f40ca802880bf18cc31f845704d6131c070802504a2022c0a885de809b000413e80450d360854135802b89ea1bda000c001008a0a0c27a86908003011413b827d053212f404280010d360e7c02f4001810a016c13b80450002084c026839f0056017627a8666809b084c25e8299053609f413b80450d3609a411b84a9039a08c411780b5019e032427a804d09a60eec32a404d873e12ec21284f5029e05e40ce815b0bce17c42cd8547035600ec07e83e1027a065401487b302ea0c7c2ec85d506fe1f92014c177089600a4175400184fa1a6c1348000805708dc26b804d028603f2000c085097a12a402d8299053a0a1c141827d04ee01141188219019e024427a8655077600ac26982410bce17c42b0855f0ac61c4c29d85330a46137c086810b00ba1acc01880010c2e0314080402b808a02141cf84bb084a13d413b822f02f208c406784bd0952016c14c829b053a0a1c142827d0776134c2f385f10e2614ec26f810d00ba00ac3d984bd0dc20c0c361402b89520eec26985ed0b6e17c42a385510efe1bc40af827b07d606ac0e881c700561522047c01d0c79021602284f50c79016e13e8277008a016c0428093011e026434e82710cd90266135823481270a0c23e86930cd60fd422b872f02e206a2047c6a7042a085c11784f303bd02160a3863e80b7016c13e869b008a099c27a867880c3033c339832b019a03241cf84a90776)))) (q (q (ReplayFast.packedGroup 6 0x13c03d839906da19a4279812280f7136c33086d7013613cc36984ad01dd013e04a805900520a5c267807b07320db4027866680f7136c14b866101361b4c2568075801213d436a40598052025431b862d0b0612ec223863c80530164014819d012a136c14b807500f613cc010808f0732048a047c6d309ca0e3c139407b812a00a402c819d052e013c37b407589b60a5c25680c5001101662ff8029833a025414b84cf00a200a4027c4db09ea008425780dd009e13ba014c4cf09b60a5c01484fa809f0e3c2c2402980a2013c267809509b60a5c0148037010a1014369402980a2013c04a80290daa1bc41cf80ab00f6086410b8037097a133c0ce84db052e129c379874100b2079c060818d09460cdc0478275045e13542118277051e01d41ec846f027a03f403f82f10766134c2f38713091a1382027c4db052e12b4028800909ea013a052c4a708520f9c1ff853109a501c621480a4809f0144206819d012a00dc067804f0432059c0ba862901920d1c15985db07321792027c09500a2033c26d8297095a0024206819d01ca00dc04a86d50cf20e4c10c80ad02e20594027801700e20f7204fc09f0cf1039620684bd033a02ca067c0ab0da900c6018802f0829025600084b1095e12b426d80cf006e025406e843509ea12ec31c838f0db503760898121071e12ec27a8445057204b204ac63d0dc2025437940d7841206043ac80a70aaa03e2067c1b906f20c1c348838f086a12ea065c4b10aaa1c4c22f872a813707cc3ef4085810a13ea04ac0cf071e047425d807b012a026a060c173056902de11e80b6814f12c405340b7885a035a054c4b1016d013627a804c814f0a3428e409b871e0522043c67f031501de25985a880d3099c0eb401384da004a011c315004501960f5815480c7098c12e80690cf101160b9806280530994131825701ba085c3e286a7042a02a429286448003011427a8001005201141a084db00ca1bca000c04509ea011427980010052026c022401f8ea211d2000c01f00520114000838b0fc100060438029003e0004370816d0dee188c35a86910a2a01da03ec44302da01f2050c2830d21000604380db0052007c000800f0dc2028437b80f102da19540b7821881430cac00f8087070600a40ce827d0d361bdc06584bd0caa05ac0da4087803e00a402280e50c7900a602284f3010e007c0ce8001008a136c05086f70c461b2c37880c10d36182c13e80f10206049405385f10de615c401487df0f261a441c580f70dc1040e32a879f0e4605bc10b40c189521bc43658623003e0674000804509b61efc33c816b0efe029c37980290fbe1a441c585130dc204cc07b40a7803e011409d81450d85028600f819d00020114050869b098a09f437b86230d961bc431e860b073e15dc3ef86c30de604ec33c8169014e195412f83bb0bce17c427587130ae204dc098829f01820a82050c1450f7e02843ef86f70d861bc4379813b0cf103fe2cb86ba803f0114279801e81f315ac07c40f7817e0a0c25e837509d2043c0fe85e70a0e155429f872b044a082c0c34077850612f42548001060a16942ce859f0ae217a42fc82a10546052c2e8878709c20a7c03b844d01ed03ce2c085fb05c60d943c340b78b4a167c2ae85f906420892046c0f30a69001632980050ced0096012856e80370e0c00d401f803e021e27a8044804b14b42a180e6803f1bdc0128667003e0114043808b84c6097413286790d36018432a408780b60112034c69b00c309a41b9806080b71b2c31184a909b60d0403287410de21b0c1a68383057a02ec33c82ff0caa006e09a83bb003616aa00fc6670c7a01141cf86b5097a12a42068001010a12ec3a086f1084a1b0c15e80bb0cf2027c305869b04fa02dc348806908c6117404385e7011a19543cf805b014e1a9c00f808a810f082425e85550aca1c4c144824509c21e1c1d5854e80d312f4268872d0bce17b42aa85b70666067c20140638cae018c3bc40658fb61ecc1bd813e80c305bc3bc8171002e0034030400586e60014236877902e21754030c10300c216e4088806900ca1334265801280c30f041e380138396132400940258dee199c03084a900021b2c35a86f30d220a0c0c080ff01e2195401283f701961a6c19982790412155c2aa83b9076a159c2f4856b03e2182c25e824305f2052a012c00105061bcc07f80f10caa060435a86cb0c4612f425486f101660f9c33c879f004a1a6c19982790412021c2ab855507720ed42b3879d0ad6182c25e814b022e1ed2012c52106e60854012821681ff060414186cb0c4612f425480010c7a03fc34d851d066609e42aa83bb0ad6182c07c40ff83aa027c32a867908e6023207cc5cd0546046c29e409f84ce085c10a86a70152022a00cc2830ad615bc2aa85bf035e150c1fd853506ca0062030c6670de6018400080450dee12f404f869b04fa03c432a82ff0cf207ec12c80b30ade1ecc29685430d860e0c215874681e304d408c409f81b60d0404f867903f602cc3d986c3070610ac02186ab0be20234076c655019709a410a8773042e1484012c025002d02ce1ae86f1014b0f9c22c409f85fe099c10a8217004a059405980890c5101860308219013e05d40b3863d01e2005a04fc667008a02b41cd8061006e18f4027807101f2032437b835d042e086437984bd04ae) (q (ReplayFast.packedGroup 6 0xdc06684f5001e002c2768376801702c40518016800701bc0068009047e067401a80db085a00440278387066a001c15c805300061a3414184970dd610d432885050cea02bc005835b03ce11ac23b802300ca076a001c42d047e129c25e81350d1a0a0c25885130546118c22e861b0d5a1b1c0014053870e0cd427a8067047e129c25e81350d221ad43658623050612c428982a308c61174001c56b0ada15bc38985a10bd2150c270820b041a10c4145858d0362000a027c18d00a61ab402184db060e1ba4375843500f608fc25384bd0db61a3414180bf009e1f44054861b0ad6179c09981390b9a134416f84630f460c5c198836880a7014c1c884f5008608fc3488655005e0a0c05783c5025e125c1af879f00460452029c043047e04d401784f500f61ab436d861b0d1a02fc3638052805f1a443708283017e0e043e84011801200d4008802f006a0cd41c384db052e0164035c4f500cf1a9432a402f885a010c11f84db026a0e1c19a8039033a0a5c02c806702b6057c10c80a3005d019e14b8059070e0cd401c819d0e9200b40fd80d3005d01661c3808f006313bc15c402f89ea033433c80590162005c0b283f3032605640e481ec8023003401a802f006e067400480db00221944004823f0a8a09a434d827d092e1412008c39109ea033432a8011015e0f1438c821906be0ce43ee402f805e1ad427a86ac805f002409a842d008608fc036838100621d2401781f903fe01ac17982f505ee1b2c27a87a28063002411f80db02b6057c02482190cee02c405180110ad100be09a842d008608fc01680b500a603a401784c10a5d00b6118823304ee05e415186fd03590036004823f094e12f401a80db081a12b415c8031000e0034351860f0d0a1af414180bf07f6155c2aa85590bd215ac2fc84d105be0bbc2e680930f0d001e1c38006801b002402184bd00e210a41f384ad081a06742538077011a00b404a82950d16185c327800d016e02bc137837102b617c43d5877909a2176434d845b00ce077423d4095849a18243358647015e09bc1b8868d07221c642bc8091867205c415b400d895a02341f3842900ee010c11f84a7097a1a2c30b82830eae02dc04885410b7a17c42fd8133027206bc10282df09a60a7c006408d808610a415782ad0d521a041c0808c80ef0c7418d86c506321a1a016c02d095a12f404a824d0c0e01da04ac02d02ba058409a84ad047e129c3458617050602dc0c08513054617c4231845d0ad610c42aa8587044e0834280402d826a010c11f80910d0e1a04303802d0d15024614187570dfa0a8a018c03100df1b0c27a86be806300d420682b9033a136c0188387019a023a029c135047e129c25e87d10eea03a40ff852b0bd2014c2684031801200d401884bd00e201bc04284290d8e002403d804302b612b420684bd0122186c35680768123002411f819d00920a5203bc2d5070205740b0823f094e04d403b84d105be10c41fc84630b0e0c340d1850101720daa03bc5e70be216fc2b886b100ed00c620682b909b601bc04780310d7d023e1c3833505ae035417e83af056100c625e80710062021632885050a8900c6363807b0d5a00c203dc3810db500c609a842907ce12b411f807b0062030c2f5407b805a1b6a037c40d033a0e44066405385be10c423187d4805b0b541c0804308520f9c11f81350e9207e40ff8053076e0ef403785290a82121c07481ad02fa00b2037c4ad0b7e1c4c2088471062e1f543c34053826a0e04021823f094e12f405285d1057e179c2f885bf0ae2143c03b81c101d205f435b403580de00d400480db00a612b406f83a309621a3425680798dd61ba4223818f052612fc3b18479055501d62538263013901be01a80530da21bb425880090d1a199437380750d7e073411f84af095a123c0218383057a10b403780790b321654355857d0b2207e40ff82e305960b640ad82870442085203cc48f090a0d240488505042d01d635f8485057a10b405d867480a700d400086d0806b13d401a4051894e119424c4035806a00a4256844f0716037a01ac00909ea00d2027c0bf0aaa032c21082248093002409a82150432099c048869b01fe03aa01ac0290916123c25686d50cce1bcc37b86c300b60e0c03180988053000436a402180460b4418981d88033128426484cb002a0d5a009c07907920f0c009400d88c60e9438e400980a200a426d8297009e003400c8021001212c41bc84910cb100861cc80ab09e6189c33484ed0fc2008200cc39909b60a5c26780350032002201ac39909ea199c3e9803480430d6401083df01f900860298049085d0036028804f0052136c14b819d001a0314010830709b212da006c19d00a2013c1cc802909b60a5c267800d004200662778378801b014402784cf0052136c14b84f50032003404286f2801b13d4267819d073202ac26d80a10de604043788741092e19e410c805902ca05c4006801680b3085c06082188033014402780ab062206741cc802901420064080869100b2171c33c4059830207ec203856b0ade15542a1821907f6056c05a8785034d0066256840d097a0674028802906ba1b2c35a86230166040434886f1013e00640c084a70d360a8c19982790412035c2ab81090ace0912027c09500a200a434484db052e12c403a402980b200a404a84db052e) (ReplayFast.packedGroup 6 0x8b42b5400d82da1efc10a867504d205ea005c4db052e09fc06d800f02da08640588046800f001400984bd0006002406d84db052e002c003869b002a008c00e87eb057210cc1f684fb07d209f434686650cea00342b58796802b136c14b801500620cd401c871505ae035406983af0762006a00ac0190029001e06d84db052e001c01080310fd50086003801d89b60a5c0c6801d08660fb420d811f09f611fc312401d803a1992003c4db052e001c277833500720ae4095871505ae035404483af0996006e3e38027094a0fbc159401980f61afa003c6bf006a01ec0108135000e0062005c005002612f4001800909b60df41c3818d00161a6c13e801500460c1c332801d08660fb420d811f08de102c00d84e106a617ec2b880bd04350056332827d031a12f400a843307da106c237801b047e09f426d84170a1a021200ac4db024208fc35f86db0dd2010c375842b002a02140fd80250f2d0056021823f04ba09f409a825b0fa215c405a80f3046200b411982bb03de056c28b819880170e1c0c6800b002a00bc332401588660fb420d811f0812102c1a78014805f002c1c3801d8d7e1b6c346824d0dd1005622a84a50996005200dc4bd09b604d4132801d054615ac389841709c1002e010800b06fa1a0c01a801984ca0074151856f0a5a150c33286bf0086066c35787ba801700bc1be8035000f09dc13286650462066c05a867503f608fc341866f0ee900160098003000a0e443f040058026000c00480050d36001c02e802304fa12f4005843307da13d4348800d0ad607c435d86790caa05cc140400d89620872005c4f50de60ae401186910d86060412680a700761b82003c00500260e4427a866700061f6c15c84bb084a1a6c0098009000e19e43b781730caa1bcc13e8009047e096c2b58713095a1e1c36183cd00860b5c02483810dc1001e11f82b904fa07ec3cb856b0ade1b0c37987130a5a150c02184ad0f0e039c1e6838105ae1b82002c0130006002400d803f04c6099412b83910016003400c8005000e010200cc39108660fb400c86450d4a15e419a818d023d001e1c8824d000e0cd4035403f89ea00fc333839108660fb400c8023097a1a4433c8283096207ec150856b0aaa1c4c3c384e1079a11bc20d841d031a05e419a877d044900660b9841308160d441aa8019094900fe01f86668083011432b403f80460e4436186f30d2210ac0c0828304561b8419a8067006f168c008c1350021008e14b823b010d006e0098003004600241c884f5003612ec0cd84250cce00dc0bc8233045e02d413b86c301da19e4021813509e207ec3b2856f02b614b43f1821880770f3416b4037801200dc02186c2806f066c0768679026a07ec3b382a8803708fc33340138026000c004801b0da20004258868d000212b422180db097601e41d1401b8026000c004801b0d3609f4368800109621a3400084af095a136c14b801d01e21b6c37586e9087a0fb42778057097e064c3cd401b80361b4400e80f1006b1944017c2690a4208543b980c680371b44141868d04ee006c011c25704c6017a00dc61b0d8e1afc332801b03c209a4328401d847e1992009c0030012004c34d825d01b6007427a86d5003f000433384ad00b61bca009c0db0026007600e84f5003e1b5200ec44309b6007200fc00109621a4200ec04d09ea1c7c09080288027017400e82650025007627a80ec802713d436a86cb0d86188c00d40118ad60a8a001c0030dda00ac001c49f0006097434d80350012099406d80110ca2095c2bc80af052e1cfc1b981710026178a008c26509ea018c32a400d8c2219c4326837305020244352400b8a8a191a003c6730c9e0dcc14086a50672142a001c0350012036c26d82970006002c0068387000e0ae427780db000e0ae41c384f50fbe199a006c00b000600d400484db052e003400e866500220df42778396803b01741c884f50fbe1bca006c009001a1afc004807b0cca004614b800902a6004400e868301a21b6c34682690a0a02fc34d801f09d1007614b8153003900861348544803b1a3432880750a0a0342008c29702a604d437584470db61a341418075017e1f4433a803b0e65003607d800d026a0e4402e84f500ce195419c80af02c60862006c2970022054c27a83e7084e01dc26d8307094e00bc37086910d6a188c01f8041070202fc16a82830a2608ac151846308ba060c0c2800c80230f9c213807709b60c1c25386010cb6198c32c8381017e0b5411d82830a2608ac3e882a308c611740c18185007e0104006c56b0b360f42005c003006a002406d800b031a004432f800d0d82013401b400d8012036c206800d0d7d002e26d82970016016406d801d01c1002e19a838709b6103425682b9011e002c27a813500cd002e15c82d7079a0e1c38a80d309b6023c19a829709ea03341ed816306ee1f1c013800b05a216240c4831304ee1e1c2fd85f70ae217a4152812503ea19e4034802102ae07b2008c003006a00240c6801100461ba401bc2970cca0c9c3b581e9031e04a42a287cf04d21f32011c0db001a0076026805c8023002406d840d001a004421383e7010a194402880af0fad00463758107001201ec21380db0db6199416a801d088e004433a81690e6600ec024401187ce12b427485e70be216fc07a8571082213740bd400d8722))) (q (ReplayFast.packedGroup 4 0x1bc40388181050602fc33c822500c215540088654802b085410b87410d2e005431a4007800213d400340158d2e01cc0f780d90461002e0058003002a0e3400d4015800600541ca800b003712ec22286ea80330a5c0cb40158016000636884db082e0002009c2970eed002e279800b00061ecc004800309ea0d0412b800f00261a6c26280150dee1ad4365879f0de21aec253856d0bd20b7c268843108c615cc2c684fd0b0e169c2a685750e82051433380090d7615bc296856d0b6a15ac3898565026a1bc431186b5098a09f400182e10de60d74256829f07ce138c00c803d090e025c07183630709006616283ff02ba0714234401580261a6c13e800309ea003c1cd85770dee1bc424b86668027099c27a8679000613d437b84bd028a1d0433380b30de5003e001800901b608fc0258666801713cc005400d89ea1b54004800309ea00ac0a2801e8017000c1cd8257001215dc27a86d5003e00aa001c65d0005001e2278028800b097413e84a7097a155c2aa85590ace17a42b585f9048a0b7c0a585d10d761e1c1d583be8007000c376802b0007000c00484db052e004c0028007001a1a6c005827f052e054c13e86db0d1a0824395855502da15ac35d8651015e0862006c4db052e09fc005829702a6036c36d868d050602fc03e800d02f2) (q (ReplayFast.packedGroup 3 0x143e9814500010016003864b0009001e2798005800a1bb40158005800e000c00284db0031001e27a808b000600141c6854b0012000c27a8005001a003c1c680070cce0cd4379869100ce0a0c01b4007800600141c6800d066a1a9427a800b042a085c3d987090162003c00386670de2125c00b81650cf1001e005827704fa08c4117869b0afe0412002c4db0006001c1ca801300061d0400480db0006002c00a802309ea001c1ca8341059e0044002844105920bb4174803300fe020405880548023022c37b40058dee199c26d83070012004434d847d0dc21ad436586910de20824002872a802312f437086f30d22) (ReplayFast.packedGroup 0 0x41800106de1bbc27a86f88003000c00287c10006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1222287 : (runProg 5 (evenMask 217) (s1222287,get4 s1222287 0) p1222287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h56 h89 h90 h92 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1222287 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1205 u56 56),Z2566,Z3899⟩,⟨(R u71 Z369 71),Z1559,(R u128 Z2894 128),Z4036⟩,⟨(R Z625 u5 5),(R u101 Z1898 101),Z3321,(R Z625 u5 5)⟩,⟨Z926,Z2232,Z3660,Z926⟩⟩,⟨⟨(R u65 Z65 65),Z1344,(R Z2645 u123 123),Z3930⟩,⟨(R u90 Z472 90),(R Z1628 u64 64),(R u121 Z2940 121),(R Z4075 u56 56)⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z3390,(R u71 Z736 71)⟩,⟨Z972,(R u124 Z2269 124),Z3721,Z972⟩⟩,⟨⟨Z159,(R (R Z1418 u26 26) u60 60),(R u124 Z2687 124),Z3959⟩,⟨Z509,Z1729,(R u57 Z3111 57),Z4109⟩,⟨Z797,Z2117,Z3508,Z797⟩,⟨(R Z1022 u92 92),Z2359,Z3786,(R Z1022 u92 92)⟩⟩,⟨⟨(R Z269 u5 5),Z1514,Z2762,Z3990⟩,⟨Z558,Z1818,(R Z3233 u64 64),(R Z4143 u56 56)⟩,⟨Z880,Z2175,Z3582,Z880⟩,⟨(R u7 Z1139 7),(R u128 Z2481 128),Z3861,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),(R Z2589 u122 122),Z3906⟩,⟨(R u65 Z415 65),Z1564,(R u57 Z2918 57),Z4041⟩,⟨Z656,(R u37 Z1910 37),Z3328,Z656⟩,⟨Z945,Z2253,Z3666,Z945⟩⟩,⟨⟨(R u65 Z71 65),Z1364,Z2651,Z3938⟩,⟨(R u90 Z480 90),(R Z1632 u64 64),(R u57 Z2952 57),Z4087⟩,⟨(R u71 Z748 71),Z2064,Z3432,(R u71 Z748 71)⟩,⟨Z992,(R u37 Z2287 37),Z3733,Z992⟩⟩,⟨⟨Z181,Z1473,(R u124 Z2693 124),Z3964⟩,⟨Z522,Z1752,(R u121 Z3149 121),(R Z4119 u48 48)⟩,⟨Z809,Z2141,Z3519,Z809⟩,⟨Z1054,Z2373,Z3792,Z1054⟩⟩,⟨⟨Z293,(R u90 Z1532 90),(R Z2776 u56 56),Z3997⟩,⟨Z571,Z1865,(R u128 Z3246 128),(R Z4148 u48 48)⟩,⟨(R u90 Z901 90),Z2193,Z3613,(R u90 Z901 90)⟩,⟨(R u71 Z1163 71),(R u57 Z2493 57),Z3874,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1254 57),Z2615,Z3916⟩,⟨Z440,Z1591,(R u57 Z2922 57),(R Z4046 u56 56)⟩,⟨Z701,(R u101 Z1936 101),Z3351,Z701⟩,⟨Z954,(R u124 Z2261 124),Z3708,Z954⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2674,Z3943⟩,⟨(R u90 Z486 90),(R u37 (R u1 Z1677 1) 37),(R u57 Z3012 57),Z4092⟩,⟨Z761,(R u57 Z2076 57),Z3439,Z761⟩,⟨Z996,(R u101 Z2316 101),Z3763,Z996⟩⟩,⟨⟨Z186,(R Z1495 u89 89),(R u37 Z2712 37),(R Z3973 u48 48)⟩,⟨Z531,Z1761,(R Z3180 u64 64),(R Z4133 u48 48)⟩,⟨(R u65 Z843 65),Z2152,Z3534,(R u65 Z843 65)⟩,⟨Z1098,Z2395,Z3823,Z1098⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1544 90),Z2817,Z4005⟩,⟨Z579,Z1870,(R u128 (R u124 Z3301 124) 128),(R Z4154 u56 56)⟩,⟨(R u90 Z907 90),Z2205,Z3619,(R u90 Z907 90)⟩,⟨(R u71 Z1174 71),(R u121 Z2525 121),Z3879,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2632,Z3924⟩,⟨Z453,Z1607,(R u57 Z2927 57),(R Z4058 u48 48)⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1971 7) 37),Z3384,(R u7 Z713 7)⟩,⟨Z966,(R u124 Z2265 124),Z3715,Z966⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1399,(R u124 Z2681 124),(R Z3953 u48 48)⟩,⟨Z497,(R u101 (R u65 Z1704 65) 101),(R u128 (R u124 Z3095 124) 128),Z4100⟩,⟨Z775,(R u121 Z2100 121),Z3452,Z775⟩,⟨Z1006,Z2346,Z3780,Z1006⟩⟩,⟨⟨Z190,Z1502,(R u101 Z2740 101),Z3982⟩,⟨Z541,Z1791,(R u128 Z3200 128),Z4139⟩,⟨(R Z859 u89 89),(R Z2166 u122 122),Z3575,(R Z859 u89 89)⟩,⟨Z1125,Z2434,Z3835,Z1125⟩⟩,⟨⟨(R u71 Z362 71),Z1554,Z2839,(R Z4013 u56 56)⟩,⟨(R Z596 u92 92),(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3309 124) 128),(R Z4164 u56 56)⟩,⟨Z917,(R Z2221 u123 123),Z3651,Z917⟩,⟨Z1187,Z2560,Z3883,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1215,Z2567,Z3900⟩,⟨Z386,Z1560,Z2908,Z4037⟩,⟨Z631,(R u101 Z1899 101),Z3322,Z631⟩,⟨Z932,Z2238,Z3661,Z932⟩⟩,⟨⟨(R u65 Z68 65),Z1349,(R Z2646 u123 123),(R Z3931 u56 56)⟩,⟨(R u90 Z476 90),(R Z1629 u64 64),(R u121 Z2942 121),Z4079⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),Z3422,(R u71 Z739 71)⟩,⟨Z973,Z2271,Z3722,Z973⟩⟩,⟨⟨Z161,Z1469,(R u124 Z2688 124),Z3960⟩,⟨Z512,Z1732,(R u57 Z3112 57),(R Z4110 u56 56)⟩,⟨Z802,Z2138,Z3510,Z802⟩,⟨Z1028,Z2362,Z3787,Z1028⟩⟩,⟨⟨(R Z270 u5 5),Z1515,Z2770,Z3991⟩,⟨Z567,Z1842,(R Z3234 u64 64),Z4145⟩,⟨(R u90 Z892 90),Z2177,Z3583,(R u90 Z892 90)⟩,⟨(R u7 Z1145 7),Z2483,Z3866,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1250 57),(R Z2591 u122 122),Z3908⟩,⟨(R u65 Z418 65),Z1565,(R u57 Z2919 57),Z4042⟩,⟨Z675,(R u37 Z1912 37),Z3335,Z675⟩,⟨Z947,(R u124 Z2255 124),Z3668,Z947⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1365,Z2657,Z3939⟩,⟨(R u90 Z482 90),(R u128 Z1636 128),(R u57 Z2954 57),Z4088⟩,⟨(R u71 Z749 71),(R u57 Z2067 57),Z3433,(R u71 Z749 71)⟩,⟨Z993,(R u37 Z2291 37),Z3746,Z993⟩⟩,⟨⟨Z183,Z1475,Z2696,Z3967⟩,⟨Z523,Z1755,(R u121 Z3150 121),(R Z4124 u56 56)⟩,⟨Z810,Z2142,Z3524,Z810⟩,⟨Z1058,Z2379,Z3795,Z1058⟩⟩,⟨⟨(R u7 Z315 7),(R u90 Z1533 90),Z2783,Z4000⟩,⟨Z572,Z1866,(R u128 (R u124 Z3291 124) 128),(R (R Z4149 u48 48) u56 56)⟩,⟨(R u90 Z904 90),Z2194,Z3614,(R u90 Z904 90)⟩,⟨(R u71 Z1167 71),(R u57 Z2497 57),Z3875,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1331 90),Z2616,Z3920⟩,⟨Z444,Z1592,(R u57 Z2924 57),Z4048⟩,⟨Z703,(R u101 Z1937 101),Z3372,Z703⟩,⟨Z958,Z2262,Z3710,Z958⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u124 Z2675 124),Z3944⟩,⟨Z488,(R u101 (R u65 Z1692 65) 101),(R u57 Z3013 57),Z4094⟩,⟨Z764,(R u57 Z2080 57),Z3443,Z764⟩,⟨Z997,Z2329,Z3775,Z997⟩⟩,⟨⟨Z187,(R Z1496 u89 89),(R u37 Z2716 37),Z3975⟩,⟨Z535,Z1765,(R Z3181 u64 64),Z4135⟩,⟨(R u65 Z847 65),Z2158,Z3545,(R u65 Z847 65)⟩,⟨Z1101,Z2401,Z3824,Z1101⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1545 90),Z2824,Z4009⟩,⟨Z581,(R u37 Z1873 37),(R u128 (R u124 Z3302 124) 128),(R Z4158 u56 56)⟩,⟨(R u90 Z908 90),(R Z2217 u123 123),Z3620,(R u90 Z908 90)⟩,⟨(R u71 Z1175 71),(R u121 Z2529 121),Z3880,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z2641 u123 123),(R Z3925 u48 48)⟩,⟨Z455,Z1611,(R u57 Z2928 57),(R Z4061 u56 56)⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1973 7) 37),Z3385,(R u7 Z714 7)⟩,⟨Z969,(R u124 Z2266 124),Z3716,Z969⟩⟩,⟨⟨Z141,Z1400,(R u124 Z2682 124),Z3955⟩,⟨Z499,Z1712,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4102⟩,⟨(R Z780 u48 48),(R u121 Z2102 121),Z3458,(R Z780 u48 48)⟩,⟨(R Z1018 u92 92),Z2348,Z3782,(R Z1018 u92 92)⟩⟩,⟨⟨Z247,Z1503,Z2753,Z3985⟩,⟨Z546,Z1813,Z3211,(R Z4140 u48 48)⟩,⟨Z864,(R Z2167 u122 122),Z3577,Z864⟩,⟨Z1127,(R u128 Z2464 128),Z3837,Z1127⟩⟩,⟨⟨(R u71 Z365 71),Z1556,Z2856,Z4015⟩,⟨(R Z597 u92 92),(R u101 Z1890 101),(R u128 Z3314 128),Z4167⟩,⟨Z919,(R Z2222 u123 123),Z3652,Z919⟩,⟨Z1193,Z2562,Z3886,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,Z2583,Z3902⟩,⟨Z387,Z1562,(R u57 Z2914 57),Z4038⟩,⟨(R Z647 u69 69),(R u101 Z1901 101),Z3324,(R Z647 u69 69)⟩,⟨Z935,(R (R Z2244 u48 48) u60 60),Z3663,Z935⟩⟩,⟨⟨(R u65 Z69 65),Z1362,Z2647,(R Z3932 u56 56)⟩,⟨(R u90 Z478 90),(R Z1630 u64 64),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4080⟩,⟨(R u71 Z742 71),Z2055,Z3424,(R u71 Z742 71)⟩,⟨Z975,(R u37 Z2278 37),Z3724,Z975⟩⟩,⟨⟨Z164,Z1470,(R u124 Z2690 124),Z3961⟩,⟨Z514,Z1734,(R u57 Z3118 57),Z4116⟩,⟨Z807,Z2139,Z3512,Z807⟩,⟨(R Z1046 u5 5),Z2368,Z3789,(R Z1046 u5 5)⟩⟩,⟨⟨Z287,Z1516,Z2771,(R Z3992 u48 48)⟩,⟨Z569,Z1853,(R Z3235 u64 64),Z4146⟩,⟨(R u90 Z895 90),Z2188,Z3589,(R u90 Z895 90)⟩,⟨(R u7 Z1148 7),Z2488,Z3868,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),Z2594,Z3914⟩,⟨(R u65 Z428 65),Z1566,(R u57 Z2920 57),(R Z4043 u48 48)⟩,⟨Z678,(R u101 Z1932 101),Z3337,Z678⟩,⟨Z948,(R u124 Z2257 124),Z3670,Z948⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1366,Z2663,Z3940⟩,⟨(R u90 Z483 90),(R u37 (R u1 Z1666 1) 37),(R u57 Z3010 57),(R Z4089 u48 48)⟩,⟨(R u71 Z751 71),(R u57 Z2070 57),Z3434,(R u71 Z751 71)⟩,⟨Z994,Z2299,Z3756,Z994⟩⟩,⟨⟨Z184,Z1477,(R u37 Z2703 37),Z3968⟩,⟨Z525,Z1758,Z3155,(R Z4125 u56 56)⟩,⟨Z811,Z2143,Z3525,Z811⟩,⟨Z1076,Z2382,Z3816,Z1076⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1534,Z2792,Z4001⟩,⟨Z574,Z1868,(R u128 (R u124 Z3295 124) 128),(R Z4151 u48 48)⟩,⟨(R u90 Z905 90),Z2195,Z3615,(R u90 Z905 90)⟩,⟨(R u71 Z1169 71),(R u121 Z2516 121),Z3876,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2618,Z3922⟩,⟨Z447,Z1603,(R u57 Z2925 57),Z4049⟩,⟨Z704,(R u101 Z1938 101),Z3373,Z704⟩,⟨Z961,(R u124 Z2263 124),Z3712,Z961⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1392 u92 92) u123 123),(R u124 Z2678 124),Z3947⟩,⟨Z493,(R u101 (R u65 Z1698 65) 101),(R u57 Z3014 57),(R Z4095 u56 56)⟩,⟨Z770,(R u121 Z2093 121),Z3446,Z770⟩,⟨Z999,Z2335,Z3776,Z999⟩⟩,⟨⟨Z188,(R Z1498 u89 89),(R u101 Z2729 101),(R Z3976 u56 56)⟩,⟨Z538,Z1773,Z3183,(R Z4136 u56 56)⟩,⟨(R u65 Z849 65),Z2161,Z3572,(R u65 Z849 65)⟩,⟨Z1102,(R Z2404 u48 48),Z3830,Z1102⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1550,(R Z2829 u56 56),(R Z4010 u48 48)⟩,⟨(R Z593 u92 92),(R u37 Z1879 37),(R u128 (R u124 Z3307 124) 128),Z4161⟩,⟨(R u90 Z910 90),(R Z2219 u123 123),Z3632,(R u90 Z910 90)⟩,⟨Z1182,Z2537,Z3881,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u90 Z1340 90) u92 92) u122 122),(R Z2642 u123 123),(R Z3926 u48 48)⟩,⟨Z458,Z1612,(R u57 Z2929 57),Z4063⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1974 7) 37),Z3386,(R u7 Z719 7)⟩,⟨Z970,Z2267,Z3718,Z970⟩⟩,⟨⟨Z155,Z1402,(R u124 Z2684 124),(R Z3956 u56 56)⟩,⟨Z500,Z1726,(R u57 Z3106 57),Z4106⟩,⟨Z791,(R u121 Z2106 121),Z3469,Z791⟩,⟨(R Z1020 u92 92),Z2349,Z3783,(R Z1020 u92 92)⟩⟩,⟨⟨Z261,Z1504,Z2758,Z3986⟩,⟨Z547,Z1814,Z3231,Z4141⟩,⟨Z868,(R Z2168 u122 122),Z3579,Z868⟩,⟨Z1128,(R u128 Z2471 128),Z3840,Z1128⟩⟩,⟨⟨(R u71 Z366 71),Z1557,Z2858,Z4034⟩,⟨(R Z598 u92 92),(R u101 Z1891 101),Z3318,(R Z598 u92 92)⟩,⟨Z921,Z2223,Z3656,Z921⟩,⟨Z1196,Z2563,Z3896,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1227,(R Z2588 u122 122),Z3905⟩,⟨(R u1 Z398 1),Z1563,(R u57 Z2917 57),Z4039⟩,⟨Z652,(R u101 (R Z1904 u69 69) 101),Z3327,Z652⟩,⟨Z940,(R u124 Z2252 124),Z3665,Z940⟩⟩,⟨⟨(R u65 Z70 65),Z1363,Z2650,Z3936⟩,⟨Z479,(R Z1631 u64 64),(R u57 Z2951 57),Z4086⟩,⟨(R u71 Z745 71),Z2056,Z3427,(R u71 Z745 71)⟩,⟨Z991,(R u37 Z2285 37),Z3726,Z991⟩⟩,⟨⟨Z179,Z1471,(R u124 Z2691 124),Z3963⟩,⟨Z515,Z1735,(R u121 Z3138 121),(R Z4118 u48 48)⟩,⟨Z808,Z2140,Z3515,Z808⟩,⟨(R Z1049 u5 5),Z2370,Z3791,(R Z1049 u5 5)⟩⟩,⟨⟨Z290,(R u90 Z1531 90),Z2773,(R Z3995 u56 56)⟩,⟨Z570,Z1860,(R Z3236 u64 64),(R Z4147 u48 48)⟩,⟨(R u90 Z899 90),Z2191,Z3591,(R u90 Z899 90)⟩,⟨(R u71 Z1161 71),(R u57 Z2490 57),Z3873,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1253 57),Z2607,Z3915⟩,⟨(R Z436 u89 89),Z1590,(R u57 Z2921 57),Z4045⟩,⟨Z694,(R u101 Z1933 101),Z3339,Z694⟩,⟨Z952,(R u124 Z2259 124),Z3707,Z952⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2672 u56 56) u60 60),Z3941⟩,⟨(R u90 Z485 90),(R u37 (R u1 Z1672 1) 37),(R u57 Z3011 57),(R Z4090 u48 48)⟩,⟨Z758,(R u57 Z2074 57),Z3436,Z758⟩,⟨Z995,(R u101 Z2304 101),Z3757,Z995⟩⟩,⟨⟨Z185,(R Z1494 u89 89),(R u37 Z2710 37),Z3972⟩,⟨Z529,Z1760,Z3158,Z4132⟩,⟨(R u65 Z840 65),Z2145,Z3531,(R u65 Z840 65)⟩,⟨Z1080,Z2394,Z3820,Z1080⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1543 90),Z2806,Z4004⟩,⟨Z576,Z1869,(R u128 (R u124 Z3296 124) 128),(R Z4152 u48 48)⟩,⟨Z906,Z2196,Z3616,Z906⟩,⟨(R u71 Z1172 71),(R u121 Z2523 121),Z3877,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2630,Z3923⟩,⟨Z451,Z1606,(R u57 Z2926 57),Z4052⟩,⟨(R u7 Z707 7),(R u101 Z1939 101),Z3382,(R u7 Z707 7)⟩,⟨Z964,Z2264,Z3713,Z964⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1393 u89 89) u123 123),Z2680,Z3951⟩,⟨Z496,(R u101 (R u65 Z1703 65) 101),(R u57 Z3015 57),(R Z4096 u56 56)⟩,⟨Z772,(R u121 Z2096 121),Z3449,Z772⟩,⟨Z1000,Z2339,Z3778,Z1000⟩⟩,⟨⟨Z189,Z1500,(R u101 Z2738 101),Z3980⟩,⟨Z540,Z1787,(R Z3184 u64 64),Z4138⟩,⟨(R u65 Z856 65),(R Z2164 u122 122),Z3574,(R u65 Z856 65)⟩,⟨Z1124,Z2432,Z3833,Z1124⟩⟩,⟨⟨(R u7 Z342 7),Z1553,Z2833,Z4012⟩,⟨(R Z595 u92 92),(R u37 Z1880 37),(R u128 (R u124 Z3308 124) 128),(R Z4163 u56 56)⟩,⟨Z913,(R Z2220 u123 123),Z3644,Z913⟩,⟨Z1184,Z2541,Z3882,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,(R Z2644 u123 123),Z3928⟩,⟨(R u90 Z469 90),Z1617,(R u121 Z2939 121),(R Z4072 u48 48)⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1997 71) 101),Z3388,(R u7 Z723 7)⟩,⟨Z971,(R u124 Z2268 124),Z3719,Z971⟩⟩,⟨⟨Z156,Z1411,Z2685,Z3958⟩,⟨Z503,Z1728,(R u57 Z3110 57),(R Z4107 u48 48)⟩,⟨Z795,(R u121 Z2109 121),Z3501,Z795⟩,⟨(R Z1021 u92 92),(R Z2351 u48 48),Z3784,(R Z1021 u92 92)⟩⟩,⟨⟨Z264,Z1510,Z2760,Z3987⟩,⟨Z553,Z1817,(R Z3232 u64 64),Z4142⟩,⟨Z877,(R Z2169 u122 122),Z3581,Z877⟩,⟨(R u7 Z1135 7),(R u128 Z2477 128),Z3854,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1558,(R u128 Z2887 128),Z4035⟩,⟨(R Z621 u5 5),(R u101 Z1892 101),Z3319,(R Z621 u5 5)⟩,⟨Z922,Z2225,Z3658,Z922⟩,⟨Z1199,Z2565,Z3898,Z1199⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1222287 ok1222287)
