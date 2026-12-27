import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 62127843385361) (lf 132507192107241)) (node (node (lf 1187975) (lf 131952938975276) (lf 1187975) (lf 1187975)) (lf 35737416605713) (lf 119311441666201) (lf 3514795)) (node (node (lf 88520954929301) (lf 13893173320) (lf 88520954929301) (lf 88520954929301)) (lf 69823350956091) (lf 123710025212121) (lf 3457353)) (node (lf 14966579355) (lf 44535120453701) (lf 132506789404873) (lf 3408241))) (node (node (node (lf 10000343173) (lf 10201563160) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 6107619411) (lf 811059)) (node (node (lf 9731940489) (lf 1015862) (lf 9731940489) (lf 9731940489)) (lf 3691405351) (lf 68725987057755) (lf 3490073)) (node (node (lf 87421711769747) (lf 15435874383) (lf 87421711769747) (lf 87421711769747)) (lf 140200551866543) (lf 6913040483) (lf 3195219)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 59930565189677) (lf 3187075))) (node (node (node (lf 1630343) (lf 131951865233436) (lf 1630343) (lf 1630343)) (lf 59926403915789) (lf 12617996333166656897046) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 94905178124558541550665754) (lf 123160135155916) (lf 3309863)) (node (node (lf 33537319477269) (lf 14362116182) (lf 33537319477269) (lf 33537319477269)) (lf 140750441922748) (lf 61029942616163) (lf 3244383)) (node (lf 3422904355) (lf 6241787981) (lf 130307833036972) (lf 10201653272))) (node (node (node (lf 42333143965709) (lf 126455112319016) (lf 42333143965709) (lf 42333143965709)) (lf 3154468903) (lf 48934106603545) (lf 141304358904001)) (node (node (lf 1237015) (lf 688195) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 140202833862875) (lf 3522875)) (node (node (lf 8117414157133615939724) (lf 139653412798566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 55531042086981) (lf 62129454243941) (lf 3506533)) (node (lf 11611218085) (lf 15906480269) (lf 132507192058031) (lf 688135)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 3288670247) (lf 132505178579145) (lf 132507057856721)) (node (node (lf 1302663) (lf 12885426230) (lf 1302663) (lf 1302663)) (lf 91882494649641645491159056) (lf 6376104027) (lf 3211529)) (node (node (lf 720660063086346376) (lf 13422592072) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638576148527) (lf 123710025179345) (lf 3244363)) (node (lf 1318945) (lf 57729796874309) (lf 131957033582792) (lf 3359091))) (node (node (node (lf 11074117765) (lf 10469425180) (lf 11074117765) (lf 11074117765)) (lf 102816082665643) (lf 51132995625029) (lf 25233784920)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 3691307031) (lf 53332555767885) (lf 3277083)) (node (node (lf 120409073885339) (lf 1015887) (lf 120409073885339) (lf 120409073885339)) (lf 1144019321196232862) (lf 6913024035) (lf 3424597)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 62129722662957) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 11274731560) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238057828838834188) (lf 122610110881943) (lf 1720444884832075870)) (node (node (lf 46731190542357) (lf 12885590080) (lf 46731190542357) (lf 46731190542357)) (lf 104466222637226) (lf 1826911) (lf 3309867)) (node (node (lf 85837127663781805736280084) (lf 139652339056726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140750441906336) (lf 13208364209916567371814) (lf 3342687)) (node (lf 11476983971) (lf 7315497029) (lf 69826572574827) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 11543167020) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 5973401673) (lf 141304291786944)) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953559227) (lf 140202699612375) (lf 3522881)) (node (lf 6375612447) (lf 97926681079912863791333380) (lf 7584161895) (lf 3424615)) (node (lf 774711505958748292) (lf 909391) (lf 8855513644349823500462) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 127554691580068) (lf 123709085524113) (lf 1085498367919587536)) (node (node (lf 1695919) (lf 647222) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 6107586587) (lf 3244303)) (node (node (lf 972865490711117960) (lf 139651399532616) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216705567) (lf 123709890896033) (lf 3440973)) (node (lf 35736342732817) (lf 114912455614601) (lf 109412288176133265261609002) (lf 3252619))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 51132995510293) (lf 8389615675)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 450601) (lf 53332555702301) (lf 3277089)) (node (node (lf 981886983952629915) (lf 14362001492) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362592305) (lf 59930430971973) (lf 3359063)) (node (lf 106113677861009) (lf 1925325) (lf 68726792429613) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 13087604776) (lf 92919001391241) (lf 92919001391241)) (lf 130304812884139) (lf 122060287959190) (lf 141304358887615)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 104466155389082) (lf 69825498701911) (lf 3309873)) (node (node (lf 88521223397517) (lf 15033401440) (lf 88521223397517) (lf 88521223397517)) (lf 811075) (lf 131407143297191) (lf 3490145)) (node (lf 55528357404707) (lf 14832771277) (lf 69826438291503) (lf 1105974))) (node (node (node (lf 112711552966797) (lf 13087637548) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 53332287332377) (lf 3227907)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 12685107357) (lf 9371954918371161129118) (lf 3293509)) (node (lf 6375596055) (lf 56630687899719) (lf 62129454227529) (lf 3309933)) (node (lf 56628540137507) (lf 1958095) (lf 62129856946257) (lf 15436144742)))) (node (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 8855378520966094717072) (lf 1007715)) (node (node (lf 3288473609) (lf 15033172022) (lf 3288473609) (lf 3288473609)) (lf 1548437) (lf 14967070875) (lf 3277077)) (node (node (lf 50029725442067) (lf 14362992726) (lf 50029725442067) (lf 50029725442067)) (lf 106115691405471) (lf 9445746397716005191840) (lf 3211601)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 130857723322538) (lf 3449251))) (node (node (node (lf 581639) (lf 117658213859356) (lf 581639) (lf 581639)) (lf 1417261) (lf 12544200348022960848916) (lf 8255135803)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 335897) (lf 68725718556701) (lf 3309861)) (node (node (lf 18143888236557) (lf 16107044948) (lf 18143888236557) (lf 18143888236557)) (lf 11806208975238779502624) (lf 13134550210374361710628) (lf 3490135)) (node (lf 8264866511433774596240) (lf 1925315) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 11274977320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062952877763674252) (lf 1777753) (lf 140754602934462)) (node (node (lf 10537345173) (lf 13422362691) (lf 10537345173) (lf 10537345173)) (lf 33539064438813) (lf 69825364418591) (lf 3473719)) (node (node (lf 121506840682645) (lf 1015908) (lf 121506840682645) (lf 121506840682645)) (lf 46734412161093) (lf 127558852591782) (lf 3375461)) (node (lf 10773096719422698307588) (lf 15906480325) (lf 132507192090855) (lf 13422362631))) (node (node (node (lf 647185) (lf 117659287601196) (lf 647185) (lf 647185)) (lf 35737416622125) (lf 6510288921) (lf 3293443)) (node (node (lf 1677910037) (lf 1597564) (lf 1677910037) (lf 1677910037)) (lf 106115557073053) (lf 12986944728738600517664) (lf 3293511)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 57731139051561) (lf 3285391)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 13577312605488510992464) (lf 1106044))))) (node (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (lf 1035923583015338118) (lf 62128917192721) (lf 141303419363565)) (node (node (lf 1302673) (lf 11543740460) (lf 1302673) (lf 1302673)) (lf 62126769446957) (lf 123709622395033) (lf 3547567)) (node (node (lf 88520954912905) (lf 13422461000) (lf 88520954912905) (lf 88520954912905)) (lf 69823350956087) (lf 123710025212113) (lf 3490121)) (node (lf 12819095703) (lf 48933166964805) (lf 132506789404841) (lf 3441009))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 5839151123) (lf 679987)) (node (node (lf 10805715085) (lf 17046683702) (lf 10805715085) (lf 10805715085)) (lf 3691405335) (lf 53332555816989) (lf 3522841)) (node (node (lf 102815008792731) (lf 15436734566) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866527) (lf 7181475939) (lf 3342675)) (node (lf 123705863954585) (lf 647245) (lf 68726792478765) (lf 3219847))) (node (node (node (lf 1122313) (lf 10469998620) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651620) (lf 12617969311018801217558) (lf 1711436585126035516)) (node (node (lf 15944596496403) (lf 109964048269376) (lf 15944596496403) (lf 15944596496403)) (lf 94905178115550791936065562) (lf 123160135155868) (lf 3408169)) (node (node (lf 51131384602653) (lf 126458199326806) (lf 51131384602653) (lf 51131384602653)) (lf 1153027620231151776) (lf 57731273482311) (lf 3277151)) (node (lf 87650737709102135901454371) (lf 7315529805) (lf 131957301805228) (lf 10469212167))) (node (node (node (lf 24740957888517) (lf 131952670539816) (lf 24740957888517) (lf 24740957888517)) (lf 7449468971) (lf 53332287348809) (lf 141304358772929)) (node (node (lf 47830433718291) (lf 1597524) (lf 47830433718291) (lf 47830433718291)) (lf 68723839311901) (lf 140202833862871) (lf 3309885)) (node (node (lf 8117414157133615890572) (lf 16107143280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 46734412128261) (lf 7047274597) (lf 3539301)) (node (lf 95119098552453) (lf 663631) (lf 140203907735727) (lf 1106004)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 132506252353741) (lf 141303419347153)) (node (node (lf 1433735) (lf 548918) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 6241869907) (lf 3227913)) (node (node (lf 972865490711134356) (lf 126457259802696) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638576148511) (lf 141302345490593) (lf 3260747)) (node (lf 35736342749213) (lf 99135754527527676485877828) (lf 7449976939) (lf 3391859))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 46734814781461) (lf 8523849851)) (node (node (lf 14027071633) (lf 109963645616186) (lf 14027071633) (lf 14027071633)) (lf 34638307680295) (lf 68725987057749) (lf 3522845)) (node (node (lf 102815008776339) (lf 1695868) (lf 102815008776339) (lf 102815008776339)) (lf 1581121) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 123705863938201) (lf 1695949) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 92919001325701) (lf 102265856147496) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 122609976533143) (lf 1720444884832075838)) (node (node (lf 46730922074117) (lf 117660629778496) (lf 46730922074117) (lf 46730922074117)) (lf 104466222637210) (lf 53332690034775) (lf 3457325)) (node (node (lf 85837127663780156267462668) (lf 15033204832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 565315) (lf 13208337187768711561254) (lf 3375457)) (node (lf 93469629776035) (lf 7315628109) (lf 69826572574823) (lf 11543085063))) (node (node (node (lf 112710479126669) (lf 102266124582956) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 5973401625) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 819267) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115557187757) (lf 140202699612319) (lf 3547567)) (node (lf 2080595991) (lf 112163609419970) (lf 62129454243881) (lf 3457383)) (node (lf 1368103) (lf 1712335) (lf 9372026984762365821102) (lf 819207)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 1044928033423917192) (lf 132505178546321) (lf 1153054011731837136)) (node (node (lf 927837191354318982) (lf 1695798) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 1269787) (lf 688207) (lf 1269787) (lf 1269787)) (lf 69823216672815) (lf 141302345474209) (lf 3457357)) (node (lf 53328528777233) (lf 128107668906183) (lf 16040960235) (lf 3375481))) (node (node (node (lf 73735) (lf 109961632350236) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 12544200349672429731908) (lf 8523833451)) (node (node (lf 1812127763) (lf 123157785346106) (lf 1812127763) (lf 1812127763)) (lf 450585) (lf 68725987057693) (lf 3391779)) (node (node (lf 981886983952621714) (lf 15033172052) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592289) (lf 57731139018789) (lf 3408215)) (node (lf 123705863905425) (lf 1794255) (lf 59930162339885) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 109962437656616) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 118761685827734) (lf 140203773386943)) (node (node (lf 10268876947) (lf 131954281152576) (lf 10268876947) (lf 10268876947)) (lf 1548349) (lf 53332690001951) (lf 3359031)) (node (node (lf 86322065875085) (lf 139653010145376) (lf 86322065875085) (lf 86322065875085)) (lf 1614019) (lf 130857454854342) (lf 3514795)) (node (lf 55528357437477) (lf 15906513101) (lf 110620845065368920025317422) (lf 12483354682))) (node (node (node (lf 918820095555379332) (lf 109962706092076) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 5973385289) (lf 3252619)) (node (node (lf 711652314142883974) (lf 16107044931) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916399599773) (lf 9371950412022486253726) (lf 3162439)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3211631)) (node (lf 56628540203047) (lf 1712209) (lf 62129856913489) (lf 16107044871)))) (node (node (node (node (lf 2483200005) (lf 10201366552) (lf 2483200005) (lf 2483200005)) (lf 32438747504683) (lf 5839167571) (lf 1007699)) (node (node (lf 5435957257) (lf 819254) (lf 5435957257) (lf 5435957257)) (lf 1351829) (lf 122060556427418) (lf 3211543)) (node (node (lf 50031738724379) (lf 15034081376) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117051) (lf 9445746397716005126304) (lf 3244369)) (node (lf 87046201075363972919787536) (lf 8560226109437932765320) (lf 1941613) (lf 3473785))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (lf 33538393350181) (lf 12544200349672429617172) (lf 1711436586065690716)) (node (node (lf 10403094675) (lf 12483264570) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 68725718491165) (lf 3162407)) (node (node (lf 51129505521691) (lf 1015892) (lf 51129505521691) (lf 51129505521691)) (lf 106115691421857) (lf 13134568224772871192612) (lf 3359067)) (node (lf 8265006124671624773776) (lf 1925339) (lf 132507057627309) (lf 3473791))) (node (node (node (lf 7379454313395251101828) (lf 117659019165736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062952877763625100) (lf 53332287348821) (lf 1153061708313116862)) (node (node (lf 10268876933) (lf 13423370312) (lf 10268876933) (lf 10268876933)) (lf 68723570860077) (lf 105784551419033653416149022) (lf 3506487)) (node (node (lf 121506572181645) (lf 17046683748) (lf 121506572181645) (lf 121506572181645)) (lf 55530505183301) (lf 1071984270166769830) (lf 3391845)) (node (lf 95119098552483) (lf 13758931085) (lf 140203907735787) (lf 13422878792))) (node (node (node (lf 647199) (lf 123156845821996) (lf 647199) (lf 647199)) (lf 62125695688749) (lf 5973286937) (lf 3326211)) (node (node (lf 2214797335) (lf 17046683715) (lf 2214797335) (lf 2214797335)) (lf 12684992669) (lf 12986944728738600452128) (lf 3342663)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 7584161865) (lf 3309935)) (node (lf 96218610196643) (lf 53331750395921) (lf 13577312605488510992432) (lf 17046683655))))) (node (node (node (node (node (lf 1204357) (lf 10200989720) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 101553310987325458780586000) (lf 132507192107217)) (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (lf 62125695672337) (lf 119311374549144) (lf 3383707)) (node (node (lf 119307280490633) (lf 117661166649416) (lf 119307280490633) (lf 119307280490633)) (lf 69823350956079) (lf 141302345490653) (lf 3162443)) (node (lf 14966579351) (lf 57729796874311) (lf 128108608430249) (lf 3457393))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318601250) (lf 102157552558725185994768402) (lf 1666398938913718322)) (node (node (lf 14026940557) (lf 105565599039546) (lf 14026940557) (lf 14026940557)) (lf 4228309031) (lf 68725718605909) (lf 3195163)) (node (node (lf 102814874558611) (lf 16107044943) (lf 102814874558611) (lf 102814874558611)) (lf 864796144299262110) (lf 6778806307) (lf 3375445)) (node (lf 123708011454623) (lf 745551) (lf 68727060930661) (lf 3375485))) (node (node (node (lf 79791760533807327459983364) (lf 139648446742556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421184014633310388236) (lf 12617996333166656798742) (lf 2089087)) (node (node (lf 46730922074131) (lf 12885549120) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124557991190806554) (lf 121510666272924) (lf 3522857)) (node (node (lf 51129237020685) (lf 131955757547606) (lf 51129237020685) (lf 51129237020685)) (lf 1153027620231151776) (lf 61029942616135) (lf 3293535)) (node (lf 11208532131) (lf 5436448781) (lf 1957999) (lf 10470088732))) (node (node (node (lf 42334217805837) (lf 11275305000) (lf 42334217805837) (lf 42334217805837)) (lf 4228243495) (lf 6510288983) (lf 141303419248833)) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (lf 68723570745373) (lf 123710025162911) (lf 3326269)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 55531042021381) (lf 57731273498697) (lf 3359079)) (node (lf 11342749829) (lf 647239) (lf 140203773485287) (lf 14362001415)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 128104447385737) (lf 123709085556881) (lf 9445818464107210014928)) (node (node (lf 1433759) (lf 1597494) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 6241869851) (lf 3162383)) (node (node (lf 972861642219094152) (lf 131954818023496) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705591) (lf 123709890961617) (lf 3293515)) (node (lf 53328528793629) (lf 99135754527523827993837576) (lf 7449960547) (lf 3424627))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 129204227498147) (lf 51133264076869) (lf 8389615723)) (node (node (lf 936836693155217544) (lf 13893058618) (lf 936836693155217544) (lf 936836693155217544)) (lf 11437260579116744491030) (lf 53332555767837) (lf 3178785)) (node (node (lf 120409073868947) (lf 17046683727) (lf 120409073868947) (lf 120409073868947)) (lf 4362592317) (lf 57731139264581) (lf 3490133)) (node (lf 106113677893777) (lf 1679555) (lf 68727060930605) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 105564391079976) (lf 110511187370117) (lf 110511187370117)) (lf 95119232770189) (lf 122060287959238) (lf 1720444884831944766)) (node (node (lf 46731190509573) (lf 123158187999296) (lf 46731190509573) (lf 46731190509573)) (lf 855787295844155546) (lf 69825498701915) (lf 3522861)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 581699) (lf 131407277777063) (lf 3408225)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 62129856897071) (lf 11543830572))) (node (node (node (lf 112711552868493) (lf 105564659515436) (lf 112711552868493) (lf 112711552868493)) (lf 12819226795) (lf 53332287332425) (lf 3187075)) (node (node (lf 87421443301523) (lf 1597540) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187741) (lf 140202699579551) (lf 3178821)) (node (lf 6375596059) (lf 112163408068740) (lf 7047274569) (lf 3539303)) (node (lf 30239321546787) (lf 1695943) (lf 1974385) (lf 1106020)))) (node (node (node (node (lf 873787397950718084) (lf 10201235480) (lf 873787397950718084) (lf 873787397950718084)) (lf 127554691580040) (lf 132506252353681) (lf 1153054011731804368)) (node (node (lf 1187857) (lf 688182) (lf 1187857) (lf 1187857)) (lf 12684927125) (lf 14967087323) (lf 3293455)) (node (node (lf 32437673631771) (lf 1695828) (lf 32437673631771) (lf 32437673631771)) (lf 69823216672799) (lf 9445746397716005191888) (lf 3490125)) (node (lf 53330676293661) (lf 119310502125705) (lf 15906726059) (lf 3408249))) (node (node (node (lf 188423) (lf 13892812828) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 12544200349672429731860) (lf 8523833435)) (node (node (lf 3422773267) (lf 12483067962) (lf 3422773267) (lf 3422773267)) (lf 532521) (lf 68725718556749) (lf 3522851)) (node (node (lf 1286173) (lf 819284) (lf 1286173) (lf 1286173)) (lf 4362575921) (lf 13134568226422340206660) (lf 3424599)) (node (lf 123708011454617) (lf 1925327) (lf 68726792233005) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 11274936360) (lf 110512261177481) (lf 110512261177481)) (lf 846771849111306380) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 10537312403) (lf 12885917760) (lf 10537312403) (lf 10537312403)) (lf 35738222026797) (lf 69825498701855) (lf 3408183)) (node (node (lf 121506572230805) (lf 15435874404) (lf 121506572230805) (lf 121506572230805)) (lf 1630403) (lf 130857454854310) (lf 3228003)) (node (lf 55528088969221) (lf 14027432077) (lf 110621361578709332567638062) (lf 12885426183))) (node (node (node (lf 918828891648401540) (lf 13892943916) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 5973385241) (lf 3260675)) (node (node (lf 963857191810515078) (lf 16107724912) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953559213) (lf 1843297) (lf 3211591)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 7047258185) (lf 3244399)) (node (lf 88858040197222780681601030) (lf 53331750395977) (lf 62129856913457) (lf 16107233392)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 32438613270563) (lf 6107603027) (lf 1007667)) (node (node (lf 5436088337) (lf 15435874358) (lf 5436088337) (lf 5436088337)) (lf 12617810068) (lf 1810525) (lf 3227927)) (node (node (lf 10404368998033204142098) (lf 819279) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117039) (lf 9445746397715736690848) (lf 3260753)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 62129722712165) (lf 3506553))) (node (node (node (lf 1237127) (lf 10469802012) (lf 1237127) (lf 1237127)) (lf 59927477755949) (lf 1761367) (lf 1711436586065690684)) (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 34638576050203) (lf 123709890977949) (lf 3211559)) (node (node (lf 15944730714125) (lf 17046683732) (lf 15944730714125) (lf 15944730714125)) (lf 141300197744801) (lf 13134568226422339960868) (lf 3490139)) (node (lf 1335331) (lf 1053962173398220994) (lf 131957302051020) (lf 3506559))) (node (node (node (lf 1155085) (lf 123156577386536) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 48934106603593) (lf 140203706269886)) (node (node (lf 10537312389) (lf 1597519) (lf 10537312389) (lf 10537312389)) (lf 68723570860061) (lf 105785658223678075989245982) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 131956831289446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 55531042054213) (lf 130857387475110) (lf 3424613)) (node (lf 11342749859) (lf 15906611405) (lf 132507192090799) (lf 1105999))) (node (node (node (lf 647215) (lf 11543543852) (lf 647215) (lf 647215)) (lf 26941055115281) (lf 123709622509769) (lf 3350935)) (node (node (lf 2214797333) (lf 17047249022) (lf 2214797333) (lf 2214797333)) (lf 1564735) (lf 12986944728738332016672) (lf 3375433)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 7584161833) (lf 3342703)) (node (lf 127004935774371) (lf 62127843418129) (lf 13577312605488242360368) (lf 17046757502))))) (node (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 2751782949) (lf 101553901283135817486237712) (lf 141303419347177)) (node (node (lf 1695889) (lf 12482723894) (lf 1695889) (lf 1695889)) (lf 91880723694654925561987088) (lf 1794139) (lf 3178761)) (node (node (lf 119307817394313) (lf 123158724870216) (lf 119307817394313) (lf 119307817394313)) (lf 69823350956063) (lf 123710025212065) (lf 3195211)) (node (lf 14966841503) (lf 48933703852101) (lf 132506789159081) (lf 3482023))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (lf 96218878664867) (lf 48933972369477) (lf 860249)) (node (node (lf 10805715081) (lf 12482797626) (lf 10805715081) (lf 10805715081)) (lf 4228309015) (lf 51133398294557) (lf 3244315)) (node (node (lf 120407060603027) (lf 16107823216) (lf 120407060603027) (lf 120407060603027)) (lf 1144019871287591070) (lf 7181492323) (lf 3391829)) (node (lf 88521223381137) (lf 876623) (lf 62129722662989) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 94569274638376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651596) (lf 122610110881991) (lf 69827243663423)) (node (node (lf 46731190509587) (lf 13893107776) (lf 46731190509587) (lf 46731190509587)) (lf 105015911211163) (lf 123160135041180) (lf 3195179)) (node (node (lf 51131384569877) (lf 14362312790) (lf 51131384569877) (lf 51131384569877)) (lf 140750441922720) (lf 13208364209916567371846) (lf 3318163)) (node (lf 11476967587) (lf 6241755205) (lf 62129856929895) (lf 11274616839))) (node (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 53332287348761) (lf 141304291786976)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11658630518499585654812) (lf 140202833862815) (lf 3350935)) (node (node (lf 4228128799) (lf 17046683772) (lf 4228128799) (lf 4228128799)) (lf 97926090784102505085681668) (lf 57731273498665) (lf 3408231)) (node (lf 11611185285) (lf 778319) (lf 140203773452463) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 92919873962120) (lf 132506252353737) (lf 1153054011731837160)) (node (node (lf 1695903) (lf 13422362678) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 6376087579) (lf 3211535)) (node (node (lf 972865490711134344) (lf 13422788680) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705583) (lf 141302345474265) (lf 3342667)) (node (lf 53328528777241) (lf 99135754527527676485861384) (lf 7449960491) (lf 3506547))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 102816082649251) (lf 48933972254741) (lf 8389615707)) (node (node (lf 1204243) (lf 12482936890) (lf 1204243) (lf 1204243)) (lf 532535) (lf 68725987057741) (lf 3211553)) (node (node (lf 981871590655615122) (lf 17047347326) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356260897) (lf 59930162520133) (lf 3539285)) (node (lf 123708011454621) (lf 1794253) (lf 68726792429645) (lf 3506557))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (lf 130303739125925) (lf 999917878962077846) (lf 1720444884026638398)) (node (node (lf 10182728842672787832836) (lf 12885721152) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103366643761306) (lf 53332690034719) (lf 3178801)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 680003) (lf 128108608413863) (lf 3440993)) (node (lf 55528088969251) (lf 14027432133) (lf 69826572574767) (lf 442375))) (node (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (lf 16040452267) (lf 6510288981) (lf 3195139)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 12685107373) (lf 8265145767599913156766) (lf 3195205)) (node (lf 4228112407) (lf 1630279) (lf 7584161893) (lf 3359083)) (node (lf 56627600613411) (lf 1827023) (lf 62129856946281) (lf 15435874311)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 127554691563656) (lf 8265082710607389065360) (lf 1153054011597586640)) (node (node (lf 5435957261) (lf 14362001462) (lf 5435957261) (lf 5435957261)) (lf 1548453) (lf 14832853147) (lf 3326223)) (node (node (lf 32437539397651) (lf 14362001487) (lf 32437539397651) (lf 32437539397651)) (lf 106115691405487) (lf 8302034753247350751392) (lf 3178833)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 16040943787) (lf 3424633))) (node (node (node (lf 319495) (lf 10469670940) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 12544182333624451366932) (lf 8523833403)) (node (node (lf 5570256915) (lf 126456320278586) (lf 5570256915) (lf 5570256915)) (lf 532505) (lf 51132995575837) (lf 3178789)) (node (node (lf 18143888236565) (lf 15435874388) (lf 18143888236565) (lf 18143888236565)) (lf 4362575905) (lf 13134568226422340206628) (lf 3473751)) (node (lf 123708011454609) (lf 1794243) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 13892911144) (lf 110512261243017) (lf 110512261243017)) (lf 1062952877763674276) (lf 122060220711062) (lf 140754603065534)) (node (node (lf 86321931657349) (lf 139650862661696) (lf 86321931657349) (lf 86321931657349)) (lf 68723839311931) (lf 69825364451415) (lf 3424567)) (node (node (lf 88521223348365) (lf 16107044964) (lf 88521223348365) (lf 88521223348365)) (lf 1613893) (lf 1071984270166769830) (lf 3342691)) (node (lf 55528357404677) (lf 14832738501) (lf 110621361574202983892762670) (lf 12886007872))) (node (node (node (lf 918828892453707908) (lf 11543412780) (lf 918828892453707908) (lf 918828892453707908)) (lf 1071961176664260774) (lf 6510288969) (lf 3285391)) (node (node (lf 1253401) (lf 1015875) (lf 1253401) (lf 1253401)) (lf 12953559197) (lf 12986944728738600517712) (lf 3227975)) (node (lf 10805829783) (lf 127008023060679) (lf 7047258153) (lf 3260783)) (node (lf 88859811084653856798556166) (lf 62127843418185) (lf 62129722695761) (lf 1015815)))) (node (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 58826892337187) (lf 5704933395) (lf 811091)) (node (node (lf 5436219409) (lf 16107044918) (lf 5436219409) (lf 5436219409)) (lf 4228309043) (lf 53332555817045) (lf 3277079)) (node (node (lf 10404369013426501148690) (lf 1695844) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117023) (lf 9445746396616225063072) (lf 3342673)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 68726792478821) (lf 3539321))) (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (lf 59927477723173) (lf 12617996333166656897094) (lf 1711436586065559612)) (node (node (lf 84672462880915) (lf 12885450816) (lf 84672462880915) (lf 84672462880915)) (lf 94905178124558541550665770) (lf 123709890863261) (lf 3227943)) (node (node (lf 18143888187405) (lf 123159664394326) (lf 18143888187405) (lf 18143888187405)) (lf 106115624304800) (lf 1892455) (lf 3211615)) (node (lf 2886000675) (lf 5436448837) (lf 131957302050988) (lf 10200743943))) (node (node (node (lf 24740957921293) (lf 11275108392) (lf 24740957921293) (lf 24740957921293)) (lf 3288719403) (lf 5973401685) (lf 141304358904033)) (node (node (lf 702645114753925252) (lf 1695939) (lf 702645114753925252) (lf 702645114753925252)) (lf 35738221912093) (lf 123710025195735) (lf 3440955)) (node (node (lf 8117414157133615939732) (lf 15436054630) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 55530236715013) (lf 1908841) (lf 3457381)) (node (lf 11611185315) (lf 14832738445) (lf 140203907735783) (lf 1695879))) (node (node (node (lf 9961593105864873607174) (lf 126455380754476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 123709622509721) (lf 3416479)) (node (node (lf 84628054144109948558278664) (lf 13422420040) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738356244535) (lf 12986944727638820388896) (lf 3408201)) (node (lf 12819095707) (lf 1646665) (lf 7047028777) (lf 3375473)) (node (lf 127005338443943) (lf 53331750363153) (lf 13577312604388730732592) (lf 85772107743256))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c03b4ae789921132572c45f08ea205a571c4950cb129e653c863e8fa722b43e94ae189062b7e02b811095bb25e431d4adb87a20f743094ad98ad218a255ccab90cb6283c20a8612958f0bb456344d9825e0b2a26bc4d909ae26e256bcac308652b5633085df0c1d0e0627b8381087d1ab6239846f120d066603f81990d1a1e843564ad3810a020c1944ad18bca195a567c3ef07d61472566c62b0c7d11561bb845495970eac1d984c48d271de43494ac988de11d440c4abb88de117c49f4ab7956e2aea1b6c35306d92b1e18d8344949f16045274ac5826a1312561c61f085614e2560c0ef08a12afe11082be957b106c21a4abb8c2a185c1ee8593077926a62e289a89573198c2818612956f0d4c1aa8396956b01440564981876226024f3c3f107d618523cbc52d08651cb639689e70c851c9e3cb87950f321ea43d58727156718fc30d843295630dbc557c41b0885296e2d885ad12ad19fe33f8a5a955b190c3d3c67f0f4d2aae1dd84c0898f07fc2f385548987131c1d784c28fa71f4c0494aa98b2e08ca553c22b03952a96092815e954707fc2f085549543015410a4a9f8c561932335c7a10cd600023adc75b119d2a762b786289537015c10a4a998f2e1e643c146af83321bbc3d186ae8d171e443454a9780ae0e823adc8d30b4a233446484650ade106c25586290f2e1e543cc87a90f561c9c3ad86430c762a0c1698619018214dc54ac1cd05392a4e2ef85529523029c010810300b12a3e3188a8d896618fa387c70f07510e56228839508ad2a2e5418a310c7d2a2617b829c8c3b18743108641150f1d7c29b4a8580ae0e72294c5270a52260a541c4ab08692a061bb855294ff186c21a4a7d86ba273253dc64114f328c421a4a7783de152a53ac63d14e726cc2ff46cf86e2152a143c2870d9e01fa4fcc5350ebf27e43af46a193ce1a82351c5a50c791a0e34186a28d1f1a3c03f4a718a42151a537c07f0e2e1e843464a6d81de02fa535c2710651299e3148977148d219e53388668e131c241d4482390460acc4514a6991ae0abc4514a678562228a532c41b0865273629085348f13148420d8437139a1c943da878894c70d742b8853c826702f40994a61895a297e2368a5e93b30d744ec4a5f86ba10ea385c2fd067d19de1d486770e15297613581c9046d04ce0be8132933b068c4ce4a138c620c34509863c94b71d6c3d38a598a6e186431e47318f6a1cc252bc0bb092e04ba52ac1b1068d294e2b785a50c5225e431e4a5181e21142527c5df0c2929360c380929497137c22649a193421b72382c413012519b63368705075129262e584d10c9d291e2908536948b100c2ff4a4386fa16141bc4a418c5618f251fc58b0b1a14d251ec41b08810e361c6809b071528ee31b82be947318743264a378bc6185251ac1a903562332519c273042928c63d587298f321ca2517c33f145b09c410a4a2b8b9617e2514c30d1009289e1bb8456944b1c1c1d442d585aa22ea511c95105c221ea510c2af1051287e19083230125287618688d68d0b1a1436e82c0943708ac16749eb862e27aa50cc4d10c99282e0ba82cb059e05e45054a17835206ac4fec9fd1199285620784830a3d284e3268a118f661e92507c31d063e024a0e2c215038a085a506c22b04ad282e136809294130abc4244a07855e2012502c2af113519fe33f8a038f2a18a2500c62b0b6218f24c6c98d0a9527fe157889493fb0abc44c49fb8c6218fa4cac26b13291b2e12586cb0c7927e63c387ac93ef078410b49f583f6083a4f9c5210ac614e24f8c01513df0d4c1aa839c93db095412b83e100e51a0639686290d021e724f5c319012527a63af87870e55279e3a987ae93cb0fac1f6839e8d571a0c35546cb8f5a1e1c365497792ee1d6a4f1c78113c31ea43ad49df85ca0b6445d49dd873e0e741e7836c93b7117c4ecc41b086d275e256846f0875275634d86a58f461a924e9c1e1041d1b1e3d186c693a326143ca49cf83c221f2471c8e30029273620d86249397103c1cf49c98fc62454049475d8f321d72454c8a90fa600524e3c8cf036a252a4e2c483138706d408749c1909a06d442e49bf8f661d2a4dec181025d26ee186864c937301fc1d4868f0f461c1a3a8c7530ea126de27c89b58f4e1ea43a649b3931e1e024d8c7b30efd1da63cc87688f671ed43d949af8f321e5a4d6c7650f2526ae26884f89353132432446d78f321b5a4d3c7b90e6b1e6439a49a588d624124d1c6250c7e1e244d0c7b50f49267e25c863e933b06cc049499b8f1218924ccc1a1068d1a1e03f80470d1a1e84343469782460b2a33ec07f0cfa1a5a4cbc4b309f126560e4820292ff0c7c049805112fd264e1ab843693231a04396498f8f521e9a4c6c7590ecb1ed43b246d38f6a1b4a4c5c14d0292018c08b81151313000403f866f0f461a3a339c0010ce319cc33849878f0e1d7a374c6830dd126163d48726930700041d486710f221c224c0c3bb098925fe10a8217038a080a4bec2af111d25ee318863c92f31e9c4bbc7a90f291b3e34687a10d9d0b1e17982c704b117361ae843287730ee400a41f383e617342a4497587f212c427f44a38946132c27c497392e6119423b890492e724fc234890692e324c4232893292df25b44aa856912ad25b62b7856312b925ae44d856f113d25a63e882af0fad) (q (ReplayFast.packedGroup 6 0x16c44ee4b5b8a6a187c2194b59883a12945a5863e96af16b413f8a7496ab0bd41a44b53905203743c34abd88e212ac5a6863a88c3118455e4b51931e18fa5a7c11b09252d363d5872908752d2603a8b4896971eac3948432969303540b14b478a4627720b2c16502e213e25a2c7730ba51ce626d85d30e721d0a5a1c293083e1c425a0c63105ba267a59fc5230a69176e2ed8654967b1c24292867296770c343254771861a0b122dbc5b707521dc259cc47b12052cde2e4864a966b0bdc17a88268b5712d42d5863a96670f8c1f384f696630d3c1a58432839f14940e749938182264a597c91d11d61fac4dc4b2d963e2cae4008b2985662122593c5c70a8d2c161b9854a8b4f167458285a70de529be2fd85ff04ce29bc2024b259256004c00480110f192c8e2e28a808f8b24543e24b21862a0c4c34741cf839e14da58fc2b9163b0ac44024b1b832613fa58ccb090516222a58bc49f09f117f61f183e90bf92c561e083bf08750f261e4843a962710d41e384368b1b16343244143828610d2588c2fd11e92c3e1a7834b086d2c3620e84890869124e20e849f099a124a0b4c16702d21932585c3e907ce1922584c34f06a2266a55dc63709aa2aea583c637061e173c3254b058b3a14f41b086f29607079c14e4b018e9613e2563c5cb0c9116762ce85230a6d2aee188864c956f26c42fd47c580121f12521c117058523a646388e8944b0dbc2e2855294170c14183867893df101c336871693c71cac4c3853893bb074c29b49d59126004c00480110f0d26964f185fa932b11c406484ad0869262631b8a1892ff18dc47a48fd8aa6156413985ea91f319244d3843e91eb172c32548f18cf21bdc1ba48db8012236a476c4cd09aa26e213ec27d00be092a474c013002200243c248e78b52298a471c3f91371237e059811d13aa03a246ec7b30c95236e009801111511f1600987c49183132427c488d84362622438c27f0bfd21462f2855290632154427898882fb05f405e80f48feb1fd448d480d920211dc48d47fd913211e440247f588ca24623f4c7e9134a203a3f4c46908f6205a3f1c47908ee203a3eec053082602b23e6c7cd0595012602480ac892f125c16747cd825a0eda3e2c0110f311ed6114822b077a024a3d4c31d12fd1e8e3308ac68f4302244ee40158fea00523c7c7e90f1d1e363fc878c8f171f043c547878fa21e1a3c2c7d70f091e663f188e28ef31f9c3bc47778fe21dda3b7c7c50edd1dae3f6876a8eab1ff43aa47538f921d4a3a3c7cd0e8d1d163ed87448f230fb452146e78fba1b9a1aac04106a91cf601f899486fb0fb41be437987da0de21bdc3ed06f50ef63ef873c86eb0f941ba437387ca0dca1bac34d06e90dce1a683728027004c1de400980120ef2008c0110779005647a80148f1f23a400a478d91f200523c5c80d00291e1e44680148f0b230400a477991ce00523bbc8f100291dbe41880148ed723b400a475591fa00523a9c85100291d1e43880148e8b236c00a473d91be0052373c8dd00290ede1db801486ab0d5400a43ad875a005233dc6e70cf51b9637386e487531d1c1d4407f8e8e01fa000c74700011bc63a386f08e771d1c3a246f98e8e1be233ac7790ce91ce63bc87768e3b1de438e452b8f2214aa35fc7910d7d1a763c8869c8def1e4437b46b58f461ad2379c7a3144919be3d1866e8ddf1e8c377468d8f421a3235dc7a10d751bae3d086f283871bac0e146c58dd61b12366c6eb0d991c4e3cc87128e231ea438846918f521a42386c7530e191a563a986948e471d4c39c47038ea61c0a359c7870d651c863c387848e2b1e1c3b547018f0e1c022c8c7b50b21124e3da84928c4b1e3c31247138f1a1892388c78b0c4916463b785908a571d5429544938e76124a386c73d0925109639184248d6b1c8421243cd8e220f32359c71307991a5638a83cc87531c341d441c38d6a070a348c6b3038501fe34a807e8d1b1a3403f46798d2201fa000c679000119d633a80008cf719ec000498b85b2262a1c0c4630701279e4f38ab68e0f0fa4383452986a214a24eec08f14151a1e4f789dc806700cc3434aa388ca18a2550c587154128560da8a14948f158c5234a4386aa290a0fcc03703f107d601b81f481cf00d407341f7806e07da212c34f084914ae1a8852a8bab0fa42ea440787c6101a1b4c34b06d1174e1f485d28baf0fa42eb44dd87ce137226dc3e709b50d9e1a58366808f00cc0234045806601121bac03906e90dce01c8372880b0f8c20240eb806a03aa074c03501d125c62c18aa280b700ec02d40598076016220cc3eb0831105e1f5841681eb00f407a40f3807a03ca2f4c3f10bd1080601f8200840700fc10144f1957625c21b5c3ef09e10d4e1a9836a8bd70fc42f544f387de13ca277c3ef09dd0df61aa837c86f30d541bc437b86aa0dea554c26f15512a4601d8a9094af055452b4afb87de0fac57d4aff8b9614842a44afd94fe18fa542c37715091a4e349807e942b199450a427783fe09da337c66f00012bee28b891a95f315dc2be895695ef08b412b46e18dd61b8236ec7b50db92bd6310853695e71c9c3144af18ada18a24cdc7b513351d5e000852b0cf61b9c3ab46a784560b22338c11d000219c43534aef8822145a383c3a90ba61c1c3d1877295db1ecc3c94aeb80a22ad408883df15d3) (ReplayFast.packedGroup 6 0x21245af8210892f19843d1849707620eec2ca85971572130224bc23504da0d120aacc1710d205640aa849d01ba036406a8895100a1e1c4508497183612fc44c8c1f059e221a60fc2db0c6211c224bc8a101ba03543c380d9100a225460b8869093a125c25e888716ee226416d847188e218fc3d589af0c520ae4424889b03ba158c0e581fd1139306e2608c198cca0d2260bc15b01ba306460b8b771836095460ec0d503be1e1a60dc3dd0b72275425e8899112a22842cd849d049e036406a88050f0e11c40e4863b0f5626bc31482b90abe08444244c1781ba056c12c825b038e305a60cc0dd02b6306c60c825898370f742dc89d5092e30661158c1781aa1e1a5efc2b91091019e0d6806702c52f4645082d3000e001409a888705b621a40f38b5305392d7e2c38583111e29f444e4afb81a60bc40d58aa481d71a4c34f80ea95972b2c57d4aa789c611fc28c4a8b83b62a9a537c5bb0b722c922fec0510211170e01b85fc869b0d34545412d801604b21c0c3ed07e2155a0b7c4ab0c5618fc3d287b316be116c398841b09a210fc3d5872908661ebc3a88381143209a451e816f07d200d427c84f7013a19e437b8375077e1a3438b85cb080d16fe2df83b10b8517f62fe8a6e86b70d2c1ad4b9988b62f7a571c3bb15c52db61f48b9891c70f8c47144d787ce135a476c3e711d92a2e1f38b6c936b0b8c4da46ef88b62a2a335c34b0cd50d3e1a786ee90631f1c4184a8f85ba2a3a5acc62f16b12d3e31c8b4e94fb159453e49e597a227925d8c6611761124e31a84929773117c51e47a181061e8246dc58117711e4645688da808301043c8437d80820df21bdc04106f52da62418b68964f107420f867b0df61c3c1b98b2697e312e45f84b9f84520b2221bc52108360dc422e835d0a962e7c21b4c158ebe1902609c08300a203d40874c118a42159429b4be7889611241cc47cd862e0b3c0e38232825b04b4007800507761f345f382ce970b1cc43b28b8508850e4e22b839308a12db626884cd16d9303e4c7863a981b16a413d85fa981718ac2d2863a981316b44ac47698ed21ee44bf437980820de2603c5a917c930160648a60942328444bf4c0383fa15525eccbd90f6d1b3e2b285210d9d0ffe1ff838e86bf0aa42a5435b86b60d7c4c14c018c5619225ffc60f0c2a0f4c05584168d230a2c29081f1043a07442a586910ecd2ff622187230c492fee1a48341063a2eda5fcc7230ec11b6636c82ac96f70bdc5bd4bf78c821eac394875d16b5111e54985df06f2111c32a49b5896606544da4ab3930a263c5594bf58ebe190a5f9c18f096626d627f89b50c852d862d28b610a75008e108802304292fc63188a7a81f3119c07c4bef8b5a29024d4c377150226a422643d987b2185a5bcc1dd03ca1d5207cc4d101f1262618689888e5b16945b240fd819212e4396843481f7032425c8a7881f3106c07c80fd01f62de45414bed866626da5f5c2e1140103e623384ab09f21d2c3a68731130a28f407c846097d30f641b64b7996f228f25f3c26d04652ec618e8bb08a7716945f2442b8c761eac3ae853b0856268a5f2c5210ac214da5f1c2a511e92f8610a81c504052f7e26887310f6628f41538a1897bb16943158bd70c752f6e17d829c8d431a8407f4bd9931e28025ebc5cb0f4a1d945e94bd585160c341564bd38a4215842a44bd187560fac1f68025072d2f3e02b8216979b015410b4bcb8aaa0e4c2ae4bc980b6043a5e3c10b0042043a46ec62b0b9629045b287a506622372012c02506d91d6e465875b11a92f1625989b6951b18ac546455b8b0a0ddc2ad4bc384da09c40e54bc185b20b0257bc5b915ed29fe53f863a977f10dc30f8534977b07ac1074b3d8a462cf2543ca8714012bce239835d09722bca335c66b0dda0d9a5ddc9770a6d179e2f3831d0cad05de088817702192ede0d68bb6977317645404bb7833e024a5dac15f02ba0f7c03a47058cca103c30a45ff949e2ecc382409b8132026c2ff4b7d83520d22571c49515c62df432a4b9d973a18f25d9c5df0caa061c32b4bb18bc6195a5d7c2b3100d2eb643585b111691b6636c854a937f19344df84f8956f2adc3254bab8f6e278429a4ba991ea172c55b4ba782fa057a5d2c1eb039a08425d1c2fd1743062419f4b9f8e2a1caa5cec6190a6929ce53986429737186431d4b998b9e17244dc4a8b883612ac54549b7936e18fa5cbc0250062084a53ac5a50ae229d2073c98f148102c605880e6972b1d441c08432972715842e58a7095ff158457f4b918c322e0656e86288db70e641ab853487af0f5c1b646d78db61b5c39187b917012e3e08880b901e92e1e3198b86971b106c21f4b8b8716151c3b286fc9713172c47a864f0c6623b25c3c63513712e1630f854691c7100c4714b838c3e14ea5c0c4410c3628625bfc5a90bf52df618e85e896f706b41a44b79930a1cca4f4c53513d210ca5bbc8870c622282168c2d105920bb40974b758e261eaa5b9c27104e6195a5b8c12505952dbe1ab839896db0dcc37b870896d705dc0794b69881e0e8236cc7150db12d1e2d08b468ddf10842118982851b0a34147866e8d130d9c377868896cf0bdc41549b18c9226c42fc4b65948226cc2fd4b6396ba16c45b0c9870f5a18f25afc4d10c91289639887b3087e28943244b4d819212e45a68b4096bb))) (q (ReplayFast.packedGroup 6 0x160c5254a7f9412292e42b8a1b8562224a504c211053a274c2c3860715222d524d2c91f134a248c45682d70c62166c50485630c7a1eac4d78629056e116410782111026015c303829d101a040c5674a09856a215a4d2c3ed07e215723fecaf910c503ce0798be48f470ac4444468581b20a722d5c0c1092d141642c85771269124e3b287b317262b1c1b78ae680e30bcc115807103be0952038c2f300e21a9a238c1fd15150e460e6853686872824426425392ca258c094c62b143101c6115800d02520bcc0388069002627ac50f82cf02fe0c9c5e1827504a61662118c5a50a79067e1d88aaa82530bcc0948a1a8267125c3ca406b912a019c44f81351142226c4b585a5026622640d7819f0462228c0358849068618a43c987950f6626144f0898f0c7616ac2528391053a030406a8b53177e0d7444783d3113a0f5638588f487a707f42c28210872322443e7888b039a07740f285370b3a14f43c385250e1e0d94057867a8687116423a8473100a223c06c8ade8463228444d806712d6227c2d28133113206bc3e888930cc60d0c5bd8a0e833f228444d806712d6227c2d2813311322ddc31588a30cc6056618d8340826711bc2558b910c521e544f084970a6e0304037c1cd151101ae4508067113e226c2d2896b114618ac613889900d6073460b829c80d7305c102806b165a221c0d788a1114618ac033896b1136227c0ac816302be04cc52982db10d201a4037833e82671164239845f0216044444788970266137c52583910a2d0566451862b0b4a127431d87ab0eba26bc29d8a630c522274447845908be225c1a483770a0a1132035c1af00ce227c450889b12d6305c54488a30c5616943e8889305722014035849d02b218ec3d5875d135e298c314888f08b20444026805313d608c2035c1af1142228c3158067113e226c2d2896b0fa2224c0b1815f15f600a4094878703be071c43485bf059209fc17e89eb156e01ac2e283d482c30c6c164414f862e0b32079c5cb1349019e3e8889300ce2edc0d680f313d609b40b088a081e7053c4438067035e22640d4880511261f440cf8bb7031204d455c88a30c6e22843fe816104d60f4c14e80c101aa22540798b530956089c44d88690b620b6c60b8abd02de26dc424835d112e13241078395111d0f4e03381a9100a0f4c43481e117bd0f4e0e6806703521f444498bb71572228c40282db0572212444d8a7f08e1058603381a90fa2224c5db81af1132221c55c88a30c6e201415c884902c221a416d83d31512073444d85b108e3124c50043d3826a035444a8b53095611c20b0c1e1053a055c12a414f829e0b2a0a8c61507a6183a0a7c12500ce053c3e88893176e054443481af113206a455c88a3114218ac3fe8a8918521e1c44a84ab0f4505564bc8a0082a308a4166812902a22bdc12c4067867e1a1403381550fa2224c4f5806902c20b1c0948af78b7616e44ea4a4d8ac618a2342c06702aa1f444498a4d0d0a2f4455c833f15a605fc037809302a6307413682548d0b2934089870b0d09293603381550fa2224c0b0815f004e01c403480d5183a1e1c57b89d5067e2f0c526849a8d0b055403388a116ee221c3e8889315722d5419f88a315a6199444c806f0182036444a87fd09562b3453c87a50c461a12037c7d11126058c0af8a8900e201bc0bf824d03be094c049878704ea049c1eac59913a9019e3e888931646228460c88990c5619141ea8155184a057c0338869067e2b4c092878718532a240ee889b109222542d88577184f12ac2378b80984b0f5443487d1112603044508ab90692228c332862b1132305c42480d9112a20143fe889b053612ac2d88497157a1e541ae8629111e157c5e64c2385fa2a7a610c57518370d742398bbe96bf12ac21d43d58fa2224c1ea8c1b110d0f5644987d11572228c1ea8869026a18dc1a48665182e228444c884905b6226c2d88a010f561d7406c80d516a6225440284ab08e207245af81dd0421307e2d881d30d95305e15c80d910090f5643481550fa2224c0b1815f182e0ebc1f083d511422ae460d888702662dc416d88a30fa2224c0498349067e199413a86110abe226c50087ab135e18a422c810b0ff9306e4f5833e982f05540b1807502aa058c014829c96e305fc19f415582aa06bc60c41558fa2224c0aa8b2391462ae63308bfa8dcb26bc314449392e21eac44e875d148d055644c88a10c56225424e87d1112611bc5b881cd113605544248a7f0c761e943d587b30eba26bc5238b5f0c5222742ba8971111e2edc19f82fd1432192c591889682ab2ae40aa889b16e2191444c889508de2284315849d026a0cac448888b040a0ae42bb88050c5206a43c9879509261ecc4c78acd0c76305c60d85b10e1e21a437281df05ce0cfc3c382bb05fa2b4c50c8a9f112e13240778109072a016a53fc1e114fd29de1a68a76983716bc44d4493890e124c260811307be057260bc59f11352fde32682690c912dc60aa8a889573226444a846f114218ac0aa849d0f462a2253fc89b0b6221a23d1c1e703ca226c43488490b6215dc5c044bf80fe1dea25ec5b106ba2fda24bc985131e29fa118cb71059208c43c34159897a12fc4ea415582aa305c4348159093a1f4444980dd01b2035444a88050f0e22840e481c7092e228c315889b0b6218ec3d582b90eba) (q (ReplayFast.packedGroup 6 0xb94567816f11951a9e467805703c20a7406980db0f0a0c9c45282dd14a6234c2c389f6864f08ac35382cf178605fc1934acf8c560b942d88a8d184e1e942af85630f6626a44684a9791aa12ac315882d01b20a7446781e110da16c4613863b0abe158c2ba87a511a2230c3d98b991352232a53fc75b055e245248cc10d03ba0794077878c922b2224450862b095611bc53f8829032a0b8c48a8919151a13243d587af15821ca44d7875115ce18a427f829d0abe0fcc060843b06ae0e2454b888e94ff228423784ab01b20a740f08ae710d20b840b78897159e0cda3adc45914fe2c8c15788d50d02230c240805711961d6c0b7858705ca27dc4364681919e2ce443681e1053a03042ba868114c12ce61728a8d0f5626bc57d86289647116444488a112320b8c2408a8d1637223c3d589af0c5215d444d4b0381820a7253fcb0316362354416862b0956036414e88cf03c221b42d88c270c7615d43d288c3173229fa58dc2af16051a160f086849607222445088290c56036414e81e110d2226c17085b102de309c44b85750902223a57dc575119d29c62b18a7095ef0abc4644af183ca0a72312c9910c49078e1f483e70c9d076e0f181db0f0d2b9e0ee81e50f0d2b3e2648ac0957b0b2455e82ce87f7238c2e987070efa0fec33e42d791060b5c4354acb96da2e1c3254abd82fe04ba4dfc0db16050cde3158337065a2fb219bc62b153e26fc3db833716a128360ef8a0c9557034c06d878683ab07545554ab9855e0ad442449199142225c31589188f4719d44264699868619d615a87a2819f19d434c80ce87031cac30c838095570d9429c4a8b90fa0d744394a7f8902232a180c3030602221a4f9c35d13e51c06380879a94df24ac31449ad935a152a525c2ef1105287e290856716b9286e1f984fe941f133458b4a098f4e18fa4f5c1dd03ca1e3a4f2c0d701a21e3a4d2c1dd03ca1e124cec5630f4d24be0ee81e50f3124ae3a8879c924f069c485857512a9069e2b68563121106760ce81a68287050c27c46e58dca1ee2491c0350072111236bc03b0dad247e2bb86289237034c06d87849233134448ac19505c62f12480c2d3053923c62688b8c918f0f944784893806a00e455787e490af0d744f0898515ae297a41ac85b02de2162409c41b0f6e1ef44c2872317291f7e092815c89db13b432c47b58826293a276c4ed012506860d881a1012513a627486548f5303bc08647918216044407880510125069e0d380928daf014c04946b986ea1bac37645ff96962b322aac475167101062ae80410aa9100e20189570aea2432201c57b0ade24221f8c40709ed021e2ef85810c1901c6043807087df021c5fd43ed810e17fa1f5c087176d002604380088023021c0084013810e004a1e9c087143d0f060438a0e877b021c4ce43b3810e27aa1d5c0870f51024e04380928703261c29a42ab8ae614da128c4f9078213f2127c4d10dad054e2018b1a810f021c495408f83ca215a043c915010e24bc12888c7011e0fb43318380811f021c497808f04a2231c1d981530f5626bc54e891e82a718c40478b41106a054c31d85a5123d054e043892f04a2231c1f583ef093a12ac48d8663049d021e047891f0bda19140a9866709ea021c15587b51026116412888c71496269456580d9046a083408842ab84a2231c04785ed0c8a054c33381b5102611d448a408784a2231c525808f0ade16942f6864502a6199c315862914a61e4c3ca82d30eca1ecc4c289e1131e18ec48a849d097220d40d780871512030406a80dd177e0ef41ae842912020f4c49188930b96148447a8bd305561c42043ca4b010e0eac0ee81e103ca2d241de41538c56023c12888c7122a1f7c48f86b91236054c1c083f108fe120c24e89191202106c3fa46b98c5610fe2d2856f184d0fc61f583ef036a146a000c0010d7207621dac371087d0ece1da83b307561e441f783f1063619723e6c5ad0c79051e3e682ca8283051c0a084f890eb06a419f41438282050a42bc0db05391fd61ae85a5086628c431d423581b22a22100c1c90401023e1f883eb011e249c11a861087db0fb41f78459089a1fd211ac251011e249c1f583f1118e286c42b85830b0e247c49189010c261984332892f123608d44958795130a27844c78875122a12ac1ae8a5f13e626360608a9490eb0b4c17a8a0110e922b60f0829c8703116423a8380901b134450c8ba309f1023e50d808e8703204c0a9c1b5159d02462908371131a29f2047c927123e215c2cd808f07e20fac30a85871202160c49180910f2a278453e891481230fc41f586150b0e24042af862908e62452047c857124e0e0448f83b314de0244303808f0f2a224c4d286290aea0acc48089f700ae204a047c98f0b36023c45686310c7618f416b88c70cca246c2558914811f07841d9808f010e0bbc12a815313da0014097880c82a70bbc0f0880d02a60a72406c2ef059d1f7e40987b58566224a1c0c3b507561702048c3b5075602442e04251855e224a127c1af0a3508d6480880d15e1024649380910a7e292c128824f11261cf41578a09118d02464938235076a0eac49185c1049e0944545822b01220e0410087df011e021c10b88930566204c14e804b01a61ed24d2c91508b211cc4f28900846b24ac04883b5046e08d40e381c904a2269453f88c69517) (ReplayFast.packedGroup 6 0x2ff64bb853c861f0c3c15f82630c952fee1d783bb0b812fbe07680d3021103ce2d480f28af315e45ae4bed896628225f5c005004e03d42fe4a07856e281a549c583152529662d88a5885ab0b5446a886d05b622925d6c62912f2175631f86430c622eb2197c32f033110060d981a1066d0fde1b8856d0a95078e1fb840103c512fe1f484bf0ba9267e141899f181217ea34bc69701252f6e4bb8a7c978b0d5c2af839a950b2a1422b4bab88ae0e4c1bd4a85950a1142577c47d15dd17a60bc83248b2f01541cd44eb89d619622a4c5690a9109be2cb826f0bd12ea620e843497470f9c4de47e5922e1f924dec3e5171a245a472c49913791f9647287e513711c7638e86a88e1b18bc252870c96172c2c315892896ff0a4410e8a3a96d3015405642d783f6072a16ac2d705c20b5209dc13b026e10d259ec45f08e6241205ac0b513fd26ae2c389aa967315d42348628964f161c30a4b198016000c3c549ab80ae27da233c46713552bce31586a291bb158446e4a398c6e045426a8a391781168e2da85a30e1d2b2e252841d14f1149e2938546950f16c45434ac98b0e0712365c0d30eed00e60f286ca806f00e401b854a82d716bc29a403582d602cc01a48a7914e18dc58c4a8588fa0dea26cc4d905391c3620e870c91e3106c593411984fe046242bc46d10ad204e22d88f08e5b161454243f196660fc20f1c1e315950fee1f483fa88c7118c4094567840a1cb2079c56101e504662b381188d0b0b4c342435186a22cf2048c56501212a162408a84956f19841a448c78072231a506c2ef141901ae17b806a8bfb06c42fe48ad89ea2b22135c2f51159080613582009497014410744398c3e10e24ecc4b700ca052a0d5c483035525ae44181e1149611c414e88f981b6034c3c648dd91ea14845d5443781c22aba0d5c05703550d2e22e89d8866b245c20d83e507d20f9c47c4333908603545d141bf837e07da198c34b06a214d2193c2b7016903ae2c38bcd012502d605a8327140e0abc55c833315c2160c075889b066225f42418057086e2da41bb8357159e106c22f81ab105229fc31588dc835706ac06c811086632ae423985750c521e544c78a7f0c562fac198433394fe17b44b5889b15722adc4be8585066616943d58335135e1714314845f15022b3a55bcab90af60cb43ca898f14fe0cce315833306630cc443483b510510cd6315864b156e1edc19a80e6864f02d455c8a07064e2bb6157889c864f0c9c53f4ae1855e227a505c587179d0c9e505897d01d60c9c1578057113e226c2c385210ac627dc5b4886906ae2fac2d889f8941729fc157862b113615b41968a0b0f2a21a44c781e116720cc4414432794fe18ac1934a0b97d616c43d5875d14f90c9e47a87b7131e0c9c19883330779272e0288110933f0a0c5bf48dd89722d2c19847df91ea2bb456c472d839a2f446038b868d9707743c6458d896e0d84219419185be0644140833889b3036c3b744378b0e272a193c5610b4a0c9a1dec83d10fa0ed60f08b3886670b845f7433185c6267a196c4730c510c9e31588dd066a2ea2183c41b08ba0ed2182c565086d0c062e585610e5907061dd84d8816b0c0c05a88a08233074c2d480f2816b0c9c1968331060603ac3158bc506021f3c448888b17b6212405a81cd15ce226c05780d3140216c43d886cb0d9a0174121811910520bc40d587de823318ac18383050972018c032805f141619cc292821f038226e420e89a2816b0c0c5ed884906021f44196833301d602d414e82f1113620a450085b10f4a1eac3d9875d135e046444e858d12d615d44b8888f077a2b822c6c62b0c522bcc22c845f111e225c2c289a882330cb418185210ac629f429a88dd111e0d5c44f80570b0e2da205ac303111622443e7862b060e0c1407584f50182036406d80d310521e1c25c81bd0c7e1e943d887ab0f661aac394814d02922aac031806500be282c33e86730e92107c08c80b51372136c2c689a297b70cac33a4bd3904a07943b749dd8a42159c4ee4aab8836117c21a4045808a082a08fc491083e047a193c303064e0c041778868864f0c0c322832b178a19d41808869109207841938aab05392f465e881e103ba07943a34bd1908e079c0ef8752978b0c0c4024ba39746210a5c1c98516070b4c581843a81d719141958b82806b00d407549a7934e28e25dbc2f105392e8e06e878c972b0d7448ac9150c752e1e0f281dd00292e0e15b8337140d2dee0ee81e50f150fc633e88ed0e3e0fc2132c2650a912d4e20f899a96a307ac5ee4b49883a107c08e43cb8c6a133432643c7878e0f2c29e4ac988f22b2440a4b3981b22f6a342c2e305c2211434288849647073429e4337866e29a258dc2af11ad2bee06980db0ea90d7e1b885650a421c445fe876706bd0cde19b89fc884b19ec2124337866e2a5e57b88948d03012c10b43378d020b4c34c833711aa11bc255816f159a232c3d589af0c52157c54b848100ae085c14a87a913492a5e57d88c2866f11bc1698a7f16362a5c157805709562b343d589af02de225c31483370abe13245608ae7042d2c6e1698a7f02de2a5c2408acf855e225a54bc2af14fe0b4c2558b1b159929fe15788a0922b1a9c3d5475b84e20b22353c75d0e522e0c21946818d321d6c48a8a7f11aa11bc3158a970d02230c46786a710da)))) (q (q (ReplayFast.packedGroup 6 0xd2c4e88b38800725a400587ab00061fe2005c83f0fa200fc01d89af10c1000e006800b00061e644548b41116e18ac3aa80890102022c3e9831b115204d4006800300161e3c3e8803f00760ac43e4887f02c2274c0e08232916f003400580030f3222a43c784ad0fa200fc01d863f05ca1d1c4e982b10f9122a64b48003001600343b788a9035200ec01e80d9021122a600687d1113b0acc58c4197832e13fa43fc00d0006002c17482f711521fe4547876e90e316942fc48618c520ac42af82150f9120fe22c87d100760034001803d00160acc4b487c1021e06d43cc846f0f1d207625c8a088fe30adc05a47ef8af60cb23eec00f11ca0b2a3e6c63102051dde25589fa8e9306a402b848102211ce62568c428e0b18bc56546978da60ab217cc2f90766171c34b44ed878213b22e6c41b0b991b2e57e879482671694099401f803e2bb446843fd8c5e128431d43eb8b5a21c20d5c6371375040e16d87cc803f040c16982e9116e257c31881ab12ba007c1f5845f126d007e4a1801f12c2040c0d582f707fa253433184e30d96116461e881d036a2a9c28e8ae307a21312365c10312be06ac4ae82e9116e18c416983ea87fb040c4af81ab12ba0ba445b863105a61b2c1f5ca5312a9007e08182f510fe257c0d5895d05d222dc318889d05160bdc41f82d3124223bc3f7830d07d630543d286dd0f6628e451d830f1782192c110811b07f61b2c3188c150f4a1b745e0811b0f66192c5bf8a390f5e1d443d886cd096616b450484ff0bea064c09c8b6d003e22321f5c92111de1fbc18685ad0c620a2c5208a13071e1e943d887af022a045c08d86dd0f661b3426d8a3b16fe0c3c39f87430e92088433d86f30d26018c25d828507fa007e34a801f049506ae08182e9116e257c44e828b05ea21fc17b883f05a61fc42f68c3d103a0fac4a681b50e0a250c23f81ab12c20c3439c87a51402255239cc6310dba1ecc51d816d061e2f0454f864b0442046c39c41ab89c606aa382c3eb129a30f440e810305d222dc4af863105ea21fc17b883f05a622743f88955126e1c1425c845f12c21ddc485857509791dde33281b5090628540d584e7068e0c741e086530dae1f7456d8ae902211c16186863114020ac43d287ab10c21ecc4d7864b1672171448585870e090fae081895f05ee20fc61e881d05ea21fc17488b705a622741f586cb88de24da1f5ca8f0f5e1d443d287b30dba12cc2f686310516248447787f10fde2824158855f10c20fac4b0830d147228ec54f830f0c96088426685d307f61df427f81930cf90fae1d58661133229541a380930312286c51b41ab8cca147420a83c1068d040e44e82b3020622743f8881d12aa257c49b81ab07d61b2c41f8777129a11bc622834917fe068445b827105ba2fb4158855f10c22a6c5b54777836a0d22365c1ab16fa20721f5c6310c5622dc18d8960835722744af881d12aa040c17e87f1067a0fac4a686650d9622dc1d983170eee20fc11a8c4100a206ac0ee858918151dde33189610c5619944b6889d126e04d449387a50f561ecc4d782b10c9a18a419688610992116422f890b00a2250c208811115822bbc55a80db13022bac1ef87770b7a2832365c95f07d6253433189610c5620744aa866512ba16944b6889d126e040c17e828b05622184365883f124e12e416e87a514120e3c50986d30dba1ecc22f81150236132451d8b071286136c542874101c21afc0df8bd48d97311c1da82db10fd0fae081833d126e257c4aa83eb12c20c6c55b88b70c6231121f5c89d18820fac41f895f0c5624dc23784ab02060cf440e8955145e309c504859b0b620b7443f88b704d6283406d86ca945f157c2ba890b00ae28bc5f043eb92be18ac49b846f0956040c19e889d103a255411a81cd056221841da81dd10fe16c41f58c271216157c02b8a2f1817080c10a49278cca198c4af895d12c212e4605410392aa30fc61d8937067e06243f881a9036a068441f894d095a312c43f8103039a257c2d882e508de190c3d587af0eba1a9c3a883db06ae13fc2af896f124e0fcc6248057128612041d04103853a036c069810313ea1dda625c1b10352078413580db020627b439e89d298930d0433084f909a22582623c89d14a60acc239881d0356242a622c95d12da16946134c43831a13e2620c2b110c130fe40e8c3d8566227261dc86105622272233c72908cd30e625c8aaa973b0b844d0c5b117390c461888a38871f0b044d0863c8087010c1c74a59931e27840e98a58986f16942b8853486d300741b443db972214da109c0570b0a084a015c02b07b60db2229c0ef08a530562598c16869f0d3c50f4bff86920d040d883b2911b18dc1608a3b022a045c4464bc9978e2f225ecc1b1069115e65ec8128884715e41a7c5b1182905ae2118421069e0d6c0b54b6b86820d240d0827517fd040608080b916d530d65038c33972a2022618c9770a6930be40f8c2d8566227a59dc637167516661368598985712e431d87af0192264421d4c298c62266a233c74f08cd278e4f1834a984b0bc44164c1d96ea190260cc9f90c75305e2d68c0985ca190a5cfc62d0b3e18ea5cac2b311112bf64c2898f15f92a6620986148b8f0c5c5cf416d86220b040b6864c8a4f2a6431443eb8b622e52179c5c70a4d053e17983eb0452053a603c56f0461) (q (ReplayFast.packedGroup 6 0x4ca28dc51b0265146628c81328a2b1454099451f8a3e04ca0d9c1b3026506de0db81328347068c09941a5834a04ca26fc4df0265144e2898132836b06d4099447f88fe04ca23ec47d0265120e24181328a13142409945118a2204ca286c50d026510362068132882b10540994411882204ca207c40f0265141e28381328a07140c09944e589ca04ca285c50b0265139e273813289c3138409944e389c604ca205c40b0265197e32f81328a03140409946658cca04ca287c50f0265198e3318132835f06bc09946e78026004400486e68fbb0ddc1be47b589562cca3c7c3e707d20f8c31589b08db30fa41f283e30a4215941ae8b8a8d5b0f941f48546895f0fd425784fe8c4f0bac44641618dea2c120a3c66112a504ce4778819026620ec1da8146826720640b0814712a227f413581e1018224cc25c894b0c4e241c4d58bcf0ab2253c0998ad88c4f15d41ae843b130a1e541964161826a2064313814703c2116446d889913fa0bd413589d301b6034c0f589330f1e1ab40fd81c903fa26ac4a581a104aa27b4290833f0692043c01580a505fa199c070839902c20dbc459828b0db113b65d884ec89e30bd41a0400f85ea07840078bc303410fb633083ec89270acc033433783ba07f42ae821084df18645dd8628828f051c40c400f800e003c06f829c828f252c19b80db01a61e3c44c8493056221744f58147033f07f41094147828e254419b80d9107624cc0cf887b0b6212e4278894f0c861eac44c89af055e23342b786290eba036c069878f0a4214d4213826f11660a2c318871284df0ba418d87dd02c209bc32e44f189260cdc06d80d30f1e226447e80571591124e4a8887b0b620cdc49980d9107612e4060819f120e1ab41ae843b146213c219bc87b12a2252c2d88336820718c4081839192f21fba19bc8ef033e25444fe832b12ba13c41c8845911b6044451a8336872325740a388ef13fa1ed40cf8951092618a431e883b0f2a186411a89e107210cde19b883a92bb051c47789fd0f6a22643d589af0c521eac3ae87a512a2116446d810d022206844ae8521148e14d40e6829d05d224cc459842712bf0a2c614495d83fe236c10a820f0ab227ac077897292ab06c44e547b58abe158c2ba856f120e253c02b8661042a1ed40ff83c11332024a4a9cab712870d040d883c0927f0ba444644f18c862542249c9510c860cde25c8932833f051c43d895105a60b6c1728a23116620ec466831b146a0cfa0a3c87b12a20cdc19588ef092620ec51a82f7046a03644f584f105b622cc0928147033e057a278c337092620ec477893301b2252c4a8895310f628043d589af09e21d2448389278aea0cb2278c95112a623bc19b84931076036417b894b10f628043d589af0f4a1cc411a81dd065628d449f84f102aa18a4483894300ae12745d38926892721ec4a882e511de254c3158933129612e42d88a010f4a1eac39887b30eba26bc4a1862908b2236c27886ad129a291c24981cd129e161c10b494d8ab21f5a4a1c95110f6252c2d8893311de0cdc2af85630ade15d4313894f120e176402b8217034207344f5829b0d4e2fbc088810906ae024c24080e10b2e2ac449f4937923e29643ca4927946a2794084415582aa2ce2490c08b0cad242e25c84bc91fb0ac442e48ef90ba0ac444c445386ee114a472c08b0ca9236e02b86ad126523462ae8380916f04b4194481991320acc40c44eb878213ac049444b8896043a454c3b3059522761e0865890a308fc11d85fa8f430dc45578bf914f90b5e52d8962845f08bc16b4071801e08ac0388abc8b7f0ecc04987a1067d0be645c88510b7d000e00182f889db000c2764401800610020a7c003029d0676001819c911b000c5ff40eb800603aa0d0c00303411e46001879087df000c1f744478006111a1f6c00307d90ede00183b690ff000c4f843b980060ee21d6c00307590f4e00183d28783000c1e043b380060eca1d5c0030755024e001809290c30acc40f45bf91a6227c0b0831b0b7e08a400182b3067e068440f485191a60ba445c483f85b22232033c8891052019c44f416989aa05a427c45978b0e104c2cb453f8bc60c7432d403d895615c41ae85a5007a186c30f8c1884df14fc137401f9526007a109c213003d1fe629f8baa8feb25ac00f47ed9806007a3dac7b5003d1f9e568801e810f021c00f472d8e5a007a020c041003d115622a801e8fb7289c00f447188e2007a3ebc9a9003d156e2ad801e8fa72f2c00f45e78bce007a223c447003d0fb61f6801e8fa32a0400f47c991fa007a3e0c8db003d1cf65d9801e8bcb289400f45e195aa007a2efc851003d17664b8801e84ef09dc00f44c7898e007a2c4ca4f003d07fe0ff801e8aa3154400f454f8a9e007a0fec1fd003d0dde1bb801e8b0b178400f454d8a9a007a2c1c5e5003d16062ec801e875714fc1d5455d8b06007a2acc585003d155e2c0801e8aa714fc39e42038a7e080a236c55d003d0e062ab801e86fb156400f437b8aa6007a0e0c53f12dd022e2ef801e811314fc1be40818a7e162201fc53f06f500f61ae846d09561fd401dc381086500362528ba880070204045808913921f44157803f0fce000c3e8800d0fae227401d803d08fe270a01fc96903821f0401f87ec83830acc3e8403f800600ec01e81b50212271406087db0017) (ReplayFast.packedGroup 6 0x27fc4648311115e16ec16e8837112a126c17a8b7c8b7724f417a8311115e18c457987a50dba179c40a89bf112a0a2c18682b1057e216410c81e109e22df456989ec875f0ebc1dd85bc8227225408984c385622162089c1130e1224f2089c5bb02260acc40a80b5119206d45aa4113862222bc0898837076a126e159881482270c34145813505ba2a3c261832f0f4a044c3d98a9f0992126a188c3111192189c39ec8150bcf0acc44a43118622179a0d2c1a5036e024a2f3c7f11279102642c834585622252188ca9705de056213bc8af05160c340d58b3b147613242e28219158209dc49785cb141624e212ec2390fc223844468b7d06820d24457883705fa06240d0863109662a3c12e827504e20c743d287af112a24f436e87b30ea20a2c2bc82c116760c4451d8931023608841a284771206156c33385cb12710d165d684ff0ac60fea0bac413081208e449d8587179e183c0e685c10b2a05d41a285210ac62a1c3c7893c868b1f0413b85e712620bf42bc893c82eb166c0498175115e18c431e87a50f561ecc3ae8a470f821cf4498893d131222520bac59501260ecc17482cd02ea0d123c7c3c10cad1cde207839e8e2b240c22c847709c61132387c415026516ee2dd85b90f891c2615782b31192205417a81468e0309b404946fd8b0e233237cc4e30cb11bce1758349068206dc1d946e785a61b66318834e8d9719940db81a510311a2637c877a808f1a24023416b8b8a0dea00fc01f02d5059e00f81668d5b007c41f4693803e27ba2d1c01f0b451a3e00f8982806b007c01a4351803e0d420ccc01f03311a3600f88f0850f007c143435b803e0d6a33ec01f171119e600f8b208cef007c4dc45b7803e16da2d3c01f0b4d0ea600f83a88cdb007c3364589803e19da2c0c01f0de514a600f870e8a4f007c33e44e9803e1a4a26bc01f0d1d01fe00f807e87d3007c34643e7803e1c221f2c01f0cf10f8e00f85288067007c01943d9803e262a1e7c40b0a3d0e9e587841b1626135a1d2c2b1111d0e8e158889e872f10441cc436d856620821a9c3c1063a158c2b6855f038224245e68aa103ba080a19ac2dd141101f623784ab0d9618a203dc643039a240203cc46f09562eb200fc07900f601f41d183a5074e244c00f833508de253c2b18b2e866b007c1d3807900fa0e8c1d2807b07ca0f9c4898335122e117c5c6836d0e6d0cd619a84e3125a2c2c3dd8715003e0e9c03c807d07460e9403d8352866b007c1d3807900fa0e8c1d2807b12260cd447f84730db22cba19ac891066a0abc462433588fa007c42e83a7074a0e8c03e807b00f2009419a83c1125a2c2c3dd836d8e2a0d4e3568b2e866b2174448808705662042043c1b5068d009620881b70265007e48e801f124a149c48983a7074a0e8c03e807b00f2116422f84730fca23fc1bb844d074e01e403e807b07460e94489845f0fca11bc48e801f124a15bc49485a509c61e3c496401f90ba244c1d383a5074601f403d8079003e116422f846f08e61f9447f83770aae103c43d839f07b2009200fc91d12260f941f1833511fe15d41ae838b0dfa1ecc00f8b0b1259007e1f1891d066a23fc2ba891306ba0f941c586fd0e620e5c043801f06a6102c045836c872f2e8c489436d90ba138c27485db0dcd0cd6043885d122624a41f383e90812103c3da874b0e621ecc5d18c010f8223bc4964087922624a4043836d120e23fc1e7892d0c562c2c19a87bd072e1d443da43cf90ba16221b6c55d1131021e00f891d06ae0d4c04385570e0223fa1a9c929122612ac3da874d130a2c0c559408790ba0db41a980870c2a244c494808b0b260f3a043c85d122624a430680870b020f3e49686e70c560cd426f837708fa11321b6c85d07b1007e48e885d039a1c0447f8855124a007c2ab803106da2fa41e7861690ab24a448988fd0b4a15bc3c0878313c2263c4d782310a6e2a742168b9a803f247438088ff122624a443d894b0aee2154459840f0f6a1d2c39887b317462c2c1bb801f125922ce48e870111fe21ec42e891307ce24cc48e870111fe21ec4a5857710aa1cb4459487b8aae244c1d383a5074601f403d807908be11bc43d87e49297253c207894a929f24a44898a6f0f69252e2ab885d12260f9c1cb8933937a1cd43dc8b0b0b1224b21cbc37708fa0e5a43dc37708fa103c1cb47018e02244a42ec85d074e01e403e83a3074a01ec489887b08de19944928663125a2c2c3dd872111fa2cba43dc3a7074a0e8c03e807b00f2252c43d89329297217448989290f6a1d2c3d98b0b125a0e9c1d283a300fa01ec03c8661126724942938b2e920f244c1d383a5074601f403d80790e022cba43dc9130cbe199443d892c8a4f15bc29388fc8d5b158c35648fd92520fa41f185a50ade17e2356c5210d5923be04584e90dcd236e28c80ab0a29233620786168e0311cc1f283e30aea0d741c58701065922ce40882b31121226642a82b1112121ee19388c490bb231415788909077145428f817b036e206604985850c290e3e24181b50a3d0cbe318838e861f18dc187416782ce0cba0b6c63702d9199e2c38a9a88a71204229453f83622ad228ec6610a7d1006042840089eb13d433341b989ea06e20ddc4f50375130627a84c0882f13d420b436b89ea0daa277c4f509dd130e27a84c28267147409945178a2e))) (q (ReplayFast.packedGroup 6 0x244449e8483090225240ce833b108a12b455580c112ce24f419d8845095a256c551879513c2263c03d85718b62169444289ab12c901ee03d83da867724f44ad80d90ae2259c613863104de22f40e68bb6833b112c488848109060fb41ab805712b6157c2b785630a6225944d585d711460cec42280d9033a04240be8b1b0a53067406c82f71512057c0ae833f16f20f7c0c188b709810cee4d58885127a12044a4841b0906015c4ad84ad155603044b382e50c860abc3d287ab11ae1cc43ae81a1067604245f780e10126110c1b7859687db112c488893d07da176c29489668bb7015c2af895b0ac6175c2ed81fd15f605dc08884010125176e2af8a9a8baf07fc10a4529890612042558a6512910fb6225891107da14a442285d713c2280a2ebc95b0a7a073411a8a688a53112c488893d0a520304261843a8a5324f408689490836130c219410d80ae04321f6c057127a15c44228529086610ec20d80c112920436240810d01de228c15783ed11ad15c64ad83b5110a16c44b3443d8b66168421e4529927a130e25c89668897130c2258966896f11cc2ba835d0a6a306c29e8b3f0c3e149400d80c7086619ec25384b70a51112e3ca898f13c2261449e847312b615d41ae844b11ae1a1439384b9108a0ed44d08884889724f4239895b0aea0d742258571110a16c460d898d0a7915c649e83b504d6211406084b90875112e16982e905ee0bd422588bc898724f4493895a88972214318890b1089111e4c289e1086610ec20e841f019a2b0c21ec1d10d1d10964c289e116b50fde29a80cd018e0d421f6c95b127a2de44b3826b110a16c414e82e9117a18c41698235108a12e432087ab0eba0cec4b283ed1222015c5e784810abe044461381b487db15c4239890a86772de4505891114fa0cdc2ae86810ea9079e1788aa482eb0ba4457411387660b2205ac46517d902ce50b8110803f1384472400f952e10240078877126a079c00f893b0bce2054102855d127e225445780b3127a022c0a385e102a217042ed85df0fce131c1e0833b07da0144223844b06f102ce31882db051616c42f6830d14020cbc3d286d30dba1ecc1878b7f057e06ac59d816d044217142e986150eea1a7435f81f717aa02cc074815509a2044a00fc73d112a130c44a8af7016a24f400f890300ae079c2c3842507ee24d400788770cce07140a3820305a6178c0ba40b583ce007c481858701ee24d42b18521001e21dc05a88c912762f3c49f81cd115e0b6c5434425803e240c0f3834510b2161c02b8667038a1854519820288330714101821487ef2a5c49d893503ce007c4818483081e06d428f8133092a097442c849d001e21dc49f83490dce22ba12ec58713cd007e49a85630a42003c43b87e111c20dfc01f801f126222544ff88c90e7a24ec49f85b1115e0b6c145863104ba11fc0da834706920bf417b883707ee1c5449e8a870c7a0cbc0eb81d10f4a045c08d842513350fde17e8877115e0b6c49a856307ee146424e8bac87ef1324271893d0dca2a7a12ec89513fe232415888590e7a24ec49f88af0c62003c43b82db126a158c23b825d17da0bdc41b431185b625ea00fc935001e21dc44a801f127a1fc446482b3102a24ec49f815502af0b6c457401f912a0ac442c837108d2007c0f58895087a24d42b181e7001e21dc15782b30552232440a893b028e24fc2d882d305ee22bc41b863117da06d41a383c1063e1054028853f041e2fac0e68077148e0f843ac81570c25007e49a837108d2158c29081e7001e21dc3f083f7055e0acc3b687670eca232440a86e113c21e4c49d8147127e16c455182d3115e30440da863105161a440eb834706be0bf455f801e83cf079c457889506222bdc446849a86230ba457b415985d2056213bc5d706ce1bc43bd41e7868a079c15d8939126a15bc007887710b20c4444a828b08320abc31488c908b222b423b84651276240c49887cd00ae1e9436986dd0f6612ec02b889505a60a64088810d034203bc13b892f127a2dcc10744bb85fa0cec087811101c20a545de82ac88331e544c787cd12750c461888a97112a0acc0438814862321640f38935152e0bf416982bb1272003c43b82f7067620dc49d86310f9a1e943d98311127a25fc3268a530bce132422c8815026614641e88ad30832015c2ac811107b30a5410b43118f9a1ec435587a50dba18c419582fd0b521f8447083c1112a025414582b3065e0afc5298815022a046c10e8221043611644aa84e909ae160406086b10976066c1ec41e783ce0c4454b45bb878214160db83488623179c40a826d836a0d2212cc11702361a3a0f3ca970e7a079c5be883683cf24d4007887705b224ec44a82b104ba2162089c40f1205003e44a82af11920bd4007859b0562044a0abc5c51709044e42c81e109e20ec41a4400f952e0bd41a4826d0226003c0ab82f512760c444578631106e0b7431e87a50f561b743ae834105fa0ec40f3850504b2028c03943b184b6095c051823682af0bd40f0826b04b62d5401380a302ae01ca136c1a90e79096612d8259039a086449a8af5057d003e0078837112a0ac41598859076a2052007c11307620c4409a89ff1192003c204423782f21c02007c2f503c213c412b834904da003c11b4113927627fc46482f50226179c40a894316a9044e49a81131272) (q (ReplayFast.packedGroup 6 0x126014804886eb2bac28f436982de256218acb7f0d590c4e02b8483021d0c0e25c8afc834706cc0d18092853f06cc208813284a707f43ee424f8016050e15987fe82530abc416400b81ca210c15782b1105a20940da81290182036c069876f03ba002c2418057021e038441b845f01ca20f42b8883d106e117c3c987950f361cc44c28721155e276c1b783570d0e10041cc855f0ab221041f985cb10e1002e06088371066002c41e4129905a20dc0da8141025220ca0a0c48315bd04a61358827107a2ce40aa85b106ba15d43ca82d313c22c8c14e40f9881e1832072c0e5062a0c3418182fd09a2119407c812904a2050420d82b3053e0a9c5dc87330e621d2c3c98629049e050c410424f930a18ac255871102d613e4357824e8287235443a8842828304a4072830d06060bf424d8251106e21d4464412981ca0c3418182fd09a211941538129095a2ee40a1873111aa22ec3a582e9174213e2094c2b301ca0a9c14f80f906260c54181893b09a2119431584b302521d2c3a6874f0e621ecc4c789af088a300431d86290b1617bc2a283750d12174a094c4b30c561344232816b09ee050439887b31612248c220844518020fa421088c70e2e04a42a284070c520f0c56e41418c561e4c3d286290c7617dc1e184070e2e1f841f440f988ca03e41b4814304a605020a1c4b30c56134420d816f17321c943a5814286d303e4072830d06060bf4268846511aa22ec1748141095a0a9c5dc833f0e620624580425381ca0c34181817582ea23220a0c0f901ca0c0c17e84d108ca232449d833f031224d44cb892b167103e6072830d0606094407c8141108620f42ba85db106d050607c80e506d2094c323830d0606094417e833f0352039418983150606134423282b30f7e2054410841b02810df6158882481f303941b482530c8e039418188d50faa0c4c18a84d108ca03e4464436981ca0c34181825105fa134423287bd0f721c8c3a889af0c520a9c5dc8445070a13f40c4833f152d094e072830d0606094417e84d118022354421887506d9094612882e9184909465b388a481f3106c07c814182de2e6425587250e962a0c0b584f9028206620b5c5f109f104a62e48b6d11c6094427b84b10331039609480e50c5624ea072c12901ca119450c87b9135e18a42b189348253039415982af09a21194322837d02d618a43c987310f660c1c4c481291492094c45d88d51042243c2c3866705d2015c0e282030aa61d6a0b5c0e50ac605ac315895882d7106c07284d114321edc3de87231772204c15185430e2103962bc82b1056613440b583690c3218ac31b863510ca208447b87f7121e22ec3fa895906ba2ce42ba87930f2a1cc44c289e117720d2c29c853501ca006c21e436982d615e420d84d108ca28645cc87b70f7a1c943a587930e4618a45dc881305461c441b4841b08c61ae412743698956243c59c8958849f10d421984f70a5a0efc1b4416b8af2106c157846506fa05ac467824f11a90df620d82b108ca217c432824f8c5612ac5cc87250f261e94219837d0c5105ae2bc84d10ab2093c3c987310f66204c327836f02d5093e2bc841b05661194314824f1036208431584ab17321c943d2843306fb14c431d424f8ab215e4232864500ae093c1be87350f7204a41298a9d12b10df626886451772204c070836f06fa1f240ff81fd0342042406980db0771093e02b857909a211942ec8667141606840f5829b021203845dc824f134e0ab22bcc2af05620acc26886451276205400788c910b224d43158a9f09ea1edc3dc85d9131e26bc0d08b39120626ac5058877053624bc2bc82db0b620b94457863b106e12740f3467b8442086c33b45f1813a13da2efc665010d176e22f86290f3a1d443c987b30c5612ac4064571856618a43ff855f0aea2f3c419406b80d620a22b5c4770c5114a62b5852103a616a45dd891e814b0294050839a887322a4095809283ab03341b2843903a9130e5cf81cf0c76186429a81d506c21a3a25fc4770aea2822225c5b10c850e364f089850ade16945df410d821a208a1c5c66516a90cee1b8852106ba1e4c3ca879d0e621d944f08703060e2abc367854714fa0e341c5817104ce28fc2f884be833b0fcc2f886da821b259c225891112b615c449e844b1222015c0ce845908de02cc42284b9021a2d0432188bd05a60b8c17288d7110a09ac4d58afb00e20ebc506410d927a067422f89490896244422c85db08de015c4ad87a50f561d943ae810d01a62bec5bc88a3055e235c0da810f01e22f3c107855903d607ec290854b012614d41b7841116dd0676225891100ae256c49e819d0e5226143d587950676120c2408629153a157c2b189650bae26ac4518885055e235c19b81a112ce2bec08485b107da05f4294884487db12b4604433b8bb618a20cec44b1222015c49e819d067602cc42284c307d902ce06c80b287db112c488805707da0d5c0ce833b080225942ed893d12b60d941b088fb0ff618a43c987650cf6030457d85df155610d40de852312921a34396467b889624440ce8057067604440da8a688803161c20783a08677112c488819d0bb624f44ad83ed06ca0d8402b833b108a12b44b386290f2a27844c78b9f0bbe05dc088807b080216c40dd826b1109177e47d87fb01822bec5d48435037a107c347419d8896) (ReplayFast.packedGroup 6 0x17ea2a3c6f300dd032e255863a818b032c06283508a630c6c32b43c3873e1a1c1ce80ab07850bae17585c687e305ac5fb83f0898719bc33c44a78c7618bc261449f804a2272210c45b086508f64a1834880f314841ae83610d19002e41e884300f220a40a188370c6216942b782bb184e06d4005826b028201bc0818832801715bc06080d301b61dbc0ee800b106611cc196835d0ae1002e0da8057062608f407883491072198c005810c847b0d24107833f0cc629aa03cc8430c6220f42b782bb05a61a8c3d286d3166a0bd4414828b0566294c3ff8459106e01e408181b51066015c0a084bb01a6036c043876f0cc607140868559061a108211dc23d0476291a134c49f086509961348264888f16cc2d089850aea0d745988446892f0b6431b8bc116fe0962248c41d094e10ca0a5c35d08e610ec397872b0d56261c4f98a7d03ae07442d9824104b2052a1bac2b31011097650b814082570a1452240a58b5217e2037c06f10e6220c052887680df21dc441806f0a6221e2037c06f10d212042a3406f86ea21dc441812b10da01bc23a880304ba0b4c248882705ba22344354491825621b424b849086eb0dd4441849710ed115626480e108a90dd6095886d10d2198c3328883110a22042bc858b0ab20dd22c5c869056221f4423812b10da21a415984911006209c0da8057021e03bc5e88877041e12e45a84579825621b443482b1108e0acc40181b500ae05040698bd1042d01562088055073d156e0ff8a9a8a8b11f427186f9004a0f0212ec877025621b444180a500de125c439845908ea117c4018879036a0974442866309c600942a1c3c1068d0976095886d10ee220c24b806f08ea200c0da845f10f21164052887310d2150c4408665081e147c09984df04ba0dd22a1c12b10da21dc441849700de11d440181b5014a21cc43482b1108e015c0a080d301b62f443a3820f03d607f4222887c8933120c0da8110830312640c084ee8a63117c037449788de01ba179c2f30d1d124643b81af10d201bc23a880301b205041ba41598d7e0f92095c2af10d10296239806f90d20dd4434854302b2030443e80a50b4a15bc314879513c2263c03d84310972301c0378826814b21f40ac80c110d222040528827166a2a240e6812b16fa151a095c82702b2030443486650cc212ac44280e510f2041c43987490a8d041e2ba856b10ae1e52052c881040a056406088690192200c2488885014a0ba449f829d0cca2f44072812d10f203bc2fe80bf076616fc095833f059217641b585530ff22b040838214814b0564064880309720cac4358b4105ba0292248c1590192200c25c832b110219840a3893f05a61754052cbad0f4a1cc4052415990d2056424885310956125c39987950c520acc1578803014b21b42af820510fa15bc2ba8563110221cc02b8a0b0bae2f440d080d317de042404980e101de104c5b4887900562ac4052453182b214c444085450972125c3ca86290ade21f22a2c869104e151c2a284910ab614c4440823501b2273c0a0856f151618a42b8c38d0f29027e2fd809f0bf114c629888850ae21fc443645718a622214315815910d221bc332855b068e0d2417e82d305d22cd45208705060621ac25c87a50f561edc1458b3b035629ec50486dd0e52171420d855f147605b421d86150b1e136c207873f10e60d642c0455b8ab621a2298c8690a8a14c42adc1b50a8f0acc40145318a8a14c443c841b0cbe05641a3834906360b4c59a8bf110d515162a188688a6321a42988543855e21b2298c65f09c61244434851d034a0acc1a38803078211fc20a815a89230dd443443e7942e0f26332834886eb0ac4423415982b2169443e415982b2167c43e428f851e2d4a0acc1590c5622041e488030b3621a443782b1055e211c43683e70cca06d4133893f069221cc43582d3166a1c145a084b90f562824394857506ea16da1f3c8690562211c0ac83c9100621bc3e580e510f21244006837516be2a0c1f385b706ae0d741b2852f083e1bdc29888730ce60dcc314872d03e226b2248c86901ca21e43158725130a1ecc3ca86290abe21f42ba856310e607b624087d682b322041e4880310d222140ac81ed0e521eac157886d0cc2051c49f82d30eee21aa0f6c1590956221444083c9100621a443787cb001a0dd45af8a8315560f9c2db835706ba0d94298852f083e21e437b88730c5219cc1b987930eca07b42a582b10e5a211a0f6c86903d607b40f888470116156a0acc8851102197c1e488030b3621a415882af108e21b40ac81b504ce0d1c43583c1051618c420a861702b621f4545855d08fe1e2443c43c9856621a21bac4b507910a1e3328340810b106c241808500a60dd44c9811084cf199437e409f813e0a1a0fac5470a96099c0fa42538ab2094a0ccc4cd0c6a283c5fb816b02d20662246c41b08b613442f243ef85ee0fba18ac06300be0a2c18a448b89160b0424684911839122e36f86dd0e261e94245864089fb198c27e45398cca13f60d283468963104c5b44463867e0d0427a81a4888b2f5c579442194221f321f4c18f0d422a321dfc587077d0f0e017811080030a44000437581261b5c0d98397021e0dbc21b415b83660144056811106ea056c28f438588220e121dfc05709061cda018c597006203aa1ccc11b022a19da1c2c4150101))))) (q (q (q (ReplayFast.packedGroup 6 0x263c1a9837d80f620f21a9c5a51079050e414814306fa0d4c4208663127e002c41543538cc6210c2c5831b078220ac20a81b7105218c41c582b105160b6c4128353107a10a415986290ffe11640ad458b9052162c0a1435f88360d7a214c795131e27843c985630a4216c429a899b08521902340c62f104919e63ff8635856620a2317c2b11051189e0cc868e85571694351875f0555159629385a2860b14141d942398aca14841828ba504711346138834682cf12ac31584d102de286427c816b17ee0b940b3405b800a016c2f8436986d2256a0f7c1f103de21222eac01110c50f5e01783d68b83107c063843488cf0b5c14688a488c3119c230407986ca01e211cc35d13c501be31a806e82b708e40ad43b1876201ba2dcc62700dd16ae4df806e80e301c403744f189e201ba238c47100dd000e001806e85d70bac037456d84722fea2a2c2390ba910ae11c8bb4829f053c03742d584720b521f6c9ab00dd076e0ed806e84d709ac037412d847204b21e5cb5500dd0ed611c8aa8874708e457542fb93ee01ba17cc9d300dd01a6034806e849b09340374227844e01ba03bc23900ed08b6116806e85eb08e42e0422b845601ba0f4c23903d101d611c8074846708e4119406d80da01ba12bc25700dd096e12d806e858f0b1c03742ef8b7201ba16bc2ef00dd077e0ef806e83c3078403742a185f601ba146c2f500dd01ee4f085ab00f5088e3ca898509561c9c11182d3131a2d7a111c4ab130a278456b8b5e82c300441d1886280230044617402588e615d41ae87270659004633c8963004a0584008884111e61fcc17482d71272255c25c82230b7606d44b2862b0c761e943d587b30e521d7425b890d00ae120c189894d0be218ba111c025127e13d401282e9127211bc4b182d70656058415d801110820be418d822300de0fb43d589af0c52157c26381a1067d0586616881f0022210447987f312c6255c0e089390a4212e444f82af11a60b5c1da89650c5618ec3d287ab0eca1ca43ae89af0a6a12dc314842706ca117c4cd82a1051a05821dacc2d103e258c44f82af11a60b5c01282e91272070415d801110820be42dd822308de01bc314897907d9088e01282ef03c226fc14e80d304450b5e012859b05d2296c0378635137e088e506801483cf28340374155952227d204ec47f0a31009644f8861013a055433c8025127222e44b186310446034c06d8b87002a07f41098403121a11cc0f3422392c606d449c826b028201bc4868473002221044ab8403121502760aa8679004a22e444f828b1272004442084ad08de02744b289630c622d0450487ab0566157c394881f0446030426389570806068402b81110902251420d87971345088e00888411872275c4a283570e5a100a0aac1551171027644f88b9127211bc0088841004a23cc3f98061151e258a030c4ad05161e943d786dd0f662d3c3a88571061e05b459d858f0ba60fec3be84ff0326149a012c8b912720044420802512ca18dc03084ad08de258c16e81c11411018616b88b9113e00944b2830d0c6e0a2c49c8011108223cc3f9896305ba12e45a087a50f621eb436986dd0f661aac2b882c102da0c3c59d864d0566163c08b811b09b61d0439f87430d3a1b1c2c084e901d201845ea81f10ce6088c06683630b6a053404e86b285af22e401289650c6e24e422f81550382079a012c93911720044420802508de05544b1863103822fb2012c89f0cf20b5c2b6890d076a0acc40f81b500ae0c4c24185f1004a139c07a40258cc600941e0858a876b198c2a242d7802221044b188b90c620b7433c889f05160b5c159858b103d0b5e2dd82f500de198c49c801110820f0416b894507962434239890b12ad0b5e00888410972106c4ab82d70a4230720f3c011108220744b141558022210416e8962820f0c6c19f4011985e036400840bd81e20c4a008c96315c2234c44f81a9017a0ed417b823500de07345c3895714b624e443a8b7d002211fc0a085bb0a1e2514486896503ce055416d88b88023116425584f5020e0c6c48688b9090218c416d828b0622251461386ef0f56004421540bd92ae1a0450b811100a2012c08583b50d0a0a745da80bd170d1a1617b86788d0324e4340811100ae100c486835d08de0ed40378963095616c43148b9118611a060d4867995c2234a327c0ef0215191e3b48afe845308a4037463581a609aa040c20f0422015c040425584aa01ba319c633166d18be0be80f5010622a2306c4e90e8217de26e816a85ff0bfc50e45f1821e02e408844fd811a0c7c27e45ef836a0e2e1c5806e8bcb149c38f45bb8cc616ea022c1f9008916ee2dd83408af315bc4738977065914ae20785570d95138640282af101112be2ab87d087cf0b9452c43cb88fa138c012438f881e15e20cdc4e90d62066a1aac4b9107a0bdc1f340b781ca11dc186828b05b618c45668a090f4a1ebc2b6857b0dba1ecc3a88b7f057e0b040b683cb0c960c3c11087070ba612bc3ba87730efa14ac35285271336064c5a480b70d69004e207838e802314b43534009802600240088354893f198c270849e8bb7240c255890e8b93116c406457d8afa305c4d985c881fb0b9407e45c98b5a17ea2e3c99d140116de2bd856a8b1706d433183468af3068c099457185160c3451d423b8f6e1eec4f087210476) (q (ReplayFast.packedGroup 6 0xd5c2d885631399007600e885880c31f342bd87a6803b2ae4594801c806700cc1f4401d909a2194174884b05ee002c14682d3010a11bc00e822710bd007642680b5003a0434424846f0c622fb43bb87c7109e077c030401d88de12e43bb87ab0e5217043d787510f621b343d286dd0da618c43e3884f0c8a21241458bed01d207dc17e830906160074161811b054e265c27b816b027604dc09c85270c3e275c58a871f0b460e2433b8247080e17d42c842a78c8a132426e874309d2054c2ea866105cd007625c87770f561ca42e087b10d561ebc31887c7109e087415e822106c60a9c20e8b59161a268c00e852d0ead0a9e26e87410e7e19cc153858086c71d4425c87c7109e1c340b588310cee0a9e06689d883ef0a2c15f82c1055a087410d811b022a07dc360873b0bee01fa074c28b054e059407482bf05821a7c34e821b0236183205ac46f09721ddc3d587290c62106c05a843310920a2c4d1852d10bd0216400884d10ca0ba442582f700160a3416989c1010a043442484b9159a1eac39487a50f661b743d786310f8e213c145830d167615c40d5816d061e0c541608b7f0442132408d8117078217b433283d10ba610c442d84db08fe1d0439f81330ce616041f983630b6a1a52218c45f083628242a089a287a31dd43bd86730e76033455584da87830a2c25c8acd0f4a1b74318830d0582045c08d87b303562dfc0b687ab0eba1f1c42785d503be282422f84db0e821cfc42f867303ae169a0efc56f10bd021643282e910960bdc005828d0cc60f4442481df068e216c20d845f051612e416987c7109e0bf418f83c1012a10c4394873508660214429835d10bd10c631886df0f560afc16086410436046c08a856483bf198c271847f0266146428e84150816077a1e8c66310ca002c25c85d509fa305c3d287ab0e621ca44d7843110b6138c23f81330a320f4426287ef093e214a218c66308be1fbc42980850a8510b622384b68853030406c8a6100150a4606080d9155612b400540cf85260a4406743c98e5226bc2198bc50c510c0e25683030e9a1e5427f8629071210ea00fc01f02190df650b800a82e701442f88c12813f05cc04f4353890204a2105c5c106a506be0d7800a821b0434433409b8416026c20243538b4a12e4253431185ba27ea182c273041d0b9e045865a858b19941828286849f15dc49b423b8aea15aa113c5b10ac61e9c188400b801620da073c2e10895009e29b853503ae0744335400d8b36095a005c0270c6a1ffc005882b01ce210c00682e9107a169441482b1104a08ec127822703ba084c41987ef02861e52127c23b001620ac31a87ff001a20a4158882505d220f407380d300de0a740e685791066156454d423b801620ac31a87ff001a20a41588825127e0ba441e80e70bda07fc0fe81a1044e034c14e81cd067e0c6c27a806f0af205044194227801620ac31a87ff10520ac41748bd309b1002e0738829055e0ac4005882c83bf13ac262400b801620920ccc663036a0f2a0a3c0c108620a740e68230828715bc4f0898514c6263460d41298ab2015c129845310fd039e013800d108218bc412855d1086039c422808b0cc2178429886150b3620ac4908631078210542098c27106615d441e40e78c5e2094420800d1052093c41c86350ffe039c0da847f066e04743b780d30c9d047606d804b0221039e31788250c6a1ffc414824f10720034421862b10820cac2ae8337023a20ac12880e7107a309c2ba883300ae282c229848103ca21fa08ec841001a18bc412833708de210c25586350ffe20a4127862b06561f0c145830d023a1ddc3d287af0da61b743d987510ae20b040cc8b3b15760c3c2c788df0ba62f543ba86bf037d047616982db0b5601bc3b740e78c5e20942cd8841001a1574421883d0b62078417d85d904b602842df40df931e27845ae85b1173502ee2658b16804f2884416400d9052003409440138cca004a006c83d1086050c315800d0ac6309c29080270cf20cac41787c3105202ec169825114822a1c186828b0f4a075c0e8848b065e1b743d9828f02da19c205dc1b50792210438585630c56172c47a87b70476039a013c679001a210c0a1862b166a20f42b18c27036a0e2c420802710520ac4412833f03c2020417e81eb11ba10b45ee40278e161f7a006c843001a0a342d8883c801b210c00683531081003641e81470ffe166c42185b10b3e16bc006826b017500363ff84751086050c2b186290f2a261441780c1001a0ea42c486e30d52009c0f080bb85722092013c7ff08ea18a43ca8985018200343ce87510f261ecc36e862b04ae096c10c802701be02bc05d81df07620a1c1658829095605a4415828b023a1dc20efc6290f2a2614006879d0ea21e4c3d986dd0c560cac1c5833f095601f40b48a8305fa0b9c08e86230589051e2cd8843028618ac195882f0f8603dc41e85630a4216c42cf85af0b56051c069876f037a077c0f382571056089c0d0838b095611bc31487930f2a1e7411187b316861d441b28626828f09ac3404143908621140a184ab08de18d43ff84290ad20df42d681468ad30cac16982510c6228242b1883c86fb18d43ff884506fa051e0a3884086fb21140a1846f108612ac2b48ad90f2a263c1be44298c6a1ffc422814308de210c2558b35028e05842b48ad90f2a) (ReplayFast.packedGroup 6 0x9ac54882f880530ac405a400b853a002c014807488c70acc407400980120dea22dc5850aa22a840494457861a1b743d9830f0ae22dfc59d82210cde2d1222aca6113a208ea225c1a90691111e2ae8616887b0ac442f443b8aae2a62218c8cf0aea11cc501835d0b4a15d44f0898f0a6a186435182d3028510b6240808881f3155c07c409f8b961e943d687650f661c840f98ac7013e23d2210c41b0841013602680d7022106ee20d88c7088506e61c883c2826b04d40dc415d826a06ea03bc13500ed01ce09a8072825f04d40974131826a04c2005c15d0015057e0af800a85430a84005406980d2002a06bc0d70015037606e800a835b06b400541a98352002a17bc2f70015035606a800a81b3036400541238246002a090c1210015049e093800a824b0494005442b8c8a13d2194c6450651100e322866886d719141b543ff8c8a17aa1f7c64509e5043632e810c87d3195408643d38cb204321e1c65702190f0632d810c8757139c08643a38cc604321ccc58302190c86190810c86470c8c086431f863e043218ec31d02190c6e18d810c8723178c086408b811604321c7c65102190dd6329810c86d31984086414b85b2052a166c2d90599028616c80a080f7263c03d43558c3e1a320cec5f303390c5616c8314867712ac1aa405380a60f0a181c2e512150bfe13f857c8063020c0184235895a08d205dc45b017509a6241838e808f10741344017802e011a178c62b0c950a7e22e87a084c307841cc425d85d20d02109c483053d06fe2ae85d682eb27fc0ba41ab851a16aa094c261037d02ce00887fc810b22243d188c905a602cc04283748167232400582a105e202cc46140858c5612e456680250f4a1eac46187b30eba015c0d588cb09020214237843f17da234c2af85630bae094c229891b134a05dc07540858902021446982130ab2094c396812912362e5c0ff816a842718ac5f18444810b120402b83bf07da100404283768357015c31580e50836117c24185ff14a60d5c20088d281670b4c15988090016094406c80b301ca0972059ca010f4a1ecc0d586dd0c8a0bfc315828b0582123c264816d00160acc40480570da6232c46f848115822f5405989a503d611bc2e3821285e30b4c2ba88c9065a1e544c78a0111a90aee46587d5119e230c0d3845f056b0cec59c423d9142226c44b8887111e11a4113414d829205340318258846b03240c7814c83ef0f4c086409981320ffa0e0c2f10015041e32f810c80fb2dd431e403589c60432001c00312ae023c01a826b053a07743b58959126a11bc52d84ab00fa190c3d287ab0e6226bc2db8ad90c522424229855f00ae25041b4823d098e0684084833f01c21944557836f06f501f601a895904d6000c17282db001622d40d4893f020e13d201ac08f0006030406980d90ed6002c49a81dd12b200d403e82e503ed00d620181c1033d000e4ab85bb021a24d44ac862b0006023c11a80c101a603643b5800b03ba12e431f87ab0e5226bc61c87ef1282242401a8bce846b0cac4e3893512ae09ac0a08a5b12120e44520400383ee0b9416d800b116a08d40ee81e5000507de2d5806f077a1dac16e81f6815b199413640358ab2157c4ab805709020cac01a80c101a6036c06c876b001624d40ee82b5138e043c078820f03f6154c0498411015a00ac5f3851713020e8c1ef85bd051a095a15ac95908de01f415a82d305ca07de03888b4806b015c24c874912b2002c135855f182a1eac4d780350c5103ee02b85871416071402b848103ca1dac074c0d30f5100ce08683ef0016226c019803588de24d2019c10d12820b6415d84b30a8a1ebc3a887ab135e1e9436e86d30c621fac158862910be157c0198a5509d900ce16c828b021a03dc17e83ab178207dc08b80e8803318ac23a84ab0c7e1ebc3a887a50f6605a43d587290f621aac36e82b9169a03ec064818f0c460c0c0a4814d061e00d400c8032842b226c0a78665126a106c22f82fd07ca206c1e089090cce015c2c3821504e210621f2c2b311350f060a78665126a09b41d6c2d312b218ac3f588eb05d217bc17b8355116a002c2a285ff14f20a2c06687a506b21b743d982bf092e163c3254399851a09521c4c3e50cee19cc1108293148508ae11582ce80e301c41d781e686c70d7422e8788866b120c19a416382c6002a19ac05303660442185c4130c210c260d5845517a90bb62c2827107010b9e2f28406859b092c12180650cf50b1e15888a0858b0ac444d42bd85d20b1215bc2f914ba095215ac63109720cd2154c2b3111d0a9e23582b3112d027626f809c842b157420783bf00ae18542a88214828b106c1ae84730a7a1d8c3b086cd1322276c2c68433019a031c0a28249043b0874110868e849b0adc5ca41df88e626144f0842c8333075c21e416b834611fc3c8414f8fe2233a09dc47f09ca294209bc5dd0b31034629185a10a6d028615f8bc104360e62048c8e9055e275200ac2a90121000e001812501a2285c176842b02ba057c05080150a1e17c200ac2ed1119000e09d8785000603641768799142e08d416281cd002a1dac0f4857902821d12001c0d902761e1417683ad077208d40cc85ef05d6000c09b85bd08c601a4163413b85e2036415a8753053a0abc5734139807e115a09bc14f02ba01a412683b3059902d61598800810b))) (q (ReplayFast.packedGroup 6 0xac414583cb10be0afc160803300a2088410d811b022a2a8c050807f0abe16d4368821705120734166422986d20bdc225415b940a233c1b4822902b6001a114ca050bbe233a0adca05119e06d42f78369029e0c7c44d84150562217c55a815b08fe2fac03b83e107be184c1ba851a841b18ac25084cd01d907964548123012506160458615082a0292039c3e100e503d60f281dd0ed503c6162885e81230c8404840ed8f261ecc3ce875102d20fc2052c14f01d901264a3845f036a012424180570626038407a8aaf030a0dbc28b8519073a0fcc1d185590b9602944ac402b88fe06d402b831304a603c404081fb0126104429f807700560f7c5f385168407036414e4171876a0432082c8a105b6221a076c08b06d20f0a048c229059101d623789d713a22b62024c56f12b100fe2ad81a0805b00fc0028267121e00b4239893a805b01244ac876701221bfc36a800504ce243c2ba88a1036a19941a380ad127e00b445d893b00ea0a2c1ae83f30087010c25d404992b21d9c048800504ce0122048c00504ce243c332850d08fe184c22389470b8a0dc4538403f92b20014133890f093a261401f845908fe24ec2e68946807f25640028267007e01260168048807f06d43328347007e061c0c18450807f06d43328347000a099c03a8503082a024c13a860f0aba00fc22640758bbe06d433280050266184c01a827501260ca42a3815b001101260da8665068e016c02488a080b700140998613092a0fbc1ba4049836a10540248bc900b603d2024c665036a0d1c20a809304ea053c1d988bb0c6e0a2c138894706f223444ac890f08d20d7c49d402d836a1994004834711420014133890f030e0c7c18c8183026622ec0858bc708160a2c31b80c101da034c1db893b08a20cdc1b18946803f00d41f4400b8aaa11cc4074009858e2192002c3dd02e2001430086030b2618141068211042e09cc17a8433186a068c00480d9020a0d62004c0050c0205c41ee8593041a084413986030c0a0bd42198c350346282c11e859b093a0a7416982a1158a12540998459003e022c0d38aac800b0014004817107ba0124106802d0cca041c505800a805b0f740028049005a0bd42f7402d809205c41ee8005041a282c004802d00160f0424a80908017166c24e800a805b01d4004804902e20f74002820d141600fc016859b093a18541088503082a143413880930306042c22780c1152e069c10182bb055e25f444b82391135083617a81e080eb00140b883dd0b3612742af85870406024424a83e8805b01240b8859b093a141c0da802d0abe161c10183e8809300140b883dd186a199402481a50a22185403a82f504e213c2024c2f5071500161ee83bb000a30d43328ac5000f06bc247400587ba0eec1c083dd02e20eec002860701da166c0038049158a0364088820d0539001e1ee81710776001c002855f0c0e1824076830702660b4c2cd849d152e080c01a8b3d05dd0c1e169855f0b36127422c82ef955a08f653f88d4829f0c7c18e8092800b0eec1ee800501db03b4056400582e2001c004859b093a0014083800b834e080a002c2ef07ba00140b88007077600242cd849d005a185428184150a1a053c1dc80d31582042c562817d0016070454b81a704060aec157823c84072a5c3f883071185053e0ee8203053a0fa43f8814f010a2352101cac501b10126280801f07d1001e2c380d7186a012400340d78b0e103c3328614800f120c02b814107ae1002002c0070c0e00141dd817107ba166c1018c350096110c24c850108fe007c56283c101ae04240c180f48933047461a4443986a0e06562837c8407001c30383bb07ba080c56281ae84070d241dd83dd01d902d6410802385662282003c007001205c405a86650c2a008c28884d1040502d60b880b50a1a143c30a40b5849a138408e80498a2600b62888614801305c42ae800907021994305850f0a26093427080b5005a110c0288049042d02d602b814107ae02d2221c24d09c21fb401683b900a217c21c0c009077605c42ae83dd07c6144420a850d081e00b41a480ed958a0bda016c7ed049a138407683b900960444016821681db034c08580ed01de024c1bc81ff07010f8e2ae8614803f0934270849d08b2120c54b814f0fe22354461857500f500260b8855d07ba00240b883dd05ea157400f821103fe07f41f18433834a0e2a1f1c24d029e1fc440488d5010a246c14e401f83c205c2004c107003e0022193c62b17010c1e193832d11aa1e543158c0e82e32cb434c8171036a1994104c01d069105c65968699036a1994158806b02e211641048133081e223c239800e84130f7418341718d32127459682b100d622842f782e50bbe129c0da866507ba05c4104835982660c1e24a8ac48413228420a840f0126223c24f831c82e312745968699056201ac45085ef05ca177c253859b0cca24fc5bb86410f561ca43d886cd0f4a1d94398888711161f3c1ee848308fe2254562888f112e2aac2e084870afe106c06684990866007c18e8359060e0dc404983e30a96110c04a8207041205c416644a7914206d4332808d01060c7c0c3818304d2223c5e4857f08b2126224fc57f093318ac504407b80f6280a06fc57701be1e5448f4497836a123e17b8348891700a4402446b80522f7a05ac40f0aae0e8203ac58705ea) (q (ReplayFast.packedGroup 6 0x9fc1558c1f0c42148c292806300ca0964197419188b2120c0c5c00f0076223a081c107100a040c000410780020e8c1588801036a0822081c28d074609b207cc1b507460c7c0a78415036600d402d408985d20b2200ac45d06ba106c4c289e1069612442c683f6800330d40008a97047a1a64044847f006a005400181850206004408380f912f9040e0018015030a1a64044847f006a2b044be805703b20abc57381550972000c29082e10b620a0c2b08c1714e61e943d887ab0f5a1d94374875d0e4214d44cf83610b8a0674086836f05fa152c19c81910316170a044c23d002a1a6400181030022041c044897d030b15d41ae81850659040e162837d01b205044be81030af20abc44381cd03820a720d1c08b07c505ae5a58640811b2d2c073401f80ae120c5c783128003000461a400b88b203e4005400180061a6400a823d059a2a5c00f8107002200d423f8ac105760b8c2d284b90c861eac4d782af0e521d742b783310f9e12dc44781db0f5a1c84102862902aa1484523853506ca109c046888716ee01f41498000811b015c01a847f1582076c046829f05ae068c0b585ab0276145c52b822b0f0d06ce0d9870e81f3103c07c86fc803f2a5c00f82bb05c612e4012401f855e007c44742cd940e0b3454b42ef8ade169455642cd847a0aec17184b9004a0b1400883ed12f90b162b781b9159d0aee0f082b58542080a0fbca4b012502f6172847509722ab200ac0151869023601a83f3082217e42e281f7021901b6239856f0569005646a8a970d3201b40018015020e004421888891186015c241856f0b62076425c82e502b6190c03d88cb0f4a1eac01a8ac10eca1d744d281550a4214d41ab842712be229414f81a3017a023214fc321060a0432046c0570906024c1cb836f177a152a00aca970d32000c00a81d9003e232c0ad88d30113103c1df8089011a116c593415b8ade06e200fc03504260aec01a801f02b60f4a0aac0570ab2085a00aca9700da000c461857508e6005401dc4b905ca0c0c30d803a802b2a5c461843111a62224001806d0b621a640aa88cb06f200542ae808b06f5005600a829e82ab03641be8a97118610c44698473000615d403685b10d3200d423f87910a32055424e82d505dd0aee01a801f07a609d42f4832503060c4a11cc795130a278425b406d91aa30d403688d30d32000c54b82390513078425c8a0b04e7230c12ac47306ba15d4314802517061e52036c0030d322a5c11c84b90bda10c42d2856f034e230c46582711012222403d805708fa00d40f08003042e083c12a8559070a154c0d98ab5066a145c0368ac5075e0a6412b42718ade169425c847500f509a625c8889042601ec12ac05703c212e410b820f0ab2154c290807305a6119c321863105161eac4d1875d04a7109c29a40738b56095c0398254818b278423a856f0b4a0e34062853484731a6410ac1e10542080c61a41d986fa03640a041b98972069a01dc5b106ba00ec25e41a788be02de2d2807a811b023405b41858f2a27844c78b9c80370d742ba8c210a7a14d459f801b0a4a19b435b81d882b709d4191809282ab0c840dc40fb86d210ec05240f9800a1452078c40f0aae03e4002883a816f0eac13440a18746061203fc31b078500ce5ec814e8007256450288cf0066255c03f80030f2a263c050828d182a0bda001c93500fe00cc4ab85b708de18a42af8af910be00cc50288cf07ca206c0018909052e2f3a03fc07f0f2a03c444d407f80fe0f9440d80b7126a12e406d80d30ed600cc4ab8a05119e263c5a08c17116a03d6146807081e30f9440d89350066255c50288cf0fde2424158885f00060a3403f83e5103602dc49a84b9018200cc4ab8c170f561ca4555894101b6034c3b58a05119e03d401540b7940a233c1f2881b036a00cc4ab80a1051a0ba445a87cd0f5626bc44d82b110be050448487ef1269028644d803307ca206c50288cf000610f203fc03307ca206c50288cf05ee000c0784033940a233c0508665000e028403f8033058a217c05b8215128102de50288cf07ca206c05082bd116a0b1442f889b0516199413685ef05b601fc17e80330c5617b447587eb01f6242449a833b08e62d041d68a090f4a1eac20e841f034e1b743d987290ae22dfc187864d05e205b411083d10ba5016e02d851e814303c40198a05119e0f9440d88eb0fd6226c072894101420bdc06c83bd053a03ec07a890901de02fc49a8125095602dc45a40a1940a233c019862b07ca206c25980a1035601bc1f6876b12120cdc23b81a717da0c9c16e859b03ce22d2050c4b30066281446783e51036226c072894100fe18ac47587eb05ca03ec4848477016e2fb445a81a705d20ecc19b808f0ed6034c07785fc80ff00cc1f2881b140a233c47587eb0bbe01fc14682e905ee22d425980f11136039405b894101f6242203fc89b07ca206c50288cf0bbe0cfc0d4893508de068403f843d140a233c0d581a100de09ac0f083ed02aa1daa03fc03301ca2504259862b07ca206c17282b11412217c07d81a70bb100ce03f83e51036056c50288cf06d224fc45a8229151e1ebc3a884b3068e0d040c481a1051a0e4401983c108ca230203fc3e51036056c50288cf06d224fc45a8229151e1eac4d787b10d9a1e9436e82dd0c6217b447587eb05fa053c44d80950362) (ReplayFast.packedGroup 6 0x2b64067807d0f261e543ce81d103ae1fdc47b88a10e621d944c284250ea207cc2e0836102a619bc37a84d70e72016c267837305e5026610285d500ae000400180870ac20dfc29085490a9617141b78373021a067437d84c90a4e063427d408783d6020203cc01100ae0da42c38a0b01660a5c1a0403d80ae08140d4803d0baa16a417b80d9040604440e68459019d01b618d833e807b0da42c380b3068d00ee2908c0506ba1cbc39586ab130e27cc29a8241047e08d2008c001007600444618477000615d4043803d00fa2352032c41d092218e4312401f86ba12b42908a7d13d21d643b187610eba186c20e841f0dba1b344c88a61019a019410e82c3057e007c09e811504ca074412380990711019603283f50799007e124813d0585004601d80010006007c0084027818212b402d85370162128c1a840178a4215bc2d48479031e2b6406787930f3e1e543ce879b03a2075c3b28683130a27843a887210a6a25d40958079004e0d9c00b80c30dda03fc37586bb056601b203cc079132901f62d882e509662ab2008cc350d3200442c3837f000600ec45f8087007a000402b80a1011612bc0df87ed1196222448d846511aa2a5c2d882e50966190c20d807b0f4a1ec43d587af0e621b34394875100b62aac210858d06ae14b429980b109fe13e405d83f309920e6c086836f017a2abc04982a3012a01f43168692816306240c9813f0212092c12480e104be06ea050c03b010e00f400080030ac6235454b85b109660236237807a80ef015c24081111592246a01dca970006000401e808700ee11bc4be823d0aea00ea03bc077007a0004050800280ef30d400180010d3200f40438a9700ee16c411e407780ae03dc008858706fe0b7c0ca84ad08de02dc04584af055e08f43e7888b112e01dc4da841b0f4a1ec43d587af07e602341e487310d9a1ca43a8836106ca0dbc61c80bb00b62abc0718aad0b8202c4299869b048619bc10f858081c709e414082e6816f11bc2b186290f2a1e74212875106ae13fc1f980b6819f158c53340bd830605e408440b7874210b41cd40b3945a1062043cc35010e29fc05940878d32000c000803d010e00440598a9705c216c423781850956039c3d287ab0e6226bc1578a4d111e26bc39484ab08de022c05b84af112e2a8c2998420816f022c2ae872916621d7406c80f70d4e0f6c1b2852d111e12bc44b889308362aac05b888716ee033c03e40b783820a7405b8ae6816730cc0008699010e0044001803d152e036446a85b108de12ac03d855f0ac615d404588c3095e232c444841b0166190c3d287ab0e621ca4210852d12be2294128829d134a02de1bd812506de10dc05f40b380ae06fc04587ed01b20b4c16a829d134a049416582cf064608cc04985950615021e000803d0006021c050ca7f152e11bc2b785a9095601ea043c003003f235400f8a96808f07ac156401b930a11bc1ae804713c21094254801a80db07d4071837280b705942698a3c807b00f453f805a807b016c34c8001000600f4036407789660b8c321406d80222a5c03681e109560952036c97d07da30d201ec05b00021a640018c3505762a5c157856f0966169417186430f5626bc551889708de00f44da8ad912fa0fcc1bb80570ab212041cf405b8002000c34c824d1012232446a84ab003e004401ac1e107da09ca00fc46f095615bc05b4015800615bc05940018002016c450801506da0e8c04340158006000407c805b11420e8c18d814f117614141458105002a00d41b6828d036e228447b87f70006014423f82130976146448786d5093a077c49d40158746053c282828d020a0b4c18f80a111420c6c45d81b705662084028801f02e6243c49d801500ee10340368415002101b64a388f70fee16a403683e907322c942438145039a083c2a6821680ef06dc29f851b17d60f7c03b4015928e24ec20d8459051a0c7c050814f036e1fdc1d184c906ea14240d98613002216a400a87330882038414c85fc814315bc050801080b7016c07c80010746000c05e8011014214e42ef83470722040c0d783c1006a1fa40ac81910566062a0c8c003101e00ec0074159874613c205ec05b00020e8c00180bd02b213c40c883d3036a0b941d1803503b6294c3188baf16ed076e572800e8323016c00083a3068d05661d1825c817b0e8c0d7834680b7000c07c80010746053c0db805b032205642d882e5017a004405084150266146c22c849d155904a6154880e817b06440ac82e5000616c402d8001029e06dc18d80f9074615bc09481db08b211fc23e800f017a00ec40741298252000a0edc8db026612741f986430f5a1c842fc85c507d1016e000814f036e03e418f831b00060e8c01a8375032205640948011082a035c309805b090a06ce55a8beb07c201da094c50505a604a40d982a714a506ce1598b76825316c40db800f0ade056c25c8817025201ea0acc001029e0e8c1468504825311640b94107857e0b0410d8129022a0562081c39101ad02862af8563014103e607c8b29057203e608388a1020e201408388490002040c083800301f206440d985df113d06ce2bb85b1074609fc1f387810bf617141e080350746225c0dc800e83230004082c3a3000d03e6001810303a615dc2d8810700020e8c17e831b020a221c5bb87cf1116001c0c880f9113e)))) (q (q (ReplayFast.packedGroup 6 0x12c4096815f07be130201ecb7b0e5a1de2019c2f701b2035406e8493004f200419b878a803f00043f8862b0f46230c00f8027053a269424688cb08a630d2013c0010fe20214001401f81b230d200bc02310422284000823d05620bdc06c829d03522284072801710ca251c19f803901de02fc085817f024e12041b58138802f0a744328947067e00e40778011817e17f42ec817f0125000600082b90002004400b801f0006009c01985d504e2179a019c36900662ca2013c01100020acc03540018022005c001801f000200f42598027008e202c3df805b123e1e544c289e1131e0c44403806d103e01fc40a406d86360a3403a405b915a011e2bb828d008e05842d2808d0689011e1b48078804f007c000803d002e000c0088027002a17542d28047016612cc036805b05ba0bba036c5a50119011e00088ad0002005c2378011004e00f400f805b151e1e943d586d3135e004400b828d000211bc0d5846508b2005400780bb10b2015c04481e100de0be4023833f0f3207ec0d0405b851a016c03688ae804f0a341b48033004d00f601e80b1002100f6000801f002e0044001803d002a17542d2808d0103205415d8858807b2cd41b4803c80ff12cc2bb846f041501d61b4834080db02440d0405b80da22ba00fc2c7003d00ce0f0828d09e20d2418d814f0762028c05382610b2a0ada00fc865016a000400b801104d624ec23780c103c2000c47b87f7057606ac03784ad0f1a06f400f836908aa258c00a890f0c5205543c9879500ea1d944c2836506c20d5421a401f851a00cc2784017802200040018017003e01fc02d82b100d609fc2b985a903a60b942598c15010229cc17f87b10f560fe4366875d0486092c2ce853d04c6018c0468276810315dc2d881d308ee09bc17284b31722108a03fc1610002016c00185b1003e15dc0e9801700220da4045807f0102029415880a905ca12cc2a287ab0eba1f8c1ed40a986560bdc03340a5800600040088017003e016c0408369011601fc2d8857703a608a417284b30a8a1eac158875d07b611dc447405b858e007e00080110006007c43285b100b60054046885880b700741b488490566009e03c8800803f000c01385d50b520054000801f016a023439e40278022005c1b4808b0aba185405280ab01520d2414b8216803f016c00880170006000400f85d5002a16a40138c150f5626bc551808d011202ee2b589028113022449880b7890202be02b8559007e0442044c0db06a624c2013c93b11ee1fdc2d484ad08de18a43c9879f0f2a1e7439886cd130a27840ef84250ea21704487835706ca0d84396894705222aac013831b01120ba4165829d030207740b84027921e015c2ac87f713be009c0e68bce803f004400b83690116157403c8615014a02ac05483d9003d016e00880030002016c1b485d5002a16a4057806b01760db2057c0030022016c1b485d50b52005417b80010406073405b808d0186031c314879513c2263c29e80d10a6e0f6c1fe85250bb61f8449780af06b5031e23b89028187000c000801100b60da400a808d039a03640d482f700ae044422c833f0cfe0c6c0ab40b7802201ac17b8203039a03640d4805b06d200542ea8003002e000449d833f08de15e417e831b029e0e3c314890f117625542fe87d30f260a2c07081eb0d2d026614581070559020604580fa803f005c008800106d2157404581a302a203ec3078347082e15b418f85fd12aa0fa422484ee802f00440008003003e005c04080b7058d02060e98081013222b403240999042258c23c852881030bdc19585ed00770ac403340178006158c00f8011000202642ea80c30102158c3fb882111ee005c01d893a818700040018011003e02642ea85a9016a01ac0018563000202ee15980b3902a0236255808c8133158c1b4805b013211e403e88a1056602661b4805b0ac62084040c8ad00f9016e17b803d86820d240d6814e803f000c0088001007a007c0e983a508ee14a4032896306d20204114401f8006158c0088001003e17542d4805b08ee16dc0678795039a278453e809901430bdc101405b8002007c2ea80030b5200f4050805b12050286008800100060bdc10181cd019e11bc481401f8022000c2b1803d00020da4114893f014211dc03e87f711ee228445d801f12750286050890e81630ac4035407980660d02032c5b1019d007e14582d908ee158c29084ad06ba077c03287670dfe007c2d985a10296031c06681990d1e08744f981f103861d8a01ec0110002000c03c85a9007a27743ae82b10f5601ac60a88a0807b000403c80030ac200f443280b3016201f2059c03d003a000403c80030b52080c0e680cf016311bc42c4079802200040018079016202cc4b180b78b620b942598bf5143d02ce1b48081927e0ac44508081110d02c60018563007a01e400880010baa0da443280a180fa11bc007408185b212cc36c4079802208a40b0403d86fe000c0088001040a00f403c85d50ac2016c040809980fa24ea040c00108ca11640018011007a081403c85d5014207341bf805b0ac216a402b8521001e24ec3f08895096630543d287ab0f5a1ebc36987650eba1c843a881f302560264023c011112a0bf418d833d115e043c040828b01c2011a050c37f00b616a45f2875d0f56305449d405b8ac216a429084ad08de) (q (ReplayFast.packedGroup 6 0xb201ec5cf181900be23e894c805b000400285ed00060c340438646804b001400085ed002a000c2d480f317ca09ec14287590eba1d943d9878315fe28ac15283f90cf9007e396848106a600bc05740178c56192c009c5c50fa10046000862b000a000c35187a50f6614845b0830111ea0a3c0e881d7050a130a005c6d30f660c22004c48305ee06bc06c804d066a0a740f481c70225001e00180050ac200042e585a90eb21dfc3d2853b10a22902002c161000600242d88001001600142aa800705ca29043d589af0c520acc2ba888e800b00440098665001e000c0048001000e0b94009800b01ee004423a85c7000a11aa003c011002619940034013849a002e005848b0016004400b8665065624fc24b8013001e000c004800105ca28043d589af0eba1ec436686ab0f4a1ecc36e85b1002212e401287d911b222ac42981d30aee247c13e8b47039e14f430e8361085e05b4187819b0299004e00180090002004400580170cca125c1728a010f4a1ecc0da862b0906103c0098133093a132454f864905fa171414380f1069e0072005c011002e19940078011002e0af400f880710161efc00180090002199400382e514021eac3ae87290f4a1ecc31585b1096e203c06b80050b8a089c32484c90015007e00180090002005c0088665000e0b9450087a50f660af42ef82fd05e2171406b800f0002000c00482e514021e943d98a9f05e2229c3d5875d0e521b7431585b1002212e401287d91156223c5bf828b0ae20b040b6830f0442045c08d83d10ba614842b1822704a61c4a00bc01709c100661ae8bfd0659005e34c8017152e0024000862b000616c43f888c30aea11cc181835d065a1e544f0898f0a7a29040e682d30405005e00b8001001218ac00185b10022076424183bf00ae0b9454b87f106ee100425c88cb06ae117c20d816a802f1a6400185630a4200242d88017152e000c2b180010fe2230c5ed832c802f000c00485b1002200040ec848300ae0b942008a0106ae27e2004c00902c1001615e8665081e14ac06b8267068e00142c2851b030e0ca2004c0231276000400887f111aa208400480010cca24fc45d8637036a000c056802d05ee004c2ef80170aba0cdc00c837905da0ca40c1817f11f202f402580bf0f19006623f809d0a320474272878d0262034c5364017805a004c48784730cca24fc45d88a10516005c1af8946802f00b4009890f06ba11cc2ba8665127e22ec450828b0bbe02b40da847f013a147c1e7851907e6105459284e50126005c53e859b026d005e3ac87610da61c0c021401182c2004400b80190812179c54b800305ca000454687ab0eba12cc31584bf0b6200040018815120622542c38bcf01ca07345238088803324ec00bc0110002000c23784ad002e063c064845508c2007c2d8862b05ca2a3461580fd136e2fcc15987b106c2135435582350292017c00c84070e3a047a00fc023002f005c00884ad08de0004001801f0b6218ac1728a8d01be12fc0b785c70f4a1eac3d787b30e521d440b485c1166200f43df8801101e205c1bb8805008e201c174805b15e22a5401389150bb20d5c2cb843880b70ddc0608b5f06ae165c1d9833f026a04040bd87da808f1ecc36e84ad0002000c5a7830d0ae22cec14583150436163c22b83fb0e0e0d9434a403d8006004400f82e500022a343d287b30da611bc03e855f0b8e05bc256862b097e037c00b805b007a20d442984810c561f5a01ec0010c56000c2d8808f066e00c414e81cd122a0d5c01f8353007a225a01fc3370062023c482874501de17642fe80bf03422dc4049403d853a0cdc047800100ae00fc0238353007a0cfc5f782fd0766192c20985c50366184202dc001000611bc00882e50b8e05bc256862b097e037c00b801d066e00c402d8897016e223a02dc011095a000417280030c5612fc0b7846f0b8e037c00e8017066e00c41748a8d0f561ca459887af0ea21e943d981690dba1b4c03e855f0f5a16c402388ab169e0c342b88b3b0436163c38387d9062a0fec1b086b2808f199c02b803f015e07ac084848101c22f54458403181b6034c3a283530ef1007e4108011001200040018031011e1fdc47b88a1003e039448789470b0e015c24081c501d221fa018c00100061fdc47b88a1003e0394487894700ae282c24082951231005e00087f1002212b42378003117e1f5400f88c311aa0b9406f824d02de171c42684e111961cb400b802f06a5007e256823b03be1e5200bc05706a6120403b8377037e05dc018815c8023007c00882f70656124a008c0170022007c02382f7065600ec42c404785ee00cc14e81cd0002000c40a892f0352225419f80e5126203bc2fe810b017e0ecc22c812100ca1764194403381b2205200fca970023000400b862b000616c461380cb0fe2157c2b185750f4a007c17b8493002e000c2d880010c56309c2af85630aea032c3d287af0ea21ecc23784ab01be004440087c710a6059c0f6885a802300042378003002e16c431584ab184e157c2b1857501961e9400f82f70fe2037c3d98033053a073448a83570f5e1d444068011008e019a008c2f715e20cdc40789050e8a06a40778011067d011e17b8af1066e0a74000803d0bb2011c40b8377095e165c2e281e51676201a023c0010352015c229833f17de0424049832902fa) (ReplayFast.packedGroup 6 0x342ab845306ee2f4402982b50fba0804039400d895611bc000862b000614842b18c270c52088c2cf85af0f2603b41b2834d041a1d94147854b03de1a3a003c005001600242558003000e08ec3ca898514be0304135400780021fc4004800b00221754006888f000a12ac0008587100a004c146826b03c20bec19b8067018208440278787031e07fc05c8461000e225a009c4ab08de000431580030a42158c61386290b36167c2d787930f2a1e743b289850ea200dc59880ed069a29c42e285d10c2223b41f98196801b118c2ea82b30b0e00040728005102e0a3413581e105f60084108800d004e07fc05c8006801b000431580050006158c2a9800d184d0046005800908de17540018011002600662ba835d044608ea009c005095611bc000862b0006223c14681e1035601bc05080e5007e1d142b18c271412166c16e81e71155004600283ec8017002400085d50fe2213400087f1186612ac00280350005002649d80010fe22194002800300160dfc11d8795130a004461a882100123014146826b03c2166c19980dd04b6095c0e4806900b20be2008c00500062354214826a801700142ea80b507da243a004c0030aea278400283310035001e075839502f6061c19f40058006001c0e980050bda00542d4800b0022205400c800880230ae400340098016000400285ed000616a400a801f0072001c004891f0f361c8401583eb01be074c3ca89e1078e073c198879f0d8a046413f8815094a0ac42d386bd0e3207e404d400b800200142f680030b52005400f8039000e002448f879b0e4200ac06f81d30f2a27841e38b47039e0cc43cf86cd0f261ecc12782db05ca0b4c24e827f01b20df40af816300ba091410c82250d920ea424384a509122a5c4578a9f024a048c17e82d08013001c15c8009163a001a004c001000a17b400185a9002a007c01c800703a618ac07b800905ca002c3518b570f560e1c3ae82308013002405880068017000c0028001000e046413f81d3003e18ac2f680150b520b941f382b1183e2d5c5b18b650d860f1404b80630a4a173c202871b0d161afc02240098cea001e000801f000a17b400a80030b5200b4003800900160c9c42c800b0c521e543e3884f06ba009425284b5018a2002005c47310b1002601680070002007c31580050bda005400185a90072002403083270c52294c24e879505a60b940a181af115e225424d80d90142002c0af4009800200142f680030b52005400f8039000e00b422c847b08e611a440a8931036a0044172802d08b2001c23d847308d224c400080050bda000c2d48015003e00e440a81b5002222543f0862b0d461e943d98013001205d4457833f05fa0c5c1d9864d0f220144264829b042e083c2a7844c80271eac3ae87a50eca007c0028001000614845c98383186d004640a80330142042c077892e8013000c000801f0c56001435187ad0e4200ac2d485ed002a1eac3ae83310f4a1ecc36e86d3000e284c186828b09920cbc0b684510236078c0708a75050a0262003c02d00122cac003873c801704944974007800200142f680030b52005400f80390252007c00582e500d60acc001801f000200142f6801500160b4c17282db035e001c00886290f2a16a419389e1028e1e6c390802b130a1e4c3d9862b0f7e201c0098817067e0bf41d986330c9a02541d34013800200142f680150c521e4c3d9801f0c5600ba008c559035e116423a8ae5100e0ddc19f80550765001e000801f0c56001400387b307a9002e000801f0c56001400186a314a61e9422c847515ca1ecc005855906ee005c40282fd061a201c174825d0022142c22640118ab2004c021400b8002007c3158003000a294c23a87bf101600444024009805a007c00285ed002a000c2d48001007200c4429885900160b9416d80091095002e241801d0f8e213c01681b50002007c315800500061a8c52987a508be216c424801108a60ddc01e80430b8a11b40f582010276002c226884b09be04bc16740438006000400f862b000a1a8c3d287b30e160bc201ec02d1092120c00f8003000a16a40008009109611342648a12806300b400080050bda000c2d48015003e00e40da803d120600c416982e505b6080c04780d91156077449f8745024a057c05f88a90a1e03bc0b94031836a00f444788d90fb2000400f862b000a000c3518a5300221e9422c845f0dba241401881dd03fa072c10c8571115608bc09d81f68063241408e80310c9e1d1201ec01f03b2015c24182e50be2047401e855910fe07740cf403d8006000400f862b000a1a8c3d5875d0bda11142b38086807318ac613842b001d00b6016801f000a000454b87f1086100b661a8343005a000400f862b000a000c54b87f1117e1f54461848303b20b940ad86a3119622243d280110f662532016c001003e18ac00285ed002a000c2d48c27152d007e05a823d003e00142f68015000616a43fb88f71276009600c8025039a0282015c005000217b400a803d0005009611c832c803f0b1c450893b121e219411e801f000a17b400a800306da16a42f681b503b2120c02b811d028217c406088f9007200ac4a3845f0c521e4c3ca879b0e6226144f08721177e2aac1ab849d0091007e16388a1047a2194487836d000203944a380050bda10ac47b87f7003e24fc01288bb039a))) (q (ReplayFast.packedGroup 5 0x167c2cd843f00260b740ea85c1056200342e482230f9e221c0d581e7111e225c29780ed041a1a3c3c38a7708a5004e0088001000611bc31584ab0aee2824169843f0fe200ea008c013068a004c00880050102179c009c0130cea004c00880b08027000400987f1109a004400282148027004400281af00260e2c2ea4013802600440d780050542000c2b785a5002e0aec06c8203109e1f1c5e8802510a6120c08580ef02fa216c0af849d034d005e00080130c5600440d785ed000a0a84000806b056600a413581e1067e035406e82fd0f16006c5e188070652020c0c18187002a0be410880590ab20e4c57287de802b000400181eb0c8e07f2009c0130169004600880150689004600a893b10b200440028001001e0a340f086651272005c40a81b500de023c19f879905fa2f0c00c801b0652060c09d8313126211a4481401b800a03d200cc0010c56000c0028a530fbe0b7423888ae802f179c00ac017002a2c7a00bc011000a0a3400a801d0972007c00c880100360014000862b051a000c2b785a5034e18ec40b87a50f66005c17e833f034a0bac5148806802f18ac47a8559002d006600f801d002200141468015000609c42ea801908d5007e00e84b9002a001400180211002007c4074021803a12e400a800500060acc235888f003f078412a401d802a02d200dc5d500330a1c219827501ad00560088001000600142f78161002a006400d862b097206e42d2807b0c760ac422c84730f4a1eac3d9875d111e007c00e8896803f00040018bdd040e14ea00dc2c70033000400880050bde058400a81b500061fc4009862b097206e42d2807b0c76116423987a50f66006400d87c710b60074290809f10910076002828d036a00041bb844d0992308c19f401b800a0a3400081e1067e2c440aa4019800a06ac14681b50002214c482806f03c20cfc3a282fd11ea04ec2388bc30651004e002828d0bde06d4000886504d6078419f88f91786004c4878313030601c41944013800a21940f0828d036a0cfc13588f917860bf447b87f7000217bc0b0801500060094196859b0f26079c12b87b311760ca40e4822d12fe04ec1ff8040802319d461a8a9700021fc40028003109a00442ea828911a9004661a8a97000600043f880050bda15bc46a84030c5612e421885a502b6230c31d88cb04d21e9404284c90f6616ac5638352801717540028007152e216400080090c56000c07b81ab00de02041f687990966240c25f857508ee0b7419388af0b36079a003c0071656001c0048003001a214c0058848801b11bc00c400b800e0004072885b0016001414687c7109e1754004837f0902) (q (ReplayFast.packedGroup 2 0x1c2f680110002000c002842b10ca16e4146826b03c213c445d834911f20bf40d88237002a072a003c2c70007001c58f8002800f000c10280010fe200343d14003800218ac0088003087e001a006c011000218ac255846f000615dc5048005123e1e544c28b310f3a1d444f087930f661d9416983270b5e) (ReplayFast.packedGroup 1 0x3112a0014001800f0002004421585ed0562002a002c73d000700140088003058e0022002c0050006008a002c0031042000c00087f111aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h28 h59 h60 h64 h88 h90 h91 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z964 u91 91),Z2030,Z2886⟩,⟨⟨(R u71 Z319 71),Z4013,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1196,Z2258,Z3337⟩,⟨⟨Z573,Z4104,Z573,Z573⟩,Z1557,Z2462,Z3656⟩,⟨(R u71 Z746 71),Z1819,Z2679,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3958 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z4048 u91 91) u126 126),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1343 28),Z2332,Z3437⟩,⟨⟨Z626,Z4122,Z626,Z626⟩,Z1594,(R u57 Z2490 57),Z3699⟩,⟨Z790,Z1870,Z2760,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1095,(R Z2193 u59 59),(R Z3183 u58 58)⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,Z1470,(R (R Z2376 u106 106) u126 126),Z3505⟩,⟨⟨Z664,(R Z4141 u114 114),Z664,Z664⟩,(R (R Z1654 u88 88) u92 92),Z2595,Z3753⟩,⟨(R u1 Z828 1),(R u37 Z1907 37),(R (R Z2804 u114 114) u126 126),Z3896⟩⟩,⟨⟨⟨Z262,Z3994,Z262,Z262⟩,(R u7 Z1141 7),Z2227,Z3299⟩,⟨⟨Z493,(R Z4085 u106 106),Z493,Z493⟩,Z1515,Z2411,Z3596⟩,⟨⟨Z702,Z4161,Z702,Z702⟩,Z1729,Z2648,Z3782⟩,⟨(R u90 Z901 90),(R u101 Z1941 101),Z2839,(R Z3921 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z975 28),Z2049,Z2897⟩,⟨⟨(R u71 Z327 71),(R Z4035 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1207,(R u37 Z2278 37),Z3352⟩,⟨⟨(R Z593 u92 92),(R Z4108 u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1564,Z2466,Z3665⟩,⟨Z758,Z1830,(R (R Z2694 u114 114) u124 124),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3963 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1051,Z2122,(R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1349 28),Z2340,Z3446⟩,⟨⟨Z635,(R Z4128 u126 126),Z635,Z635⟩,(R Z1605 u91 91),(R u57 Z2503 57),Z3710⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),Z2766,Z3875⟩⟩,⟨⟨⟨Z179,(R Z3982 u91 91),Z179,Z179⟩,Z1101,Z2203,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z453,(R Z4070 u106 106),Z453,Z453⟩,(R (R Z1495 u89 89) u125 125),Z2382,Z3524⟩,⟨⟨Z675,Z4146,Z675,Z675⟩,(R (R Z1658 u88 88) u92 92),(R Z2616 u59 59),Z3757⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2808,Z3900⟩⟩,⟨⟨⟨Z287,(R Z4000 u91 91),Z287,Z287⟩,(R u7 Z1149 7),(R u60 Z2231 60),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,(R u90 Z1527 90),Z2420,Z3619⟩,⟨(R u7 Z714 7),Z1735,(R u60 Z2652 60),Z3787⟩,⟨(R Z913 u114 114),(R u37 (R u7 Z1974 7) 37),Z2855,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1018 u88 88) u92 92),Z2055,(R Z2908 u88 88)⟩,⟨⟨(R u71 Z332 71),(R Z4039 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1253 57),(R u37 Z2294 37),Z3385⟩,⟨⟨(R Z598 u92 92),Z4113,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1569,Z2476,Z3674⟩,⟨Z772,Z1851,Z2722,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,Z2135,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u60 (R u28 Z1403 28) 60),Z2344,Z3472⟩,⟨⟨(R Z649 u69 69),(R Z4132 u106 106),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u28 Z1611 28),Z2553,Z3716⟩,⟨Z801,(R u101 Z1892 101),Z2771,Z3879⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,Z1111,(R (R Z2219 u105 105) u123 123),Z3246⟩,⟨⟨Z467,Z4074,Z467,Z467⟩,(R (R Z1499 u89 89) u125 125),Z2388,Z3550⟩,⟨⟨Z680,(R Z4151 u126 126),Z680,Z680⟩,(R u37 (R u1 Z1678 1) 37),Z2639,Z3762⟩,⟨Z871,(R u101 Z1933 101),Z2824,(R Z3906 u91 91)⟩⟩,⟨⟨⟨Z293,Z4004,Z293,Z293⟩,(R u71 Z1172 71),Z2236,Z3321⟩,⟨⟨Z526,Z4094,Z526,Z526⟩,(R u90 Z1532 90),Z2432,Z3639⟩,⟨(R u7 Z723 7),Z1773,Z2659,Z3816⟩,⟨Z932,(R u101 (R u71 Z2000 71) 101),Z2862,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3953,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,Z2060,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z340 7),(R Z4043 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u122 (R u90 Z1333 90) 122),(R u101 Z2317 101),Z3417⟩,⟨⟨Z606,Z4117,Z606,Z606⟩,Z1582,Z2484,Z3690⟩,⟨Z779,Z1866,(R (R Z2748 u113 113) u125 125),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1076,(R Z2142 u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z415 65),Z4061,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u60 (R u28 Z1414 28) 60),Z2348,Z3495⟩,⟨⟨Z654,(R Z4136 u106 106),Z654,Z654⟩,(R Z1630 u64 64),(R Z2565 u58 58),Z3722⟩,⟨Z806,(R u101 Z1899 101),Z2783,Z3883⟩⟩,⟨⟨⟨Z189,(R Z3990 u106 106),Z189,Z189⟩,(R Z1126 u88 88),Z2223,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u90 Z478 90),Z4079,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1508,Z2401,Z3577⟩,⟨⟨Z691,(R (R Z4156 u114 114) u126 126),Z691,Z691⟩,Z1723,(R (R Z2644 u113 113) u123 123),Z3775⟩,⟨(R Z885 u26 26),(R u101 Z1937 101),Z2833,Z3915⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,(R u60 Z2242 60),Z3325⟩,⟨⟨(R u28 Z549 28),(R Z4100 u126 126),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1540,(R Z2458 u64 64),Z3649⟩,⟨(R u71 Z739 71),Z1813,Z2663,Z3823⟩,⟨Z943,Z2025,(R Z2880 u64 64),(R Z3936 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3941,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z969 u91 91),Z2031,Z2887⟩,⟨⟨(R u71 Z320 71),(R Z4015 u126 126),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1197,Z2267,Z3339⟩,⟨⟨Z583,(R Z4105 u106 106),Z583,Z583⟩,Z1560,Z2463,Z3658⟩,⟨(R u71 Z748 71),Z1820,Z2680,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z362 71),(R Z4049 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1344 28),Z2333,Z3439⟩,⟨⟨Z628,Z4123,Z628,Z628⟩,Z1595,(R u57 Z2493 57),Z3706⟩,⟨Z791,(R u37 Z1873 37),Z2762,Z3868⟩⟩,⟨⟨⟨Z141,(R Z3978 u126 126),Z141,Z141⟩,Z1098,(R Z2194 u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z441,Z4067,Z441,Z441⟩,Z1472,(R (R Z2378 u106 106) u126 126),Z3509⟩,⟨⟨Z668,Z4142,Z668,Z668⟩,(R Z1655 u92 92),Z2597,Z3754⟩,⟨Z833,(R u37 Z1908 37),(R (R Z2805 u114 114) u126 126),Z3897⟩⟩,⟨⟨⟨Z264,Z3995,Z264,Z264⟩,(R u7 Z1145 7),Z2228,Z3300⟩,⟨⟨Z497,(R Z4086 u106 106),Z497,Z497⟩,Z1516,Z2414,Z3603⟩,⟨⟨Z704,(R Z4163 u126 126),Z704,Z704⟩,Z1730,(R u60 Z2649 60),Z3783⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),Z2841,(R Z3922 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,Z2051,Z2899⟩,⟨⟨(R u71 Z328 71),(R Z4036 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1248 57),(R u37 Z2281 37),Z3353⟩,⟨⟨(R Z595 u92 92),Z4109,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1565,Z2471,Z3666⟩,⟨Z761,Z1839,(R u37 Z2703 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,Z2126,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z369 71),Z4053,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1352,Z2341,Z3458⟩,⟨⟨Z637,(R Z4129 u126 126),Z637,Z637⟩,Z1606,Z2511,Z3712⟩,⟨Z797,(R u101 Z1889 101),Z2767,Z3876⟩⟩,⟨⟨⟨Z181,Z3983,Z181,Z181⟩,Z1102,Z2214,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,(R (R Z1496 u89 89) u125 125),Z2383,Z3531⟩,⟨⟨Z677,(R Z4147 u114 114),Z677,Z677⟩,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3758⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1913 37),Z2811,Z3901⟩⟩,⟨⟨⟨Z288,Z4001,Z288,Z288⟩,(R u71 Z1167 71),(R u60 Z2233 60),Z3317⟩,⟨⟨Z519,(R Z4091 u114 114),Z519,Z519⟩,Z1528,Z2424,Z3620⟩,⟨(R u7 Z716 7),(R (R Z1759 u106 106) u114 114),Z2654,Z3789⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),Z2856,(R Z3927 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1020 u92 92),Z2056,(R Z2909 u88 88)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4040 u91 91),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1254 57),Z2299,Z3386⟩,⟨⟨Z599,(R Z4114 u106 106),Z599,Z599⟩,Z1571,Z2477,Z3675⟩,⟨Z773,Z1852,(R u101 Z2729 101),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3968,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),(R Z2138 u58 58),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z398 1),Z4058,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 (R u28 Z1404 28) 60),Z2345,Z3479⟩,⟨⟨(R Z651 u69 69),(R Z4133 u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1612 28),Z2557,Z3718⟩,⟨Z802,(R u101 Z1895 101),Z2772,Z3880⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,Z1121,(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨⟨(R u90 Z469 90),Z4075,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1500,Z2389,Z3572⟩,⟨⟨Z683,Z4152,Z683,Z683⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123),Z3763⟩,⟨Z877,(R u101 Z1934 101),Z2829,Z3908⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4005,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),(R u60 Z2237 60),Z3322⟩,⟨⟨(R Z540 u91 91),Z4095,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1534,Z2434,Z3642⟩,⟨(R u7 Z725 7),Z1787,Z2660,Z3820⟩,⟨Z935,Z2011,Z2865,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3954 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1025,(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4044 u91 91) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u122 (R u90 Z1334 90) 122),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨⟨Z609,Z4119,Z609,Z609⟩,Z1583,Z2485,Z3691⟩,⟨Z783,Z1867,Z2753,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1087,(R Z2143 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4063 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1447,Z2349,Z3498⟩,⟨⟨Z656,(R (R Z4138 u106 106) u126 126),Z656,Z656⟩,Z1635,(R Z2566 u58 58),Z3733⟩,⟨Z808,(R u101 Z1901 101),Z2795,Z3884⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,(R Z1128 u88 88),Z2224,(R Z3262 u123 123)⟩,⟨⟨(R u90 Z480 90),Z4080,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1509,Z2404,Z3578⟩,⟨⟨Z696,(R Z4157 u114 114),Z696,Z696⟩,Z1724,(R Z2645 u123 123),Z3776⟩,⟨Z891,(R u101 Z1938 101),Z2834,Z3916⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4010,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1186,(R u60 Z2243 60),Z3327⟩,⟨⟨(R u28 Z552 28),Z4101,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u90 Z1543 90),(R Z2459 u64 64),Z3651⟩,⟨(R u71 Z740 71),Z1814,(R u60 Z2664 60),Z3824⟩,⟨Z944,Z2026,(R Z2881 u64 64),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3943 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,Z970,Z2033,Z2888⟩,⟨⟨(R u71 Z321 71),Z4016,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1198,(R (R Z2273 u106 106) u124 124),Z3341⟩,⟨⟨Z587,Z4106,Z587,Z587⟩,Z1562,Z2464,Z3661⟩,⟨(R u71 Z749 71),Z1824,Z2683,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3960,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1049 u5 5),Z2086,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z364 71),Z4050,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1346 28),Z2335,Z3443⟩,⟨⟨Z631,Z4124,Z631,Z631⟩,(R Z1600 u91 91),(R u57 Z2497 57),Z3707⟩,⟨Z794,(R u37 Z1879 37),Z2764,Z3873⟩⟩,⟨⟨⟨Z163,Z3979,Z163,Z163⟩,Z1099,(R Z2195 u59 59),Z3211⟩,⟨⟨Z444,Z4068,Z444,Z444⟩,Z1473,(R (R Z2380 u106 106) u126 126),Z3515⟩,⟨⟨Z670,Z4143,Z670,Z670⟩,(R Z1656 u88 88),Z2600,Z3755⟩,⟨(R u65 Z840 65),(R u37 Z1909 37),Z2806,Z3898⟩⟩,⟨⟨⟨Z267,(R Z3997 u126 126),Z267,Z267⟩,(R u7 Z1146 7),(R u60 Z2229 60),Z3310⟩,⟨⟨Z509,Z4087,Z509,Z509⟩,Z1520,Z2415,Z3604⟩,⟨⟨(R u7 Z710 7),Z4164,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1732,Z2650,Z3784⟩,⟨(R u90 Z904 90),(R u37 (R u7 Z1971 7) 37),Z2843,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1012,Z2052,Z2906⟩,⟨⟨(R u71 Z330 71),(R Z4037 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),(R u37 Z2285 37),Z3382⟩,⟨⟨(R Z596 u92 92),Z4110,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1566,Z2472,Z3668⟩,⟨Z762,Z1842,(R u37 Z2712 37),Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1056,Z2128,(R u57 Z3110 57)⟩,⟨⟨(R Z386 u88 88),Z4055,(R Z386 u88 88),(R Z386 u88 88)⟩,(R Z1367 u59 59),Z2342,Z3469⟩,⟨⟨Z644,Z4130,Z644,Z644⟩,(R u28 Z1607 28),Z2544,Z3713⟩,⟨Z798,(R u101 Z1890 101),Z2768,Z3877⟩⟩,⟨⟨⟨Z182,Z3984,Z182,Z182⟩,Z1108,(R (R Z2217 u105 105) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z458,Z4072,Z458,Z458⟩,(R Z1497 u125 125),Z2385,Z3534⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,(R u37 (R u1 Z1672 1) 37),Z2627,Z3759⟩,⟨Z864,Z1931,Z2813,Z3902⟩⟩,⟨⟨⟨Z289,Z4002,Z289,Z289⟩,(R u71 Z1169 71),Z2234,Z3318⟩,⟨⟨Z520,(R Z4092 u114 114),Z520,Z520⟩,Z1529,Z2427,Z3632⟩,⟨(R u7 Z720 7),(R (R Z1763 u106 106) u114 114),(R u60 Z2655 60),Z3792⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),Z2859,(R Z3928 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3951 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1021 u88 88) u92 92),Z2057,(R Z2910 u88 88)⟩,⟨⟨Z334,(R (R Z4041 u91 91) u106 106),Z334,Z334⟩,(R u90 Z1331 90),(R u101 Z2304 101),Z3388⟩,⟨⟨Z602,(R Z4115 u106 106),Z602,Z602⟩,Z1572,Z2482,Z3677⟩,⟨Z774,Z1853,(R u101 Z2736 101),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),(R Z2140 u58 58),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z404 1),(R Z4059 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u60 (R u28 Z1412 28) 60),Z2346,Z3486⟩,⟨⟨Z652,(R (R Z4134 u106 106) u114 114),Z652,Z652⟩,(R u28 Z1617 28),(R Z2562 u58 58),Z3719⟩,⟨Z803,(R u101 Z1896 101),Z2773,Z3881⟩⟩,⟨⟨⟨Z186,Z3988,Z186,Z186⟩,(R Z1123 u88 88),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u90 Z472 90),(R Z4077 u126 126),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1502,Z2392,Z3574⟩,⟨⟨Z685,(R Z4153 u114 114),Z685,Z685⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123),Z3769⟩,⟨Z880,(R u101 Z1935 101),Z2830,Z3909⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4007,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1175 71),(R u60 Z2239 60),Z3323⟩,⟨⟨(R Z545 u91 91),Z4096,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u90 Z1537 90),Z2435,Z3644⟩,⟨(R u71 Z733 71),Z1788,(R u60 Z2661 60),Z3821⟩,⟨Z938,Z2022,Z2866,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1028,(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z343 7),(R Z4045 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2329,Z3425⟩,⟨⟨(R Z621 u5 5),(R Z4120 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1588,Z2486,Z3692⟩,⟨Z785,Z1868,Z2754,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3974 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1091,Z2170,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4064,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1461,Z2359,Z3500⟩,⟨⟨Z657,(R Z4139 u106 106),Z657,Z657⟩,Z1642,(R Z2567 u58 58),Z3739⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R (R Z2800 u114 114) u126 126),Z3885⟩⟩,⟨⟨⟨Z247,Z3992,Z247,Z247⟩,Z1129,Z2225,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u90 Z483 90),Z4083,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1510,Z2408,Z3589⟩,⟨⟨Z699,Z4158,Z699,Z699⟩,Z1726,(R (R Z2646 u113 113) u123 123),Z3778⟩,⟨(R u90 Z892 90),(R u101 Z1939 101),Z2836,Z3919⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4011 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1194,Z2254,Z3328⟩,⟨⟨(R u28 Z558 28),Z4102,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1553,(R Z2460 u64 64),Z3652⟩,⟨(R u71 Z742 71),Z1817,(R u60 Z2665 60),Z3825⟩,⟨Z947,Z2027,(R Z2884 u64 64),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 Z972 28),Z2034,Z2896⟩,⟨⟨(R u71 Z322 71),(R Z4034 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1203,Z2276,Z3351⟩,⟨⟨Z590,Z4107,Z590,Z590⟩,Z1563,Z2465,Z3663⟩,⟨(R u71 Z751 71),Z1829,Z2692,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3961,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1050,Z2119,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u71 Z365 71),Z4051,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1347 28),Z2336,Z3445⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,(R Z1604 u91 91),(R u57 Z2499 57),Z3708⟩,⟨Z795,(R u37 Z1880 37),Z2765,Z3874⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,Z1100,Z2201,Z3226⟩,⟨⟨Z447,Z4069,Z447,Z447⟩,Z1487,(R (R Z2381 u106 106) u126 126),Z3519⟩,⟨⟨Z671,(R Z4145 u126 126),Z671,Z671⟩,(R (R Z1657 u88 88) u92 92),(R Z2615 u59 59),Z3756⟩,⟨(R u65 Z843 65),(R u37 Z1910 37),Z2807,Z3899⟩⟩,⟨⟨⟨Z284,Z3998,Z284,Z284⟩,(R u7 Z1148 7),Z2230,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,(R Z1521 u26 26),Z2418,Z3613⟩,⟨⟨(R u7 Z713 7),(R Z4167 u126 126),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1734,Z2651,Z3786⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1973 7) 37),Z2850,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1017 u88 88) u92 92),Z2054,(R Z2907 u88 88)⟩,⟨⟨(R u71 Z331 71),(R Z4038 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3384⟩,⟨⟨(R Z597 u92 92),(R Z4112 u126 126),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1568,Z2473,Z3670⟩,⟨Z771,Z1844,(R u37 Z2716 37),Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1060,Z2132,(R u57 Z3111 57)⟩,⟨⟨Z387,(R Z4056 u106 106),Z387,Z387⟩,(R u60 (R u28 Z1401 28) 60),Z2343,Z3470⟩,⟨⟨(R Z647 u69 69),Z4131,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1609,Z2547,Z3715⟩,⟨Z800,(R u101 Z1891 101),Z2770,Z3878⟩⟩,⟨⟨⟨Z183,Z3985,Z183,Z183⟩,Z1109,(R Z2218 u105 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z461 u26 26),(R Z4073 u114 114),(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R Z1498 u89 89) u125 125),Z2386,Z3545⟩,⟨⟨Z679,Z4149,Z679,Z679⟩,(R u37 (R u1 Z1677 1) 37),Z2630,Z3760⟩,⟨Z868,(R u101 Z1932 101),Z2815,(R Z3905 u91 91)⟩⟩,⟨⟨⟨Z290,Z4003,Z290,Z290⟩,(R u71 Z1171 71),(R u60 Z2235 60),Z3319⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R u90 Z1531 90),Z2430,Z3633⟩,⟨(R u7 Z722 7),Z1765,(R u60 Z2658 60),Z3801⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z2860,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1022 u88 88) u92 92),Z2059,(R Z2911 u88 88)⟩,⟨⟨(R u7 Z338 7),(R Z4042 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u122 (R u90 Z1332 90) 122),(R u101 Z2311 101),Z3390⟩,⟨⟨Z605,Z4116,Z605,Z605⟩,Z1581,Z2483,Z3689⟩,⟨Z776,Z1865,(R u101 Z2742 101),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3971 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1075 u69 69),(R Z2141 u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z405 1),Z4060,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u60 (R u28 Z1413 28) 60),Z2347,Z3488⟩,⟨⟨Z653,(R Z4135 u106 106),Z653,Z653⟩,(R u28 Z1618 28),(R Z2563 u58 58),Z3721⟩,⟨Z804,(R u101 Z1898 101),Z2776,Z3882⟩⟩,⟨⟨⟨Z187,Z3989,Z187,Z187⟩,(R Z1124 u88 88),(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z477,Z4078,Z477,Z477⟩,Z1504,Z2394,Z3575⟩,⟨⟨Z689,(R Z4154 u114 114),Z689,Z689⟩,Z1712,(R Z2643 u113 113),Z3774⟩,⟨Z883,(R u101 Z1936 101),Z2832,Z3910⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4008 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1177 u88 88),(R u60 Z2240 60),Z3324⟩,⟨⟨Z546,(R Z4099 u126 126),Z546,Z546⟩,(R u90 Z1538 90),(R Z2456 u64 64),Z3645⟩,⟨(R u71 Z736 71),Z1799,(R u60 Z2662 60),Z3822⟩,⟨Z940,Z2023,Z2871,(R Z3935 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3956,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1030,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z344 7),(R Z4046 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1342 28),Z2330,Z3427⟩,⟨⟨(R Z625 u5 5),(R Z4121 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1589,Z2487,Z3696⟩,⟨Z787,Z1869,Z2758,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1094,(R Z2191 u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4065,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1469,Z2370,Z3501⟩,⟨⟨Z663,Z4140,Z663,Z663⟩,(R (R Z1653 u88 88) u92 92),Z2594,Z3752⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),(R (R Z2801 u114 114) u126 126),Z3895⟩⟩,⟨⟨⟨Z261,(R Z3993 u114 114),Z261,Z261⟩,(R u7 Z1132 7),(R u60 Z2226 60),Z3298⟩,⟨⟨(R Z488 u106 106),Z4084,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1514,Z2409,Z3593⟩,⟨⟨Z701,(R Z4160 u126 126),Z701,Z701⟩,Z1728,Z2647,Z3780⟩,⟨(R u90 Z895 90),(R u101 Z1940 101),Z2837,Z3920⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4012,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1195,Z2256,Z3331⟩,⟨⟨Z568,Z4103,Z568,Z568⟩,Z1554,(R Z2461 u64 64),Z3653⟩,⟨(R u71 Z745 71),Z1818,(R u60 Z2667 60),Z3826⟩,⟨Z950,Z2029,(R Z2885 u64 64),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
