import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2267079 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (lf 8265006124671624773776) (lf 1564735) (lf 1144037465621479582)) (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (lf 89464347790445215167578120) (lf 9445602264933595480224) (lf 16175145191)) (node (node (lf 10256777031044749778962) (lf 3539315) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11745452199) (lf 15906513101) (lf 62129454063665)) (node (node (lf 121508719730837) (lf 131954281152576) (lf 121508719730837) (lf 121508719730837)) (lf 65425170161687) (lf 6510288983) (lf 140203773386943))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (lf 3020234789) (lf 69823216672799) (lf 141302345375905)) (node (node (lf 11879456909) (lf 3408215) (lf 11879456909) (lf 11879456909)) (lf 8560118009301034107016) (lf 56630687899719) (lf 7449960491)) (node (node (lf 48930482233353) (lf 100065759117336) (lf 48930482233353) (lf 48930482233353)) (lf 35737416605713) (lf 12396644407632368042000) (lf 9445818464107209818288)) (node (node (lf 6375596055) (lf 1835104) (lf 6375596055) (lf 6375596055)) (lf 3825655849) (lf 15101272265) (lf 1157564758318907584))) (node (node (node (lf 9740061028098951421956) (lf 3408183) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56627600613411) (lf 140200551866543) (lf 1603340847951921188)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (lf 90671650296583557193433100) (lf 99135754527527676485877768) (lf 131957302050988)) (node (node (lf 101715631349897) (lf 1277980) (lf 101715631349897) (lf 101715631349897)) (lf 97318390276241) (lf 712787) (lf 8523800631)) (node (lf 35736342749209) (lf 12953526441) (lf 53332555816989) (lf 3383707))) (node (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (lf 127005875298467) (lf 11806208975238779568176) (lf 130857454854342)) (node (node (lf 237589) (lf 3162479) (lf 237589) (lf 237589)) (lf 8707655931444491223180) (lf 876621) (lf 140203907735783)) (node (node (lf 102815008792731) (lf 131952938975276) (lf 102815008792731) (lf 102815008792731)) (lf 3959873587) (lf 1761367) (lf 8523833435)) (node (lf 88521357631641) (lf 4362575931) (lf 69825498701855) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3359011) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 69823350956091) (lf 53332690051105)) (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (lf 101716168335525) (lf 5167980613) (lf 15638257833)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 8117414157133615939724) (lf 123158724870216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93696104703966975552176150) (lf 53332287348761) (lf 1153061708313116862))) (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (lf 335909) (lf 106115691405495) (lf 9445746397716005126304)) (node (node (lf 14026940553) (lf 3539287) (lf 14026940553) (lf 14026940553)) (lf 58826892337187) (lf 127008023060679) (lf 130857723322538)) (node (node (lf 84628054252196339615170568) (lf 123155503644696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 62126769446953) (lf 132505178579145) (lf 974947)) (node (node (lf 12819112095) (lf 139653412798566) (lf 12819112095) (lf 12819112095)) (lf 31339772715033) (lf 1008925627905540248) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (lf 30239724199971) (lf 7084410014100092207262) (lf 1892455)) (node (node (lf 1677893651) (lf 3424613) (lf 1677893651) (lf 1677893651)) (lf 97318390292645) (lf 128107132035271) (lf 62129856929895)) (node (node (lf 7969714099905612644488) (lf 109962437656616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030833297) (lf 5839151123) (lf 13798732086115580952630)) (node (lf 35736342732825) (lf 1531963) (lf 53332555702301) (lf 3293449))) (node (node (node (lf 42334217674757) (lf 3522881) (lf 42334217674757) (lf 42334217674757)) (lf 1035927981531652258) (lf 106115691421873) (lf 130857387475110)) (node (node (lf 83572884127876) (lf 3342703) (lf 83572884127876) (lf 83572884127876)) (lf 1433647) (lf 1925339) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 109963377180726) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094058533) (lf 103367511405016791359471638) (lf 69827243663455)) (node (lf 123705863954585) (lf 33539064438813) (lf 12913288357932669026334) (lf 3326231)))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (lf 11476967587) (lf 69823350956079) (lf 12986944728738600517712)) (node (node (lf 2214731785) (lf 3342673) (lf 2214731785) (lf 2214731785)) (lf 128104984289447) (lf 630853) (lf 132506789159081)) (node (node (lf 118209782145171) (lf 3359103) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 1712209) (lf 132507192074417)) (node (node (lf 2214846491) (lf 139651399532616) (lf 2214846491) (lf 2214846491)) (lf 105015642742935) (lf 5973286937) (lf 17249067201))) (node (node (node (lf 7231862348606289805445) (lf 3326257) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 303109) (lf 106115691372719) (lf 876643)) (node (node (lf 7674638256168252833928) (lf 3211615) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736874783114616866) (lf 1646665) (lf 7315742765)) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (lf 91882494649641645491191824) (lf 132505178579089) (lf 1007699)) (node (lf 14966579355) (lf 35737953443865) (lf 8255168603) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 3522875) (lf 110512261111941) (lf 110512261111941)) (lf 10847144907794660253730) (lf 9371810785588483047582) (lf 108203214782563847118798918)) (node (node (lf 15944596496389) (lf 3359079) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125925) (lf 128106595147913) (lf 69826572574767)) (node (node (lf 7969822190145161560200) (lf 131952670539816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132504104607889) (lf 6241853509) (lf 1908953)) (node (lf 53330676293661) (lf 105015911211163) (lf 123709890863261) (lf 3244301))) (node (node (node (lf 95117487743109) (lf 3342663) (lf 95117487743109) (lf 95117487743109)) (lf 57727649128487) (lf 141300197744801) (lf 7047274537)) (node (node (lf 47830433718291) (lf 3457393) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 6241787981) (lf 1144045712696983726)) (node (node (lf 51129505521677) (lf 1490998) (lf 51129505521677) (lf 51129505521677)) (lf 1387141674337452068) (lf 119311441649815) (lf 14093884496544902529086)) (node (lf 123705863938201) (lf 11658630518499585654812) (lf 140202833862871) (lf 3473689)))) (node (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (lf 2751766563) (lf 69823216705591) (lf 12986944727638820388896)) (node (node (lf 5436088337) (lf 3473749) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034123428) (lf 13691846853) (lf 7449976939)) (node (node (lf 963870386419851410) (lf 3473791) (lf 963870386419851410) (lf 963870386419851410)) (lf 62126769446959) (lf 62128917192777) (lf 141303419117745)) (node (node (lf 2080595991) (lf 1753174) (lf 2080595991) (lf 2080595991)) (lf 855785096552431766) (lf 123709622509721) (lf 17248952545))) (node (node (node (lf 22541666230281) (lf 3473717) (lf 22541666230281) (lf 22541666230281)) (lf 94569074278532) (lf 140200686117023) (lf 7047241797)) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 129205167038635) (lf 57729796874309) (lf 7315497005)) (node (node (lf 119307817394327) (lf 117658213859356) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 132506252353681) (lf 679987)) (node (lf 1318945) (lf 101717107875993) (lf 14967070875) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 3277119) (lf 110512261243017) (lf 110512261243017)) (lf 127004935774371) (lf 35738356260897) (lf 108203214782563297027211302)) (node (node (lf 1677893637) (lf 3506535) (lf 1677893637) (lf 1677893637)) (lf 130304812884133) (lf 8560262138234951729288) (lf 13503521126143666995246)) (node (node (lf 50029859659795) (lf 109962706092076) (lf 50029859659795) (lf 50029859659795)) (lf 450611) (lf 1531274456747098132) (lf 17248886969)) (node (lf 53330676293649) (lf 855787295844155546) (lf 53332690034775) (lf 3260687))) (node (node (node (lf 95118293049477) (lf 3457353) (lf 95118293049477) (lf 95118293049477)) (lf 31339370061833) (lf 141300197630113) (lf 7584161865)) (node (node (lf 30238650327059) (lf 3359091) (lf 30238650327059) (lf 30238650327059)) (lf 7449600047) (lf 7315628109) (lf 62129856913489)) (node (node (lf 88521223397525) (lf 109964048269376) (lf 88521223397525) (lf 88521223397525)) (lf 1387141674337337364) (lf 118761685827734) (lf 115457101795695841518534718)) (node (lf 106113677861009) (lf 106115557073053) (lf 122610245099679) (lf 3244315))))) (node (node (node (node (node (lf 286739) (lf 3440927) (lf 286739) (lf 286739)) (lf 1335331) (lf 35738356244535) (lf 1144036915530088606)) (node (node (lf 148437157003280) (lf 3244363) (lf 148437157003280) (lf 148437157003280)) (lf 89464347826474012186542088) (lf 9445602264933327044768) (lf 132506789404873)) (node (node (lf 10256777044239291965458) (lf 3228023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226795) (lf 14027432077) (lf 13577312605488510992464)) (node (node (lf 6936696433977169445004) (lf 1572928) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 93694038668630720082395158) (lf 5973401673) (lf 140754603065566))) (node (node (node (lf 11074084997) (lf 3375405) (lf 11074084997) (lf 11074084997)) (lf 24741763391493) (lf 96111964126363120197550110) (lf 9445746397716005191888)) (node (node (lf 14026940557) (lf 3424599) (lf 14026940557) (lf 14026940557)) (lf 1400875) (lf 179226167279687) (lf 109412288176133265261609002)) (node (node (lf 84626873552489231146975240) (lf 105563317338136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 62126769446957) (lf 12396716465226405969936) (lf 9445818464106941382832)) (node (node (lf 6375858207) (lf 139653010145376) (lf 6375858207) (lf 6375858207)) (lf 3825655833) (lf 123709622395033) (lf 3187075))) (node (node (node (lf 9740205143287027277828) (lf 3424567) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 30239724216359) (lf 140200551866527) (lf 1603338648525766692)) (node (node (lf 84672462880915) (lf 3539297) (lf 84672462880915) (lf 84672462880915)) (lf 90673421238059478307651620) (lf 99135754527527676485861384) (lf 130307833036972)) (node (node (lf 119307817394313) (lf 139648446742556) (lf 119307817394313) (lf 119307817394313)) (lf 132503030833321) (lf 745555) (lf 7986798679)) (node (lf 53328528793625) (lf 12953526425) (lf 6241869853) (lf 3178761))) (node (node (node (lf 24740957921293) (lf 3440961) (lf 24740957921293) (lf 24740957921293)) (lf 127005875364007) (lf 11806208975238779568160) (lf 130857454854310)) (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (lf 8707709976289488486540) (lf 181426532859980) (lf 132507192058031)) (node (node (lf 102814874558611) (lf 1409068) (lf 102814874558611) (lf 102814874558611)) (lf 3691405331) (lf 52232641372183) (lf 8523833403)) (node (lf 106113677910173) (lf 35738222026797) (lf 69825364451415) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3457315) (lf 1335443) (lf 1335443)) (lf 6644129827) (lf 35738356211759) (lf 53332689952801)) (node (node (lf 11678236816) (lf 3539277) (lf 11678236816) (lf 11678236816)) (lf 92919941079177) (lf 5167980613) (lf 128108608430249)) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 8117414155484147122316) (lf 126457259802696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105015777091751) (lf 48934106505241) (lf 140203706269886))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (lf 2751766533) (lf 106115691405487) (lf 9445746397715736690848)) (node (node (lf 11879587985) (lf 3178845) (lf 11879587985) (lf 11879587985)) (lf 58827831877675) (lf 14362935495) (lf 1941613)) (node (node (lf 84628054252200188107210760) (lf 126454038577176) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 62125695639569) (lf 114912724066449) (lf 974931)) (node (node (lf 14966595743) (lf 1966192) (lf 14966595743) (lf 14966595743)) (lf 4362543145) (lf 1794139) (lf 3260675))) (node (node (node (lf 110510650499205) (lf 3359035) (lf 110510650499205) (lf 110510650499205)) (lf 56628540137507) (lf 9371810785588751548590) (lf 61029808365639)) (node (node (lf 1946329107) (lf 3457381) (lf 1946329107) (lf 1946329107)) (lf 103915728511147) (lf 114912455614601) (lf 69826572574827)) (node (node (lf 7969822190145161576596) (lf 117659019165736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751733905) (lf 6241804357) (lf 2105577)) (node (lf 53328528777241) (lf 94905178124558541550665770) (lf 6241755165) (lf 3326217))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 42334217805837) (lf 42334217805837)) (lf 1384489) (lf 141300197744829) (lf 1908841)) (node (node (lf 85771907383428) (lf 3375473) (lf 85771907383428) (lf 85771907383428)) (lf 3288719403) (lf 15705260236) (lf 1080995317913796782)) (node (node (lf 981886983952629915) (lf 117659958689846) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094107669) (lf 103367511432038389123694614) (lf 69827243663423)) (node (lf 123708011454623) (lf 4362575917) (lf 12913288357382577635358) (lf 3375385)))) (node (node (node (node (lf 1409359877) (lf 3375401) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 69823350956063) (lf 106389051217826615441096736)) (node (node (lf 3288473609) (lf 3375445) (lf 3288473609) (lf 3288473609)) (lf 101716168335497) (lf 5167947781) (lf 15638012073)) (node (node (lf 118209782210711) (lf 3383707) (lf 118209782210711) (lf 118209782210711)) (lf 62125695688749) (lf 53331750395977) (lf 141303419363505)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (lf 104465954168998) (lf 53332287234073) (lf 141304358904033))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (lf 95119098552483) (lf 106115691372703) (lf 811043)) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (lf 10994736881380318601250) (lf 44535120453701) (lf 7584194637)) (node (node (lf 119307280507029) (lf 100066027552796) (lf 119307280507029) (lf 119307280507029)) (lf 97318524526761) (lf 132506252353737) (lf 1007667)) (node (lf 12819095703) (lf 106115288719529) (lf 6376087579) (lf 3326211))) (node (node (node (lf 92919001391241) (lf 3195197) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912193109418018) (lf 9371806279240076607646) (lf 108203214782563847118798886)) (node (node (lf 1946361877) (lf 3408231) (lf 1946361877) (lf 1946361877)) (lf 130303739125901) (lf 8560262142083443769540) (lf 69826438324327)) (node (node (lf 32437673631771) (lf 1376296) (lf 32437673631771) (lf 32437673631771)) (lf 7084346957107568115856) (lf 5973254165) (lf 1908921)) (node (lf 35736342700049) (lf 855787295844155546) (lf 123160135155916) (lf 3162383))) (node (node (node (lf 95118293082253) (lf 3375433) (lf 95118293082253) (lf 95118293082253)) (lf 57728185999399) (lf 106115557171377) (lf 62129454243913)) (node (node (lf 30238650343447) (lf 3482023) (lf 30238650343447) (lf 30238650343447)) (lf 4228243499) (lf 7315529805) (lf 1974385)) (node (node (lf 85837127663781805736280084) (lf 139650191573046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1387141674337452052) (lf 122609976533143) (lf 14093884496544902398014)) (node (lf 106113677893777) (lf 106115557187757) (lf 123710025162911) (lf 3490073)))) (node (node (node (node (lf 4630618117) (lf 3522857) (lf 4630618117) (lf 4630618117)) (lf 2751766563) (lf 69823216705583) (lf 123710025179297)) (node (node (lf 5436219409) (lf 3490133) (lf 5436219409) (lf 5436219409)) (lf 8560081976655523119240) (lf 13423386756) (lf 7315742763)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 53331750363153) (lf 9445818464107210014928)) (node (node (lf 4228112411) (lf 139652339056726) (lf 4228112411) (lf 4228112411)) (lf 104465886920854) (lf 14564384969) (lf 17248952513))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 40133852274697) (lf 40133852274697)) (lf 94569275629700) (lf 105015911309487) (lf 7046996005)) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1053937981860438178) (lf 57729796874249) (lf 132507057873069)) (node (node (lf 101715094462601) (lf 123155772080156) (lf 101715094462601) (lf 101715094462601)) (lf 132503030849705) (lf 1008921229187940496) (lf 13651140118577370775602)) (node (lf 18144022470681) (lf 12416639145) (lf 122060556427418) (lf 3482023))) (node (node (node (lf 756688309946753156) (lf 3309887) (lf 756688309946753156) (lf 756688309946753156)) (lf 100617059377319) (lf 35738356162593) (lf 131407277777095)) (node (node (lf 204821) (lf 3539303) (lf 204821) (lf 204821)) (lf 130303739076749) (lf 8560262142083443769480) (lf 13503584176538450182190)) (node (node (lf 10404368998033204142098) (lf 117659287601196) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 483379) (lf 1531272257321074708) (lf 15638143161)) (node (lf 87045020344130017658339344) (lf 103366643761306) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 112711552966797) (lf 3490121) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128457) (lf 7121298999747529801888) (lf 7584161833)) (node (node (lf 47832446984211) (lf 3391859) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 100344827939109294114897932) (lf 62129856913457)) (node (node (lf 121506840682651) (lf 117660629778496) (lf 121506840682651) (lf 121506840682651)) (lf 1499191) (lf 999917878962077846) (lf 141304358887647)) (node (lf 123705863905425) (lf 105565801365676) (lf 140202699612319) (lf 3277083))))) (node (node (node (node (node (lf 141839281831940) (lf 3522847) (lf 141839281831940) (lf 141839281831940)) (lf 2617548835) (lf 35738356244527) (lf 1843297)) (node (node (lf 1302673) (lf 3260747) (lf 1302673) (lf 1302673)) (lf 89464347826477860678582280) (lf 9445602263833815416992) (lf 132506789404841)) (node (node (lf 100615582834835) (lf 3252619) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 14832738501) (lf 13577312605488510992432)) (node (node (lf 8117288054694580748428) (lf 139650862661696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 93696104730989123407855654) (lf 5973401625) (lf 140754603065534))) (node (node (node (lf 13221568645) (lf 3440941) (lf 13221568645) (lf 13221568645)) (lf 3020234789) (lf 96114251527134608856825886) (lf 8302034753247350751392)) (node (node (lf 10805715081) (lf 3473751) (lf 10805715081) (lf 10805715081)) (lf 32438747504683) (lf 179227241021511) (lf 16040960235)) (node (node (lf 84628054144109948558278664) (lf 109961363914776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 62125695672337) (lf 12396716473473078755344) (lf 9445818463007429755056)) (node (node (lf 86441664369572614550798358) (lf 131956831289446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35737953558569) (lf 15101272217) (lf 3195139))) (node (node (node (lf 9740205152083120300036) (lf 3473719) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628003282983) (lf 140200551833775) (lf 1603340847549022244)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651596) (lf 119310502125765) (lf 131957301805228)) (node (node (lf 119309428072601) (lf 100066832859176) (lf 119309428072601) (lf 119309428072601)) (lf 106114751766673) (lf 679955) (lf 7986798647)) (node (lf 53330676293663) (lf 12416524441) (lf 6510321741) (lf 3211529))) (node (node (node (lf 24740957888517) (lf 3473729) (lf 24740957888517) (lf 24740957888517)) (lf 819750800968704162) (lf 11806208975238511067168) (lf 127558852591782)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (lf 8707709974640019669132) (lf 1794253) (lf 140203907735727)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 3959840803) (lf 103367511432038939215151174) (lf 13946306040904549089338)) (node (lf 123705863954589) (lf 4094124077) (lf 69825364418591) (lf 3277079)))) (node (node (node (node (lf 10872832132) (lf 3211559) (lf 10872832132) (lf 10872832132)) (lf 87650737709102135901454371) (lf 35738356211743) (lf 53332555735073)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (lf 101716705222823) (lf 598085) (lf 16175145161)) (node (node (lf 118209782161559) (lf 3277179) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 8117414157133615890572) (lf 131954818023496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 105015777091735) (lf 6510288969) (lf 17249067249))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (lf 3020201989) (lf 106115691405471) (lf 9445746396616225063072)) (node (node (lf 14027071633) (lf 3195229) (lf 14027071633) (lf 14027071633)) (lf 58827831861283) (lf 15436677319) (lf 7584194667)) (node (node (lf 84628054252200188107194376) (lf 131951596797976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 62126769446929) (lf 132506252353741) (lf 974899)) (node (node (lf 10671579287) (lf 139654083887216) (lf 10671579287) (lf 10671579287)) (lf 4362543129) (lf 6376104027) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 3391803) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 9371810785588751548574) (lf 65428391780391)) (node (node (lf 1946329107) (lf 3506533) (lf 1946329107) (lf 1946329107)) (lf 130304007577771) (lf 128107668906183) (lf 69826572574823)) (node (node (lf 7969822186296669536392) (lf 123156577386536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607913) (lf 6241804309) (lf 2105561)) (node (lf 35736342732817) (lf 94905178124558541550665754) (lf 12839366271999406604316) (lf 3178765))) (node (node (node (lf 9887797112474236461060) (lf 3211591) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 22542605918217) (lf 141300197744825) (lf 7584161895)) (node (node (lf 1237015) (lf 3408241) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 1679437) (lf 1144046262788374702)) (node (node (lf 981886983952621714) (lf 126456051843126) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825508373) (lf 122610110881991) (lf 69826975096895)) (node (lf 88521223381137) (lf 4362575901) (lf 123710025195735) (lf 3408153)))) (node (node (node (node (lf 2483101701) (lf 3408169) (lf 2483101701) (lf 2483101701)) (lf 93469629776035) (lf 34638576148527) (lf 12986944728738600517664)) (node (node (lf 5435957257) (lf 3391829) (lf 5435957257) (lf 5435957257)) (lf 128104447402121) (lf 565253) (lf 1080992019110232232)) (node (node (lf 819742003801809042) (lf 3408255) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416622121) (lf 62128917192781) (lf 141303419314353)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (lf 104465954168982) (lf 123709622509769) (lf 141304358904001))) (node (node (node (lf 22541666164741) (lf 3391797) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 140200686117047) (lf 7181492323)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 102816082665643) (lf 40136939708425) (lf 7584194605)) (node (node (lf 88520954929289) (lf 105563585773596) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 123709085524113) (lf 811091)) (node (lf 14966579351) (lf 106115288719513) (lf 14967087323) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3326269) (lf 110511187435657) (lf 110511187435657)) (lf 96218610196643) (lf 1581121) (lf 108203214755541699262988326)) (node (node (lf 1946361877) (lf 3424615) (lf 1946361877) (lf 1946361877)) (lf 130304007577765) (lf 7969930299079227113608) (lf 69826438324271)) (node (node (lf 32437539397651) (lf 139649252048936) (lf 32437539397651) (lf 32437539397651)) (lf 8855234388183685070992) (lf 6241689621) (lf 1777849)) (node (lf 53328528744465) (lf 104466222637226) (lf 121510666272924) (lf 3211535))) (node (node (node (lf 112710479126669) (lf 3408201) (lf 112710479126669) (lf 112710479126669)) (lf 57727112241161) (lf 141300197728433) (lf 62129454243881)) (node (node (lf 47830836387863) (lf 3506545) (lf 47830836387863) (lf 47830836387863)) (lf 4228243495) (lf 6241755205) (lf 62129856946257)) (node (node (lf 85837127663780156267462668) (lf 123157785346106) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1387139474911428628) (lf 122060287959238) (lf 14093884496544365527102)) (node (lf 123705863938193) (lf 106115557187741) (lf 140202833862815) (lf 3522841)))) (node (node (node (node (lf 2483200005) (lf 3195179) (lf 2483200005) (lf 2483200005)) (lf 3020202019) (lf 69823216705567) (lf 141302345490641)) (node (node (lf 9731940489) (lf 3539285) (lf 9731940489) (lf 9731940489)) (lf 8560118005452542083208) (lf 13691822212) (lf 7449960547)) (node (node (lf 18143619768329) (lf 3539327) (lf 18143619768329) (lf 18143619768329)) (lf 26941055115281) (lf 62127843385361) (lf 9445818464107210014896)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 1515577) (lf 119311441666201) (lf 17248821441))) (node (node (node (lf 40134926016521) (lf 3522869) (lf 40134926016521) (lf 40134926016521)) (lf 1368103) (lf 105015911309471) (lf 7315431461)) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 1053944579064422562) (lf 99135754527527676485877828) (lf 132507057627309)) (node (node (lf 119307280507017) (lf 126454307012636) (lf 119307280507017) (lf 119307280507017)) (lf 132504104607919) (lf 1080978823225868432) (lf 8523800679)) (node (lf 35736342749213) (lf 12416639129) (lf 1810525) (lf 3514795))) (node (node (node (lf 900803498022609028) (lf 3350935) (lf 900803498022609028) (lf 900803498022609028)) (lf 127005338443943) (lf 35738221944865) (lf 131407277777063)) (node (node (lf 1946329093) (lf 3359083) (lf 1946329093) (lf 1946329093)) (lf 6936768500368374268044) (lf 8560262142083443753096) (lf 132507192090855)) (node (node (lf 10404369013426501156891) (lf 123156845821996) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 417827) (lf 1531274456344330260) (lf 140753059381432)) (node (lf 87046200935750735069642768) (lf 104466155389082) (lf 69825498701911) (lf 3326223))) (node (node (node (lf 253969) (lf 3539273) (lf 253969) (lf 253969)) (lf 89462576903014139050622984) (lf 9445602264933595545776) (lf 7047028777)) (node (node (lf 47832447049751) (lf 3424627) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 14027432133) (lf 62129856716849)) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (lf 34638307581975) (lf 122060220711062) (lf 141304358887615)) (node (lf 123708011454617) (lf 103916332482716) (lf 140202699579551) (lf 3326235))))) (node (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 35738356244511) (lf 53332690051153)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 89464347826477860678565896) (lf 1613893) (lf 15638257865)) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 15906480325) (lf 111225344864161882050265136)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 93696104730989123407855638) (lf 53332287348809) (lf 140754602934462))) (node (node (node (lf 10000375941) (lf 3457325) (lf 10000375941) (lf 10000375941)) (lf 2751766533) (lf 96114251522628260181950494) (lf 9445746397716005191840)) (node (node (lf 11879456905) (lf 3490135) (lf 11879456905) (lf 11879456905)) (lf 32438613270563) (lf 179227241136199) (lf 16040943787)) (node (node (lf 84628054252200188107210772) (lf 117657945423896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737416572945) (lf 123709085556937) (lf 1007735)) (node (node (lf 10805829783) (lf 1884262) (lf 10805829783) (lf 10805829783)) (lf 35737953558553) (lf 14564270233) (lf 3227907))) (node (node (node (lf 84122371432581) (lf 3506487) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 140200551833759) (lf 1603340847951675428)) (node (node (lf 1677893651) (lf 3391845) (lf 1677893651) (lf 1677893651)) (lf 90673421238059478307602444) (lf 119311039013063) (lf 1957999)) (node (node (lf 6789122479188201341064) (lf 105564391079976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607917) (lf 6107619411) (lf 7986667575)) (node (lf 18143888220177) (lf 864792845495894168) (lf 6510321693) (lf 3227913))) (node (node (node (lf 42333143932933) (lf 3506497) (lf 42333143932933) (lf 42333143932933)) (lf 1035923583082487970) (lf 11806208974138999439392) (lf 1071984270166769830)) (node (node (lf 86321931657349) (lf 3309935) (lf 86321931657349) (lf 86321931657349)) (lf 8707709976289488437388) (lf 1925325) (lf 140203773485287)) (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (lf 3959840787) (lf 103367511432038939215151126) (lf 2089087)) (node (lf 106113677910169) (lf 4094124061) (lf 12913153249393756520478) (lf 3293463)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 69823350956087) (lf 53332287299617)) (node (node (lf 1140957193) (lf 3244369) (lf 1140957193) (lf 1140957193)) (lf 97318121824393) (lf 4899512325) (lf 16175145129)) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 8707854109071898083468) (lf 141303419363565)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (lf 101717107859607) (lf 6510288921) (lf 17249067233))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (lf 368677) (lf 140200686117051) (lf 843875)) (node (node (lf 14027202705) (lf 3277149) (lf 14027202705) (lf 14027202705)) (lf 10994520702001000833058) (lf 15436792007) (lf 62129722712109)) (node (node (lf 84122774184073) (lf 1245208) (lf 84122774184073) (lf 84122774184073)) (lf 91882494582086001678942224) (lf 123709085556881) (lf 1007715)) (node (node (lf 12819095707) (lf 2080894) (lf 12819095707) (lf 12819095707)) (lf 3825541145) (lf 6241869907) (lf 3293443))) (node (node (node (lf 110511187370117) (lf 3440955) (lf 110511187370117) (lf 110511187370117)) (lf 10846928735012546469922) (lf 9371810785588751483038) (lf 61029808136231)) (node (node (lf 172051) (lf 3539301) (lf 172051) (lf 172051)) (lf 103915460059301) (lf 119310502125705) (lf 62129856897071)) (node (node (lf 7969822190145161576584) (lf 126455112319016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030800529) (lf 5570600981) (lf 2105529)) (node (lf 53328528777233) (lf 94905178124557991190806554) (lf 123709890977949) (lf 3195149))) (node (node (node (lf 9887797121270329483268) (lf 3227975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786663433) (lf 141300197744817) (lf 7047274569)) (node (node (lf 30238247673875) (lf 3441009) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 5436448837) (lf 1144046262788341934)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 4093943829) (lf 122610110881943) (lf 14093884496544902529118)) (node (lf 106113677893785) (lf 4094009373) (lf 140202833862875) (lf 3424537)))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 34638576148511) (lf 12986944728738332016672)) (node (node (lf 3288604689) (lf 3424597) (lf 3288604689) (lf 3288604689)) (lf 6789194545579406164104) (lf 112713432342661) (lf 1925227)) (node (node (lf 963857191877664914) (lf 3441023) (lf 963857191877664914) (lf 963857191877664914)) (lf 62125695688745) (lf 53331750395921) (lf 132506789224625)) (node (node (lf 6375612447) (lf 131955757547606) (lf 6375612447) (lf 6375612447)) (lf 101167352037526) (lf 15101272279) (lf 141304358772929))) (node (node (node (lf 40133852209157) (lf 3424565) (lf 40133852209157) (lf 40133852209157)) (lf 94569275629730) (lf 140200686117039) (lf 6913024035)) (node (node (lf 3422724115) (lf 3342687) (lf 3422724115) (lf 3422724115)) (lf 102815948431523) (lf 44535120453641) (lf 62129722466349)) (node (node (lf 101715631349911) (lf 109961632350236) (lf 101715631349911) (lf 101715631349911)) (lf 132503030849709) (lf 132505178546321) (lf 811059)) (node (lf 14966841503) (lf 12953526455) (lf 14832853147) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 3244351) (lf 110512261177481) (lf 110512261177481)) (lf 100616656707747) (lf 35738356260913) (lf 108203214782563847118569510)) (node (node (lf 1677893637) (lf 3457383) (lf 1677893637) (lf 1677893637)) (lf 130304007577741) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (lf 8855301943827497287824) (lf 1531274456747098180) (lf 17248887001)) (node (lf 53330676293657) (lf 104466222637210) (lf 1826911) (lf 3244303))) (node (node (node (lf 112711552868493) (lf 3424585) (lf 112711552868493) (lf 112711552868493)) (lf 26940786647049) (lf 141300197695649) (lf 57731273269289)) (node (node (lf 47832447000599) (lf 3539313) (lf 47832447000599) (lf 47832447000599)) (lf 7449468967) (lf 5167947789) (lf 62129856946225)) (node (node (lf 85837127663781805736230924) (lf 1523770) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1387141673934684180) (lf 122060287959190) (lf 14093884494345342271550)) (node (lf 123708011454621) (lf 103916399599773) (lf 140202699612375) (lf 3195163)))) (node (node (node (node (lf 4630814725) (lf 3244331) (lf 4630814725) (lf 4630814725)) (lf 303139) (lf 69823216672815) (lf 123709622460577)) (node (node (lf 10805715085) (lf 3359063) (lf 10805715085) (lf 10805715085)) (lf 8560118009301034123400) (lf 1630279) (lf 8255299691)) (node (node (lf 48930482233367) (lf 92369177608216) (lf 48930482233367) (lf 48930482233367)) (lf 62125695672361) (lf 62128917192721) (lf 8892402629997261095088)) (node (node (lf 4228112407) (lf 131956428636256) (lf 4228112407) (lf 4228112407)) (lf 4362543159) (lf 14564384921) (lf 141303419248833))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (lf 30239321546787) (lf 140200551866551) (lf 1603340847951921220)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 99135754527523827993837576) (lf 131957302051020)) (node (node (lf 101715631349909) (lf 131951865233436) (lf 101715631349909) (lf 101715631349909)) (lf 106114751766697) (lf 1080987069898653840) (lf 8523800663)) (node (lf 53328528793629) (lf 106115288604825) (lf 6510321755) (lf 3547567))) (node (node (node (lf 900812294115631236) (lf 3375425) (lf 900812294115631236) (lf 900812294115631236)) (lf 127005875314855) (lf 96716463925156082222497824) (lf 128108608413863)) (node (node (lf 1946329093) (lf 3539307) (lf 1946329093) (lf 1946329093)) (lf 8707709976289488486564) (lf 745549) (lf 140203907735787)) (node (node (lf 87421711769747) (lf 126455380754476) (lf 87421711769747) (lf 87421711769747)) (lf 417811) (lf 1531274456746983444) (lf 8523833451)) (node (lf 87046201075363972919820304) (lf 1548349) (lf 53332690001951) (lf 3522835))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (lf 89464347826477860678582308) (lf 9445602264933595545760) (lf 62129453998121)) (node (node (lf 10256632915856673923090) (lf 3506547) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040468655) (lf 14832771277) (lf 62129722499121)) (node (node (lf 103914654638229) (lf 126456722931776) (lf 103914654638229) (lf 103914654638229)) (lf 65425170161703) (lf 1777753) (lf 141304358756543)) (node (lf 123708011454609) (lf 105565801250972) (lf 1008928926708973726) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p2267079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d761ad83e106e52d6e1ac838896b30e54149839a948f0e5c1ca8307148d2d5e0198217052d2d562a08583091a156c5a9c8cb0c7d2d462d38693169f016426c4b4d8c6a18dc4e24b4b8d1a16843ae4b4981e603bc4e94b4784522d161ac8374968708f41cb4b41875a0de258fc48d163d2cfe1ba8a438e72156240cca4310312cf611e82849677095c50c4b3981ee1d1c1c3442d885a0f4e0b083d2966f128432a4b35868a0cd404549bd937a020a57fc1cb0c311fd62c98afe8fdf241c3f747bf8f7e1fd23eac7d5010520fe4df88748f8320fc3e0885f08c52cce2508b318c5e1942597c9cf06ed1eee3dd8818965b020c44689090fa52cae12f8392902f241c40b4b2981aa2bfa593c4010729285e50b8618964b146430c4b2382220e5a441c88309c528ce5198b0893f304b440c88f30fe122564fc88949643231c40a4b1f8c5e18fa58ec10d0af12c6e30481269633123433c8646962f0eec1ca4b1580660a1a589c58f03ae049a0b6c0c102d92c460708b0f8b8e2c22586c6430e6a156a584c58d16112c2e2468a38961312342af4b07821a0e52582c1d708c52c0e200839295ff072c57f4b018b222bfe01f812c95fb043457dc3b907292be610b837495ef036c2ad4af5826a0a5a579c6910e492bc624b80270a1d221612b83928447088c14347ad89c61eb44424aef80f60b9a576c243082a0e120b6c1ad02d91fce46087f293ab27543f74aeb87ca0d6c4f549f383d227ca574c67f0a321302573c10d072d2b963a2824707092b8e043834508a6120a4f2c3f908fa121421c89e495c319c4123827e93ff1ccc39689fe95bf091c33b828295bb120c2fa8ac895b7036c1bc489f9226227a11dc42907ad08de11b800904752b660fc834b077e120a56bc083084e21663ec88e510b12b560d580ab01152b4e085857695a317b42ba4acf8212022a566c40f08c10cee19d808a9597097c3324ac986a20cf40454ac78a6e022a43fc0ab05fe022a3d1c7a310fe138a562c6cd0bba1c9a561c35b07c20dc2560c90b0f492afe28f870c957b12bc34584aa95771a94376830b060a0f524dcc741081e1b3433a89b89573024c0488464956f06c42dc8600956b15042b34ab3897e025425e477781b616441b987758e72156a393c7770e4e1dd2558c76307952abe39687330ee52ab60398a9e95571cbc3998aa98c862a9e4e78370954b0c2417f829e912f241c44b4201834e0802545c33f15152a8e1f6839f14b92a863a08419070d2a7e3ff808b153b058421e83d68fff0ad43ff4a9b860e0a7a54cc6cd0e052a5e254857c952b28f43864a939102138a3ffc43b07a91ef63de87fe87c70f8c4bb47b78f6e22542ad4a918882110c0454a8f907a0dda546c5f10f0d2a2e119829695130adc1ed4a8788a20f5a542c43d072929362158a4c950717743b94a8187ae0f6c52fc1a914bd29fe199808a94fb10fc1ca4a7b878a1a4c5314a7983de051a53bc2c1058e1a6c1594a75886e10e40454a73853e083c1504a7188520e52537c25b011529b63178a4e94d727dc2ad4a6986760a7a533c3eb12c5299620083d694c7169c3ae4a6193ee0dda52fc303011529762338a13945e0de241ac8350f6e284a52dc3430541296612f829c94af12a42bc462193b61952100c6210401295612b839694a720f41ba4a51886a1e12527c9cf0c852936216808a9197232c47988989497096c218839894930bf4523c1a90115291619c825b053d290e3dd883890031efc400482791e6209a520c339011528fe3868647147b23b4463c90f118d1f9e150829f041e08e23d8c7b10fcd28ee26d84d909fa127251cc5410ab528de2548664946b1f843fbc90b0fed28ce30c8a15942a2252518ca31067e0d0c4c04a3192ae0d344b04a2f937e218240ec90b103928b6299862c9193241c46449ff93fe1182515ca0d117128a61c48a2793b2204a512c1b102d1288e20c87729443049c50fc83f12261faa50ec08309c61f544858880943706d43c34a1987260e5c0d98116942f219c45fc8c1117d285648788ba942721842334a11941a23aa4ffc771122327fc48848d5920e2352424c7bf1091283e4628a0d92262442505c8d5120e245a504c1ad01820452503c5dd0c29281648b8843920e210a501c5671403245c451c907114527fe489885e907b1efc41e49fd825227ee41a89f9921e1fb24fbc89b107527d610b82a093e707ec0454837886a20da47cc8f90e7527c604180450fa624243e149ef82c20f5a4f6c07305cd1f7643887b581061ed43ee49eb84420dc24f4c0730161279e109826893cb07cc04549e383d607fc0454837877e10e41a6808b00a620da4e4c9c90ab12786114837093bf167c4c3489b8f7a226a4eec1fb0b4a18aa15ec0330161084617382e304220af24edc8c511a3244c46849d9922620fa4ebc0a90e492756483886293a7001404187a512161f523d4c0050f4f1ea43d349d18c82273e41c89cd91e6232a4e5c35906e521a63df8868939321844e3c90f1129271600284e30f4e241444149c389d2175241bc29f0542083c13447b98f7220da4e0c539069e1c8a4dfc90f106926f63e9890910550f461fb83d105c526ee0fa81e5011526e612383a50ca61cdc1c246cf849a1b3c32949b781fa177c20685670e720e1a4dac5150b9218624d9c5c10bb218524d8c32308c1) (ReplayFast.packedGroup 6 0x30e42c787410fd6224c45c8ba7136a185430c88430bb6245c3b886cb0bc2147c50e4c3f875204b40938039169105c62c2854101ee15640b8812680c70c7403182c6981b165c6064ba78b1e18141d481cb174d30f62a28558907f08a42468375107e130a61dc4a90d0e198261cc74104861b441c28c37940a1dc21d3c3a708aa0dec1ac892f12ee036c1f0840316ba20cc4df89d910c22ce4572846108c626644d3832903ae26ac4d086810f32165c5b14c3590c226fc4f54c3381b60dca618c6b516310b5e039807b0a761c8c16b871a985f202c3f84c2d8a2a2872615c5d7093e15ea002c00510420ac251ac15b146a0402614c4190e820d841d48aa1183e0e12613c59b131d309625484d4974f03540968127006a00e461285c7183e2e9c1c24c2593462ebc60fc243183d287e01f8a1e98472ce442e84010bae1e1a610c2a513a5307e11f8b48943f04a450f8aa0983b0c7c3864c1b8e1a205c4774c078fba129a1d3c3a5074e247a5f7c9d502590d56042835497a703b45ca4baf8e820e1254fc6e70cc12a4e0d680c1023127b61fb807305b9244e11e838901da0524149814a921f0fdc4f6490d8dce1aa2485c34114fd242621483f3076a11ec5d78b34920f0cfc1df847a920b14d4058490386b2237c1b98901937e210247fc2d305a200c247ec165175123ee1ae835f0f5123ce21f83d491e3012405843d387e60cd41a283d291cb18c447c48e18c6623e21e9ca4d07a6022a46fc359070d23761ac838491af1aec2754837886e20da460c79517a522d61fb8a9e90bb1d1c603470f86161c3a3d9c85d0f65215642e88549063217441847fd90ba1ff23f4c85d0fd11f2e42e87ca89c722d42714083916a020a002c8b500091f2645a87c88f5723943d54749920a1d22407c905101d1f8e48287e290df241443748ad92162a4a3d2c90b0f49229e48588ac90a7242c42947cf92161f3a3e9c9090fa521ae48488e0834b21ac0d240bb90d602ea40dc86b103520a64358828900b241c4024877920e21da401c90f10052136487884c91172304453487b918221ea3edc8f30fb5221e47988f090f323cc46b480b91e621e2351c9130d450836489820c8ecb24343b2474992061d2239dc8ff0e752026480873a900b23f439d480391f61cea351c8dd0d451f7e46f86a289f7222c27d44e3910e138a106c80904191f6e405820c834b20140d247d79006069205dc7df0175020e3ed80828fa71f4c04147af8fae020a002c7af00091eae3d580048f671ecc002470f8efa1a9438786ec8967161c259436b86d62fba5c6c3f7171929be1dc8a6e96ef1d0c5bb4ae3810a2b8a4dbc747136d2ca62c68b28955b0fdc5564c078b0a301a367c7450d9d2ea62148ba897271a445c94b958b36295a100c0ad04012a861b08aa0948b0ecc52246858d0a2e525a5c7991695279e18089e697370c145cd4c198a221c2a60bc5350115305621a87950905304e3668c118c5e194a607c4350f2e120a606c797181717c43134c0989521982603c54101ee159a5a7c4a9169d30163f287d98fb2020a560c00515821f82601c35f06ba089c3d448598ee21c1418b876f0e0a068c195842390b2108a3d2c7a500093006123828297ff03b42bc430d8d8e0c32428c86b10a1212e489884a949302ac5244bfd8e6e19025fdc111072923e648988f897f30d2419b808a93d3033c4e947f9856e0f523d3c05513d111360ad80050f4e1fe2225c44d0112112a440c4e30db2220448588e297ef0c2c0454bf582260e525f9c39304b6278a521ca4306e51436285850d05c52fc611a829697df03141b78b1502a12fb61fb8beb85720f525f4c6df0f092f9627f850b0e412f4e1fa8be517a517962f285e314392f9e2a7855697cb10bc1fa89ef15912f8e11e829e900f201c04144b38c2212cc2b241db8106076c403c7d31212201a5f0c087010a114a5efc4a90af52f76076803302911096212885990b2020a3ecc8e50fb12f6e363866697b3142c2e94bd786b22b924f4c53713d12f56039818297a710bc2404bd18d061b843914bcf895215d25e6c375103209fa2a7c7350a9e190a5e5c1070aed2f262a0855894df0e541c9810914dd2f1e5db8392978b096c1c94bc38e461c9428586a509d52f0601580ea885b0fd42164bbf8366022a5dec5b50ae92eee02c814e9773141427f84d2976f10cc218808a976b0d644f54bb38be215d23c4ca750bea1e225d8c34b14812ebe0848394975b1114223808a975704340a749c389ce270a5d4c3f507ad2e9e3958558974b15042b44ba389d2174a5d0c25d0dd2198a5cfc72d0e562db25cec0ed0bae15da5cdc6a705752e6611982b705b92e5e1198259056e08525cac25d0dc6198a5c9c34f1723015c14f4b8f8dc21a0c3314b8b80e62e2a5c6ca9f155a2e2e0f6818c97130bb41c24b8784be198c3be8392970b097c14f84cf0cc92e0e02c829e970303b42b447c7920a1f1a5bfc5a70d26016426e4b7d893e15925bdc3330682022c22189ee96f31b843304b778ce6128425e8565113e21ca525c3b314952dd64d4874512e52dce4cd874712e52dc62cb857696df23444094b6d86e627dc2ac4b6b8f421d72444c88909c52da64fd812296bf163c06d8b5e96cf08a433d828696cb04ac4ea846696c70f1c3ae4b618c5e19c45708b210c812d7e09689fb06e5)) (q (ReplayFast.packedGroup 6 0x148c30b42ad875e036c5ae883b11361fcc41c835b0afe166c2d08999134215040eb8ca7162631042ac8c83025a03d407885c5062a00d413782770faa1e944568633055a1f6a644c0db04523222643c3e10f1a1e644d78caf134110761ad80db075e0edc3cd8c87106620ec41c883d141a1fcc44d89cd045232244c7868d16961d744d0857f0b3631044cc841d135e10d460a83950f0e06d45644bff8016045a580c519146511b64b88977125e0ebc06d835b08da2c044c183e106522d746418833107620e44df81d70382074c44f889b0f762734443886108c2102420287b5112223a44d789a101b60ebc114867b16ce2e9c6528bcd023a04844c78b0d0b42124431385210bae17c438589990db6193455a4b0186b624bc06d83b7160226bc21a8483061e24bc1d782290cf62f3411e839296030edc6438839139a20ec44d8833141a036c580830f062e0cac241840118ae269c1148bff1912263c2d086870eb92c061db8c8710721eec1ad80db160226841db83af045219ec5d38bcd131e08f42d0862d0a6a2f1a643c35b075e30cc57583df18ff323c4b14b018b1e18141ad80db075e20cc41d8839107a28343f9889b0f7627346208b67045219ec5ff841d007e2c345e68999131e121c1228b01134d11b649780db075e25dc23689af0f221e3c4c189a10652075c641446d925e036c1d7897708da260c1f0832916ba1024643446d92ee24bc3ce846d062e0cac5ffc9a10b1e0d6c06d83af045219ec1ba8833107620e441e8a0d0fe6226c4e6841d194e2c346448ca51332124424a898f110622242cd8c7f0f6a269c0e184a917fe049a236c977125e1e744d0858f12e20d6c06d83af045232d41ba86b31076226c653846c883b329c3b185410e7e31642ee855910121dbc20e841b0b8a1a7450e4cb5845219ec1ba8bcd107620e444d89cd110e329c5868ca50c821c1424888830c5e18cc3688cb3901e094a658c6cd0e7a1dba657c1d7190132b60d68188995702fc0744ca98c2e1bf43934ca58d5a18c4320446d875e0dd441d87f3188220e44438833141a19ec5e68ca1047a22242368ca501da049a653c5430b7e1562236c39708da0e6a652c1c30f6a0bd43688ca38e16182c3934ca18d961ab43824c9f883a1dca64ec089010a0d5a64dca110e0932665178370992f190c46788cd107a226c1ba873915ed32560e1812685570b1c161806d05561e8c3e64c93913627346264c91876e323e242847f08662cd2646c571072d322e11e80ed073532262c88c4c99032d742048c80990f28bc2304c858a5a1c92641cb5d07c220d2640ca2f08c5317e62f857898ff18bc366873d18f531f642f8a0d0e4d31ee43788fb09460dd43288c7990f220e263bc22114b931d620884130f5d27e61d789f916cd31ce31786710c8131b629187a311192ca606a85c718da2ca2638c8c710e931be44c89cd0c8531b63f689c7161131ae3b18409079d31a6112864098cf0e4c1cb81b318cb02f408b4c63913e1faa630ca3d0e09317e08986010ae931762c780d50b8e156262dc30704cd31663b183ce98af1d8c1d34c558cc2199418486ec98a7033c07189c498a31dbc5008564947f0c7c35a8519147d312e2468642981b1ecc541c5bf0b8a2222488c7630812118448883a6936b1b2c45643cf8e7e2a0a1d3c73d0d9a1dc21c1c3a7130624bc4bb83a906c226d406d83cf135e0e0c4d08c0d133216142a08c4715d303dc3a38361075220cc41d89d9113e1fcc59c83890ad204a420b8415048e00fc01c883f8f5e21bc2524383925e036c4bb8361075220fc4d5822906ea0e0c50f8998870715842c780db06c20ea41ba8833107620e44ec88d10fe6226c3dd89cd18820e0c2008417082a1ebc4378ae909461e1437089a718931d14123867116352ba61d4803f02520df433e828287070ea457289a7070631344c7483f925e036c1b083a9107e105c20a8ae91332311c50fc0f70a82163c419883b113e1fcc44d8a1e95d308a42b0858f01b60ea41ba8833107620e446887f311361eec4e68c410f5e21bc574898f094619ec58684871602269c3a28247163718bc32a4b018b361a1c25484d90066199411e828295d3036c1d4837510721eec01f8adf15d120fe58d858f01b60ea459c8ae51332269c1c1883e95d3036c1d48375107620e43f9887b0f762ba21c1c6870952166c3328579047a03b41c14ae98752163c620803f0cfe2c041418ae90386090c6034b1b81b60ea46244a1f90ba2c6c2ac43cf81b60d841d487670e821d8c20c8a1f1342163c1e789ab18922b941c289a7047a1a04625891d0ee2313e3638662989b19f42468b0c98970d841d487bf107a31041ba82271851312642089bf188d287e20c87630e820d841d48a1f0c4e175c3b9891d107a311e1148374943f0ea42bf85970b4226644c780f7143d26d64c187910f3a1e6c4d089ab079f26bc1d489b510820f3c4df8aea936b036c2c7841906c20ea459c8ae5154226644d380ed172a20fe4c7803f0cfe146441f43cf81b60d841d484190ec630e42c787411082211c4ec8843137e21344e387f3136a245c1ba8c410ee61dc410c82270bc2176c3658c3f079e182461e4c458d0e198a3fdc90106e90f3e04187d910421fec158815b079d310e2ed85e11439310601c81d502592e9e01f867f050d26d62e381cb0752) (ReplayFast.packedGroup 6 0x159c63181269a6f072c0934d0d8942343269ac88b11b1342668487829a670f741ea83f502d134c62068d2f838a118a696c14f029a07b40754d2b93ee0dca5afc1d7075a2d7a694c88710c9349e1d68463145e331a692c30706121e1268fc48d0cfa2c24465864697df035c52e8467002a2fba2d7c3010b5d346e06b8177025a1fb44df89c706ea007c57b4d0b84620dd20bbc015002e05da64bcbb30ff200325d9c16307ad2e7659c8cff10b91dde3a0839f01c22eca2d7c21305750cee1a7833a82e7342c30b40d18cd603540688c97135605cc4a986930d12263c4d384ad0b2218bc24686f51332165c3bb89e3135e1cf45ce85d70be615e40768d1b1a3e260c69289c7118e156c2af8b0d0c7e16bc10f8231199d3496076873d0236234c3f689150ca608f46928971022a1b3c12580b30746049c0948091037600dc4e94d258726100421487791a471d8c4bb4d1f8b2203540e483ad07da049c37b87ec97e72fcc2414d1b873a0f041dd898312e22ece1f6840f12052e762cb857496ab0d64207838693c7165c5d947778d9a2ecc4d746f5891a18bc2c8874309422d5451c88931132234440586510dea12f237bc9bf138e1dda0b9cc971356034406a81730f3a260c1d881c9065208a41f68a5c8aa331e4329417381aa19ac0b989a70d0e263c2c8848d03370ebc1148b9d0e6e1cd40bbca6b06e905ce1358c971356034406a866b0c9218bc34a83af02e625c43a282470336194c1148177168e1bdc4e8419b875e236c41e8b4682ef08a41ac8bcc82e70ebc68d8491092a18bc06a89e3076e260c11481c906520fb456d883b10721ee43f987bd0f7627344318b6704fe3294320845f0072091435a806f0aa2170c093819f143901be0b98177033601bc3e787d493c70ebc06a822913c6260c0e4832907da2b6c41c87b90f76218c13f845f1a3b08f458149e38b4208a43178d1f106620e44688a0d139a190435a89631a3a25dc1ad8d23080210d42188bb7135e278c29a86cd0e7a1d8c3bc85d70c55348e1c9823d179a0c3c37b84830ca6278c39e83091a4329444d74d1d87e6347268fc37506f20d6c1ef83ef1a3d346e1d7862f01aa346c4c182290c86233c41e837506f20d641ad83df07de25c468fc97712c6347664887ff13c5346e317822907da346632189cf15b5345e2518d1590de220a64bc66b0d021a3c34689a712a6263c317848d0b2203541d78b9d8452325a068c0d1173a26ac3478b28973b03444d085c70396163c06a8b01131e1a4c594c3af12a51f763298651048a1f72068c9a10b8e072c2c780d501a2254c347869313562c044c740d193421d44594898f0d1a171c0e5858f01aa08a40688c5d19f21ce44cc8375107626ce3f988bf024e2e7430a40d19356072c335889d1132225c41e87bf139a22f409380d10c32185407689b30bae15dc4cc47dd8fba128a4d9c51504520dd465288fb1366220a689c8791089305e313862d0bea305a068c03501a204b2688c3b5176e33be1c9839504c62b3a358c6b119dd03d607a80f113a5343e112831f0d6a2d82686c7450cee343439b873515ca33fc2b24d0d8e8a091c1d2865511b62364424888b15ca1ce42b24a1194221c0a685c7ef1179342636386509a0f1cfc2ee876e9a0b0edc1ca4d038cca198418482649a0318fc39a85568ffb1e6429985a10c59056e1e680b907960f3434d815b0ffa2222605c78f0b2e302a67fc88b108d33f60888a569473161451c4cfb9016226267cc585179133de25486610cca317c18484e90dd9281620c836118b2281459c4cf5876e10d43c8847e99e70edc5db847e99e315142ad4cef8c6231a2676c193034218520c8c4070322118a1b3c3670a8a200a0c8c19107992bb61b08aec882f0d84079841699d71b7c3c14ce9910618cc3d44ce7862a10442304ce584c2198a671c8c7138e12541158b0c8257040c0954ce186c22b9266fc4190ee10cc6417833099bb0c9c0e9846699b710d41ca4cd983320f3266bc88d0a41086e319821a99ab1b243284223806a088a60fc385183e0e1a669c1d30f5d334601a822b050d322e6458284882f105c1c34c81994a320435988ac999f1acc356863d11121ecc2a280c90ab52cb65968520915722ac2e64ccd88120ca41f08460863b0c741434b4381da2d0a665c039038e04b2664c23d0ca5331e1ad8c32998b108420f87d48437086c3204cc386ba0d7c1138cc18f5231d265fc03903a604b2657c1cf0c3126d638689b50a3e1f52457ccaf0ab232d445748e791ce1b6a65ec523117e185a65dc3170e161c3417b863d04fd32e644487b306ca238265bc5150b8a184265ac55909ea156a457c7ad115e1732202c315080a1182657c5430b5a156264fc0db16b9323e2ee810299132b040814197832a065c3b941df900e077a643c7630bc2327a4dac70d0e0a14544da441b8ec6106c368877099033294323849111590ab61568952900b201448b4a6d81b628b61f08c808fb71aac5aa446d8d66220a20ec40918ad0e0e5368376855b0e0c4b8892f12ee11b44d583af01b610744c18b5d107620e444d89cd055a32244c742ad93560ebc06d8c8709620ab43ed8a2d13411f6e11483af01b62d744df88611072273441d88bf11361fcc1f081d70b1e31046418c8108c604b418a89af0802101c13d87b50f0e2c3444885d70922))) (q (q (ReplayFast.packedGroup 6 0x226c55a863115ee329c65a80f1092a32e272dc9af0bba15043ae857f1282072c2e38a1518b9396621a8e578726120c12d8df29cab10dc729c6e50f0939463a08cc50faa393e2f087729c9b18bc33686409ab3356430a4e4b8e7a304a5acc25b176e022c24181a716b139261ce83a31c9225c271dcbb71c75392612b825b176e38ec0064e47875a261271dce3b011539161d689829c87022c53a848303561e1a720c7250e460c2471fc6a50de133ce2ee86cd1c7a236446a888b122e33cc2b34e3d8c5e19b43294e3b821e0e5271cc69300b20a8237ec6930d47015c15042eb985a1bf4351420783b2116c1e5820705d6274a71bc1d70762387271ac1ad022d035e06b8037025938ce2f787869c6309841cb4e2f80be053a714c14b0042053a4a3c65f0959248e4918947075a247a491c3ab075e248a4b3c967128e0e7c4a2496787560e844b34da7804a127230ec4a9181215d43328c55061217cc30e84e70116136c269804b0939349e2c8867d1b4d2f061f08d2692531a2412f8acb0cc60e5c1c9830b0366022c5b4821712520414086805309560a7c2d38a49178205425b4c299014e0a72494c68904be2b2c1c9866306160e5c0d9808b099e1d745c384011c5e25dc214892906822e5c14c829f0046015c0068111095524a607683ff1c621bb43cc8713053e00cc4a08e2b01c224a4497858f1c5124a6494897d03922da2718c4e90d4e0f6c0608168899f0e5c2b884cf14320a7414f800700160d0411c4e2f8792097c1c986890cc60c2c1cb81b30116365c3ce846f053e015c4a089a106b60f9c07083771076226c716cb11131d38a671581cb01a604943f788631c5138ae1f689829c53072c4c18e27875a118a712c25f0d12198a711c48d0cf21c2c47689c7118e2c32267c4cf095538866bc86109c3f0ca41d584609aab128439f85870bba3554397873518a1387601f85930259386e1818307042938661f483cc9bbb37741c44e1784520d7c06383749c2b156c709c7350c7d384631e8ccf0a86156a707c23d052d383628c861099d318c46744e0b8d9a194a704c3bf06960ce45db808b1c0f04241cc45c18b82176c3084e058dd210dc3c24a5987722962701c151034e0532700c2f105da194a6ffc21f046223ec3d280cb81960dca6fec3710e6e190a6fdc21f0f5137e611486469be707cc6f94df78dba198a6fac34315dd37ce0f1808a9be32f446f58ac69bdf024c04a870c9b5710d423f847d1b5621fa6f6c5f10f261e0a6f5c6e10f0606dc3c24de9812a024430b478995ca091c39b86528e230d4456487110f11379e0eb84669bcb0d2c19c83c10f2229d423f8ad50f0d378e3ce81f7090927f62c280f706b2036c4fe8c329bc30f043ce875c8bd322c42f44ddf848608fc4e94ddd84da04a26edc4a914ae340c2ba800b1bb306d408a4dd781da375624f85789ba71a045bc4dd190d222a26e4c5a11b91373e2d087990a66134c26d802500b602940538dcd8ffa18ac6e5c5b5178528ae3b98a2b0c2937263c78b6299370e9c3668c9a9b8f221c3824c378e821994330823d0d8e30dc46e4dc58c7e31c663884bc9b871a3c3cd875c9b832a4c0c34dbf91a636f64e385569b771d141238adf096a19526dcc46108ce34c420581d9143936de19381d908cd36d643c88989b6703b41cb4d098bae34226d8c43514a219741c94b69875a2da45a04daf8faa1ebc3d288fb018e0dca5fecbfd06e136b63888a509b57069c1ca4d8b83e6078c5db8d8a9b531a245654da7891a066a56ec4350f0e186c56e4da5886a368e3c3856f072933263638cc89b4319ec114827e9b3f29ac1bc4d9d8da21b2c50e4d9b804200ac14e4d998d12199a6cbc77d0616113a67dccfb098535666ac88ba81ff02d407f4b318cda1cf43668b30982719b46094b338e7e1b345994d95821a364e1ca8d918efe15da6a5c3a91a95363e26881f9029d3636130839a99eb0edc67a84350f22078c6c5cb3508f9362628c86169443288446f4d5d9aba2c126c3c3a70e5e19426c2c6fd185a1d7c3b849b590c622f4477891708ca1c9c1e781c503b21b443658761143a26d461684f90c21359642388431116245c6b24d8384420a1a6c0ca2f1599285650a861494070e4c1cb840101da280c3934d7f895e166c2564d7d83ae185a3e6c7d30f9a01b26bdc4651a521c22244c5c5091232dc6bcca150aad35be3af8d6e9aef15042b24d75897a194446888729ae7104418c846488db1ab42364d718d9a0e9c393875f1885122e28c862f0d66122c54c8a3d0c7d35be3b08a1c9adb03b42bd4d6b922a246c48c88c710f6221c32184c30e16085c019830f052d35a63b0876e985b147c6164d6781ee162459c87390acd31ce1148c729acb159c39883ce98a716fc2e28c529aaf19bc3178d569ac70d6406d8a1f1865358628c867f0e15357e0e880e108ce357651783729ab71ad438249e186b227826acc9c70ab1355e45088a5118e202c43c8643097e09b432a4d558ca2236446a888b122e1594679c7311a0d28ce2c9851901aa072c2e38a3294830f046a98cf3176e078c520847c9aa707cc1a584849aa3171c6a7c5410ab215946a6c9c71141352e06d8a1f168d3526445883a9a8f28bc6194d45937e30ca6a1c0db1205350646585569a7f08bc1bc419b81b6066a69ec73115ed34ee47c88329a73) (ReplayFast.packedGroup 6 0x19546dacdb50ab53ade2c184a10a8218bc337848d0c862314466889f10f6226c2b484bf0ab603b401980c502993ad611e8b1a9b7b36f443a4eb18d1e1d72753ce0302313a5615c83da92070f842018902840301640a884db0402053272fc0f70b1234da6b5c5190ce612f23e0c7c111b934ce4ea81269a2f1a3c3cc875c8dff02140298119029d123e24782310c850bae37f82ea96af218c23242cf8dd612b429a862b0c4607d44e142c980e2001c0178023059e0b2416883d70162143c0bd816895330f740d68d32942315cc2b784d490ef17745ce457186961a8a266c48d0ab5122e214839288632844393416d8afa13342bb41258bba176c68b4037875e254c722839d1cbe3ad401b8d7f072e0e4c75384b10c0a1bcc3b3811b0862269c34489290cca37cc045834b1d0612ac4948689086210a45918e950dda15c427384e90eba174c0b6846b01d2061a01bceb51d4e397c7588d550ce61b3439e85190b260dec1ce80db10ee122c2468037161235ac2ad8a990e161cc42a286ad05da1dbc5418c430bc218243f4803b0206130c617812490ef19cc36685190b26226440589cd110e1c2c187862f091a130c5ab8642806f23b447789c7118e21dc01b8e889d633ac475348d591aa245c62b4eb59d6a3a9c11e8eb09d6b397c759c25f134d3ac633c85190b261cf43668e3d11a6236446889c7118e21ec4758a99006f19e406d848d09862c3401b8e11843e3842756c3f312ed2916522825b06723ab401182989d5f1ad47528a3d15313ab6043805d14893aae5db8bf501153aa612d843b07253a9e7538b2899ef166c67b4ea782361bf44c74ea5845e1ad47264e6780920a826b5c62f1232399c6b54ea388fa11fc19c8df29d430e8c1d789449aab19cc3668d549d3f03545874e9d847a199274dc2590cc52c6e3378b1a9677002c59d4e99822215f274bc66f0c5e312a74ac25f0cc5146e28d81d90c313a1628d86169c830fdc0b1818a966f19bc3178b369aff0e5c0d98392991b36a412f8c8d09550b6616c8e45125d2fce4e38b0e8adb1c743918501015a14ea16cc39d0dfa2b74730868f069a1e6c3ae82d90b2e2fcc2558bb71b5235fc29c8e41072d0b66347834d0f361d742d482d90ada15c46bf81131b52120c1c98e4104b602b40454d7f869a10c45db8391053e19940548b018e4a38fc391456d872e35fc2be42d98d1e0d343cd875d0ade15b45258d05072e36a42198bb71c8218040548531015a13a415084850de21c7416c86c295bb1bf41ce8e85125e2c04347875d1c8a0e8c4b8843515ba1e1c682856f0b512c0658089aa93b7276c3284e93887e1e1239dc88b0e753a46242847d086e37ca67dc48d0a3233ec5844e8f91162332597c6b5045e2cbc7264e8781aa1bd2580c92f1d0a1bf41ce8e45131e0e8c06d859112e23a1c21a8787072a06d4045834b09062fcc72c81b9134225042e38b009d1b196c3c14e898cf2123444b88c91d123852745cb790dc212ac2b687829d130db458c4e859d0a24ba743c25b088a0e4a741c29900460a7a740c341009239e611a82a08dfb398437e892f0d260e741d68e831cf239ac743897d0eba10d42cd8e809cf3391c73c89a29d0f39ac3c8897c9d070e7449786fd0d263a0c3ae89af1d0b1e447224e838dfa26bc49783ad1d061e444c14e838b36181449783ad073a3984740843513053a06349878707260e543c28d2504be06d404584af022e17fc02b800709ca13a424e86eb0a6e135a735c5a10f1e1d725e3c341121d2ea673c89a096b3271c57b46fd925e397c4978e4516b239ac497879b178e3a043cd839d0d261bf45d482989d030e74349805105422ea65d489aa978f1e6c1a5833908de2f1a724c3e512c52f1e2c7839d01162fd45e34e35843a1ea265cc4870a2200cc26b46fd8f360e744d58e4917521bf25acc92f16b239125e3c393047a097c5e340c1818238d25acc693073a1d742cd857f1cd61d9c7408cb904be0e4c5ac8cf386962eda65cc9ab133239bc4d34bc79356266467989a696b30e743b38693178e32e410b8b58997332e44974e819d020e4c5c98bb69d030d345c2869304b6390429b8bb7011634140d3848296b31bf45ac82a09b2f097c3318393072e06cc6cb4e6b925e3a044d0423b88520fd41ca839304b639ac1a5808b035a08ea740c6930b4237847224e7f895236a273ec25f099d2e163498b850eb9286e5d6808b14360e5273dc5070e4935660e885c71ab139e634985a11bc139de20c8c589ceb28f43204e738a0e1272738c97b0646256a737c5410e86177467986cd047a280a736c23d172139ae1fa8df308f52ea61d68ba9130639a63c889ae97530e745d48e4499e71b3439f8e3d19e623540768917072a10045624ba98d261e744d08ba9134e097c5e3c29f00ae2f1a5d4c6930e7a1b345d4840108522edc4bb805718ae0a7c48c8e67847a21e471e4ba98d9a1cf410b8393072a08f41078ba9001a08d44b18e3d0d6a234c4638e4c975303b42c78111018226642ee8541156a228445189c7122e317468389410ec62ea44bb4e6593061e6c4d54e6389521362730c92f1cbf0e8c4b84e5d874625ca72dc89f156935fe12f8d7e99731a4c1ce875d0b3616842bf8e45135e26644d083a301b61cfc2a085dd12e2396c52083df07ea25dc3b1835b06ee20cc41d889f11f2)) (q (ReplayFast.packedGroup 6 0x269c108892f01b60e74265867112a60eec4b883590aee17b44b1822f06ea1ee44318839139a20ec3f9883311a20f044c183eb0e8a18bc39287230d561a9436186c70c8a142c2838659092a1374125824d00662d7c4d085f10ffa26bc0dc840f0246117c1908b488bdb0eec4b883c113060d0c39287230d7615b42dc85ed0bee26844d786f103ae103c16b830b17820f7c2fcc3d712ed132e09f868d0eba15e424f8a57134e084449780db0c5e15dc2eb839d0bf2085c117822912c6254c1a183c10776260c4b887450996236c46c883d117e272c36283df1c5625dc4a088d70e4a1c8c2b685b9150e0c2c1eb48d78a2214cc4d0858f1af9132e24f86550ca208f4363829b09961c8a2fcc13f0d1a1d742bc849f14ae269c108892f01b618bc1ce85f907820eec4c189710e8a0d641ba8833107620e43dc88d10fe6273443186550ca2190436386ab0e361c74299830f068626844b18b1303ae0fac1be845e8bf304fc346875d0af2127c52b89a7042224bc06d862f0aee0e744a9850312e20edc4c186dd107620e42fc87f3139a1cf432189af090e17f42f889a10b1e075c096803309ba14dc0458bad1a4a0e6a36ec98301b62d0436283df1c560fac4bb894112c622d43ff83490a6e1c8c39286bb0ada17dc37845f98c5e20cc41c88d1139a19543288c73047a1b1c355839b0e361c7417e81b70a6e2fe41a945038c5e1d141238b4718f21952108c62f073a0f0c1e283bd1306254c4b882290ce21d141ac82470caa236c41e8849103608441b8413f827e15e2108cae508ae2b8209fc98f093e12b4340875d0aee175c09f85f10be617b44d782110a06254c693892f0786260c1f083eb12ee258c7688bf90ada321427545038d020f04342833b1306022c1f5853912c615b43924211891a0e74340821112a60f141e083bb0d0a24bc4c189710116164406d86f70e82103c4e08ecd122a1b1c41d8779113634f2108c48d073a08a433e8d27155624bc1e183bd130625c41ac89e10e82103c41989d9141a0e143bc823d189d04fe340875d073a263c4d08ed3027e258c10886e1135e0b5c4a98d27125e0f0c1de898312e20c6c6c089e085af0f141e083bb125e260c4b880db06b2103c6ae421192c608bc4c786810eba26843fa89410bae0e7433182110d560b5c4a983c507820eec146892f130625c406d8ecf15b50b5e246867d1a4e37e449788cf077a20f44f0897084231c6c38e80af051a0bec045853b06a62b540d8850309fe11cc0c4413f931e26842c6848d0bae1a0409f821105ae036c49783c5077a15b44a989710e3619f44f08511107621ec25e456d8d7a235a16bc58d073a1a046498ecd12a60f141e083bb068624bc4c18ecf12e108464d087f5128216342eb86c70dc21b7437189af156e1804275856d036e06ac03d86bd07ae060c10880c50686324c4a9413f931e26843fa89410b1a175c1ce86810b6a16e42fb85f9135e2fe416b86c70dc6022c039856d0316062406281f3027e324c7668983125e254c76783bb12e115b61ce83f707f225dc4c1835b0ec61024393891d10d220f4428846303221184766837101c6033c10342d7931e26843fa89410b1a0e7416b856d030a062406283f707f2324c76689771306254c3dc8409078a218c582892e9da7263c340875d13421fd44a083df1da6031406d892f07860ef44c183e107d625dc4b18ed11dae0b5c76a86bd09d616d40b2818a9daf1b843718ab7150e0f5c0db86009dab1a04331871d05ae0bec56a8bf90362060a769c3df0fea25042c685d7073a1a046498953078a0f041dd8685125e260c4b883e107d60d644bb896306863b3c1ba82171b9e2a1c2758ed185721aec36e86a8950f05942fb85f9150d3b3e1ac81d70b1a1234419883b107227643f9889b117e273458980d7025a156c019803b0e563b3c10b821f05362d2411e840b07093b3e2c6848d161a12ec30b4c938452349c49783bd12e22d1c41d8c9310711fd61ce80e1161e227441e87bf1d9a38ac1e183c1125e1fd44a94ecd873a272c1bc897104523b2e1dd89529cdf171c07085410b022db272cc5a5078a345a2ddc1650b7537761df8053028d0b3e04382ce9b7716047374d6387663962686c3a51a1928fe1128a3e99f7163467d4d438746350a666c3a31ac5327e1d58ccc93c30e844f046c5875a327a360c6c109ce1b124dac5dd136918762ca861c94071cfc50143a98752377260fc3a9183d35761d68d5c9b5b19dc6dd47158e2a36b26afc3ed1abd32ee33d8cba947f19fc51f417181aa05c275bc7431d6d33ee33c8cfa9b170fe46c54a21874628826b3c7471acd1e263a2878889131634244417781c605da5f7c3ad17dd314639f8c508ff70e8c3fd4903873e240a743c66d1d0d08ee1d9823a8e231c543884cf587f233d264bc3f7192d1bd633986f494db0eb45364e1784d60ab26fac3af1c2d29161d98a44966719b459949fd874627f26e7c6bd1be933763468dce968f0e845a343b18762337265fc3b1197d2c7e3378b1e9cab1e5472a4929877624a271cc3c51c712416039890499ab150c2a287b319a93b26109826699ab21c444484a319a93b1e33a832904fd1fee1ac80db0ff60e22762cb3910922022761c3c30eb93b0618184509d7f0ad41ea4ebd8b6a180a75dc27f103320641b84eb98c5e15042508583091a) (ReplayFast.packedGroup 6 0x17fc2b98dad02911d663be86630eb21d5c0a84ee3810a23cc5738603095619a433286ed15561d2c4ee4c258b363092573c3bd15cd3b8606787a49947218c4778ca308c93b7e5708a2717ad2b0613f823d04290af617182dd0d56085c38682870a220af207fcac101fd3b762ee89a099af1e8c66b4edb819e1eca16dc3f705b61fe276cc90b17313b5e17182dd0d56085c3204ed5934226ac4d38ac5141e31ca766c98313560ca47664ed38992198c2574ecf89ba135434384ae9d9b254c4b88b61134d3b0615b83f707aa0f6c0d782db151238465fc8ba293032604232498586b22ce24c0c1d7125d0b6e15b8a8907ee01ec03984eb149a2a441ed81af116a114470d830b05b61aa24bec97d130225e44c28d5512fd269617e8e10929f253c338867b1349253e4a8866d129d1fd61ac87f515c938461e984509bdb19ec33e898c9b5b167c2d384aa9b030e942308a2f13c135f64c2878f12f934f620c8bae81bb037447d4a8987ee05945444c9381b6342c7088374991b036c2ac4c3d819230f2642c80d04a5313e21783d4977f1b346304a3f891a28fa38ec7230a021c725d1c56d05c52e1603c82e696ab1dcc17c876e962b121423f835114e928b61e08a2c958f0f0c2d2875c9557139c5d14a87938e2cfa516c34d0909282615a82dc938305941eb4237846e126401848d7890a11fc17e80a7177d201e3ec87e502051b7603982e28d2f075c71345ed87762e14265cc8d0eb90c0e1f0891085af089c10c87a885a70ed41ca42d18be2166431342118326090c0eec80703b905ee693898e827f2abc57240a381461a044d3868f12a61a344c7866b027e03b40898971021a04de693892e82270e84114862f06b21d1412383891082211446387bb10f236b432140a3827e03b43ae839d0146044c1dd83bd076e0e341c78953125e349c4c78a371a4e263c06d82291306269c09b87f110722c4c5a086c50dba26841ef8e2b12ee188c315894102f60f5a09bc6710c5e08a43dd89cd18e6190c35584870e4a13741878b148227028c3ae813f12e2044c1e183c1125e254c06d8d27168e263c41c89cd026e06d41088574826f254c08a8ac900161c943558c73134e04c62548d02822725c4051875d073a04fc07689830226254c5b18229021604dc09882d113c220cc41c89d90f76273430989af05a60c3c57089a71ba61b842b9878285a71c9439186ab0dc231cc4d342d193060f7c71583e107d625044bb896317f21c942b6816503060b4c1ed4113930625c407683c5125e282408983df1c560f841f5894112ee258c1eb83db068606cc18187250e46132c08a808b05a20b4c37080bd0306279c052829a8227036c1ce8ecd106620ec4ec87f30c262c4c4d789a1151a37b420086e11a861d144d340a38eba0e7409f80ed0146258c08983c507820eec497898312e2036c1f58ecd106620ec4ec87f30c262c4c4d789a10be217b44f141138146258c3ae839d027e03b44a98113077a0edc497898301b6349c1f5898f1d9a14cc41d89a10fe62c4a089c9530146258c117875d073a04fc076897102260b5c1e1898307d60c6c4f08833107227643dd8ae1134e184c4d78dd30ae617b216bc97112a624bc08a80db1a4e001c4c7853700b628ec108c49f0952140c4d341138eba04fc0d681b3036a042c3c38575125e26bc06d8d2705ae263a051c13f01460d0c1a38bf90226042c5b140a38eba04fc07680a30aea17b44d78211035a06cc089810b12e224bc3a080db05ae263c69389530782260c3bb8903128225dc2fcc3f707ad0b5e24f8533095226844d3850312a60f0416b898307be0f842fc45038ce2140a108c49f0d2e26bc1ce80ed0996022c4a9822911ae14cc25489a1134e0844338892f01b6140c4b883b71306075c5898a2d0fda25dc4df87ff07be2d0246bc39d131e12b4246867d1a4e1b8c497871d07860ef4355898312e237e43a0840f11be1fd642488ce8d2f26bc288839d01da021429b85390996263c4d08953091a19f4693858d125e12f41e183bd10e6260c4b889d90c271d045aa45ed8f0e1e0c0d986e10dca2b1c25640a3827e15cc05185f70d2e15b4298871d02e71b7c27540a3836a1d74265895302e6022c05185370a7202b44c789a1156e180469387f50b6a24bc4a08131030905ce3ae81b50996254c11489af0bae0e74076808702e624bc1e183bd130625c41ac8741081e237c42089bf06e22b0c1ef8977056a0f6c1ea85b9061615b438e417392a614441ce80ed0236349c06d898f0a6626840b98983076e0454003805b147505ce2c781d702e62c4a265c9af01da0f141e083bb125e28244c1897101b6103c3a089031a8625dc1ef83d71d820f6a09fc13f0d1a1d742bb857914ae127c4d38211125e132c338895307820eec4c189710bda144429985370a5226840eb861312c60d0c34b89af156e103c16b8bc107be25dc1eb83db036e3b0234bc5fd0bee022c2b686598dca1c72309c3c11306075c2c783bb12e20d6406d85d7073a08bc1f5837505ae2d7c41d8839135e1fcc44d88bf104e17f42fb8b13194e184c19d808b09d603cc2e282e90dca1a5c38e8a1d0d560c8404782c68bdb04fc346875d14ae269c265867112a60f044c18579093e084449785770bda258c1f58659067617cc2fe89a105ae26ba32cc13f0d1a1d742bc849f14ae)))) (q (q (q (ReplayFast.packedGroup 6 0xc540eb83af0e7e1d04396886b06e220ec3dc87f3117e218c58284130eda31d43e986170fc622342918e1d007e031c095486b864e0ca418a81d7075e1cfc39e872d08ae036c1ba8833107620e450687f3117e273471b8127025a03b413d886b1df2175c4cc89a7152e263a77cc7290e4e1a64320486b9886185c39385230db221ac4464ef588123bd2265c3bb09953bde2468af69deb0f842314d658bba3592779cb1f147a1c0a694cd2908c93bc64638ea49ddf1acc6214d6b894235aa4d8c3eb13613bb60ec8eeb865a119a657c51f195d3ba63d988709dcf03dc6a14ee5851a0b7202ec05d052d3b8e25085649dbf091c6094edd8bba2ad206ec0dd06f13b663e380429a5334a43854ed58f661acc4444ecd891a15042ee84a11aae159202dc02500b5300e6018ada9d8308841bc4ea380861f1c3d74e71861e11926f1c1d90f692e1611a8b849a7b0d8469e4dd19ba215926e4c7ed118e2c7a5b0c3a116c1354e11483a10505188631784a10c422c7a630c3a117ad313e05a8388975f0e7c1ac840f175d302e456831106421f525dfc31b04420b0a5dac3bb05312e561d08bb48c4716f43114b7d845231cc4e78ac2958321344204abb84522a9c6394a958cf2146454a4a898d9a2a244ae8a9386462772544c6cd15262774544895a952711541918e71151335544ac4a0387d60d641cf89fb9d4a08bc55349dd8d6a3a943368c60920b0fd46a98a4d1d451fd61ac839f06e11e066bf8ea901151df62d0859709551d6658c8679119223bc28c87028e1f067c09345e5977e39322b4ca2f139510b65138ae086d7271c4638e1485b7168434384dc857b1274767421593f6049a107cec107ee0adc16d800b06ae26ac10a8b9905ba254c10b820f057a313c21689af093625c43a08971074219ec355836b078607bc6f1847b090a2684200870f0ad2269c3fa8c728ad3198c3348687093e263c2468b190b1a1464638436b92e224bc08a80db1a4e2d1c4c788331072227c4e68c73134e1a1c5ca86651332127c2c2836a89370edc24542bd86ae0adc1fb82db042a0b7410b8b9912a626ac355898306520eac15e89a709360f4c4d742bd86ae0adc1fb82db042a0b741078b9912a60af44798abb0bc90af61fb82b7057a0f540048a8906ae0b6c10a82dd041e085c5cc89531ce61aac4b885690d4a2aec37484eb152226ec28081ed014a2684497817b1a9630944cc4569837210044a98983075626ac19486630d0e263c58c88cf10d2119215ec3f7056e0f6c1ea81af00122a241ab82db042a2e644a982dd13060eac10782170d560af4286817d09d6174c352856911e61e3c76687830cc619a42f88687095515a64a98983075626ac19489af07a6269c2f286630cd225c422885690d0e021c06d898f00be12ac4978b190b3e23140a486ef93b203b430945e58cc619a4343898f0956349c573892e87a719ec5df8c72857b0fdc15b83db07aa06bc16d821505ba083c10b8b9900122a241ab86ab0016063406280e9057a16941e98abb0ad222d41de8ae7072e2664301812f0c4e24143a5898f0cc63adc4d3456992a6260c1d5856913550f4e4a98983075623cc2208c0b0f1e3b3460b862709561e0433442bd87aa10044a98983075626ac194867b05ba085c1e988f3152225c45a388390f76221c15e43d392a6260c1d589ab0d5626bc55d83d313322b9c2b4c9711d9a2d1c33188390d0e273458c898e87a726841d589ab065219ec2a0873f1daa16042ee89b511462df433442d5918e31ca10ac3f7056e0b6c1ab86ab07a60b5410a89531db205841ed421593060c3c4d583f704290dae2a080f70ad1085633d82b704520eac2f28ac10452204c40a89d9118e31cc32089a70e52085411e826111ba25c21abc3f7056e0b6c17282e3042e08cc1e989ab12a6260c1d58357134e1bbc1b585e588021fe21b5ca89056e0fdc16d82e50efa085c171830f0466254c1e989830756126c4d7875912e21b34317867b0bca204c419885f1126231447586430e16121c246836b131d1df635484ea86d714441d584650372118428785bd0ba226844c0860f0b4e0ef41b58b3e8bcb0fdc16d82b705ca085c171830f151208cc4a983d313060eac24d89af0eb225c439e86cd11a2283471e83a70e4e09143af85d707aa22d43548a49011a02bc27584ed0bca310c4cc89a10b2e174431247598756103c76f46ef934e0c3c17f86ef093723cc1ea897108023b7a1abc3f705b60adc172823312a60b8c1e9820f09361a1c331866505fe12a41ab8999010a02ac05380af0a820f541ed875911e61df43c08971152624342d389dd02923b3c4d080c5090e16044d2c55b13ee2d1a486c97112a637244978d4b13411d6615b83f707aa002400589a51c46139c24e84dd0eaa169c50c449b87ee0b6c15b82e504660b8c1e9849b015e0d5c17e87f889370fdc16d82b705ca08cc4a980091512263c693892f09360b8c10787590a1e13ac3fc83db0d52243452481af0d8e26944d7818d077a2b9c1cb8603133204cc2a085830c4a3b74501475987ee1d643fc4e2385fe1bb23acc5bd07ee0b6c15b82e50466254c544898f1a4e24bc24689ab0cf60b8c1e9830f041e085c52482fd06ae02140538ee3134a24341ed84eb02fa17444d0858d0a321d6477286c71ac2388c47689c7118e2f9a772c7830cd2) (ReplayFast.packedGroup 6 0x263c33c848d0e521cac6ec8899139a18fc35580db12e2227441e8b45042e1efc434898307c225dc5338bf707be362c4d0828912a2075c57783811ce10a4e2548a570cca15d40da81150526001c51d446b857611ac2cd817a88d711ac6c587910bda1d74343817a88d72dcc2354c4793c617c4746446b85761584235817b1dfa028a5b9cd8b0f1a11aa2f6c2bb02361d543a985ed076e376c0bd45ed8ea61d3c063811b078e26bc78e86e108d70aec4a989ab1da2260a15dc0c70236311c15d839d0bda2b742358e468bdb2ca415d446b8d122dcc494825f0bda29042348392857711ac15d8689188e046c6c58ba10d121d747158a1b1cfa36a2235c2bb077638aa15dc953188e0aec6c584c708d633dc78889ab0e5a26844cc8e2b1cde30cc4a0883919ea273465d89629e2311541ef8f14898f1a043708b791bd61d743c184ab098e16842ff8bd10e363b9627284e917f21b0a235c11b0576362c772898312a60aec6c58cf708d536363438e6a99ef349c4c78f111cd511ae23589a085773c846c58753188e046c1e38f1d0dc2260c6c58f1f0576268408d83c712a61d4c67b4c179376305a67bcc470e5a26ac4cc8d27131e19ec19482290b0a036c0cd8819179a121c019823d05b6198c29385350dce2eb471984ea8577046c1e38d8b0ea61d5462383df1a2e2fdc78c88f3087e0f5c719878502c2030437486e70116363415d817b192e33dc2754f1f9e3e3c861db8e2a9e3f046c3028d8b0ea6311c1e38f19130611ac3708f1d8cc63c6e1c587849e330f7c68b8bf7087e0f5c3c3816502c217fa623c0c702361d3c3a58f19075e3c6c56e8c469e37248c3c889549e331d2c3a780c702363c646238b871c55311e4cd874712e62cec12f8c471b513c663a780c70236362c3c8878d13063b942358f089dcb0f7c7158ee51a2d362e06389ae91631e9445885ea9923362c6484f17963e232c6ec4f15930638ac6d58a509e2727dc6ec4f118d0e263a6bec9a31af93c2e355890e93533c2c4d44f0f97ee345c21f8f0d992e3a0445a49a38f3a1e444d14f0b8e86266a784c9af1df71e3c4d04ee5887e0e5406083d68e931d243d74cb38646379a3e8ccb30fa1398e37086629c83269c3a289709c2f1cb461987b910c620ec3f980db0e56075c2c78b5f1626346c2318eed08ce067c17789f09bb3164477b4b7b8be22a34167c783059e2eb25a9cb7b0e8a2d4a5bdc96d0e8e2652522ca4513312d4e3a1896a948b1d0c4d349d19bb215d2235c9530e5a075c4d5832908d5164e4d58329045221aa146c9d106e101464d589a1051a08d4028898f0b2619e45228b7b15dd291639587290d562912028c051092e398a146c07b041e325c006877f152215dc2ba8341017a12a4720898f0b7a142c57782171c2d0a264c189a10b761b9c15c8663051a0a244f68ee5152201e464b45bb89d617dc2bb85750b7603b42de84a912a2263c3f689c716a53b9637382b91dca198a715c9710e8e2662712ca671305345e4bb83e1130505ee0bd895299ef012c24b852b09b92fde7158940906b164441a8c3292a3036c1d68b12906b27dc77b40c78e8225c439e89a7018e046c77d83bb0d12097c5658663072635fc2678bf6818f1d0406389708e270fac191846b906a30ca063c73d134e11ac38980c70776345c4d540c78e2611ac08d873f018e33dc70e89508e2711ac08d873f018e33dc77d83bb1b523894344825f0eba0e4c1cb8d7f061603b40458b691356085c1dd825f09521a24712811b0e5a0b64389829f0066036c1ba883b0fe604a42c78591131137861db875c88d7046c39f80c719ee1d9c379846b071e254c1dd8da91c4a1a2412f89291bc2132c1c983971b2e0c2c2b9878113762da410b8aab0c4a16f44c78e451c2f1cb406d8e1716a71cac2c88c8c955702a4057829e948b3bdc2468b5288d71bcc08d873f018e33dc3b38efb07763894344825f125223f43ae8b6b07262c8c6bf8bb1148a11ac2388bb7053e3a0c376809d01d22aac0c64efb818e254a67bc94b077636a4344825f1676311e2558a19188a0e4c6bf80070616022c5b4805704720d0414f447788ee11c41ca40c78e7a269c135873f0e821d9c08d80c702f626844cc8efb12e1031e06d83af0e5a031c62348fd8d0e33da063c58f0c0a036c06383af0e7e1d043b3872b10761fcc44d8c5d191a16f40bd89990b3625c447e8940818f031c4c14f078b9e16ea782c68d0eb93c0e4bb80ed14e13c0669389869dfb166c4cc4e1793ee0dd265dc7291df9317e2c78ca71882070c3068cbb143923f6254811b18be295c47e80ed1c2e06e40934eff8cf6190277ec6b50cf631a277dcefb071f1a1c2cb876d1dfa1d741c78a569dfb1a1c30e4efb89523372590cb210c852c1668e8e1e818f031c39f8b051df326842cb8998960b1cfc39e8b051332269c70e89ab1da30ca406d83af0e5a08a433d8d27179a263c11e876c9c3b1e640514c99814626aa40cc72d10320a1a582c9a1018f163c11480db018d28de4d389631da226aa435c72d1932119a3b6c687146d031e0eb80c7075e1cfc3a0873d0e5a0dd441d88390f721fcc45f87bb10c638dc0938c4108ca1044209876d18ea1f4c09586170fc6203c44685230206000c1298da0818f031c1d7872b0e5a036c1ba883b113632d2095c61509e2185a063c3270652)) (q (ReplayFast.packedGroup 6 0xd240f687a6809f05b402783bb16f62e8455b859f15522f1c3ae4ba196f60eec55b859f1b292e1e5d68a6e96f7291455b85938d12164c53d84ca8b271a241dd8b86809f05b40278593156e2de62cb85f115cf04342bb4593948a260c0b6804f156e16942c9874f077a36345d0438f8d020e3c2558b78871f1a04370878f1e3a39aa027c16d009e291455b8aa9071e12b2554c59f16390e3e086859f077a2b9c1ca8445175a2dec133404f809e2aa43438ab70b3e0e3a5b9c59f0cbd2aa60b6804f156e0ef42cf810d1b261d72027c983009e1a1c0b6874b1e322dca2c9c3bd1a2e2fdc712843f192e30ec07380471831131e394872d1551013e4c1816d009e1e3437086631e36131a027c16d156e0ef461d804f0b262dca3a6c5810b1a261a2c9c3bd1a2e2fdc7128f19087e325c0f6874d01ce011c0a8404f956e013c3a7859298772eb46774c2b80aa30622c9c4b10b25081e0e282068f870154045459380a21cac3968953134226642c989ab065207140ec82290cf616041b8881910721ee43e1404f8b4e0ef468b8bf71c4a10fc64b88b501ce013c60cc1ed02a130361948d608f8705dc3dd88630086368470f87c305ea1f4a0b6c16d17b52dd6395848d0b1a155a4b6cb750e7a1d044b64bdb935e1d044b844d192621d04490416d89a205b24a7c04d1c520534524802b052d13461dd84d1156e16944a7810d14b22eee5738b1d04b612b44f98bba94b3097c573494f8776169472c89a90d12097c4948da903e212ac4a783931afe0164185808b14b205443768aab00561c7e273849d16fd13461dd805109a22adc2cf810d0af22f1c5b58ae7072a15dc12d825f036e12b4300808b067613a429b8e390de22dfc0178e730e3d2f1e3448693095913464d4868909a22e4c6d68aca9727097c34483bb1b522dac34284ab1afe2e4c04549478e52251a54fc49f17b5251e33e8c4a871f2b9c4a38b1c82db05b454f8ab70b4a0e3c3ae89af0b4a1cf439f89a71332197e573865f16390e3e4c1816d0c0a3c2439e89a7071e1d3e1d58952871f2a7c0b68ab70f321d3c39f8999071e2e8656e89528e9f16944d78d1717ee389439f81f1041e2664086814b1c52039400644d192621cfc493416d8e9e2a7c55b8ba11352167c086875d0af212b4573839502da13441838267036e002c0048d2d01152e865d08abd957a26ba5d0c59f021a2b9c3ae865f0af12a7e02883bd125d1d3e028874f153e24ac4d4859f173f04342bc84ad15ce0e542bb8307036e099c0458b7b8016002402a8d2c953f26bc3a787a1153e2adc3798abd0b3e04342bc84a91cca2dce4a983ab15bb1ca4396898f0452123433e8aa8957b1cfc4cc4ab780a224ba54fc05107be26bc68b8bf71c4a1cfc49789990b3e04345428aad116a15dc0f68ab70c0216d40c449a993521cf439f8994925724c439e892a929f19a455e866292471b9c33448358a5e13aa2ddc0ed1855165601984be870310fc1cd42bb86a214dc5e142898b2a2f3a063c6e10d061c6a028c0c7023601441448add135d0a26594805185120aec1e08d8b0f22014441a83811b4a39021c0c83500a20e04256828905760f046c587910af215d43ae81b517620aec1448d8b00a21e4472080d11ac625021c0c28905760f046c587910d261d742cd883485770a246c5879100a21cac3968953148a39044d385bb045219c41db843514a2036c4d58375151a0e546d5883b1072268407683df0fe6226c3dd89cd110e163c0938b9f15ee32d46528c5e8513031c08d82bb0512248a15dcb730ea21d5454f82bb00a2031c4d78e411306253c1c04b739b16014454f84ad0e5629144c1898f13c615e46ec89a101da22743df8950953f20d42cd8d8b05761a4c258826b00a239044c183bb1cd61d744d0878d1356385c4a7cf0f14cd20d60288a448c9b2eb43c387850bfa1876372808a85770aec6c5878d0b770144522846b82f6166c05142bb9b16260c0288a4502f6166c028894f018e046c394872d12a6291472089a7135608a406d832906ea2f3441c87b9047a19343dd89cd110e218c5b386430066121c15d846b0ea60e4c200898113422dec4f1446b9356306426e42bb8e9e3c24581898080a3031c08d82bb08d61a2402883c10b761d742cd84cb0c3a2b7472e461d818e26bc2358689174216ec15d805107821d742cd84cb0e5625c44c7838101b637641ef889d1bca20f42428e43168a02944fa45bb80a2031c734405188d6031c08d805105132b74723405188d61a2415d80c700a21d342cd82891d1626ba144c46b00a21d3434482bb0b36132c2b089710afe1cac394872d130626ac77c898f03ae036c33c8dd9091a346c44e8899112e20f43df89cd117a2d144a8863f164a087c07786ad18190146144846b0d12031c3ae80510f1a26ba028c46b05121a243ae8d8b057617b43c7838117ee0f7c063872b1e1226ac4c1898f0b1e0f8453386791bb2123428c89771132014440585bb097a127c54f45ed895230ec2ba877b0c3a1e82144c2bb0eaa1d3c051811b057611ac344875507760a4c14483818e561cb441a898e851311ac1dd897117ee046c15d86890eaa0a4c6c5874f0e561ca44c189ab131e0f8453380db0cf237642468977113a226441e89cd168a18fc10b86ab05122a345e38a90851326ac08d82bb08d61a243aa83bb0526) (ReplayFast.packedGroup 6 0x11825bac64316a63134318863318a52d4e24688c7138e2f9c5844b27838a185256ec5dd0a8225044c781d10b8e12346bc8614958f177462c894d94022ad20a2c94d02892af644b88bd164925366d68da8828b167c0a289830b4e15fc4a689551336264455e8942929b169c2bf8ab7132625344c4893b157b0eac2a083ed01c208a42468d9e956f15fc54fc999128229162ee87a6828b0ef42bf8145130626bc4d089530756251c50dc3df07ee266405b8962828b26bc0a289a093d70eac64f8a2f158505164c18953075605144a3c4b912ed20661148ac2897310241f0835b0ec62664635891d10d220f44288ef508c22d7456180cf01c6081a0a2c14513320fac2ee83bd07a2169c2bf898f12c6083c47e8819001a01e40c681830b7a05840b285d309fe22d40238147016203b45fc8ab51356227c28c88b90c210f4609c865e828b0ef42d3857f133202dc2ee857f131e258c10788fd103200341e8885f113e2ad40768711028a051c542804701150f4610788fd1032003403c800f0a8217741d5857f19ce0f442008413072a0e4c0768109027208f41318ab5031a022c45488a1113e16f4046881b138e22e430a87d50ab2155c770861108b6086425c827e87a3083c47e83ab08c2387c231830f135606e41078819001a01e40c6818302c205942e98bd9174613fc17383d1059222d205bc5dd075602dc42f8861113e28344df8ab513d603b45938aae816f0c6c2ee83ab08c2119c20081d9072a02dc495c0ed1cb523f6072886b81ce003240cc10509911e9e2a084c08ef721a423040b784420c6c1d5883310be27ac1bc8461016e0d740718cc08e5b0c6c63b4729819e081a388c26308760e6a0a2c1450cbf07b4523459387da0de20adccd902b515ce011802f09ad134601981468993058c0614041897e2acc020429185221e1a260c0e11ab111de4b183f912810dbe3d388b485a30ee412f8398857b301c26042ab8a6e2f42148c5fd011501ae35b806b058d09e612f8e09053d08de2b9878a814314142e9405183f2079c045404f809e01441b780a1046e2adc13c85a5158e07f41488b530be2278c31584c909590a461e185a503fa2b1c21a8b79181e0b4c528839305221c4417f81090d2a1bac133808b0a6a139c0048055057909e6027836f156e028413c859f148909e655b83c300a2028411b875d1c8210d41698a5107261e1c0868109061217fc04584e903f21bac38a8482846f0b4449589a912da167c086875d05a62c745db8d8f0959028623b8ab7078602842cf875d188e2adc1e180a10b3e1d7434386890cd611dc2688729193226844c7895312e2163428c848d0452190c46788cd107a21ec44d8b4709862c440628033128207bc0a840a1956e08dc2d2857f01421a1c34086890cd60f0c23b84550e561cb478a89a1131e26ac4a983df0a321234114894715ba233c466883d105221ec44d83770986155c58880e3007a09e42df85c512820fd41fc897712c61ad4155423788ee134471540a1956e11dc71583c30eba36b43328e0514c62b1c21a8593143609843c38d05010a07e40828133027a17fc24184e5001a2cd4050823689a30edc6d8875c88ef014455e84d1157a0144168875d156e197c5ed436f809e01443c882d106de24ac4d4896d0b3e04342bc84ad05a611dc5db8055029d0dbe028804f0f220dbc55e84d18b3e24ba1b7c04f0f3626ac1b787910f361e7402889af125e26843a0897114b223f458e8953131e127c114867b0a3216342468c71128d131e02a815086df1e4455e42d187860edc268416d820e0532027c04f1c82260c1688689009e05b41b78e2b098e2adc297c3c50b3e1d72263c52f1c56158432487670f1a25c41cf84c68edb052c0a8810b00a6022a3a4c40b06321182263c7291e12263c4d585190cf212342c684c70462087c3a480cf0f4a1ecc43684a71b8a12f435688751506271c5ba47498e561cb453583728a5f38ac344859b0a5e29ec33fc2930eb914be71584a91ba6166c34485ec86ff07b4045436f85a21a24027816d0ece0144715837f125e263c1e2859f0eba1e34784858d091a26ac28c867906de21d425e849f0ef619821b7c72b0e52271c463855b06de190a1bfc68900a2166c254892f1c4a0f1402c8b511cd6136c27e8a3b1d02374c29f42d1809e39044c1816d009e0b4455b8e2b0b3e14ba168c95305a21924114876d009e259c4c786f31bda0ca40b68e2b0ac21d9c3968371103220e401e87bb04fe1cb41b887b910c621ac230819506fe0bd43a442d18eda05b40278ab71c56167c168852f93561e3405142d1956e38ac1f0897717ee167c54f867f134217c454681f10c561e0c54882d10a5e1b9c2e784ea8cff259c7158953131e25c432485610a3208a4194867f091a251c2c688cf119a21a440d887b1b422d9c25e837f048600f45bd8c06953f259c1ef83e112ee254c194898f0cfe38945fb820f0ece3c245d0874b0452263c28c867f0b1a12344a388cd119221ec47784bd153e30325d0c9530e5208f41328da106020bec1838815192e231c03c8ed696f70714232476d809e39040278e2b0eda2dec4c1477b8ef615d25bdc16d009e38ac254868712ce2dec2548dd3135608f44a9872d04520ca433d8eba827712a4343859f0eba340c2bc8009027628ea5bdcbf71c4a345c1078d028f4f))) (q (q (ReplayFast.packedGroup 6 0x254c05a89831b5a169c2cf857f12e226641e8c5410bba103c4c783d1134e19f40a28b750d0221044508815122a26ac46e89b7079e0ca42448b67048600f46b745b7820e132228dcee9094912fe25f84bd04de183423245138a3633b460384bf097a09bc28984651ade182c3b9457387d630d462544c18ebe220225cc1d90f6a35bc541861109de155a1e8c4a117ae33fc5d041458cfa2dd4420891511ba051439342d1812e2b12100c385070e03ec6ef41458d8e08f4333413f892a190a050c079031a060c01885b7014104ce4ec8a0d027d03fe13186e3188902d605a89ae816f144476740b5816e0ee4099837b05a203fc4bf8145006601642568979163a02d44bd414585a20ee42b984af09820b442b9897b077225fc25c89791d6e085c117893512ad03fe09980b705a20ee41bd8201133a197c4c98145006601644c480b5894219bc08d85410b06123475b84bf043e08c44398875113e271c5d285650ab6068405a80fe828b04cc05b82d104020b4432f84af077205142608988828b0b4432f8993077226742c18eb7042e08bc4ae893516d605141e888db018a0db4434895901c224ea49ac68f14b5197e58e857300b212b2168c2d11725130653d869316a22dac51d84db005e1c6471c4201826602dc1008059095a2c7426080590e9a2a7a100c4c1016e04cc32f83b90ae612bc3a68a7b0d262d44100886b805a28ea388c1d115b9197e05b813309822a7c2b9c3b9021a2c740a78bc7095a291c2bb8085015602b430082a116fe1394017849c898302dc099886b0982014c02c874d026602dc43583b90ae603b4084808b1d5225dc2048ac7133115ce1dc8a5511fa291c0a544c1826602dc43584af09820ee43a686930cbe2daa260c133016e21ac25783b912be1304349857316d5130609980b7077221ac4af810901da1c444ba808b03da05444b085dd018a0ee447e8ab504ae221449a88a9114624f420084c1107a245c1f5822f128d25d612d8ea912ee102449e8ac7132a2a2449a833317e2003249ec68f1279258608483b9132a23f412b8885126a33d43478a8892bf0ee44cf814c92b30ee47018151037207b477a808b1d5225d24a3caaf06ed0b4612f83b9021a2c8c1688a55129e003232fc65f0ae715cc51d465f8cbe053a435c3b918ee0394435493f8d9a2a4a49ec33b053d24de3488d1a90d70ee40868c7714aa21aa388c10501ca0532260c95912bd02de05b89a0851b1ccc397828c816f02dc4c144b9895a25f458e897a86df24f449f8d55126d02de4a984c102660ef44a387110d0e2dac1d583bd097226644bb8581153e02dc1b789628e231d341de83ab097226644c78a9f12ee17742a0867d16ea228405b856712c603b41078711150a23f404581ed0295130609983bd128e043458e8e31095231dc1ca85770802175c4c788fd0b1a13044a0494792a604cc4b083bd19ee2dac67383bd095e0eac4cc8581128e2a7c50d8a9d18da10ec3e1808b1a3714dc26d4cf7826625841de8cf70d1a26644d38dbb135533de099896119cf0ef44cc89a7131e2e7e1148eb692c30ef45cf495b913a2c4205bc3eb016d25664ad89591aaa258262cc19f0acd1ca61d5872894270eac1f582211426312a394c4090e512f9e04688b49747058462c40cb87da2f645d1835f01952f666738bd908c62f9c2334c77821a05340a580a5148d2b1604d86168e530f841ad8869107a21443948462826704cc4d7499f81ce039452a800c926b08cc48582968ae7042402c83b906760a7c15083910ae614dc5374133826626823dbc541091a36d459943d18a820514469848d0f6d05163478b33133d04ce2d3859f18ee0ee40a2857f07a204cc52a8ac512fe25ec4bc85dd11fa12845228934958b167c2bf88fd153d0f460a289a707a231dc67b85dd01da169c1dc857f156a229443c8ac5072608f459b898e958b04241dc857f01da177455a88a3122e04f42008391158a1d4414f833b135533de2cf899899eb0e4414f82fd0676022c1a08a8887a3169c2cf8c77077205142bf83d112fe25ec4bc84a11742229443c8ab79d6a0e5a522c0e11aa10f4663b83d1148a2ada56ec5c7157a2c4255bc59f156d29161dc839704b63304045815f82be030a1e8cc77077229542cf81450afe0f44006804d15ba2654522893c95bb31dc1dc814707a20e545248add0ea20a8256ec5a70afe085c56e85a70b3e261c49c866f091a2c443178c6e99df0fb449c43d198ee0ee452a83d1009a00321e8cc7707720f440a34a899512265a66cccc103c2022a660c05303da051a1bfc1e106fd1da639787690ca513062e381d114561cc42604cbb8c5e12346a0864298ef31dc4d04c9f891a355a63bc14518ee26ba62dc39718b60e5263bc9530b4e269c4c7857f0b3e3b344cc4c718cee2e845ba88a0948726fc4e38a4298db0f541c98c5f86023b2262cc1e10305311e04881dc8427084c6234c53894224da5dfc3eb177d3136232812b0c2e0c9c6364bd582c62f5404542138736084c1ea4c4b87d60c6c2304c4787360f54180826698773b744cc4c198e4e303e2ee89989793171c0708bc8839f073c7424be7864e31d25ecc1bd039a1eba5d1c2d701b909f6021827c974317746bb40dd81ba0dc25bdc7af18ea0c54232472995862d7423082270e512dd624688c7138e08a45ba4b79840e) (ReplayFast.packedGroup 6 0x2dac419885f11260d0c3fa89cb11863bd44228217018a06e43d382991582244a050c983024a02d425f8947014212662c68581024a05b62078333078a25044cc898f14f6016434987a102da0e7c20789631c4a1e2411789d90fea2ebc3dc823d10c60a7c18784608143251c20780a10667074418640a1816a049425f8947073e103c1e2811b12820284103899912ee1174076833312c6299c3c489d9113e28345d78ba1183208f424f86c70c9e36644d34333841e23f40a6814b009a336400682b502c60f6a050c941016a049425f8947078a15840508a7b00b21e84199816d926a08d411988fd02da0032199c69300b229ec1cf840f078a046c4b18a6706221e2424389d916fe2ebc38c8be281430f142b08941073e0d6408d898f091a0c4405089771a2e02e4419885f11261fd446183731a623bd4422821f018a06e40ec87a50eda0ba43ea40a18b6e083c47e800d009a01e411a80a11c0600c40f6808b09320ccc2838aee86230e7c207896314ce1e2411789d90fea0c4430944bf897e07444b8840f061912fe4a08971081e36b42d3859f0afe0f1408d8999131e0e7c103845d089625dc076820f11fa132425f8147126a33644d583331aaa0a842b4c689134d12fe47e804d097d13261078235097f1324006444b92c62664207839f1c4a12fc3c44249873e0d642b0840f078a046c22589770ec60922103c40f073e0d64103430d873e15a214ac68916d5092605c883310be2d7477a8461018a06e4187815102960a54076876d11be2104421884d122e0f2c3b882a30619081e103845d18d603ec48e8869107a21445ae80e30f4d081e1f08763081e0e7c1ac80b91066217c45c8b5d15863bd4698846101c6033c0ec8207109e213442189150c2609245d744bf881e0e7c22e80fd0bba15044ec889f141a2ebc5d083cf0e4e08f43af87610d8e0bdc3278d99097e262c117848d0cce1a64710431190761ee444d8863108a0c422d9c20504a108062df80810bc2080205cc3e10ec60d6420789d91096283430983cd190e1dcc05c85b314691e26419885f139634c406787889103038c24a8a6b118520c62f08b268f4f1d8c1f08ef516f22b0a304c4650c320bc4304432181c6125446189f70abd0c462308d3106420c44602810085a3033c49e42498f4e04041248c0484031c9c54182011062182c366846505a20cba100c5c50e4e2a0c440860b0401026e0ec846501361862461c0e31a1521160678cf08f4f1ecc3d587a50fca0404040807d19da39443af8a828f130fac1cf883310be272c3fa846101c60874190831113a51da6443870a8e531b344ee46d9845e199e35a8323152a30c22b9c5dd0b021e9a2a9c2590cc9145e1998a08824b04944d04131874a103c09888c28a2717742c38e0c82770f5409d83da897f30b436c888111d2145c3da4125824a260a244c84111be03b42bb445d9aca237a092c12512a50f4633c848d1b7a12f215ecd9d1ade1dc213ecbd30c2508066548464838b15042a2810082ef224c2ab4169923a212446f4125824a251c1d2840f03a215a20a2c58d164904ee0d7816882670ca43668c7d08c904c63b481330e662b92092c941128e04c409241338d9a19d41d3876914161e22098c5dd1332175c2448131134e04cc5e7898e826717742f083a5081e1634246867d12ae218442088751176245430988dd04860af2098c3a5081e2572092c94702760e94207811b135604944cc85810a8204c44d38681045204cc2588177028a2104422884713b2210c4df87bb111622fc42f891713c22e843b98727093e12943af87610d8e21c462686670f96076422e823d04f905161ac83a5081e184c46e80fb01fa08fc0a2417781c612544d24145874a08043d2832703b221b423284a51ba104ce2c083a509560f42098c581074a103c6868bd70266210c42f88931172245c25c4125874a103c1ac857312c61ca44bb820f027626ac05a8561024a269c34081450262263a0a2c125074a103c2c6848d0cfa05144ab849f10c2210443a88bb122a184c46e8243097e144a092c229074a103c5eb86710aa621044ab8124827702d437987a1027608a44cc858102ed04ee4618561134e04ec3798ded038a21844c789578b1a2dd20e2c329074a103c232898f038a255a3b4c843122e211443c82470cea1da41d3495d84520d641238bd70ce218bc4208845137e231c43c8b470ed2153c40142bd857a144a4abc58d12ad230e20786cd0e4e247448c884910f226e20bbc54106b20e9420783290cf6230c4da88170f72210c4518da116ce2d1c4db8243047e05dc6f489e892b3058c74a84ea92af19ec5ba848d0a3221d447684c30e1612f401e86d10d9a301a4a3c0b512e1230e45c88c31176283443488c70ee61c9c23287610da2076464081c50fa924f62a28b6c8e531d8c3b98729123920be24f8d6c8daf091c60846098136020c6c2882f065d15a61f680e10ad2118a115ca3b005e136209fc22b027d0af6304860708ca0c9c13782bc8d33171444045538ce22f5c3178841137e231c5a385530c85049620782470ce22f5c3178841108a211c4ec8843138e231c43c88bf10be245c63986430caa194c25c8699092204922dbc0e50b6d12e63b987270e621d7c3b086d70d9a31340e284b89277091c59b465f81c2272a305c1c51bc512264d080b512ce)) (q (ReplayFast.packedGroup 6 0x29b44bb8e2507d60eb44d5858f01b6028401a89530d1e0d0c059821706d208044b88a210f1203bc1788981062a1fa434c82ed11ba21044238843138e1fcc45f8917025a182400a8a83043e1eca18ac3ad01b6163c0eb89ab0d1e0d0c10b82f1144203bc55c812d0fd627641c2820504621e943d9880d0da50bc642f886313b21fbc1c2812d047a00cc14d420197ee38941a180db077622d43d08935121e269c01980570d5604b46e4898e81670eb44d5868f03ae29b44bb820f0b1e036c25c8971077622d4740808d001a02cc10082f110c2218c43389bf138e1fbc45f849906e90bc604083ad0972163c06d898105e20c541ba8833107628343f9889b117e1dc44a884bf0c110c560eb858f01b60eb43998771123a245448d87bf138e22fc24c4201875a163c06d83150bc213044c0832f105a13241ba883b117e080441844c98b1e1ce455788fb122a12545ac44b981b60eb45a28833141a199a18ac3ad01b61ebc3e987e310560cbc4c0886110c613044df87ef0bba2d141ba895106be040a01ac3ad03ae163c06d84b9062a260442f886110c628343f7812d006a08a44e38ca7137e1c641ba85c50e6623ec3b886d5110512e61d680db0b1e1d3426485e10452036c1d684c109711e260798a208983217c4308a0d137e2abc1ba44b9875a075c2c780db1a4e1e241ba88331076283444d88bf0ee61c9c65384b9025613023c4c58f0e660a545578a2b111e246c2e28cbc899308a41d680db0b1e1d340eb84c906b22d14419883b13b21fcc60f803502591d361938c4113aa2602264c3ad03ae163c06d87af099221844df829506e913261d687b50f5e075c2c780db13020a541ba8833107628343f988bf12a210b42e28a83099235bc31885538a8a23e214ac0db0e7223ec01a8495025a225457b4251814209444bb8d17081224bc1e789a084a326841288401081e104c20884cf01b61bcc050858f12e2154c3a6829512a51d360eb83ad0652379c52e8bef10c2218c10c89bf0fde31046d7455384a2103c20084130822133c4b886f30142115c2a9829587760a541ca8393134e03b411e86cd12a238f443c87f08aa7254c11483ad03ae163c06d867b13f200d401c87d50f5e23ec1ba883b1072226c4e68ca71901133e050892e84a3028449789a1079e2fdc050892f01b60eb42c781d7079e0fac3a684cf12e20d645108251123a21a441e87bf1092154c5a24251875a0d6443b899901b6075c2c78a2101e603bc3338b451a16087c3d287a90f6621b44068789134e23a442f886113b2271c1c2827d04a2263c34c8a83161123a640681d71ae61b4c3ea47898cda0e9c3c4875f0ec2128c4418a8302fe145445c86188f1314643668673074e34a4398875f0ec20c641968a1d0b8a2af465a466781b6075c2c78a2101e60d641d6883b0f72226c45f8863194e18242e28666899f0284379892f0e9a254c71283ad01b60eec14a89a70d9a19b43178789123a24643df887916262d0c32942958776097c3448da9052a133c3c04789875a075c2c780db0de60e9c3988be7116a0d04474821713da243c15c86ab0d7e13b46b88789139235ca474c3a70e6619b436683750f7223a418c8ca292231a24265474d875a163c06d83291302217c4308863141a26fc4e387ef188208a43a648e98d9a19b41d38d710a2a1d7c39787271dde39d4381484d81da2c5a309c89d107a2d122b9c7e30ae6171c30943cf83ae163c06d83ad1c4e357442f886110c61ccc39c835906ba0d7c50689bf138e1fbc1e7877315ee2b6c58985e1003e3222369c07f03ae163c55c812d0fd61fbc36988bd1506026a3f4c9bd065d1f86248855e8f4f171428a86188f431a2412f8bb48aa735cc232812d070a024c2a947898d9a35c439383190c0e35ea24ccb13093204b23a6cca706ea2cfc3998aaf0b8a1dc42f08d9c8e3326fc543460981b6329c0eb83ad191a20c439886088da71d7c4ec8a0d070a1dc436982508d331d7c20786d50ee22474434884917121192333c40f106620ec3dc89d9141a1fcc4318385025a11941768ab904de1f4c6b7882b0ee23674197420183ae1ee44318465107622fc4198a0d0b7e17142c787730e4e1d7c17882011439184e08182d186be0b42304c6090ee116de398875f115d154e00a82051691132625f83cf0ee2040c1788c04897f17143af8d6f15060bc43f48c8f0e4d126639c835d06be3bdc57b84950f4a1f143f0804500fa323c6f4445d8ec2176c3b9444b89ea13e4323442d8b1e036c0eb88310c2a2dec2ee87e3085a227461e8b3f020620ec3f98950885b20f43df8df50206254220ecd310839028605089ae883b302c6dc436f819e34ac4224333949e1fd2188c6890aa509262168ae4814302844d04207873e0fb423084630e92025c0c8c1bd016905fe36688d1141a361a0b6c23304b20a6a092c76307c21074488891d065a0c64434883d10a2118c1b9819101c2077206ec36f127102e64b7896b1aaa25a205ac7d50f5e37fc06e40a19306028405c816d024a01642d383c5016a25c44cc840f073e126422e8a9f01da05340bf814e82db169c2588125016a15840b68970817302844a3840f024a046c19980b90e9a081c54f84ab12ee0fdc22540b98b3e04941e283df128e12642b0840f06660e7c1ac80b50236263c4a0848d06220fdc4bb82490172) (ReplayFast.packedGroup 6 0x2fdc22c820f17d6133c2938121006627e42c2899919fa12a4006802509a504862d0868709b60b6c2548487133216140cd411f845219ec2098411081e100406d832905f62b6c08f8123106620e44678c750faa1eec4078c811b4233443b0854304a623ec47040cb9356254c01082fb006a115449785a5019604841ef83ed14ce2fdc68b81f1041e23f4098897106b20ca417d80350c0a05a409986b30d5a05743b08889042236845b3823f0066052407688df108226fc5a388c31db508461ac8813102a27644df88dd168e230c11f8eda82bb00d430282fb02661acc1948465045219ec1ac815d00fa2ae45b38813102a276450689bf118e237446f8773168e230c2a7823f019e23e43d58ce90fca178c080416990be218c4ec881711be2f745b34133845219ec1948465026605743978641118a276446e821111bd05761ac8c3903ba065c0c9816882670ca4232867b1572026460d8b668263083c47e81f10b4a0ef45c6815102be003402388b4824300d417d80cb1c3e218c40b8861137e169419482291b022d9c1bc89710066031407083bd02a207c44a040cb8b4a0ca4200840f12e20ef41c98395047a098c1308109020a36844f9800d0116205440b8047137e218c0a880cb01cf039c4a0411f90d20f4a07ac9bb031102ee0b1815f030d008617d80350c0a115401089531356269c19481310cea1b344b883bd060624bc4bb80db05ca299c1f68bf708ae094445a808d06ae1cbc39880f5048a02ec0e084651a5221942798dc681eb194c46d88d310d2206c4e38465050a048465a40bb865219d41ab87310e66137c06d86cd0faa1ed43d787f7116e05742b98375044e086416b80bb09f213c427a8705086223b42f389c7147102ee06d86cd01ea179c0998727123a245405d89c7023e323207accf901ea02ec44e4573906620ec506889b0e4e16dc2c285e686af1b341d38c9b123213cc3b4425181b61b3433a832905f600d430283570ebe1d8445a87a3115a02344468573048a1f540e081331a520684290859104a10d5e366867506520bec01a8605074e247448c88691036221c232870b038208a41ab4457804226ac4a989a7026225c422a83bd125e0ca417d830312ee0b945fb8a6707be1004208841317d605ec26784ed08ae2f9c6b744cf938213aa22bc4b1026225c419482fb060625dc172845517ee0fb406d8be7082610443668675065200d430287d50f6a229c45b88910a421c2c47588ed11a228344e38cb108ae178c31787dc88af173467c85e685cb1b3419482fb05ca11844ff8d4685cb036c366867506520bec200812318ea115c41c88870e0a1c2c27982e488af300c619412383a60ec401c88630fde205c645812285cb00d430282fb065219d436680db0822104c1148379137e0b921e9c83d076230cc6618ada86af19d41948ec7050e091401c803f16590b9640a88ed174e0a1c38580391659057e2e785d112b1008601089531356269c09889708043254c4d389ab08ae0bec01a80db06520c0c4bb86cd0cea046c22a86051a4e24fc31783d30452057c4c789630d561acc1ef8bf706ae00842b9823d048a35fc1c98401087626ec0458bd5011a003450c800f0ac231ec44787af0a420704694402186ae316c2d080bd001a00b4010802700560b9417382b5193a26ec0458c650a6a284426e874b0c550cbe33a832e824b0d6c204812488af254c17d8035125e26ac4d385a504520ca436689eb12ee133c63b89991d6e263c22b843b072608f42b9ce3d16de3682267c93f12c61154062815f17ee083c47e415f84520de441987b911a2218c5828c12821f043c0af44c98d220cec351808a85f70bec22a8e448983384c2ae42fb85f60e7c4b844bf8646356a17dc74f125e0e7401a876708aa0bec1b6c25f0b4a396452c8da912521a2425581f114c6016462281511b2e0a7c7118d9b0f0202bc38f42fb8e9e24bc01a836d073a12e4257898f053b1694349805916a208ac51d8e39053a00b417d8456897316940868bba8933234455b436d896212b43a7892f073a00d42d28e590932269c4d5836d133112662d28b1c88af168c4f9814b02a204243e1442d8a82160c771436d8b063adc1b687b6879f19bc75c4369931e160c2508ba51a6a195a197c2250d6a179218ac62f0ce231a201ac76708aa00d2178c50700610a565008aae84f71b7445a4277974a318c09442519a661192100c32d0a3e285c232401180221f3201ac0351305044650e84230c26329a059c7cb112100d64d08251099e0eb42c781d7135629b44bb8035079e100420789710166254c34783bb1d5222141ca80ed12a21fac3f687ef113e26fc4318c3b15b6119c5fa8111042e0c3c0458e67001902ce209840f075a163c06d80b31282171c52188610fda2f642b9895081670eb406d81d70e5a258c2088413081e163c059832718ea1ed414a8b5f06e609dc13d883310761ee445f8863033610b4248854b150635bc472403584a2133c0eb8a6d12ee26ac5fb8e25006a1004207845712e202cc4a9868f07763c32059c229081e25c40eb8a6d12ee2f9c1d6840f12e21044209840103ae163c06d8c750fc60a541ba8a2f0f6a163c06d83ad06ea20cc41d8839113e1fcc45f87bb12a238dc076839b047a09fc338842d107e17145418ba11ade18c42a98102806b2fdc12884cf03ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa760278a20850b0d7c1b7427d8ce21b5a13dc73f1741098e3a3893a84c316745a7425f8e8e3b9a129c22916c1094639e8ede848b013c48141138cee044a10cc743079d084602787fa840f3b4c25541dd8f2a2c520e6c04f1a85057e1fb815e83831d0c21641bd80ae24da0c8c743166d05fe1fb895882d3165c70e415d8f3628b20a0c1f91bb904ce02788de8263013c46e41258e6a1572067c0cf06be0dca090c32d039a119a01ac4551a2d00962c189cb13ee2c2a010c0350042009472c82fb0c0a24bc09085410b0a036c09989a7024a25c42078359026203dc59c8b9d1d8a1ddc4208631042104ce01a80210242150472c892f05f61814317813312e2103c1ac81311d8904ce72c892f01b604842c283bb1696263c2a08b0b1126128444f8b8109310496347879907762d2c2654025804a26aa05dc54d1395009601082fb006a18143b384550176046c01289a701b61a240928971081e057439787310ebe1d84122898f0b4204c44cc85ed0cfd04c61ac840f037a2e72092c68908aa0eec494825f072635fc33184010616022c376844f16d21a94353821702620f7c0928a6682632d043dc8863136211844b1830f07ee09ea092caad06820b8a012c0bb05f600d436680db026200944b8840f06b206440e08727173a247448c8999109221e446f8dd71661009601a80bb01b604c449f89630c5e19b4366811b00420bec3028455077600941ef8bf71a2e1ffc54e88b513760d04092840102660e9c39387330e621d7c3b085d7028220cc44988c511d60dd46ec82171e1608620a0c66d11a205fc609849f047a15d46338bd5143104ce336891902d221e44c78c130d2639b2092c8b506821ffc4dd8aad192e2fb44e0883511e1009601083bb006a036c098866d05f61814092813303ba2474012814083bb036c36683a70e4e1ccc398875f0bae30cc419883b02fe226c24f88af0aea16144cc41418cda247448c8169107a21e44c78adb18261a4c10b823d176904c6302857f0b423be43db898e824b0bec200841108260e4c11e8c1311b621a441e81308177008417d80350c0a1d9c22a8125125e269c2d283c50d120db44b881dd02820f7c5338bf71a2e2e5c0f888fd017507762078689078a16944ec8a0d11be2ebc076823d0cc6199436387270bae2dc42558059029e2a944f94141881e20cc42f89cb0fea2b343a4820708c6031410b830f065a06e40a8829903ba014c12e818f0115049601082fb006a181422a86490d9a19b449781250b4a0f1449f897712c605045fb894102661004207897109720e541c984af133203b411e829d06d109161ac80db0b22123433c8dd91102224c44e889913b220f44e6838706ea18fc077821f1da905761ac80210d120bec01a815d131e091448e8849167209f44cc424586b2036c17d80350c0a1dc43b986c70d9630244cc85410b0a03dc59c8777108208464e388ae82bb0d6406d84b10b22123433c81690ee21dcc36385d704220574113884109122ce44cc4227937e271c64942118cc21df4255836b091107063b0875f0e620d64317866d0d9a192406d82fb006a18142eb81bd1df226640e084b1042220cc42f8893118a23ac1ba8219040e1acc31e87a31156157210cc63f0e0a1c0c248832d19ad08464ec817f105e0e1a0e0c98f095a37642bd86ef112506f61ac80db0b0a03dc59c87771082271c2db419186b219b41d3891d123205a44248879131e0e1c59c8b310b4203b46ea899882d312342c880db123a245441e89c7118e376470a8739192505763be866082930d64619413195b630cc118821f11f636bc0988eea8283083c47e81f107ee02ee0a8804d01760032099c0e10246227448e83a70e661cc43af876106e61ee4431846108c60cb418c81bd143a12442e5855c824721a441e846108c60cb418c819081ff160c58540cb901e093a010c2fb006a1154010879912a6032c49781210ac2048c5a5868d0b4214cc66e83c7093e12bc07f822902661b1456d897707be299c5fb8a9d13762fe46e641338b0a1504419883b113e226c2b28c8d0bae188a091c0cb02f624ba090c6051df238744cc40cb92a600d401082fb019614cc2d28e1d0f321bcc22a8121095e192409183eb17ee345c51b81f10ffa18ac2da85d109d5048e5a583bd12e2103c299868d0b4a38744cc879913c220cc3dc89d9141a218c46e88df047a090c07e8df70cc61b1c37189f30ffa18ac2da85d709d62f0c3bc84ed0ba20c3c3af8761143a25040e6845e819700d40108953131e032c4b8840f0b4a3874255899905f6115433e848d0246299c5fb8d17041e04cc4d386811a0504ce207858305f6257468641238452278419988330c5e27644d388dd0d023a72065c5a51c3a26643cc80cb077a1a045cf89a6824314cc2d0868d1696134c26d81411b4e2ee43fe411f808e02c2065c5a5077a1d72012c30f0ef5008601089531356032c01280db1426258c19482fb006a1154693867b0452263c4f58977023e2fdc0998b6719a200cc01c8121024625c41ac8b471202307a099c2290cf6036c19482fb1026205440b8a0d137e231c6fa83750e661cdc1ae8771027e1ea43688b570263070466941238a6a22d208fce1f145e2b6a012c0cb1356254c010840912ee103c4b8840101b60ca4324803508aa349c33d898f0d0e168408f83df14ce) (ReplayFast.packedGroup 6 0x38cc3c38785037207242eb86df128215ec27585d10ffa263a1ddc97104be26621c5ce7b1b4d073602280db039a0a244308863137e1fbc24c81490d8a25c44bb82cf9342254c4a883bb01da29f2144c697134107361c580450be207341678289131e16bc1d8cd2712a50b3e2f886050ac23be415789e30f1e0b3a0e6c5f112e207340768b708737022c5488e5287171bcc022838b0f1a326406d89a10afe1d543a8859b03ae263c7458d27091a269c4a986f70c5e19bc43087ed08be04b418780330542085c68c438b8de61e4c2cb8c98870314dc57942fb975a0ec2179c22f16310bc62e287e0848b03b412242cd86b20d6c4b242ad808a2f044bb42378f0a0e2c62241d3835211220c7c58f0c2905f602b84d682f32b946898c488147191424a844c8103036c1ad8b6c808b008402289ae80ef08644c640458802115402283df17ee345c71289c107aa0f5c64b82b9056a058403c84eb011601240bd804b0a56125c164803102fa05e41668af080eb166c61284d50dd608dc109404980ee05e4178404581b601144b880490102075c4d080211e1210041d681b908b607244a08e330f0a1e1c2eb8075135606144a984bb009e15042b981d301462b5c17a818f10721eec6d0418f81b601144b880490102075c4d080211e1210041d681b908b607244a08e330f0a1e1c2eb80751356061424c8952830b16bc1dd8185134e1bd44c740a38042100404081d71e121e1c2eb89a1039225040248541008a25c425d80db075a013c08d83c90d8a0d6c4198b6d113e16f455a80ed055901d625d811b0dbe1b8427589a70ba21ff403a898f12a6070433b803f08b222a2040c0db075a012420084bb009e15042b9804512e201f44d5818f0102028c17c82ef05e629745f7846710c221a44df89c7019e30cc6538cb50e661cdc1ae89c5199e1f7a051c3ad00422b5c2138eed065a215c4308bef11f63512040c401097601144b880db004201242a0807d1356063c1d6804f0ae6268478487870bae17d469c80ed072a0e041dd82ef12a608a452e407d875a013c3c687870f0a175c36386e11a72269c076839507360eec11e8953093218bc33885508093100415781d7133201144b884bb01b60eb405189ab031e25dc040804900fa25043f685c71485020606d83ad01020bbc5f7846710c2218c4df87ef019e30cc093835d1911063e06d83ad08021b14641883b06521fcc4a9884d024d01260eb8971075a100401083c900fa1fb43f789bf138e218c619846719663bb439c830f0652258c56b8af712a60fdc64b8beb116a063c2438049170a0f541eb84cf11fe05e403b407d92e2008406d83ad0802164c0938ad701da0cb403e8ecb0729028e3c680a30b9a19343c387850ade254c2fb86df072a0bec275875b0a470d244b144bb8b1e161415744b787ae05841ea82b5011627042b68bf90a620b245774045875a1004010812b055e163c1d68021008a04ae0a48833113e27641ac8ccd1e12308a022c3ad02921ee4431883b117e226c3f9883311a20d64206840b0806008406d804f08020abc0eb8951194e2d7c233837d01261f4c3da888d116e17ac30b812b096e26ac3898329008912de3c684b70f09005e0eb883b117e226c3f9883301b60eb40108329002d12de36386f30dc2148c4d384b70976195a2f6c51f0c31179e2018970855b0e541cd83bb1a4a26ec15643058d4e0c1437545e591de1c1a2f1c67b09eb089413f444f92820bae2e889a0855f266427a89a0808b020c41087d911661ebc3e3812d194e005c2f582af1b12000402240178fb222cc653812d0bd6185c6c489f1002e156c398873505d501de03b890b170a140447843498a620d2422745cd8d1e0eec2dbcda30eb90bc60398049121608d41788aee87030dec4bb8ad707020234692808a8ae7068c2b945af8f1e0eec0c289108b270654387457b81fe35340e041858d2639aa03ac7930f0e17d4546868f07761d7430d83b1072a01d40608c6503090b3616680b0837b33742d081bc8ae706540cf8d38842b036c0a4858501ee085219dc33b0d1e1c922a7cf0112951536419889f10b90ec63c987870f0a17d430e42c58b72289200cc2c50586006403641038d4e16ba064c5d7156901f6010807d076200e421380c902062d9227ac78f151913c62eb885c876332fc4ea83b08207040c3d8885a89db33a432144df86ca0a9c558418b8316061c0398a80845b038c1168378899703842c944c1870a0e1c126824b169112e62c48a06852b03dc2c485dd052912661148b408913150478986c4852b359459c82951acd118e1b08b3888b31efc40d8c8b025103d603d80f488af18d4328444f8d7a1c92218c9e112023182216c4ad163906762d2804f014100860278020832f2664086892e8327064c0cb8733070d066650689d9033a066455783868827124435984c0879f15041e7412387da048a149c68b05250b2627282c8865f0c7c197420183b20802208c58d16a510263378cba86af0e7c1ab4303809e0c0a17dc3ab05f50b6e3a182da84fb1d1413e43d38b022f2213dc58104f509863458260879f1cac66a436f809e31ea164c08505910db633e895686d7160c3db4279876609e21b4c6731de50d5e02787c08023023c00843038b02291217dc3eb0e590b961fb8bd485c70eac5be42db8cde188216bc66d1d5d)) (q (ReplayFast.packedGroup 6 0x269a362cdd3134d1b0e68189a68d7f34444d346b999ca269a342c685134d1a9e5e889a68d472b2c4d34699971e269a34bca57134d097612e89a684b309644d344a98952269a34ac6e3134d197632e89a68d171ba44d346898dce269a343c6490d29196e32d89a68d07192441b46818d16269a33fc687134d19d634189a68cd319244f342678c92099a333c6490dd509a632482688ccb19a44d346638cc6269a330c665134d196633089a68caf1b844d344af8c9212ba256c6490959193634089a68c7b10bc3c2463587ce197a01fc03f180102de2438033016d18a63c287870c522e6c1ea462980160b141eb4337866e19622e4c30b0de1170602c810d0c42292c02841cf893610a41f98c5f07a906fe28c85c10a2617742e48617039e06fc6ce82270e1504e602881391495061e0c3847b035a2ec2311cd9d044e1c12310c59d17551876242847f068a293230dc3b71921184e2148d0480930fe452683ad00910cf61fa861303e637cc526833c8c2711fc242860986a229322f5c3c308ad0a4653a82908bc714dc04386910e4638fc1c04223863e088a011c023016117463b18a228b9b03cc0dd8126853b0a74618433d867a11f22d9c5c715fd16be2428cf308fd122644b84888afb07441f684668ae71e443c3456d8b4e0f1402c8e0288c3206c434846104fe0a1c17ac19505ea311a284c5670aca03c428d40a1809e15d456885f7014100a60148509093909b607b80db06b2013c449889d13b2227c41e87bf130a0e245d283750252049c2c982f50752005404889f101061284408826c8aab013c1ad876311f1154608385788a63121423e81f9149914ae3b183cd1562054c0aa8c208a2f38a4717450187861e6c3ae8d0502720424564848289ef12840bc44578d1a298a1c2c3a108ad04061c48385033e0402276c6b9058e13dc323426d84da16ca26bc76319bd13161de810d14f91306317848d0cfa2c8456f44bb8cee06445b782828973085c1178a3105410b2e1eb82cb07b912de548839b0f0e12d60d883d68933013c317867113b631ca24bc0a7010e14dc5804489917a12e222dcc6f01fd116611e8785080204c222bcb47107227343dd867d045218bc2818adf096a190a226ca4f06ed10b61de859f0eba1a04346842c884f0cac18b8a1c877714dc39143ad88563afa1c7c6c908ad0d261ad822f07ca0dc217dc0d51cbd0b3e010801712610abe1bb88c90e6e3bfa156c4e509d21b0a14ec8cb01fd0a6e2b3856501fa20fa149c31f0bc50a264688a0d1c9634741d342278ede1c9c1778d6e837b04640a041458cf207442e381bd02890816753814c83af100c67041cd887e10a40e4c9af0042260a0d0c1a1026505a60fd80510141057e114828681eb2da453f829881af08bc3fa407d846237ea00bc021135e0eb400b40758b8a16fc2aa84ec809327bc04540458aee13142be401780fa0f7c08d803514ce0fb44a0801712a6349c4c78075008a10fc45a8a9d17da325c5d984cf0096045c24b852b14fa1d54767404580ea266400b89531a4e263c06d804508aa046c0248751121901d603e801712a6349c4c780db07da2504533803507be01142cd8049087e1ffc45a8bed192e133c02584b700e901260278455023625c414d8359168e26ac4198839065219ec4ec87bb19a2307c01c8b66802f036c03e83ed1282299c01a83df008a0084024897106b2005c4cc85410b0a03dc59c8b9d053a21042eb81d7138e26847848dd919f21e1c4c785bd0882168460b401780fa0f7c01a8a6707da2504024897106b2036c02780450236005c349859b01ae11045488289011a015c14989a1042e08d411581d70b1e2d14254829d106620ec41c89a701da276444d89cd040a130464c84950cda2c3206bcc9707aa0f5c11a82b502c20a4c04540178ac201f41ef803514ce0fb44a0804912e20d6406d80450236263c2c8848d039a2a44046834102d226ac33c80f51342075c14e815f10c221043f689810262035c18c801704122d220afc0db138e231c1138e1481eb083c3c785f11e0e057c07a800c82d3083c37981690d1e1e344d083491932075c3aa8e8b053a3a0425680ed039200320e6c59100fa0f7c01a8a6707da2504024897101b60114010811b192e0f5415789c107ae003c11a82a3056a0ae40eb84eb02c2373c14e808b135603cc077808d002e07344c0429b8f1a1a345b1429380ae0d044f6829b05420a4c4f342898b361e3c29a85f1137618aa03ac52b092e01d2102cd91192d012621f88b5153a27045f68c9707ae012427541cd90be218443389d9137e271c45f8131168a329c6c482051161005e0eb858f01b6011414e80ef01e60d6418c80170f5e2d144618dfa839315f42fb817e82bf08d403c851713760b7417382b90d7e14042e888f10c5217d404540f582c6057c5d9817f088203d20dec41111750616363827c80fb01f408ec021135d01f61d681cd008a036c1dd807d05122684430886303ae26fc3f782ad09320b3a03ec1cd133216142a0807d135601141dd80db009e18140c28953065219ec1148499106620ec41c87b9113e226c3dd89cd10c60a1c652845f023a07244578ab480fb01140e683bb01b626642a08585037a26840eb807d087e0ab20dec99902360bec1c784af134e109c21f8977091206f44c744278b0a15043c680db00fa) (ReplayFast.packedGroup 6 0x1dc414b88f180a61d5e5db8a6e827b0ee409e8bb708de014c3ab413d87722bec084813d17621d5e3ab82a091d3265c725899a91cb2c444a048e187ca2cba13cc27900a61afa46fc0e1053909e62b4827891bb0bcc4b1477b87720a5c1c780530ef507a60fd81e90115074e3c18787175a2a4418581d28f3f07ec29a862a8ed70fdc0728bb31522110422181ed05c91c0e12c882e8c9720bc3818567847a03b446045498a9203ec2b34615941a18542528d0710da1d7c45646158ed623e4325869d1a2a1292259c85d125d09b619c8050813302642a08557096609b204cc0990c2906fe0df81db1b11192e506889f0bba1cd42b2872f0c96341a04cc0990c210c9e3cf81fd0905077e01e832702bd04a609381df0251203e33f880e919735f4388c5a50eb91b6e2c6871087a3150425083d089170ecc759848a8c3b1b6c38341258f3a187206fc0df092a049409f48c1809e2d6a45bc5330b4218b2459cbb7178a3aaa30fc79f0c3d05a6310810d02d2291a458c25d14d122be4e388c71a01043e08280e51982043c04541d783ae240456144fd89b613f426c48ab8be2229e2cb8574906f1a3441b46df9d26332424d44978dbe33ac2fa849683eb07d40454895949a0f52448c78f0d9217fa2f1c34f0bc5064613f8b6f0321223634985a10eb922265d8848282ab05540ab89c4880f101c697434386862bca442c2e705be027c52f44b589522ef224bcbf90e4107ae0f581ff0115016e29984d309b6125c02d42bb8c9a1e6c1e083b70786192429984150c5618b42da82bb1786180c5268473096921de1ac804f1452354a30fc5390c3e1dea30dc3f90c35099e5ff826690cf17c43c348658b4e19fc26e461d87e6187423e81ff1499217e08683b503fa053c329c055176e2c1a281c5b90c0110563cf81ff03d6140a1d3c1c314390856027835b06e620cc4ec8417143e2ce410a89fd082a077e04881de81730d6c02783e701c20ddc419883b11a2283444d83d30ab2249c4cb873507861b3432984d7074e08f458180b890b72edc16948578d8e135a426c1ff176d211e20d8c870a3212f4261803d180d0d560708932811302241aa44d58a6a135204bc81b0f7e00e4094812d01da025c59e8396907f17c467548378a661c9234ac5f10f05140e0458ac90d2a1c8a14dc6710a0504ae1d1812a84db1d1c14d4195874609b20c9c19503250e261d28388807f19dc01f42958e8e0a520ccc74103310e3e1df838e8fbb10bc3ee48358e863b8a179c6b505e508561d182148ff70edc3fd47a18b3a1e8226bc74109ad17463a085d08b830ed42e045af876616ba40cc3a31309035e1f580d68c0b0eac40c4149874605222f5c79b0bd505a604381688ba718142e945a98c0a16a229dc6050a7514fe302853e8c03181430045ff8c0a17fa315c62b1341189631289a08c4f189c4d0462d8c5a26820fdc1fb134107fe0ff89a083cb07944d041e983d226820f5c1eb1341173e2e789a083fb07f44d045998b3226822d1c5a31341187e30f89a08a7314e44d045358a6a2682299c533134117ce2f989a08beb17d44d045ef8bde26822f8c5f1134114b629689a08a4f149c4d047938f2626820f8c1f1134107d60fa89a08f3f1e7c4d047998f3226822d2c5a513411e763ce89a08f2f1e5c4d045978b2e26820fbc1f7134120be25486608c9319fc2cd86488b4316844d0482d8c9a1e343628dad0eb911663c6864d0cae1164331482b93c231e413e480f87861e44531480d920a25da3ffc9771032254a3fec5931c9d1d461f987508f2b0ef40a8477393c220e43dd883313b208a431787950ce21dcc19947958c5e08a433b848d066507763ca81dc8c9312a4361800b0c911fee3c8843509050e3e028825b15ea292a065c62f0ce60e3c58d865111060bdc06547f7842e38e23f8ce5505210eb61f983ac8fdf0f0424247dd8f2a39543ee86288fd3099c1c947e182c2022a0eec1dd08fa07e453a46d795921b5a3efc1f90d7d1f766f988c08fa7141427f84dc8f9718bc36247c1877e2e0a3dbc3c30eba36b433047b38cae1e123d8c22518611e8e0f38ac88f4312a42a8478f8cae1e0a3c4c053029d071e0968129038e2d223c0c35b07ce0dc23beca4d07ad1dee5db84828eef0fbc69f4773892a024a27ac31f09e91dc61df846f1c0e2ec23b4c3e706ed097e20c825e8eb73bc44694389848e2b945138ec6833f12843a18ba51d1e2c7a049c24707420d64027838918c2067c5708d5305de024c7514503848e18bc1d08359009e036c1088b450a062f3407b80f3106620e425188d10f7621c47008d5300721ed23a8c61d0a62079c59a413b80160adc107813a8d830afc360452b87d214aa3a7c3ef1d811a460698d3682fb1a4429b817c8c9327442bc45c98c9217220e7c649039d178e32485e2892f192424b43058c920c123a6ce63134d08de11b89a68e973a6c4d347459656269a396c7a1134d05b60b689a686230c444d340dd8c920372109c64904250aae15589a68e5719244b6471f8c9226a2063c0c7134d1c4e49189a68e1f2dcc4d3426184c2269a13cc279134d1c2e3248c5e8e072f7c4d346f1988a269a377c911134d1bb673f89a68dd72a5c4d346e9972e269a373cd97134d1b8e74589a68dc324a44d346dd986e269a36bcdf1134d1b5660489a68da731544d346c99bd6))) (q (q (ReplayFast.packedGroup 6 0x6e42eb809d81da34e2040c01f128201dc49780d30dc21d0c040862f0cda1bd44c786fd111a18ec1e98dbb12ee224c4d788d10dbd02063ce87910b12072c4d780278bba171c50a83d2803f01dc4978455047625dc013874301022904381879d1cca26bc2c487630bba3554658898f123a245448d86fd107a222c45f8ab5196e150407889c706b6036c57b880306ea329c00f4081804e08ec4bb816f00ee24bc23b8081069a26ac06d80b8810305bc23b83df004e1d0c11d897700ee24bc22a80811cae1e743c88e65135e00dc36687630bba1dbc48e883d198d02061ad83df0e8610d44d78763045e18bc2a080db151e2022013c0770ac215a4759802707f202043968e83047102062348744804f3acc11d897700ee24bc2b0845514820274381879d1cca0cfc237847906960ce44d780370b1239241cc8e3b004e16f42a08080872f18bc4028cb0813b290403b85691d660e4c633829f072e11c45db80c1013a060a31dc35b07ce39ba311c623052a25c2311cdbb09150a5606d85dd0a821cfc2c7829501ee21741ac8195143e108469c88a511460dd42ad8cb51926329c0ea8887122e18ec311471f907a1efc5a2871f02591dde391871d0a762aac04380a904d329cc1344577802e247a227c44f09d5125e3cb8577092e1e1a3b8c5df18b11b8e0f4862a821b04341da82d319b605a402a8bb68c2b1774506889f1a0e1a0439387330e6218542b2463786c2106455842418c6e090470546678e86128444f88d11a1207021c7c667036a0e3a2ffc1b519b514ae29585fe8daf1e343268e550d921b5c3714347868e258a141c78d0cae1b1414187828b3b1504246867d0c5e12843a1859c87e70fcc4b144d98bae16f431344978bea2ec200ac01519d1079e04281e7036a145a056c6bb092d02663a38098805b136c51d84d9015a00b23b4c44107a90bf6372872305fa1e12300c4e90c011d5e3cd8f048e3f00cc4fa41878f3a061a381c3c10f22379474846a58c5e123424883ce8a8f034c3bb4525913e151c47c85b1106902ce29280b3008107d6405887903e916b62d686188d03176c6b445ad8b5a185a339c5bf0aad093e2ab85450a8627120fac24f00821f2440841e583ca07d2312c325157d17b611786468b73329c4e240f38386108407945538832056c55043878b4607f40a841b18b7206c42ff41d98c5a1dfc31241a58f2620fa0ccc40d070d04860ec85ec81e703cc0cc85e1034902d641e886907da048c0908749081a02d2141c5f10955004e009801d05050d8e1b18c4e88670d8c2a9418783ee1212014c02909b903a60fe85a310be11fc242843508662edc057879f1d7a18b2013c47b00ee061c5d880e9004e32b2264ceb30d02132232ac23d18223aca127c6510caa0bdc1274213887e084a310c6810e0517a62e380d519f517060ca8dd88b5f0f04758459d993e07042eb87830d8e35d432886071b7d04f61b0813c8aef1e5c0f584828a5713a4333401f803e2d32281c7230e4a1a942e444c9876610cc5db8bb1172112fe41d88391136273470a4239967608e21c8c3d301c229821c7c4e90bfd00b6016815084f30544054862c84db127c6d98ba484333adc10c82171c1d06be35a8e4d147a12fa0b5c8ad0bd1054e0be802f0991043e0ab81531439030e4cc859f13320ee40868a55021e00340618afd129e3acc2568b1c81870ee40268621018600ac5838a491c71043e4cc804f021a0ee45fd810f00b216740b485770efe29ea087c99907722c8c75984ad1551030e1dc810d14aa043c0068b2317f631dc12d8eb30b3a12b4061410f821a0ee4026859f0299030e1dc8c770b32043408780c31d3206bc2dc850314fa05aa12bc4af1d6508ae29d87208283013473c41398866381a05cc35b11c101de03b80b9131d01de03b827900b2170434985a7095e08aa06ec35b0ed102e61dc80b9021a292c06e80510a5502e605c8109028204e413c8bb10ff61c7c2bf80ed00ee085c4cc84a1174a3a3c74b414191e205040fc87568283095c13680770772054406280b902122ec410b827902361fec0a08eb71335050614581410bba265a145cd55133109b61dc8dc284af0ee40a880770056031405c810504f2046c3ce85af01d6060431385d7028315ec0cb40b98772292c02880dd029e15fc06e80b90b49037603b83b90516014c5db83988173292c02883b904f2051c06280b9069a1a3c14f823d0432266205cc0dd07720e5c11e80b881bb10d468240b9818a0ee4538897714aa09e405c8219133502e613c84b111fa03742e3871f018a1d8c05c84a10bba353a06ec0dd128502e62e380770962085c13c811b132e266c33980b880ef09e41dc877104da1dec11e8257072223c40a78147018a01dc0a0838f0f1223f449c85a511d22fcc469478987720e4413688f10a57167c0a7438f8b4e277a0a0c3b911e20d3434782a080ef09b41c883b911e2053c03b85a4827b137c2954077827a29ec1c783910ef608f409e826d0b5e09e41dc8789176e11a402981410542031434780768f132bec1c8c77b04b604f41c8477b827a09b42d783b90ef62ec42348e06872304241c88ad901150e3e3b88279077236ec4d7426d84da0e3a3b8c13d170e10d456c413d8f2226bc3ce813d0ee2096c0288789133209e422a83b91b7639923c4c3b9021a1e2445947718772) (ReplayFast.packedGroup 6 0x227c24684a11d6e160c2a081c10b4a12f4303840880170a4408980a9092e09ac3c6800b1241044e08b84b1015212ac24b86c50f1a06440898f01124d044e3c680a9092e12c425586c5022e06441c280c5022603b41d08229098203840198a791271064612383a106b219f4114826309ee064446d8401061e20f423e83df13c1045e25880a90956125c362867d045211543b386f3073a0f0c08b8359048e044c148892704c613dc0c884bb01fa236c177803d107a10941a48330852302a46938496822f0f0c1db80a9092e349c49040a98ab21e341a683c10b5e1a3c2b98e55052215fc2cf81170cde021416c848d125e036c13480a9014a0cec0ae84830d560f7c21784bf059a30ca134c269053d125e258878d12a60d341e085af0d1e15cc72a8e430cde123424b85a90d060e022d4c0850cde12c43c685a9124e14e425986ab0675125e1e0878d1caa0d3472180850b5e15fc08d80db05b216a424b81eb0a7210bc0ae833b12ee0f7c35584bf198d170638a850088e311c474b458b8b1615042e045598f1a1bcc2ac85ff8b3e326214dc229053516de2cd87568ae71e3432686d70eb91566497878d08d515161e1882d0d1e1a0a1c0c78d1caa0aae1e1857284cf1b1415584aa822f10d41db85b6801705f421a83b70956294436286e50016336c08b85ff0f0d002e00587e882fb10d41db84570eae34143c38da30dae17fc1c98e5504cd054e042838102fa054c73945038a06120a066c545019a1562352cd0709ae25aa244c48919f1093e24a86a4830b1e343468537055606143914075994a191c58686430d6601d4319824e81b3125406c8b0c82ef1504317848d0cce05da3f3c5a10ead116e246845a86230c444b147dd9c22258a0a0c14112c51f6e7568962857f0afc724476b8ed6258a092c12512c502b6056896286870d0c4b1461b8c36258a3e4c88512c5022615f80888ea31d444b147a7857e1f7209dc13b12c50b2e16589628f2f242c4b1479397da258a0b6c16d12c51ba63748962809301244b14337866e258a0e7c1cf12c518a615f86288bf317e44b143ad875a258a156c2bf055903d607a89628317062c4b147919d2a258a081c2bf02051e2649a896285cb0b944b1417f82fe258a3bfcb8d12c5083e10789628ef71fe44b142c98592258a3adce8112c51d3664b89628e7f241c4b1473b966a258a286c50d12c51cb648489628e072e644b146e397f2258a370cbeb12c51b7e5c589628d7b2b8c4b146bb93ca258a34cca8b12c519d645a89628c470afc3f3407380e6258a038c07112c50cd619a896285730ae44b1407980f2258a15bc2b712c50cfe19f896286a70afc1a942e185c2258a03dc07b12c50b7e16f896285cf0b9c4b143fd857e0ff230fc6bb12c50ffe35e8962846b08d44b142338466258a1a0c34112c50d161a2896287f30fe44b143f787ee258a1fdc2bf07fd0c7615f83fa807300e418e453d8b4a18ac31384ff0a79178e0f780e50b3e041c0a542f98eb6392a16ec8d51c950ad615a896283470bdc17c81308343068c0d0427d85ba258a05ec14f017a0542009c24704fa08a446d883d1092206c5a380130125076e0ed87a68ae70144241433181060cc22b2c73b0ac9159e18f8d5a8a93038c671453f8d6a307228dcbb708f912ce31784b289fb0bcc4e7834889a30f944fd44158a6619d420a44b3963e11c633388c484eb14dc02a84dc84e714cc371423b8b9e113a11cc67d04d6091c027823904ea09cc335823d0cc2127c11d898f02360dec234c64913310d2e167898284730d2c3358247047a08e4010867b125a260c73287b684730d2c11c867b13590d2e11c81c9047a091c335879b0f6e24ba19ccdcb0c550c4620084191d5a11f213bc74104f6152428d42398cfa19ec123866b047a08e434c89aa847703dc06d858504ed08e63a6898c8257166c254867f0d2e159c33040f1931e03c44d585190ac212ac18885dd0b0e0f0400f8e2b12e2150433c848d1c4216f42e389410256271c46380ff018a08ec17d81ef1b8208e217dc0db125d08ee1fc88dc847307bc2c38cc1028e00cc02684c3001a21cc5068e7712ee29341fa8bb28257171c4a08587114221d455a84b3098603b40f788fd09a103c64c780f10bba158425583c1003e38ac4b8879b069a16bc342865906b216a43638051090a120c1ef8401025624543bc876312ee3ab44828963128208bc1c8412b891a15041e0801f12e20d642c385611c56271c07f8b110aae19cc42280e31282171467489051a46200a078c5690d1e35544d5409d8bba02744c783c1003e25c42b0811b10ba16a445285af0eba21e44d58b330ad102762b083c1003e38ac4b8869314f61d7449786fd0afe03dc04e85dd156a22a43df884905f62a844068940813b0f04349875d0afe29ec497801f12e226bc095819507be0f4c38189408103158425784550f361e743c88e65135e35544c786930102169c02c802d09b613f429f4081803e25c449786fd0c4628144bb401f810201dc497801f01a22502040c01f0dc21d0c4a08077125e115406980811cca26ac3ae834d05b215fc317854101e226bc04e85dd0b42187c4c787250cde1f6a04ec077125e007c37087431282034c22a80811cca26ac1a682d90eba15fc2a080f10af6263c2f1888d176e072c04e839481e310d460a857319b6)) (q (ReplayFast.packedGroup 6 0x242508c710cee25cc1de8112806b263c005c0090bd6115c4c183bd004225ca004c09f0de61e34014809f001600243c685610b0212ac3e586c5006a0f144c7848d0cde12840c88667042e08bc43985950f1100d6005856109561b14004878d0b02263c2ce8952805317fc4cc400b8016260c02280290a5214dc346800b13061e3422b8a7b077a02840558977006a029404586e51a4a0cdc33186ab0151029636480ad036e02943c140ad8d9202943c240a18f1a115c1ce83bd14f600a42948537014225dc055ca9107362fa405640a1845e002c4c18ac3106627644a9897103ae1162014c68d0016260c3c68029014202ac1f1809f08ae29ec1de82fd01160d4c3648723014b1b1c05240ab8016260c022878d00522a443d9839b0f0e17f4257868d05fa02840058a7b0b4e0d4c26d838b09a50286014878d0142187c1ff80ab15220e6c056c7870bf613aa055c0a10d5600a4346800b13061e344bb809f14f60bf404586c901530b8c4a940a18016260c3c680a108ae0112050c68d0f1a1c9438d86c70686031c014800b00960ef40508d17014b254c415897081431b8c54884b705961e1c1fb8167058900a601485a7013f002c025c983008b005c4974029810a021c34680090016260c3c6804500521e1c02587c300ae029c0568b630e4a10fc35582e312ed012e3c680090d1a021402286f3013d00a63c6868d0052029405580a909ba1c8c39285f70a0e05ca014c78d00121a3404280450016260c05087230e4a1b1c355804b093e00a424c80ac805300a405840ad810a021c3e180570aed012e26d84d3009639ca050c78d00121a3404280450de6029c04fc4db193212ba009c6710025011632b86d50d4e031c77288908013002c3c6809f0d1a1684299875d05fa002405080450be217bc054862d17860d3c05383c709b612bc32b82368153029405584db095e1a9a022c78d0016027c2d085330d1a0bf4050808500121d743c787870c562924052883709b6137473984af008a001c1c681148143022c2fa81d30c5500263c6809f0d1a14cc17e85a10012028404585f504e5028602a879f09b617c425740098f1a027c34685a10eba0ef453d85330016195c37887b30d4e1b246928265149211241cd87c3001218b413a87d30939027e005898301660284141809f015209ac1e3843f12ee181441c89cd04523a5c056409f8166002c4c18229022e027c4bb86051072273474b409f801602843c68be9015202cc3c385ef09d6219c13583c701820f7c3aa809e81830f5c0608212813f1e3400580a9073a02cc05088670f0a1e1c2fa81170dca022c29c86c70ce208a40bb862d013e07940a983fe82ef02a4005878d0f0a1b943c385f501160bac3a9852302a70fec314409f8c5e013c31681e5013e143c2438643118a233c468883d0ca20de4250892701a624e208bc00b0142260c056c0171249028605980a900161e341de85a5050602b40508be910ce1e143c386c70dca17bc2fa81e9011614e431684eb045218bc33b82eb17ee20ac0a9896a8143100405985a5050602b4256878d01520ef41ce800b1306028408b81a512e20d6427b89988143100405085ef0f061b940f486270c56173c29c8bf7152225dc33b862f0c0a10c4419866712d5045e08b852d09d5045e05685a505061e3405483bd01660e740058983022e07a4524830b0ea61c8a08bc40103b218ac2f886770c5e08a408b896b09d60bac0a9c35508b5045e1ac843109ee33bc17584ea815b1694141878d01520ef408d80b3073a002c4c18969045219c40eb801312ee1b1c3c187850bde1004548843103f614e41f583ed03b202b422740b38152002c4c18017016625241e2892481670a0c054800b1306005c25680b3022e0f14455894a822f22ac49340b38de6002c4c1878d0c5e19bc2388017046219bc246862f0b0612840bb8667096613e44398ab3016612f2054c78d01521d743478953131e0a0c25688ab1332002c4c1878d01520a0c3ae8017125e19ac089c229032102a60058983002e1694497400b80161e3472a80a90d8e195c0a9835115920d3453a87f10f0e2b542fa81b51a0a044c2f5818508fe0f7c4b881790742045a0c2c1130bd602a40a9878d06a229d45648787036a34142fa87f1069a0d1c32b86c700160e7423987a7030a07744a2418592ee0f9408b81799296333448f41538016263c0bc80a90cae39543c681850b6e390c257815312a506160bc817d8782254a0bcc0a90f1a09ac089817d02f20e740c241dd8f1a09ac0be8970830b195c363800b022e25c20bcc1131caa1e34135817d0d1a02a432b8e430a6e1c943558c73118a23440c28970822f19c414d80128227002c4c740a99caa002c3c6863d14a21e144bb8401087229d4564811712d202a41b085390e461c84347864d0d562524089839d15ca0b544204113801625241b0811281531e343c28a7508722b2408b8a51001602a44a483c10d1e1ddc2b940a98f1a1e1453a84391592045c13580a90ab2099a08bc68d077502a63c6878514a2002c4b480a905362492089cc61108226fc1d0826b00161e342ac89e1069205e44c383e70d76314a054c4391592100400585eb078620b42a281dd12d225241ef8430801712c405484ab092e08a433e86c5022e044c005819112d610d42e0838083233a5c466887b118a) (ReplayFast.packedGroup 6 0x7f4027800900ee0cfc446856912e21af424284830622263c31786cd0a7a0f7c23b848d0bae06dc07087790116113448e891505d208c410f8851118e0d9c31b8b1f0d3600120c2c1f1128103a64d7822f0b4a00844c183c303fa1e743ae80e90cfe15a44c78953091a0bcc46788cd107a226c09c8971023b1afc387811d133104e65a389e1018a0f7c0a888d7029503a64d7802113060f0c2d2879d0eba07f4117804f00121b3475288c5119e2344506883d1662127c074898f0d0e3adc03b899912e215d41ac85d70be62ec4242848307be10041bb8779018a1d8c3b6842b12ed03a62d289af0042260c1e1879d0d6a1d7433586cd1d4a232447788c511a20be411e81fd0d26254c18f82510e0e25c428880e910be126c09c862b0c5a0ff42e7860282fb271c1e9899882f7014c05e86fe82f30a2c4c74177806a25c2009c3a1002505ce1948243081604c45138da080b70f0402d41678b9a02cc0e38def13e105760ea8def0259054e69887ae8293014405e4143801226aa09bc2ef15ad04960f481510296014c567411d8a82160c14e8557018a16f413c41178b0e35aa035c31f044201aa08ac1f71281044e497899908c625da063c97704521e02059c1a30e0a0bb41778130815718843d0800c8153020c47340a5881a287204ec07d0f5d016e19f8124807f19e44a440358fbe1cb2014c3c30b4e1afc0fc84c6803b11742ed8b550845002e2a68148801302cc0048029003a0edc00589711a9600a400e83c10f3611ac4cc400b82fa0072004c09d001200fc4a94009801614cc2d0868d001202cc1a38799082a0ce401a403f801202cc1a38799001620dc34685330e461b1c355809d00b6127c24c400b813a00a43cc846b005202cc00e83b7013a12ac2a7800b1a4e08a43a98969053603dc330823d0421002e4a2858b129100260058009069602740148799014a00fc346805b08d612ba01fc0a5003a0edc01480a9007e0a6c4b4403f803a0edc4b880a9014a00741178029073a00fc40a89bf003a0d64014839d01b60dd2054c09d12a50296052809d02f600a2052c01d076e0274014800b001219242d082bb12e225dc4d78999057e097a01ac00900160b3c4c184150069027600e800b00120f041a5405b8f32002c00485a100b500d63cc88b6803f036c1d18214803b007404e898f006a260c3cd800b003e16bc1d8892e803f007c0058136803f00742cb8035130602944cc801f12a5029600e85970016027e49789710b16266204ec0350fce260a00ec029003a02a401a89830f36002c4a9868f05b20d3404e89990b6e263c06d809f07be02944b886ef116602ac46788cd107a226c1b987391bb102ae3798b1f1d2e1aac4eb84b8814b12341ef86f71082036c2c78359029220cc41d88391096226c4e68dd91d3e329c17887310e6a250423b8905045e25dc2a98644813f00a401a89830f3600744a9868f015202744cc80db0b6e263c1a6800b05b2163c0ae847d0372029404f86ef0d0a25c46f9871f12b62502052c0db0b1e233c466871f113625c474f8a411281027e58f8e970d56085c11787c88053002c497401d801624bc01a89831a4e00742db898e803b349c05480351306013c1d789990b1217746a5854101b625c400e8941039618ec7818d38803b15041d7803513061e6c19e861b12ee2bac1ad8763106620f44408809113e18bc31985088017007434783c500160dec00486f3015200844c1879b0bd616bc1a685a5013e0aac05280f100510296028834d04d2140c029853b09ce172438e409f803a1e6c2d785a5069a17ac34783c500160dec04f8483028622c45528776813f00743cd85af0b4a0d342f5868f078a002c1bd830706161ddc3db401d801200742f581c8812327843dc886310721eec41989d9074a04c422f82390486057c04887d480bf03f40cc401d80120294005837b00121bcc00e80b300be25dc5ed898f0052254c4d7809f0c9a1edc11e83a106da02864208d3c80bf02cc1e1801d00160cf402f80ab0c1214c202fc3df12a6278441d889b11ca263a00ec009003a072201ac009023900762d2800b06f600241e181fd0eba19340508327003a14e45f0862b0c5a0cf42da89c30baa17245f2401d8de60f0c2d2875d01420c9c0fe80ad00160dec28b801d0bfe046200ec00700be02f2005c01d0f3216940058035078616bc3ae80a1064e031c00e85a50f32002c01a83c303fa16bc3ae80a1064e02b400485390c5618b42da8603085a25c2063cbb712e102b604281b30a2d02860fe8ac90e2e079c3154035803a1e640058009130600844b980a113220ef401a866b0d1e19340898954803b002400e81c8806b0ef40ce875c803b007432680090f3617ac1e1875d1b5a013c32c86c712e201dc2808401085225dc0568035135d02b63cd86f3005100d63b185dd131e1de44a9836d1229007608d8009006a02b44bb80b30f3617ac1e180c112e61cac4b489450ec618bc33785af0afe167c4b5848d0a8217742508191038215ec2b2801d114a0d940fa40c180ee254a059c009039102b600481c912e201dc214879b07861d442f5849b14e21c2c084810515920aac043830915321394156822a815711fc3d18530815300244d74035801200d4052c79b0391027e2c38ecc806b1bcc01a809f005102860048973085a266a04fc58d009e)))) (q (q (q (ReplayFast.packedGroup 6 0xfb44a083eb0f26000c0e68970800711541f583ed1282345c10784e709d205fc006807905720f7c022879102c203ac4a98229000623f436f80870fba26ac3c9840106f60d6422882650712174c38986891df61bc40bb84aa80070fb44a083eb08aa345c022879315220122000c00103ba2182000c00907d60d6400184030816103400089bf019e26ac77687ae800700244d889aa800300244d5832307d6119c2058359081a3bb43d780cf1072209c41d889b106623b46af87b50faa1f3c05d897700420004117835907d6102c2068eed0f5e033c41c88271076226c1918d5f08ce1ed43ea87cf0176207453b800301c601a400d855f0aba183c2a1841d0d5e0064350870880071f5440e8a7703ca1f3427082b28003102c20687af0fc60d641918d5f080226bc45d88a111a60fac02780170002000c10e81e505460824154820b07ba230408081c50ac2160447c81b102421e2c04c86c71c79079616182c10d6e1f32067c22d019e38d41b840bb86b2013c2e28a830c1a1abc38486a10d3e1a7400c8823104a23e43dc80ba83bb26fc06b41d987c2101a0ebc3f7176610ec21e837f05c904862d887650fb21eb42e28120823f02143cb8071046a0b9a04dc0790136182c3da861908ca20c4288830f135e07241bf811f0115074e1fb894083930ad43b441c789de13cc32341c18be226ba0dfc0d30e9d06de1128633054e0d9410d820d04e20b0a0d6c7cf00d906960c68940833b0ed41c34199801237b20c9c1351281061e1d988b282ef1a2434a416d92a62664497897101b6088442e8d491689055e1e08888807b0f2c1e682b102ae00f20b4c5990be62b4a087c3cb1c320a94087414b845212346fe41498c5e19bc2468dc4826b05bc11d412f9b06254a07ac17313c2360441c840d0f76221c3d78b67181a3b62074c0e912e103ae3cb823504f903a61298952816f1cd431c855a80a312341bb844d10761cd444d84cc8093002401489aa807b138c410402f87861d42016c581156900a64d780e9009e002401486b5045e00b40178953147e0c7c33d898f0b4e19fc01e899900921b1c3788659047a127c13d88a91142229440d88c7110e0a042f680b70a7d01262c085dd0cf628fc2b388eb11ea185445f8cb6807b12a434b86d30aea042c300402f805a08bc35a8569005e263c2c68519091a19e41798759119a1b1c43d84bd093e1962017c021130601dc4b883c3009e169c53d8059005e11bc23a84791762053c0d680ed02160f5c4cc89770bba16044a68e76805f01642d385690c4638e4003802b005e0984102402d845e1ad401089830d9a0be419789dd0eb208f44a9830f131e1a4c3e04029935e00844c183c301d2013c014802d0c5e19b43668049007a1a4c5e3898f02f2163428c848d06d2154435586ad0d660144019804d098600344398875040628344e388c70d022114040c48f1389014619f8077009e014411a8297047a19a471e82df11a611dc4e38b1080a30cfc03b800d04661a64334825505be01443b683f901d501262d3859f02f100f6010898307860cfc0a0807712e21d740408999007a0a7c134823d075a25dc20c82dc807b016425685790aa204d4097810b001a1db4119825501e900b6010898300ee25c419f83c30ad2050401e898f01e2163428c848d0cf226642cf802d0066014c261887310ea28344e38b111282178c024800d12ee215c3a5402d867e05040b6802d053d00f61e1833f0ad205042d380590f8205b4016c25d02920032014c9af0042260c1e180e9009e05dc01e85a7029605a42a085dd0b0236ec35f8035005201544bb802d0ec6127c1818c5112821b1c35c88fc829712c44a9811b12e2052c009c6cd0025052e4a98971074200844c183c30b4e19ec0c389bf168e0314070894103de30ac0a8814b009200cc076897710ee1d8c550823d108620bc37889170d8e1a920c3c95312e20e841ac84b11082228409589990a8217742c0827b1102127c13b82030d8500f64a980e9135e263c1b688d3007a25c41288130807b03a44d78953131e0db443a867b091a163428c84bd093e245447688bb0042260c027803d155205e201ec519098600f4010811b006a25dc423841b190e061a0bbc953135e00844c180e9033225dc0ce867f131e05dc098c36d10ea19ec2c6848d0a32130c01e84bd122a22ec42083a102621b4436581930f6a301c54185128327013c0d081931b1104c61d0836d10ea19ec2c6848d0a32130c48a88ed108208a402787591ac21a0435686b304de109c2108130833b254c01089830012046c3668687039e12c40098970833326bc07489530042260c1e1804f0012046c3b1835b03321b3434384b1002625c40b485410bba0e5a0b4c9990ca605a20ccc67b009e008433f898f06da163428c848d10ea22ec47689150986211c20d8c87007a061e2ee81be81d326bc01080090b4a03a44c183c303fa1e743ae875112ee06644a9819d0cfe068c4a08477030e11fc056873a834719fc4c7848d04520d6c335804f01c20f9c22680dd0e6a18cc318883310762764425889b01fe15744cc85cb0b861c3c271897110420e8431b8aed056106764a9822906b61d8c0fe804f023618bc36686870962004c4b88c7f10be11dc4cc80e10a8234ec06e4199935e00844c180e907861e743a8897706b61d8c2d2875d0cd6) (ReplayFast.packedGroup 6 0x132a02fc5a51306006411484cb1076226c0708009021a20e43dd89cd133203fc02f898f04520ef44d5875d065219fc0af827f0c5e12bc019823d0c860e4c6bf848703e21354045405f801226ac11484cb1076226c070899901fe263c11484cb10721eec194827f1076226c07080ff139a20cc44f89d9012a170c2e58229194a0ca42a08003009e25c464081c506b2017c436809102d612941be856a812b08a426588390f760ca413f823d02be00cc4e6883313b2150441d889b01c215742438ecf0a6a149c1948229000625c40e2835900be19fc33181e70406022c27582050b56082c6408401012101fe3e288e3008601fc04a861c8033254c4c183ab0096254c4c1800902960064086c67b1355006600c810c83031ad40cc40198b46064c18d818513561b0478481810d6a18b431388cf11ee149c29a820500323a940cc84eb0116080c18086a8832708940018185032609844d586b503ea20945df82a30302233c75282030d51060618d8225000620f440d80d706f20a1c4b880c500661e52086c10d1355052e4a98009130626ac33d8229030a052c08d8180833319ec63981990c5a189c28881c10e0e1b1c10341998326080c378414b84522b0c0a581d312ed052e114800306f2278456180c512ee07ec0fc808b00e606940c9827b12e10436194867b0452000c08d810d119e06040a5898e83030ca400188390f721eec431828704fe026c17a8466821b21a42308466807f066401f89aa82130edc0ef8e690012012408682d3072634841268109061214aa08cc9a303820932057c009134611541e188cb0d0e046432d8220814f268c1f9820903d609d2044c1ef04be077c690808908fe0e4c17f808b0cba02bc05386870c5a06040ce4283934604540ef83b309062ec4102820a850304544d181e5042611fa13ec5a700b208720f6c1ed03c2022c0e981fa84f7077437041e383a60f5a0c1c477076e078a0b2c4a9096a2ee42e9402380e606940c1816502c6174c2868023056e003213cce6908ee07bc1e1848508fe07dc39d4277867e0ecc23d427583ca082c24082050e75076e2008c570991023622a8401176e02340ed82bc83d7079c0f5420983ca08220c6c0db031909ce3638d20840f081c332418d831a33e2138c019049909be63f884d04c905863be81610115078e63f81e303e61cec28d426783e6022a132c47d08fe0cd40f5426383ba0e5212ec1f1072507e60fc826283f707ec12e426383a605841eb421d82a2380c0f6821c84c3002436040718bce25da011c0710a1613fc01182e684bf077c4d1848284bb0ad41ea420d88ee01cc03c8a4d0ef600340b1877c827b0d6c1ac8977091625c2087c419027a124c08741f58f7223245fe411983820832026c1f703ea022a015c007009a0a5c0158151028e166408c425580a602f2126c1df0415091e15f8976848308bc0708b0f07de298211dc3bf03de12120c4c073031108e64df89c70eea0dd211bc5d701da1baa11ac229154e37e2107c6c70d9a077410441b183ba03f418283d48277074c15b813b02ca0f6a090c1b107ad03f60ee820e81f723442aa80cf8242075a04ec5830322128406782db029203ec07e824d0a3a0272116c597038235f43ae8bc70ae908ae1ca856f041508860e088a6843b29bc0f8808a83d307a4105416781a6059a0b7c16f07f508560b783fc8307060c4a04189831225020f0c1e11281078e0f1894080e701cc4a0407980f225020c0c181128107ce0f9894083db07b44a041ef83de2502109c3f512810396072894082cb05944a0416182c225020b1c163128108463b38452841f1e2c4d7420d8f0626ba105c787135d08263c289ae840b17d44d742038d1226ba0fdc441135d07e622189ae83ef10e44d741f5886e26ba0f8c445135d07a622389ae83cf1a2c4d741e5885e26ba0efc435135d077621f89ae821f0fa408740938452024a0ebc735079d073e1d18294827b0fa409e40b5873e02d20c8c66f0321007e00b801e835f19b40d741c98e8614920e2c0170ee5009e2c08026837f002429e41a980ee073a0cfc58307a106561d581de831b16140ca418b80060cca0bfc0031b0105de0018a5c82e70d6c268405f8e8e017a056c1a9015904961dc812480d70fbc03541539a4e0a6a09ac67b0acd048639e824081d7150c33940cf8b06067a05dc58f0b6502c600183568137000c70f4099875e06fa043c0030fe90126407804880f713140244029800600a44b84001873e0002023ceed00631d240a94029800224045ca40198bde26ba001c3ed12820fac1ef84551a2e0114001801b12e20064014803100922a440e487e10bf100c610788fd00e6014c36f81ed0682060c058816509fe13aa00cc20f11fa10042078a65099e26bc0b0807b03920f543a6837f011606340238018805300244d584551a2e0fb44a0804507d6083c47e83df00621b7c0c5816101160724014403192a600244d5832907560f7c1f583ed08aa345c0228003003625c41ac8941041e23f42de8135004226bc0e4876b06fe003403c8ba30306022c0b2804709d613fc2828031042e19ec0b9824910ca263c2c6848d08221464430884110ea22ec04d8133097a184443880698ac6129a00dc9410042083c47e81d7001a01e44d786750efe23cc21f8047099e006627f82c90a0a00c2001c4551a2e)) (q (ReplayFast.packedGroup 6 0x641e281430b0200540e885c70db605f44c788a11176016434985a70c32144426d825704d90056007892f1306000c1cf8971018615841e2814304d6006400d8031095e0104027848d0a3212840c8819f022e087c2df85c510e6234406540039306000c0078143125e00640148359002a19ac33c866d131e008c32f8e6f106626644ec812a8053260c0018019001e050c4978971018615842c08541005203841e9863b02fa356444e88610bbe048c77681370af900a6007892f018615844c18003078a050c00c801b006212bc0148041931e016434985a716a221ac10e40298a8216042468519094206441428b77029201f40144031818615841e285690d461b9c53d84aa802b000c49783c502860d6400a81d10b8e02d436d80e10cbe39bc6af830d113a233c4c7883b13320c3c18c832d08261a4c3de8e39028201bc10b80ab092a0e0a00ac92f078a050c00a8031131e1a4c01140318c5e0d64001858d091a1464142818b0462087c03e87ab0fca01040188869008d01061ac804f163e052404e8369118a193c4ec8100802b0d6400183c5028615a4011898f0b1a123400a8285006221a441e8040806312342c6889d119e03ac236807d00a2038c03a4023878a01642d380230f2e15b40f081f9018a053c1228976804701641bd814114e60a7c011800d047a01c405e81b9016100561ac80030b1a123428c8285002a0c3c38688f711da20f44e388c7115e230c075863f0b8a33a200ac58d00061234142851906f605040118071006216fc2e2804b10fa233c2618b19002a18fa025c00310d2012c02340318a3212342c68003115e0804430884110ea22ec0188133097a18444378068804704ec0e9800d01ca07b4011814a8097000c027883d1092272c043821700fa024414c40419dda021c03e8030805b0b9c16f807300f219a402e400f801e005c4c1401b839a074c370801a801f254c4c183ab12a6003c4c18019009e000c114804b00120ef44d5867b065201044bb87ff106620e43dc889f0f762734431827f01363bb420281d9047a10043ea8399190203b40cb85d90059010600489ab0cf60ef4114804f039a01ec1318393133203b411e85811b42204c40a889f137e231c2a48ab506e22ff447d80298bb211b2007c953001226ac00c8967130608a400180410cf625c4205840d13c2071441c87b9001e27344318ca51b6e02a2007c07112a60ca44b883590052357c09d800304520ca44b88085010e058c3dc800d10c6003c6db80f4810b10040f1807080830ca40bf8970804b093c2af401f831232ac0d24019803200944d1845502860f045d4822d131e266400f828300ee1bbc743892e803f010422a83c1045a26645d4898f0286268c4b88089012a11541e0822d13322ea44d181150502055c23f8977010a08141ef81bf003e24ba044cba9131e0f0419f848303fa027a020c455078208b44cc8ba9131e077c02689710082162c497404183fe16941df817a804b00240208019134602241f7822f12a626ac35a831f004a24bc0688d2701320ebc4c7883b107216843f9889b104e27343ae82c7062a0edc324897102e22662012c953001226ac18f86b501c20fbc00c89a303fa0f0c012897103be0b4c1388d2108fe0e4c082810315320852012c9530032009412980488113010400c89a312a608a4070808912e2077c08c83b704ca26643ed80dd1076226c07f898f0b421d740b580d10726348439d892f06120aaa044c04101c2254c00c837b168e022408d81531a4e029c4c789770c9226642a0858515d102264a9804101c22d1c41c89cd0f7620cc4ec8009021a00644d1892f005e25dc1f3802509620124317813f012500964a983a10032263c0578025133101064a98089075e002404580410032268c69389711356263c1db85a105021d744bb81730cfd02260458041001200644d18455125e25c41da85a50112232a045c359008208bc00c81151346002404583a312a604344d58d2701b60c7c4c78b47179a168441c823d139a221c0c0408b8012010400c8953125e26ac1d083c31a1e0a04024897709fa263a020c01913460104022c18312e101061bd80450236006423b811508aa3a84027804112ee254c0a98d2701b6263c5a38649106620ec4cc89d90fe603dc2c2841715da04a2022c92f04f20062020c9a304e900664c18017125e0104022808b0031011600c80450772030c7848a7b0dde08bc0c8898e808b050c4c18019045e3c241e28a7b014a15a4501896b032225a2020c983008a00644c1804101173c240528bc70441010678480450082030c1dc85a514f61bbc02f8125018a05ac3cb808b00a608644c7416b840a07a20a5c1d303f207ec0454041801202943358040814b0f1438840419356000c00b826b133225c42a0839f06b20f142d28a7b0eba263c2b4848d0b0612840c8862f013a0a14440821f0d5a1acc3d289c50f8a07244398040812b08bc46f4091847a0d8a02fc25b04b900664a98983008a260c1d58f0900be260c00c80090122043441c87bb012a052c4d583291b4208f4052414b8b32070457340a5800625c40e2867f105d025600489ab0b320704573898f012220e43dd83291b4227341148ca50f72218c41d889b01c2000c2cc81c1091a2c640ca86430d661cd42ae85bd0b86189c4b881b90486029422f40918452) (ReplayFast.packedGroup 6 0xe4c31589770802175c3b18778802f005c0a18001008200dc117804f0d6a163c06d804b007e0cbc0cd8491009a0dd439987371dfe231446788cd119228343df889b11de1ff46208ca71b3a04d201fc0410286000401b80170096036c2c784b1045e00844c1803f008d012e06d858f045e00040a186b5168a20cc41d883913b228343f9889b139a221c025404d845e1ad441d883911361eec4e68887194e13d410d813519020bdc642400f8b1e066c24a804f06b22d1c5e68833107620e4121823f13b21fcc44d89cd001e070c61f404b994e19040ae80b319021cbc72840178002008402081430cda163c33d8037045e260c06d8017008f011c4a98c0f009e0f0409e897113320dd475984c9106624ac1cc404792e21bb44a940178082036c0008021028619b42c7866b006e08bc35a8b45106620ec41c8a1f13b2283444d88bf139a221c17880b7194e005c1e480470bae26642cd864a808f163c027804700961be428f876f0e4e1d7c20f84210221012e2c78ca70e12185c36886cb03aa0e9a023c3250e021bec30b81c3044d010649784b1000200844c18049007f08bc027800102861ad416b86cd1c9a1ca428f8515118a0c4c44f88d1141a2cc43408d710072128c2ee8d07044e1cc42c08770807321b443888ad0f6a1d7c2f08cb0806300040108049130500a650689d90ba208dc550401b821e000200cc79d0b4a3b0a00bc84b13b20d64117804f000225dc123876308322a841e6815b0866137c20b80a2801f31041788ca7143a2d241d48ca4800f049c0778b490f52057428f85ad08d9000600380010032003c00b8019125e163c2e380e1000e000400d895304520ebc6938719131e1fb434880ed0046077c682402392a624bc4b88153031a11a200dc92f01a20024734833f07821d7400d81df1a4209343a2805f1a0a08ac1c7401b925e03440a185c701c239844b88359031a26642cd898f162217a444e8033107a2be415040178236171c070804f1cd2050c01789770036254c11480dd1076226c588898f0092042400b897080370f9c1ad83c30b8e038419f807714f6263c33c8b110b1a33ec028889d113200cc10b8231043e20044e682a1052e15a43348b1f0d561acc35682e102aa01840ba401781c219c45a38385106620ec41c89d911361eec4e680df0125005623b833f0475003e0038001003239a4007826b008a09e40c1892f1a4e054c6a58469131d003e00080071cd211dc00789528023163c336862f168a20ec41c8a1f113627341788ca7194a03641b78882801f0cfc1e0801a800f00640038011001e050c00a83af125d005633d831f0d6a0fbc11781f5104a24bc03582c70a8e019441d88391136273410d86b10b1e005a007c22f001e000400c804902861ad42e380e11a3e263a008c007045e003c0008019004639a4008897703ca0054104820b073a0edc36385d702861ad433d831f04d624bc014898f174e146440b85e4805319240b64011801e001c01181430cf60c7c35a83e504d608bc027892f075e0d240fa8833107220944ec87bb139a06dc16382c309da04bc149822300720a94008806d082e1f42011c00704d6003c0008019001239a41e18049002a00fc4bb8143063e1ad41ad811b131e008c2c68e890a320e84477870704e625c2011c67b063e1ad411783e5069213f40fa8235107223bc4128491092a1eec4e682c702be1ac404781ad00fd001e4a98007001e000400c80231cd215a43ae800b87de08bc09e800b07223bf2005c241131d001e4a9800f0002008c7348143002a25dc123800706b639a42b4875d0d6a08bc49780db06ee20cc41c89d9139a00a458c820b0e8a263c2eb8e6112e204ac0058998805310040ef8e6112e213f46138112800f0004734800f0ad207bc3db852f04b2001c241820b02ae0a3c0da814701ce03940064007800201dc0fb804d1762014c311800701ce06f2011c3c10001006e23e848503e6013200bc5c701aa03342dc400f801e000400b8e6902863a9446488ef125e0ebc0b9897704121b1c09a401792a608bc027800f0002005c1f78e69028619b475288c5119e234441e892f01a602e41bc89771cc2126c1078654802f39a41e08143002a25dc17d80b8802b07941098209041611fc23e81ab10fd003e007800100320054135867102861ad4752831f119223bc734898f0a321c1c13980e8802b003c00c81431d4a233444d8e2d001e000400c895300ee25c47348359077e07bc336862f1d4a233443d86b5045e263c28c848d0b1a027426189990066167c0a8814f018a042c2268bb107be08ea007c00f000200640a1804f02121ad44a9831f01d1003e0008e6914f50006000898280072a6c1344001802e24bc0018019001e00040a183230de605bc11781d101c205140bb8aa30046006c4b480150061006e00780190de60004001816f003629ec2b4839d0dce25c2011c6f3017225c400a89768003050c0078019000600041178983002e013c49783c500460c744b880c303ba16041ca874501da3a940d788c50d8e227c06480fc8047003c00c80030002260c00b892f078a1b64011897712e200c405c80c504fa263a011c00f002e24bc00c86f3003725c400ac3c500f6077400a87448003260c06b883313b2000200ac1210361000e4c18017001e24bc4c18003073e25c40618561009e))) (q (q (ReplayFast.packedGroup 6 0x24bc01b8569002e073c008899912ee12a42cd8165075a04ac4ec803f08ee058410681f30eb6007a00bc3c112e23acc2648392802300043b180370ad2073c20c899909521b72003c00b009e00040a1802113060f0419f80030cda1b34497858f006e036c00881cb0b8e009c51980d11332263c003859b12e226cc0c388d900ae195414f4011801624bc06d8001006e163c366866d13060f0419f8477002212c4246851906d205e435986ad002e25c4012801b12ee0734754827703e63aaa00dc58f009e00041ad8047190e106c00d40258076075402540178a32000436683690d5612c406d858f00160dec1ac8025006200b410b804c8023002c23b83c1002225c400b8977039a3aa45388277034e099a00bc98f01b6000401b858f0d9a19b4317804f0ec60d6c00b89151232011c40188790922152c33683210e32087c0eb401780021d8c00584771a0e076c4cc827703e6061a008c98f0d26002c06d8001006e163c36683c1067e0dec1ac8011042e08c410f82990ae2005c334889512ed013633c800b00a21d641f886ad10aa2a0a025c12d185e130a023c0db123a2454021c83d138e231c6498e148063000420c8030804b0004366851906d21ab4359848d0cda18bc2c787410abe33ec449889d0076234450680f30d9e006e3408a1c800f171c06a81cb0cda163c1d1835900220c8410f85c7000e31742af8ca7199e093c46d88d10f7e21244758166800f19b43178893113a226444b88d10f7e221c45e86cf000d005e00086cd0cda18bc3a0876309ae005c48a89190b8a200c43c81d6802f0004366866d0c5e1d043b184d7122a24644e3880310f20092001c95300860004010898300ee002c19f80030962006c1e1848d028600e42b48519028225c407889990b3e005c07085c7162233ec44b8033117a011c30c800d037202f200bc59f00160cfc2b4814100ee000423b81ef08f6005c24f84bd10e6283402589770dd2293412a800c8097135c2e886c70bae1d2c5e5800c808f096434c4043800612c4256866f0c5e0004010898300ee006c1e181430a321b341b486b30d5a25c40bc859f0aa2010c2e38b111126225c46888bd0d9e32bc621861080870004366851906d21aac005833f08ee07bc23d8401006225dc5268073023e1c0c00640318c5e1234027866f00021b3428c83690d5a1acc3b182dd09ae092c48a89c7118e0d9c0758080802f167c2a8800b0002050400682330276386c2bc81b30421000e4a9898f0062263c2d38059000200844c1800b067e0f0c00b80e10d2638e40a08a3b042e000c257401b8b1a0004010898f1306254c0248581000200844c789830786005c07080010042260c2bf801b0006266200dc00b067e1fda001c0010042260c1e1801702861a4c02c80010042260c03b800b067e050400187c114e608f4334800d1c96041c46d814d107a02fc06e89770fb60f6200bc98300ee002c19f847703de1cfc4c780590d26000a005c047000200844c1801b0f3a005c112826b0016050c37980431a4e25c449782f3091a0edc0fe80190b4a2334343889b0239011e00080211306006c3ce80170286010c693892f0f6207f42d283c3119e20f409c401b802e050c51f8042802f050c00080211306002c01c822f0d6a011c00b879d12a6263c4b882f300ee1bbc462892f1e2e234406d85910e72006c1f78050808f08bc00580010042260c0a18359002e263c4a982f30782231446788d1107a011c2b4801b07de03841bb40478f3a00643ae892f0b163be200dc0010042260c08a83c10f3a08bc027800b028612b45998ef9133215d42eb85f31762055c24284010426348c00d40178086050c000851905ae00844c1800b007208bc35a895301e2123417987590b1a233446486d10d9621ec44d88bf11de12f40758625002d010e005898e807319e44c7401b82861ad400086cd1c9a283c3bc4017894e301c43685e1196e22b2005c017096200040108983001600e43ce85a1008619fc024875d125e0edc069801b12e1010e01c80010286002c33d831f044a005c25886b50d9a0c5446788c9107a20a44778707063e0fbc070806b00c60b1c1bb852100ca23ec4474039802e171c00080211306050c005832f009219ec18f82250d6a0fbc0708047117a23bc41287050c4a328403586d1125e310c0e5818e80170004010898300162ea44a9400b802e00040108983007201240058953125e25c42e380d503961bb424489988017000401089830072005c11783ef06b203841bb883b01c2254c44d83d30b8e012437e800b125e26640e5858f136500e600b80010e7a050c36684b11d4a0b5c39488c5119a147c28a831311a2283444d8b310d0200e41e984a28037050c35a822507de0c7c0238825058e0194161806300d6213c33d800107422e541ac8bcd051a08d44198839048608fc4ec87bb139a2d9c358801b0566207c410881d0f8e1ea404184e3198a010c07c8159037606843eb40478f720aba020c0010d9a1d8c3a089d911a228345508b310b761de201fc58f0396171c06a87eb112622e4096855f197202ea00bc0010042260c00b81150b420004010898317521e7401f867f00921d741ce83b70c9205b426c8022807f013c0a189530cf60c7c000802113061e7435a86cd18e603a446288c9076e234450688ef1c961c1c11e85110936) (ReplayFast.packedGroup 5 0x65a00ac00b000200844c18013125e07bc3968977076e11dc002804f00061afc0248345131e11ec1b684011176245422e841b190e0232009c00d000d003e20d8c871882329c6528a1c801b00142c780030cf6066c24a84911a4e0ebc06d80010452013c0108971131e352c0a98359001e2d1c4cc831706560032003c00500060004010898312e224bc003898f00260122006c833107620e44ec87f3139a00a460f8ca50b260442003c00500020db409888d304a1001600080211306002c002839d0f3a003449783af01b6050c0038b291752398437780d1131e1d7437a8ef8800f1e7423b81150306001c750891e801b002c000802113061e74002839d03fa00642d2802f0cd625dc1ad8143002e254c060833f1752001c00a8bc70ad2120c4c783df01c218bc246836b089a266410b81690aa208441838e1b0056003200bc0050286002c000802113061e74017897706b60064335800904d60e84114804501c2068c1f380dd0c5e1a1c419844d0962124424a80fa800b000401089830016001400c85a50f3a0f0c01789770286005c4a980c1067e2ea42b4801512e20c444c780e10c6a0dac41980411331005e00280010042260c0a1800b0f3a00bc4bb835b003219ac004826b002e0f9c06381a3106620e43178687157623444e68555027e12c435980ce802f002c114826b000200844c1879d005e25dc1ad83c30b4a07f423b8045090a099420c830f0e76092402480ac802319ec0008641119223bc462804f141a23e41ae835f138a1b2c42c4005801600040108983000a00443ce8044802324bc00580010042260c06d8005022a11dc1bd879d000e254c6938b4702a620cc44f898f0046168432485bd0c4e13c44cc4007867e1fba002c0010042260c005800507e600444b8879d000d0046497800500220024086837b01aa2d1c41989d91072273441d87f302a608a4693826b0002050c4c780230c92170c4cc8c810b0a20646658cc48023000401089830016016c4a9400592ee004449780c7106620e441e89d910962734000802113060d6c6938143131e19ec3ce80d1000a16846f08970802300040108983125e0f9c663883b113603544a983c10f3a03445d4875d131e03fc77c4007876e09ba002c229194a0f9c0008763075e013c0058419154234f431b8aed01de08fc002803d0d66124c22581c700ce13ea001c95300060004010898300160cfc0a183c1000e15a4497813d0b1e00dc06d8011131e00e4078848d0a3228cc00b84c3097a00cc25382a1053e21b410b823d1d66214c028823912e202841f8401781b621f402188748023050c000800b000600844c183c1000e)) (q (ReplayFast.packedGroup 3 0x441ad8375106620ec41c8a0d0fe6226c4e6800e8023001400a858f000619ec0cd849509220ebc06d80010042260c00983b706f608a44bb849b14e208f40768017003218c43af86ad194a0044467873914a500661d7888311f60dd45e6883b084e1fcc64a4017802600140018015075e036c2c780010042260c1db837b0cf608a402787610b7e329c38c889d0fda245404b87fd003900560008021130600144978017009200542c6898e802f000400580211306004c49781ef0e5a25dc3b183b7000a000c1148017131e3a5c14488c4802f00040108983002624bc0f783b70b4e005c0a7805510b5005e00280011b76) (q (ReplayFast.packedGroup 2 0x21043f688bb122a310434880ed19da002c4bb86130019002e1d7804f07ce106c61482d1100d001e003800b001e03840028003045200040108983125e00444bb80dd106620ec44d8b110002002c00889770ec60edc4c78289009100460d48034801f0014001867b000208a402780150b1e036c1d7819b0922) (ReplayFast.packedGroup 1 0x244d58005000608a40008021130619ec00785c701c2001c2c783af0336072c38c84950912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267079 : (runProg 6 (evenMask 217) (s2267079,get4 s2267079 0) p2267079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h62 h64 h90 h122 h123 h124
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u26 := (R (R (R Z4032 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have good : Claims4 f s2267079 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,Z808,Z1553,(R Z2432 u103 103)⟩,⟨⟨(R u7 Z314 7),Z3663,(R u7 Z314 7),(R u7 Z314 7)⟩,Z993,Z1656,(R u124 Z2678 124)⟩,⟨⟨(R Z515 u3 3),Z3841,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1167 71),(R u101 Z1934 101),Z2878⟩,⟨⟨Z697,Z4075,Z697,Z697⟩,Z1360,(R u42 Z2224 42),Z3257⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z875 26),Z1572,Z2481⟩,⟨⟨(R u71 Z363 71),Z3718,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1022,Z1773,(R u37 Z2716 37)⟩,⟨⟨Z564,Z3943,Z564,Z564⟩,Z1196,(R Z2033 u39 39),Z2909⟩,⟨⟨(R u7 Z723 7),(R (R Z4151 u62 62) u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u26 Z1396 26),(R u124 Z2266 124),(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3574,(R Z162 u3 3),(R Z162 u3 3)⟩,Z921,Z1594,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u65 Z424 65),Z3763,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1097,Z1843,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z589,(R (R Z3978 u62 62) u126 126),Z589,Z589⟩,Z1220,(R u57 (R u42 Z2067 42) 57),(R u57 Z3012 57)⟩,⟨Z764,(R u124 Z1438 124),Z2333,Z3341⟩⟩,⟨⟨⟨Z247,Z3615,Z247,Z247⟩,Z958,(R Z1628 u64 64),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3818,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1125,(R u37 Z1876 37),Z2837⟩,⟨⟨Z628,Z4013,Z628,Z628⟩,(R u57 Z1248 57),Z2170,(R u57 Z3117 57)⟩,⟨Z785,(R u26 Z1501 26),Z2392,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3477,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1557,Z2439⟩,⟨⟨(R u71 Z330 71),Z3670,(R u71 Z330 71),(R u71 Z330 71)⟩,Z998,(R u42 Z1723 42),(R u124 Z2682 124)⟩,⟨⟨Z525,Z3866,Z525,Z525⟩,(R u71 Z1174 71),(R u101 Z1938 101),(R Z2883 u64 64)⟩,⟨⟨Z702,Z4107,Z702,Z702⟩,Z1365,Z2230,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 (R u26 Z879 26) 50),Z1580,Z2485⟩,⟨⟨(R u71 Z367 71),Z3724,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1030,Z1799,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z570,Z3953,Z570,Z570⟩,Z1200,Z2049,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z739 71),Z4161,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1402,(R Z2271 u106 106),Z3322⟩⟩,⟨⟨⟨Z179,Z3579,Z179,Z179⟩,Z928,Z1600,Z2594⟩,⟨⟨(R u42 Z444 42),Z3778,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1103,Z1850,Z2807⟩,⟨⟨Z594,Z3987,Z594,Z594⟩,Z1224,(R u57 Z2080 57),(R Z3024 u60 60)⟩,⟨Z770,Z1447,Z2344,Z3357⟩⟩,⟨⟨⟨Z266,Z3619,Z266,Z266⟩,(R Z969 u67 67),Z1634,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3825,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1129,(R u101 Z1901 101),Z2850⟩,⟨⟨(R Z647 u69 69),Z4038,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u26 Z1293 26),Z2194,Z3225⟩,⟨Z791,Z1508,(R Z2406 u39 39),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z843 65),Z1562,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z339 7),Z3696,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1003,(R u50 (R u42 Z1729 42) 50),Z2692⟩,⟨⟨Z535,Z3880,Z535,Z535⟩,Z1184,Z2011,Z2892⟩,⟨⟨(R u7 Z707 7),Z4113,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1384,(R u42 Z2238 42),(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z87,Z3551,Z87,Z87⟩,(R u50 (R u26 Z884 26) 50),Z1584,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z386,Z3752,Z386,Z386⟩,(R Z1046 u5 5),Z1818,(R u50 Z2760 50)⟩,⟨⟨Z575,Z3959,Z575,Z575⟩,Z1206,Z2053,(R u57 Z2924 57)⟩,⟨(R u71 Z746 71),Z1411,(R u37 Z2290 37),Z3326⟩⟩,⟨⟨⟨Z183,Z3596,Z183,Z183⟩,(R Z940 u3 3),Z1604,Z2615⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,Z1109,Z1854,Z2815⟩,⟨⟨Z598,Z3995,Z598,Z598⟩,Z1228,(R u42 Z2128 42),(R u124 (R u122 Z3092 122) 124)⟩,⟨Z774,Z1487,Z2370,Z3375⟩⟩,⟨⟨⟨Z285,Z3651,Z285,Z285⟩,Z977,Z1642,(R u50 Z2651 50)⟩,⟨⟨Z497,Z3829,Z497,Z497⟩,(R u7 Z1139 7),(R u37 Z1907 37),(R Z2858 u103 103)⟩,⟨⟨Z667,(R (R Z4048 u62 62) u126 126),Z667,Z667⟩,(R (R u26 Z1310 26) u58 58),Z2205,(R Z3233 u64 64)⟩,⟨Z797,(R Z1524 u62 62),Z2414,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z866 26),Z1566,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z343 7),Z3712,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1018,(R (R (R Z1759 u97 97) u106 106) u114 114),(R u37 Z2703 37)⟩,⟨⟨(R Z545 u67 67),Z3884,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1191,Z2028,Z2905⟩,⟨⟨(R u7 Z716 7),(R (R Z4145 u62 62) u126 126),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1392 u123 123),Z2256,(R u124 Z3307 124)⟩⟩,⟨⟨⟨Z158,Z3568,Z158,Z158⟩,(R (R Z915 u90 90) u114 114),Z1589,(R u50 Z2544 50)⟩,⟨⟨(R u1 Z398 1),Z3758,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1058,Z1830,(R u50 Z2772 50)⟩,⟨⟨Z579,Z3972,Z579,Z579⟩,Z1213,Z2057,(R u57 Z2928 57)⟩,⟨Z758,Z1428,(R u101 Z2317 101),Z3333⟩⟩,⟨⟨⟨Z187,Z3610,Z187,Z187⟩,Z947,Z1609,Z2620⟩,⟨⟨(R u42 Z455 42),Z3791,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1120,Z1868,(R Z2829 u39 39)⟩,⟨⟨Z612,Z4005,Z612,Z612⟩,(R u57 (R u26 Z1239 26) 57),(R (R u42 Z2140 42) u58 58),(R u124 Z3096 124)⟩,⟨Z778,(R Z1497 u125 125),Z2383,Z3386⟩⟩,⟨⟨⟨Z290,Z3656,Z290,Z290⟩,Z987,Z1652,(R u50 Z2659 50)⟩,⟨⟨Z505,Z3833,Z505,Z505⟩,(R u7 Z1149 7),(R u37 Z1913 37),Z2865⟩,⟨⟨Z679,Z4067,Z679,Z679⟩,(R (R u26 Z1314 26) u58 58),(R (R Z2220 u105 105) u123 123),Z3237⟩,⟨Z801,Z1540,Z2421,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3463,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,Z1554,(R Z2434 u103 103)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3665,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z994,Z1657,Z2679⟩,⟨⟨(R Z519 u3 3),Z3853,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1169 71),(R u101 Z1935 101),(R Z2880 u64 64)⟩,⟨⟨Z699,(R (R Z4077 u62 62) u126 126),Z699,Z699⟩,Z1362,(R u42 Z2225 42),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3527,(R u65 Z64 65),(R u65 Z64 65)⟩,Z876,Z1574,Z2482⟩,⟨⟨(R u71 Z364 71),Z3719,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1023,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2722⟩,⟨⟨Z567,Z3945,Z567,Z567⟩,Z1197,(R Z2034 u39 39),Z2910⟩,⟨⟨(R u7 Z725 7),Z4152,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u26 Z1397 26),Z2267,Z3318⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3575,(R Z163 u3 3),(R Z163 u3 3)⟩,Z922,Z1595,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3764,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1098,Z1844,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z590,Z3979,Z590,Z590⟩,Z1221,(R u57 (R u42 Z2070 42) 57),(R u57 Z3013 57)⟩,⟨Z765,(R u124 Z1439 124),(R u42 Z2336 42),Z3351⟩⟩,⟨⟨⟨Z261,Z3616,Z261,Z261⟩,Z961,(R Z1629 u64 64),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z3820,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1126,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2839⟩,⟨⟨Z631,(R (R Z4015 u62 62) u126 126),Z631,Z631⟩,(R u57 Z1251 57),Z2188,(R u57 Z3118 57)⟩,⟨Z787,Z1502,Z2394,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3483,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z830 1),Z1558,Z2444⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3679,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z999,(R u50 Z1724 50),Z2683⟩,⟨⟨Z526,Z3868,Z526,Z526⟩,(R u71 Z1175 71),(R u101 Z1939 101),(R Z2884 u64 64)⟩,⟨⟨Z703,Z4109,Z703,Z703⟩,Z1372,Z2232,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z880 50),Z1581,Z2486⟩,⟨⟨(R u71 Z368 71),Z3742,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1032,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2753⟩,⟨⟨Z571,Z3955,Z571,Z571⟩,Z1201,Z2050,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z740 71),(R (R Z4163 u62 62) u126 126),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u26 Z1405 26),Z2276,Z3323⟩⟩,⟨⟨⟨Z180,Z3589,Z180,Z180⟩,Z932,Z1601,Z2606⟩,⟨⟨(R u26 Z446 26),Z3780,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1104,Z1851,Z2808⟩,⟨⟨Z595,Z3991,Z595,Z595⟩,Z1225,(R u42 Z2122 42),(R u124 (R u122 Z3089 122) 124)⟩,⟨Z771,Z1469,(R u42 Z2347 42),Z3359⟩⟩,⟨⟨⟨Z267,Z3620,Z267,Z267⟩,Z970,Z1636,Z2647⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3826,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u7 Z1132 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2855 u103 103)⟩,⟨⟨(R Z649 u69 69),Z4042,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u26 Z1300 26),Z2196,Z3226⟩,⟨Z794,(R u26 Z1511 26),(R Z2408 u39 39),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3508,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1563,Z2457⟩,⟨⟨(R u7 Z340 7),Z3707,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1004,(R u50 Z1731 50),(R u124 Z2693 124)⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,Z1186,Z2022,Z2894⟩,⟨⟨(R u7 Z710 7),Z4140,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1389 u89 89) u123 123),Z2241,Z3298⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,Z891,Z1585,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z387,Z3754,Z387,Z387⟩,(R Z1049 u5 5),Z1819,(R u50 Z2765 50)⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,Z1209,Z2054,(R u57 Z2925 57)⟩,⟨(R u71 Z748 71),Z1425,(R u37 Z2291 37),Z3327⟩⟩,⟨⟨⟨Z184,Z3599,Z184,Z184⟩,(R Z943 u3 3),Z1605,Z2616⟩,⟨⟨(R u26 Z452 26),Z3786,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1112,Z1865,Z2817⟩,⟨⟨Z602,(R (R Z3997 u62 62) u126 126),Z602,Z602⟩,Z1229,(R u42 Z2132 42),(R u124 (R u122 Z3093 122) 124)⟩,⟨Z775,(R Z1494 u89 89),(R (R Z2376 u106 106) u126 126),Z3382⟩⟩,⟨⟨⟨Z287,Z3652,Z287,Z287⟩,Z979,Z1643,Z2653⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,(R u7 Z1143 7),(R u37 Z1908 37),Z2859⟩,⟨⟨Z675,Z4049,Z675,Z675⟩,(R (R u26 Z1311 26) u58 58),Z2214,(R Z3234 u64 64)⟩,⟨Z798,Z1528,Z2415,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3515,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z868 50),Z1568,Z2468⟩,⟨⟨(R u7 Z344 7),Z3713,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1019,(R (R (R Z1762 u97 97) u106 106) u114 114),(R u37 Z2710 37)⟩,⟨⟨Z546,Z3885,Z546,Z546⟩,Z1193,Z2029,Z2906⟩,⟨⟨(R u7 Z719 7),Z4146,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1393 u89 89) u123 123),(R u124 Z2257 124),(R u124 Z3308 124)⟩⟩,⟨⟨⟨Z159,Z3569,Z159,Z159⟩,(R (R Z916 u90 90) u114 114),Z1590,(R u50 Z2557 50)⟩,⟨⟨Z410,Z3759,Z410,Z410⟩,(R Z1072 u69 69),Z1837,Z2783⟩,⟨⟨Z580,Z3973,Z580,Z580⟩,Z1215,(R Z2059 u103 103),(R (R u57 Z2929 57) u58 58)⟩,⟨Z759,(R u124 Z1429 124),(R (R Z2325 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3611,(R Z188 u67 67),(R Z188 u67 67)⟩,Z948,Z1614,Z2626⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3792,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1121,Z1869,(R Z2832 u39 39)⟩,⟨⟨(R Z621 u5 5),Z4009,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 (R u26 Z1242 26) 57),(R (R u42 Z2141 42) u58 58),(R u124 Z3098 124)⟩,⟨Z779,(R (R Z1498 u89 89) u125 125),Z2385,Z3388⟩⟩,⟨⟨⟨Z293,Z3658,Z293,Z293⟩,Z989,Z1653,(R u50 Z2660 50)⟩,⟨⟨Z509,Z3835,Z509,Z509⟩,(R u71 Z1161 71),Z1931,Z2866⟩,⟨⟨Z682,Z4071,Z682,Z682⟩,Z1341,(R Z2221 u123 123),Z3245⟩,⟨Z802,(R (R Z1548 u90 90) u126 126),Z2424,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3467,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z814 1),Z1555,Z2435⟩,⟨⟨(R u71 Z320 71),Z3666,(R u71 Z320 71),(R u71 Z320 71)⟩,Z995,Z1658,Z2680⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,(R u71 Z1171 71),(R u101 Z1936 101),(R Z2881 u64 64)⟩,⟨⟨Z700,Z4078,Z700,Z700⟩,Z1363,(R u42 Z2227 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3530,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z877 50),Z1577,Z2483⟩,⟨⟨(R u71 Z365 71),Z3721,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1025,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2729 101)⟩,⟨⟨Z568,Z3948,Z568,Z568⟩,Z1198,(R Z2035 u39 39),Z2911⟩,⟨⟨Z728,Z4158,Z728,Z728⟩,Z1399,(R u124 Z2268 124),Z3319⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3577,(R Z164 u3 3),(R Z164 u3 3)⟩,Z924,Z1597,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z440,Z3775,Z440,Z440⟩,Z1100,Z1846,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z591,Z3982,Z591,Z591⟩,Z1222,(R u57 (R u42 Z2074 42) 57),(R u57 Z3014 57)⟩,⟨Z768,(R u124 Z1440 124),(R u42 Z2340 42),Z3352⟩⟩,⟨⟨⟨Z264,Z3617,Z264,Z264⟩,(R Z964 u67 67),(R Z1631 u64 64),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z467,Z3823,Z467,Z467⟩,Z1127,(R u101 Z1891 101),Z2841⟩,⟨⟨Z635,Z4034,Z635,Z635⟩,(R u57 Z1253 57),Z2191,(R Z3129 u62 62)⟩,⟨Z788,(R u26 Z1505 26),Z2401,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3500,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z833,Z1559,Z2450⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,Z1001,(R u50 (R u42 Z1726 42) 50),(R u124 Z2690 124)⟩,⟨⟨Z529,Z3870,Z529,Z529⟩,Z1177,(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨Z704,Z4110,Z704,Z704⟩,Z1373,(R u42 Z2234 42),(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u26 Z881 26),Z1582,Z2487⟩,⟨⟨(R u71 Z369 71),Z3743,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1041,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u50 Z2754 50)⟩,⟨⟨Z572,Z3956,Z572,Z572⟩,Z1202,Z2051,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z742 71),Z4164,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u26 Z1406 26),(R u37 Z2278 37),Z3324⟩⟩,⟨⟨⟨Z181,Z3591,Z181,Z181⟩,Z935,Z1602,Z2612⟩,⟨⟨(R u42 Z447 42),Z3782,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1106,Z1852,Z2811⟩,⟨⟨Z596,Z3992,Z596,Z596⟩,Z1226,(R u42 Z2124 42),(R u124 (R u122 Z3090 122) 124)⟩,⟨Z772,Z1470,(R Z2353 u62 62),Z3372⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3644,(R Z269 u5 5),(R Z269 u5 5)⟩,Z973,Z1639,(R u50 Z2648 50)⟩,⟨⟨Z493,Z3827,Z493,Z493⟩,(R u7 Z1135 7),Z1905,(R Z2856 u103 103)⟩,⟨⟨(R Z651 u69 69),Z4045,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u26 Z1302 26),Z2201,Z3230⟩,⟨Z795,(R u26 Z1512 26),Z2409,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3509,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z859 u89 89) u113 113),Z1564,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z341 7),Z3708,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1006,(R u50 (R u42 Z1732 42) 50),(R Z2696 u114 114)⟩,⟨⟨(R Z540 u67 67),Z3882,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1187,Z2025,Z2903⟩,⟨⟨(R u7 Z713 7),Z4142,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1390 u89 89) u123 123),Z2254,Z3299⟩⟩,⟨⟨⟨Z155,Z3564,Z155,Z155⟩,Z902,Z1586,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z389 1),Z3756,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1051,Z1822,(R u50 Z2766 50)⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,Z1210,Z2055,(R u57 Z2926 57)⟩,⟨(R u71 Z749 71),Z1426,(R u101 Z2304 101),Z3328⟩⟩,⟨⟨⟨Z185,Z3604,Z185,Z185⟩,Z944,Z1606,Z2618⟩,⟨⟨(R u42 Z453 42),Z3787,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1115,Z1866,Z2821⟩,⟨⟨Z605,Z3998,Z605,Z605⟩,Z1231,(R u42 Z2135 42),(R u124 (R u122 Z3094 122) 124)⟩,⟨Z776,(R (R Z1495 u89 89) u125 125),(R (R Z2380 u106 106) u126 126),Z3384⟩⟩,⟨⟨⟨Z288,Z3653,Z288,Z288⟩,Z980,Z1647,Z2654⟩,⟨⟨Z500,Z3831,Z500,Z500⟩,(R u7 Z1146 7),(R u37 Z1910 37),Z2862⟩,⟨⟨Z677,Z4058,Z677,Z677⟩,(R (R u26 Z1312 26) u58 58),(R (R Z2217 u105 105) u123 123),(R Z3235 u64 64)⟩,⟨Z799,Z1529,Z2418,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3519,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z869 26),Z1569,Z2469⟩,⟨⟨(R u71 Z361 71),Z3715,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1020,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u37 Z2712 37)⟩,⟨⟨Z551,Z3886,Z551,Z551⟩,Z1194,Z2030,Z2907⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1394,Z2258,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z160,Z3570,Z160,Z160⟩,Z917,Z1591,(R u50 Z2560 50)⟩,⟨⟨(R u65 Z415 65),Z3760,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1075 u69 69),Z1839,Z2795⟩,⟨⟨Z581,Z3975,Z581,Z581⟩,Z1217,(R Z2060 u103 103),(R u57 Z3010 57)⟩,⟨Z761,(R u124 Z1430 124),Z2329,Z3337⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3613,(R Z189 u67 67),(R Z189 u67 67)⟩,Z950,Z1620,Z2627⟩,⟨⟨(R u26 Z457 26),Z3801,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1123,Z1870,Z2833⟩,⟨⟨(R Z623 u5 5),Z4010,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u57 (R u26 Z1244 26) 57),(R (R u42 Z2142 42) u58 58),(R u124 (R Z3103 u123 123) 124)⟩,⟨Z780,(R (R Z1499 u89 89) u125 125),Z2388,Z3390⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3660,(R u7 Z304 7),(R u7 Z304 7)⟩,Z991,Z1654,(R u50 Z2663 50)⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,(R u71 Z1163 71),(R u101 Z1932 101),Z2869⟩,⟨⟨Z685,Z4072,Z685,Z685⟩,Z1358,(R (R Z2222 u105 105) u123 123),Z3246⟩,⟨Z803,(R (R Z1551 u90 90) u126 126),Z2427,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),Z1556,Z2437⟩,⟨⟨(R u71 Z321 71),Z3668,(R u71 Z321 71),(R u71 Z321 71)⟩,Z996,Z1712,(R u124 Z2681 124)⟩,⟨⟨Z523,Z3861,Z523,Z523⟩,(R u71 Z1172 71),(R u101 Z1937 101),Z2882⟩,⟨⟨Z701,Z4106,Z701,Z701⟩,Z1364,Z2228,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z878 26),Z1579,Z2484⟩,⟨⟨(R u71 Z366 71),Z3722,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1028,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2742 101)⟩,⟨⟨Z569,Z3952,Z569,Z569⟩,Z1199,Z2048,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z736 71),(R (R Z4160 u62 62) u126 126),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1400,(R u124 Z2269 124),Z3321⟩⟩,⟨⟨⟨Z178,Z3578,Z178,Z178⟩,Z926,Z1598,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u26 Z443 26),Z3776,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1102,Z1849,Z2806⟩,⟨⟨Z593,Z3984,Z593,Z593⟩,Z1223,(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨Z769,(R Z1441 u90 90),(R u42 Z2342 42),Z3353⟩⟩,⟨⟨⟨Z265,Z3618,Z265,Z265⟩,(R Z966 u67 67),(R Z1632 u64 64),(R Z2645 u123 123)⟩,⟨⟨Z477,Z3824,Z477,Z477⟩,Z1128,(R u101 Z1892 101),Z2843⟩,⟨⟨Z637,Z4035,Z637,Z637⟩,(R u57 Z1254 57),Z2193,Z3211⟩,⟨Z790,(R u26 Z1506 26),(R Z2404 u39 39),Z3428⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,(R u65 Z840 65),Z1560,Z2453⟩,⟨⟨(R u7 Z335 7),Z3691,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1002,(R u50 Z1728 50),(R u124 Z2691 124)⟩,⟨⟨Z531,Z3875,Z531,Z531⟩,Z1182,Z1957,Z2887⟩,⟨⟨Z705,(R (R Z4112 u62 62) u126 126),Z705,Z705⟩,Z1375,(R u42 Z2236 42),(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 (R u26 Z882 26) 50),Z1583,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z370 71),Z3746,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1044 u5 5),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2757⟩,⟨⟨Z574,(R (R Z3958 u62 62) u126 126),Z574,Z574⟩,Z1205,Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z4167 u62 62) u126 126),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u26 Z1408 26),(R u37 Z2281 37),Z3325⟩⟩,⟨⟨⟨Z182,Z3593,Z182,Z182⟩,(R Z938 u3 3),Z1603,Z2613⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3783,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1107,Z1853,Z2813⟩,⟨⟨Z597,Z3994,Z597,Z597⟩,Z1227,(R u42 Z2126 42),(R u124 (R u122 Z3091 122) 124)⟩,⟨Z773,Z1473,Z2359,Z3373⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3645,(R Z270 u5 5),(R Z270 u5 5)⟩,Z976,Z1641,(R u50 Z2650 50)⟩,⟨⟨Z496,Z3828,Z496,Z496⟩,(R u7 Z1137 7),(R u37 Z1906 37),(R Z2857 u103 103)⟩,⟨⟨Z652,Z4046,Z652,Z652⟩,(R u26 Z1305 26),Z2203,(R Z3232 u64 64)⟩,⟨Z796,(R u26 Z1517 26),Z2411,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,Z1565,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z342 7),Z3710,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1017,Z1751,Z2700⟩,⟨⟨(R Z541 u67 67),Z3883,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1189,Z2026,Z2904⟩,⟨⟨(R u7 Z714 7),Z4143,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1391 u89 89) u123 123),(R u124 Z2255 124),Z3300⟩⟩,⟨⟨⟨Z156,Z3566,Z156,Z156⟩,(R (R Z912 u90 90) u114 114),Z1588,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z395 1),Z3757,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1054,Z1825,Z2769⟩,⟨⟨Z578,Z3968,Z578,Z578⟩,Z1212,Z2056,(R u57 Z2927 57)⟩,⟨(R u71 Z751 71),(R u124 Z1427 124),(R u101 Z2311 101),Z3331⟩⟩,⟨⟨⟨Z186,Z3609,Z186,Z186⟩,Z945,Z1608,Z2619⟩,⟨⟨(R u26 Z454 26),Z3789,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1118,Z1867,Z2824⟩,⟨⟨Z609,Z4002,Z609,Z609⟩,Z1233,(R (R u42 Z2138 42) u58 58),(R u124 Z3095 124)⟩,⟨Z777,(R (R Z1496 u89 89) u125 125),Z2382,Z3385⟩⟩,⟨⟨⟨Z289,Z3654,Z289,Z289⟩,Z982,Z1651,Z2657⟩,⟨⟨Z503,Z3832,Z503,Z503⟩,(R u7 Z1148 7),(R u37 Z1912 37),Z2863⟩,⟨⟨Z678,(R (R Z4063 u62 62) u126 126),Z678,Z678⟩,(R (R u26 Z1313 26) u58 58),(R (R Z2219 u105 105) u123 123),(R Z3236 u64 64)⟩,⟨Z800,Z1534,Z2420,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3521,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 (R u26 Z873 26) 50),Z1571,Z2479⟩,⟨⟨(R u71 Z362 71),Z3716,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1021,Z1765,(R u37 Z2714 37)⟩,⟨⟨Z553,Z3940,Z553,Z553⟩,Z1195,Z2031,Z2908⟩,⟨⟨(R u7 Z722 7),Z4149,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u26 Z1395 26),(R u124 Z2259 124),Z3310⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,Z919,Z1592,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,Z1842,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z584,Z3976,Z584,Z584⟩,Z1219,(R Z2061 u103 103),(R u57 Z3011 57)⟩,⟨Z762,Z1437,(R u42 Z2330 42),Z3339⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3614,(R Z190 u67 67),(R Z190 u67 67)⟩,Z952,Z1627,Z2630⟩,⟨⟨(R u42 Z458 42),Z3809,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1124,(R u37 Z1875 37),Z2834⟩,⟨⟨Z626,Z4012,Z626,Z626⟩,(R u57 (R u26 Z1245 26) 57),(R (R u42 Z2143 42) u58 58),(R u57 Z3116 57)⟩,⟨Z782,Z1500,Z2389,Z3410⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3661,(R u7 Z305 7),(R u7 Z305 7)⟩,Z992,Z1655,Z2666⟩,⟨⟨(R Z514 u3 3),Z3840,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1165 71),(R u101 Z1933 101),Z2875⟩,⟨⟨Z690,Z4074,Z690,Z690⟩,Z1359,Z2223,Z3247⟩,⟨Z804,(R (R Z1552 u90 90) u126 126),(R Z2430 u103 103),Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267079 ok2267079)
