import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2459456 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138550545711156) (lf 286725) (lf 286725)) (lf 12819226791) (lf 696345) (lf 8523849851)) (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 846777897163456660) (lf 1859683) (lf 3293443)) (node (lf 123708011454621) (lf 17114325179) (lf 128108608659657) (lf 3195211)) (node (lf 26940786663461) (lf 1925325) (lf 69826572574767) (lf 3539327))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 62125695672337) (lf 16846119067) (lf 9372081034554964132026)) (node (lf 46732801155093) (lf 11585104749883086422042) (lf 59930430971941) (lf 3178773)) (node (lf 29139809902627) (lf 9445602264933595545776) (lf 15906726115) (lf 3318163)) (node (lf 32438747504683) (lf 14832771277) (lf 9372026984762097385646) (lf 1597464))) (node (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 139103322218701) (lf 2089087)) (node (lf 120409073885339) (lf 103916399599773) (lf 1892455) (lf 3375401)) (node (lf 99517145063587) (lf 55530236715013) (lf 68727060930637) (lf 3285391)) (node (lf 59926672416805) (lf 1958095) (lf 132507192107217) (lf 10469670940))) (node (node (node (lf 385055) (lf 15435874388) (lf 385055) (lf 385055)) (lf 12148170915) (lf 17114587355) (lf 141304358904033)) (node (lf 6375612447) (lf 1564735) (lf 57731273498697) (lf 3522869)) (node (lf 8412490009117514285188) (lf 44535120437257) (lf 132507057823917) (lf 3449251)) (node (lf 3288719403) (lf 8855446076609906966672) (lf 1007667) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 13893058618) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 598041) (lf 8523833435)) (node (lf 14027071633) (lf 1564839) (lf 6913024035) (lf 3482023)) (node (lf 1335331) (lf 175926223028272) (lf 128108608430249) (lf 3342667)) (node (lf 10920940888539839889416) (lf 1925339) (lf 132507192090855) (lf 688135))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 51133398294557) (lf 208915598884956)) (node (lf 83418980732527781374738436) (lf 9224227824150620029098) (lf 13134568226422340206628) (lf 3326235)) (node (lf 55528894275619) (lf 9445602263833815416992) (lf 16040943787) (lf 3342691)) (node (lf 102815948431523) (lf 15906480325) (lf 62129856946257) (lf 688152))) (node (node (node (lf 109960827576452) (lf 139651399532616) (lf 109960827576452) (lf 109960827576452)) (lf 132503030800529) (lf 1135030266232520908) (lf 14093884496544902398014)) (node (lf 18143888236565) (lf 106115557138589) (lf 108203214755541699262988326) (lf 3522857)) (node (lf 125906229436579) (lf 125907840344261) (lf 59930162339885) (lf 3408241)) (node (lf 97318390292645) (lf 101553310987325458780586000) (lf 132507057660081) (lf 102265856147496))) (node (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 53332689952801) (lf 141304224686273)) (node (lf 35736342749213) (lf 69823350956079) (lf 7047274569) (lf 3350935)) (node (lf 10846892702916925472774) (lf 8560226109437932765320) (lf 139104127590605) (lf 3219847)) (node (lf 4228243499) (lf 5704933445) (lf 2056419) (lf 13892943916)))) (node (node (node (node (lf 2483101701) (lf 139650460008506) (lf 2483101701) (lf 2483101701)) (lf 35737416622121) (lf 6241869851) (lf 16980599019)) (node (lf 5570207763) (lf 12953526441) (lf 15369789603) (lf 3227913)) (node (lf 11208532131) (lf 175926222913568) (lf 132506789159081) (lf 3342675)) (node (lf 128104447402121) (lf 6241787981) (lf 132507192058031) (lf 16912449543))) (node (node (node (lf 73735) (lf 15301640259) (lf 73735) (lf 73735)) (lf 132503030849709) (lf 68725987057693) (lf 139105067180253)) (node (lf 18143619751945) (lf 9224227823600260169882) (lf 130307766132963) (lf 3277089)) (node (lf 55528894308389) (lf 811075) (lf 62129722712165) (lf 3457381)) (node (lf 837765199746654370) (lf 15906480269) (lf 62129722695729) (lf 16107044888))) (node (node (node (lf 95117487743109) (lf 15301640271) (lf 95117487743109) (lf 95117487743109)) (lf 8855301943827497287824) (lf 1135030266232406172) (lf 1153061709118554334)) (node (lf 88521223348365) (lf 139101174472861) (lf 1071984270166999238) (lf 3457325)) (node (lf 99517145063557) (lf 918844288368394372) (lf 132507057873125) (lf 3539313)) (node (lf 130304812916909) (lf 132506252353741) (lf 9445818464107209818288) (lf 109962437656616))) (node (node (node (lf 3288473609) (lf 139653010145376) (lf 3288473609) (lf 3288473609)) (lf 1387137825643986964) (lf 141302345490641) (lf 1157564759124213952)) (node (lf 35736342732817) (lf 11732696719070832476190) (lf 7047258185) (lf 3473729)) (node (lf 11745435815) (lf 745549) (lf 9298240007368016167116) (lf 3441021)) (node (lf 7449600047) (lf 12544200348022960848916) (lf 1859763) (lf 13087703092)))) (node (node (node (node (lf 4630683653) (lf 12885590080) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 16846135515) (lf 17114816731)) (node (lf 46732801122323) (lf 11584834533905444192282) (lf 8634112179769926238370) (lf 3244303)) (node (lf 12013887651) (lf 106115557105825) (lf 7315742819) (lf 3277149)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 140203773452463) (lf 12080021528))) (node (node (node (lf 22541666164741) (lf 16913031292) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766697) (lf 105180088500219139439820828) (lf 1153060609606910140)) (node (lf 1269787) (lf 139101174472891) (lf 1062977070778040484) (lf 3211559)) (node (lf 55528894275589) (lf 1859779) (lf 68726792478765) (lf 3309933)) (node (lf 1053944579064422562) (lf 778319) (lf 13577312605488242360368) (lf 94568469331996))) (node (node (node (lf 112711552966797) (lf 16912449615) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 12913153249393756454942) (lf 1148555359906676926)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 1071983720075411622) (lf 3375413)) (node (lf 125906229502117) (lf 15503794375) (lf 130307900350637) (lf 3252619)) (node (lf 8707709976289488486540) (lf 123709085524113) (lf 974947) (lf 125355600674856))) (node (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 846777897163571364) (lf 1153045214564941984) (lf 3195139)) (node (lf 53330676293649) (lf 12953575599) (lf 7584161833) (lf 3227973)) (node (lf 15503515811) (lf 12175328519692063703106) (lf 1957999) (lf 3359103)) (node (lf 16040468655) (lf 794709) (lf 974951) (lf 123157382692916))))) (node (node (node (node (node (lf 548869) (lf 139650057355316) (lf 548869) (lf 548869)) (lf 16040452263) (lf 794697) (lf 8389615723)) (node (node (lf 11879456905) (lf 139654083887216) (lf 11879456905) (lf 11879456905)) (lf 12819308711) (lf 6913040483) (lf 3326211)) (node (lf 123708011454609) (lf 140200551866543) (lf 128108608659625) (lf 3244363)) (node (lf 10920688686960707141640) (lf 1794255) (lf 69826438291503) (lf 196615))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 35737416572945) (lf 1810525) (lf 2072701)) (node (lf 29139004465157) (lf 105016045559979) (lf 57731139018789) (lf 3522841)) (node (lf 55528088969251) (lf 9445602264933595545760) (lf 15906726059) (lf 3342687)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 9372022478413690945710) (lf 13422362648))) (node (node (node (lf 110512261111941) (lf 126457259802696) (lf 110512261111941) (lf 110512261111941)) (lf 132503030833297) (lf 123709890863261) (lf 69826438225983)) (node (lf 14631010459) (lf 139100906021037) (lf 61029808365607) (lf 3408169)) (node (lf 125905424130211) (lf 55531042086981) (lf 68727060930605) (lf 3309935)) (node (lf 11068532859376786292772) (lf 1712209) (lf 132507192107185) (lf 138548935098396))) (node (node (node (lf 9961593105864873607174) (lf 16107044948) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1532083) (lf 1144037465621479630) (lf 141304358904001)) (node (lf 4228112411) (lf 35738356244527) (lf 57731273498665) (lf 3359035)) (node (lf 8412526037914533249156) (lf 114912455614661) (lf 139104396091597) (lf 3473785)) (node (lf 3288719399) (lf 1728595) (lf 811059) (lf 102266124582956)))) (node (node (node (node (lf 1597603) (lf 12482936890) (lf 1597603) (lf 1597603)) (lf 26941189365801) (lf 1794139) (lf 8523833403)) (node (lf 14027202705) (lf 104465954128038) (lf 106993846205060452603936802) (lf 3490053)) (node (lf 2617548835) (lf 175926223028256) (lf 132506789388489) (lf 3178833)) (node (lf 10920940892388331929608) (lf 1053962173398220994) (lf 140203907735787) (lf 15033171975))) (node (node (node (lf 11074183301) (lf 688195) (lf 11074183301) (lf 11074183301)) (lf 91882494582086001678942224) (lf 68725718605853) (lf 1711436586065690716)) (node (lf 99516339626117) (lf 9224227824150620029082) (lf 13134550210374361710628) (lf 3522845)) (node (lf 29140078370853) (lf 565315) (lf 15772442795) (lf 3375461)) (node (lf 129204227498147) (lf 13758931085) (lf 62129856946225) (lf 15033171992))) (node (node (node (lf 24740957921293) (lf 688207) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 1008927827197264028) (lf 14093884496544365527102)) (node (lf 85837127537679366701088780) (lf 139101174472885) (lf 108203214782563847118569510) (lf 3162411)) (node (lf 99517413531813) (lf 112713432342661) (lf 68726792233005) (lf 3441009)) (node (lf 95119232770189) (lf 123709085556937) (lf 9445818464107210014928) (lf 105564391079976))) (node (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (lf 29140480991253) (lf 6510321697) (lf 141304224555201)) (node (lf 35736342749209) (lf 69823350956063) (lf 7047274537) (lf 3375425)) (node (lf 10847144907794593103878) (lf 1044945627757707400) (lf 139104127590573) (lf 3375485)) (node (lf 7449468971) (lf 6241820693) (lf 2056403) (lf 11543412780)))) (node (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 6376087635) (lf 16980599003)) (node (lf 1220629) (lf 106115288703145) (lf 15772475619) (lf 3244301)) (node (lf 11476967587) (lf 106115691421873) (lf 1080992018976014504) (lf 3391829)) (node (lf 128105521160329) (lf 7315529805) (lf 140203907735727) (lf 10469212184))) (node (node (node (lf 319495) (lf 15302418532) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 68725718556749) (lf 139105067180221)) (node (lf 2214797333) (lf 106115557187765) (lf 130307766132901) (lf 3178789)) (node (lf 55528088969221) (lf 1614019) (lf 68727060930667) (lf 3539301)) (node (lf 1053937981860438178) (lf 8707854109071898083468) (lf 13577312605488510992464) (lf 16912449560))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 1826911) (lf 1153061709118554302)) (node (lf 121506572181645) (lf 103915996946589) (lf 1071984270166999206) (lf 3522861)) (node (lf 125906229469349) (lf 1026932878448541828) (lf 139104396091627) (lf 3359091)) (node (lf 6936768500368374268044) (lf 123709085556881) (lf 9445818464106941382832) (lf 11274936360))) (node (node (node (lf 5435957257) (lf 126459138850916) (lf 5435957257) (lf 5435957257)) (lf 1387137825643986964) (lf 123709890896033) (lf 1157564758318907584)) (node (lf 53330676293661) (lf 12953575611) (lf 7047258153) (lf 3522881)) (node (lf 127005338443943) (lf 876621) (lf 8855504637150434525356) (lf 3473789)) (node (lf 11879702699) (lf 14967005383) (lf 1728691) (lf 109963242962996)))) (node (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 14832853147) (lf 17114816699)) (node (lf 29139004497941) (lf 11585104751532957909034) (lf 1876069) (lf 3260687)) (node (lf 15235113123) (lf 141300197695665) (lf 7315742763) (lf 3211615)) (node (lf 8560118009301034123400) (lf 5167947789) (lf 9372026984762366017742) (lf 12482723864))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (lf 97318390276241) (lf 139103322218715) (lf 1153060609606779068)) (node (lf 32437673631771) (lf 103916399665325) (lf 1044961022799544484) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 1613893) (lf 68727060930661) (lf 3342701)) (node (lf 1417261) (lf 909391) (lf 13577312604388730732592) (lf 102265050841116))) (node (node (node (lf 918820095555379332) (lf 16913129596) (lf 918820095555379332) (lf 918820095555379332)) (lf 3959840787) (lf 15101321435) (lf 141304359002353)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 1908841) (lf 3391797)) (node (lf 125905692565637) (lf 1646665) (lf 139104127639725) (lf 3375481)) (node (lf 8707709974640019669132) (lf 132505178546321) (lf 974899) (lf 126455112319016))) (node (node (node (lf 9731940489) (lf 131956831289446) (lf 9731940489) (lf 9731940489)) (lf 846777897163571348) (lf 9445746397716005126304) (lf 3227907)) (node (lf 87046200935750735069642768) (lf 17114341567) (lf 62129453998121) (lf 3211591)) (node (lf 15503581351) (lf 1695949) (lf 69826572574827) (lf 3383707)) (node (lf 11745452199) (lf 6510256153) (lf 8523800679) (lf 125356405981236))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565599039546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 6510157849) (lf 8389615707)) (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 1564857) (lf 7181475939) (lf 3350935)) (node (lf 105563922071696) (lf 17114325167) (lf 132506789404873) (lf 3260747)) (node (lf 10920940892388331929636) (lf 1794243) (lf 110620845065368920025317422) (lf 11274616839))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 62126769446953) (lf 68725987057755) (lf 1711436586065690716)) (node (lf 46732801187861) (lf 138001260044443) (lf 59930162274341) (lf 3162395)) (node (lf 29140078338083) (lf 9445602264933595480224) (lf 16040943843) (lf 3514795)) (node (lf 96218878664867) (lf 14027432077) (lf 1974385) (lf 647192))) (node (node (node (lf 110512261177481) (lf 131954818023496) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 139103322218653) (lf 14093884496544902529118)) (node (lf 14631256219) (lf 139100906021021) (lf 108203214782563847118798918) (lf 3424553)) (node (lf 99517413499043) (lf 55531042021381) (lf 68726792429645) (lf 3342703)) (node (lf 11068532859376786292748) (lf 62128917192781) (lf 132507192074417) (lf 94569274638376))) (node (node (node (lf 1433745) (lf 16912449620) (lf 1433745) (lf 1433745)) (lf 1466531) (lf 1843297) (lf 141304358772929)) (node (lf 6375858207) (lf 35738356244511) (lf 7584161895) (lf 3522875)) (node (lf 1368103) (lf 1044949476249747652) (lf 139104396091565) (lf 3539321)) (node (lf 4228259887) (lf 12470404363979179180050) (lf 679987) (lf 105564659515436)))) (node (node (node (node (lf 13020446852) (lf 131953878499386) (lf 13020446852) (lf 13020446852)) (lf 35737416622125) (lf 6376104027) (lf 8255266875)) (node (lf 7674638256168252833928) (lf 12953526453) (lf 15504023779) (lf 3547567)) (node (lf 2885984291) (lf 1441187619047604256) (lf 132506789388457) (lf 3244369)) (node (lf 10920940892388331913224) (lf 1679437) (lf 132507192090799) (lf 15301640199))) (node (node (node (lf 13221666949) (lf 1597524) (lf 13221666949) (lf 13221666949)) (lf 97318524526761) (lf 68725987057749) (lf 208915598770268)) (node (lf 10470203524) (lf 9224227824150619963546) (lf 13134568224772871192612) (lf 3178785)) (node (lf 55528357437477) (lf 581699) (lf 9224444023324234498218) (lf 3391845)) (node (lf 129205167038635) (lf 15906611405) (lf 62129856913489) (lf 15301640216))) (node (node (node (lf 24740957888517) (lf 1695828) (lf 24740957888517) (lf 24740957888517)) (lf 7084346957107568115856) (lf 1135030266232520860) (lf 14093884494345342271550)) (node (lf 10478164982626875768844) (lf 106115557073053) (lf 131407277777123) (lf 3244331)) (node (lf 95119098552453) (lf 125907571875973) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 130303739125901) (lf 132505178579145) (lf 9445818464107210014896) (lf 11274838056))) (node (node (node (lf 3288473613) (lf 131956428636256) (lf 3288473613) (lf 3288473613)) (lf 169328347856932) (lf 53332555735073) (lf 141303419248833)) (node (lf 53330676293663) (lf 69823216705583) (lf 7584161893) (lf 3408193)) (node (lf 11342766243) (lf 1044949476249747592) (lf 130307497500845) (lf 3391869)) (node (lf 4228243495) (lf 5704818709) (lf 2056371) (lf 102266661453876)))) (node (node (node (node (lf 2483134469) (lf 109964048269376) (lf 2483134469) (lf 2483134469)) (lf 62126769446959) (lf 14967087323) (lf 16980598971)) (node (lf 29138736029715) (lf 105565532881064) (lf 15504007331) (lf 3162383)) (node (lf 15235063971) (lf 106115691421857) (lf 1925227) (lf 3424597)) (node (lf 6789194545579406164104) (lf 5436448781) (lf 140203773485287) (lf 11274616856))) (node (node (node (lf 581639) (lf 16107044931) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 68725718556701) (lf 139104127525053)) (node (lf 2214797321) (lf 106115557187757) (lf 130307497435301) (lf 3195173)) (node (lf 29140078338053) (lf 1630403) (lf 68726792478821) (lf 3359079)) (node (lf 1053944579064430763) (lf 663631) (lf 13577312605488510992432) (lf 17046683672))) (node (node (node (lf 112711552868493) (lf 16107044943) (lf 112711552868493) (lf 112711552868493)) (lf 3959857203) (lf 69825498701915) (lf 1153061709118423230)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 1044962122311188646) (lf 3178801)) (node (lf 125905424130181) (lf 1630279) (lf 132507057873069) (lf 3391859)) (node (lf 8707709976289488486564) (lf 132505178579089) (lf 9445818463007429755056) (lf 13892911144))) (node (node (node (lf 3288604689) (lf 131956697071716) (lf 3288604689) (lf 3288604689)) (lf 169328347742228) (lf 1153045214564942032) (lf 1157563658807279808)) (node (lf 35736342700049) (lf 106115691405487) (lf 57731139051561) (lf 3547567)) (node (lf 15503532199) (lf 745539) (lf 9298240007368015970476) (lf 3506557)) (node (lf 11879702695) (lf 1728711) (lf 137454121795762) (lf 13893009460)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125357211287616) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416605713) (lf 14967070875) (lf 16846250171)) (node (lf 46731190542357) (lf 11585104751532957909018) (lf 57731139264549) (lf 3293455)) (node (lf 8338730055520019054755) (lf 141300197695649) (lf 7449960491) (lf 3244383)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 8855513644349823500462) (lf 12885426200))) (node (node (node (lf 40134926082057) (lf 13422461000) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 123709890977949) (lf 1139548160517701820)) (node (lf 50031738724379) (lf 103916399665309) (lf 1062975421309026468) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 55530505183301) (lf 62129722662989) (lf 3211631)) (node (lf 59926672416811) (lf 1712335) (lf 132507192107241) (lf 13087506460))) (node (node (node (lf 918828891648401540) (lf 15033172052) (lf 918828891648401540) (lf 918828891648401540)) (lf 1482931) (lf 140202833862875) (lf 141304359002337)) (node (lf 2214846491) (lf 9298023808194401632412) (lf 62129454243941) (lf 3424565)) (node (lf 125906229436549) (lf 5436416069) (lf 139104396091621) (lf 3408249)) (node (lf 8707709976289488437388) (lf 132506252353681) (lf 1007715) (lf 131952670539816))) (node (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 828761849185206420) (lf 1153045214564843680) (lf 3252619)) (node (lf 106113677893777) (lf 140200686117039) (lf 7047028777) (lf 3227975)) (node (lf 1035923583082487970) (lf 1679555) (lf 69826572574823) (lf 3408255)) (node (lf 12819226795) (lf 696393) (lf 25233899624) (lf 126455917625396))))) (node (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (lf 8781505959783715651750) (lf 794649) (lf 8389615675)) (node (lf 11879587985) (lf 1515687) (lf 6778806307) (lf 3449251)) (node (lf 123156108116112) (lf 1581121) (lf 132506789404841) (lf 3293515)) (node (lf 89464347790445215167578120) (lf 1925315) (lf 110621361574202983892762670) (lf 13422362631))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (lf 62125695639569) (lf 68725718605909) (lf 208915598884972)) (node (lf 46732801122309) (lf 7010609527555859234970) (lf 13134568226422340206660) (lf 3244315)) (node (lf 55528357404707) (lf 9445602264933327044768) (lf 16846282987) (lf 3309923)) (node (lf 102816082665643) (lf 14832738501) (lf 62129856946281) (lf 1695768))) (node (node (node (lf 92368641532036) (lf 138551887888456) (lf 92368641532036) (lf 92368641532036)) (lf 132504104607913) (lf 139103053652125) (lf 14093884496544902529086)) (node (lf 1286173) (lf 106115557138605) (lf 108203214782563847118798886) (lf 3457321)) (node (lf 125905692565667) (lf 97926090784102505085681668) (lf 68726792429613) (lf 3375473)) (node (lf 11068532859376786243596) (lf 62128917192777) (lf 141303419347177) (lf 98967321215016))) (node (node (node (lf 13825851536) (lf 17046683732) (lf 13825851536) (lf 13825851536)) (lf 12550824099) (lf 6510338141) (lf 141304224686305)) (node (lf 1318945) (lf 69823350956091) (lf 62129454243881) (lf 3277119)) (node (lf 56628003282983) (lf 936859236700815496) (lf 132507057627309) (lf 3187075)) (node (lf 7449485359) (lf 1794259) (lf 13651140118577370775602) (lf 13087637548)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (lf 62125695688749) (lf 6241869907) (lf 17114833147)) (node (lf 1812111379) (lf 12416622761) (lf 15772459235) (lf 3383707)) (node (lf 6644080675) (lf 1441187619047604256) (lf 128108474212521) (lf 3342673)) (node (lf 97318121824393) (lf 5436448837) (lf 140203907735783) (lf 16107044871))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 106114751783085) (lf 68725987057741) (lf 141304224768237)) (node (lf 12080816260) (lf 9224218816401005428890) (lf 13134568226422339960868) (lf 3244321)) (node (lf 29139809902597) (lf 680003) (lf 1941613) (lf 3424613)) (node (lf 129205167022243) (lf 14832738445) (lf 62129856913457) (lf 15435874328))) (node (node (node (lf 9887797112474236461060) (lf 15033172047) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8855234388183685070992) (lf 1135028616763637916) (lf 140203773386943)) (node (lf 121506572230805) (lf 139101174472877) (lf 131407277777063) (lf 3309867)) (node (lf 125905692598437) (lf 125907840311429) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 130304007577765) (lf 114912724066449) (lf 8892402629997261095088) (lf 13087604776))) (node (node (node (lf 2214731785) (lf 138553498501216) (lf 2214731785) (lf 2214731785)) (lf 169328347856916) (lf 123710025212065) (lf 1157564759124345024)) (node (lf 35736342732825) (lf 69823216705567) (lf 62129454227497) (lf 3440961)) (node (lf 127004935774371) (lf 1044949476249731208) (lf 139104127393965) (lf 3416479)) (node (lf 7449468967) (lf 51132995510293) (lf 1859795) (lf 105565196386356)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 14832853203) (lf 17114816747)) (node (lf 29139004465171) (lf 1531963) (lf 15772442787) (lf 3211535)) (node (lf 11476983971) (lf 106115557171361) (lf 7449976939) (lf 3178845)) (node (lf 8560118009301034123428) (lf 6241755205) (lf 140203773485231) (lf 11543085080))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 68725718491165) (lf 1153060609606910172)) (node (lf 1261025489527668744) (lf 106115557187741) (lf 1062977070778040516) (lf 3227941)) (node (lf 55528894341157) (lf 1728707) (lf 59930565189677) (lf 3178861)) (node (lf 1053944578930204834) (lf 647239) (lf 13577312605488510795824) (lf 92369446043676))) (node (node (node (lf 95118293049477) (lf 16107823216) (lf 95118293049477) (lf 95118293049477)) (lf 3557187619) (lf 69825498701855) (lf 1153061708313116862)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1071984270166769830) (lf 3326257)) (node (lf 99517413499013) (lf 12027628456416746422278) (lf 139104127639781) (lf 3424627)) (node (lf 8707655931444491223180) (lf 132506252353737) (lf 1007735) (lf 11274977320))) (node (node (node (lf 5436088337) (lf 138553766936676) (lf 5436088337) (lf 5436088337)) (lf 103916265447573) (lf 1013431976714698912) (lf 3162371)) (node (lf 53330676293657) (lf 140200686117051) (lf 7584161865) (lf 3178821)) (node (lf 127005338427555) (lf 876635) (lf 9298226494919463764140) (lf 3539325)) (node (lf 12819243183) (lf 14899888326) (lf 1040503) (lf 12080283700)))) (node (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 62126769446957) (lf 14698569883) (lf 16846119099)) (node (lf 29138736029701) (lf 11585104751532957843482) (lf 59930162520101) (lf 3326223)) (node (lf 1351717) (lf 7121298999747529801888) (lf 16040960235) (lf 3277151)) (node (lf 1400875) (lf 14027432133) (lf 9372026984762365821102) (lf 548888))) (node (node (node (lf 79791760533807327459983364) (lf 123158724870216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766673) (lf 139103053766813) (lf 1153060608667254972)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 1062977070777794724) (lf 3326247)) (node (lf 95119098552483) (lf 55531042054213) (lf 62129722662957) (lf 3244399)) (node (lf 59926403964965) (lf 1827023) (lf 141303419363565) (lf 13892812828))) (node (node (node (lf 385041) (lf 15301640276) (lf 385041) (lf 385041)) (lf 12550840499) (lf 17114603743) (lf 141304359002305)) (node (lf 4228128799) (lf 9298010295745849426076) (lf 7047274597) (lf 3473717)) (node (lf 6641602578041397330052) (lf 57729796874309) (lf 132507057823949) (lf 3424633)) (node (lf 1433647) (lf 8855378520966094717072) (lf 1007699) (lf 138549740404776))) (node (node (node (lf 14026940557) (lf 139653412798566) (lf 14026940557) (lf 14026940557)) (lf 846776247694688404) (lf 1153045214430625952) (lf 3285391)) (node (lf 123705863938193) (lf 12819325103) (lf 132506789404901) (lf 3342663)) (node (lf 1384489) (lf 1794253) (lf 62129856897071) (lf 3441023)) (node (lf 16040452267) (lf 5704851481) (lf 2056315) (lf 131953475846196))))))
set_option maxRecDepth 524288 in
private def p2459456 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2472293c6570caa0f042f68527051605d42ce4a4b860a019a524c6650f3922761c0889c948f0f041de85d2948b17642544a4187f22902521c263056e0aaa0b9c1730b32134a520c4010f5528fe27c85fc88a3142c25b444d88a20dfc22649b1808626c2513c6dd04dd263e2468a268dbb1b744c78628947b0c0432a4a3b88460fac23b826f08a61b7447386449473123424785a2946f14a40d94a3582aa12e2519c13f0352074a518c1a9023928be1248a2d808a066a515c6010c9119de3b3867700091be63ac86f894531d7c3b0874a8d231d643484a278b1e1342512c4950be91b0639a86c0944722941854a218c0e287e2188628943b0a4c14047098e120de250dc25f057609fa50cc13109de0632396c76f0e59285e297863c942b0bcc145462b8bc2178c3158a138e6212a2508c2bd04f1279e1ac89a709a2124c1c54921867e279a363c9210d8d283e3138a0d91da16ea505c23f045e019a36ac6d500c524b63128731925a1cc2504c2c704f11a8e29d86268d1b1a3435149e18c1e278443346978d2e018a503c0c501ad1a2634486c693c7278c0c2470b80c61c2c3b38694940b15bc4e84a03879a1752500c28f13ff05d414549fd85aa27a60a589e893f70a3413c49f9805602b24fbc3a3074218fa362c7610d8927d62f689f382a60a4c13c49f182b209fa4f7c3ab097927b627f84b8915f0c3c45786c48e071c0c1bc49eb81de0c2a4f4c28f04f1279e24184a693c705944f149e5844a0c424f1c2e10515278630789d493bf17e443f49dd8bd2276e28784b893b3140c25c49d78126036a4eac4010f69274e28885d48e3305b414547058e3219fe1bc867f0e09274602c81dc939f07ec08b81b8939b100443348a38bd2123c451863693970d3425d46878dba1b7c34386890ee21cc431585dd0951272616181ad03b5271e12a88d2934b123428189a4938b05540cc84b909760ea40118350938712341ac850109a922f631388bd06111cb6396876d12c312a42ee86268c9b193431c83a712c1270607b88ef0c4d26fe447826c937b028413a49bb84c60bcc15549b98836030a4dbc2b304be09e24dac06305e21a6c3a086e69367224c31349b182aa0662350c08700cd02a600280a90cee1d9c350497d859625f24d7c2cb0c7526b62c7899f0ba526ae2b185ca9353154c2e549a788b60f9c1fb49a5828612e211ac23500cd268e0ba84d49343163c0ba84d29273183c49c499f849608dc033499d8f2610043e0499b8bee17f24ccc08703f2019a4cbc48309512656155841d0cb1264e30086269323231c313498f8ec21dc24afc51f0b3e08140ff82a88c9b18fc31d85530ac6257a325c64d0bae192a4c6c60b0535262e25588ab915609b24c4c8630cce21724c3c20303f2066a4c2c7610e292446333891093071784314498180ce25de0d3897692ff069c033497d8cbe23c24bdc491097125e6380837892ef0bfc154497582a609f24b9c60f0ca925c6181806692df117c32a496d86b21ff24b5c1a9055d25a630a861b1109259e17a806692af0aac4ab82ae92cb0b1431d468f8d1e1de43244963879611fa4b0c61112bf184c1c5495d85fa019a4adc1a903a92566133800c92af07f40334955911e17f24a9c48d096d254616a814504fd253e2b584b8929b0c444848274929714bc2e749498aba12e24a3c23d0aca17524a2c10508fd250e0a5823d033925061d483a70c6d24fe2fc83590f5d24f616a82789277183c31b49398b1e194a49bc7310bfa1a243b149358c360ac2499c6010a8e189a498c6f3062124be30386288da3071c3688626925b1d3c3b9492b8906137c255492985f6194a493c271115612aa492c1f700cd248e11981710335248634486de923f17941f846ab8d1a1aaa368c7730e9e1b42448c8910e592476119806692371d2448cc76f0e59245e0a08278922b0bdc155491384c209e2488c5650c71243e1eb85d4919713b42fe88b1061d1bce37988cb0bf924361ac84d4921715ac31c49098db61bb2483c5ed0c79241626f85fc905b20b4006490389ca17f2480c84d00cd23fe1eb847e8e5f1d843974807900e003247ec2470ba523ee1f385f491f3097413f48f78be212ea47ac06306f21a5c479c7690e0123c6307863891df22f418848ed91761d22475c8e90e8d237646e877891d31dec3bc48e78ec21dfa472c7610ebd238e246850309a52386077831091bf114c32248dd8ef61baa03fc5610486077403f85d491b7110c21e838a91b31a3437048d7886a18a23a9c7530bcd235602981dc8dff1bfc342c0630d0a1a7a469c12b04d9234609b826c919f03f403348cd8206019a465c68d0ec923262b081590971231e44d8770918b095413748c383ba076408981b8918322f418548bf8c5222f637688bb8ede1db245ac153116922e61ee847a916f0a4c19047358ef61cd245ac50d0492067404285d491670c2c458c75f115f1d8437748ad800a018c33c87690d2d19f6002867b8cfa19ea455c6df11531d3c39848a784aa09b2452c68d0de51c4e3b78712914710ec220838a914300141bc867b0eb21c0a44fc2cb0c7122761c4844e91371a1c36e48998c0e189a44bc627112b17f4449c76d11231dbc3ae488f8eba1b6e3b786da8dab1a543b386d4911b185c30c838a911703fc0334889859a04041924387870e0032443c21f0611) (q (ReplayFast.packedGroup 6 0x124e2c48d0be9268e52389a2935b00244e249818cca26b24afc26313010f8e1dd83e28c9b0ccc32643c18782257a4cac61f1329228e19c88a2947317e448149058bf2241251bc2f3148528be2888a2e9393156c4e4497789be265a4a8c26312ed248e130895087cb0a44491416b806605aa0b4c03302d10cbe19783e489170cc42454585877616122c3c3bb0b0d11661dc8458868f0cac1a3403f806200fa1abc03506ad0f261da83c893330f0451c48e78602239a1efc3c113310efe1df86a086a30ccc1a843bd877a0f7a1f0c3bd07c116761e0859c88c70efc231459b8782166a2cfc3c10b3d16861e085a089330ce424c45a38782168a4dcc1ff146d1db606789b88397072c540876c95230f640334a8f85f6198c1934a8d8afa120c263476d933a10d43b64a8b8cca2a1e22f847895030ac415a81cb05e60c9418f8291080229043c987950cda199421a87b10f6a13e452cc6010bee29642fe4a5d86b2134234dc69b00c5289e21a8a2683972a040e548e78c3619620e5c2b1059a035413481cb14822a1c4738325063e199414884010f621e543da879b09f217dc52e4a8984b2095c097867c91cf0b3417c8a4f00a6035c06d80af018a001c015838911cd2a1e166866d064a293c02988b901ae107406241cb8562035413482f3039610043d048f388b20de4479871a8cf319e400248e78372074a3afc75f11ce191a542c4f309f221d252ec5fd0dc31d7c3b287610dea1dc4370880c8ef706ac0ea46e58dea1b92371c77b0dc52496043892490230a54145473d89220472343c5e309510a9e22f847a8397098c1608a790d0e297402c81cb07160304153468790221a1c39e4a5d81b600ac057468f88a61a3a4bfc4a912b3178c13848db88be0f5c23a468785820164343473d85821cf406d80d703a6030429180af0716007c1d1808c90230b040ea81dd0352015c00647538ef61d4a406c8c507d624ba3bcc1a905511a1e02b81cd12b20ab415480c10d0d1cf6160897f03a51c0630e82a88d4f06ac08e467b817e001433d86a687c70de42c287010ed21cf2072c8e90eb5035607280d506f710043cb40d58c4603541bd82b114160f8a226c3ad075e07621f1c4230eda113430083e30c46108c15a826314a6113c1d683af03ba047c2008793014a18a44638274889b108c226876d94ba29fa226c3e30c460dec22682b504c6294c22783ad075e07640d388cd064a19944ea47418a4e19540b887158bda0a2a1f1c62306f6113421182e105f60bcc3a08811149e0f8c3b5876d0bee1dec3b787790eba28ac22988db10190f8e17982fb05c2188c1bd844d08461d043b587710ef61d843bc8715102218042fb86471456114c52788db07fa10043d187930f620114052857d07c61eba46dc1030cda0f7423e481194ba2042406ca5d0bfa203427c87c8845f164c2e840d594820ac406a822f047e2a0403348898c36194a06ac2cd0202108c06a8889063e199433682911502236c497876d0eee1dbc37a875d0dc2231405087b10f6a1e54541c4f913352a0620087a691b710043cd87a114f6236a06ac2e1059a04042118a8104aa181c497876b0eee1dec37a86e30dc20a7446280b90126028406a80530f4e293a540c2f314ff10043cd4a7d88021ec253cc263058229e253dc26314f318740d682a894ef162c3294a758c02266c449862494e71e5409887ac94e30e841d685d094df04c443a4a6d845a08ec0334a6b848608c40334a698ac212fa533c0c305552996331858f0b991ab603186950ece1ab2531c561029e12fa530c5950ca5289e0528a2694bf0efc1de847c94bb24bc3bb86f50dc2267405288c494b3224c3144741884624bc40886b58c0218a21c1c7690d690dee1bd8383089d1a6e3a0869a94af19642cc8066855b0ab42f682a694a7106420d82aa9493159c2e849a3949229621a9c33306a5261e282858f0ba52236063844e8d0f18741c542b188021e72072c401111a03943ce82b114a90b7e1aa86868563294c15884230ebe1d843b886290c021ed2158c1bb08461ed430086290eee1bd437089a305621e5409585fd04ea295c05281010f250ac61eb866d08461804314876b0ef61de43d387a10c4609a428882470ba629642bc843d0832106c32382e105220c9c19088cd05be07fc4c382b10086256252dc1710515295e26d866d07ae11f41df84151492295c52c46dd8c021b7252cc5d30baa0eb428f838a94af0efc4cf40e588021ec420080e514ab0ff43d14a538bee1ed24f3c2e113bf15e432340e5880203944d1c3f90f551a7e20b841507ed14960ba89c30f59083e2fb89de81cb2234200846506b6108c2a1862d0eda1dbc3ae87490ed61dec3bc87b50f061e9430085f7147e1e5407285250f5d03962fb857d09ca191432385b30b6a039403c820f00c61a7c37487230e1e11641b883c88a4b1e9c3d0850906b2269c52889e7071614944d14a51874e0e841b248df8af2237a1f1c50906b20dac1fb833b07c60fc2527c2f900cd1a1e19d83648c5718ac343826c9087210c27e84e90fb52926199833506c9210e3e884eb108522364468a410802108c3ce87950cca0bec22f86550bfe186c3cd86dd138d223652084010376188c1348a490f421e743d382fb0522293c32a85ed0c362234145844302e20b7c4668322949f11bc1938a4d848a) (ReplayFast.packedGroup 6 0x1bac42e88e908f22a5622986489487219c2038a8710b927de31f89f710c6158c2a98a370c2618ea4fbc7a9166a182c2fb863f0a5e212c42687890c76290c30886130fd628dc10d838d13ee15a442f812d080e266c42e875b0eca1d7423d88e90d9224642298aeb031a13ec2578649007200ec1a382ef15292cd64f0863a94ff04c411288a70dbe1b6c34486ed143202d418840f7901629fc26d84f309fa13ac27c885f107a21844318989091a19a432d881910ce0b9c07b85f70c160c2c37588e90c8e2cc62bc8a5c95271d9445288d91662271c40c82cf0fd529fe4058a7f10ce17dc2fe8765114a2a4c43189890cd220641738b3381ee0c2a549c8670bee17f43b288a515262cc61738b2f844a0c22596c40713112cae0ae8b29829220b258cca07146d2a5637c868095272064335857a946f213451b4a7f8cba15ee203885c841729fc200820b09e613f427584f916521eb43d187af0f6217a42b9856315b5082e3cd8b2b041617dc2fe8765114a23642bd879904aa271c1378797014a0b643c9457b85960b543ce8b010f2d082e3cd8b2b0c7e17dc3d385fd0eb61d943b188e9114a1b2446c869d0c762a543cb8b01138e1e743cc8573071a158c2b487b10f5a086c096857b041515ce30986110f4e0024549420b8f4e2a543cb820b0c7618442f6863f0a5e182c3d287830f3e169410d85730b76063458c89f700e61924229845708f61eaa595cb270f692ca627984f90f5a2c8c3d84b27950e2902592c4a90bb217f2591c55d0c6d214e42b8852843308640c6420b8c160bb4105864703de0612590c5650ade003242bc55d0ad2003642b800b00120032429c87510a6158c00580090e492c1e1eb847a94ff2c1c53f4b1d83261c0a091c123095127ee12e89fa960f10045838b1c963f031c0564b1d8f3a19ac5204a938f4e18443098a9296370b2c57f4b1985c20a34145827902ca047c0c24b07960e1ec43338a40962f03cc1854b15828a27440054b07960e2c4e1738b118bee2c3e27c8b0d844a2c2e2fe8b098eca22941844b078f6a19745204b05830a00440c54b0381561d3a580c2e7152d2bfe12e828d04f50eee1da83bb0b712bf619b83390be9129610981ed03e2061425285b495f70b2c06389f984ba0a3413d89f904f12be607582e506152bde10882e306112bd62b5863c95e71c6c22c4af181be03843244aef87760ee43224aeb8c160bb42c086468fab1f545754aed85ce1922575c00900161c42574c2e715712b9e00380ae95cb1aec0b54ae38afa17ec3224ae186b2136256fc0af01b514c629884850951192e2dc84690c9515ee2bd85310b6911461a4845095bb11843284adb8692140425b405580aa230a56cc57d15722b5e47585b4940f01645034ad58c22155c31e4ad3921209b251bc009146d2b4617389ea959f16d41708acd8af2194a565c2d70c752a965058328902f205c5524ac987fe2052562c8c505ce2b12563c3ff10891c9e0048726958b24241854ac385d20bac3404ac18906138c2544aa78ad2155c3fac7f5154d2afe09684a8957b0f0c23f4abb87f621b248dc91b0b692ae63058aac956f0a1c4e14ab589a21354101859e9567026405388a0956307e42ce4aaf867e12aa46ec60b05ce0c2446e8aad8bf615f43234aab82ae1d3a403c009100d2aa61678a9f8aca18fa22bc45508ae23d227dc03d09f60632521ca9f14852a760048a9c954f002c0048728954b002c004874c948f20245234aa3952e1bb436d88d2948f2a7c5234a95953e2a52550c0050d9e068a54fc63b0c7e1844309856f00112a76005870695370d642688a998bde0fda54bc21706112a5631d863f0c22184c2b78a9380161d3a540c35906cd291e31d863f0c22184c2b788078016201a393c00b0e4d290e31d863f0c22184c2b78a37801620b24bcc12d0319257e2ca84d0915b1f4c3e688ac926b0b0402981d2922b085429988f491ab0b0446a483b8c021d6c3b2875d11d2229445d8a2b06160c2431480e1081a116403a86850e4520e62ca84930a5920de0d48701001520ce3da840710e120a6203874e9027098c18089348fe311e423b83d70cdd1f9e23b847f08be29ac33747cf84ce0e123dec0c10c3e28da0c9c25704b219f20c8c19103260a2a390c5f7041e05e439047a184c60c043b7c61b05511da630d89148ecf1f6429d87dc8ec3099c1574759909a06a40d6800910591d5e014805a876f19dc33e86b30e06151409d416383b2074c2aa8561001600240b1438b8582257a1abc3b7065a0d5a005c00b07150026004838a801b20dc0064755907200323a7c7a100191d36409800c8e531fc400647278f7a0032392c83300191c8641d800c8e231f3c00647078fce0032374c82900190e161c2800c866b0cd40064337866e00321bec37d00190cce199800c86730ce400646838dd21a0a36bc6e90dad1afe37486be8d531ba435443798e420de2031c72100c5001639080048d771d6435d46b78eb21ada37ec7590df91bd63b489788cf31da433c468b8ece1a2a365c7670d951a963b386a48d931bd436446d38dea1b4a2f3c7610bcd1a663b78698803b1c9400e469d8e9e1d322f3c7570bcd1a663aa85e689171c9c24546958e52122a197c711065d0de6383837880c71a74031468b8d2a018a340c69900c50076345801c800b1a0400246838d06))) (q (q (ReplayFast.packedGroup 6 0x172a3f3c4f909fa10043cc87a30f620fe43d583d70fce1fc6336847e8fcf13e43d884fd0f46136c27587af09e61eb41fc87ab07ae09543d386070c461e7457688710f2e15844b187b505ce1fc43f384530b9e28ac2bc877d147622ec3144963954a258a438c4db0bee2a1c5458870950f136c5498a8691ff03dc303851909f213ac27e84f309b6188c5af87a910be20f44308863091a23245a3840711fe21725a3cb470af52d7e28c84f909d613f427984db01ee10043d687a30f5e1ec424688c90f2e2bb41fc87ab11ff19b447f4a8b8bee083c42483d713860d640bc836d06ca008c1994a8789b62a1c5454b478fd6206412688670bee2c0417386eb11d22c1e54a87f0849b19841268b070abe154422e8a36964f0d8c2e54aed95da23fc5204aed8f3a181c3118aa50f6a19c42fb8b0105ce0f5c375868f08ed2a963308a40909f15e4322424d891a163c26985cb0b9a0f740fa824c8f17213c3c5483f86b220fa549c661151720fc4358359131d258e2c785ca927f123446445198a322c62242c485157d1b862c685d08a3303dc49f85190dc21ea228cc93f01ee14644b184010fee2a4c425882b0f122a944cd840710ce2a2c42e4aa58c0e1d745af88bb0a66189a4b1c4010f1220ac42587f71032101c5b0885d0eca17f42fb847908be219a49fc0f70a32258c57687a70f522a943d8893f0eba22ec5b28b470f252a963d38607164e150c5528796964f189c3b888e5127d2bb63d486070f3a24fc3ad875d11d222ec314842d0f562c9c23c87b508a617dc57649c185ca2d8c18549638a3203dc20089c11526181c2048407107a21744b1847f08f22a2c1ec845308b6219c4808a370bee266c3ad88e90c8a15e42be886109260d640bd84d8954b0b1c1468aa49383100428c80f7103227045494abd815620b24e0c607044a2af442f89c10a5e150c3f581590812101c41e885d16a611e422f886111ba219a55ec53b138327045078abd10b92d9e0f781e703092d9630388d696c7037414e4b5b83ce0f8a5acc58b0c2e194259dc2410395146628c8b198f361004405421184220ba418446fd8e061bf41ab480d8a0a1ee624a817909a5146607b85190f521ee4370c7990dc224fa3dcc80d0f7224fa504c15914111ee63dc87b10cda29023dcc75d1176181c31386290a8614ec21a87b916761eb253fc0db14af015c3a7480d927e1d943ae8a7f11b222ec4068798927f1e9c2fe83fd148217dc2fc87a30f6a1ebc49f845f07ee11dc2f583d91496295a53fc79d0f4a1e0c3cf86070eb61d943ae88e9114a22ec57b86270c5210b41ce84270f5629fc3d886610f6a17dc1738b5b06160c2428b8af1044623d253fc79d0c0e1d7445d8629086a1e4c2138627073a1d944528af70d921e9c3d287830f3e14cc11285430a761bd418883090f2e1eb417282d302b21a5c47c825d00d201bc581818b0922059408e81a500cd146607b8b1908021e24415884b0fee146453f8b5916bf0954303875b0eca1d7437188d91176271c462826d125e189c04a809f02420e74002867d0d9e1c0c20882a1053a07a40d14a7f909620ac3c4881916c21d9453f8b5f10c529fe3c4882b109620645b08765081220f4203885d0c46169453f866f10be28fc2fc886108be12341ac850108ee269c4af83cb146d2d8612a88a511b22bdc57c8b5d118a09b434b8095013e2d8228cc25510561e24303837716c620645b2886316be198c3ad87650eba219c46c88bb0bee264c462826d0a32025404f81210ea61a0c1974b658a6626cc5ac4b638c0e101c42e8b6310c62d7c330875b0eba219c47488bb16b6145c4c94b638c0e14cc11286270eee229446c8311016623125b0c1210cf12c6607b8b190802218c5b0866d0af52d865af875d11761d94452875b11d2212c41587890c0e206457b8af916ba189c3148685073a2d843848425081a217433088670bee0b9c5154b619032181c5af875d1176189c3ad88e90a2e2d6c43386610af52d7e2fe84070bee21743308866905f15341bc87388f171e2c41788f496bb088c07a831096b717dc1738646963303dc58c84011032181c5ac875d1176189c2a187eb0a76217c1638b3a96b3266c20388670cca21725abc40910791c1638284388f730b2416387b896ab10cc2a0862496770a3412e8279090f05740ac81490e0d048e2438122963316943038623060e089433a866f08021e24415884b081220f422f84770786283c29785430a76150429987eb10be05645a988610bf228fc3b28763114a1a74188830916762bdc2dc80f501de0b8447a85790f821964205861705a62c625a9c48d0a0212e23c6c85110621e3447a4b5182921c4207bc0f716952d3e17d896e969b23a445286470b5e0c225a5c7d7169310043ca4b4785922d16146899f06512d0e17d828d064504ce07a8680807300e4099818c81ef03dc5a0c7b3167f10044324b3d831a042c0c54b3b85ca03ac1874b3982d6062a59bc05907652cd612e828d05f60a2a521c25b0cf927de2da85bb03de1c2e38583c890b715e4296420b90b6002c004875481ef082c40587a901ee27dc27984fd09d613e442f883d10c2218c591855d091a18443098adb146d27de3d489f714862a4e4318409080e20f447f885c9487290c59a87f71526266a59aca430c1617dc16582d510321fac1738b01080e) (ReplayFast.packedGroup 6 0x18ea483c90704fd30ee36d88bb130609ba4b5c0a303250ee616080c10c3e1f3c4b54227844e084c1dc4c39863a093261bc4f90e5e239425485d9147d1dbe17b876e923715f448d4c358ba60e8c2e641bf84aa1d6c3b2875d0dc6236445d82a104da06fc3134c33835e1d82618c0c101ad1b462a3812d0da130be2a9863e985b015c0ee4c2b8c9207c43224c298bd2195253bc61714ed1d8630e8760984f154425c4c058c3e030415547018a461c021dbc131076d2fd62a2842f0c59188657e8387070a18825ccc12f024219f2356c6ad01f528c61338495027e28c24bcc4f512f12e2e2b3855504152c560d685550b1214b2548c5ef096d27de01989f688ab0cb422a4a5f84522e624fbc3bb13ed129627784a4867b0cac19e49b1859a2e2a4d6ca5f1521115e1698b1487730ee422b46fd85221bf222ac3b908a92476148891c932f139c4cb4677865619da456c785115920de1338836924326c44d647bf8a061efa119c291046514de12a853689c313844904bc78a1e30125e0c66317e927b624689ec95b7123456d44518abe1142590c50517812aa62ae8bc6953b156c59048578aae215a41cc6171071257e3348aa89013124c4af47e98fd22a72403c809100d27be30e89ee8eaf0eac3ab417d822e05f2612c2cb16e11b1e363826c984706b41574c218ab618e21dec39f0779307e16c855b0c7d307617a82af022606ca60dc07700ea16da60cc17516dd09161228be897d70bcc486c26305151bf652681750a122fac486445588aa1bf24d8c50f13612fae2f881750a122faa60bc50f096d2dbe2818b6e982b155c31c43e58a8621da119c3e502e208cc60a8021032d3056032804907c906665f1804903310bfe131817105fe0a2a5f6c4470c7d23de00f802311ee09f21a0cbed0f650cf619e83411141304e30d83010ca53046180896e981f175c3134c0d82e20c141454a878a762a1c5f94c0b832e00840cd471984ca1c62604c54313252fae145819b008a293a3a3c5fb0afa14ec26e8bb30b6a0b843a3828b0e6a05945f54c078a7610b42da88ed0c49237e1ac8a5d11be0fda2c1c5fb05d2160c3234c05808605540ce43e187460f825d9c6010a762eca601c14102a21d3a48bc261122d2a9629d8aa49803185412f82bf055525260a9894897ff0ea41a94bfd9032087c3f54bfb85922bfa5d8c53b17622fca5fcc2f306412fde29d87ac97eb0bf42c9865297e714ec5f8c48309ba12a2546c5fb15192fbe28f85a297db22ec4994beb890613742634be9808a06725f3c45d0c3219525f2c02306a520fe13283348f5720fc3d583ff10b92f8e0cb808303312f8606182ae97bf029404d87a88f7f12340aa8143066a1352393c7bf0e4d27be30a861f041508060fe8201023923ee30c88fa87630ec44f74bdd8292244a3bdc5550ef52f6e33182fb06412f660988259012a09c25ebc6030a6a189a5eaca1312652eae2158baa974309d413680970146178412b89830cfa189c21584371741256609b854704da178431346f78676024c4ac84aa8cef19dc37b834697a7224c4c94bd18d761a020f1c1e703c6131a49cc65b127126fe2ec85e309e604c44df85fc928f199c4a34bcf825204e40c98679179b025c1374bcb84da178c2554bc9825219f25e3c4ff12a52f1609884ae927f13fc49f4bc383ba074c2aa81b8978316242498a5c977f162424984d2977b0f5c2e94bbb80e201cc2dd43df85f60c8c1ef8320931f13fc4c74bb98bf213ac2fe4bb7847a17325dac6030a72189a5d9c4dd175d2ec63988992922b08a42a0891495af2b5c3234b638a762d8a5d7caad0afa2b5a5d6c8e915592eae30286289703088c5c04ba98bba129a5d3c27504da027c0c94ba58d2e1a0433c8193012a09ba5d1c68704d9265e29d8131132d2e2e07e8a4f17152836506862c974314d43814b9f89de04c40c24b9d823e09d25cdc2e905d623d25cbc533172d2e6610a891511ea2e5e3018626972b23641364a8984de2a2413a4a8d89ba2a325c9c3670676129a5c8c57d15492e3e16389fa971b172c1ef85d49717282c1904b898c7a17a425c4b87874e0d4a5c2c14b12792df65be84b697070ba410a830e970303e41884b7f8baa172c0fc85a2958304c45604b7d805e0d425bdc90904dd291e29f85b48fc7291c3f14b79813609d248ecb79149e24741904b7981fa09141944b77826e09d25bac2d701592dce16589f296e3157431c864d0bd212da5b7c48d09a92db628689488df7179c3b840ed81da0c2a1abc6fb06ad2da60fd8b6896d704e4138477984ce1de25b4c117036508d6124823496c7246c2534b618296097c15d82788dff09741454167898e13140b386ff06ad2d7e1eb836e968f25541374a91952211fa29bc09b04dd121629b848494930994199424384860f545244b0791de18b2576c5970ca52a964c98a9391da16d2545c8ff0a8e2a1e45487730c4d28ee31388ed0b65260629d81310c4e231c136496384820b1c19448ff8a8e2afa438c15914d11fc624888c88d530a6c14e851b017e1aa438447e78a86086c5074519844a2382153c665054d093658c851909f213ac27e84f309b603dc47f87e70f521fdc42f883d10c2218c203885d07ae093454587f110ce101c42e884b10561e24303862310322d841738781160d09361eb884d0cc2163c4c0824d0ac2)) (q (ReplayFast.packedGroup 6 0x217c40e88790c0217dc27c85fd18b61d943ae85330a82229436488bb165e0c44108818d0c520bac03784270f19073e11382c10352058c5358267092a05e408e8007077224d4622811f0f4201cc0e78863110618042fb8a850bfa26fc3b2875d11b2246445d827509560fbc31441cf80e60b0400383b9035224d46228267092a05e408e8163039e07e45358209023e1e84084860904022b82113c2c10352058c5358007077224d46228267092a05e408e8145023e1e840848a3100e6188c3fd87ff0f8e200c29d84ef18c220420fcc2c10352058c5358267092a05e400383b9126a311451885130f7213540fc846907ea17d20b1c267035212540bc811d028a0b043d081091462001c1dc8935188a07640b182f50a26089c3dc42f58582001c1dc81a904ce12540bc811d028a28c449a816303b21e84084835909b2089e1e08469040a2042084c9350352001c1dc82c11416074c0a2810905e620dc057844d01b505de3eb84f310bd04261608007077206a45058a31126a074c0a28163188a07645ff817704ce1dbc0398101119e03f423183e1008e0bd41038779106e15e42f585ff071a042411387ab07ed089e11384058fae0fec3ca422783a6047c0ec852f080a1e0c3d687b50f521e7c277842d180e18943b5877111d21cbc2988c55044e1764322440587f61014540883c82130424431464b89de06a439682e10ef217fc31389810ee2178c3978c548c131e84277853b0c3a29ec29682e10af2317c2da86010e922b5c48c8a448b4313bc48d8ac08a9f1e842d044698c3a186c2cf420183f2167a08acac90f3904265408ac70f6101ce00383b900e604246238b8b110104260398469058206a449a81d9021229ac4404109835224d416081d91416076c09f8145022a047c00383b9188a099c084861505520804170892503ee1f7442a87ff0f1e20d44318251150a022c3d088830bee17f43ad87650eba23a446c89190dee002c28a852d0af2191c2f085dd0c1209c425484ab014e02641cc88a088d30b0400383b9035224d4622887710ea185454e8201028a076a039c2c103521e841608007077206a449a8c450212216c2a78a3303b2074c2978c47023e05143c88859100221dc44287df09da17dc4cd82250eb61d943ae876311d2229436489190d3a06340c28c5517e22f142dd85b50bba11a4039858115ca2b0a2a7c2c1000e0ee40d48935188a06ec133820910fa04540a281cf156613e4325887710a220c443c86150bee266c154875b0ec60b8449288e90d3a153c632800a8a9f145429685790c8e16d42dc860907260de439c854e8c97216c55984f90582001c1dc81a9126a082443e8145039e04fc08a811f173e1694133884910ce1fdc43285f7133618543ad87650eba1d8c15488e9114a236448c869d05c224940fb830f04a2022c37b800b0a5a15e4323864b0bc22174138844513ad21261608007077206a449a8c45041221f40a281cf027e04545cf85a504ce2c244428969055224940fb82510106022c6338353001614b42d083fd15022122633c00718cb111c56f4b09841221f40a2813f02222e7c1338b0905c22042584cab309f2082442d8b0913352ace1608007077206a449a8c45041221f40a281cf027e045408f8b9f0b4a099c08487d30f9a1f1c3c287df0fb21f5c3f0861509da17dc2fe82a90eb61d943ae876305c224940fb88e911b2246434e82510a62022c37b800b0a5a15e42da86470a7a17843048ab304e121f61608007077206a449a8c4504ce076c2978c4710ee22142fb84ed0bfa1d8c34e85b50afa21f424a81790239216e5cf85a50582001c1dc81a9126a31141338823104a207430a82a905c2315c3e58c4703b224940fb82510116076c0a284ed0bee208c3f781310bfa1d6c3b2875d11d2236448c86f70016319424b885a98cb191c2f0826c8def111c1d986f701b52e7e1608007077206a449a8c45141628cc0ec81d3028a311c4008877110a1f7c279899b0eba24644df8c5488d31924112830f173e06342dd807715e20d841c7846913ed318e3d0888298c30b8432085f705e619bc3f78c3714ea0894465874b0efe108c2dd80e714560f0c234845308f61fe262fc879104a1cb62778b2f0e5a1bb245fc8830c0222fc1844c5d8a7629d2518c16f14611d9e3ec82c114d61f743b384ed18b61e843f04c5b97a6266a62cc20914d61f742be8aa498af29b45194c5583b2074c297811f0951314e1708c530ff620043fe8bb30602200a629c13118a529be3ee8a6f0ffd314e40e8873177222c4597493785c20c046218c4b041e3144440887710fa24dc5f84c51841e314443a887b112317f4448897698a33134439881f165e30dc3774c4d989a20944cb8802989f101c3d94c4d8c022ab45d7877d044a24645f9881c98971f643ef87dd0fc22ec43ed4c498fb21f743f08bb30fb531160a38c4503b5265e59786eb0dda23a448c899710f21804556420184ce06a416082a9126a001c1dc8a6b0402058a622c559188924d600383b900b2014c005861d071508060d4800707720b04133813f146624d402c800b092e08040334c478ade156c005416383b2159c0b14c458ada002a621cc43188a21cc2738874988b138c277887a98871f643ee84dd0fb505de088811702ee24d40334c41805e0cca61fc09b01de253261ec639075a) (ReplayFast.packedGroup 6 0x168444548738ada07721b7c04106960f3c1b741998a060662436c5a11499066624687bf124206620cdc48d15aa2ad2042c0850116066a3b3c2c30ecd1b7636e826c90d7124c30e8b1490d3176c5ca48518bb2214242dc02907620d4242ac4ef0951214629f84ef157d21362d08a0a8103020402348498a0a0f5c1b246c78bb61b1c0c648378bb6026c5bd8518906b176c56983109067175c2ed8980903f1fac57a885e903709745b940f981f208a418843c7878e16e2400c4ed18b51ffe11c81ca8ffb0a3c14047f98b620c223f0c6e3114a22ec14e8309138218a42088a5e8fbb1a64244813a8fb7288c3c047ab8a8218b23d3c541086e18b23d0c5430c4d1e3660e82aa8f1725ac13a476f97a205aa3b3c6150c791d860a4815d066d1d1e09582748e731114162863e8e5b0afc13d472b807e1a44340472182b2286a37bc547112d1a3e22c86448c9705346164609829628722d0c7a7080221322cdc2cb13f10f862fc83e08a9f0b9c1854531843a23d224bc2e1061111a646c88a6889b22ac25443e189be22421dcc75d17710bd6279828397a617f2113c8bb1325080626f81638bf2225a08ec8e50bf9042609888ab158102c64d98bb8815f111c21f800a8143058c1608007077206a449a8c4500e604243d08c57041e310c08e82e10ef217fc17a8209014205140ed852f015e02c20fbca7d10c502be4d980ae81631f843ed87dd0afa266c51485b4815f2ee44cd887e814301cc16081a90f4224d4084820f0702166c14182f50412047417087790bfe001c1dc8c4518ae310c14b844d040202bc2118443044e07dc1f080df0c521ddc3b988d90d921a7413a818d030a0eec05880a1006201bc0f689b517621eba100c1a90582001c49a87a118ae042410782f50702166c141811d05c21de42f48267023e076c10083ad010e2b7a226c7e10fb231643ed40af8412310c31180af18950f8622687fa815f001c05781f701ce036a0fbc1f707c21fec3ff844d8ffa200c29d83fb92362fc21f0c94d06221bb436d8919117609b431386290bc6028429d84ab07de218a050c85f01421eb20fbc81d103e209441081f70fdd0bd616081a9126a0424107811d05c20e043d0859b0506315c0398623000e0ee462281d3089a047c08881451896081c57380db01ce222c17a88190f3a0fec40d42f58352074c0a2811f03b214bc1138225160e0bd4216885f0c961fda17ac1a903a6051408f81d90a5e21a432587f8844f218c55d87b0841f29ac2b381d8823b0b0449a81a918ae1e84084838d070201cc311800707723114621859b050604740a281d303b6082429783ad074619bc1f0820f10c621ec44185fb0bfa0fe43b2886d114a11fc073830e841f089c43c8867041e232c073847f1481089e3008baf10e6218410788cb07f2039c23f886a823b188c160822718960bd429781d9041204741f0c81d103e20945d98820823b047442a878f106a21d443187ff117e14d4213870306121bb436d826d04ea029c0c9411d8a7604743fd42278582047c53781d30412089c234868e85eb310c3118c5118950a0e17981a9058224d450581d3028a0444084844d000e081c4678ade844f08245358c4883ef14ec2d0411d82fe1694621899705ea14ec43941098582001c1dc81a9126a002c41b84970c3a04240ec852d14d607dc0b1854e82130b0449a81a9000e0ee462b883705c201cc6228267044e14c408e87d90f96282c3b7810903a61f843ed811f0c0218245f9411d926a06a416083e1028a074c50582670352001c1dc800b092e0f840a2811d058220dc49a81d30412089c2988c4500e6207413387a102f20a0c4128747103d0f8616089350352001c1dc800b18ae155411385310dee311434783e08def0b0400383b9035224d46228c4309de042440e468f8582047c0e98a0b103a04c43f743e18a62089c29782c1000e0ee441b82e100e606a449a8c450d1e058c1f0881e8d1f001c1dc82c105e620da304cbad0e5514c611380070772002c2aa82c1106e0bcc4104227800e0ee400585550a5e0b0449a81a918ae125c41b8c4504ce0c1c11388750fba14c45428609028a074c08e820902ca0614361868912321d8c59246098582001c1dc81a9126a311454282e100e6318c0b1864118a114c61608007077220dc0d48935023e074c49282670016125c3b08c57060e1554100808b023a31141138a6f00e61f7443182e10c461e840bc8283110619bc43d82810c0217dc3b683f9177221b43ad868f08f5089e00383b90016155416089350352315c41b8c4500e6089c0b18623035214c408f87a1189514c617081a903a608243d08c4888d311a44cb87fb1766200a234c87302621ff217ac307189a0bd21f0c7a118990bd63968872844f058c1128307000e0ee400585550a5e0b0449a81a918ae20dc0398623188a089c2aa8c43060e14bc0d482c10ec20b8424b862304ce05140e9811d0402021c04580690f420a0c33782810eda089400387210bfa1d6c3b2876311d2229434e830f0b7616d423f85151066180453a86490b022bc41c8846d081a1e2a113cc53126d08060e9811d03ea09420fcc6df113622a43b88960839f035440c4163946201cc1608007077206a449a8c4502c61d9c16081a902c629ac1048007077224d46228267092a05e408e811f0f42042403981cf10ea)))) (q (q (ReplayFast.packedGroup 6 0x8d40ca4c57875a077257ec02b15f9315612f82a88fc718ec30a87e293fb09744fe483186620cac256883098a7085c4bc4c5183fe168a626c2d7122e2c0a625c02d0159312617082e70f36098c30a82bf180218e431d8c3d08361c044344c4783da131a622c5790b9d310e3b288d9137930c62b4863c92cb18544b24531976a14c2616c131025620ba58ec8bb176a2c725d6c43516f52c7636d8c3b04de109c58e4aa98c2a0b145d64a33964628cc5544c2b8ab606b40ea4c25887e30c236ac6d50455307624784b894af111c2b7863c80e7185431180730c7a15bc2ad88690182295c06b497f923225fa605c17511c52176520885c980f064c1364bff872e0e742574bf3880e2aca5f8c0e917992f4e36c889b0dc61bbc4e08b14948b123c5224bd1891e155c51a4bcf8ab60b0c0d689c903aa08ec02d49498a0e25225e6c6970d022f3c3c54949891a25225dec193024a09b25dbc4f30bf92ece1a684be96b715f45ad4bb185b22a7a5d6c63b187a18e421f8b9f8aa628da4adc14512b52e5610e830e9717055c13f4b7b91821ad2396c25f0e5901de03b86ac96e315ac3634b5182ba2d4219fc33f12552dbe12b825901512d6e39a88e9098e177457146c18a222d6a226c5e10bba1132265c6c109952d6e1ed836c969f089446e4abf914a236455f4b458eca17f255fc8ff155f2abc12c8bcc91ff084455d830b157e0c42271c48309c623fa4f7c2bf04f10e661cc867690f727bc43d49099212153a592c10b09912c56185830900ea08343564b098cf21ae40b44ae7828205444164ae58ac22b8644281dc8d8f1854363417d84c60aa414581fb02f92b7e184830b04461ab256ec06f0d592b4e10e83109593157428584b8958f2eac5da8ac10e1203a407886849583085c1884abf84462b0a55dc0e901e21a02557cb990f152a661618af48f171e2c1364a33874e28ca539c057105928ce554855d06a200bc4f64a318c2a18e21f1cc2b07c61912484c909114d129609588a712122c021b4c49515310086010802f06d10a9e15385f90f5e0a9c252817515762abc22f8a4f12df1e8c490c3fd0f51129625282a70f2921f62f88175124228ca252ca31094a2abc55d82a70cca0bec183817f0f66117c4b786570c36166443e87a901aa0932518c4a5157628c45574a4b859e242a434c00900161d3a3b7c599060a196227ac0330edd129615387a9054e2aec2ec8a4b0f5a13cc0bf8a7310d21ccc255833b0f3a1e0c3d284f5068a1e8c1ac8849094a1ec2525cabf15760a9c52a83590a02270c525817b02f20db403380410e9d2afe15387a895770a9c559ca410f512abe2fb82a70f692a76441832694db18645364a618c2e2982125c24b0ba9284e50986269317056c25e494f8a0e2eda477c61915b920d60a7894e8e570d2425d45a181e623bc2d047258012002c39246c7858618e22edc9b10117172c04585cc894b13bc11286c71316176c136889b0dde1b7c34e8689054e20d4597806f01be12943954a9982f213524c5c5d90bb6262a549ca930c4d2486281892088e3173423885ce9503145c5ad44f58bb213d45574a6d88c2195250fc88b0cad0a9e15385f907a526ce2888bbc854f26cc153817514da287a537c5070b1e135a536c45f149e29ae2008b56949f14241ac8a9909a929362ca849309b12476168891c948b155c25e483f8be205d426a8c0b107d28ce0ba883f16dd17ce16282aa87a7100443042a78be626cc17d89b31466186430b85f9148a287c2f9830707a6035451b82a710c10f4e2f98a1f136628cc30c86170bf21004332845f0cae218451b859907a621f423d4a338be6287c51989b2854f199422f86570b3221f415383a108f90a9e332845f0cae166443e83d3054d292e4e183d902f6019a522ca1f0be626cc2008a4487a70f4c0334a459466183c4324a338cca2d3a518c6650c1e2d3a514c4fd09e621024cfc00902bd20de12583db134517ce2f9883388021f5a2f9c40110321024200883d1366287c41b84010bf2175c22f85f310c619841eb847508fa108c07386290eee22941888209130e21822f9c83310c2117c1ac83f7134e217c2f985eb0a02270c404817b02f228dc480836f15f920de2048401107a10045148837133e21920fcc1f904d928a651488650bf2117c307865110c2163c4314a1d943a2182514c65d0cc222024cfc65d0c1e25bc23283050f82265c4cf4a238b1e14142e54a1f880e100442e4a1d90c60d644c74a0b80161ba24fcc2d915e9211627e84f91089275e32d8b22939b158c1e685ca936717dc4e649b19146194c2c9806687ff0ffc42349ad8bae1a8a4cfc87713590ffe1ff886487bf0f7c494499790ba11143e049818c76156c4b8c43f146d25ae170865492d30b8418549678b1e134a4aec8650fd61f0430782d9121516862eb8a1e815f168405740a18b420282107c5a1041d1bf62d086fc92af168461249378b42311a039c5a100e51a862d086a0923b168448e49358b4226c2467c5a1119d24962d08b70846b168411a44578b42115a48dc5a1168900262d08008919b1684536400b8b42002a45fc5a1149d22ae2d089249147168452548918b4225c2445c5a112b922162d08a6a910716844cf464d8b42193243fc5a1114521f62d088cc90f716844ab438b8b420e2a43cc5a112cd019e2d0806690ef) (q (ReplayFast.packedGroup 6 0x1ff616c8a568ff30b1461247d3858630aa360c0450d811f3615d895a8f230a9c51f478b88ca2fca304c17f10850c3e163860880e71e4c2fe8765114a221c3cb82c51482111418780e700e51d7e44387970f261e943c18309061608a410a80e70d5a29fc57880930bc209ba383c28f189a1cb22f9cb0d0f2900fe01f84e789ce10a627c8794807f0eec0008b0d0f2a17f43b288a50f4a1e0c520846506120c2c10f8229042a03a43cb8681007e27f43cc400185ce1e6c21480010776290432085f309b6139427683c184c618543c987af0e0e1eb422282c502ea0f043df8b888be71e0c2fe87630d3a1d9445282e105d60ba4520846504c618543c982c5180a17cc3cb89510ef229e43a78869029a15bc033823b13a117ce3d2821f062201dc2dc85bb0af215f429f870688530b9c3cd8a4107760b8400082630be617f43b286c90e2611943af84288be7185427c84ed0f6e1f6422285f3058a30c456a8c68813302643c2c25904dd1d7e13482630c2a0c1c3d287930f2a0a5416284f905160aa42fe81fb0eca019c452806918e110a600082eb05d20eec520861508ca1e643d287930f2a0afc222822509f218f42fe852f0eca1d8c452869d062201dc2dd400188520002389c03100661e14112852589f2062a214c7830f3e1e943af8795085208a407883110a4a1bba214c7830f3e1e943af879505d60ba45208465158600fc27284ed070713dc1c1403f8f061e9434d871f0d761e543cf80a50bfa1d6c3b2875d11b21c4c137803f179a179412b83f102d210a4265845916b51d7e27c8abf1689000617383bb00021e6c17382e104c61e64147878a80030b9c3cd83bb00021e62348c44118f100063ca84f90bfa1d8c34e87650d92229415f82250f4a1e0c06382e911fe0c4434886bb01e21d7c59c83fd00011e2e3118c3313dd1d7e11282630c2a0b84520857d0b6a14bc31e84410876299c43445b1845216060788310807f1e2c475826e800300fc000816b16090eee200800380061eca198c4890d310cb6300875b11d2191c3b288a51482119418481e71075000e53e860100060cc42d883bb132508b611680668007100400182eb0b020cb44c9853b09951c1e3d78c0b0f590cb635a8427172e18045aa8a4108ca15f427285fd0eb61cd4474832d15de23cc57146b982961ff20a8c17f051e054412f827c87770eec3fc45b18ed62d343bb43318c0217f43af85fd0eca229419888968b4f1c1c3cc45818ee2149647285fd09cf139427684cb87fa0e0e3d785250f45000e001811d88021eca001c40100061ec4520846507062c3c3c287cd0fa622b408e84010b01047630089930d6a2d5421383bb06120c2c52f85b1023a2bc21ddc6eb0dde23a447286470b4e17f21c1c4010f2a100411282eb05d218045208465147e13e462d87650eba1d8c1dd85330a82229436488bb0d3a0c4446b86b5150a109c0c5803300ee16e42be8b390d721e7c37a40038996000c3ef8881044a13e42fe8765114a0e0c18482e909f217f43b286c9114a089442c879116ba0c4456186bb016a2ce21c1c7b30007000c53e413d8eb61d9447488a515be1922001c4010f2a18042658a41044a139c51f84f90eca1d741dd88a50d9222ec184849b08ca0bac174860116aa302446b822506221ad45cb8427150a062c0c68b3d02d61ae41c186f5000604f2542c03115b9139e542860117ee225a265c4010f661ec43ca857d0c02290423284e7044a132c1dd85fd0eb61d943ae876311d2229445d869d155a160c46b85b905d601dc188411d823a1dfa63ec40b08b12fc645288d906120c2c114821517e1282e0048a0a98f7185415f86390c7630f42a98c79887621a2488c2d50aca244431f84410ae531de22282d90c7d2596222896498eb0384356413381d604ca59ccb3d16712dee3b5877711d2229456f8a2a866316ac184432b86560cc425345818c021dac3bb88e9114a191c51583090616160407082290d5922b630080a5086a289c46b8b7b1876179412b82590eee1dc407880e90dda23644c2830904ea0fc410a801b115931ce0b2818291d7006c0c9470b807600f438543bb95de23ac1dd44cb806a00c401984cb03152b7e108830b01c22b7a1fdc4e707f531c61128211165e0c4417586ac98df25041a94c6d8a2208d45f48171032d2fa6288823517d2019a635c1530f8b199c3e24b95843e291a5b0c6670a1a157443f84b6928703c45ca432d865a0cc4262462182ea18823e2c55d10fe2db2310c5070c410b7e12e8a4107fa1e8c288862102da0b7c3d6815304fa2c0c3e280ac85bf144431084df05bd188611a8c03032d0b7e1eb85110c460974320816502da0b7c2a3879712862d84021862085bf120c4c9876b0ee21cd439784c905be129a632c4270c512a962be84dd1549299e1c4861d14cd30ce3cd87b30e5a0afc30a802b0552044c3a743fb825a14fc1fd4b5f9266151c398897696a3054c5a847c5803e00b45af47078f360aec3cb41518f8a05060a5814102a21c1a3e2c7c502ae3192298c20d0a6125ee14789ee819f033c61940d3829225ea057c0d3087e02bc49b81ab03b51d5648b87550f8531a606087d493df097c4f74c6784f62f745814c65828a1c42572c15b15c9318e2b085d4929715e44a5475581561d52630c03d09fa063262fc8850ba930c62238c3098b3) (ReplayFast.packedGroup 6 0x4d458e41c787ae1e4c2868263038e11dc21e844310d2123c30e89570bea05540a18336838f1434229845b0c8a15e40e3811f12ae21a4108c349161d071e36981c70a5e08d4238405d85ce1e6c13182eb03821ecc30087a50f3e1e0c2fb800115661194183817f042e01743cc829502560f0427582110eee1e044c986b5176a152c21383e280bb085c0dd82e70f36098c17482eb05c207043c987b300021ec43d287830bee000c5598465057a301416f87650eba229436488bb1582264c35a80e7150a1ab4297842300d2132c26d84fd09d6034c3d187af160627b456d80db02ba0172265c18d023e23e458180d30a16295216fc5fd177213f43d787a3091a2c8422888688383000c273879700021ec43d983fd0f46142c0e08771130a10d4300849b09c21e540a784cb14d20b7c19d8799014a247c51344e780021ec400187b30bee0ff43d1850b15660f5c0e08777114a1dac47480c70c021e943c1849b08ca139c5d68a2b0c8e0c244a180e701d2114c2bc8209041a1a1423b85cf0e460eb463e844e89cf1ecc0e0877711b2229430087a50f3e1e0c17582e909c21e5426582df0f32289c021809904ae04d433c867d0d2e2aec56942df851e0b7a270c7b303821dc4472817f1772139a001c0030f51128e2508992868317dc276821f1615070630088d6827b14ac31f4043814a09d2001c0030bee000409e8ab308ca1e0c3d287ad0f62199c021879903821d6c3b288e9114a23641a08793088a2ec43cb8137162a0c2c13685e115e10d065598bdf09450cfe45286670f4a1e7c3c18abf152e1e4c3af87968383199c2fe84db09be13cc27887af0f2a1e8c0ba8b2106b2269c26a8869109217a44a0404380021ec433385f7110221643cd87970c160d042fe875b0eca1d7447488a51232191c1848b010af208243ca80430f5e07044d987a2838313840e0833e8683137c27987af0f2a010e1478620800717dc001813d15661e0c3d287ad0f660cb42fe84db09be13cc27887af0f2a1e8c1ac83d706da21241b4804306650cb62fb832c827b1ea42fb8001027a0b9c1708ab3060e1eb43cd87b11102098c333879906821e4c5ef83fd0f46128c3b285fd09be13cc3d7879506b22c8434886c0894700043d883fd0f460f5c3d2879f0f06236455f82750f2a04dc28889470f2d0d0633382c50e7230142b18869088a30ba09ecab315de0b9c17087a90f5a1e6c3d9813d0f322d5425187970f26110c383413d85c20b9c3cd83fd0f4617dc001813d0f2610f422188690e0e2c843cb83410f5d2bbe57787ac878317dc1e04aef95de25ba1e0c3c116892bbe2fb87a900061ecc173879b05c22bbc3cc8b550f2e2bcc251c6010bee2f7c46b8435144e1ddc3b885e511b22614472827507e2128c2fe4b558a8e24cc09b87770ee2236439788d104ea178c1f684ac95df17dc00182e70f360b845778797027a2bce3c987070142299c1a5874e827b1ecc30085f711ae1dc447285fd09be04f414784e695df1ecc30085f70a8e0d0444b813d09e60a3c3ca43e395de1bd457983e2969b04c44df84aa89cf17dc00187b30f5e139c3ca43418bee137c2fe83410eb92cf62f184ac928b185415f863c8d830f5c3608944915f00f44574b378a460aba54fc131114d25e616a8a9e915f085c45789789663087c09b8c3e961f157c25f4a8193261ad41ce840d15012c362128afc9423098c0a9828f14212c164c986b5176a0e743824afd8a9614e43844adf826e272256ec61f0be92b16077809b15892aae5d38b99012a2a22390c0a1157a1c8254cc545173529fe10a813294cf0f442b38b3694af0a0413c8261157929060ab8145105927262a38bd492b7028455e4957891e309a488c615153123fe3338b2291e7088c2c043c185d20bac45286c9157e0f04188483b869e0df23afc56518ed1d16161879a8e0f098c1608a79180a21a22f9c63b0a57158c2b942118d92229410b8a971582084417082eb150a31cc145413d8bee000c3d787b3027a18843ca413d8c021e943c1825d0bee290423284e70f2614ac3d684ff091a24fc3cb8c67057a1e6c1738b01027a1bac2fe88e909fa191c59887a28a571e4c30087a50f0611942fb84f30bfa1d7445d89330f2e14ac3cd82e7027914ae16980a116062aac14044e78c0217dc52088d70ee20ff447287a30bfa14141eb8359164213cc1b483650e9e269c434834f0f59126627484df10810f06542818c806b00d401984c885bf17dc00187b307821e542fb82de878317dc5dc86010eba22ec46b879312321e943c1825d1482119409e82e70f360af41e08c670f590f06173879b057a0974271879701422c0c13d43bb8d7e1d12000c40100010ed6147827904f6245c57e411b8a56046c24c4073948a00b413f40018bee000201fc9c9004a20ea000ca4108ca16940008073007e0ed427385fc876b1e6c30587a50f061d6c3b288e9114a2bac324830b061201d463a403f8b4a00fa039c5a507762904320803f00e6136c27284ed078210a2039c5a5077600fc3c982c51482111423280010be6266c38380730eb61d943cc821f11d2229446c879701421d7a018c3b500610fee10d83fa837f181c0df48eb8a7630da385c66912ad00c6018870a915b05fc61c4077876a01da440c66718f52166333891090770e045e7424d82fe0932057c2d9015d))) (q (q (ReplayFast.packedGroup 6 0x7e422685e314250a962c78c12841f0b0402c80d9054a083a54cc50b12492a462a1862c8df31be43864a818c360aa40ff865294df2af43e04a6987b6174a533c2e70b5718042fb875b0eca1d7447488a5117628ac3238309132616ac54044a38db21dac251826c949f00bc3d44a4581be2a12518c2b9146128d616589fa944f2eac184830b01d2297a508c25511a10ed630a83b492eb0974147897493d3151c49987770ee223643978b3d04d90176169805c926f0b540a2893703b927564ea8866930320e4530811305470a8c0fe81b085db14ec4c041eb85da0a6c0f5864693af141c4b348258d6a20924bfc7650eba23644bf49a7854e268627685fc93030a9c276844d112d258630a863a90a313bc39788e510a217f2480c4070f39236e30e8be0917b1dc43ae8c0f0bf922e61bf83890aed1eae10d87aa91031434631487f8a0e2682430c4f30bee17f43ae88bb0eca229430088f317562a6444b47e18a8e226238cc54712c11c1e30385fd0eb61d943f0875c8d83054c286819c8af70974146828a8a4f236c09a8ba6837f100443285270af6198420087eb10c6150c1838bfd08ca20ac425845f0d821fdc15387070eca1d743b181bf114a22ec34e880b06222ed4313862d11ce03bc30285790e0a0e442db47078bfa29ac272870710c11b0622f87eb10c6150c1838bfd04ba0a3c60686c10c4e17fc303880b0602239c50087190b3a26e41c4887e8d8309743bb8771114a239418482e1140228e443041bf8eba22ec5da876511b2181c0df892f0a6e189c208854b0e09149e20088650fd6149c3fb86c10af521262af85d48d830a9c22f88811016181c36088630a86225c27284f710c220f4383c175149d1b06440880b08be2d644248bdf0f821c1c18286c112011c1e22f8b5917ce1c1c51b48499092231a293c4010af61004432828f04ba30344c0880b0c0e1fac183845f1172218c2938bfd0a860b8445e498184ba186c18086550ca60a2c230862110fd22e6200830704ba0a3c606845f00ce2d6444086c105ba2b9c13c46c181fe1b044d388b89093108c4248a6a8ffb0b643fe89810c7126ce2ac8c1c934f10f451b49658a76217a4a5c14f1489251e086867c845b2f8c1168196928305d453748c7925e231c462491f8286065a487c3ad0ae9236e0c988da91ff0e4438248f98c1e275a46dc26f012a11c21f2c21f172a0f942da48c182722f221dac2630769220630d8c1090ff204c15482bd018521ee29d8b0690ef0f6c4e9486f80ce228c2cc865290af215c429855310e921661ed80669093198446d483b87fa1fca12dc301051502fe12d80be906b157c28585ca9023230431347c584ba27a23e1c9410ad2254a294c74b172907fe29481ff0b391eae277812d03091e5e3e1844310dd1d7e19f88a08e73039c126471b910a1742383c66108be0f44221865708f6164c43b46c190ee110c45c469182b20752326c41d018513860558b8a838702ac0ae827e809f10cc2704015838a070c00a804e8c4314a45b4435f80be07c42db85b506be0f22270c54b0c59109e19f8bd711ea10cc2a2862c878310cc3d5433f8c0a3192196c55d0c710b7e1478c6c838f07f403341c18c3a2cda088c61d1845018606c805900a621ea02ec05702ae2b82021cb7d097100be00087b10bee000c559805d005e010c3ca806105be1d94452833f06121e6410b88590f2d0186309843b11fd010e017805d000600043d88ab30cce157443f830718d62d8428687c5146a1e643268835023e0184063804305b6226c30a86ef12820c241a88209121d01860018ab30cce157443f850d106a1e5c3e2811f18d61e643d2878308ca1e4c222896511fe1e6c2ff825517a6229a017c05d000600043d88ab30cce157443f830705c20b9c624879b0c2a098c47f869107fa1e8c2fa850b15922a44017838702860444408405d80021ec43d2878300062acc3d9805d065a0ff43d180610f2a2ee43d783591642269c424834910d1018600180010f6201843cb8561156617dc3d2879f0f061ecc02e832d07fa1e8c1eb85fd09b6180424d814f047a29a41f585cf069222942bc830b0c8e039c3be88bb13261ad42118427086611dc417845b0a2a21a2030c5f7156611940e087a50f3e1e0c3d9805d065a180400081c70f2a2dec54b8bb913261ad45da86eb0a96109c1bc88e907c61d0c32380610b09071e55980010f6217dc3d2879f0f061ecc02e832d07fa1e8c1eb85fd09b6180400181c7046a0fac45283c106161e640738af102a61df44ab88bb13261ad42978423097e11dc1a4845b10d10fae30087770f02264c4a58646878318042fb88a511b20c2c1e0877d15e1071e55980010f6217dc23281c10f4a1e0c3d9805d07fa1e8c1eb8003162a2294270405d83821e4c3d980010f621e943cf87830bee000c55982e105ce0bac3cd83eb0f2e01743ca8a110f320ff43d183d709c223640e38099043a2b0c295c47109cf029c09a827489c3143430087a50f3e11943bb878113261ad45da852f0a96109c37a871b08b2132e11a8c450c89071e55980010f6217dc3c1879f0f4a1ecc17382eb05d2000c0e0879305c21e6c1f5879700ba1e54508879907fa1e8c3008465114a236418883c101ce1ab43be806b038d11c65de867c87d7028438384431076299a1e0c8bb13261ad42a583eb04ea) (ReplayFast.packedGroup 6 0x118a23ec47d10b911de23b885c88f711ec42e447988f2217223ac47510b911fe23f885c8207040c42e445b88b6217221ec43d10b910ee21d885c88e711cc42e43dd87ba21721ecc3d910b90f5e1eb885c88df11bc42e445d88ba217222fc45f10b90f461e8885c8887110c42e4441888221721e5c3cb10b91986330885c81ff03fc42e4445888a2172336c66d10b9199e333885c8cbb197442e46658cca2172080c10110b919ae335885c9823220c2e949a98b1226a25fbc66717ed302e2b48ada980f091c192484b86b213523d2c84b08021e925fecbfd10c5300605082c1047a192c5ad4bf78f1621725f7c75d11761d9446c8bee834b06940334bf3879a288a1dcc6db07712fbe0988ba097cf14ec277813103f12d3e1738b4f0b562a0a544ca891732029c6034be1851a0c825e1c07d178522de11c82c7116d2f56606806697a70a4418f4a8184c60c0454043b789da14ec20082a7134e0bb444b87650eba04e409485dd11b2246445d84a70f0a0edc1cb8676979f06b42ac81da979b026c15384df0bfa03643b285e111b22c2c44b4b358c0217e426f86f693af12540b789d68df305e459a4347871e0d1c37c83c8979305d44e141f3947e1d94452821b09f210040f948bd89da150c57088511179244e149891295bf143c4e548df8a12237a542c4df09062b7a4dfc9bf1515060e10b812b04aa271c55186df11360b8c17286890dde1dc40c18ac111322a142a58ac6945f151c09b84df03f1096e131825a907f05d41488247145e22fc41f4bbf854e240a4b3c4ff091a259a5dec58f0ca52ece21a862c8e1713fc38540af815e02b25d6c55d13d9278e10b85fd0eca229436489e3152d2e6e2c786509717184424985890a592e262838669048e154c2c485cc92ab0a9c26f895516ed078e24182a70bfa1d6c3b28735114a23645bf8bcd05c6078c18449a58b1e23ba087c9d912a62694620410b8af2042c08784c696ff0b94074830a959f087c567888696fb163c28385da96f722fc19340e581ca240a4dac8a5062204ac576457f854e240c3b288a5043e0c4444380df0eb61cd427280a501e21f3c06c89b50bc615fc6234b798a3e24a24f3c1790f72279c1454b6b91b22842350c32303ea1a824b2c1a901422f824acc96510c50ede5eb878512b2260c314862d04da2cdc3028129076d02e605c82e118012d86441832496b71d3c200882c90ef164c17e86568983130443b4ab189822ac21e9c4c118a1046e260811a83ff13040ff42a5854a0f4a4ecc9d907a52a062608a80907f20fc1e9487f90fe0f4a4c0c98107a5275e4eb83d292cf259c1e9486f90de0f4a4a0c94107a51f0e3e183d295372a6c1e94a0194020f4a4ffc9ff07a52d5660c83d2946728cc1e9494992920f4a304c4c10c1105f6260817c91c7238c1e9487d90fa0f4a4a7c94f07a51dbe3b783d294c329841e94a2394460f4a526ca4d07a50da61b483d2956f2adc1e9419b83360f4a0ccc19907a51bf637e83d290d721ac1e948df91be0f4a3dfc7bf07a524fe49f83d296a713045bf4a5d94ba0f4a55acab507a5254e4a983d296432c841e94b47977e0f4a4f6c9ed07a524e649c83d2931f263c1e94adb95b60f4a5a2cb5307a5299653283d2901b20341e947b98f720f4a41cc83907a5202640483d29087130442149c5938a0f4a0b9c17307a5261e4c383d2944b28941e949a5934a0f4a4e1c9c307a505ee0bd83d282df05bc1e9417982f20f4a1acc35907a516462c883d2899f133c1e945998b320f4a2cac59507a516262c483d2892b12541e9417582ea0f4a283c50707a5140e28183d28a1314241e945018a020f4a282c50507a51676260859c89b313641e944d789ae0f4a269c4d307a5135626a83d289a313441e9458f8b1e0f4a266c4cd07a5124e24983d2891b12341e945a38982168a27fc4ff07a5222617b88888ed3097c1598768967b15442e54b37813e2daa58ec4e502c51cc639886a295431e444478aa087770eec2c34b158a76225a4f4c13713d1204e3268812961f1d943ae88d9123223423d0c6070f412c360958b789617026c29a8545054e1e14137827504ae04e425088a10bfa10ac61d875c83d7182c0f548d191a204dc29f868696070bcc13182a889170b3c610442f854e09544978607114e10bc2128b970ea60de4087848a95eb0b3c57a491f90da0c7a11fc329064608fc43c44a3854e1d6c25185fc90ef0f6c03285110ba62fbc43b478d82da247a3b6c25505411cb636a8aab0d0107ce2368ac08383097c39689ef0eda07043c641c9886a31720d9c1c903e606ca3d7c86d06510f4e1e987ae805f100401748ff8bc609ba236c5fd0ec61a743ae88bb0a862e5c44b862d0b76181423688fe95e715442af800895df18a4586862695db1b244528309030a063406f81ed15092b8645d8919025a1c62569c40f0d312ace4608ba694ff2b0c1858a7f0611224e449862c954313e4153812b15411e1604a87848ebf02643af4aa18a8609b42f0889694bf0a9c509cc430bf9276624689d8809f2ed4027833f0e050d4e2878bb2805300a41d58352925b0a9c12a860b0ea520fe283883f13fd138e271854712591f3e12a80d9854e2d1a030c0c101b2018402b87ce83d707ac00b898d053a191c28e810d011e2a822c0cb9717561e9c47a8a5f0b01113630b8aec83f3)) (q (ReplayFast.packedGroup 6 0x2c2e3e4868515562aec5854b7589f2218c27584fd164220f25b6c0010cce2c8c4d48b3d887628da594c0d318812c4e2bc8a5c96171fdc49f87ea958f18043b2875d0b56229445d82e905d62e043428ac68c3b187430f8a36960b2d7455587c895fb0f5c282835906be311423f836d14a22f92577c8bf00ce05ec2bd435f8cda0d7a3f2c40708021f944338a6b1506266c5dc886309b60d641eb8b21188a0d2451b83e708b60fda3f2c40102fe129643381771335022e045823700cd11b612e85f488d3162459e434f8622037c2a1875d0ec622ec34e8c0f0b6a11b40f8858084ef1f3c3fb40cf84ee033c432427798ba10f422187a9146e102441e850110560d64590880910c62d3c43340cf8f161112013c7f7146e0af412f802703862ca413f4027857a033c55e400184ee278430986110c2a17a401b8c6500022bbc0a48143028e009c40288190fca1fbc3e589c70db61d74541882108a20452013c02f0fee202c3eb84a50fd50006308861313c200dc632800104ee047c30a85e9004e0d3c0ae84b709b62bf42fb85fd005e1d943fb846910152bf640c83fd07f2205422083cb07652bbe308861306fa3192576caed005e1fda576c153005e1f5a3d2c7a517dd0ede3d283b695931e945e641f38f4a07ca0c1c7a50305078e3d281e2936b1e944da457f8f4a15fa563c7a515dd2b0e3d28b0a8e5b1e943964a7f8f4a29fa55fc7a515d910be3d2842e88db1e9423644f58f4a13d23afc7a50ebd013e3d2804e948b1e9452245818f4a1602513c7a5144d21863d288608e0f1e943834abb8f4a2bf2450c7a51141109e3d28426954f1e94582491d8f4a2fc2099c7a5026514c63d285308dab1e9436a49158f4a30b247ac7a5158d238e3d28abe905f1e9455d46ad8f4a1ab219ec7a50679201e3d28ba08fd31e945d246a98f4a1aa20b3c7a502cd1f263d28ac28f771e9447a47b78f4a20ba382c7a50e090de63d283788cff1e9433f46f58f4a1bd2384c7a50e111a163d286848d371e9434d46978f4a1a5a031c7a500c51a2e3d2868a8e071e9438146818f4a1a023a8c7a5122900de3098611006e28dc2008572806f00dc000878b03350c76201883c84e7039c20240378c22184c13b803704e605fc167899f063a18ce3fb863188021e6218ec2d10c2a09dc08f836b0db61d7418e89f48c5f29ac52a440587a211fa18ec9e1150617a4228831d10c50dae136827504aa1eea18eca8314f909ce01b800104ee047c4f086150bd2101418e82d106d61f1c3e487d70f6e095405282730db61d7425a8349096e136c4cd44b58fae0ff43e8436b880a0dac13b44b382ea238a202c00104ee184c30885e9146e002c00487d51882305c1fe86e8863b09dc18e836b82aa050c1be431d800210140cdc66b184d061e08188be806f00dc13b814902ba10043a74037965609da000c277023e278430786130c2217fc24d852f0ad218cc2ae8853096615ac31884b5146e002c00487e900021d3419a819b0afa318c37484e5063a2a9c5a8821b175e16d41b582e10ea200dc364818702ca15ea18ec6130c2215a4004800b13c2126c4298a37000218bc3a6427784ee0c7430986110fea17a455384bd06921fcc1fe87f6863b0c744f086130c2217a45648a370016002419984bb097a136c317c56b0c5e1fa430a86130c22201c12a80d9133602943b2872711b224744e387d4959317a42b484bd069227d6535896e920f2f7c4ce47bb901602943dd431d8c2618442f4831d102e20642b484bd0692045218ec31d04ee27842fb86150bd222b45d68ac9108617f43ad87650dc623a446c802f11bb17dc3fb87891056202c3eb8255114e0b9c46284a503d522b6017880b0fae2c4c431431d8c26184418e8817103215a44ee8114863b17a45b689e10bee184c3088615005e28dc40588630ad227640728ae884ef09dc63385e90ad212f41d389070692278449082cb18d509de63385e90ad212f41d386150c46237413b863f115a27d418e80f6915b278446e8c69115a00bc14787ca927b10243d448dd915a17a4633856913c218542f68279127a0b2c5ba880b0fae20645b689d910c62ff446e4b758bda09e416585e918ce15a425e834918d62782456c9e118ce15a42f484bd06920e9c016861516ea09dc31f88ad18d231ae017811498d3319c2f48569097a0d24490c83d14d624825bac5ed16ea09e2633c6130c223192631c56918c53196005800916b5318e2048572933f002c4cf4c5d880e1ea2503c3d906cd24d649a877b909a0ca2353c45f1735115e05082d3140e002a210c14505a61dec22b441f8c3226c2128c41f084217d20d2c0d103ba06940ed41ab8d4e06ac0fa81db00a60942628c78b0cb9069604381a4989b0f64081847c9893117c23a4c4787ae1414622c35906c9310e2828a5c987308d42e9418f8ba6063c26b4c3787ba222a619c35907ed022623c808908e930ae22f8b58984f110431f4c258b821942611c3d70ba90f7e14683de9843246c0818883183b22fc1904c1988be194259dc50516130f5c531c47f06bf040c03388830b22174a0f2c1e506bd21de1838b3a8def180437b47ff860e1ffa019c03316111ebe14887ae906b0f3441a485d8cc621da338c50d14c511962328670820f1194083444b88ca112a224c465089119ce23286728ceb119433a446388ca) (ReplayFast.packedGroup 6 0x46c2fa43b190c227aa1d7c11110ce0aec3e2830705761f5c32787650eba229445d8a411436256c3d487c101de0ebc188820903ba1f34012882c875f14bc2b2899310c908fe45985fc8223186c51e878b08be219c11f846308a624243c583b10ed21dfc472864f0fae052c1df825f057604443d48a6b08b628dc46683cb08fe0ebc62b464f8bee2dd42fe43b19032097c15d82e1055617a430d861d10ce1f143eb8a9516ea0564390856d0762266c3e081dd0eca1ea410488a511c10efe231823f10322424229825f0576193c17082ab055a186c30e81a710ce019c1df807d0f8a1f8c54a464f88c608fc40c80e708a6193c43387db0ed11f8e0ac88728ed317dc515446385760a5c0dd88650e2e10543f1423f9212097c15d876905e60aac30f846312120aec17982ad034e08fc564c10300cd08fe15d828d047d2a5642f85f70f1220ac3eb81770bfa1d6c3ae88e9117628ac43089ab841e1f0238bc2bb10ca185438b464f9826193c15d861b04be0aac484c41d041e030a38bc8650c7230f42ad8a368d53102c18388630d520b9c56280bf0f82219421f82728d53102c43188670c32269438b878b08ba218c42f878b0fd61aa42048bb9107a1f5c1eb823d11011aa642f825510561d6c3b2875d0dc6229446c88bb15f214dc3c2895d0c0e18a444c839d12d61aa238bc863080e1e2441586a5087610f44328ac90f8109ce432846b000609cc21c86a594d6101c28dc3d708cf116c23a427384e618dc432427390ca11ac001885f0c2a1844309880b146e10e431f84670f820b6416b87eb0fee04dc20382731211119e43286151016184c2ff846b0006119c56287f688d7000459144678bee219421c863f057e202c31b82e7000218440018a3715a21e2c37583d111d22a5423a44398ac62e7a14fc30716ea17dc2fe82830dee1d94297854310be229446c8863152e098c3d489ab0fee037615e81c314d6142c069882c817f18042fb8819105616bc4c98629073a02fc37588e91456191c28b84670e0902fe1ce86010bee1e24415830b061201d405f864715e2145c0f387ba817f0e743c086e508d610e438287170a361a9414f829b01ba02fa2d7c6010bee20643c4876b0eee1dc447488a511ca191c18583090bfa2bc403a81e716ea16bc36a4b1190c6262431c863b187a154c59e4b0b8c1e197431d8c3d16792ab62a383e08b1b0f441ee8067146e16342a985cc865b0b2c000832c94e7220c1904a218af222fc1ee85d0922b2d6451b45678ca2117451b45558ace155451b473b912a2882121c657114619445ac82430c3228da36bc5111845038e22f8654811f005c09089150a361db414d80e3011e19ea324c885046a1fac55187d68c87193c61c44e18aa2157c51b442b854e230424f82590ea60244137422b89661f5a107c0a10582097c270882c81c3028453980da805b0a9c0dd88630f1220ac183802d10be000c07082830bfa14bc3ad876511d2229446c8aad13562b0c17387d70f82300440540e1805a000c42f857910c6136c27884df02ee20f411e840707ae173c54d8b210ace116c51b402d860e15e431182a710c619042b0802d0d6a1dc447286430bf900b624d83070af2180415381bb10c620ac21180e116160e7428b87b70a9a102c212842b0e6e1cec3e086d7005a19243c0877f114a239418583090bfa01d40f38b75045500b643185610f120b8417382e905d6202c34580a114f201a451b838b07a2016410783b3005a2d6a585c561060e188c15386410506190e26d8b750fae08f42e785cd08ca0f5c49040e1860e180415387891056190c20687b71022264c14180e10eee2dd4452830900ea079c36a47b7873a145c3db4aad8c02229446c8309061601d40f38af10e5925e64bc886281cb18040728aac82db05b439e497996221f5c2fb89790bfa240c27b84ed02ea20f4582c9c310bd25e6300882b0eb623a455685aa90d70b5c3e046c7932e18ea27acb75103217dc0bf8a4f1616217c2fe87650eba1b2448c88bb0d8e0b8417382e905d6202c43587eb126604b410b886518c206140c68615107a059401d8505168e243427a8bcd052a048c15f8a1690d7206436382e710162dd4585885f10d625e443286670aca0b0c5e6863e92f32064173880b04c60b842fb8b750bfa1d7445d876511b222943c4882b10c21f041608c05146e26ac22189790fed26ae40c878910562c12430cbd710c125e615d80a1180a25e2363c8190bee2dd42fe882b0d8e2e924bcca3707a2159c02c805d06660eca363c8190bee2dd4585885f0bfa1d9436488a50cce26ac41e803d16da1fdc62987eb0aca1b1c4bc880b15a2265a5b6c667114a1e2441588e3152e265c5f749ab8cce20642fb8b750bfa1d94452875b11d20f5c28289a9179a26ac5b64bef8f822ec43f549ab8bfe184c3238c650af226aa5e6c43b088231925b6c6370aca2a5c3f54b0b89fe2c2c5ab83d716da20ac2fb85ab0bf92e962d5886496172c2c5354ba18002199c5194b6d90ca000433387c316d92c2e1eb8b0b091a11445908a3696170bac17484ff0f1220ac2fb837f08162db443286010bfa1d9444b88a511b22d745854b7590321e24415864102fe136c27584f909fa05dc431883d091a11443c583d716da21945ba8a370816293c3f287650eba16ac45288d911760ba41758b5d1326))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c5a788670806064422f88fb011206e61d3844e832312344518a61077a06441d38c488323097447d8a3682970174088880b004a14bc49f807f01da163c121840308ba1c6c1ee83d1146e228c53040ed9056219c53384a480ff052c14781750a0e08f40cb405d924206442fc81111016097430380250a5e1e2441587c50fae13ac2fe87650eba229445d8af70c520e740ec80ed00ba1f0439d8b7f11e62eac3dd851517ae217c0ac850b097206e403f8b530bd228dc451845d0ca90176088880b04ba17e40c887c50fae13ac01286070bfa1d7445d8629073a07642118765114a14bc0e3885f0a6a076c02e882c83b7202c57b878910561ea41268af916ba039c3dd83110816082421041d99016181c27585f90bfa1d7445d862908461d9445288630e722792076c6070bfa1d7445d86290eca229457b878910560f5c39d8b81084a1f0407687bb17ae217c0e3c9f10a161fc455e40ed85ca03b20c8c1c710c606440ec8c5d07ad07660c881c710c60b4c3e085f90222202c30380250a5e1e2441581d90fae13ac2fe87650eba229445d8b7f15ee23cc5d586290d0a0e743848bd710be142c62f41d9847a274a0c8c1c710c60b4c3e085f904ba00942978111101620f427485fd0e761d6c3b2875d0e6a23a445288bb03b2076c3eb814b051e08f444087a90baa174442f89eb0af2120c17084c70322059462c41db8c0e18a41ce842317562dfc3c4882b15ee23cc34d87bb0e3e145c22c86451892219a0ecc0250222202c30385f9107a13a42fe875d117618a41ce82d30f822eac3b288a516fe1d6c474873b038e218c3c4882b07a20f740ec87d715ee23cc34d87bb0e3e145428b8a3708b2191420f886683b30f7412e811110160a3c3d48ad117aa219a0e3c2d30f82044440580250f1220ac2a080bf8bf2240c3b2875d114a22ec5bf858105c6289a03ec48d168a216c25e405b85f60efa02ac2d511e1009605f8111101606ec1d788650c0e015401288190c4e1ddc452805b10c608c458e819f045a219c3eb8b2f0e2e0b845308a3680b7016c3eb811110160ebc4328607004a189c05f81bb033e01f4433419f90320b9c2d7407d847a01f40b184e9107a03463c586d680fb163c4a7405b8222202c1d788650c0e0094313877111ca02c432788670b1e0f7c121402583b2218c163891b0aca02fc02a81d910c6009412082c7075e2194088880b0c0e189c3b587710dc61cbc5f082e101a2055c0ac8177033e01f402d40d183ba075403e81c6804b0904163814b05260c3c0ee8963004a01f4068805a83b3213414682c706420ca417080bf04620ebc43282c70222202c30386270ed61dc4371872f033e01f444581c70ae2118a0cfc1dd03b2047c0ac819f10be1a1c14d4055875e2194088880b0c0e02fc1c081db046201541e183a5141e082417a8819058e0a3446181d903fa0c8217ac80b0c0e089418e405580aa1f0405f81db04620ebc4328c5b10ce1e2c2218c4880ab02fc08882f510320b1c146884d07020c8417c8055117d0bd6088880b075e219430381db0c4e1ddc45282f5063b1f5c58e822c85eb14643d4422d82960a3c0ba822d0a122482118c4f909da13943eb885f029627620edc0bf10c60bd40ed84db0961076e088880b075e21943038863017e076c2ea82310ba10bd61e6831d07a108c60b183af10ca24fc283858f10be1f5c17a886683b7221443141b98702056443887f1075607740ed8231037112c6258885f02b227b443884e9069220f2258c49b09e205dc41e823d14050ebe16a80bf03a318e431f86110c2628dc3c58440817f02fc43282d50ade156c1d78a36817f044440580bf02b215842b6855910c628dc12e8b8f103212c40e887d709f21c5a0e8c15912ea0a3c3e281d1033a1e3400f882c8963181c313876b11d2136c25887170fae140c57488fb10cd1c5e30386270eee22944158b4f044a2cbc4338a9305c2186456645f18be2098456f882c8d2323ac3b886a28a270d6428945719002219a05fc0bf10c6217c088880b0c0e15c443385f709da225a2b8c571075a0e8c3c58c488ae302fc3118201146e147c30b865107bf1e2c22f420186fe0e242b840bf8aaa102c42f81111016181c05f88670c320f7c40c86910f820b4c38b87d70d722af410089d687bf0b1c1ef46918222202c2aa840b017e219c30386270eee2294348471781622692348c5550f52186420389eb08ba25aa05fc85f0222202c05f89930eee229417a87d70bea206456880028beb08f40a582c7123622dc48988bf05f22f0a17ac5f705e902fe088880b03761f042b2881905ce02fa2b2c2d3051a24d220dc3590d3d0446088841b1031118e348885e88370bcc15d828d077f21341904111857604444328717075f184c31d878b087504461d7811110ce097c3c4882b077e217c001841b13361d943ae88a51176083c3e089eb07620b8450087d688370ebc0888867077e106c001885f04be05dc278823d107a26ac30080ef080e1b5c297881105c2280220dc85f10c613b420d43bf860e0aec3c4882b0e4224fc3e08863077e193c3e287d6877f1d943ae85ab114a22ec17482eb0b010ebe08888670bee1e2441583af10c613941df841b0e421f04072899b05d20bac3b2875d114a22ec2c0441b92b2316a1dfc25f0576219438b8613121618ec20d8417055e) (q (ReplayFast.packedGroup 6 0x131422a8644815b248402581530116091c14985f1178e27cc13e82c9015903b627482df1079022e40c80ed10160b9c01287eb0116193c4588a9681172064045804b1242142c06982690fae2bb408240ed8116012c490850b01a6017407684eb02b103b6025808b016221943008819004a1fac490850b01a601742fd82831336152c3ad87650eba23a445288bb0b0603b40acc7d702a604161a9882c81db1e2441588f5053e1f02058c001057e18e2045c05d0bf6012c297855d10ca022c41e84e90505022e025855d10ca0174297860101621f5c320818709c21ea43c586a507ae10f420a810508f901763d4804b00ba054c4ec84e101162694433408b809601744a4886502a62764270852f0c0217dc24689930ed623a453586a5082e237a02ec04b0fae0174432855d0e160004519815910ce1e2c27a405d8fae012c27f805d103203b42c788ef09c2022c53241598b1e263c27f8b2712a503b63eb87e50eba22ec43386010096123427f86270a5e12e4594895280bb00943f5878910560c1c02e88670fca2b1c27a405d96ae012c2d28a1c809700943f5885f00960174076862302b220640c788670f5206fc3eb82170f1606ac535418f90be17dc00189330c021bdc3b584db02ee13c4474883d080e0f5c1ac8c4506da063c5f2857914a21914229847482b303b402e885f009600943f587a902b2219c2fb86f709e220f42038afc82b3017402588830b1e1e2c22f88ef16b2195c51b88bf07aa29c4081847a822317dc37b40ed8f52219402e804b0b4a03b43eb8c5d02b2219c1188111162220643088bcd04e508c6025805d10ca1f5c0ac88670a0e0b2c40c8273179a071e249858902ea134a0acc5070c1e24e45cd845d0c8608d42c640ed80962194076881905961e2c088c5a5022103b642f886500ba012c2d280250fd60c1c3c584f510ce278449c8b9b16220b8422e82d708721f040e380ef115e20f202ec78b004a1fac0ac805d1032085c42f893d107a012c07681ab10cd07d6220891483570f5c22f847d08ea2d640738423035621940e0c43b088228da0d5c547160d01760ac80250fd6217c0968aad00b9021e22f8c4d010d01763c5805c82b3012c3eb81590356070440c829304ba2a3c606806703b71e2c08141c18f16056432087a9004a1f5c0df89e10356012c49e883d0b4a0f5c36b8b11087218d422e847483571f5c11a804a82b31f5c49e883d009605640c3c24909810566433893d107a217c26f8483009600943f58c5d01da206445f81ab02b2047c16f40ed8f52217c26f85f90096169401287eb0bfa1d943ae88a5117624cc432827301da2f343088b1082b30b2c4e4886482232c4430886130872066c51b40ed85ae0afc3e08ad11015021e42e806680fb110431b405d80962194165891b030e0442026c02510ca185451881c1135d012e025880b004a013402e82f3051a2fe4191808710da093c0fa890c80bb012c405886310be13b401287eb0a7e20645fe805d0fae21443a585b50af2304c4338003080e074202ec863004a0134025880b10be13b43f5828f00ba219c4cd875d117624cc4328ae713dd017612f830115022802026c04b1016218c42f80250fd60afc15e82b310ca20645fe88bd0fae0134170830112f2219a026c28f04be218c5008aa510ce304c3a081ff1025012e431885f09da00943f5853f00fa017410d804b103203b442888670dde1dc43a58a970f4216d4170815910c9012e10d812d09da14fc16482cb0f82219430387a10da21f9c3b8804b009a1cbc257835d0f160d1a0ecc86d064d017662e805c82b32784566405d80fa218c42f80250fd6076402e82cb10ca1e840ac877080bb01f4431885f004a1fac40c8bfd01da01720ecc07d10c6217c01287eb05c2076440c8bfd0682017643387a90fae00943f5805d10d606fa0ecc86309da00943f5853f0596219417d8c5b10cd01f642f878b00fa076c43181d90fae08b645f81030f5d07f65738a5683b7217c431878b00fa00943f581d903a20bec433401389da004c2fe41d9804a1fac0d587d7025a07643d088eb0ee1076643281ab0fae00943f581d110ce27844be8b7916150746276899b002721443b2875d0e961b2448c801283570a4c0a5c86d0641004e29f812d0436063425785bb1776004c1b0834682230a3419181010b3501f63c5885f10c600943f5881917fa01f43d480ed02960c2417081590ee21e84088886482b3097427688e510a217f43eb85f91401052e01287eb01da219c37788510fae06fc088c9e10d8d03b6173834080fb217c01287eb0f52017627680ef06221bb437786f11176239434e87a113362e54432886713c215e460c405b810e041a012c05b10ca0b54012852f03a1016e01281111016097402e82c70aca0a343e08a090ef6256402d82410bea219c19081770bee22fc39d810280bb0974012852f0222202c40c805d02960b4c0768159127e123403e81c3032227c44ec84bd03ba2af43eb835103560694067837f08ad03b6012852f103201744ac8111101601fc0768921038f163c2828bf30bb6186430b8a3682970174012852f0222202c3e0814b032225640e3807f0fad071e282817f02ee03b4511858f07ae173439d82090b4106460ac8b4482970174088880b04ba188c012852f105620f40a5886312b2056424689d9097a) (ReplayFast.packedGroup 6 0x11f423f841509c1016e01287f7009b2f7c4624027804a1fdc4058255054e1e24415886309ca240c06c875b0eca1d8c371873511d2229446c869d15d2229c4338017004e2194307805b10be013404b8b7f017e16c405840bf802e0c241858215019220bc4a38298816300943fb82a70f1220ac17082e30d2e19e40858652809b2194026860f004a1fdc453811f0f8225744cb8447087e221c4e3821f146e0b843eb848f0aae12e4329850f0af20f1c41e405b90c6202c01287f7004e21942728789105602c40f1805b0f16265a058c0250fee0a9c114893101ea1ea202dc0250fee202c153886312061d9446c88a7026e1fac09484830eb6009c432825509ca036400b87630d3a1d7448c88a50dc61e2441581e30f820b6460f863f0a5e15bc2538a370816016c30680b10f0a1ea2058c0a911422be43f4838f042a16ea02dc255054e270434c80910cf619e43b6829d03d21a5a026c60f127614bc2b58acf0fd5009e01287f71016095443184e501b20a9c481876511b2229c00b875d117622943ad86e30f1220ac30387a1125e226435189c1073a1c1c1718027044a08a43a8868b081e1acc3ee402790161e2443184e5004a1fdc12a82a71056240c3ae88bb113224bc1ce870705c602fc3b288a50eb61b8c30389c1172e036446c88a7002e24c43d4878b01ea1c143f4840f066100963c4882b004a1fac02e8863004e13942fc804d10322ff402d886500cb17f43b288a5069e0c2202dc04d10321ea4025805d10c600945fe80270bf213943c581850f8203bc498404d851a012c0588865059600044d78c3d0c72155c51b81db03820134190805b0645013602580b110ca00044d782cb0c72155c0e08c3d146e076c02e88630a5e009c27280250fd601340668329020e01942ce892910160b84433860b10362ebc10d87d6819b02c443282cb009a202c170805d10c6012c00086390a5e009c2728209019a2b6443340cd816221940258001059618e42ab805d004e2ac449440b18f1601744318027004a1fac02580b10fae054c14989b710161e843b9869d0ed623a4303854309ca0334067886718920f0c2d9857908be022450f40cf8afa2b8c2d98453078611d2066c04b00ba218c01384e5004a1fac05887d702a60a4c4db880b0f4204143e087730d3a1ddc355876b11d2150c2fc87890846033c433857d15d62e4455c85b30412088417082ef064e1a144ba80e70e1e024c3d480cd08120e541e440cf85f60094311805d009602c43eb81530526041444e890f10da0c9c23787a91852276c53540b180ba218c01287eb004e17e42728c5d0162108c2fe875d11762a42058c0250fd60174431821b0a86009c2fc84e50162040c44b8b910bfe219c44580e281630174431802709ca00943f580b1101606ac1e1847e816300943f5805d10c6086c2a1802709ca2e4443382b31685009e012804b00ba3174058818502e6219443187eb0a8609a4221843d004e202c30381f3020a20645fe80cf152608c43eb417382e6219c012804b00ba3174058818510ca07cc43187eb0a86316a0f9c863091a136c27c87d702a6276425d83a903e905ce0258c5d01620614246805d10c6009449e883d0a0207cc27c87d702a605cc4ec84bb075215d4404836308fe093e07f806683e7012c49e883d0a023174058818510ca017443180250fd6150c063848d10561ea4127881917fa06fc3eb81f30bae2c4c549424f81623174080845f08f106160638001132e2b2a058c9210f823174025848d00ba009428080b10fae054c2f889d909761ea41d4818510ce17dc0fa800116e6155c40c8bfd179a03bc31d8311057e1bac40588e90c160b9c124c647046315e42594185809602c43eb815313b2123428084bb075217c412440b180ba218c27c80250fd6086c0258c5d046214bc2a18adb168a219408f80010c6e10ec51b827d10ce02c437786c5030a05944e1423180ba218c27c80250fd6086c62e804b046221940008c0b049e1d943b188a50d3a16d42bc829f10ce09f42b3429f8096000401287eb0162155c51b843b135e18ec40c82bf1602202a058c04b000200943f580b10c72202c1658b011031093e025823110ca302c02e88630a021234127427d8002155c31c89811689093e27c899b10ce0974124c35911f6202451b423180ba218c02580250fd608c43a4874b117623946078a3e846313e410d85b50af212341184105851a0412118c50114b907d62ba851f0965076e21f8aca8357181c3f341598eca1d8c364869d030a16d408f852f168904161648bfb17ba2af2056c2e30f75022e25b839f0b950176045886707be0174025808b10ce02b440c81ab0aba000447c810502b226c432a87c105c22c5c37788e503b62ee43eb41db851e22d20d5c0ad1032022c433805d004a1fac43281ab0fae06fc3d441ab8bf2085c2758bb912621d943ae80e7114a22ec54b82e10caa17fc30d81878c52108c12641598aba000416b8638820b10ec22f81f4815b022c433828d05f6220c19381db0116219c146888317b60b2417d83270096019c2c9844d178218642708a370ba2041c1e8408b8096022c28589208117012c595808b1106012c045805d015a1f5c275832d10ca190401287eb12421ea43f2875b0eba1cd447488bb06b618042fd8283176a14bc2a584b90b9a1754240857907ae))) (q (q (ReplayFast.packedGroup 6 0x1eb42798794883f154c1f9c56318c90f563ad88e90c02160c17485aa878f123423643bf81ce08fa072c4e50bee316c4cd80e50a8214cc3ad87650eba0ba417588e9114a22ec2c08ae30d6a103438243bd8e8a07821abc56103c10ad637a83568483090415a8324841710f41054191832207820a3c14703c10ebe005800906690eae45d8426875310043d643a79192078219cc49506710e96000890a829f053c0f0437d86fa0e14224439f89f22a44476839e8417082c22087968417082c2228726873f150c2da439990fa27fa1bfc3d70cc211d21bdc7fb09e21fca1b1c4010fed0d864c581e0833305d40cc435d848207821a8c2b503c103ce21880f283f7228c14540f381e62c1a0d8c9b9036207ec26942cf8f8a0782124c2cf03c1046e148826305e61854581828b02360d445b4848f0491046e30a8b03020a046c124425181362dda124c2630c2a26ec124825101850d4657a826305e626ec1248a5301850d3e000844513f10cf620387a28663000414c8c31064625c2124c29104920bcc48f43238c223052190c45f01c631344454283894618044cd82830eca1d7429a854511b222ec13686b50856127c5698702863b268429d84ed0eba225c48c8ba885eb198461542db8802000a151c66b0c7d0a7e30186050e050a66000863a84fb00044e242778cda29ca139c6a1064109265818263119e07ec50a42438f72144c26c418f82ea14240c7422d8eca1d7446c891903c5088633686d6842b1e9c5d58aaf172e1c0a0fcc60f01c507d6331885d159211ea0f9c4070cc107be5fb8aa883d719844c341e783e2079c1844169898a13240f7816883c709b45e58ba304ae096400c839883c30dec3f540bf8a1202fa0edc66101c5071e3308bbc830306042da411984060a2a08bc6350c2229842ca88390ca20a8c08c8a25022e0fcc52641bd8cda2b2419341ab8596042a0c7c291117e21b45164185892614b205ec45d087611ea05dc0bd01761eea0c1c7f7005e200a0b7c61b0602098c15482ab0c9a05ba0b9c4dd090614ec3038731094d05be0ff865911ce185c4e7404f8eca1d7446c804d9176013402740898112228c32a415588be0224328859700cd052e2008862825f19b460341218f3a0a4c3ca410d82aa2b7a085c2910cd608b40a541078522091c083866d0641041e336822c81a3151c0684105852205d45f540d1826e07e2067cbf70ce5033615385fd112e1d742f085dd0c06181448c88bb01b2129c3168bb3012e0e5c19e867681931d943ae88d91176201a05fc16f092a212a058c8bf14b6019a054c66d12c502461e185a91725023e073893080df141c0e340198036006413a404d813214aa016c69d115212bc1a385ba804f009440587f7054e1e244158027005a218c0268867011e1f5c11284f9126217f43b288a511b22bdc18488a705ca04bc090806f01ea1fa2037c0250fee023c3eb82a7005a218c27c85fd0eca236454f885f114e04840978225114a0c24172825511a62bdc3ae88bb0d921d6c13b89310f1220ac05885b100de25740548b390c0e2e5c04886bf0d2a1d4a058c85f004a1fdc3c4882b0d022e64557809112ba10bc356408f8f5200b443180250fee1e244158175011e1d943ae88a511b222ec57c88a7118a1e1408f80b10a6e0b8c05f885f0192257444c852f13b1032610f80b3062102fe15384ed118204cc3408229126102c601287f70eca23643c288a7114a1e24415805b0c0e0c2418589eb110e257410a81331182217a047c9a7160a29aa02dc2550eb61d9437188a511b20a6c184830b114e23143c281e1021a04cc00b867c809b218c40587f704aa0a9c3c4882b115a0b9c305804d10be0d0427689a704ee1d6c3b286e311d223640f588a6809b013427b8bc910790136153899b0eb623a4124402d8f1600943fb8255009a219401688670b1e016c05f80c90fd6090c22e808f0162185c1e88a36819305fc15387891056271c0c186db02ca1d744b381770bf902fe01287f7009a00b4433805b02fe163c2d2830704aa0a9c4d28295011e17b430b8a3707a202c43f5812b13c629ac50e81768163155438d408f8b1e00943fb8bbd10de0b841ee8aa30c921fac2aa85d080b71f5c43f85e90f522df44d28555037d00b602688650c0e169401287f7060e0a9c3c484f505ce1f5c02d86470af200b4259818f0fd5016e173860704aa1e043be88a50dca22ec184854f131a270444c807503c206f436a404d804a1fdc1838623009a219c27a82730fae265c220843b0382141c5628439092626a400183d7008501362c7860f1831009e01385a5004a1fdc40582550f1220ac026805b02fe13ac5dc80d90eb61d943ae86e311d2229446c88bb11ba2bdc45388d3153e219c090885f12ba181c4978899073a023c1bb84110a9a1db439b86cb0345016e02680270fae016c42f84df1242217c3d480250fee202c15385fd0eca236450887eb047a1694354855501a1016e3e0823512421ea43c586d709c210f4352404d804a1fdc405805b0dda1b6c026405b804e00943fb880b054e016c44d86db0ee21d742fe8bb909b613a426f87d7107a217c0588209017e08743f5856101a102c61888235016102fe3eb880b16fe031c2d28025060e1e24415820901620c2c17186d503760b6c4928865125e2eac21b85308163039c07983d70dae) (ReplayFast.packedGroup 6 0x78224acb8503c1122e0dd8b68890321c40f0447b94120782231c75903c1115e42681e088ab23540f041cb83960782227c88503c1113653d81e0889329e40f0444793a2078221fca1b03c110e64a881e087170e2c0f0405380a607820e6c1cd03c106b60d681e08863156c0f0442f8ab20782215c1bb0aed015e02b81e0835306a40f042d985b2078211cc23903c1057e0dd815e836b06ec0da41d783ae078202cc05903c110a62b681e0884f15bc0f041b7837606da0eac1d503c107760ee81e085bb06ec16e44258ad60782161c2c303c10aee15d81e0829b05340f0413f827e07820a2c14503c1055e0ab81e082b7056c0f0423b8476078211ec23d03c10b3616681e085830b040f042d385a60782163c2c703c110861798beb056609ca1fdc6150551086601d821887bf1ffc0f043a5874a07821e7c0011495069e0d381e083a7074c0f043bd82061eca1d1c65d131215f443340a9815207821ccc3d70a16175216ac0250fed04f6297856b027a16d2121c34b18dd085645d821482c30f24342870e827b086c0f0411b86b22ad208bc2d503c1040e3c58040811f086c523408995ea0782042c2b90235015610f84ed12610106190802b13c21ed407182e1010a1ec402a81e10642023c08182cb0f3a087c18486ef11ca00ac4f087b5011218dc0208a39022d022601587b508be0c8404781030596278431a808882070c8401589e10f6a18e431d80410a3e306202ac321005627843da808f00aa0b542ad80410c7500ae190808f010a293c3ce82cb027a28d457f828d021600ac0b0877b0206213460e41618f2a0a343d687b109da17dc0f081610a7e086c1fd833902f215ec5f582e10f36182c56b857904850c8632e866b0f6a0a66527879c811f023c3cc4155831e0e62047c155011e02143d882990c6e28c431f800113c21e6c16887ad0f2613b4190899a8533023c14c82d105721e4c3cd82a7010a1ec419085fd120613dc27687a30f5a15a42ab886908b60f9c619432184aa1d9446c8bdf04dd0a660aa80850f6204f431d89610f5a27842b9879b09da266c2b7876516d607820aac08f010a1ec42208445008215cc3c987a909162f7c0f082990a5e155c28f87ad09da04dc4bf815513361e6c44487b4853311143c984410ae6023c5ef87a9010a1ec4518879b02ab095413786db0eba295415383210f6a266c48186fd0851023e04287b10f061e7452787b513c2023c0aa84450f261ea45ef845f0ca2165428f84e50afe18e43e783bc82ab023c3ce8a4f13c205543da408f8f3a293c4f080410c6e01043ce8a4f13c21ed404287b1054e022422e88690ad215bc1d187ad03c211fc276821f011d02263ce8a4f01121ed209ec29906460102042c667010a1ed4527879d079e04f43cc83df05721e6c4af81e108d61eb409b84210f2a271c36c86df115225bc1eb847f06be120c495892d07d21ea21afc3d70a0a0d7a210c667010a1ed4527879d079e04f43cc895f03c211ac3d6813707be0ae43cd8a110dbe22a44b78a4f0f3a091c110852f12ee20fa1efc667079e17cc31f413d935e0b2c09e43cf810a1ed4527879d0cce110402085730aa60f3c44f8798879f0f3c3d480410cce0f7c4d4850514a90f7e222879317be02143da85f70f520f3c0208553088215cc527879d0cce0f7c3ca84eb1462122c4b7879b03c2271c305825502561b6444185d50a161eb4241892707d21d4a142c325050a0ca21efc0410aa602143da8a4f0f3a199c12386d712dd0f3e1eb896e870714340214085810a0e0c2b1855310d211741e7866708e90f3e2b1855310d21174307866718490e0e333893a86df054c3954051932a0e142ce806700a22b921b3c9050eba24643b288d909be100c09b81e2815f05d42848be2808310ec020408b88be07d2042c43b08820bd4434407b8abe022a020c44110d1001e2fc85f70f6a001c3d8858f0f5201046218a54808317e42fb87b5000e1ec42f4878b00431984353400792de17e405785f70f6a0084003808500f61e2c0bd83590512019c32c804107b2133c1b640af8bee0f7c3da408382ba14044e5407b8bf20084003808502f617dc3da83590c2e1864004834b00ce01041e78366804317e415387990bee1ed4010879506b20e0c3a783390df20da40bc84d90f3a14042bc82250f5a07ec0f080830b6a01ec3a440838e9e0514297853b0f66183c49182d5015e18f203dc3830bf20a9c3cc85f70f6a00843ca874f0df21e741ac8179067213642bc83690a021eb40fd81e104ba08942ec8919117610841b7804700f6020c4d687b311f624da210c7ad06762d8c25387b30a5e183c16a8b870c790dbe2fb87b50bf20d640bc84d90b322934153879904ba0d9c03383cf084107ee4288528810b1d3c2fb87b50bf20d6404284d90bd207ec1ef865883f717e41ac808509b217bc2fb87b5149a228c0fd886908c20fda042c0850bf217dc3da8359149a13342cc836e884323ec43441fb808217e41ac81fa86df0a9c3cc825d00ce010447d886903f70f3c1a58366810b17e42fb87b506b2293426a84d70bde16643a78067010a11841b78868810b17e4619402186b209741478175017e14240fd808517c600843a743838bf210843d884ed070610a2210c5f70f6a17e42c7842106b21e8c27884fd0f5a12cc3ca44218bee1ed42fc898f1282)) (q (ReplayFast.packedGroup 6 0xbc5ba40b1852202c206fc17b09a5026e23a83cb146d004620084070e0a1c0c077809b174e036405b8011032502ee2768b14813b1224592408b869a0d82035c45f13a9017e3de899c806f06dc103402b806e017c4ea8a6b005500de01b843b0cce146a021c09d01361fda01bc41f0cce03e4333803700be275405d8bcd0c7e010c043808b00d613d406f8819009a1fdc3eb86d700060b0c1628209026e30fc4ce40bb80be275401b8043011603cc08a40438116199c235855d091a13fc2208bcd01e6010a045c05f13aa00dc33380bb08d611145e6899d01f6022c01781830f1220ac08487d70a1a15c45e88143070d042647187651771022e02f89d50116206205dc0bb01f7199c07cc06b004902ee07d85530cce184401b81090c72017c4ea808709be199c05d8353058603e205dc05f13aa021c26f8667017601343fb82c5120e255207dc10907ae017c4ea80370cce31945e685630c7e2d4c26d8511010e03e416182c5133a02ec40c87f70006026c4aa40bb93aa021c16d80bb0fdd03e602f89d5010e120c333804d05b620143f787cb017604c407d836b0db21b7c45480f88213017c4ea803701be00dc02f810913a9045606f810985b6045207dc667088a142206fc81914d6000a05dc9d50bee04dc509802a810f207416d885e806f021c33385a5017600dc26f884301be215c4418398806f021c05d84db0cce03ec19681e1006e1f0c5d08bad01e6157a07dc0bb010e199c07d87d915fa28a207dc0bb010e199c27984f115fa1f4206fc4df09d61f6205dc0870b4a02ec5c480df0ac6214c0058009066613c462386e881bf02ec5c48247010e136c33380df0baa2e841e8872509e2282a05dc247010e136c33385a509d2137c42b80df0baa21041e880fb1415021e02f89d50cce021c2a9802b0176037c53540bb80be275401581a10336092415c8119133a154c3088667113e1454535836307ae0d6c02f89d5005617dc3338bdf106604ac3a38a130db21b7c3c4882b10161b8c39a86890c16095410c88830732174442f8579090604240b3854905de02ea0d0ca6b01e7199c079419b9106199c2a9863f050a2b2423986e08233199c22282d1185d03ee2a98381091e0e0a07cc92d07d212aa079c3d70a0a26a206fc2470dad021e020808707e6199c2008409038218fc18b840508fe0f5c505408787e6199c632844107a2066c043840515920c5418c81190ba102ee14d829d034202ea05ec0f3146d022e200802a810f17b431b405f88be021c02f866703ea30dc4b94087810e158c17a843b18c9021e02f860f010e0f7444581da810f021c02f82f50cce037c56480bd011611040e080f387fa282a043c05f0cce021a06fc237045d017e30781db00be01ae200804080bf199c180804d804e206200ac02f13aa0a9c3c1879f0f6600543d883fd009e01341fc845f0aea17f4376866106fe0f5c26d847d01ce0c44185820905c229b44d140158f66150c10f879f0f060134376874906120c4406f82f10eee236436984e7013211c4349805f01e603e434081e903e200541e285b680bf0bc43bb88d909ce1e7c3c1809908e21c343578771130a1b4c10f804d0dda0c2418880df0e92150c02f80fb0d0210d45ef81e9090a0fc40e2839b03c9017e178877711b2139c3cf8783013211c439f86d3043e013437683110e92013c2a1802f00be306c03581c50a3a28e42c342f1843e1e0c3cf804d0dda0c2418880df0a8600bc5cb862d0f420f0419f8bb30cfe10b435886e701f6017c178404d8db601320e7c7ef039e208a105c0c70415090e1b2836d04862f920f5c3d703d5166e0528b76859b0b344ce415585220552242c5e50bbe264413743a59176166a16cc2d9074a033c1a743bb947e24c455f8764842b1b6c10a4101820226720b5c53f025a1d943ae86c912321eac5b3848502460eec0b545a1953e2c62258c4570649084e109816a837719b456481ba850717dc12a88a7113212841414439932618043238769081a1eda155c0eb0e59014622682630c3610e425882ab00a2030a032c5f909ca087c032459d8d5a149c34044cf8a5e133a1bcc543043e0cfc1e08b9706120c441fc867f06f2037c358874301f6017c2c38c1a8b37026419f83c1172e2a243814339867213422ccc66d167505560aa819888db12340008a350ec211b21a9c23d0dad0cd65a880d306a60cd224ac2930929165e17981ba8b1b0f4442445078a0e2d6a224c44905823014632457f8802040a2bbc44f0ba915d63d18401107915ce26f85fd0eba246424184a70c5a225c1cb829e8ae314344ab43cf89be13b403f81f687530ea442f4241844a21ea0f0c3cf03c1014602881e0837709040f041b1837606c21a7c34f03c115be39081e0841f083c0f045558aaa07822b6c95b03c1038607081e080ff01fc0f041bf837606fa2b5cbcf03c106960d281e08acf25940f0456583762ff22b0c8cd03c1157e0dd899e8ab721dc0f04559940a07822a7c1bb121d15360dd88b880c301840f0453791020782298c6b903c114b64a581e08a5726cc0f045298ce20782289c7fd03c114265d881e08a0f192c0f044e18376188201fc03f03c1136648881e089ab2dc40f044cf8ece0782266c7d303c113164fe81e0814302840f0430f861e0782260c9f103c112f660f81e089631de40f044a5971e) (ReplayFast.packedGroup 6 0x5745ad409f860e219402d880b004a190404a8673133a01cc4a281f7009e010449085190de22adc34e83a3027901ce12f82bf179a10ec22288db035e20b40ae8072812b219403ac78b0055016e02d8071880e293a02dc307052e0134432832110ca0c1c14b804d13120b9c30585f710561e2403887d700ea217c1a084ed0bfa016c03fc4c50fed01d61838297009a262417380750f0222945688309133a087c1a74075860e0a5c026898905ce182c2fb864715d208c2038c86510160b9c2fb8641060e013402786f306122ccc112898880db202c173860b0bee0c1c0cf8629084601b442f807109e60efc1264071949e00743fb8307009a1904311866f0b4a202c17385f710561e243eb83cf0bfa08fc3b283d501ea03ac45286d5061101b63118a4f060e0134405860b033e18a4320866f0b4a119417385f710561e2424d84390f021dfc45288d911ca2be4184830b0bfa193c1048075016629ac26d86d5118a0f5c0ef87f70b9e26641d34035860e14bc0cf8898805307dc16a866113aa17dc01588650c0200a429785bf0b8e0d5c2aa885f0006189c3b888e50bfa29ac26f845b153500a60fb82d50cc2275452787f705760c1c0fb82d50cc227542fb80350bfa193c53584db0fae0f5c11e81410b9e07740ea81ad07a606440148c46806b29ac0fb802b10ca0b5433089d50fee0f5c01a885f00060aec4ea875d11761d94452882b0f12083c4ce80ef076227ac18887d705c20824288814100fe11342e783d303a900d60fb850b01a6121c295848104220d341c28a36806719844ea401d803a1004415401d854e101c535801d0a5e151c2a2853b0a6a07dc1eb80350bfa136c27984df00661ddc3c0883301f608f44ea860107d61ad403682eb081a0f8a036c3d703d6173c42789d480670a9c01a85fd09be136c200840714d6007429d81f70f1200cc1eb85350a8a151c29788a511b21e145598275114e2b0c38180930166267420583110412173c2c4859118ca093c22180e0806b10041538407081229ac00e853b03ee1e2401985350a8a1d6c3b2875d11d2229446c891911761e14559827504da078c4c1873f053e1c0c05984df012a10341888645041207ac4ea401d880e1024200801d03ee1e241db401d806a00742ff8601004300844ea401d880200d42048a6b0f1216941538627112e1ddc27988a511b220cc3c28ab300e203ec39f89d500da079c2c28377003901b6313877711b201c43c28ab30ee21cbc34688a50ed623a43ba8035054e191c32282e9003a104c04f806c81f708d40f54071854e178c2ee826d093a225a00ec8a502660c2c17088d90f0a00d41538401003a09b459b81290d060cbc03689d500e217fc14f80fb0ee223944d381f7080e071a07dc2a717ea18b40e38397063a07da038c6fb0c4d01b615386010ea6128a00ec8a502660c44104830b11b21e14346873f0e3a00d415384010bc202ec313889703ee1dac3b8877509e223a4397840714d607ac4ea82eb0f921164038806d0c8a16141b9801c813f1cfc3c282a708020dc41bb80950c8e0ba43e48133062201c4036801d81f604e404f8019003903ee12b8677095a09ac05b409583ce161201ac2a709be120c0b185fd0bc21d6c3b2875d01b21cd446c88bb012a00d45598572806704c441982a7094217f43b288d90f0a1d7445d875b11d21cd424f85350a8a14bc53583d70b4a04a409c8131026e1004415823d0a220d4c2e786610af2275430083d50c8e1ad432282eb0066103426383e281e7181415380bb01e60ea2070c80b05820382079c375054e03cc0bf822509f21e44498876501ea03ac05a88a511b21b240c6818b165e1e143898b9903da1a02079ca6b0c0a102c20080f30c4e14bc2a187d70a1e053c25f83490a563192079ca6b08021dc44728bbf01bf2f243eb40db81b62672040c28d0cda308202ec3db0495013e0b384f909d613f407984db009e206440a805d07f220840bf802b07ae073c06f8359188e0db41a4834d0102205c22d847681bf2c84410405d90422c84410881907f212342288817074e20644ea80fb1046017421e879d0fca1d6c47480df057a042206fc24d049e164406f41098c0212342fb825f0c3e03041578c0509160b844ef84d280bb03ec411899d086a20943b888e50fca1e72027c05d0c66136c4ea84fd09d613e40b3878b0292013c53e40f988ae072a052c0a5086a30ea027c4db13aa13f427584f902ce1e2c0a480f30cda00ac08485990f0e209c42380f9009e0d741ab855b0b9a164456441098cda13ac26d80d502120d7c1eb819b082a11f20cdc66d07ae11a4105802b0372311a0a4c83d10c619b41eb846906be11fc01588650c020f5c2fb84230d6a1dac23e88e908a610543228a370af220d202ec4eb02ce13e427e84db03ee017419e819b071213e40fb84db09d612341d381a104c2052414687b902f226dc2c881b50e79068624680830709066e2468451033615441fc8a368337123404180d30666254a02ec4f903ee13f4336805d033610043d1419b89f207dc0b384eb091a136c0bf8083008f0f5c1af866d06b20db423f8047083620da0b3c4f909e613ac27e80f3108221d440e8167030719b457e416782fe0fe40bb4143880e040a08cc20b133904561318adc821313f4422802b108d03ce07989d481f31f943d140f3860e)))) (q (q (q (ReplayFast.packedGroup 6 0x101c02d40618f1220ac0168a4f0062013c3eb860105d229ac06f85830f021df445288bb061227ac4c98209041a2674297806d029e11544ee838a80b707dc3c4882b005a293c018804f0936016c030807100f21bb4185830901d61b5203cc6010bee1b6c45d862908721e04452830b05560c22038c1f70f1220ac0168a4f0062013c3eb805b00c208f40a7835700da143430085f705c20bac02a86850daa267439180ef062229ac37586ed07ae23a445d85cf175615e434740618f1220ac0168a4f0062013c3eb850d0c0217dc03882eb0f921a1429386d9113623a43b889930c5214bc55d840d14d619141eb806080e300c40168a4f10561e2403c86ed00e2089a03cc789105600b45278031009e1f5c28685f706160c244f580eb0b3a082446c83eb07ae29aa038c5390a96180437586ed11d21b6c45d87690a4e18a4206870280b707dc018802d149e126c30085f710561e2407a805b0616204437586ed11d21b6c45d86470ed218a428b840d073a10e4293870280b71e24415802d149e00c402787d705c20b9c405805b133a01c41ab814f047a0152038c02d149e03d43c4882b0062013c3eb850d0c0217dc10e83110dd61bb453588e911760f5c4c98629154e14bc20684ca80c315e411a85ce80b700b452780f500d21e244158031009e1f5c1348641018e010c53580df07ae016c10e8311129a1bb409a81250db622ec61d878513262eac5da839d1141016e2868357029e08f429485cf0eae075c0d683d280ab098c22482c1088d013e2fb86410fca013c3b283d5114a23645ae8aab02661f2411f4031805a293c30086230bee19044158789060e1fdc16a866f00621f5c3f2804f0eca1d741ea8897114a22ec297862904ba0e7402588f51602267406e880a80970c1c01686230c820b5433785a508ca00a40364031860e00b4311864105aa19bc3fb86010bee14340a98031112e14bc06984bf12ea2af462540318fee054c183802d0c46190416a866f006227b42df84b280631fdc183802d0c46190416a866f02a603b2016ca4f0062012c3fb886500e200ac0fb85f7005a217c27689a7026e14fc01fc055016625fa016c03110ca01c401583070aca07dc01687d700b6202c30a85f7007e13942be8a3912621d8c077869d133a265c2da82c5142d00fe131861516aa0fd44e2403b81be29aa018c865005a1f5c03f803f133a016c4058865058601c401687d70c2a0c1c018885f103e053c01d8bcd047614b43ab856a806309a44328071005607dc01885f710561e2424d84ed000603bc021893100f2032a01fc05b10162194161802d0fae02e401f85610ab100fe02d880b10ca0b0c038802b03ee111410787f700c217dc30a881f09da17f43b288a5012a027c050802d0fae20ac3c4846318ca10c401f409f80b6202c24b8c04812b016c131880a8127109c5f64073851e07f2025c86500b6202c15f802d076a1f5a018c031013e012c3fb802d0fae1314432404b809600c4039800310be2194320882b0f120c1c13480cf131208a4030899d0086032a030c86500b6202c01687d700e6000c42f89a70eca236404a80b90f1220ac10480b704520b0c2ac8a3700c2024c065c9a70eca23644528a7f0f0a230413a40b9827e05345ad40b785861854218863c812b09a403980030412016c40580b910c9012e01880730006217c104805b1016219402582d5013e01d40fb89a70eca236404a80b701732f344cb84cd00862e7205bc03110ca027c02d880b0586258204ac03100e6025204fc07300062194183856500eb101c0154073841200b43eb886500b6202c183803b0aca01c4015403b8c82135426c814f099a033c5e6403190ca00c401d885f09da01d40fb403b8062136c4328641007615742ab81f709ca13dc246811b107900ee432803109b600b43eb8071005607dc272810e80631e2c432805b101618542fb802b03ee00c43fb85fd0eca1d743b188d912321a742dd85b90a5e15e42be803b10be234416180b6807f0b0c1fd82e1123a1584283899c807700b4115403190ca00ac0fb802d0fae016c405803110be054c4bd4031857e18542fb85fd0ec61a742dd852f0a7e18f40a08151179a111401f402d90ca016c40586150bee1904027807310be17f43b1869d005a009415f803b013e2c440e880310b7616e42978579074602de31e8bcd035a0612018c86500b6202c039885f005a185415f809f16220744018803982ae05145ad403190ca016c4058641009e01cc42f80030bee17f43b286ab0eba24643b1869d005a00ec30a82bf013e2c440e8803904be1a34452827f012615b44ce80ef11962e0c1758031016d00e612f82bf0bee14f42dd8391072a00e408f827f012615b44ce80ef119602e4065409f80e602562038002807700b4432802500e6000c1128b2c80730e3c1c984ae805b1fdc03987891056190402785f70bfa1d94471899d10be04c43ae89190d9223643b1800310ca016c4058615060e07bc0fb822511a2102450c80390a2600ec0678997099e00b2039c641009e016c40588650bee20ac3c4830700e61fdc2fe8765114a2364471899d05b20b140f785650e8e2b041988673016626d2039c86500b6202c3208307004a0afc12f80950ce601cc4a28ad50ad228dc04f81c316b612441f38114813f219402d880b057e097c04f827917ba) (ReplayFast.packedGroup 6 0x241d7833880e3124c0d88070806f01740c28249057205f43348389110605bc033817b101a0be401b405d82fa164442c805d0ac6066c0b6817d0a0a062c0c9405d8b2205f4282866900b9066e0c2811b02fa141401583590d3e294409f418582fa0d640c2419386ca2f941b641858cd20614144828714e506160c2861302fa19a454c85050c72135c2e08242830b06140be850506d2062e1ac817c830b06140be850516420d6400483cd06960d920c2c8290055017602e806682fb00ac19e8409020505be2828a6882db19a4235416b904200ac411416780d611e20b1c05301ad05863ce81598802018a0abc4f30f4a266a02ac2a7147e01543ae407f805205440ff82a8807f00fc0d4807f01820aba0a8c0a1005204220a7c27504da029c12b88a081f701ac07d414d81561d320a4c7650eba236445d8282818f031c16e413f818e112a061c0c70185035e06b899c827b0b4c4ce40ff81fe267209dc445133904d6221899c826710f44ce405380a6267202bc057133902ae055899c81fb03f44ce4125856e267208dc2d113390456164899c80b301644ce40c181822672089c6410b45043e320859e821319644ea40fb8ca2275207ac65513a903ce32989d481df195c4ea40ed8cca2752075c59513a9039618189d481c70bf44ea40e1860a275206fc2f713a9037617d89d481a3164c4ea40cf8b162752065c58f13a902de33189d48167197c4ea40ad8c322752051c61713a9028630d89d4812316b4048409f84ca279a04bc17f0669025610d839e812713cc5a6408f89de023a044c6010c8d020e146842080ff099c2b34079891a020a03bc247044101d611e8536806310ec018407380020222038c553171501b616d800280cb044c0d9402f805e000a031c00310310186287836e80b70d0c0b040558db60e92028c24f1339013e22e89d4809b1004001401d803a2752025c0a3012e228201dc28d04e615ea018c66b0c2626ba013c57f0005006e44889d4802f0fe400140118bf213ac10b893080073174001400f88c22752001c01b0006275400b861b00960c04007850d0cc229dc32a823508ba163451b400f83ee00ec43287890062009c41580650036005c025804d001e10a41c68a390eba22ec5cb87650d1a23640a784e50006275418085610f520154079899d17be004461d404d829e098c0d4816c801f00c401d8865004e28e43ae88bb172e1e24415806509ca01344ce87a717561c0c027800f1059013e41587890326241c06c404d8006275400b830104c6112201dc00313aa00ec00b404b804e1f5c275803104d2000c4ea80170c3617e44158789060e0c0401d88650bfa1d7414a817d03b607dc0328215007f0b044ce403b8602186c32e80e28063005c013801b0006275441587890fee0b54330865d03ee2194032856f05760c040284017804e006c24d800313aa20ac3c4830710160134330865d03ee219400b87f71016181c01381f709ca17e4415878902c617f429985410eca1d7445288bb006226745d58a270b622dfc05640318036202c30380270bf207dc27285fd0eba22ec314842302c614bc3c4882b00ca121c12e82d3059e13043eb8abd034a093200bc60709ca17e412a87cf00ca2efc0b1875b0eca1d743b185330a821b8c45288d90d9222ec34e87071382229c49782e3002e160438280f3081e104434c82a10912068c36686cf0d6e018c09d822913ca01dc52285b909861492016c2bd1339009e013801b091a24843fb8083138605e4416402780362484280848d000627544e18a5d143a05942bc80270fae043405f882c804f0a9c1128a3f09f2056200dc01b10be000c4ea802d03ee00ec0bb8031004e219406882d50f161982013c00313aa196c49c8301004d00c642f801b00761f5c096802d03ee000c4ea878900620d9c55682d50cb6219201dc02d03ee006c42f800313aa1e243d481bf0056196c16a802706ce0a92018c02d03ee006c42f800313aa00ac3308865145e0b52016c01b005a1f5c018800313aa06fc3d4403180621ea201ac4ed054e2c3c2fe40318062267401687d70036217c01a87f705ae01ca01ac53f09da0a9c09b803f134d00c600d885f000627543d4878b1662197416a402d8036217c29f84ed000627540fd812d07c205ac51f85d70bb20a9c54582d518a2219200dc01b0f51008e13a8b6f04d90076180844c8037217c00d886500ea219400189d510561e240fb801d0586101c32e82d5134e1d9401182e1112224744ce8997012612f407f80530ff228da011c00313aa19740fc401d90ca000c4ea8307009a101c32e401b90be000c4ea83070c46007416a802303ee256433a84ed005a202c303889901762c743b887730bb21024535872f0d3a12a4253835908be006c19d83f70bd61dbc0338069140e0d1c02285bb044a1f5a016c01d0fee00b410781f709da00743fb800313aa267407780310fae089428c89310dda22ec4d640318576097c1478a0102de096a016c00300530c044ea402390be007416a800303e62752001c3070c8200b4311803110be000c00e82d508ca19bc2d280230052012c01a880a80470c1c01686230c8200c4001885f003a0b5433784650bee1bdc59a84db02ee13c441e83d7188a0d6405f836d004620b2018c789105600b45278031009e016c300840701ca00ea02dc061149e)) (q (ReplayFast.packedGroup 6 0x34404040698566028462a403d807a13ec109818880a30b1c01d4045820203b416680dd096100b6062820103b900a609e82ce803b018c200804102c2018c200801d075202d400a801f0f320ff42ba806b000e0974147802d1806019c16f806907b202bc02281f7005202f40484029843e120c26f825d0802001c00f83fd0a8e1e0c3cf8051005211dc3cd84230fc2181c0b98a0d0ee22a1c1a1834507d20f2409385e714861c3205ec0a1018d024621a83a90906151c10f84dd152228343b587770ee21dcc39a88a50e5e1a7425383e5068615e4048810906aa0b84264830d128603a44fb40b580c6100400e806b003e02d40fb823d0066000e001862e816b018c20083a9003a001c00f85a5016a050412e828f005a158403380bd027a0144029853103ba074c05582010a461d3c43481b5026a03140b140bd8802007c00380b5051e14ec27684350c5a18bc3b58771008a02bc39a872f032a120c2538165067613241aa8a06816b10043c180b50f31000e1eb80030dad02d6276853b0bfa1d9446c80990eba24641958ba30316225c4608433053d006e03580a107860f642d9857900360422025c2a7009617f202dc53b09da0bb40948139019900b60b8802c803b00745a5404b80b61d7406488bb025204e45d58bd71142012c12c80d8811b10c43ea405b886e15140c5401d82c2018c20083a9003a016c3d8801f09e60ff42ba83d7006601ac23e80e7000e17f411f875d05c222ec07a85ff11ad016e200801f086a13cc1fe82250a7609040c5862d141a03c407485d70bb21ddc3b88a93114a1b243978b2f0e26129c0f8805a803b2d2c0b083a9003a0234049c159003d023610b84f3025a05bc57086ed0d862b0405a818c803b0ea40b0801d00c5007e02087b2803b13cc20080410f3e1e0c5a0801d0f62033c0498799027a007c07380ff00ce077c05e879b000e17f411f89310eba0b9411183aa803f04f412680a1007e05dc227805307ba023406d801f16b5024e0988092819f100400e80cf0f6100762008041168214ec5f38799027a03ec3ae88bb11321e6c0bb805301fe0074050803f01b606e60558b5a803b10040208b410a7603ec3ae88bb11321e6c5f38799027a04cc09a801d18c903ee27980070bf9033e0198133026a319405180cf01f506de11283ba82df04b410b816f0e661ddc38c409389e60a9c2fe87650eba236448c88bb04da09d404983ef130505de09e8176836b028401f4177817a019a0b7c8a5157e0c4205bc0b70a0a05bc61a817683670a441798351034a0bfc56440e58522039406e80ed05222b240b8871502a1000e001847483631e4410a875c835f03b408080dd052207620d2c23917a5063e1708ab9031d068e290851f14b900fe133803e81af03040b180d710f20734156415180d605b2027c04f02d9043609d810101ed02f612f80bc81cb21b4086403b81ba00ea070c0fd00cd00b6070828a805300b4050802902a20aa4270828a817b028407280bc82ef032c0ce805d02ed068603580f4822f17b408b863a82ef032c05b80f2823b0a9c2d0888f176d043606e80ed064d02f60d382a8810f043419b407189da07da037c02b10ca00ac08e40498056000c3d9800300562cfa001c0030a5e108c30086250ee223944cd84db00e20eb4043866d00920f5c44189a280930eb400180710a5e108c30086250ee223944cd8087060e012405e855109320dec06a806f02ed021e03183fd010e2054505855100d9021e26d83d7022601b4043881709be2c82089c55115e60ebc005833306c901c600180710cda02c60c9806280e327d40998415000614bc211802b00e20b54031886517be264c61d87770eba313420d88d9177209bc3eb8253016101c6001802f0056064c20087b301aa01c43cc40038056068c0d284150832044c00181a11681044e01981a3034a105420c802b022605b40e741a58346170c2de89f507ae00cc4d141a380660eb407d80ad014631920c5c8930bf9038e56480e30cda11bc0c58ac8810301ac07740718cda0f5c08980710a163042038c3ad005606b4040854d111a0452024c071022614bc211802b0346069425a8049093229d20d2c02b0349068e0d181a594d61eca0d1c6090a5e29d2024c66d0526091c28681530d8223dc0244071875a00ac0d18389111a01c20d1c1a309fe0eb4015842b0359068e146866d0226304433685c908e60f745bd411382260a3428f85bf075a00ac6328415083200940c98b41056206862e085c30a3e16fc2de83ad0a5e108c3168777114a0694073896901e9044e01585bf004a044c0c980cb01a20eb428f85c3034617042de840107fa06943ce857501ce00443ca81a117d1031e06382788327100414c41138226081410186fe8227064c28f802b075a068c2158c65082e106408983c68327170c0c941a3834606b6163808083470d5c0d141a587fa11f420a89a31415068e01585bf0a5e108c01283a905622d04200806d000e032c31684df112902a656480a88343054c2158140833f040408a8328833b038c033419b8a220f5c33688fc8093174c0ce83dd0091064e33680dd064e06f4237818b81a203ba0c2cb5f0f5905f645f82f906260f7408985d282db037407a4071822a020202ec5e9015a028c1d784d0806f19a40be8505030a0ae4124805d139a00dc282880d00e2) (ReplayFast.packedGroup 6 0x2cdc00286770d7a00f201fc7f7007e29bc028403f85aa1fdc03182cd028a06a401f861d136e016418d81d280b70b34335813b12c1015e1d4802309e6012c01a8063020220ac3c4800d1016015c432899b049a052421182d514ea19b44ac405780c6040409d824c805b012403b4023806a1f5c01180030059014603182cd01b6015c416402d8366018a011c0350fae1ea4036800d00a2219402580630202000c166882b0f1217dc1d4880b00461fdc0408149113207dc4cd84090ed604bc26d84df107a23a417080c6804700d43eb806d00a22194031804b02020034011805b14ea108c016406d806a0144432804b00c6000c166810712b10146025803500c6000c166810a806b00340c9803500a207dc029c04b0202000c3368596806b0144070800d075200d4279899b0eb623a40258101000617dc12681f700920d7433680c505c2288404440518122038201ac00d03260144025810100060b3401a805303ee156c08387c680a70034028804b0202000c01a83a900da13b44cd875b11d2014c07c87c680a70144006804b0202000c1668035034a06cc1ef87ed031e20ea028c04b0202000c166805103ee00ac33687af0fbd0146025810100060b3402987df02760a8c02880d701ed014e00683a909da266c3ad88e90096040400182cd021606940d9801f101e063c1ff4035801a01b401a804b00061f2c1478141027a0a0448b814c806b000c01a80ea805b000c09e82390282069445f8053005a058a01ac00d006a000c0258093027a1f7c18782930ea9024e09d80e8809702a404987f717be0ea402580a901261fdc00687891056055c432802b10c62a0c3ae89190eca236408e8003019e092409884f304e2178c17984a9089a14bc0e082a2812702a406780250cd62194336809110c5012e054809310ca1f5c4158789019e0ea405d87f70096137c27880c300b502ee00680a90126219430080cf0bee0ea4012866d0176218a068c1b31015024e06780030152024c3eb40a9819e000c07280eb01c20ea405484f301a102a631780e1019e000c07282c7001a01b420087950242038c05440eb835a07da054c1f704ee02a4102819a81d30b1c33580310546045c24a805081cb0ea407280e1001a17dc5db875d014a18ca072c40101c218bc06780e303ee000c1d487950f3e1e0c3cc83df0096137c1af40e3875213b406840e18802007a068c00d03920ea2067c0b1001903261d484f3001a15f41f081811519024e124810a8123003401ac6010bee02ec1d4401981c20692009c067034e0ab2001c0130006169400c4013800600342fb83a9012200d400f8401002500d60488035012603243ef866b15f6020c08640c981220324066cb3f003d032601a8093012206aa049c091012500d631983a9006a000a063c6011456191c2298579153502f652e81a31096080c0874003800602f400cc05b018d000e0018a6b0f16006405e800d07522cd40c140238cda0a4c123819e8033018c20080038f16006413480230cda000c3d183fd05a9000e3c5802303060ea40018795025a02f40c2800c80071e2c011866d003209a416a878b00460ea405e800d0cda091c499876b11d217dc30083fd0f46066c2bc864508a6000a05ec1f700321e2c006802f02d602f420083bc818f003408883a8818720fc41e40bd804a19a44324091880e0ef2011c299001900663198019075200340118601150a24cc066877711b2024409b88a704a22c64037c1050f29008e011806e812300341d489330eee23642cd8062804718cc01181f7075200343008403019a101c54280c90179008e0068019075217dc1fc8023017a313c01b84df0bfa1d9446c82510f51008e1d48137001a17dc02d878f0806024200cc633001a0ea40638601019a030c01183a9001a07dc5428019030629aa00cc7830031008e1d4800d12661ddc46c8137053226f403140198752151c09b800d12661dc439788310eee23644f4827500320fb401140cd89e626fa061c00d018e0ea42018407150a07dc06180c98f2a20fc3d140c78f1601be03781f68187003405ec4070531021604282551015003e056800f01e902de050835104c604144dd807f083a030a040c607010102be02c83b28157032c44180b6813702ac1c340918bfa0fe4116408f8afe018a046c62f00c500363c5800c80e306d40dc843e80a3109c046401d81da21b4028400d801a278400e80ed02a1016e03883a8801b0074072800c80a304040928324801b016c59f8b4b0752014402d801d01da023c06e806b01de05b405680a301220344564816714d6003423e40918296023e09680ed11d61d2c047857901ba03cc2ff869080a3016c028883281030a9c05d405180b60144035801d01da05b405180ad01da1004535809b001a11f40718862801b0e841eb800c80a3016c1d4801d01da01445f3836280b7007c02d801d01da0ea43ca80dd01021ec40488799051a00ec041857b022a1e6c30380af159205ec27184350f5102be0768a9c81231e5404087b101ba04b4279854701da18ac211816701222b22040c0dd09e6151c0768aa104361e64041879b0c0e2a4c2bc808080b7007c00e80ed07521e0c06e80510f32115c062805b015e007407680510f320c1c03580bd0f51031608082cd064902f606a8478816b028c07580f2815f03b456487b10123))) (q (q (ReplayFast.packedGroup 6 0x1e2c076806b189a067400781a10bd6028c1fb83af001607da006c00d0042000c2728a58801b0084300878b03ee0f5c33680810d6a1dac474800d0047000c33685fb08ea114c441884f0ba50086001878b000a108c21a87a90fee010c0108863019e139462d80d90a860954068402181021e2c33683d708fe220c5c68467021e044a009c039094900160228004801b01244418104800b2d04001878b001a05fc27580130c662a8409580050f62297c065400582020c1c1eb866d000a035423f40058cda040400280208033181c0c34013820218cc009830701f1004e01a8101060e218c3c8875d1176004a006c78b060e18cc00c800d01aa2d2400185f9020206bc300802303ee13942a1857d1476264c1e1876b11d219142298476801b006400687d680330404183801901f21f5a01ac08100b9003600185f9020200d40fb84e50a86316c44b800d0c0e202a01ac07707ae19b4024847e8047000c148803d00ee041c3368247015205f4193402180061fdc40583b9138d007601c804f0102031402880f106650066166803d047202e41488197048a05c445f8018801717a40564007817200f402d80d6800b0bcc0928b60800700140018111011d0016001810302b227d40058003003a039406d80eb0042001406e80b3016a1e2c0118006805f1fdc3eb8863161a223c541402181d6036c072810b021201cc071808b01fa292407a400b80061e2c08d4007801600240034005800a05e406940058006007400280db006e0394003806d007d001e0af83330121001606d810b01c603dc06f40039682000c002802f006a018c01d802103ee18bc02b8b4b09f2018c21a807d0802001c0c5403b8006001402f8035805e015c12e828d01f603742bd817b16961e2c011802101da2b240128083016a0934446854f019218ba017c02f02c22d04146825d01f6015c3c580350c5e0a3412e80fb00ae1e2c01a84350d6a1dc4472876b11d217dc01d807901b62a0c02381f680770a3406d8601013e01e402b8710806b09a416a87d70cda04740fb400580ce000c002808d0006015c033800516961e2c5a0802103ee13e4031807d02c21004003879f036e225c51f811f0c0e1d943ae87630f36229445d869d06f201c2002c28d022a001406e89fb15fe00ec061831f0112026c0768065006a0df4034824c80cf000c02280b080af05d406980bc808b0974146811504f6030c0dc403f810e015a001c04500c618bc02280630c622d0401f8067004207dc0018b4b0f221d94364816108021c4c3cf805480cf011402fc017120101165a0803f008a18cc3c5805f00ce18bc08c405f80421bf408c843517be029446384010eba1e6c03787910f61011601f805f00ce18cc3c58021008a024c065405f807e02ac02f878b0c66024e183810101da03fa03dc0dd0142068202fc6fd060e1fdc3eb886301961e443ae88bb0f160404009c0130182093201fc0b113ea00fc3c580cd0dfa036c072863317be017c21a80a508021ad4463875d0f2a1ddc3cd8a5d01a61e4446c82f304061ec43a381ba80bf036c06787d70cda01741eb874711361dc408b86b4807f02c44fa878b02021bf401f805f0c66038401780d5049a2d2202fc0db005e21943fb880b0fae0954126842301261b7408f81a301bd00fe01780af01c21bf406d8101005e00fc06a80f900f610043d8866d161100fe02f812505e6098c06d80bf0e021fd401f83cb188902be09282f30dfa040443287f70026032c3368b608027017c09282f30026113451b8093007e0f2c057406782ea03a4119829100ce02ec5f140f180da043402840bf81b603944b683690e5201b402b407d8a5e150c07840598002016403e4003817e000a08dc66b000204ec08d863a821319ac084411d8a8613e462d41198042033a08bc42314c5033e41587890fae06c443140cb8fae2a844314093826604d408c80d5146d0086067802080f72a845a4401380b6024c0098a3680bb19b41eb835d009e1752010c02101ca032c019807b00b9000e072806b06b2000c1fb40ff81aa059a009c1250266004a07ec417027d035e01f80508183108c06a892f1015004e06080d701fa21e4009408781ca021a07bc0ff188102f614780f6810f036c05e4003810e000a089c1130005022e0458002822311b40014097812e000a087c58d000504360ad800282171094001410983c2000a082c39900050186030800281ff051c001407380e6000a07dc47b000503de0cc800280f301e400140f584fa000a079c32300050006000800280f701ec00140f18322000a075cc0b000503a6281800281cb123400140e392a6000a06fcb450005036e280800281a7270c00140cf89fe000a064cadb000501d603a8002818f14ac00140c581a6000a061cbdd000502ee3df8002815b114400140a98aa2000a049c42f0005024625d80028113057400140818a16000a036c34d0005016e214800280b315a40014057896e000a029c4b90005014625f8002809f0d5c001404b82a6000a01fc349000500f62878002806b2d44001402381da02b4027401d82aa000a006c0df0039001607e8aee80071e2c1d4802309e6012c01a8063020220ac3c4800d00061ea402b805b10ca266c3ad87650eba1d8c39a88d90d92246434e805310c6256453a80c90246108c01f813117b22f1442a8bff0bc6) (ReplayFast.packedGroup 4 0x27d42fc803d000e031c43483e707ee004c3d884e5031614bc04b401380660f5c03a400b8006003c01c800d009a1e2c00f89f50bf20024038801300161e6c3ca87b109d617f4112875d126222ec07382970031004e014800f8002003400b804d00c618c400783fd000617e43cf8783003e139402a8bbf0eb61cd43b288d90eba22ec5cb83c100260cfc15a401380060cfc38186bb0132053c04e875f014e23fc0b4400f800200340138017009a018c318801503ee27d4005c009001500360008160801700cc027808107ae15da004c0010161001603581a101de17a42e285c300a500064fa80050016046c335805900020b2c01880f300122c7c58d400180160004002800b0082000c002810902360034272802b0802010c3fb80d9010a00ba006c02b02950006002866b000201ac0d08c4d0339002e0a180059682003401080050f1603b401284350016004c200806b189a067400781a101de17a4051857910d2025403087948043003401081f7000613944cd875d1176302400940218f1600143368025086a000c30086290ee223943b588e901020f5c2008bb90f2a00b4011400d8f1600340028021006a000c21a80ed14721d7445d80a5125e01ec3f64035800613942d287a90fee010c06780d90bc2095458e880b0a8602da010c00d0017)) (q (ReplayFast.packedGroup 2 0x7c004806b13ea17e4272821f0a8628e4498818b112e1d8c07384230c0e1a7423b801b0f3500060008003001a01343c5801f0012018c03589f50bf2003c134800b086a001c3ca84eb0bfa1d7445d862916ca17fc3cd85a704be007403f400780060004006804d0f16007c031800b086a003c01c800900d6) (ReplayFast.packedGroup 1 0x6003c0068009009a1e2c4fa806b0002001c3d8803307ae11f423a80e7009200440828b4b1156012c002400780060004006804d0f16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459456 : (runProg 6 (evenMask 217) (s2459456,get4 s2459456 0) p2459456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h75 h91 h106 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2459456 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4032,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2239 44) 60),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1340 u122 122),Z2488,Z3325⟩,⟨Z800,(R u91 Z1592 91),Z2676,Z3663⟩,⟨Z971,(R u101 Z1892 101),Z2815,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4075,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1198,(R u101 Z2322 101),Z3155⟩,⟨Z456,(R Z1472 u30 30),Z2554,Z3412⟩,⟨Z866,Z1654,(R u101 Z2732 101),Z3756⟩,⟨Z1025,(R u101 Z1933 101),Z2857,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z180,Z4108,Z180,Z180⟩,Z1223,Z2369,Z3211⟩,⟨Z635,Z1534,Z2594,Z3508⟩,⟨Z892,Z1728,Z2767,Z3823⟩,⟨Z1089,(R u101 (R u71 Z2000 71) 101),Z2888,(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4135 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1270 121),(R u107 Z2420 107),Z3298⟩,⟨(R u7 Z714 7),Z1553,Z2650,Z3570⟩,⟨Z913,Z1831,Z2792,Z3861⟩,⟨(R u7 Z1132 7),Z2061,(R u57 Z2925 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u60 (R u44 Z2243 44) 60),(R u57 Z3117 57)⟩,⟨(R u71 Z369 71),(R u91 (R u75 Z1384 75) 91),(R u57 Z2503 57),Z3335⟩,⟨Z811,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2683,Z3670⟩,⟨(R Z994 u28 28),(R u101 Z1901 101),Z2833,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,Z2336,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z462,Z1495,(R Z2563 u58 58),Z3449⟩,⟨Z873,Z1658,(R u101 Z2742 101),Z3774⟩,⟨Z1054,(R u101 Z1937 101),Z2862,(R (R Z3951 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4113,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1227,(R Z2376 u106 106),(R Z3234 u64 64)⟩,⟨Z653,Z1538,Z2618,Z3515⟩,⟨Z899,Z1750,Z2772,Z3827⟩,⟨Z1103,Z2033,Z2901,Z3983⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,Z1288,Z2444,Z3305⟩,⟨Z761,Z1562,(R u60 Z2655 60),Z3613⟩,⟨(R Z938 u27 27),Z1867,Z2796,Z3868⟩,⟨(R u7 Z1143 7),(R u44 Z2119 44),(R u121 Z2939 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1187,(R u37 Z2285 37),(R u121 Z3136 121)⟩,⟨(R u1 Z396 1),(R u91 Z1425 91),(R u121 Z2523 121),Z3353⟩,⟨(R u65 Z840 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2692,Z3706⟩,⟨Z1006,(R u37 Z1907 37),Z2839,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,Z2345,Z3192⟩,⟨Z557,Z1499,Z2568,Z3472⟩,⟨Z879,(R u37 (R u1 Z1678 1) 37),Z2754,Z3780⟩,⟨(R Z1070 u69 69),(R u101 Z1941 101),Z2872,(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z285,Z4120,Z285,Z285⟩,Z1233,(R Z2381 u106 106),(R Z3258 u123 123)⟩,⟨Z689,Z1542,(R Z2641 u123 123),Z3531⟩,⟨Z904,(R Z1760 u106 106),Z2780,Z3832⟩,⟨Z1117,Z2051,Z2909,Z3987⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4152,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1312 u28 28) u58 58),Z2469,(R Z3313 u124 124)⟩,⟨Z772,(R Z1579 u27 27),(R u60 Z2661 60),Z3617⟩,⟨(R u91 Z948 91),(R u37 Z1875 37),Z2800,Z3876⟩,⟨(R u7 Z1149 7),(R Z2142 u58 58),(R u121 Z2943 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4070 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨Z450,(R Z1468 u30 30),Z2537,Z3385⟩,⟨(R u65 Z854 65),Z1646,(R u37 Z2706 37),Z3746⟩,⟨Z1020,(R u37 Z1911 37),Z2850,(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z155,Z4100,Z155,Z155⟩,Z1219,Z2351,(R Z3206 u122 122)⟩,⟨Z599,Z1530,(R Z2589 u122 122),Z3500⟩,⟨Z884,(R u101 (R u65 Z1704 65) 101),Z2762,Z3816⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R Z2884 u64 64),Z3961⟩⟩,⟨⟨⟨Z293,Z4128,Z293,Z293⟩,(R u57 Z1245 57),(R Z2404 u43 43),(R Z3263 u123 123)⟩,⟨Z703,Z1546,(R Z2646 u123 123),Z3563⟩,⟨Z908,(R u107 Z1799 107),Z2786,Z3854⟩,⟨Z1126,Z2055,(R u57 Z2920 57),Z3993⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1336 u122 122),(R Z2484 u108 108),Z3319⟩,⟨Z778,(R u91 Z1584 91),(R u60 Z2665 60),Z3635⟩,⟨(R u91 Z958 91),(R u37 (R Z1888 u5 5) 37),Z2806,Z3880⟩,⟨(R u71 Z1165 71),(R u60 (R u44 Z2235 44) 60),(R u60 (R u57 Z3001 57) 60),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4033,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2240 44) 60),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z366 71),Z4164,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 Z1372 91),(R u57 Z2490 57),Z3327⟩,⟨Z804,Z1594,Z2677,Z3665⟩,⟨(R Z991 u28 28),(R u101 Z1895 101),Z2824,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1199,Z2329,Z3158⟩,⟨Z457,Z1475,Z2557,Z3439⟩,⟨Z868,Z1655,(R u101 Z2736 101),Z3757⟩,⟨(R Z1046 u5 5),(R u101 Z1934 101),Z2858,(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z183,Z4109,Z183,Z183⟩,Z1224,Z2370,Z3231⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1535,Z2607,Z3509⟩,⟨Z894,Z1729,Z2768,Z3824⟩,⟨(R Z1098 u30 30),Z2011,Z2889,Z3978⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4136 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2432 u79 79),Z3299⟩,⟨(R u7 Z719 7),Z1555,Z2651,Z3589⟩,⟨Z914,Z1845,Z2793,Z3862⟩,⟨(R u7 Z1135 7),Z2064,(R u57 Z2927 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4056 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1183,Z2276,(R u57 Z3118 57)⟩,⟨(R u71 Z370 71),(R (R u91 Z1389 91) u123 123),Z2511,Z3336⟩,⟨(R u1 Z814 1),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2685,Z3689⟩,⟨(R Z995 u28 28),(R u101 (R Z1904 u69 69) 101),Z2834,Z3925⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4085 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1205,Z2339,(R (R Z3183 u30 30) u58 58)⟩,⟨Z483,Z1496,(R Z2565 u58 58),Z3458⟩,⟨Z875,(R u37 (R u1 Z1666 1) 37),(R u101 Z2745 101),Z3775⟩,⟨Z1056,(R u101 Z1938 101),Z2863,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z261,(R Z4114 u106 106),Z261,Z261⟩,Z1228,(R Z2377 u106 106),(R Z3235 u64 64)⟩,⟨Z674,Z1539,Z2619,Z3517⟩,⟨Z901,Z1751,Z2773,Z3828⟩,⟨Z1108,Z2048,Z2906,Z3984⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4148,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1296,(R u44 Z2448 44),Z3306⟩,⟨Z764,Z1563,(R u60 Z2656 60),Z3614⟩,⟨(R Z943 u27 27),(R Z1868 u108 108),Z2797,Z3873⟩,⟨(R u7 Z1145 7),(R u44 Z2130 44),(R u121 Z2940 121),(R Z4008 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,(R u37 Z2287 37),(R u121 Z3137 121)⟩,⟨Z440,Z1431,(R u121 Z2525 121),Z3375⟩,⟨(R u65 Z843 65),Z1634,(R Z2699 u124 124),Z3708⟩,⟨Z1016,(R u37 Z1908 37),Z2841,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4092,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,Z2346,Z3193⟩,⟨(R u44 Z559 44),Z1527,Z2580,Z3488⟩,⟨Z880,(R u101 (R u65 Z1692 65) 101),Z2755,Z3783⟩,⟨(R Z1072 u69 69),Z1957,(R Z2880 u64 64),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z1235,Z2382,(R Z3259 u123 123)⟩,⟨Z696,Z1543,(R Z2642 u123 123),Z3534⟩,⟨Z905,(R Z1763 u106 106),Z2781,Z3833⟩,⟨Z1123,Z2052,Z2910,Z3988⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4153,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1313 u30 30) u58 58),Z2476,(R Z3315 u124 124)⟩,⟨Z774,(R u91 Z1580 91),(R u60 Z2662 60),Z3619⟩,⟨Z950,(R u37 Z1876 37),Z2802,Z3877⟩,⟨(R u71 Z1158 71),(R u107 Z2207 107),(R u121 Z2944 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨Z452,(R Z1469 u30 30),Z2541,Z3386⟩,⟨(R u65 Z856 65),Z1650,(R u37 Z2710 37),Z3752⟩,⟨Z1021,(R u37 Z1912 37),Z2853,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,Z1220,Z2358,(R Z3207 u122 122)⟩,⟨Z602,Z1531,(R Z2591 u122 122),Z3501⟩,⟨Z887,Z1712,Z2764,Z3817⟩,⟨Z1076,(R u37 (R u7 Z1974 7) 37),(R Z2885 u64 64),Z3964⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4129,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1254 57),(R u107 Z2409 107),Z3292⟩,⟨Z704,Z1547,Z2647,Z3564⟩,⟨Z909,Z1818,Z2788,Z3858⟩,⟨Z1127,Z2056,(R u57 Z2922 57),Z3994⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4158,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1337 u122 122),Z2485,Z3321⟩,⟨Z780,(R u91 Z1586 91),Z2666,Z3644⟩,⟨(R u91 Z961 91),(R u101 Z1889 101),Z2808,Z3881⟩,⟨(R u71 Z1167 71),(R u44 Z2236 44),(R u57 Z3010 57),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),(R u44 Z2241 44),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 (R u75 Z1373 75) 91),(R u57 Z2493 57),Z3328⟩,⟨(R (R Z805 u76 76) u79 79),(R u91 Z1597 91),Z2679,Z3666⟩,⟨(R Z992 u28 28),(R u101 Z1898 101),Z2829,Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1200,Z2332,(R (R Z3179 u58 58) u64 64)⟩,⟨Z459,Z1493,Z2560,Z3441⟩,⟨Z869,Z1656,(R u101 Z2738 101),Z3763⟩,⟨Z1050,(R u101 Z1935 101),Z2859,(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,Z1225,Z2371,(R Z3232 u64 64)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1536,Z2615,Z3510⟩,⟨Z895,Z1732,Z2770,Z3825⟩,⟨(R Z1100 u30 30),Z2025,Z2892,Z3980⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4138 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u91 Z1276 91) 121),Z2435,Z3300⟩,⟨(R u7 Z725 7),Z1556,(R u60 Z2652 60),Z3596⟩,⟨Z917,(R Z1865 u108 108),Z2794,Z3864⟩,⟨(R u7 Z1137 7),(R Z2086 u43 43),(R u57 Z2928 57),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4061,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1184,(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨Z386,(R u91 Z1421 91),(R u121 Z2516 121),Z3339⟩,⟨(R u1 Z817 1),(R (R Z1630 u30 30) u64 64),Z2686,Z3691⟩,⟨(R Z996 u28 28),Z1905,Z2836,Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4086 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1209,Z2341,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R (R (R Z488 u73 73) u76 76) u106 106),Z1497,(R Z2566 u58 58),Z3469⟩,⟨Z877,(R u37 (R u1 Z1672 1) 37),Z2748,Z3776⟩,⟨Z1058,(R u101 Z1939 101),Z2865,(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z264,(R Z4115 u106 106),Z264,Z264⟩,Z1229,(R Z2378 u106 106),(R Z3236 u64 64)⟩,⟨(R Z678 u30 30),Z1540,Z2621,Z3521⟩,⟨Z902,Z1754,Z2776,Z3829⟩,⟨Z1112,Z2049,Z2907,Z3985⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4149,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2450,Z3310⟩,⟨Z768,Z1568,(R u60 Z2658 60),Z3615⟩,⟨(R u91 Z945 91),(R Z1869 u108 108),Z2798,Z3874⟩,⟨(R u7 Z1146 7),(R u44 Z2132 44),(R u121 Z2941 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1191,(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨Z443,(R (R Z1446 u76 76) u124 124),(R u121 Z2529 121),Z3382⟩,⟨(R u65 Z847 65),Z1635,Z2700,Z3710⟩,⟨Z1017,(R u37 Z1909 37),Z2843,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4095,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1215,Z2348,Z3204⟩,⟨(R u44 Z564 44),Z1528,Z2586,Z3489⟩,⟨Z881,(R u101 (R u65 Z1698 65) 101),Z2758,Z3784⟩,⟨(R Z1073 u69 69),(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z289,Z4124,Z289,Z289⟩,(R u57 Z1242 57),Z2385,(R Z3260 u123 123)⟩,⟨Z699,Z1544,(R Z2644 u123 123),Z3545⟩,⟨Z906,Z1765,Z2783,Z3835⟩,⟨Z1124,Z2053,Z2911,Z3989⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4154,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2482 u108 108),(R Z3316 u124 124)⟩,⟨Z775,Z1581,Z2663,Z3620⟩,⟨(R u91 Z952 91),(R u37 Z1882 37),Z2803,Z3878⟩,⟨(R u71 Z1161 71),(R u107 (R u75 Z2211 75) 107),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4024⟩⟩⟩,⟨⟨⟨⟨Z61,Z4073,Z61,Z61⟩,Z1196,(R u101 Z2317 101),(R u121 Z3149 121)⟩,⟨Z453,(R Z1470 u30 30),Z2545,Z3388⟩,⟨Z859,Z1651,(R u37 Z2716 37),Z3753⟩,⟨Z1022,(R u37 Z1913 37),Z2855,(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4105 u106 106),Z161,Z161⟩,Z1221,Z2359,(R Z3209 u122 122)⟩,⟨Z609,Z1532,(R Z2592 u122 122),Z3505⟩,⟨Z889,Z1724,Z2765,Z3820⟩,⟨Z1080,(R u101 (R u71 Z1988 71) 101),Z2886,Z3967⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4133 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 (R u91 Z1265 91) 121),Z2411,Z3293⟩,⟨(R u7 Z707 7),Z1550,Z2648,Z3566⟩,⟨Z910,(R u44 Z1829 44),Z2790,Z3859⟩,⟨Z1128,Z2057,(R u57 Z2923 57),Z3995⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1338 u122 122),(R Z2486 u108 108),Z3322⟩,⟨Z798,Z1588,(R u60 Z2667 60),Z3645⟩,⟨(R Z966 u67 67),(R u101 Z1890 101),Z2811,Z3882⟩,⟨(R u71 Z1169 71),(R u60 (R u44 Z2237 44) 60),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1177,(R u60 (R u44 Z2242 44) 60),(R u57 Z3112 57)⟩,⟨(R u71 Z368 71),(R u91 (R u75 Z1375 75) 91),(R u57 Z2497 57),Z3333⟩,⟨(R (R Z806 u76 76) u79 79),Z1606,Z2680,Z3668⟩,⟨Z993,(R u101 Z1899 101),Z2832,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1201,Z2335,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z460,Z1494,(R Z2562 u58 58),Z3445⟩,⟨Z871,Z1657,(R u101 Z2740 101),Z3773⟩,⟨Z1051,(R u101 Z1936 101),Z2860,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4112,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1226,Z2375,(R Z3233 u64 64)⟩,⟨Z652,Z1537,Z2616,Z3512⟩,⟨Z897,Z1734,Z2771,Z3826⟩,⟨(R Z1102 u30 30),Z2028,Z2896,Z3981⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z4139 u106 106),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u121 Z1279 121),(R u44 Z2436 44),Z3304⟩,⟨Z758,Z1557,Z2654,Z3610⟩,⟨Z924,(R Z1866 u108 108),Z2795,Z3866⟩,⟨(R u7 Z1139 7),(R u121 (R u107 Z2102 107) 121),(R (R u57 Z2929 57) u58 58),Z4004⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,Z1186,(R u37 Z2281 37),(R u121 Z3132 121)⟩,⟨(R u1 Z392 1),(R u91 Z1422 91),(R u121 Z2519 121),Z3341⟩,⟨(R u1 Z821 1),(R (R Z1631 u28 28) u64 64),Z2689,Z3696⟩,⟨Z1002,(R u37 Z1906 37),Z2837,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4089,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1210,Z2343,Z3186⟩,⟨(R (R (R Z490 u73 73) u76 76) u106 106),Z1498,(R Z2567 u58 58),Z3471⟩,⟨Z878,(R u37 (R u1 Z1677 1) 37),Z2753,Z3778⟩,⟨Z1067,(R u101 Z1940 101),Z2866,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4118,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1231,(R Z2380 u106 106),Z3257⟩,⟨Z685,Z1541,Z2627,Z3524⟩,⟨Z903,Z1757,Z2778,Z3830⟩,⟨Z1115,Z2050,Z2908,Z3986⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4151,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2465,(R Z3312 u124 124)⟩,⟨Z770,Z1569,Z2660,Z3616⟩,⟨Z947,(R Z1870 u108 108),Z2799,Z3875⟩,⟨(R u7 Z1148 7),Z2135,(R u121 Z2942 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,(R u101 Z2307 101),(R u121 Z3142 121)⟩,⟨Z446,Z1447,(R u121 Z2532 121),Z3384⟩,⟨(R u65 Z849 65),Z1644,(R u37 Z2703 37),Z3742⟩,⟨Z1018,(R u37 Z1910 37),Z2847,(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,Z1217,Z2349,(R Z3205 u122 122)⟩,⟨(R (R Z567 u11 11) u28 28),Z1529,(R Z2588 u122 122),Z3491⟩,⟨Z882,(R u101 (R u65 Z1703 65) 101),Z2760,Z3810⟩,⟨(R Z1074 u69 69),(R u37 (R u7 Z1971 7) 37),(R Z2883 u64 64),Z3960⟩⟩,⟨⟨⟨Z290,Z4125,Z290,Z290⟩,(R u57 Z1244 57),Z2392,(R Z3262 u123 123)⟩,⟨Z702,Z1545,(R Z2645 u123 123),Z3551⟩,⟨Z907,(R Z1787 u43 43),Z2784,Z3837⟩,⟨Z1125,Z2054,(R u57 Z2919 57),(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4156,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1326,(R Z2483 u108 108),Z3317⟩,⟨Z777,Z1583,(R u60 Z2664 60),Z3632⟩,⟨Z956,(R u37 Z1885 37),Z2804,Z3879⟩,⟨(R u71 Z1163 71),(R (R (R u107 Z2217 107) u108 108) u123 123),(R u60 (R u57 Z3000 57) 60),(R Z4025 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1197,(R u101 Z2320 101),(R u121 Z3150 121)⟩,⟨Z454,(R Z1471 u30 30),Z2548,Z3390⟩,⟨Z864,Z1653,(R u101 Z2729 101),Z3754⟩,⟨Z1023,(R u101 Z1932 101),Z2856,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z163,Z4107,Z163,Z163⟩,Z1222,Z2365,(R Z3210 u122 122)⟩,⟨(R Z621 u5 5),Z1533,(R Z2593 u122 122),Z3506⟩,⟨Z891,Z1726,Z2766,Z3821⟩,⟨Z1083,(R u101 (R u71 Z1999 71) 101),Z2887,Z3970⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4134 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1268 121),(R u107 Z2414 107),Z3294⟩,⟨(R u7 Z713 7),Z1551,(R u60 Z2649 60),Z3568⟩,⟨Z911,Z1830,Z2791,Z3860⟩,⟨Z1129,Z2060,(R u57 Z2924 57),Z3997⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4161,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1339 u122 122),(R Z2487 u108 108),Z3324⟩,⟨Z799,(R u91 Z1590 91),Z2674,Z3651⟩,⟨Z970,(R u101 Z1891 101),Z2813,Z3883⟩,⟨(R u71 Z1171 71),(R u44 Z2238 44),Z3105,Z4030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459456 ok2459456)
