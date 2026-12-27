import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2198445 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 12175328519692063703106) (lf 141304358904033) (lf 123159530176596)) (node (lf 1261025489527685128) (lf 136904298930391) (lf 3342663) (lf 1261025489527685128)) (node (lf 15839133869) (lf 1603340847951945764) (lf 3473789) (lf 15839133869)) (node (lf 4362559533) (lf 13577312605488510992464) (lf 136350985551916) (lf 4362559533))) (node (node (lf 92369178460297) (lf 1712335) (lf 3227907) (lf 136354475212896)) (node (lf 2214830101) (lf 1794139) (lf 3473749) (lf 2214830101)) (node (lf 62126769446929) (lf 62129454243881) (lf 92369177608216) (lf 62126769446929)) (node (lf 12953575599) (lf 8121147495) (lf 105565599039546) (lf 12953575599))) (node (node (lf 10805715081) (lf 132505178546321) (lf 3326223) (lf 139654620758136)) (node (lf 53330676293663) (lf 139103322218701) (lf 3539297) (lf 53330676293663)) (node (lf 12349513876) (lf 136904835670185) (lf 102265050841116) (lf 12349513876)) (node (lf 565315) (lf 1153058409375531192) (lf 136352327729216) (lf 565315))) (node (node (lf 116558702772373) (lf 990910679573102740) (lf 3457321) (lf 116558702772373)) (node (lf 55528088969221) (lf 9371950412022486253726) (lf 3342703) (lf 55528088969221)) (node (lf 16711622825) (lf 1957999) (lf 116559507521576) (lf 16711622825)) (node (lf 14362984647) (lf 14093884496544902529086) (lf 139651399532616) (lf 14362984647)))) (node (node (node (lf 188423) (lf 6241787981) (lf 141304224751809) (lf 136353669906516)) (node (lf 88520954929289) (lf 123709622493385) (lf 3457353) (lf 88520954929289)) (node (lf 3288719399) (lf 13134568226422339960868) (lf 3408255) (lf 3288719399)) (node (lf 8389140525) (lf 13577312604388730732592) (lf 13423247432) (lf 8389140525))) (node (node (lf 647185) (lf 1712209) (lf 3326211) (lf 16107044964)) (node (lf 8117288054694580748428) (lf 1810525) (lf 3408215) (lf 8117288054694580748428)) (node (lf 106114751783081) (lf 66528037642341) (lf 10201194520) (lf 106114751783081)) (node (lf 12819325087) (lf 7986798679) (lf 12483067962) (lf 12819325087))) (node (node (lf 1543675923) (lf 5704933395) (lf 3375385) (lf 1543675923)) (node (lf 53328528744465) (lf 139103053717661) (lf 3457381) (lf 53328528744465)) (node (lf 1556664) (lf 13355992209000642732074) (lf 116558702215196) (lf 1556664)) (node (lf 55530505183301) (lf 8523833435) (lf 14362001475) (lf 55530505183301))) (node (node (lf 47830836387863) (lf 1761367) (lf 3277117) (lf 47830836387863)) (node (lf 22542605918217) (lf 1585320401457348640) (lf 3457393) (lf 22542605918217)) (node (lf 101716973658265) (lf 62129856897071) (lf 136350717116456) (lf 101716973658265)) (node (lf 12101532526851584983048) (lf 141304358756543) (lf 15033172047) (lf 12101532526851584983048)))) (node (node (node (lf 22541666230281) (lf 15906480325) (lf 141303956250849) (lf 14362132566)) (node (lf 7969822186296669536392) (lf 119311307448473) (lf 3260747) (lf 7969822186296669536392)) (node (lf 1450033) (lf 13208400242012120989734) (lf 3539327) (lf 1450033)) (node (lf 35738356244527) (lf 8892402629997261095088) (lf 14362771542) (lf 35738356244527))) (node (node (lf 1302673) (lf 62128917192777) (lf 3547567) (lf 16107044966)) (node (lf 10805829783) (lf 53332555767837) (lf 3539287) (lf 10805829783)) (node (lf 106114751766673) (lf 66527500738601) (lf 10201382936) (lf 106114751766673)) (node (lf 1581121) (lf 991350) (lf 138550948364346) (lf 1581121))) (node (node (lf 46731190542357) (lf 1531274456545771588) (lf 3522841) (lf 46731190542357)) (node (lf 106113677910169) (lf 69825498701911) (lf 3408231) (lf 106113677910169)) (node (lf 1556630) (lf 62129722662989) (lf 131951865233436) (lf 1556630)) (node (lf 117111747322053) (lf 140754468831452) (lf 116561655005256) (lf 117111747322053))) (node (node (lf 14429708439) (lf 12618104419007622332438) (lf 3408193) (lf 14429708439)) (node (lf 10920940892388331913224) (lf 123710025212065) (lf 3252619) (lf 10920940892388331913224)) (node (lf 136902151184553) (lf 69826438291503) (lf 102266124582956) (lf 136902151184553)) (node (lf 8560226109437932765320) (lf 140203706269886) (lf 16107044943) (lf 8560226109437932765320)))) (node (node (node (lf 92919001391241) (lf 663631) (lf 9482770506746634698944) (lf 139652339056726)) (node (lf 120409073885339) (lf 136904298930329) (lf 3342673) (lf 120409073885339)) (node (lf 62125695672361) (lf 57731273498697) (lf 14362001415) (lf 62125695672361)) (node (lf 69823350956063) (lf 1007735) (lf 16107602032) (lf 69823350956063))) (node (node (lf 2214731785) (lf 101553901283135817486237712) (lf 3211535) (lf 136355548954736)) (node (lf 12819095703) (lf 139103053766813) (lf 3440993) (lf 12819095703)) (node (lf 132503030800529) (lf 66527500509225) (lf 139648178307096) (lf 132503030800529)) (node (lf 1153027620231119024) (lf 140754200363224) (lf 123158187999296) (lf 1153027620231119024))) (node (node (lf 117108525703317) (lf 121510599237829) (lf 3309861) (lf 117108525703317)) (node (lf 106113677893777) (lf 140202833862815) (lf 3391851) (lf 106113677893777)) (node (lf 16711622837) (lf 139104396091565) (lf 12080971816) (lf 16711622837)) (node (lf 56630687899719) (lf 16980476124) (lf 13422608456) (lf 56630687899719))) (node (node (lf 13745439023113) (lf 123709622509781) (lf 3522881) (lf 13745439023113)) (node (lf 1044936280432255112) (lf 9445746396616225063072) (lf 3375485) (lf 1044936280432255112)) (node (lf 1556667) (lf 62129856946225) (lf 123156845821996) (lf 1556667)) (node (lf 876621) (lf 141304359002305) (lf 16912449615) (lf 876621))))) (node (node (node (node (lf 2483101701) (lf 1794253) (lf 141304358772929) (lf 14227898452)) (node (lf 1261025489527668744) (lf 136903762043081) (lf 3375433) (lf 1261025489527668744)) (node (lf 129754184654988) (lf 13134568226422339960868) (lf 3506557) (lf 129754184654988)) (node (lf 4362559517) (lf 13577312605488510992432) (lf 12483723322) (lf 4362559517))) (node (node (lf 95118293082253) (lf 1695943) (lf 3252619) (lf 138553498501216)) (node (lf 6241361941) (lf 14967087323) (lf 3490133) (lf 6241361941)) (node (lf 97318524526761) (lf 66527500755017) (lf 94568200896536) (lf 97318524526761)) (node (lf 12953575583) (lf 8121147479) (lf 13893058618) (lf 12953575583))) (node (node (lf 11879456905) (lf 132506252353681) (lf 3195157) (lf 139654889193596)) (node (lf 35736342732825) (lf 139103322218653) (lf 3375461) (lf 35736342732825)) (node (lf 12349513876) (lf 136355549880520) (lf 10469531676) (lf 12349513876)) (node (lf 581699) (lf 1153058409375531192) (lf 138551351017536) (lf 581699))) (node (node (lf 1237015) (lf 120960776315028) (lf 3522857) (lf 1237015)) (node (lf 1315075283132653572) (lf 1843297) (lf 3375473) (lf 1315075283132653572)) (node (lf 16711622809) (lf 62129856929895) (lf 11275108392) (lf 16711622809)) (node (lf 1646665) (lf 14093884496544902398014) (lf 14227767375) (lf 1646665)))) (node (node (node (lf 581639) (lf 7315529805) (lf 141304224686305) (lf 139652204838996)) (node (lf 119307280507017) (lf 136904298930389) (lf 3539273) (lf 119307280507017)) (node (lf 7449485359) (lf 13208400242012188368966) (lf 3441023) (lf 7449485359)) (node (lf 8389140509) (lf 132507192107241) (lf 1474639) (lf 8389140509))) (node (node (lf 647199) (lf 53331750395977) (lf 3350935) (lf 16643981412)) (node (lf 990879889489084556) (lf 53332555817045) (lf 3424599) (lf 990879889489084556)) (node (lf 132503030849705) (lf 62129454227529) (lf 116558433779736) (lf 132503030849705)) (node (lf 17114325179) (lf 2039929) (lf 12483084346) (lf 17114325179))) (node (node (lf 1812127763) (lf 1744981) (lf 3408153) (lf 1812127763)) (node (lf 53330676293657) (lf 139103053652125) (lf 3506533) (lf 53330676293657)) (node (lf 12752191638) (lf 1941613) (lf 123155772080156) (lf 12752191638)) (node (lf 55531042054213) (lf 8523833403) (lf 819267) (lf 55531042054213))) (node (node (lf 10256777031044682629126) (lf 52232641372183) (lf 3326269) (lf 10256777031044682629126)) (node (lf 26940786647049) (lf 1585320401457250336) (lf 3482023) (lf 26940786647049)) (node (lf 136901614280873) (lf 69826572574767) (lf 138549740404776) (lf 136901614280873)) (node (lf 12101532530700077023240) (lf 140754603065566) (lf 819279) (lf 12101532530700077023240)))) (node (node (node (lf 40133852274697) (lf 13758931085) (lf 141303956250817) (lf 131955757547606)) (node (lf 7969822190145161560200) (lf 136903762026649) (lf 3342667) (lf 7969822190145161560200)) (node (lf 35737416622121) (lf 1908841) (lf 10469212167) (lf 35737416622121)) (node (lf 35738356244511) (lf 9445818464107209818288) (lf 15033860192) (lf 35738356244511))) (node (node (lf 1433759) (lf 53331750363153) (lf 3178761) (lf 16643981414)) (node (lf 12819112095) (lf 123709890978005) (lf 3318163) (lf 12819112095)) (node (lf 132504104607917) (lf 57731139051561) (lf 131951596797976) (lf 132504104607917)) (node (lf 4362592289) (lf 8121139304) (lf 109964048269376) (lf 4362592289))) (node (node (lf 46730922074117) (lf 1531274456545771540) (lf 3244315) (lf 46730922074117)) (node (lf 123705863954585) (lf 69825498701855) (lf 3424615) (lf 123705863954585)) (node (lf 12953526453) (lf 62129722662957) (lf 136349911810076) (lf 12953526453)) (node (lf 13691846853) (lf 17181941996) (lf 117661166649416) (lf 13691846853))) (node (node (lf 117658348617879) (lf 12618104422856248573974) (lf 3440961) (lf 117658348617879)) (node (lf 101166882300040) (lf 9445746397716005191888) (lf 3449251) (lf 101166882300040)) (node (lf 136902151184537) (lf 110620845065368920025317422) (lf 13892943916) (lf 136902151184537)) (node (lf 8560262142083443769480) (lf 141304359002361) (lf 16107823216) (lf 8560262142083443769480)))) (node (node (node (lf 110511187435657) (lf 647239) (lf 9482770504547611443392) (lf 15033204832)) (node (lf 119857371906203) (lf 136903761928345) (lf 3375445) (lf 119857371906203)) (node (lf 62126769446957) (lf 57731273498665) (lf 819207) (lf 62126769446957)) (node (lf 12953575611) (lf 974931) (lf 16644472952) (lf 12953575611))) (node (node (lf 3288473609) (lf 132506252353741) (lf 3244303) (lf 138554572243056)) (node (lf 14966579351) (lf 123709890928845) (lf 3473761) (lf 14966579351)) (node (lf 132504104607889) (lf 136905372803273) (lf 92369446043676) (lf 132504104607889)) (node (lf 1153027620231119008) (lf 140754200363192) (lf 12885721152) (lf 1153027620231119008))) (node (node (lf 117110136316053) (lf 121510599237781) (lf 3375401) (lf 117110136316053)) (node (lf 106113677861009) (lf 140202699612375) (lf 3211631) (lf 106113677861009)) (node (lf 12953526441) (lf 132507057627309) (lf 102265856147496) (lf 12953526441)) (node (lf 98530627489893313900199942) (lf 2089087) (lf 131954818023496) (lf 98530627489893313900199942))) (node (node (lf 18143619768329) (lf 119311441764553) (lf 3547567) (lf 18143619768329)) (node (lf 1342104577880981547) (lf 57731139018789) (lf 3391869) (lf 1342104577880981547)) (node (lf 12752216218) (lf 62129856913457) (lf 11543543852) (lf 12752216218)) (node (lf 745551) (lf 141304358969585) (lf 16913129596) (lf 745551))))) (node (node (node (node (lf 4630585349) (lf 14631420108) (lf 141304224751857) (lf 14227914836)) (node (lf 88520954929301) (lf 119311441666201) (lf 3408201) (lf 88520954929301)) (node (lf 129754184654988) (lf 1603338648727093284) (lf 3359103) (lf 129754184654988)) (node (lf 8389140539) (lf 13577312605488510795824) (lf 12886376512) (lf 8389140539))) (node (node (lf 112711552966797) (lf 1827023) (lf 3285391) (lf 139653010145376)) (node (lf 85837127537679366701088780) (lf 14832853147) (lf 3539285) (lf 85837127537679366701088780)) (node (lf 106114751783085) (lf 66527500754985) (lf 12080840728) (lf 106114751783085)) (node (lf 17114341567) (lf 8523800679) (lf 117660227125306) (lf 17114341567))) (node (node (lf 11879587985) (lf 5839167571) (lf 3211543) (lf 11879587985)) (node (lf 53328528777241) (lf 139103053717709) (lf 3391845) (lf 53328528777241)) (node (lf 1482900) (lf 136355549880488) (lf 10469629980) (lf 1482900)) (node (lf 1613893) (lf 8523849851) (lf 139650862661696) (lf 1613893))) (node (node (lf 17044108140563) (lf 118761551593620) (lf 3260715) (lf 17044108140563)) (node (lf 56628003282983) (lf 53332690051153) (lf 3408241) (lf 56628003282983)) (node (lf 106115288703145) (lf 69826572574827) (lf 11275124776) (lf 106115288703145)) (node (lf 44535120437257) (lf 14093884496544365527102) (lf 14228774996) (lf 44535120437257)))) (node (node (node (lf 1122313) (lf 5436448781) (lf 141304224686273) (lf 123159664394326)) (node (lf 6789122479188201341064) (lf 123709622493337) (lf 3162443) (lf 6789122479188201341064)) (node (lf 12819243183) (lf 13208400242012188368934) (lf 3473791) (lf 12819243183)) (node (lf 1423205655862673436) (lf 132507192074417) (lf 1695924) (lf 1423205655862673436))) (node (node (lf 647215) (lf 62128917192781) (lf 3449251) (lf 16912449636)) (node (lf 4228128799) (lf 53332555767885) (lf 3473751) (lf 4228128799)) (node (lf 132504104607919) (lf 62129454227497) (lf 123155503644696) (lf 132504104607919)) (node (lf 17114325167) (lf 8121139304) (lf 131953878499386) (lf 17114325167))) (node (node (lf 1220629) (lf 46734814781461) (lf 3424537) (lf 1220629)) (node (lf 53330676293649) (lf 1826911) (lf 3539301) (lf 53330676293649)) (node (lf 1507478) (lf 62129722712165) (lf 10469802012) (lf 1507478)) (node (lf 55530236715013) (lf 2072701) (lf 16643981379) (lf 55530236715013))) (node (node (lf 10671562903) (lf 12618104422856248672326) (lf 3350935) (lf 10671562903)) (node (lf 10920940888539839889416) (lf 1585320401323032608) (lf 3506545) (lf 10920940888539839889416)) (node (lf 136901614280857) (lf 69826438324327) (lf 139649252048936) (lf 136901614280857)) (node (lf 12101532530700077006856) (lf 140754603065534) (lf 1695844) (lf 12101532530700077006856)))) (node (node (node (lf 40134926082057) (lf 15906611405) (lf 141303956119745) (lf 136353804124246)) (node (lf 10404369013426501148690) (lf 136904298930377) (lf 3178833) (lf 10404369013426501148690)) (node (lf 62126769446959) (lf 62129454243941) (lf 1474567) (lf 62126769446959)) (node (lf 69823350956091) (lf 9445818464106941382832) (lf 1474660) (lf 69823350956091))) (node (node (lf 113261375897744) (lf 62128917192721) (lf 3326217) (lf 16912449638)) (node (lf 10671579287) (lf 139103322218715) (lf 3375457) (lf 10671579287)) (node (lf 132503030833297) (lf 66528037642281) (lf 136349643374616) (lf 132503030833297)) (node (lf 1441187619047604256) (lf 991336) (lf 12885549120) (lf 1441187619047604256))) (node (node (lf 10182981046450943836164) (lf 1531270608053633044) (lf 3277083) (lf 10182981046450943836164)) (node (lf 88521223381137) (lf 140202833862875) (lf 3457383) (lf 88521223381137)) (node (lf 12416622761) (lf 68726792429613) (lf 139648446742556) (lf 12416622761)) (node (lf 14228750533) (lf 17181941980) (lf 123158724870216) (lf 14228750533))) (node (node (lf 1253401) (lf 122060287959238) (lf 3473729) (lf 1253401)) (node (lf 127555698294953) (lf 8302034753247350751392) (lf 3187075) (lf 127555698294953)) (node (lf 136901614182553) (lf 131957436039342) (lf 116559775957036) (lf 136901614182553)) (node (lf 647245) (lf 141304359002353) (lf 16643981391) (lf 647245)))) (node (node (node (lf 110512261177481) (lf 778319) (lf 3187075) (lf 15033221216)) (node (lf 119859250970779) (lf 9150593986187843240136) (lf 3391829) (lf 119859250970779)) (node (lf 35737416572945) (lf 66528037642343) (lf 16643981319) (lf 35737416572945)) (node (lf 106115691405487) (lf 1007699) (lf 16912908412) (lf 106115691405487))) (node (node (lf 5435957257) (lf 132506252353737) (lf 3260687) (lf 139654083887216)) (node (lf 14966841503) (lf 139103322218709) (lf 3490145) (lf 14966841503)) (node (lf 12349513876) (lf 136905372803241) (lf 94568469331996) (lf 12349513876)) (node (lf 9445602264933327044768) (lf 140754200232120) (lf 12885737536) (lf 9445602264933327044768))) (node (node (lf 117110136348821) (lf 121510330671253) (lf 3408169) (lf 117110136348821)) (node (lf 123705863905425) (lf 9371954918371161129118) (lf 3285391) (lf 123705863905425)) (node (lf 16711688377) (lf 139104127393965) (lf 105564391079976) (lf 16711688377)) (node (lf 98531217821735768159698950) (lf 69826438225983) (lf 136352864600136) (lf 98531217821735768159698950))) (node (node (lf 1261025489527685140) (lf 136903762043093) (lf 3162439) (lf 1261025489527685140)) (node (lf 3288703013) (lf 59930162274341) (lf 3416479) (lf 3288703013)) (node (lf 1532058) (lf 62129856716849) (lf 11543560236) (lf 1532058)) (node (lf 876623) (lf 141304358969569) (lf 17046683727) (lf 876623))))) (node (node (node (node (lf 73735) (lf 5436448837) (lf 141304224751841) (lf 131955623329876)) (node (lf 119307280507029) (lf 136903762043033) (lf 3424585) (lf 119307280507029)) (node (lf 15839109260) (lf 1603340847750348836) (lf 3383707) (lf 15839109260)) (node (lf 4362444829) (lf 13577312605488242360368) (lf 1474627) (lf 4362444829))) (node (node (lf 112161730035853) (lf 1958095) (lf 3293443) (lf 835684)) (node (lf 121506572181645) (lf 122060556427418) (lf 3359063) (lf 121506572181645)) (node (lf 132503030849709) (lf 57731273269289) (lf 102264782405656) (lf 132503030849709)) (node (lf 12819325103) (lf 8523800663) (lf 123157785346106) (lf 12819325103))) (node (node (lf 7674638256168252833928) (lf 6107603027) (lf 3227927) (lf 7674638256168252833928)) (node (lf 53330676293661) (lf 121510330736797) (lf 3424613) (lf 53330676293661)) (node (lf 12752191638) (lf 131957033337000) (lf 13892812828) (lf 12752191638)) (node (lf 46734412161093) (lf 8523833451) (lf 14227767363) (lf 46734412161093))) (node (node (lf 47830433718291) (lf 120960574849172) (lf 3195197) (lf 47830433718291)) (node (lf 1384489) (lf 1585320401457348688) (lf 3441009) (lf 1384489)) (node (lf 136902151184565) (lf 69826572574823) (lf 131952670539816) (lf 136902151184565)) (node (lf 12101532530700077023300) (lf 14093884494345342271550) (lf 14362001487) (lf 12101532530700077023300)))) (node (node (node (lf 22541666164741) (lf 14832738501) (lf 141304224555201) (lf 14362116182)) (node (lf 7969822190145161576596) (lf 136903762026697) (lf 3195211) (lf 7969822190145161576596)) (node (lf 16040583343) (lf 13208400238713586106406) (lf 3506559) (lf 16040583343)) (node (lf 1564735) (lf 141303419314353) (lf 14228553812) (lf 1564735))) (node (node (lf 9961593105864873607174) (lf 53331750395921) (lf 3514795) (lf 17046683748)) (node (lf 4228112407) (lf 68725987057749) (lf 3490135) (lf 4228112407)) (node (lf 97318390276241) (lf 66527500738633) (lf 10201366552) (lf 97318390276241)) (node (lf 17114325151) (lf 8121139304) (lf 136351925076026) (lf 17114325151))) (node (node (lf 46730922074131) (lf 51132995510293) (lf 3473689) (lf 46730922074131)) (node (lf 106113677910173) (lf 69825498701915) (lf 3359079) (lf 106113677910173)) (node (lf 12752191638) (lf 68727060930661) (lf 10469818396) (lf 12752191638)) (node (lf 55531042086981) (lf 1711436586065690716) (lf 13422420040) (lf 55531042086981))) (node (node (lf 14429659287) (lf 12618104422856248672278) (lf 3375425) (lf 14429659287)) (node (lf 10920940892388331929608) (lf 123710025212121) (lf 3539313) (lf 10920940892388331929608)) (node (lf 106115288604825) (lf 69826438324271) (lf 12081004588) (lf 106115288604825)) (node (lf 7969930299079227113608) (lf 140754602934462) (lf 1695846) (lf 7969930299079227113608)))) (node (node (node (lf 79791760605864921497911300) (lf 14832738445) (lf 141303419248833) (lf 138552827412566)) (node (lf 102815008792731) (lf 123709622395033) (lf 3211601) (lf 102815008792731)) (node (lf 35737416605737) (lf 66527500755045) (lf 14227767303) (lf 35737416605737)) (node (lf 69823350956079) (lf 9445818463007429755056) (lf 1474662) (lf 69823350956079))) (node (node (lf 1187857) (lf 101553310987325458780586000) (lf 3162383) (lf 17046683750)) (node (lf 12819095707) (lf 139103053766869) (lf 3408225) (lf 12819095707)) (node (lf 106114751733905) (lf 62129453998121) (lf 138548666662936) (lf 106114751733905)) (node (lf 141300197744817) (lf 141303956185305) (lf 117660629778496) (lf 141300197744817))) (node (node (lf 99516339658901) (lf 1531274456545656852) (lf 3522845) (lf 99516339658901)) (node (lf 123705863938201) (lf 140202833862871) (lf 3506535) (lf 123705863938201)) (node (lf 12416622745) (lf 139104396091597) (lf 94569274638376) (lf 12416622745)) (node (lf 1630279) (lf 140754468831452) (lf 13422592072) (lf 1630279))) (node (node (lf 18143619768341) (lf 118761685827734) (lf 3506497) (lf 18143619768341)) (node (lf 127555698237576) (lf 9445746397715736690848) (lf 3219847) (lf 127555698237576)) (node (lf 1531963) (lf 1974385) (lf 117659287601196) (lf 1531963)) (node (lf 630851) (lf 141304359002337) (lf 16644694136) (lf 630851)))) (node (node (node (lf 110512261243017) (lf 909391) (lf 3195139) (lf 131956428636256)) (node (lf 1286173) (lf 8265118743802991411352) (lf 3424597) (lf 1286173)) (node (lf 62126769446953) (lf 62129454243913) (lf 85772107743256) (lf 62126769446953)) (node (lf 106115691405471) (lf 8523817079) (lf 17047126142) (lf 106115691405471))) (node (node (lf 5436219409) (lf 123709085524113) (lf 3293455) (lf 138555109113976)) (node (lf 1318945) (lf 123709890928797) (lf 3514795) (lf 1318945)) (node (lf 1507509) (lf 132506789159081) (lf 12080873500) (lf 1507509)) (node (lf 1153027619828400288) (lf 136904768684216) (lf 131954281152576) (lf 1153027619828400288))) (node (node (lf 98966516727957) (lf 120960776315076) (lf 3424553) (lf 98966516727957)) (node (lf 55528357437477) (lf 9371954918370892693662) (lf 3309935) (lf 55528357437477)) (node (lf 12416524441) (lf 131957301805228) (lf 11274936360) (lf 12416524441)) (node (lf 13826064583) (lf 14093884496544902529118) (lf 138551887888456) (lf 13826064583))) (node (node (lf 1261021641035644936) (lf 119311441764505) (lf 3227975) (lf 1261021641035644936)) (node (lf 11812577420) (lf 1603340847951945796) (lf 3441021) (lf 11812577420)) (node (lf 12752216218) (lf 62129454063665) (lf 131952938975276) (lf 12752216218)) (node (lf 876611) (lf 141304358969537) (lf 117661971955796) (lf 876611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191619483170c61 0x1914313831d0c51 0xae416582048c8b 0x19260e582508c8f) (w 0x1272325c04d0289 0x10c423c464d89fa 0x4211842088f3 0x107c27b84388843)) (q (w 0x11ca211c001005e 0xcf41dd464f89e6 0x194e28384ce8ca3 0x5ac1dd46558986) (w 0x19660ac83ba8caf 0x50a32dc01901e5 0xa4c1de465d80b6 0x13ea330c1630cbf))) (q (q (w 0x10bc25144fb89fa 0x128e0268140885f 0x10ae017842b0881 0x1740a244418902) (w 0x198e04b817a8903 0x5c21b84f50865 0x141c2374665805e 0x19a61a583d28ccf)) (q (w 0x142c335c4f30955 0xf62337c26f0cdb 0x63c0a446718592 0x19d6031814c8ce7) (w 0xba233bc5070a09 0x134a33cc2b1018e 0x199c28244d389e6 0x199e33b84e28a0b)))) (q (q (q (w 0x139233dc38307be 0x13f425b467d89f6 0x1a0614983be8cff 0x12fc25e468382da) (w 0xf52342c477097b 0xafc13146878592 0x53405c80728d13 0x5640a1468b8292)) (q (w 0x10e427b848e8d1b 0xd8c347c02f0402 0x1a4e28384e28d23 0x12d234ac27d0779) (w 0x5641de46978cee 0xa6c14286148d33 0x1674204859a850b 0x1374232469b8b0a))) (q (q (w 0x131e27984c688cb 0xeba34ec31d075d 0xa6c1e1469f862e 0x127633f849c8787) (w 0xca41d7467f85da 0x1a8e12282548d43 0xefa216c42d0971 0xd641e946a58536)) (q (w 0x1aa61a083be8d4f 0x1394262c4fd0989 0x1ab61c483090d57 0x115a357c1290069) (w 0x6840a344578862 0x4340598034828f 0x132427584a08167 0x67e0cf80348d63))))) (q (q (q (q (w 0xef2359c1a507d9 0x57c0a646b58812 0x1ae614783be8d6f 0x4fa280c4eb0a01) (w 0x5a432e416582ca 0x1aee1ac83d082d3 0xefa35ec161077d 0x83c1e846bf82d6)) (q (w 0xaa41e8420f8422 0x1a4c26746c18696 0x1b0e20483ba8d27 0x3ca35fc3410d7d) (w 0x5ac09f46c5821a 0x1b2619d83b88d8f 0xf8a091c1230069 0x6740cf46cb85a2))) (q (q (w 0x67e18983ac833b 0x5f2366c3f307a9 0x1b4610286cf8132 0x4fa369c1a702f1) (w 0x123c10046d582aa 0x1b6635583888daf 0x1492030c0610289 0xd9c1c046db8daa)) (q (w 0x25c0d4817a8dbb 0x1b7e02b8144812f 0xf9224fc4f3093d 0x9ba1f2c3e70732) (w 0xe40da43e7848a 0x8d41c440398076 0xb441f2403b8242 0x123410046e186ce)))) (q (q (q (w 0xe7c1d7441d883a 0x1b8e1ab8204891b 0x4b609d812d0069 0x4ee1d783a10a9d) (w 0x4ec2a783170a99 0x1b9609580348277 0x26a373c39f0761 0x141c25342a5854a)) (q (w 0x1ba6037814c894f 0x1bae19b823103d5 0x272376c64f0899 0x1094248409d816a) (w 0xe8431b44258402 0x22604480f28923 0xef2377c3230765 0x20a378c1630532))) (q (q (w 0x1bd606286f3802a 0x5cc37bc2870779 0x1bee0e582568df3 0x1bea351c1cb0d45) (w 0x32c03e46fd8562 0x72c19583088dff 0x1c0603782768613 0x118623084eb089d)) (q (w 0x121a381c23105d9 0x32c0f681b50c9e 0x193c22f47058462 0x1892327c0f1036a) (w 0x1a141764707880e 0x1bd602886f48e13 0x41a22fc4f308bd 0x764185470b804a)))))) (q (q (q (q (q (w 0x10e621c802e8e1b 0x1132218c43108a1 0x1404264444d89e6 0xc2c1b0839288a3) (w 0x114622882fe8727 0x132609881250069 0xef2280c1d9061d 0x1c4620a870f8502)) (q (w 0x94a389c1cb05fd 0xabc1294715873a 0x95435882fe8e2f 0xf6238cc2450396) (w 0xcec20c471b8696 0x124c100471d877a 0x116e329845a8927 0x51a09ec16b0279))) (q (q (w 0xd5c1e8414782b6 0x10b621684aa8e3f 0x79c13684a70905 0x1c861d186a08957) (w 0x522391c3a30759 0xcd41d74725834a 0x1ca611883888e4f 0x9c20a7c06d029d)) (q (w 0x8841ca472b848a 0x640234221844e 0x1cb61d085bc872b 0x6be0d681af0069) (w 0xd2357c1370d5d 0x12420d0c1a30342 0x8541024491873e 0xc5c2dd472f872e)))) (q (q (q (w 0x93612683048e63 0xe1a21ec4dd0879 0x67433144dd86c2 0x4960988125006a) (w 0xeca098c24d04a1 0x6ac0bc419d865e 0x8e01180fe849b 0xc2a331c3a10d39)) (q (w 0x522267c507099e 0xc742b2450782be 0x1cce15183ee8d3b 0xd20a5c0710295) (w 0x4dc09481bb019e 0x1cd61668274826f 0x85e1ca8217004d 0xdcc24784f709b5))) (q (q (w 0x49c01a42018402 0x8c01a4127826a 0x522011c1a70352 0x1140594135834e) (w 0x2ce20f8000808b 0xc321cac43d005d 0x89416f441f86ce 0xb8611282e085bf)) (q (w 0xdd2112c22505b9 0x240354227844e 0x8de10c823680d7 0x7720edc00b03b5) (w 0x1c00b41dd8016 0xb7610f8372802f 0x1a7a11cc2190471 0xe8c1d843738742))))) (q (q (q (q (w 0x10f6003866486eb 0x1cba100c21f0401 0x10a400042218442 0x621380008853) (w 0xba213c43b005d 0x10fc0174437886e 0xd2626c8348805f 0x135221dc4eb0911)) (q (w 0x13ac274443f89d6 0x123e25f84ae8913 0x121a1a4c4fd0691 0x11ec231448789e6) (w 0x11ee27a847c88c7 0x110a21bc4f5086d 0x13dc233444389ee 0x2ce27b80b288cf))) (q (q (w 0x11fa23ec4f70dad 0x13c4223447f89e2 0x62598000888f 0x10d2017c4b3005d) (w 0x11b4235443588da 0x10a6236842888d7 0x7720edc1c303b5 0x86c0ed41c38386)) (q (w 0x70e10d81c283b7 0x7820eec22303bd 0x84413341df8446 0x6ac0bf41e1842a) (w 0x48e097812282ff 0x15c2111c0df01e1 0x1502133c183030e 0x99e133853d0302)))) (q (q (q (w 0x70e10d84410385 0xfba236c0df0601 0x5437544af859a 0x12fe116868e8967) (w 0x1c1226ac13f0b25 0x136600a811f066e 0xc2226dc2830771 0xfcc2e2430986a6)) (q (w 0x1b8c2bf44e98812 0xcdc07844eb8ae6 0x32404144f1802a 0xb4c34740c98022) (w 0x121c28544f3859e 0x13de0e5830489eb 0x121c27344fd8666 0xe941b383e08a7b))) (q (q (w 0x15c61d386ca8a83 0x14942b9c159027d 0xaac15684928ccb 0xd4c11886ac8d97) (w 0x19b413641198232 0x56426a46ad87be 0x6d406584d58b26 0xf8428286d7880e)) (q (w 0xe941b383cb032a 0x47c1f9859f0b2e 0x1bae1e585408a0b 0x1874251c4a30dfd) (w 0x1bac25186248e0b 0x11340a680630e0a 0x1b5c23784730cee 0x56408f83f3080e))))))) (q (q (q (q (q (q (w 0x14140ac86730a0a 0x14160ac83be8947 0x199236bc3cb0ae1 0xac412944a38946) (w 0x89413a470580a2 0x1aac1c1407180e2 0x128c2b9869a8e5f 0x1cde2b985828947)) (q (w 0x15cc2cc44a38946 0x152a251c4050946 0x1fa39cc0cb0186 0x50c0a6804d00c6) (w 0x1cee2c6820480ff 0x1cf61e581950ae1 0xf5203fc43100fd 0x193437d44a38946))) (q (q (w 0x1314242473f8896 0x1d0e0f483050e83 0x144158873f0de9 0x117426283048e7f) (w 0x11bc33b83e48e8b 0x1c603882768e8f 0x108e03480670845 0x13223a4c15d0775)) (q (w 0x5740df81bb0346 0x10ac03284288e97 0x63c0da40658926 0xb6c31083f10196) (w 0x7c432081df07ee 0x34114836106ce 0x3c41c483830bba 0x11e423184e509e2)))) (q (q (q (w 0x47c18084cd098a 0xe0a1f8c633065a 0xd9c37584cd8cce 0x73c348474d832a) (w 0x122417f83830076 0x1bfc225844f098a 0x64c0c8815100c6 0xd8c0324191831e)) (q (w 0x3241c181cf06d2 0x113424482ff0dfe 0x11c42398475098a 0x18840658191036a) (w 0x3843a6864107ee 0x13415081d507e2 0xd2c1ae8145040a 0x17d428e85cd07b2))) (q (q (w 0x182408f85350bee 0x16bc3158633065a 0x1852032c377068a 0x6042c04191874e) (w 0x1962d780650327 0x18ca150c35907b1 0xa840c943458636 0x1962d780650c72)) (q (w 0x64e19083670cf5 0x17041b1c153027d 0x94a032c3d500ca 0xc021b4c2470556) (w 0xdf41f243f1869a 0xe941ef437d85d6 0x1942cd467b86ce 0x131427e40658946))))) (q (q (q (q (w 0x13f62b9859c8947 0x7640f4807f0915 0x1a4627e863e80ff 0x654375406580ca) (w 0x1d362b985588dff 0x196032874f8ad2 0x2ce02780530165 0x1d4610f821d07bd)) (q (w 0x17a62f4840b0be1 0xb9a3a9c3350769 0xbaa3aac22d055a 0x18a23abc219043a) (w 0xcc419a862f07ea 0x81c12b4759876a 0x87c1c3475b8412 0x1b9c3ac475d8432))) (q (q (w 0x1c040475980ca 0xaac17440078012 0x1d8616683ea8ebf 0x1d8e19283310c4d) (w 0x17b631485ed0dc5 0xd641ae85f30409 0x1d663ac83d48be7 0xf8a2f2c5e50409)) (q (w 0x17ec1024765859a 0x92402782548bf7 0xd3417e84930852 0x54c392424986a2) (w 0xd461da806482a7 0x1d641a883310c59 0x384078435180ca 0x129c138400f801e)))) (q (q (q (w 0x158c18b85648eb3 0x1960328351076a 0x17ac2e5851b0d1d 0x86410f83808a37) (w 0x86410e82e68ecf 0x1dae00a81ea8ed3 0x16121b7c36f07c1 0xe842cb476d830a)) (q (w 0x3ee07d83488edf 0xd2628985430d1d 0xba2289c7630769 0xb4438b826f00ee) (w 0x167c1578245074e 0x140c253849f097a 0xabc1e784f909fe 0x14406186f280ef))) (q (q (w 0x8f414a82f884df 0xa041dc449f8822 0x11b61aa846c8a07 0x150e1d382d107bd) (w 0xe0238bc13f0b05 0x1d8e1ef86678cce 0x76a3b8c1d304bd 0x5741de44418882)) (q (w 0xc2c07284408ee7 0x584387430d861a 0xee419d81dc8883 0x4e437247758822) (w 0x9d613e82748dcb 0x16862d085730ed9 0x1c5a3bbc48908e9 0x6142c14717830a)))))) (q (q (q (q (q (w 0x1dee10781d28ef3 0x12ea278c11f09e1 0xfcc1de44bb8876 0x3c423080808efb) (w 0xf52230c333002a 0x135a3bfc2bd080e 0x5543454781891e 0x140e20385028f07)) (q (w 0xe1c0da83dd05d5 0x113424484730972 0x8c419b8083089e 0xf76065811f002a) (w 0xf52227c7770705 0x1ac41284785857a 0xde418046b185fe 0x9b41ce854286f3))) (q (q (w 0x135c269848f0a16 0x10243b944d38616 0x7a4074830e8a87 0x131421d843f060a) (w 0xf52182c4a9095a 0x1a4c185430f8552 0x1e2606581b48f0f 0xe0a129c64d04a5)) (q (w 0x1a140da478b86a6 0xb340c782eb0d0b 0x1c4a3c6c3eb07da 0xc64182478f8cd2) (w 0x1e4619d84da860b 0x98a25fc235097d 0x119c0c64793856e 0xf2434744678872)))) (q (q (q (w 0x1e5e25d81e68f2b 0x1e660cb81150369 0xc2c3cdc6530905 0x914136479d83ce) (w 0x1e561e387948f3f 0xe1224ec49d04a1 0x6d23d0c1b50eee 0x19dc23c83e506f6)) (q (w 0xf921bdc4b50982 0x5340c780630cde 0x8c4175466f8292 0x1dee3bd825e8f47) (w 0x13240dc47a5857a 0x1e9e1ff83bc8993 0x1c5e3bc81590e2d 0x1a923d4c1c505fd))) (q (q (w 0xfa40a446a582da 0xe9c1b3870c8f57 0x1c060ee87008e1b 0xc2a20fc315083d) (w 0xc541d287ad86ce 0x10b6216826c8f5f 0x12da3d8c2830d51 0x13c035425384a6)) (q (w 0x1a323d9c0830102 0xc7c36e47b5809a 0xd9434746dd8462 0xd0435c436b86d6) (w 0x65c0cc868e8f6f 0x33c0d084c88333 0xe3435940cf81b2 0xe3614786c881b3))))) (q (q (q (q (w 0x1282264c1610ca1 0x10b417344a1887e 0x1ee61ff865e885b 0x942255c1cb0955) (w 0x1eee26882518c9a 0x1d0617f874103cd 0x13362a083670999 0xba2344c05d0d11)) (q (w 0x88234bc3e30d2e 0x10c24f82f70546 0x8f40f980210082 0x1e9a010c2950822) (w 0xc54266404182ce 0x8861a081dc83e7 0xe8424fc325075d 0x1ef619485a88f4f))) (q (q (w 0x16bc2d483170b55 0x11ec24a47bf8e6e 0x168e2d1864688f7 0xf623e0c3a10b55) (w 0xeca3e1c2cb06ae 0x1f0639b85af0f82 0x24604980b10121 0x28605080a305d9)) (q (w 0xf3a051c0870299 0x1d9415340b18e2a 0x17dc3714765873a 0x9e415e87708dc7) (w 0xe9c16884d28f8b 0x127417344d383b2 0x151e2a38204893b 0x10e07a804301ed)))) (q (q (q (w 0x1ca3e3c6730a81 0x32c37947c9816a 0x94e12982e88f97 0xeea180c3150601) (w 0xd9c33747cd87e6 0x19be12283a905a2 0x7ca3e7c1ab0291 0x94a0f9c3c5069e)) (q (w 0xf82129c0c70562 0x65e1d2819706e2 0xf3a1b8c4050991 0x19cc0f9467d8cfa) (w 0x66e0cd81488ce7 0x9c2349c6930705 0x6b40a447818f02 0x5fe3e4817e835b))) (q (q (w 0x1d823c3c7870701 0x194c185827306c2 0x123c2654761894e 0xf7e1e283de8fa3) (w 0x5223e9c4130991 0x140205cc14d0172 0xe9429845018632 0x1bf23ebc5390fab)) (q (w 0xac433f86fd80a2 0xd9c26940c5818a 0x4dc0dc44d3863e 0x80c1518770826f) (w 0x9f40ee827500e2 0x19fe03a868a80e3 0x1ea23ecc3670b2d 0xa941ec47a98696)))))))) (q (q (q (q (q (q (q (w 0x1f7623981b48fb7 0x1f7e2eb84d30c1d 0x1f862c484d30b21 0x79a376c6ed00f9) (w 0xf023f1c231063e 0x94424247e5867a 0x1286250825484a3 0x16ba3f3c4050d4d)) (q (w 0x17dc10245af8e6e 0x1ee60b987b88fd3 0x70a275c5f309d5 0x61427e400b8016) (w 0x168638b85a08387 0x822f9c3190e25 0xc5438640218676 0xd4607383508e1b))) (q (q (w 0x13ca1a4c5450691 0xe9c35644f3843a 0x64e1d281928d5b 0x12fa004c0090845) (w 0x87c1b544238432 0x12fe1cd876486d7 0x36208cc3370231 0x37c08c40d9871e)) (q (w 0xe3e15b83d08233 0x17ea153c099054d 0xccc11145fb86b6 0x1ae619d86b88447) (w 0x2c632684fb0161 0x1cba08cc1cb0231 0x8541ea471386ce 0x1c5e1f9821587a6)))) (q (q (q (w 0x1cbe0e882c704bd 0x1d9631483330bb5 0x1d9419683370bad 0x74c108870a866f) (w 0xb1e16382048baf 0x175e36785d704be 0x158c2b383150ac9 0xc6c19686308e17)) (q (w 0x189c19086288ecb 0x165a385c70b0eca 0x8122a0c5990a82 0x1d9636785d70e5e) (w 0xf643f5c35d0409 0x16f23f6c6cf0592 0x16fc2d985c509a6 0x9410245b38b72))) (q (q (w 0x32c29240258d9e 0x1b3c16380aa8b7f 0xb1e2df81b48157 0x15c22dfc27d0ec9) (w 0x1f2c29c45c5878a 0x16423b2c5e10ada 0x1f2c29b47ef8b8a 0x1d943f7856b0bbe)) (q (w 0x11bc2398677089a 0x812163c593058e 0x16cc163804d03c2 0x1204367824d0b22) (w 0x4440c785bf0fda 0x43401a812f024a 0x11405580b7024e 0x18ea011c023004a))))) (q (q (q (q (w 0x41a022c63d0b8a 0x8e0bc80250046 0x2ae2cc811f0ab1 0x8e01182930bad) (w 0x8e011828b0bad 0x1a82086c12301fd 0x1fac3168643073e 0x9343678025020e)) (q (w 0x7860128106824b 0x7843f585fb0c75 0x1ba2092c6cf024a 0x75c39a42c782c6) (w 0x194c33b87af0cf6 0x16ce0c7817883af 0x78409287eb0d21 0x5740cd41258d9e))) (q (q (w 0x7861d385908337 0x165c2ca81f30b3d 0x16fe2cc80ff0222 0x18cc2e2c491075d) (w 0x1902266c3c5099a 0xeba266c4cd0b8a 0x18c431e8639074a 0x15cc088834b099a)) (q (w 0x1c2c2df80ff020e 0x25c086824d024a 0xd6c08240ff804a 0x16cc07f4105824e) (w 0x943688097020a 0x3fe3898300804b 0x4162b6848d0ad1 0x186a083c2310701)))) (q (q (q (w 0x164a086c6270fbe 0x8c436c41258fc2 0xae415341278656 0x4e00981ec86b7) (w 0x163207ac16101e9 0x104c3a4448d8ae6 0x16361d083b0899b 0x123624685f70bde)) (q (w 0x9b22dfc157027d 0x91416881d9060a 0x1ddc1c345c58396 0x17be0bc85ae8baf) (w 0xeac2fbc18f032a 0x91416882528bf7 0x1a860ec826c8c77 0x6000845901c5))) (q (q (w 0x17ca071c6770f8d 0x11661a7870d0caa 0x10f232ac0030879 0x175c0da46cf800a) (w 0x1b46203870e8baf 0xe062f986ab0701 0x18fc2c082a10c71 0xadc16285468543)) (q (w 0x82417546ab8592 0xb2431f420985d2 0x18ca36cc6090aa6 0x185a387c3a5073e) (w 0x1c4e31f86230502 0x18ca227c361089d 0xb143f44735874a 0xad42a34765856e)))))) (q (q (q (q (q (w 0x9624680248eef 0x4b201ac48d0069 0x12340d7412d891a 0x68624681a0835f) (w 0x48a102c48d0409 0x12343724123891a 0x1d2e246874a8dcb 0x4da067c48d019d)) (q (w 0x12340114137891a 0x1abe24686ae8047 0x18da246c48d0c8d 0x16ba323c6190752) (w 0xadc3bd47af804a 0xfcc1fe86228ef7 0x1f1c38386428f8f 0x7743d582748e0f))) (q (q (w 0x2bc04041dd8f6e 0x179615c85e4815f 0x1d2a1c5c38b0d65 0xfdc3c240cf819e) (w 0xfe61fc83d48d67 0xf52397c27b0e5d 0x6ac0a8474b8572 0x1eae1fa83d48f0b)) (q (w 0x1f1e15c82cb0fd1 0xf623efc3130769 0x18423f4c35d0596 0x191e32383a5074e) (w 0x1bc13b82210d79 0x19261cd864880df 0x6e00d80d50125 0x81206ac1af0a0d)))) (q (q (q (w 0x6bc0a547eb8572 0x1ebc2c0414b806a 0x34401a47af8aa6 0x9342d540d181b6) (w 0x1fb60af86e881b7 0x19020f0c1e10b3d 0x1d9415041918322 0x1fbe20283ba8543)) (q (w 0xf9a3f8c3650d95 0x19b616886d70cda 0xba236bc7790b39 0x4c437d40c18182) (w 0x4c60e584c50c9a 0x1bee2c181810add 0x1fce2ce81890add 0xf541ec83590835))) (q (q (w 0x16740c5853e8feb 0x824155847c8fef 0xcc41d6420985d2 0x15bc0c3853e8ff3) (w 0x14fc0c185828ff7 0xd5e1ab873a8ffb 0x1ffe30a82930bfd 0x1654182c1cb0609)) (q (w 0x9140ec826d0b1e 0x16442c4858f05a2 0xa1c14d82931003 0x166c2cf85970ab2) (w 0x8543f548038762 0x200c2c947eb87aa 0x1fb414e48038b7e 0xdb427948058496))))) (q (q (q (q (w 0x200a0cbc3e1032e 0x1adc401436d900a 0x201637280f889e7 0x662403c01f067e) (w 0x19ec3aa83c70792 0xdc40386390dc2 0xb4428e85cd0bea 0x19ee36980348333)) (q (w 0x142c39e85af0332 0xf9c253866b096a 0xec4319828505a2 0xdb4279806300da) (w 0x163a0ccc80302be 0x1bbc2c442858522 0x6660cc82850b2e 0x166a084c1090621))) (q (q (w 0x1cc41d641998332 0x6660cc85bd0b82 0x50a142c65d0539 0x57c043c4f3010e) (w 0x3da0a1c1991006 0x50c2c94199833e 0x21e401815f010e 0x18a2092c1250c25)) (q (w 0x60c29f410d821a 0x67e3f085988287 0xd2c1a783d30c2d 0x184c11883670702) (w 0xc4c1db833d0c1e 0x1b9409242918ba6 0x57c3ff829101f2 0x1b414d82870756)))) (q (q (q (w 0x1e3c2ed41258116 0xedc19e810d008a 0x1b942cc40458626 0x63c370804501f2) (w 0x1314045829b050e 0xf9c335850b0952 0x1b40af806305a2 0x2012022c15f0292)) (q (w 0x17442698607067a 0x200c0af8125008a 0x1b404382930536 0x1162cb84f30116) (w 0x4960af80a30d19 0x112051c15f0145 0x1160438803024a 0xcf430d870d0c3d))) (q (q (w 0x187c18f87ac824b 0x10fc09280f90dca 0x1b4045872b095a 0xa4c300815f00c6) (w 0x183414d85d503b2 0x12843864125850e 0x532148c2450396 0x21c022861d024a)) (q (w 0x3ca022c80302be 0x7c0cc40878246 0x57c320859f050a 0x49602288030fda) (w 0x1f8a0ccc79b03d1 0xcf4317863d0396 0x1cac256843b01ee 0x57c35b80630116))))))) (q (q (q (q (q (q (w 0x17840ec82930c16 0xcf43f7408b8536 0x1864045812481ef 0x11431286370fda) (w 0xd9c26740459006 0x496167875e8117 0x1522142c3b10b35 0x1e9c2ac429d8d56)) (q (w 0x14fa1b6c1570623 0xede3f98381804a 0x166a21dc59d0316 0x16021b6c36d02ae) (w 0x50418844a1804a 0x5061b681410b36 0x12a62d781850c7d 0x166c36f82530aa5))) (q (q (w 0x185430482d1048a 0x1341b686e90dce 0xc6c23642538282 0x50402d831086db) (w 0x50402d859b04a6 0x127c2e0414184a6 0x164a0a0c1410aba 0x5060a082538b7e)) (q (w 0x18ca188c43b0dad 0x16420a0c1410dce 0x10142c785990cde 0xb1c2cb8163077a) (w 0x165a236c141008a 0x1c740a082c71002 0x1140a0846d02c6 0x1140a08163077e)))) (q (q (q (w 0x6c33d446d8ab2 0x5f200dc059012e 0xe0c1a583d9054a 0x6a4370850d0912) (w 0x16441898179031e 0x1a042cc83670156 0x10142cb819f0036 0x50a00dc1630cc2)) (q (w 0xf2c0c9834b0ce2 0x1664168801b0e6e 0x10142cb85910156 0x50423682c70cc2) (w 0x1b5a00dc559008a 0x15bc0c5853f0046 0x106435c859d0312 0x58c23686610036))) (q (q (w 0x5042b985850282 0x8e0b1865c8037 0x5042b9801b0b25 0x5060cf85968037) (w 0x64e13981d90ba1 0x64a152c7c707a9 0x143c302848f07ce 0x64e168873d0cda)) (q (w 0x3d619e812b01e9 0x8c437f84f503d9 0x17fc2e986130396 0x43418981930c22) (w 0x1cdc0ca80f5077e 0x18c0368035026a 0x1fb40af82850d6e 0xefa07ac0450036))))) (q (q (q (q (w 0x1b4402410d8442 0x50419e812b8d6e 0x11403786a902be 0x11600d815f050a) (w 0x1edc3f6833d0281 0x3d2037c15f0d02 0x1140068019003e 0x164c142801b00de)) (q (w 0x6c0af813f0b0a 0x341d88640801b 0x15cc006859e8037 0x12140f4400d8036) (w 0x11603187588037 0x1be3fd87e70155 0x3d608f86850f45 0x106a0a0c03d05d9))) (q (q (w 0xb4433c41938dc6 0x88615c873a83d3 0xf9e20287c307aa 0x11b61ea82150bc9) (w 0x12162ce816d0779 0x47c1b387470369 0x8d4329830c899f 0x6d42eb846f0462)) (q (w 0xd9c08f82d105a6 0x26e05b809a861b 0xf941f183c906d5 0xdac3ca83e0816f) (w 0x72c12881e689e7 0x8bc21541e78656 0x108c16e820109c2 0x31c03781b48403)))) (q (q (q (w 0x26c0be406f8a7e 0x49c184409b82f2 0xf92063c3530236 0xbb2093c21f043a) (w 0xfe06681b5007e 0x1622060c2d30181 0xc1a066c5910f62 0x8be27f817d898e)) (q (w 0x89410182b70ee1 0x1ec413a82770176 0x1fd42c040bb821a 0x89621487f0821b) (w 0xdaa128c1610f61 0xb4c1be427585a6 0x9de3cc81b509e6 0x2dc08a82e50f41))) (q (q (w 0xbb205bc36b09e6 0x10f208ac2ad045a 0x1af2116c32b065a 0xc8418643078682) (w 0x152a186c4cf0613 0x9d41f1437d8316 0x1074219427587c2 0x108e13a8017078e)) (q (w 0x8e400b84350931 0x20c01e875b03ca 0x136a215c25705da 0xec429a44358682) (w 0x199226dc00d0933 0x160a26dc4db001a 0x63c0ca84e182f2 0xba4184859689eb)))))) (q (q (q (q (q (w 0x14543c48477097a 0x39c05580cb0b16 0xc342cb43098b32 0x32c2c58515061b) (w 0x164c1f385fb0b32 0x162227fc28509b6 0x18ec39f85910f22 0x152602884050b2a)) (q (w 0x1f6a184c3090b25 0x54407f80b50696 0x1654196817b0b2e 0xc240c781950e6e) (w 0xac42a480ab0b32 0x39c2c984ff0a7e 0x150205ac28509b6 0xc2639b83cb032a))) (q (q (w 0x9de0da812104ed 0x119a27fc6e70b35 0x32c0da87990236 0x3360b080cc88cf) (w 0x1526174870305a2 0x1f641f245d38196 0xc240bb846705a6 0x19dc23c81b50242)) (q (w 0xf342e984b50982 0x1664065858b0a2a 0x1fa439d45d3813e 0x13141f845d586b6) (w 0x9dc090868f0a12 0x9d22f0c1b50f32 0x11cc33b84870026 0x1cdc1e585e108de)))) (q (q (q (w 0x72c063856f0baa 0xb3416985950656 0x161c28a82310f46 0xab42cc80cb0b16) (w 0x13fc1b885d30556 0x164c26d80b50ab2 0xbac1bf83f08027 0x131423482d3084a)) (q (w 0x484284818d08ce 0x32c0da82770236 0x13141808596818f 0xf641a580c708e2) (w 0x161c28a83cd02ee 0x31e2c985990b16 0xbac034837f0bc1 0x9442c882d10cda))) (q (q (w 0xc242888479036a 0x16242ca80c70e6e 0x162c2c385150026 0xaa404f85990196) (w 0xdc42e982ab055a 0x136c05a855909fe 0xde42ca40138b26 0x13cc169837b07ca)) (q (w 0x13140da87990242 0x130425b867708f2 0xab41558013096a 0x162c2c385150ba6) (w 0x13fc1b885990196 0x164c26d80b50ab2 0x7a438180cc8027 0x9d2063c2b10196))))) (q (q (q (q (w 0x1c141b481cf073a 0x6d412b81210b2a 0x12dc33b84790c9a 0xac406384b50982) (w 0x1454009853f00a2 0xdc42cc80cb0b0e 0x136c05a855909fe 0x4e27f85fb0b26)) (q (w 0xeca05ac3b10a39 0x6a180c5810672 0xec431581cb0262 0xc041ac83910626) (w 0x45c08881970016 0x474089822905a2 0xd841158015016a 0xb72005c3cb07c2))) (q (q (w 0x7fc2e685cb0d3e 0x137c1bb83e10016 0x2d408e8113005e 0x10c43d9400b8796) (w 0xb4400a800b0a22 0x4740898427088e 0x2e06580b5036a 0x132c21780b304ad)) (q (w 0xec4315831b0606 0x1b9c0be862a8037 0x6c10083e10a16 0x7dc0fc82070416) (w 0x6341e5800b0472 0x10dc21c8469092a 0x30417482ed072a 0x2d41bb809f079a)))) (q (q (q (w 0x44c08b81250eae 0x2e06581b5023a 0x43200dc64b0f95 0x45c00582a90762) (w 0x2e26d80cb036a 0xdba017c1170445 0x125423e8437078e 0x5f2059c239092e)) (q (w 0x3c2088c2070416 0x2cc008c011068a 0x2d41bb862b0222 0x6c2e681250eae) (w 0x11bc33b844d08be 0x32c17680c10026 0x136c00584730dce 0x2cc088862a81e3))) (q (q (w 0x30417680f1023a 0x4943ab80b506ee 0x1b9c00d85cd0196 0x11bc33b8473089a) (w 0x3c626d80130016 0x8e41e38209092d 0x4463ab82eb07c6 0xd6c098c1810b5d)) (q (w 0xf643fa86e30b02 0x17341bb8111059a 0x44408e80108223 0x3c415482ad0c56) (w 0x113422f86e70036 0x2c23784730cee 0x2e26d80cb0026 0xf240c6846b0925))))))))) (q (q (q (q (q (q (q (q (w 0xf62008c3cb078e 0x45c2c083590f8e 0x130423c81b50dce 0x2e26d80cb0016) (w 0x2c00dc3b10ad1 0x3c60cb86328017 0x2e00986d50015 0x2c20d83b10549)) (q (w 0x5f60f280b28017 0x15a20cbc73f0c55 0x2cc0cb81f78daa 0xddc28e85cd0bea) (w 0xbb401f80c1024a 0x4220cbc0cb0562 0x11fc1ca81db0216 0x25422984550c66))) (q (q (w 0x115c03e80a50096 0x126c25286530862 0x65c115820d0eb6 0x7a406082ed007e) (w 0x14428e85f5024a 0x60c06581b50562 0x1734078404b8aa6 0x73c31540958a3a)) (q (w 0xe438a8697012a 0x10c4326808304ae 0x4c02584c1096e 0xac426d80510196) (w 0xe61d8800b0aa6 0xbb401e875b02f9 0x95c04181250182 0x11dc326844d097a)))) (q (q (q (w 0x32c01c847108e6 0x14428e85cd0bea 0xec42a982b109b6 0x10da01cc3770016) (w 0x8e421584950226 0xfc002875b03ca 0x20c12b80c105da 0x10c432684bd036a)) (q (w 0x1444284850f08f2 0x17d406583770072 0xac426d80510a3a 0xe600583b10aa6) (w 0x6d4025c11f03ed 0xf41b540958196 0x304176811507c2 0x12f438a8083024a))) (q (q (w 0x11cc23b864d089a 0x32c009809508e2 0x136c028851d0b9a 0x18e400585530562) (w 0x1b3a01ec3b10072 0x30401f8703023e 0x6d43cc808304ae 0x11e4218864d097a)) (q (w 0xf428885090a1e 0x17d406580390c72 0x154c15884db00a2 0x2ca005c00b0762) (w 0x17ba01cc1e504ea 0xf60ca818f0762 0x1b542ad400b8016 0xf6404c8192807f))))) (q (q (q (q (w 0xe204ac17b054a 0x95c38a875b0382 0x113400381270106 0x11c423986770c9a) (w 0x1e176812508de 0x12dc01cc64d0e29 0x29616980c10d2e 0x47c1b581c7002d)) (q (w 0x6d2002c1c1000a 0x2ce09082350e12 0x113425e81410105 0x2a060c47308ee) (w 0x1f72005c0130ae6 0x32c064811d089a 0x32c05280068193 0x304003c477097a))) (q (q (w 0x31611880c48183 0x2e00586e70c41 0x2a084c6ed0369 0x148a005c0130ae6) (w 0x147c2938189004a 0x4e29b818b030a 0x1282085c3b10c7d 0x1b9c31f411d8762)) (q (w 0x6141d885ae824f 0x6142d74141824e 0x47608e814082fb 0x47608e83b10aa5) (w 0x47608e818b0215 0x2c08e8189024d 0x72c11783ce823b 0x6541d887ae824f)))) (q (q (q (w 0x149c012851e8283 0x64e29181850316 0x14da0cbc0250aa5 0x62c1c041c78312) (w 0x7960c4856f039f 0x2c08e85730621 0x1534012857a8017 0xf6c0d8800a823b)) (q (w 0x64e0e381928017 0x95c1d882fd0c55 0xabc225864d0162 0x3ac00387888163) (w 0x65c2c040eb8192 0x6c40068192832f 0x5020c9c3cd07b6 0x4fc0ac81890316))) (q (q (w 0x3ac05880828283 0x32c1578145009a 0x55400d40b182b2 0x64c0ac81410162) (w 0x1de200dc00b027e 0x6e00d80b183ca 0x144421886550105 0x1e64381811504ee)) (q (w 0x50606580b3000e 0xf84041800504ad 0x12dc33b84310c9a 0xb3c0a084b50982) (w 0x10dc21981b50d2e 0x32c05980070f32 0x342b98498800b 0x3c20a0c1b107b6)))))) (q (q (q (q (q (w 0xba437381c10eb6 0x12e438a825705da 0x112c22686770c9a 0x2d407580830892) (w 0x65a05ac0c90196 0xac43c480fd0762 0x154a075c04d016a 0x12f437986e70222)) (q (w 0x11cc23b8677089a 0xf5420d80eb08de 0xac415480c90196 0x51402680b5055a) (w 0x6c41ed801b0216 0x2c01e85730282 0x13405a82a906a2 0x15cc0a0800d028a))) (q (q (w 0x92c005801b007a 0x6d205ac3db0362 0x302075c0cb01fa 0x2d40fb40c18196) (w 0x1a05ac3b10ae6 0x144158806f0192 0x1662003c0e7013e 0x162c28a83e7061a)) (q (w 0x13d4003853f0196 0x6c2ce800d0a4a 0x1e05a83db0362 0x29425b80390009) (w 0x145402882b1018e 0x1564065858b0b0e 0x13c02980008073 0x149400385870a2a)))) (q (q (q (w 0xf6c0d8800b001a 0x2cc2334001816a 0x1be06580a50182 0x1094284836501f5) (w 0x484234827508ca 0x6d43cc818d0022 0xec21140118196 0x95400181cb05f6)) (q (w 0x113424484bf0106 0x11cc23a86770c9a 0x264008846f08e2 0xf641a585950e76) (w 0x1bc15482ab055a 0x161c28a81770fd2 0xe429f80cb0b16 0x1c2ac83710b32))) (q (q (w 0x149400d859d09ea 0x6c42b7800b001a 0x4600080b507b6 0x1606580a50009) (w 0x10f4116834d020d 0x33201cc68f06d6 0xe416980690f46 0x122403e80830006)) (q (w 0x143c2868431097a 0x1e6409082750a22 0x162c2c38515036a 0xe61e585590196) (w 0xe423786770611 0x1415582ad0b2a 0x400887370796 0x16642c585870a2a))))) (q (q (q (q (w 0x156400584f506e2 0x6c2ce8525000e 0x2d41ed81b1001a 0xf1c21486ca8003) (w 0x162c2c3851504ea 0x152408a81250cee 0x3ac2378477097a 0x15641b885990002)) (q (w 0x2c2ce84f5000e 0x14c02780cb0036 0xf6c00680b50a4a 0x8941c240058362) (w 0x161c28a8005046a 0x11d4244811b0b16 0x3ac23b84bd0a92 0x15641b885990002))) (q (q (w 0x2c2ce84f5000e 0x14c02780cb0036 0xf6c00680b50a4a 0x10cc00b40058362) (w 0xf1c169841d0f46 0xe12008c275016e 0xc00882350fb2 0xaa438d80050106)) (q (w 0x12f409281150a92 0x11dc33b844d0912 0x46c237847308ea 0xdc42cc800101d6) (w 0x2c27a80070ab2 0x161c28a801b0b3a 0x2d429280cb0b16 0xa140d883db001a)))) (q (q (q (w 0xe26a8001816a 0x1882002c1850b4d 0x600080030762 0xe06f835301fd) (w 0x4aa003c2450d41 0x1b8a005c01f067e 0x102c1ea83d3056a 0x5e08d878a8023)) (q (w 0x1a8c24d80450299 0x19cc2ca401b83b2 0x165c2b98599023e 0x15642b9859d0ae6) (w 0xc8400140398ae6 0x3a412780828007 0x1cda022c2ff079e 0x5640e187f3039e))) (q (q (w 0x5642ce404f8072 0x149201cc039009e 0x1d14278404f82c6 0xef2029c32d0396) (w 0x943bc406f82c6 0x15cc29f81890ade 0x1dd4010407d8316 0x8743564021852a)) (q (w 0x179c122821b043e 0xa6420884848107 0x266000803900fa 0x18d41de807f0e25) (w 0x10441d582e302b2 0x18b40e58333002a 0x15ac2ce80210bbe 0xe403e80990a6e))))))) (q (q (q (q (q (q (w 0xad439d40218002 0x81201cc3d5042a 0x1f61ea8215056a 0x164438681d90331) (w 0x101c01c407f8b32 0xb041ae83d68133 0x2ce3bb83d4814b 0x1f2052c267014a)) (q (w 0x860008021080e 0xa5418340b58d8e 0x1b5c05a843a816f 0x91400d40c1816a) (w 0x101c37886da8037 0x5d40b58524818f 0x30406380208193 0x1b542c840c78002))) (q (q (w 0x3a63da801a819b 0x1c3414880790f01 0x9140e5859900fe 0xc4c06680e903b2) (w 0x58400084070776 0x4fc2c440798042 0x840b080b700f2 0x101c01084410002)) (q (w 0x101c26440798002 0x30401080c700f2 0x14408440218002 0x2d42cb40798186) (w 0x2d42ca40218042 0xebc29a40218042 0x16fc1d7859a80ff 0x1c2c03fc02100fe)))) (q (q (q (w 0x2de1d7863e816b 0x131427d8045083d 0x13bc27286530862 0xe0c07f81b309c6) (w 0xd9c1e2811f03e6 0x4742d44045869e 0xf6c02281048183 0x6140c580c10042)) (q (w 0x16b2022c70b0312 0x62c2a88185004a 0x11602281890afe 0x1143858021016d) (w 0x843194045816a 0x1142b280450e4e 0x166a022c0450c62 0x2de01080b58daa))) (q (q (w 0x3060c58189032d 0x1161d880b70089 0x14d405bc5bf0b35 0x8da066c021018f) (w 0x3a61c183870416 0x189a075c3350d39 0x1482078c31d0652 0x156207dc535066a)) (q (w 0x3ec05b83350b7e 0x16fc18e859681f7 0x1fc07d86db016e 0x84c0e9407f8042) (w 0x3ee1d48500816f 0x11b2003c3a9000d 0x9f405d40fd8d0e 0x22e1d2808a8177))))) (q (q (q (q (w 0xeba03ec40b00f9 0x150207fc3a10636 0x1f5403f41058cee 0x18cc1638646820f) (w 0x1fc1cf83a507b6 0x15cc319407f820e 0xddc022839f074a 0xddc02283a50b2e)) (q (w 0xbfc1238248808b 0x38432684c504aa 0x72c13780530896 0x22a029c051065a) (w 0x424267846f04d6 0x47c0618051036a 0x18aa083c07f0642 0x185408381970006))) (q (q (w 0x15cc319803d023e 0x76c23d80e8820f 0x11bc23a808b0912 0x47c0618053036a) (w 0x65c190836700fe 0xb8c08f862b0006 0xdc2fa85cd0a3a 0x5e40d481a7006a)) (q (w 0xf4000810704d2 0xd42001c5730c66 0x16bc0c185530586 0xf3403a824b0006) (w 0x42b9807f008a 0xe2b9870f0ea6 0x841d286d50ac9 0xc0fb403d8006)))) (q (q (q (w 0x165a001c6e7007a 0x116010803d874a 0xc02280030b35 0x198c2cb40038dce) (w 0x141419d870080a7 0x18c43eb8647050e 0x3341d2800307b6 0x18cc06683a50b2e)) (q (w 0x14d203fc0cd074a 0x22e09f815902ae 0x1fc2c740cd8a4a 0x101c330407f8116) (w 0xf400680b10b3a 0x33403f83db0362 0x2a01ec0c70116 0x4431c400b82be))) (q (q (w 0x74c108810280ff 0x15cc2c740b1816e 0x336363858e818f 0x7aa022c0450b1d) (w 0xeda074c2eb0976 0x6142d7818b0ae6 0x41e03a87828207 0xf2081c10309f9)) (q (w 0x86c0744107820e 0x19fc01e41098432 0x30431f410b82c2 0x30608184a90206) (w 0x446203828b0f49 0x4560bd87c902a1 0x1e9208dc18f00ea 0x47613e8071080e)))))) (q (q (q (q (q (w 0x58400180f70b31 0x58436840f78b1e 0x2ee0b080ba8243 0x15cc0f080210b1d) (w 0x32c07a402187b6 0x15642c8859305a2 0x15cc08885890b32 0xadc39d41118042)) (q (w 0x101410a812587aa 0xf401085730222 0x176a010c5fb0182 0x140a088c5d10006) (w 0x4ae01080c1068e 0xb4c167803b06d5 0x175c0e482fd0912 0x136423a864f01ea))) (q (q (w 0x18043c480cb0462 0x47c30185170b8e 0x4442cc80150006 0xf6c2b9811d066e) (w 0x842fd80c10256 0x564368403b807a 0x30207ac0c10042 0xa7204cc0f50132)) (q (w 0x3d607e8575030e 0x3f61f3873f0a7d 0xf5407a85950b26 0xf42c484050fce) (w 0x15cc04c803b0182 0x841ed809900e2 0x3dc36380218e9a 0xf5201dc0210182)))) (q (q (q (w 0x42c010407184b6 0x26409080ba8133 0x3041ed80210076 0xc03f80008043) (w 0xee01080c10c12 0x18cc38683670d25 0xf6431c834b023e 0x15a419986150022)) (q (w 0xec15e862b0bba 0x3041ed80210322 0x1340a2859a8133 0x842b485dd07ba) (w 0x46c01e40bb807a 0x45c06f864e81eb 0xf3407a82a101ef 0x2ec3158333002a))) (q (q (w 0x17741ed81910076 0x1884060803d0196 0x2ee01085690132 0x60c0c086d90219) (w 0xf340d880bb0b5e 0xf6c0c8803b0496 0x41c01080990182 0xf6201dc0210b36)) (q (w 0xaf412f87c50422 0xc304803b04f2 0x8406080110c72 0x26639a80008077) (w 0x2ee010803b0c12 0x16bc2a986d90129 0x3dc0c08187031e 0x1fd204ac3cd0362))))) (q (q (q (q (w 0x25407ac5810eca 0x177400a824b0666 0x2ec31080cb0ad2 0xf406080210076) (w 0x8431581b107b6 0x86010859b0daa 0x5a01dc4050719 0x744102401786ce)) (q (w 0x1dfc34c8044812b 0x40c0108295080e 0x30620287908177 0x16ba022c5730089) (w 0x1d40c78195022a 0x1b842cb40f7807a 0x1e2423786770b22 0x164c2cc803d023e))) (q (q (w 0xec2b980f70ab2 0x2ec0108103008a 0x17c3c9809a81ef 0xf64012835e80bf) (w 0x17e02f82c90e5e 0x47c3c4810508dd 0x17c2d783cb0b32 0x1d42fb85730b26)) (q (w 0x3dc0608045051e 0xf405d80210206 0x94408580458e9a 0x5f2022c021008a) (w 0x17e0c58189032e 0x2ee022863f008a 0x26207bc6890aa5 0x182400186390022)))) (q (q (q (w 0x18ca008c0bb008a 0xd2c196838306ce 0x122436a83d90ad2 0xf406181b508ea) (w 0x17dc05d8011057a 0x11402580450c56 0x2ec03f80450b36 0x61c07a403d808a)) (q (w 0x2ec00883db0362 0x3dc01ec03d008a 0x8402280110512 0xb7a025c0450b36) (w 0x1b8c3c982a704f6 0x1a1c04b83d90836 0xf6c0d8813100ba 0x4412586d90042))) (q (q (w 0x154c02580bb079a 0x1142cd8045007a 0xf436c804b021a 0xf3402283db0362) (w 0x4605d80110496 0x8618b832f0bb1 0x6c400680010a55 0x36008839f07b6)) (q (w 0x18d201ec07d0a65 0x16fc00940458316 0x2c01040138622 0xc01e400b8aca) (w 0x1912001c013001a 0xebc18b83310016 0x2e0018011073e 0xc00585bf0b29)))))))) (q (q (q (q (q (q (q (w 0x14ac2df858e8007 0x1d403040038006 0x1b9c008400b8496 0x4e36a8566801b) (w 0x17e2010c5130ad5 0xed201ec751078a 0x1464347404b8662 0x1efc3e040618b92)) (q (w 0x18203ec1850b66 0x18c3c240618bce 0x25e38b873a80ff 0x1f0c3d587330409) (w 0x1cc0a8409987ea 0x1ccc10a820480e7 0xd0414f40f587aa 0x1f434840f78efa))) (q (q (w 0x1f436a80208207 0x40e081807d0b3a 0x16bc2d687bd0769 0x63c08180990b66) (w 0x1962468064820b 0x41e12580750daa 0x42e1da83310c51 0x3ae36a80eb0769)) (q (w 0x4140bb807d020d 0x3d2005c00b0206 0x14c2cc407d87e6 0x40c03e859b0132) (w 0x138203ec00b031e 0x2c0c7807d0286 0xfcc3a580968017 0x25e0bf878480fb)))) (q (q (q (w 0x15b404cc04b0c5d 0x3400586410daa 0x2c006859f0ae6 0x7600e81f08017) (w 0x2ce1fb87170165 0xf3403a802500c9 0x1b542b1406581ce 0x4163b783b08207)) (q (w 0x3d2083c2cb0441 0x39400440f58356 0xcac38c40ef81de 0x15cc02f410d869e) (w 0x17c2b9863e80bf 0x17c12686d680bf 0x4461fa86a680bf 0x17c05a86c700f9))) (q (q (w 0x316062859480fb 0x61c2b787e70b32 0xe42c985890a7e 0xe61f984350d8e) (w 0x3da04bc075012d 0x60c0b58657014a 0xe404b85af0286 0xfcc125807500fa)) (q (w 0x3d201cc05f016a 0x1942c0407d87e6 0x92c12685af0302 0x19601c856900be) (w 0x18e408f807f00f1 0x61c2d785810222 0x15a403285530306 0x19601c805f0016))))) (q (q (q (q (w 0x17c03283f30fd5 0x17c03e806480f3 0x6d422783ea80fb 0x1ce408f832d0546) (w 0x14ec2a8854d0a8e 0x99c0c187e70166 0x1c5c01c800b0b5e 0xfcc1e9834b07aa)) (q (w 0x1f403c805f00ca 0x6143df83b48017 0x10a01cc24d0016 0x6b43c1814b0fbe) (w 0x2c010807502aa 0x8612680390dae 0x168a01cc6d50a75 0xf4c15c84eb0302))) (q (q (w 0x4a021c3f50f56 0x93400580430216 0x4e00580eb0042 0x16641fa81070d75) (w 0x8412680130df6 0x4e009800b00a6 0xfe2d68753007d 0x60c2a887530071)) (q (w 0x840058111007e 0x1ff4126801304ce 0x1902005c24d0026 0x4e006800b0ae6) (w 0x2c00984910761 0x2e006800b0b3e 0x1e32009c0b50ad1 0x332010c23109ba)))) (q (q (q (w 0x2c2b080130016 0x5840ee86948073 0xe403a81610d16 0x16ba009c74f0026) (w 0x1c409e40398306 0xfe1f9816b0efa 0x97a021c0ad015d 0xa4c3be405384fa)) (q (w 0x182c005853880bf 0xd5409340658022 0x1e6168827280e3 0x4fa010c0cb0041) (w 0x11441e7407d82da 0x25e2b9858480ff 0x3b2052c33d0d79 0x2b619380fb08b6))) (q (q (w 0x752057c33b0785 0x25c2e040b38426 0x33639683b0816b 0x3ae19d83fb0771) (w 0x3b60af865b01a9 0x3b409781af0291 0x16fc29840ed82be 0x3de2de80f58016)) (q (w 0x12042a7818301b5 0x36e2de80f70c0a 0x62c07bc4810a9d 0x36e06d8636820f) (w 0x16ac3fa82b70135 0x27c0c381830afa 0xb8c1ed80010c0a 0x18cc06d839f0b7a)))))) (q (q (q (q (q (w 0x430280f70ae6 0xb8c2b98633073e 0x18d204fc5bd01b6 0x4302809f020e) (w 0x18cc17180db073e 0x189a000c5bd0ae6 0x18cc2b284910ff2 0x187204fc6d50ae6)) (q (w 0x11404f80010d66 0x62de84810a9e 0x16f400080f50c09 0x68c357400186c6) (w 0xef2022c1bf0376 0xa3c020409f8506 0x3d613f826281b7 0xf5207bc33b0999))) (q (q (w 0xa3c2a141078812 0x33e0ae80ce8217 0x44612c825d0125 0x1ac2000c0010b2d) (w 0x1fa08ac1cb055e 0x72c1a78115073a 0x7203fc2af0656 0x26a00ec33f0482)) (q (w 0x1f442f9409b804a 0x4560ec83a90e56 0x45e2c287110b25 0x5bc0db814f0d5d) (w 0x34404481468237 0xc5c000408982de 0x486206871e823b 0x152a093c3a10001)))) (q (q (q (w 0x2c300412b830e 0x164c36f84810a5a 0x94c296412b8256 0x1fd2097c6010016) (w 0x5e404d81ab056e 0x4ac2bc81b10756 0x152a04dc12f0c46 0x5142c9805d0306)) (q (w 0x26c2d3812f0b26 0x4ae1b185928137 0x26e04d81318b72 0x4ba05ec0bd0375) (w 0x1b3438b8205056e 0x16e400886230c4a 0x26e04d86210256 0xdb2073c0e70025))) (q (q (w 0x16e2095c45d098a 0x26c2bc818906c6 0x26c1be80250b26 0x16098809b000a) (w 0xc2a04dc4d30001 0x178a097c21b043e 0x194c09741318016 0xc9c0f58483027b)) (q (w 0x4fe10d8219002a 0x50609f86610a51 0x1e72083c2a9020d 0x86c10c83190396) (w 0x51e2f58143843e 0x10542fe80110b69 0x1e1a0a5c5f507fa 0x17c42f5814d869e))))) (q (q (q (q (w 0x86c10c8313067a 0x914216414f843e 0x178c2f38005055e 0x86414982870532) (w 0x5461df821d0436 0x12d42fe86770079 0xabc2da876907fe 0x52c00283cd0016)) (q (w 0xffc2da41558756 0x58606581578bfa 0x12d42858757007a 0x52c00284a70cd6) (w 0x914255403d8756 0x5be14a800482db 0x12e41ef81610ead 0x87c24184870cee))) (q (q (w 0xeac0a58005043a 0x58608f875c8297 0x12098c1310a51 0x103c00241758512) (w 0x5e61fe800482ef 0x120bdc4070009 0xa04002417d8516 0x616201800482ff)) (q (w 0x120c4c4150009 0xa64002418d87ee 0x64e15e80048323 0x120cac28d0009) (w 0xbbc0024197882e 0x35e06b80048333 0x120d1c2bf0009 0xb0400241a78802)))) (q (q (q (w 0x6b615d80048353 0x120d9c23b0009 0xb5400241b585ae 0x6ee16c8004836f) (w 0x120dfc2f10009 0x8fc00241c1847a 0x71e12180048387 0x120e4c2970009)) (q (w 0xacc00241cf84f2 0x75615a800483a3 0x12069c0d30009 0xbe400240dd81ba) (w 0x776179800483b7 0x120f4c2f50009 0xb8c20c400585ee 0x1160ad804483e3))) (q (q (w 0x1bba03cc3a700f1 0x53c000415b8752 0x6e1d4801a829f 0xac01483290a35) (w 0x7f40fd81f5005a 0x7de0c983d483e7 0x5b20fcc17d0d31 0x5b610e821b0432)) (q (w 0x4f20dac1b500c1 0xea4097413d8752 0x179a0ffc0010646 0x20adc00102b6) (w 0x7041cb4201825e 0x157c2f885ed0dca 0xc4c192831d062e 0x1ea42f542078002))))))) (q (q (q (q (q (q (w 0x5d40c983d104be 0x1314247879f0bc6 0x86c10084d109ae 0x63400083a9043a) (w 0x179c0ad85cf040e 0x56e0db81bb031a 0x178c1fc800b0b69 0x6440be81990a52)) (q (w 0x6340ad85f50d32 0x2f4170415b8b16 0x59c1ea81d5037e 0x17d4008817b0b6a) (w 0x2f60ad85fd0b16 0x2f40adc3750bcd 0x433185e8817b 0x34c103418d83ee))) (q (q (w 0x7240ee800503aa 0x173c0e082010bd2 0x10fc33185f103fe 0x914294826d095a) (w 0x86c0c685e30016 0x1600083a9043a 0x1a640c8817d0261 0x162c00285f502f6)) (q (w 0x59c0bb83bc800b 0x146a098c58b0b6a 0x5f42e785e30286 0xac014813102de) (w 0x7f40fd81f5005a 0x2f400280010752 0xc5c28d40058bce 0xa400285f5075a)))) (q (q (q (w 0x7ec0fa802d0056 0x42f383a903fa 0xa418a851a800b 0x7ec0fa802d0056) (w 0x196205ec00103fa 0xc4c05e85f1080a 0x4c60ad85f50b16 0x50e10e821b0f3d)) (q (w 0x10140bbc6590b15 0x157a0bdc15b0bea 0xcec19e85cf0282 0x123c0a185e302f6) (w 0x179c1d4812f09ae 0x17d420281310002 0x41c173414182b6 0x1f342fe80110b6a))) (q (q (w 0x56c2fa821d0432 0x4c4002813d096a 0x162c0ac80010bce 0x17d2083c15b0bea) (w 0x50c2f1815b0216 0x4c409784d7091e 0x42e2f380010752 0xd1c08581610b69)) (q (w 0x41c0a085f10abe 0xea4097865309c6 0x42e00081310bce 0x173c269803f0bf9) (w 0x56c2fa858b0682 0x178c08381410be2 0x4bc26b848f0286 0x41d480050262))))) (q (q (q (q (w 0x14a2002c10b0bce 0x27c37b85cf0ed6 0xfcc002821b0432 0x173c06085f0807f) (w 0xc9419383210bea 0x1d02060c0050002 0x17ac2f181cb0cd2 0x173c10d82190d2a)) (q (w 0x56400284050f22 0x162a083c5f50b16 0x14f401f410b82b2 0x4408f85fd070e) (w 0x17c4085821f0432 0xfe06085f5020e 0x1024361809f068d 0x41c085803f0b6a))) (q (q (w 0x157c06080050bea 0xe8406083ac807f 0xfe2af803f0002 0xac01483730a35) (w 0x7f40fd81f5005a 0x1bdc29440c18002 0x5ac2fe83f301ce 0x142c585f50022)) (q (w 0x16d2002c03f0182 0x162c01f800502ca 0x17d40858694800b 0x41e0e88204807f) (w 0x4be3b1834f0a35 0x87c10d82190299 0x146c098c0050bf2 0xa407880010742)))) (q (q (q (w 0x7ec0fa802d0056 0xfe2f8803f03fa 0x2f401f87230bcd 0x7e42fa403f8be2) (w 0x67201fc58b007e 0x179c2e785eb0746 0x5f40e781750bea 0x6cc0d681dc817b)) (q (w 0xfc05e810701e3 0x2f401f80f10ee2 0x70408381dc8283 0xfc05e80f10282) (w 0x2f634c858a807f 0xe7c1d181b50bf9 0x7d4016802b0052 0x17f2078c1fd03f6))) (q (q (w 0xeba05dc5b50176 0x17ac08e803f01e2 0x17d40be80bc807f 0x5e405d403f807e) (w 0x2ee00285f50312 0xd2205ec03f03e6 0x16d42c584810316 0x7d4016802b0052)) (q (w 0x142fc81fd03f6 0xe7c05e812e81e3 0x65c2fe85f1078a 0xfc05d80f1030a) (w 0xa410e821f0432 0x7ec0fa802d0056 0xfe00285f903fa 0x36c2fe83a50001)))))) (q (q (q (q (q (w 0x2f606085f50b16 0x151206dc3a90001 0x2f42da818b0902 0x2f62c580050bf2) (w 0x4c40ac86b90be1 0x157c00085eb0636 0x17d4147858b0d7e 0x17d205ec0bd0182)) (q (w 0x16d2078c0c10216 0x120402083490316 0xe9403085fd04fa 0xb401580290752) (w 0x17e40fe81fb03ea 0x3042fa858b000a 0x59c34a40418002 0x7ac065814b0b6a))) (q (q (w 0x87410d82190212 0x162c01f80050bf2 0x2f42e780c10bea 0x41e199851a80c3) (w 0xac014801500c2 0x7f40fd81f5005a 0x18602080bd0b9e 0x1842af814f0d79)) (q (w 0x10400285f90a52 0x18606085f504fa 0xaa40e287970ed1 0x1a0c07a82650626) (w 0x86c10c806100b6 0x2f42e7858b007e 0x16e06085f504fa 0x3042fa80230b15)))) (q (q (q (w 0x157c09f800080c3 0x17d400285f9029e 0x2f42e780410182 0x12d207ac0610a52) (w 0x1ec3ab8001027a 0x17e40a5821903d6 0x3d41dd803d04e6 0x14030852901e2)) (q (w 0x16c2f380c10bea 0x10401f80bd0b9e 0x162a01ec21d0436 0x41c2af403f8f06) (w 0x16c030803d007e 0x7d4016802b0052 0x2f42e781fd03f6 0x178c0a38000807b))) (q (q (w 0x36c0b6403f807a 0x4c2020c03d0bc6 0x42f885eb0752 0x179c0bb83130676) (w 0x1d9a02dc10b013e 0x4c41a783990cfa 0xcec00085f10bd6 0x16c05d82af0626)) (q (w 0x178c00285f90756 0x20c0ab4061807a 0xefc29482830016 0xf42f183990d4a) (w 0x18402d810b0b16 0x554352852880f7 0x17e402d806100f6 0x162c01e85e3000a))))) (q (q (w 0x5540a8852880b7 0xf42f180050bf2 0x146a030c1770216 0x12dc32680610c92) (w 0x5dc05d82af0ed2 0x7d4016802b0052 0xf42f181fd03f6 0x173c1d580050bf2)) (w 0x6180b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102),(1,116556755902488),(2,2072655),(3,12618036868861838139465),(4,215425143324316050159313223684),(5,5704785945),(6,1040449),(7,89464348029139843910148101),(8,8523808833),(9,1148483880039546905),(11,911162256478245238453284905005),(13,55614388186463523029196820),(14,8892235975917911220369),(16,61149680734348241008511365373942431769),(17,136903493329049),(18,12550774941),(23,89464237222583958203867144),(26,11678236816),(28,102262634979357),(29,1139547611097374921),(30,1744975),(31,7919493193),(32,468429892422852681),(33,1261042532360593416),(34,140750441750688),(37,8120999977),(39,136901614272536),(41,1121517267924459716),(45,16711753807),(47,9408979025201089413273),(48,16712007759),(50,1144030863786180673),(53,1252047977422446610),(55,140754200232089),(56,309521885785499995703800602660),(57,117660496150680),(59,5152177735525100379534804260659225),(60,12618144956902162350102),(62,16711590041),(63,4612194980717128228937),(67,828757450534666376),(68,869291496448467097),(69,12147687448),(72,7969822189595405746312),(74,119861063262405),(75,16711680064),(76,139646433435689),(77,572019281593294921),(78,119859250946199),(80,1585320400517308437),(81,119308354265237),(82,136905372663977),(85,1080962877890240561),(86,255046176679795860156679749640),(87,9445854494551147217049),(88,109964384665773),(89,14228693133),(90,12885884992),(91,13423386765),(92,1507487),(93,141295298019407),(98,54405831283714869218746393),(99,16711843924),(100,136901614182424),(102,12885893184),(103,1153058406757933213),(104,106114550341785),(105,88521357598816),(106,140199075192976),(107,88521223381088),(108,1148550411768570033),(110,88520954880096),(113,15237839337042702377063),(115,1148510821765619737),(116,257520848090832965900962103304),(117,1148554810352140489),(118,140199343759513),(119,27038940069582819687243708848268124998504821096452),(123,136905372541121),(125,13208332683068834390054),(126,42041886283430778070633610748503597081),(127,66527366520873),(129,12147523624),(130,1474681),(133,16711622735),(134,37783101282029216893313044),(136,66801010733993954571919496),(138,32644797613785568709779478),(139,9187446923794391498816),(140,34155881083312061513310249),(141,1157531218985951385),(144,1139543211641512129),(145,97318390276254),(146,1153060607123620020),(147,991351),(149,10957928986368522166313),(150,132504104607902),(154,12550865071),(155,9445602264933326987421),(157,10469974044),(169,17114341557),(180,117110136447129),(183,136903761928288),(188,141304358969440),(190,136903762026592),(191,136903762042976),(196,141303955857504),(200,136903761535072),(201,139103053717600),(202,119311307055200),(205,16711688379),(206,66528373153865),(207,72543445284160188214730849),(208,12953575568),(209,121510330343520),(211,141304358903904),(212,139103053652064),(215,17114325136),(225,114912455172192),(227,132505178087520),(234,139103053766752),(235,1022603762376655272967687430245),(237,9445723876418527690848),(239,1753287),(240,139652339499127),(242,102816417816641),(243,279804977650024972130093441094),(244,8191345279406278180960),(248,9482770506746634436705),(263,140754468577477),(267,4482927558662444386088048768786577),(275,16108085422),(294,2089147),(368,1144036915530088606),(386,849262534061933689622128803881),(391,17181941853),(427,1139543212782469300),(433,1581237),(438,13134644787066249257001),(441,8121016421),(453,9445881516151327760577),(455,1153060608667246805),(457,59488145704991953373622685142317064262),(499,1139547611097104541),(528,1787965337157812228),(531,14610172612439680614406),(535,3514709),(536,3547417),(543,3481959),(545,3219733),(556,314474553079777633937241317449),(557,2941225),(560,250085952602926880966257614870),(561,3547433),(572,3547457),(576,14295670941),(579,3449161),(590,29319919527918515348176964),(591,66528373170217),(593,15385039467770273931300),(599,140754602672223),(601,99136086609449551411879961),(606,3514721),(610,3416421),(611,3449189),(628,1157564209166270528),(635,13134550210373489336356),(643,12752068761),(649,991273),(653,32040223973968166032490512),(696,14093884496543493054526),(697,2039989),(710,991335),(720,136902084083837),(727,12483231802),(735,1482905),(738,2576158204646600027862766000349225),(761,13134568225872584286281),(802,16107118697),(808,1153058409979248809),(815,1153058408100200601),(816,140754200207513),(817,8121098343),(819,14130714927699797540944),(820,17181941869),(821,3449175),(823,55615273684231053514563669),(826,1507351),(832,1121523864859771033),(842,1153058408234655928),(845,1157524068603199552),(847,66528373170277),(851,140754468872365),(858,1139547609419489464),(859,11342651542),(864,140754467790941),(866,860288695642955912),(868,1153058409979510985),(870,140204713124060),(874,1482921),(875,138550948823105),(878,111225861386506744732852297),(882,132503030800542),(885,14093884491596093177915),(890,84628386424220445135052825),(892,1153058408234492057),(893,102266662387777),(894,102762421346442267177754649),(897,12987016787981905764384),(899,1157562001888608352),(907,140204713124045),(912,66528037609559),(914,17114341560),(916,111225344855152483302449200),(925,14631403700),(928,32644834507269867032854596),(929,31435797881084508140503048),(932,140754200363201),(937,8121098281),(944,8377269068681628900255960408834070),(950,105565196886075),(953,140754200232129),(957,9445872496856035664072),(958,1148557009912266936),(964,11806353092076257017881),(974,292187098568775829257068265540),(986,16711589909),(987,1121513418694000809),(988,1148554808472903833),(989,1616842849465811012),(997,84628386370172851560062996),(999,17114292408),(1001,136905372475561),(1010,9445854494552153850025),(1014,14429790361),(1019,138550545973313),(1021,98967590502465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2198445,get4 s2198445 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2198445 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xabc24e81cb0a35 0xac014821d0432 0x7f40fd81f5005a 0x142fc803d0bc6) (w 0x161cd805b0b9e 0x5fc2f380410a35 0xa400280bb077a 0x7ec0fa802d0056)) (q (w 0x173c08583ab03fa 0x16030831300b6 0x1402d803f0b9d 0x1409385f4800b) (w 0x141d885f48053 0x3342e040058052 0x142134029812e 0x2600280088057))) (q (q (w 0x1dca002c00501dd 0x264320402d82fa 0xfe0998100807b 0xf02020c6d50ac1) (w 0x1baa02dc34102de 0x3ea030c3670cce 0x3fc020407b88b6 0x406386090c06)) (q (w 0x64c1e840418b1e 0x25e3da87ca8107 0x19406184810aa9 0x2661d5807d0a72) (w 0x1ac222844300a9 0x10c050826b0092 0x20400784b305d6 0x121c25e87890f96)))) (q (q (q (w 0x13b423c843108c6 0x8c419584ef09ce 0x25a007c015023e 0x9ac30c40438862) (w 0xbf4154805308c2 0x7b438182eb038a 0x10c24584c10966 0x14e400a800f0712)) (q (w 0x8c4195824b0046 0x8e2cf8099023e 0x167c011807d00c9 0x101431e84e90756) (w 0x9140ec81e68047 0x15b436a859e8087 0x8e32187070046 0x141a024c12901a1))) (q (q (w 0x46c07980190342 0x124044405382be 0x13da022c053008a 0x85c0ed40498632) (w 0x1560e3834280a7 0xa032c15f0269 0x16dc30c807502d2 0x1ba035c591008a)) (q (w 0x21a03ec19102f2 0x22600c803102be 0x15da04bc0ed00d5 0x1f3c04b85a50302) (w 0x1ac02285b702be 0x3542cf40458fda 0x1bea035c0750006 0x1b40af80870f9e))))) (q (q (q (q (w 0x1d435b80030b3e 0x992035c06b0032 0x62c0e2853f00b2 0x17c2ce834f0e82) (w 0x167c2cc81d90462 0x2942ca83130b12 0xa4c34087b70022 0x1140af83ab0002)) (q (w 0xe8c34f405f80d6 0x165402f859b008a 0x21c3fd405f8002 0x57c048809301ae) (w 0x272035c05f032a 0x74c05480650406 0x68c0478261016e 0x7c0ca815f01ae))) (q (q (w 0x48c058826480cb 0x65403287fb0066 0x196035801f00be 0xd403680d3011d) (w 0x57c035801900ca 0x42032c05f032a 0x3540f0859f033a 0x9a400f80190b12)) (q (w 0x141a00fc595008a 0x1adc03680350d8a 0x166201ac01f02be 0x57c07c81390cc6) (w 0x1ae0008035003e 0x166c2cf81790cc1 0x70c02a408f8022 0x80c1f482e080ab)))) (q (q (q (w 0x85c029802703d2 0x5c2cf4027808e 0x76c26383e909ce 0x71408882ff03d2) (w 0x16641a1835303de 0x15bc0ca80270272 0x1542ca831703be 0x23c03581490756)) (q (w 0x21404380350002 0x16400f86b700da 0x114134815f00ca 0x1c842cc401780be) (w 0x1140bc81a70b36 0xc2cf859500be 0x43200fc075002e 0x24c2ce8589009a))) (q (q (w 0x9e0c8877d00b6 0x57c01387210b35 0x7c03a80030b3e 0x163c01a80dd0032) (w 0x11402f8595002e 0x14c05381da8007 0x37400c80470126 0xd2c21f8392804f)) (q (w 0x18c1388115095a 0x76401380a3011a 0x2cc00e85890632 0x71c0ef83a9008e) (w 0xc2cc80010dca 0x9142ca826902be 0x7c00b80450b1e 0xd406e80190062)))))) (q (q (q (q (q (w 0xe01a808900be 0x1eea00bc6c10e81 0xd843ce830b05ca 0xc1400382cd07d6) (w 0x660b887e4800f 0x15ba00ec00f0e51 0x127c00fc5810ae6 0x42b786d50aae)) (q (w 0x10a00fc01f024e 0x76418a81cb002e 0xabc06f8070802f 0x5741df4027878a) (w 0xabc12f858e8063 0xbfc1e781c50552 0xd3c07184c309f2 0xffc0c4859f078a))) (q (q (w 0x57435a859d0626 0xc42cb85950ee6 0x104c36440318b32 0xefa018c5890062) (w 0xeac1a080e70192 0x10e162825e806b 0xa8c3664045841e 0x167c1f580450e76)) (q (w 0x1bc292800b0b1e 0xeac01885850022 0x11e16d8072808b 0x11c04a80430e75) (w 0x89c019810f07de 0x16242cf80eb008a 0x1bc292800b0b1e 0xeac01885850022)))) (q (q (q (w 0x167c0d585a08067 0x10e2c283ab0022 0x14fc00f80250b41 0x1394262818b06da) (w 0xc841f683610706 0x1674021834f0ab2 0xd405585950066 0x442cf80eb0b32)) (q (w 0xc42c483ab0b0a 0xfcc2d0859c8067 0x1614008859f0066 0x16740f283ab0062) (w 0x442cf803307e6 0x41d580310b0a 0x67c0eb84e28063 0x166401881e30dba))) (q (q (w 0x1a6c00880228067 0x8e2ce83ab07e6 0xd62c280110b3d 0x10e1d5841307f6) (w 0x1160c481790069 0xd2023c0cf0a7d 0xd61d5818900fa 0xce1e280330001)) (q (w 0x166401a834f0b3e 0xc403780230086 0x16140018346806b 0xefc021803507fe) (w 0xc40f1816300de 0x2ac00e40038b2a 0x32c0f880e70ab2 0xcac1e683ab0362))))) (q (q (q (q (w 0x10c2cc807f069e 0xd3c019401d8046 0xffc2cf80430b32 0xc292801d0b0a) (w 0x11401885950046 0x1dcc2c240338756 0xcc01ac3ab0022 0x8c1ea859c808b)) (q (w 0x7540d4873a809b 0xa026c59d009a 0x1c5c2cf40538322 0x8202ac3ab0022) (w 0x32c2cc80ab001e 0x3e2ac83330016 0x8c2ce80550249 0xe3c1c587488043))) (q (q (w 0x1cec162812080ab 0x8c010858500aa 0x39c2c240218b3a 0x1561d587d30047) (w 0x10bc37e83e70a7d 0x163a024c0490996 0x1542ac802101fa 0xea400340218b3a)) (q (w 0x9140e5833303b2 0x16242c785910002 0x14c14d8293050e 0x1612003c5950006) (w 0x166005805582ba 0x1624018828f0b1e 0x1dec1ab40218042 0x163c0be803b0106)))) (q (q (q (w 0x16742ca802100b2 0xbe095802e8043 0xee2c7800b0a49 0x1202cc27d050e) (w 0x16034802b0226 0x8cc0d784af01d1 0x1084002402b806e 0x1d84224400580ce)) (q (w 0x1ea01bc3a90102 0x384004800501ca 0x22002c015064e 0x2b43a180e5039a) (w 0xac002c037000a 0xc9c06585150b2a 0x42c3801503b2 0xfec2c283ab0026))) (q (q (w 0x54065802a8013 0xa3c00485888027 0x1644005858f02fa 0x13c0ae858500b2) (w 0x1e1fd80068013 0xc6c2c385150009 0x4c065801503b2 0x1494005858f02fa)) (q (w 0x1642c881d9000e 0x161fd85950636 0x1e14780af0075 0x162400286510ab1) (w 0x41fd8009000e 0x140d28584800b 0xeec06c81b8800f 0x142c283fb000e))))))) (q (q (q (q (q (q (w 0x843be40058012 0xc29283fb0b3a 0x943fb4007800a 0x16141e6876d0b5e) (w 0x5742c2802f003e 0x156400a83ab0002 0x1c2ca80310a4a 0xfec1de80050006)) (q (w 0x640114007800a 0x140018525000e 0xee2002c3ab07f6 0xeac2c280e7068e) (w 0xcc002803103c6 0x5f400e8594800f 0x163c003828f0b12 0x1652004c5850016))) (q (q (w 0xa3c2c48009001e 0x39c2c7800702fa 0x141d585850016 0x1c0ae8724800f) (w 0x167400b8000800f 0x16242c8807f0462 0xc029829b050e 0xffc00285990b2a)) (q (w 0x1c29287b90b1e 0x3e03f85948013 0x142cc80138b3a 0x64330858e8033) (w 0xc200cc0070a4a 0x165200ec5890536 0x8c400c858f002e 0x16414981910b22)))) (q (q (q (w 0x149400e80090b0a 0xc0028599000e 0x2600080070a4a 0x240bc83f30025) (w 0x16640038525003a 0xa4c0014005800a 0x1c29280050b1e 0xd3c07b8598800b)) (q (w 0x442c283c500ee 0x5bc1d580050b3e 0xa3c2c7801d0a4a 0xc42c482830b22) (w 0xcec3378598800f 0x16140ae87490b2e 0x163c141859102de 0x1a6c0188589051e))) (q (q (w 0x142cf8011000e 0x167a003c5950756 0xcc13e8005006a 0x26c003400984fa) (w 0x142cf80090b22 0x440cd85848013 0x4e1d580050b3e 0x242c780c5000d)) (q (w 0xeac00985ae802f 0x464067801e8027 0x163c1d580110b0a 0x167c00b853f0012) (w 0x1a6c2ca8007000a 0xeac002859f0022 0x242c78007001e 0x163c00780068033))))) (q (q (q (q (w 0x19a403040098012 0x409b831f031e 0x5c4004859d0d36 0x14fc00980190ab2) (w 0xeac0088585002e 0x142cf80070462 0x914187849c801f 0x197c2ca858f0396)) (q (w 0x1a6c37c859105a2 0x5cc00382310b3a 0x442c2800f0a4a 0x241d580050b3e) (w 0x164422c858e8013 0x134022817f02fa 0x1c002859f0b2a 0x1612004c0010012))) (q (q (w 0x142cf80110e92 0x242cc80430756 0x16442e2858e801f 0x14c37c80030526) (w 0x1c1d580110b0a 0x167c1d285950086 0x3c19e8559000a 0x15c2001c0090b32)) (q (w 0x20405f81bd031e 0x142c25884310086 0x57433a80150cd6 0x15640cd85830796) (w 0x242cc800f067a 0x161400380030a4a 0x142cf83ab0022 0x4c05c812c8027)))) (q (q (q (w 0x167c008858502ba 0x242cc83ab000a 0x4c33a80788027 0x442c281d902ba) (w 0x1c002859f0756 0xd2c01f801e8027 0x131425185f301be 0x37c024859c802f)) (q (w 0x1c002859f004e 0x3c19e85590b2a 0xc29280090b32 0x33c37a853e8033) (w 0x5c2258019003e 0x442c286950b1e 0x142cf80430756 0xcf42ac8595000e))) (q (q (w 0x14940048599001e 0x57400985910006 0x167c1d580110b0a 0x10c0234013800a) (w 0x167c0088585003e 0x242cc83ab000a 0x167c0088054802f 0x164200cc3ab000a)) (q (w 0x14400c81170036 0x1c0098595002e 0x167c00880030a4a 0x1dca00bc3ab000a) (w 0x1d0c0ec859102fe 0x142cf80110b0a 0x5418c80430756 0x1664007833d0ab2)))))) (q (q (q (q (w 0xc29280130012 0xe00385950396 0x165400180df002d 0x1664007833d0ab2) (w 0xb42c740038012 0x442c280130006 0x10c1d580050b3e 0xe00080090b32)) (q (w 0x166a002c00b0a5d 0x7a003c003020a 0x142dd40098d4e 0x15cc00140058c06) (w 0x1b542b6803d001f 0x4ec2a940138b3e 0x56240800f801e 0x3a00bc1530025))) (q (q (w 0xc2cd401980ba 0x157400585608007 0x7612680128037 0x3a009c3f50025) (w 0x61c00a400f80ae 0x260098008803f 0x51400780190009 0x18aa007c1b1000b)) (q (w 0x18a42b981030ea6 0x62c316800d0012 0x3a002c1b1000a 0x16ea002c005030e) (w 0x162ca800506c6 0x3600e81830b61 0x14025808b0005 0x14842df8006801f)))) (q (q (q (w 0x1b5a00cc00f0027 0x2c0208015003a 0x62c00cc0190052 0x342e140218052) (w 0xe2006c0190042 0x2c0208015003a 0x144c00780b50006 0xed2007c0130017)) (q (w 0x15a400680090c8a 0x2600585590ae6 0x15742ac801f0035 0x26005800f0012) (w 0x5c00486d5000d 0x141b980028013 0x1a001c0010012 0xc00880b506c6))) (w 0x10b1a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h64 h81 h91 h105 h122 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2198445 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u37 (R Z1888 u5 5) 37),Z3298,Z4133⟩,⟨(R (R Z571 u28 28) u44 44),Z2255,Z3651,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1124 u82 82) u85 85) u94 94),(R (R Z2563 u49 49) u58 58),Z3877,(R (R (R Z1124 u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1502 30),(R Z2880 u64 64),Z4014,(R u30 Z1502 30)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u101 (R u71 Z1988 71) 101),Z3321,Z4150⟩,⟨(R u30 Z664 30),Z2276,Z3712,(R u30 Z664 30)⟩,⟨Z1202,Z2654,Z3940,Z1202⟩,⟨(R u91 Z1584 91),(R u57 Z3001 57),Z4050,(R u91 Z1584 91)⟩⟩,⟨⟨(R u71 Z365 71),Z2056,Z3390,Z4166⟩,⟨Z768,Z2369,Z3764,Z768⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),Z2693,Z3964,(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3103 u123 123),Z4076,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z2165 u105 105),Z3512,(R (R Z488 u66 66) u73 73)⟩,⟨Z880,Z2434,Z3825,Z880⟩,⟨(R u91 Z1429 91),Z2806,Z3990,(R u91 Z1429 91)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z3233 u64 64),Z4113,(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1907 37),Z3303,Z4137⟩,⟨Z577,Z2260,Z3656,Z577⟩,⟨(R u7 Z1135 7),(R Z2567 u58 58),Z3882,(R u7 Z1135 7)⟩,⟨(R u30 Z1515 30),(R Z2885 u64 64),(R Z4022 u26 26),(R u30 Z1515 30)⟩⟩,⟨⟨(R u7 Z306 7),Z2011,Z3327,(R Z4154 u114 114)⟩,⟨Z700,Z2329,Z3718,Z700⟩,⟨Z1213,Z2658,Z3949,Z1213⟩,⟨(R u91 Z1591 91),(R u57 Z3013 57),(R Z4059 u114 114),(R u91 Z1591 91)⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z2074 57),Z3432,(R u1 Z389 1)⟩,⟨Z776,Z2374,Z3780,Z776⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R Z2722 u49 49),Z3971,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨Z1724,(R u57 Z3117 57),Z4087,Z1724⟩⟩,⟨⟨Z500,Z2170,Z3602,Z500⟩,⟨Z973,(R (R Z2458 u44 44) u64 64),Z3829,Z973⟩,⟨Z1434,Z2813,Z3996,Z1434⟩,⟨(R Z1842 u44 44),Z3247,Z4118,(R Z1842 u44 44)⟩⟩⟩,⟨⟨⟨Z158,(R u101 Z1937 101),Z3307,(R Z4142 u115 115)⟩,⟨Z596,Z2264,Z3666,Z596⟩,⟨Z1182,(R Z2620 u49 49),Z3886,Z1182⟩,⟨Z1555,Z2908,(R Z4026 u26 26),Z1555⟩⟩,⟨⟨(R u71 Z320 71),Z2028,Z3339,(R Z4158 u115 115)⟩,⟨(R u71 Z736 71),Z2342,Z3724,(R u71 Z736 71)⟩,⟨Z1222,Z2662,(R Z3955 u115 115),Z1222⟩,⟨Z1606,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z4063,Z1606⟩⟩,⟨⟨Z453,(R (R Z2138 u44 44) u58 58),Z3439,Z453⟩,⟨Z790,Z2388,Z3786,Z790⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2765,Z3976,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨Z1749,(R (R Z3205 u122 122) u125 125),Z4105,Z1749⟩⟩,⟨⟨(R u91 Z538 91),(R Z2194 u44 44),Z3615,(R u91 Z538 91)⟩,⟨(R Z996 u28 28),Z2465,Z3854,(R Z996 u28 28)⟩,⟨Z1438,Z2824,Z4001,Z1438⟩,⟨Z1867,(R (R Z3263 u123 123) u125 125),Z4124,Z1867⟩⟩⟩,⟨⟨⟨Z184,(R u37 (R u7 Z1962 7) 37),Z3314,Z4146⟩,⟨Z635,Z2268,Z3696,Z635⟩,⟨Z1195,Z2650,Z3923,Z1195⟩,⟨Z1563,(R u57 Z2919 57),(R Z4030 u26 26),Z1563⟩⟩,⟨⟨(R u7 Z339 7),Z2034,Z3384,Z4162⟩,⟨(R u71 Z748 71),Z2365,Z3760,(R u71 Z748 71)⟩,⟨Z1227,Z2667,Z3959,Z1227⟩,⟨(R Z1654 u94 94),(R (R Z3099 u122 122) u123 123),Z4072,(R Z1654 u94 94)⟩⟩,⟨⟨Z479,Z2154,Z3495,Z479⟩,⟨Z798,Z2418,Z3803,Z798⟩,⟨(R u91 Z1424 91),Z2794,(R Z3981 u26 26),(R u91 Z1424 91)⟩,⟨Z1773,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4109 u115 115),Z1773⟩⟩,⟨⟨Z548,Z2250,Z3619,Z548⟩,⟨(R Z1021 u83 83),Z2487,Z3873,(R Z1021 u83 83)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125),Z2863,Z4010,(R (R (R (R Z1495 u85 85) u89 89) u94 94) u125 125)⟩,⟨(R u37 Z1876 37),Z3294,Z4128,(R u37 Z1876 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u101 Z1891 101),Z3300,(R Z4134 u114 114)⟩,⟨(R (R Z572 u28 28) u44 44),Z2257,Z3652,(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1125 u82 82) u85 85),(R Z2564 u49 49),Z3878,(R (R Z1125 u82 82) u85 85)⟩,⟨(R u30 Z1503 30),(R Z2881 u64 64),(R Z4018 u26 26),(R u30 Z1503 30)⟩⟩,⟨⟨Z287,(R u101 (R u71 Z1997 71) 101),Z3322,Z4151⟩,⟨(R u30 Z671 30),(R u101 Z2304 101),Z3713,(R u30 Z671 30)⟩,⟨Z1209,Z2655,Z3941,Z1209⟩,⟨(R u91 Z1585 91),(R u57 Z3002 57),Z4055,(R u91 Z1585 91)⟩⟩,⟨⟨(R u71 Z366 71),Z2057,Z3413,Z4167⟩,⟨Z770,Z2371,Z3775,Z770⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R Z2694 u114 114) u115 115),Z3966,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3104 u122 122),Z4077,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z493,(R (R Z2166 u105 105) u122 122),Z3515,Z493⟩,⟨(R (R Z885 u17 17) u26 26),Z2435,Z3826,(R (R Z885 u17 17) u26 26)⟩,⟨(R u91 Z1430 91),Z2807,(R Z3993 u114 114),(R u91 Z1430 91)⟩,⟨Z1818,(R Z3234 u64 64),Z4114,Z1818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1908 37),Z3304,Z4139⟩,⟨Z581,Z2261,Z3660,Z581⟩,⟨(R u7 Z1139 7),(R Z2615 u49 49),Z3883,(R u7 Z1139 7)⟩,⟨(R u30 Z1516 30),Z2886,(R Z4023 u26 26),(R u30 Z1516 30)⟩⟩,⟨⟨(R u7 Z315 7),Z2022,Z3328,(R Z4155 u114 114)⟩,⟨(R Z702 u94 94),Z2330,Z3719,(R Z702 u94 94)⟩,⟨Z1215,Z2659,Z3951,Z1215⟩,⟨(R u91 Z1592 91),Z3052,(R Z4060 u115 115),(R u91 Z1592 91)⟩⟩,⟨⟨(R u1 Z398 1),Z2117,Z3433,(R u1 Z398 1)⟩,⟨Z777,Z2375,Z3782,Z777⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2753,Z3973,(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z1726,(R u57 Z3118 57),(R Z4091 u114 114),Z1726⟩⟩,⟨⟨(R Z519 u27 27),Z2188,Z3604,(R Z519 u27 27)⟩,⟨Z982,(R (R Z2460 u44 44) u64 64),Z3830,Z982⟩,⟨Z1435,Z2815,Z3997,Z1435⟩,⟨(R Z1843 u44 44),(R (R Z3258 u123 123) u125 125),(R Z4120 u114 114),(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨Z159,(R u101 Z1938 101),Z3308,Z4143⟩,⟨Z598,Z2265,Z3670,Z598⟩,⟨Z1187,Z2647,Z3897,Z1187⟩,⟨Z1556,Z2909,(R Z4027 u26 26),Z1556⟩⟩,⟨⟨(R u71 Z330 71),Z2029,Z3351,(R Z4159 u115 115)⟩,⟨(R u71 Z739 71),Z2356,Z3756,(R u71 Z739 71)⟩,⟨Z1223,Z2663,Z3956,Z1223⟩,⟨(R u30 Z1609 30),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z4067,(R u30 Z1609 30)⟩⟩,⟨⟨Z455,(R (R Z2140 u44 44) u58 58),Z3445,Z455⟩,⟨Z791,Z2392,Z3787,Z791⟩,⟨(R u91 Z1421 91),Z2766,Z3977,(R u91 Z1421 91)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4106,(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z2195 u44 44),Z3616,(R (R Z541 u67 67) u73 73)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2482,Z3861,(R (R Z1017 u82 82) u83 83)⟩,⟨Z1439,Z2829,Z4007,Z1439⟩,⟨Z1869,Z3291,Z4125,Z1869⟩⟩⟩,⟨⟨⟨Z185,(R u37 (R u7 Z1971 7) 37),Z3315,(R Z4147 u114 114)⟩,⟨(R (R Z647 u69 69) u73 73),Z2269,Z3707,(R (R Z647 u69 69) u73 73)⟩,⟨Z1197,Z2651,(R Z3927 u114 114),Z1197⟩,⟨(R u91 Z1580 91),(R u57 Z2921 57),(R Z4031 u26 26),(R u91 Z1580 91)⟩⟩,⟨⟨(R u7 Z340 7),Z2051,Z3385,Z4163⟩,⟨(R u71 Z749 71),Z2366,Z3761,(R u71 Z749 71)⟩,⟨Z1228,Z2690,Z3960,Z1228⟩,⟨(R Z1655 u94 94),(R (R Z3100 u122 122) u123 123),(R Z4073 u114 114),(R Z1655 u94 94)⟩⟩,⟨⟨Z482,Z2156,Z3508,Z482⟩,⟨Z801,Z2420,Z3820,Z801⟩,⟨(R u91 Z1425 91),Z2795,Z3983,(R u91 Z1425 91)⟩,⟨Z1787,Z3211,Z4110,Z1787⟩⟩,⟨⟨Z551,Z2251,Z3620,Z551⟩,⟨(R (R Z1044 u5 5) u17 17),Z2557,Z3874,(R (R Z1044 u5 5) u17 17)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z2866,(R Z4011 u114 114),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u37 Z1879 37),Z3295,Z4129,(R u37 Z1879 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3301,(R Z4135 u115 115)⟩,⟨Z573,Z2258,Z3653,Z573⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z2565 u49 49) u58 58),Z3880,(R (R Z1126 u85 85) u94 94)⟩,⟨(R u30 Z1504 30),(R Z2883 u64 64),(R Z4019 u26 26),(R u30 Z1504 30)⟩⟩,⟨⟨Z293,(R u101 (R u71 Z1999 71) 101),Z3324,Z4152⟩,⟨Z674,(R u101 Z2311 101),Z3715,Z674⟩,⟨Z1210,Z2656,(R Z3942 u26 26),Z1210⟩,⟨(R u91 Z1586 91),(R u57 Z3010 57),Z4057,(R u91 Z1586 91)⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z2067 57),Z3424,(R u71 Z368 71)⟩,⟨Z771,Z2372,Z3776,Z771⟩,⟨(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122),(R (R Z2695 u114 114) u115 115),Z3969,(R (R (R (R Z1339 u82 82) u89 89) u94 94) u122 122)⟩,⟨Z1712,(R u57 Z3106 57),Z4078,Z1712⟩⟩,⟨⟨Z494,(R (R Z2167 u105 105) u122 122),Z3522,Z494⟩,⟨Z924,Z2437,Z3827,Z924⟩,⟨Z1431,Z2808,(R Z3994 u115 115),Z1431⟩,⟨Z1831,(R Z3235 u64 64),Z4115,Z1831⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1909 37),Z3305,Z4140⟩,⟨Z593,Z2262,Z3661,Z593⟩,⟨(R u71 Z1163 71),(R Z2616 u49 49),Z3884,(R u71 Z1163 71)⟩,⟨(R u30 (R Z1525 u26 26) 30),Z2892,(R Z4024 u26 26),(R u30 (R Z1525 u26 26) 30)⟩⟩,⟨⟨(R u7 Z316 7),Z2025,Z3333,(R Z4156 u114 114)⟩,⟨(R u7 Z713 7),Z2340,Z3721,(R u7 Z713 7)⟩,⟨Z1217,Z2660,Z3953,Z1217⟩,⟨(R u91 Z1597 91),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z4061,(R u91 Z1597 91)⟩⟩,⟨⟨Z440,Z2126,Z3434,Z440⟩,⟨Z778,Z2382,Z3783,Z778⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2754,(R Z3974 u114 114),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨Z1728,Z3158,Z4097,Z1728⟩⟩,⟨⟨(R u91 Z525 91),(R Z2191 u44 44),Z3613,(R u91 Z525 91)⟩,⟨(R Z994 u28 28),(R (R Z2461 u44 44) u64 64),Z3831,(R Z994 u28 28)⟩,⟨Z1436,Z2817,Z3998,Z1436⟩,⟨(R Z1844 u44 44),(R (R Z3259 u123 123) u125 125),(R Z4121 u114 114),(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨Z161,(R u101 Z1939 101),Z3309,Z4144⟩,⟨(R Z625 u5 5),Z2266,Z3689,(R Z625 u5 5)⟩,⟨Z1191,Z2648,(R Z3903 u26 26),Z1191⟩,⟨Z1557,Z2910,(R (R Z4028 u26 26) u114 114),Z1557⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2031,Z3359,(R Z4160 u115 115)⟩,⟨(R u71 Z742 71),Z2358,Z3758,(R u71 Z742 71)⟩,⟨Z1224,Z2665,Z3957,Z1224⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z4068,(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z2141 u44 44) u58 58),Z3446,(R Z465 u26 26)⟩,⟨Z795,Z2411,Z3789,Z795⟩,⟨(R u91 Z1422 91),Z2771,Z3979,(R u91 Z1422 91)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4107,(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z546,(R (R Z2217 u105 105) u123 123),Z3617,Z546⟩,⟨(R (R Z1018 u82 82) u83 83),Z2483,Z3866,(R (R Z1018 u82 82) u83 83)⟩,⟨Z1440,(R (R Z2855 u115 115) u117 117),Z4008,Z1440⟩,⟨(R u37 Z1873 37),Z3292,Z4126,(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨Z186,(R u37 (R u7 Z1973 7) 37),Z3318,(R Z4148 u115 115)⟩,⟨(R (R Z651 u69 69) u73 73),Z2270,Z3708,(R (R Z651 u69 69) u73 73)⟩,⟨Z1199,Z2652,Z3933,Z1199⟩,⟨Z1581,(R u57 Z2924 57),(R Z4032 u26 26),Z1581⟩⟩,⟨⟨(R u7 Z341 7),Z2054,Z3386,Z4164⟩,⟨(R u71 Z751 71),Z2367,Z3762,(R u71 Z751 71)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u94 94),Z2691,Z3961,(R (R (R Z1335 u82 82) u89 89) u94 94)⟩,⟨Z1657,(R (R Z3101 u122 122) u123 123),(R Z4074 u115 115),Z1657⟩⟩,⟨⟨Z485,Z2161,Z3509,Z485⟩,⟨Z802,Z2432,Z3823,Z802⟩,⟨(R u91 Z1427 91),Z2799,Z3984,(R u91 Z1427 91)⟩,⟨Z1791,Z3231,Z4111,Z1791⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2252,Z3642,(R (R Z569 u28 28) u44 44)⟩,⟨(R u30 Z1087 30),Z2560,Z3875,(R u30 Z1087 30)⟩,⟨(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125),Z2869,(R Z4012 u115 115),(R (R (R (R Z1498 u85 85) u89 89) u94 94) u125 125)⟩,⟨(R u37 Z1880 37),Z3296,Z4130,(R u37 Z1880 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1906 37),Z3302,Z4136⟩,⟨Z576,Z2259,Z3654,Z576⟩,⟨(R (R (R Z1127 u82 82) u85 85) u94 94),(R (R Z2566 u49 49) u58 58),Z3881,(R (R (R Z1127 u82 82) u85 85) u94 94)⟩,⟨(R u30 Z1514 30),(R Z2884 u64 64),(R Z4020 u26 26),(R u30 Z1514 30)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u101 (R u71 Z2000 71) 101),Z3325,(R (R Z4153 u114 114) u115 115)⟩,⟨Z696,(R (R Z2325 u105 105) u125 125),Z3716,Z696⟩,⟨Z1212,Z2657,Z3944,Z1212⟩,⟨(R u91 Z1590 91),(R u57 Z3011 57),Z4058,(R u91 Z1590 91)⟩⟩,⟨⟨Z386,(R u57 Z2070 57),Z3425,Z386⟩,⟨Z774,Z2373,Z3778,Z774⟩,⟨(R u91 (R (R Z1388 u83 83) u89 89) 91),(R (R Z2696 u114 114) u115 115),Z3970,(R u91 (R (R Z1388 u83 83) u89 89) 91)⟩,⟨Z1723,(R u57 Z3116 57),Z4085,Z1723⟩⟩,⟨⟨Z497,(R (R Z2168 u105 105) u122 122),Z3599,Z497⟩,⟨Z970,(R (R Z2456 u44 44) u64 64),Z3828,Z970⟩,⟨Z1433,Z2811,Z3995,Z1433⟩,⟨(R Z1839 u44 44),(R Z3236 u64 64),Z4116,(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨Z155,(R u101 Z1936 101),Z3306,(R Z4141 u114 114)⟩,⟨Z595,Z2263,Z3663,Z595⟩,⟨(R u71 Z1175 71),(R Z2618 u49 49),Z3885,(R u71 Z1175 71)⟩,⟨Z1553,Z2903,(R Z4025 u26 26),Z1553⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2026,Z3337,(R Z4157 u114 114)⟩,⟨(R u7 Z722 7),Z2341,Z3722,(R u7 Z722 7)⟩,⟨Z1220,Z2661,(R Z3954 u114 114),Z1220⟩,⟨(R u91 Z1598 91),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z4062,(R u91 Z1598 91)⟩⟩,⟨⟨Z444,Z2135,Z3436,Z444⟩,⟨Z787,Z2385,Z3784,Z787⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2764,(R Z3975 u115 115),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨Z1729,(R (R Z3179 u58 58) u64 64),Z4103,Z1729⟩⟩,⟨⟨(R u91 Z529 91),(R Z2193 u44 44),Z3614,(R u91 Z529 91)⟩,⟨(R Z995 u28 28),Z2462,Z3832,(R Z995 u28 28)⟩,⟨Z1437,Z2821,(R Z3999 u26 26),Z1437⟩,⟨Z1866,(R (R Z3260 u123 123) u125 125),(R Z4123 u115 115),Z1866⟩⟩⟩,⟨⟨⟨Z164,(R u101 Z1940 101),Z3310,Z4145⟩,⟨Z628,Z2267,Z3690,Z628⟩,⟨Z1193,Z2649,Z3921,Z1193⟩,⟨Z1562,Z2911,(R (R Z4029 u26 26) u115 115),Z1562⟩⟩,⟨⟨Z334,Z2033,Z3382,(R Z4161 u115 115)⟩,⟨(R u71 Z745 71),Z2361,Z3759,(R u71 Z745 71)⟩,⟨Z1225,Z2666,Z3958,Z1225⟩,⟨Z1641,Z3095,Z4071,Z1641⟩⟩,⟨⟨Z478,(R (R Z2143 u44 44) u58 58),Z3458,Z478⟩,⟨Z797,Z2414,Z3791,Z797⟩,⟨(R u91 Z1423 91),Z2793,Z3980,(R u91 Z1423 91)⟩,⟨Z1765,(R (R Z3208 u94 94) u125 125),(R Z4108 u114 114),Z1765⟩⟩,⟨⟨Z547,(R (R Z2220 u105 105) u123 123),Z3618,Z547⟩,⟨(R (R Z1020 u82 82) u83 83),Z2486,Z3868,(R (R Z1020 u82 82) u83 83)⟩,⟨Z1447,Z2859,Z4009,Z1447⟩,⟨(R u37 Z1874 37),Z3293,Z4127,(R u37 Z1874 37)⟩⟩⟩,⟨⟨⟨Z187,(R u37 (R u7 Z1974 7) 37),Z3319,Z4149⟩,⟨Z652,Z2271,Z3710,Z652⟩,⟨Z1200,Z2653,Z3939,Z1200⟩,⟨Z1582,(R u57 Z3000 57),(R Z4033 u26 26),Z1582⟩⟩,⟨⟨(R u7 Z344 7),Z2055,Z3388,Z4165⟩,⟨Z758,Z2368,Z3763,Z758⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122),Z2692,(R Z3962 u26 26),(R (R (R (R Z1336 u82 82) u89 89) u94 94) u122 122)⟩,⟨(R Z1658 u94 94),(R (R Z3102 u122 122) u123 123),Z4075,(R Z1658 u94 94)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z2164 u105 105) u122 122),Z3510,(R (R Z487 u66 66) u73 73)⟩,⟨Z877,Z2433,Z3824,Z877⟩,⟨(R u91 Z1428 91),(R (R Z2802 u114 114) u117 117),Z3988,(R u91 Z1428 91)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z3232 u64 64),Z4112,(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z2253,Z3645,(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1123 u82 82) u85 85) u94 94),(R (R Z2562 u49 49) u58 58),Z3876,(R (R (R Z1123 u82 82) u85 85) u94 94)⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),Z2878,Z4013,(R (R (R Z1499 u85 85) u89 89) u125 125)⟩,⟨(R u37 Z1883 37),Z3297,Z4132,(R u37 Z1883 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
