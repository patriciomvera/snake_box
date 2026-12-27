import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1954953 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132504104607913) (lf 7181492323) (lf 3457353)) (node (lf 14027071633) (lf 140200686117051) (lf 8855486620552901755048) (lf 1409159)) (node (lf 14832345243) (lf 1679555) (lf 974931) (lf 139649252048936)) (node (lf 30239724216359) (lf 1540295949250248726) (lf 141304224751809) (lf 125357748158536))) (node (node (lf 11074117765) (lf 1351829) (lf 128108474179749) (lf 3424599)) (node (lf 10537312403) (lf 35738356228145) (lf 132507057823917) (lf 16107233392)) (node (lf 1318945) (lf 15906480325) (lf 7852564565) (lf 17047060606)) (node (lf 26940786663461) (lf 14967070931) (lf 3350935) (lf 16913170516))) (node (node (lf 40133852209157) (lf 35737953558569) (lf 1044962122311188646) (lf 3506533)) (node (lf 3691175955) (lf 1728707) (lf 69826438291503) (lf 131951596797976)) (node (lf 8265006124671624773776) (lf 53331750363153) (lf 17114816731) (lf 105565599039546)) (node (lf 1044931881915957412) (lf 139103053717661) (lf 3522841) (lf 16644964464))) (node (node (lf 112710479126669) (lf 2072769) (lf 128108608659625) (lf 3473779)) (node (lf 10330428900450345582600) (lf 1035941177349128326) (lf 132507192107241) (lf 131951865233436)) (node (lf 95119098552483) (lf 1744981) (lf 140204578824383) (lf 139650862661696)) (node (lf 12819226791) (lf 1144036915530023070) (lf 3473719) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 3959873587) (lf 15772475619) (lf 3244363)) (node (lf 10403111059) (lf 140200686117039) (lf 16040943843) (lf 12886007872)) (node (lf 14832345229) (lf 1925315) (lf 1007667) (lf 1409091)) (node (lf 56628540203047) (lf 16711852233) (lf 141303956250849) (lf 16913072200))) (node (node (lf 13221798021) (lf 93696104730989123407855654) (lf 1062975421309026468) (lf 3318163)) (node (lf 117108257235077) (lf 1441187619047669792) (lf 130307497500845) (lf 17046757502)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 974951) (lf 13087719478)) (node (lf 89464347826474012186542088) (lf 53332555817045) (lf 3547567) (lf 131956428636256))) (node (node (lf 40134926082057) (lf 34638576115739) (lf 62129454243941) (lf 3457383)) (node (lf 100615985488019) (lf 55531042054213) (lf 140203907735727) (lf 92369446043676)) (node (lf 2885984291) (lf 132505178579145) (lf 17249050845) (lf 123157785346106)) (node (lf 837765199746654370) (lf 9298167940976408625308) (lf 3391773) (lf 17047683198))) (node (node (lf 1187975) (lf 2072733) (lf 136904835915977) (lf 3219847)) (node (lf 10268893321) (lf 44535120437257) (lf 132506789224625) (lf 11544100904)) (node (lf 15369281699) (lf 12544200348022960848916) (lf 1153061708313116862) (lf 14228676692)) (node (lf 62125695688745) (lf 12986944728738600452128) (lf 3522875) (lf 62125695688745)))) (node (node (node (lf 1597587) (lf 1532083) (lf 1876069) (lf 3375445)) (node (lf 15944596496403) (lf 140200551866551) (lf 62129722712165) (lf 13422878792)) (node (lf 86441664369572614550798358) (lf 5436448837) (lf 111830139851395718072385586) (lf 1695916)) (node (lf 127005338443943) (lf 16711950489) (lf 9482770506747171700960) (lf 16107823216))) (node (node (lf 188423) (lf 93696104730988573316399126) (lf 108203214782563847118798886) (lf 3473761)) (node (lf 14295408773) (lf 12953575601) (lf 9298240007367613317292) (lf 100065759117336)) (node (lf 53330676293649) (lf 1712335) (lf 17181909224) (lf 116560447045686)) (node (lf 92919941079177) (lf 53332555702301) (lf 3162383) (lf 131956697071716))) (node (node (lf 92919001391241) (lf 16845889723) (lf 62129454243881) (lf 3285391)) (node (lf 31337759301653) (lf 125908377247941) (lf 9372026984762365821102) (lf 105563585773596)) (node (lf 15235063971) (lf 8855446076609906966728) (lf 14093884496544902529086) (lf 109964048269376)) (node (lf 11611185293) (lf 8523620447) (lf 3260711) (lf 11611185293))) (node (node (lf 1433735) (lf 35738356244527) (lf 136904835899593) (lf 3408255)) (node (lf 10404368998033204142098) (lf 12101532530700077006856) (lf 9445818464106941382832) (lf 109962437656616)) (node (lf 15369314469) (lf 14832804051) (lf 141304359002337) (lf 15436636262)) (node (lf 97318524526761) (lf 15101321437) (lf 3440961) (lf 97318524526761)))) (node (node (node (lf 10000343173) (lf 12282388643) (lf 107598678058756990325784612) (lf 3490133)) (node (lf 46731190542357) (lf 140200551833759) (lf 130307900350637) (lf 15033171975)) (node (lf 10671579287) (lf 6241755205) (lf 1859795) (lf 15436447846)) (node (lf 6715398561535624495238) (lf 136354475868312) (lf 3227907) (lf 125358553464916))) (node (node (lf 1368199) (lf 104465887019174) (lf 131407277777063) (lf 3375461)) (node (lf 1677910035) (lf 1597507) (lf 69826572574823) (lf 109961363914776)) (node (lf 88521223381137) (lf 1712209) (lf 8523833403) (lf 131953610063926)) (node (lf 128104447402121) (lf 123709890928797) (lf 3408153) (lf 131956831289446))) (node (node (lf 7379454317793297612932) (lf 1532061) (lf 57731139051561) (lf 3482023)) (node (lf 10330320810210796666888) (lf 8412634141899923931268) (lf 62129856946225) (lf 10469629980)) (node (lf 1351717) (lf 679955) (lf 141304358985967) (lf 126456722931776)) (node (lf 7449468967) (lf 8523603999) (lf 3506473) (lf 7449468967))) (node (node (lf 5435957257) (lf 69823350956087) (lf 136905372803241) (lf 10201653272)) (node (lf 1286173) (lf 15638012101) (lf 958563) (lf 126455112319016)) (node (lf 15369281669) (lf 14295802005) (lf 141304358969537) (lf 2064579)) (node (lf 106114751766697) (lf 15101206689) (lf 3547567) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 15504023779) (lf 3490121)) (node (lf 7674638256168252833928) (lf 106115691372719) (lf 7181459499) (lf 12214255623)) (node (lf 10805813389) (lf 1794253) (lf 974899) (lf 12215222326)) (node (lf 56628003282983) (lf 1540295950055555094) (lf 141304224686305) (lf 126457259802696))) (node (node (lf 13221601413) (lf 11946721428) (lf 1062977070778040516) (lf 3473751)) (node (lf 14295408787) (lf 35737953509409) (lf 139104396091597) (lf 2031751)) (node (lf 53330676293663) (lf 13758931085) (lf 8523800679) (lf 102266795671606)) (node (lf 22542605918217) (lf 16846151899) (lf 3449251) (lf 139652204838996))) (node (node (lf 22541666230281) (lf 35737953558553) (lf 1071984270166769830) (lf 3359079)) (node (lf 3691241495) (lf 1859779) (lf 110620845065368920025317422) (lf 16644243480)) (node (lf 8265006124671624741008) (lf 62127843385361) (lf 17114816699) (lf 13087752250)) (node (lf 1044928033423917192) (lf 8265136760400524181660) (lf 3244315) (lf 16913399920))) (node (node (lf 112711552868493) (lf 16980123805) (lf 136905372803303) (lf 3539315)) (node (lf 10268893333) (lf 1646665) (lf 141303419363565) (lf 16644276252)) (node (lf 11342749859) (lf 46734814781461) (lf 1153061709118554334) (lf 13423370312)) (node (lf 16040452263) (lf 1843297) (lf 3506487) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 3691405347) (lf 15504007331) (lf 3342667)) (node (lf 14161207443) (lf 140200686117023) (lf 16846282987) (lf 1597447)) (node (lf 8117288054694580748428) (lf 1925339) (lf 811091) (lf 1597612)) (node (lf 88859811084653856798556166) (lf 14295834777) (lf 141303956250817) (lf 139651399532616))) (node (node (lf 7231862348606289805445) (lf 93696104730989123407855638) (lf 1062977070777794724) (lf 3375457)) (node (lf 14295441557) (lf 1441187619047604256) (lf 139104127393965) (lf 85772107743256)) (node (lf 53330676293661) (lf 663631) (lf 7986798647) (lf 109963377180726)) (node (lf 89464347826477860678582280) (lf 51133398294557) (lf 3383707) (lf 16913268832))) (node (node (lf 92918464454789) (lf 67624193450011) (lf 57731273498697) (lf 3506535)) (node (lf 711652314142883974) (lf 55531042021381) (lf 140203773485287) (lf 11544002588)) (node (lf 2886000675) (lf 132506252353741) (lf 1153060609606910172) (lf 125356808634426)) (node (lf 11879686309) (lf 1826911) (lf 3522845) (lf 17047715966))) (node (node (lf 1302673) (lf 1135012671697289372) (lf 136904835915945) (lf 3416479)) (node (lf 720660063086346376) (lf 12101532530700077023300) (lf 9445818464107210014928) (lf 100066832859176)) (node (lf 11611218085) (lf 12544308438262509879316) (lf 1148555359906676926) (lf 15033172035)) (node (lf 62126769446959) (lf 1585320401457348640) (lf 3350935) (lf 62126769446959)))) (node (node (node (lf 1597603) (lf 1466531) (lf 64328745918501) (lf 3391829)) (node (lf 46730922074131) (lf 140200551866543) (lf 62129722662989) (lf 1105999)) (node (lf 10805829783) (lf 6241787981) (lf 2056419) (lf 14228488276)) (node (lf 127005875314855) (lf 16711753881) (lf 9482770506746634698944) (lf 2064463))) (node (node (lf 319495) (lf 100617327796375) (lf 108203214755541699262988326) (lf 3490145)) (node (lf 7822122132367603810436) (lf 17248559295) (lf 1957999) (lf 102264782405656)) (node (lf 88521357631641) (lf 1695943) (lf 2056315) (lf 123157516910646)) (node (lf 128104447402149) (lf 139103322218715) (lf 3211535) (lf 16644866148))) (node (node (lf 110512261177481) (lf 1581243) (lf 57731273269289) (lf 3375473)) (node (lf 31338296188951) (lf 125907840311429) (lf 9372022478413690945710) (lf 10469531676)) (node (lf 11476983971) (lf 696403) (lf 14093884496544902398014) (lf 116561118134336)) (node (lf 15906218125) (lf 6510338079) (lf 3408169) (lf 15906218125))) (node (node (lf 1433759) (lf 69823350956091) (lf 136904835899561) (lf 3441023)) (node (lf 87421711769747) (lf 13490512069) (lf 9445818463007429755056) (lf 116559507521576)) (node (lf 125905424130181) (lf 14295916693) (lf 141304359002305) (lf 16107724912)) (node (lf 132503030849709) (lf 15101321425) (lf 3473729) (lf 132503030849709)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 128108474425509) (lf 3539285)) (node (lf 46731190509573) (lf 7084410014100092207262) (lf 139104127639725) (lf 15033491552)) (node (lf 12819095703) (lf 7315497029) (lf 1859763) (lf 16107536496)) (node (lf 8486285992611741450374) (lf 1794139) (lf 3252619) (lf 126458065109076))) (node (node (lf 1630343) (lf 104465887019158) (lf 131407143526599) (lf 3391845)) (node (lf 30238650343447) (lf 565315) (lf 62129856897071) (lf 116558433779736)) (node (lf 123705863938193) (lf 62127843418185) (lf 17114833147) (lf 16644489270)) (node (lf 128104984289445) (lf 139103322218701) (lf 3424537) (lf 16644882534))) (node (node (lf 1207006482650996740) (lf 2072763) (lf 62129453998121) (lf 3506545)) (node (lf 10330428900450345598996) (lf 1630279) (lf 13577312605488510992432) (lf 116558702215196)) (node (lf 55528088969251) (lf 14698586323) (lf 141304358985919) (lf 131954281152576)) (node (lf 11879702695) (lf 140202833862875) (lf 3522857) (lf 11879702695))) (node (node (lf 10805715081) (lf 69823350956079) (lf 132506789159081) (lf 10470088732)) (node (lf 10478164982626875818004) (lf 13490495625) (lf 958547) (lf 131952670539816)) (node (lf 8412490009117514285188) (lf 990909030104334484) (lf 141304358772929) (lf 17047249022)) (node (lf 97318390276241) (lf 9445746397716005126304) (lf 3375433) (lf 97318390276241))))) (node (node (node (node (lf 1204357) (lf 8855301943827497320592) (lf 15772459235) (lf 3539273)) (node (lf 10134659219) (lf 106115691372703) (lf 16040960235) (lf 12214919222)) (node (lf 14832378013) (lf 1925325) (lf 1007715) (lf 12483657786)) (node (lf 56628540153895) (lf 16711950549) (lf 141304224686273) (lf 131954818023496))) (node (node (lf 11074183301) (lf 1499191) (lf 1062977070778040484) (lf 3490135)) (node (lf 10537345173) (lf 11806208975238511067168) (lf 132507057627309) (lf 2064391)) (node (lf 35736342732825) (lf 15906611405) (lf 1040503) (lf 105565330604086)) (node (lf 89462576903014139050622984) (lf 9224371956933029675162) (lf 3482023) (lf 125359358771296))) (node (node (lf 40133852274697) (lf 31339772715033) (lf 1071983720075411622) (lf 3408231)) (node (lf 100615582834835) (lf 1613893) (lf 140203907735787) (lf 16912678936)) (node (lf 8265006124671490523280) (lf 62128917192721) (lf 16846119099) (lf 109963645616186)) (node (lf 1044931881915957384) (lf 9298167940976811344028) (lf 3277083) (lf 139654083887216))) (node (node (lf 918828892453707908) (lf 1417373) (lf 132506789404873) (lf 3449251)) (node (lf 88520954929289) (lf 44535120453701) (lf 132507192107185) (lf 16912711708)) (node (lf 125905424130211) (lf 51132995510293) (lf 1153061709118554302) (lf 1597519)) (node (lf 16040583343) (lf 53332690051153) (lf 3522871) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 3691405331) (lf 15772442787) (lf 3178833)) (node (lf 7748434236364146507923) (lf 105015911309487) (lf 9224444023324234498218) (lf 1105987)) (node (lf 4228112411) (lf 1053962173398220994) (lf 811059) (lf 13423181896)) (node (lf 100616656707747) (lf 16711852185) (lf 141303956119745) (lf 14227767375))) (node (node (lf 1105927) (lf 93696104703966975552176150) (lf 1892455) (lf 3408225)) (node (lf 10537312389) (lf 11806208975238511067168) (lf 9298240007368016167084) (lf 92369177608216)) (node (lf 53328528744465) (lf 778319) (lf 974903) (lf 12214460470)) (node (lf 89464347826477860678565896) (lf 53332555767885) (lf 3195149) (lf 139653010145376))) (node (node (lf 92919001325701) (lf 11585104751532957909034) (lf 57731273498665) (lf 3539303)) (node (lf 819742003801809030) (lf 117111747322053) (lf 140203773452463) (lf 100066027552796)) (node (lf 11208532131) (lf 132505178546321) (lf 2089087) (lf 16912957498)) (node (lf 11879686285) (lf 6510338139) (lf 3440927) (lf 11879686285))) (node (node (lf 1433745) (lf 1564735) (lf 128108608430249) (lf 3359103)) (node (lf 32437673631771) (lf 12101532526851584983048) (lf 8892402629997261095088) (lf 105564391079976)) (node (lf 95119098552453) (lf 12544308434414017740820) (lf 141304359002361) (lf 15033983072)) (node (lf 62126769446953) (lf 1585320401457250336) (lf 3375425) (lf 62126769446953)))) (node (node (node (lf 873787397950718084) (lf 1466515) (lf 59930162274341) (lf 3424597)) (node (lf 46731190509587) (lf 140200551866527) (lf 132507057873125) (lf 1695879)) (node (lf 12819112095) (lf 7315529805) (lf 2056403) (lf 15033794656)) (node (lf 127005875298467) (lf 136354475966664) (lf 9482761497348356702400) (lf 2064591))) (node (node (lf 1122439) (lf 105015642742935) (lf 108203214782563847118569510) (lf 3514795)) (node (lf 1237015) (lf 141300197744817) (lf 62129856929895) (lf 105563317338136)) (node (lf 123705863954589) (lf 1827023) (lf 8523833451) (lf 125356540198966)) (node (lf 97318121824393) (lf 139103053766869) (lf 3326223) (lf 16913301604))) (node (node (lf 110512261243017) (lf 16980123835) (lf 62129454227529) (lf 3441009)) (node (lf 31337759301641) (lf 125908377182341) (lf 1974385) (lf 13087506460)) (node (lf 12013854883) (lf 6107603027) (lf 14093884496544365527102) (lf 123158187999296)) (node (lf 8707655931444491223180) (lf 69825498701855) (lf 3424553) (lf 8707655931444491223180))) (node (node (lf 927837191354318982) (lf 35738356211759) (lf 128108474212521) (lf 3506559)) (node (lf 981886983952629915) (lf 14027399367) (lf 974965) (lf 123156577386536)) (node (lf 11611185285) (lf 14832804037) (lf 141304358969585) (lf 2031811)) (node (lf 106114751783081) (lf 15101321377) (lf 3506497) (lf 106114751783081)))) (node (node (node (lf 13221568645) (lf 1466533) (lf 125909316706469) (lf 3359063)) (node (lf 10268876947) (lf 9371810785588751483038) (lf 139104396091621) (lf 15301927012)) (node (lf 14966579351) (lf 14027432133) (lf 1728691) (lf 2031788)) (node (lf 8486322024707295297670) (lf 6376087579) (lf 3293443) (lf 131955623329876))) (node (node (lf 1122313) (lf 100617260679318) (lf 1071984270166999238) (lf 3424613)) (node (lf 2080579607) (lf 1614019) (lf 69826572574767) (lf 123155503644696)) (node (lf 106113677861009) (lf 62128917192781) (lf 16980599003) (lf 16912924726)) (node (lf 128104447385737) (lf 123709890863261) (lf 3473689) (lf 16913317990))) (node (node (lf 86321394720901) (lf 1581229) (lf 132506789404901) (lf 3359091)) (node (lf 10330428896601853558792) (lf 6912811079) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 55528088969221) (lf 14295916691) (lf 141304358887615) (lf 16644571200)) (node (lf 12819243183) (lf 140202833862815) (lf 3359031) (lf 12819243183))) (node (node (lf 11879456905) (lf 34638576148511) (lf 136904835670185) (lf 11275395112)) (node (lf 10478164982626875768844) (lf 8560226109437932765320) (lf 958515) (lf 16644374568)) (node (lf 1368103) (lf 1540295950055653446) (lf 141304224751857) (lf 116561655005256)) (node (lf 132503030833297) (lf 1859683) (lf 3408201) (lf 132503030833297))))) (node (node (node (node (lf 1335429) (lf 1466419) (lf 15369789603) (lf 3195211)) (node (lf 14161191059) (lf 140200686117047) (lf 15906726115) (lf 12483354682)) (node (lf 10537312397) (lf 1794243) (lf 1007699) (lf 12886310976)) (node (lf 56628540137507) (lf 15101239449) (lf 141304224555201) (lf 16644636744))) (node (node (lf 13221666949) (lf 93694038668630720082395158) (lf 1044961022799544484) (lf 3539287)) (node (lf 10268876933) (lf 1441187619047669808) (lf 139104127590573) (lf 2064519)) (node (lf 53328528777241) (lf 14832738445) (lf 8523800631) (lf 12214362166)) (node (lf 89464347826477860678582308) (lf 1810525) (lf 3514795) (lf 126458870415456))) (node (node (lf 40134926016521) (lf 35737953443865) (lf 1908841) (lf 3424615)) (node (lf 100615985504407) (lf 46734412161093) (lf 140203907735783) (lf 139648178307096)) (node (lf 1335331) (lf 101553901283135817486237712) (lf 17249050861) (lf 13893058618)) (node (lf 1044931881915941000) (lf 9298167940976811278492) (lf 3326235) (lf 2064632))) (node (node (lf 9961593105864873607174) (lf 2072749) (lf 132506789404841) (lf 3187075)) (node (lf 10805780631) (lf 57729796874311) (lf 141303419363505) (lf 139648446742556)) (node (lf 11611185315) (lf 12544308438262509879364) (lf 1153061709118423230) (lf 14227767363)) (node (lf 1450033) (lf 1585320401457348688) (lf 3359035) (lf 1450033)))) (node (node (node (lf 1335443) (lf 1499315) (lf 8634112179769926238370) (lf 3211601)) (node (lf 1220629) (lf 105015911309471) (lf 1941613) (lf 1597575)) (node (lf 4228112407) (lf 1679437) (lf 679987) (lf 1409103)) (node (lf 100617059377319) (lf 16711950537) (lf 141303419248833) (lf 14228774996))) (node (node (lf 73735) (lf 93696104730989123407757334) (lf 108203214782563847118798918) (lf 3440993)) (node (lf 14295474325) (lf 1441187618644951072) (lf 9298240007368015970476) (lf 11543969816)) (node (lf 53330676293657) (lf 909391) (lf 17249018089) (lf 13893025846)) (node (lf 97318121824421) (lf 53332555767837) (lf 3244301) (lf 126459138850916))) (node (node (lf 110512261111941) (lf 11585104751532957909018) (lf 62129454243913) (lf 3211631)) (node (lf 1253401) (lf 125907571875973) (lf 8855513644349823500462) (lf 102265050841116)) (node (lf 12013838499) (lf 132506252353681) (lf 14093884496544902529118) (lf 13087801408)) (node (lf 15906250925) (lf 69825498701915) (lf 3309861) (lf 15906250925))) (node (node (lf 1302663) (lf 35738356244535) (lf 136905372803301) (lf 3383707)) (node (lf 32437539397651) (lf 12101532530700077023240) (lf 9445818464107209818288) (lf 13087604776)) (node (lf 11342749829) (lf 12544308438262509764628) (lf 141304359002353) (lf 15302418532)) (node (lf 62126769446929) (lf 1585320401323032608) (lf 3408193) (lf 62126769446929)))) (node (node (node (lf 4630618117) (lf 12550856883) (lf 107598678076773038304280644) (lf 3473749)) (node (lf 15944596496389) (lf 140200551833775) (lf 139104127639781) (lf 14228185172)) (node (lf 14966595743) (lf 5436448781) (lf 2056371) (lf 15302230116)) (node (lf 127005875364007) (lf 123159531028632) (lf 3195139) (lf 123159530176596))) (node (node (lf 1237127) (lf 855784546461073558) (lf 131407277777123) (lf 3539297)) (node (lf 30238247673875) (lf 1153027620231053472) (lf 69826572574827) (lf 13087473688)) (node (lf 106113677910169) (lf 1958095) (lf 8523833435) (lf 126456051843126)) (node (lf 128104984289447) (lf 121510733455517) (lf 3375385) (lf 139653278580836))) (node (node (lf 7379382255801213173892) (lf 1532077) (lf 62129454227497) (lf 3457393)) (node (lf 84626873552489231146975240) (lf 7822338331541218279556) (lf 62129856946257) (lf 109961632350236)) (node (lf 15235080355) (lf 5704933395) (lf 14093884494345342271550) (lf 125357211287616)) (node (lf 7449485359) (lf 8523604059) (lf 3457321) (lf 7449485359))) (node (node (lf 1187857) (lf 35738356211743) (lf 136905372803273) (lf 3539327)) (node (lf 981886983952621714) (lf 13490512009) (lf 1007733) (lf 125355600674856)) (node (lf 15369347237) (lf 14832803989) (lf 141304358969569) (lf 2064451)) (node (lf 132503030849705) (lf 17248821469) (lf 3522881) (lf 132503030849705)))) (node (node (node (lf 10000375941) (lf 1466517) (lf 130307766132901) (lf 3408215)) (node (lf 117108257235091) (lf 1581121) (lf 132507057823949) (lf 15436144742)) (node (lf 14966841503) (lf 14832771277) (lf 137454121795762) (lf 2064556)) (node (lf 1384489) (lf 14967087323) (lf 3326211) (lf 16644735060))) (node (node (lf 22541666164741) (lf 104465886920854) (lf 1071984270166999206) (lf 3457381)) (node (lf 3691192343) (lf 1630403) (lf 69826438324271) (lf 126454038577176)) (node (lf 8265006124671624773784) (lf 62128917192777) (lf 17114816747) (lf 139650191573046)) (node (lf 792726454291169416) (lf 121510330736797) (lf 3490073) (lf 139653412798566))) (node (node (lf 95117487743109) (lf 1581213) (lf 136904835916005) (lf 3424627)) (node (lf 10330428900450345598984) (lf 927851487757353094) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 1315106069256880132) (lf 981901281160872082) (lf 141304358756543) (lf 16913006656)) (node (lf 16040468655) (lf 1008928926708908190) (lf 3424567) (lf 16040468655))) (node (node (lf 11879587985) (lf 69823216705591) (lf 9150666052579048063176) (lf 1409031)) (node (lf 10805813403) (lf 12175328519692063703106) (lf 1007735) (lf 16912810024)) (node (lf 30239321546787) (lf 1540295950055653398) (lf 141304224751841) (lf 123158724870216)) (node (lf 106114751733905) (lf 6913040483) (lf 3424585) (lf 106114751733905))))))
set_option maxRecDepth 524288 in
private def p1954953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafe15f801485730ae400a42c185820052180c30100290af615e801485870b0c00a459f8bd6167a2e3c5eb0b8d00063148000852b19a414a45978cd2165a2d6c6690b59019e33380668bb717e42ed459d8cca16722ffc6650bfd189631a86248c0718d430146498cb2195a300c6590c91173632c86008a23198428845b18cc614422cec65f0a2104462e6811080cf16c403340018b3a00022cfc59f00011976290865c803b002400e466f8a4221f2327c52d0f990bfe19782fe8c0f148445543518a561f3a09fc2bf027d0d1e1048850831700cc0c5432b86560d1a16bc2bd05ad015e01a805686630cc41a840cb806e032a066c0370199066e01c819a899f0cdc2674199807206620cec03903390d7e160835e85b30af416c44d1866e13420a8c2c302a1103e161840e87c30cd41f043df866a0f7a170c2bf05c10b7e15f82de89a70cdc2694059806a01622bdc2870af60ada2f4c353017e0dfa2cbc5970001179e1e5856a8b8717e42f445b58cde179a2ccc07f106d07f633785b483e707f40f98074898703c400085990b850bfe17f84c30c0e19a432746878a2e159a1ecc7470d0d0f5e1ec83d710410d8e1b18366919f0f9c172837c919b12cc26e4557898e155c45c446588ca131c27843638a160d8c20c48cb866e0ccc22148c9816a1552424c23b0472031c42448c789661542142c285050601d2419c1ff1065122e2b48567066e145c24582390326133a462c297053201d2461c051010523060ff8074917f0d4c1c043c9803603aa1e2c3c906060f1242dc04f10b51a1e3438074917b02d416d8380917702d41c048b9898e10f245bc2eb06fa18742fd48b5817e049c1bf862187d6168e2d186208a3b147411148b388d614c2305c60b05fd16ae2d5889e9163037c42c82ae915f0d041774835847a08ec0f08834846f08dc0d88222915b18bc1f748ab86a60b241b6863f082d22a6121826f04120a943f4c7e9113d229e283836a914b05f411e482b859220aa451c58b0fc522860c6881e913f02fc296822a913b11cc21345c185ba10ca2ddc6650b7516a62d485c08b6716cc033489b85ba0ffc21748998be2177c43145d78a761fd22d2c5a50bad225e3ee82aa912b064c11c48938b0214c22eac6650ba9224622e842490ef026443b488f84da08ea446c57d0fc5222e2bf87ac8fc31f842ea4889867e0fba304c60905fd221e09282a8905f20bc43c48858bae19642de47f584ce1c82309c7f50c25220e13486e690570ffc20b465d87fe0d4c294836d10561844337865c910304bc06d486d811221b243fc3af10f121f620c850b06d921ee164883090f30b241b44877824e21d602480e088c311842124873875e1eb2072c0e5037d21c623d84f290df063411c486d823203da2dfc6350b7d0b3e167842690d708f411c80b504da21a606d8867854a21663f085ba803b21640b9801c90cb083c11e401d838610942138321003a0b5a431c52b030a08a23fbc5090a061fda430c46f0b1614c230ec66f0c39217e09e81ff056d2176239885b82e6070a42cc17305aa109a42bc0c700e92106245851e83ef07dc03a45578a261592236c53b1081051625c83d109fd04fe170846d05bd01ae09f806b028915561a9837e89ff155c27f855490ab14e412648538a0614242a946158cca1852428c52704fe08aa14ac60705fd0a3e147807485270a4c14a8074909f0f442a9484d852208ea144c289051601d2425c1c5029a071a424c18f00e919ae0b281c2894f05dc25384248b9319ac2e44847853208ea422c1930385210e29d854a9083131c2b247ed8fda106241fc18d043208f241ec2870ac918fe31f86590c2d20ee0c78283047d20e60c68219046d20de0ee8835822a01d22e5c5a90b9520ce0fa80748c7719ac31d45a38b4618ba418c35306d920be1f78805900a184a416c1f902d606fa3b4c769002920ae1a985210a210e2e1c9838b0f3d1e3e34b878f00e920a61ae808c8fab1d8c34887d48c7b199431e47438e861a1c00a4651840207122e8c6510ba11fde3fb82a6904f19b41554825901e18aa2eec5dd0cde16da411c4bb096a208603382ff0b6619a4303481f847208f408d80ca8b5716ac2ee481d8fba0aba40dc46f0a61206622f8530902f1fac3c4481587d6204e2fa86338c6a18ca402c66b0c591fde2a8866d8fee19b22fbc5f7100a154a323c6650c8d17962d485e490230ebc09583ea901f19bc336480d848e0ab22d5c5ab0bda0aa2405c6470cca19ca404c20f0475201e09282ae900b16a433b48038ce6177e33285de9003083c0c982390882110c20481e509a11ffe1bf87fd8ce61fee33286208ff30d6c28f47f78cde17b23fac66b0b7116d632e85108b43019c2d085b48fe7014435c461988de18623f8c2c506d9128625081770849186625084248b4f169c30c47ef86a60daa3f6c6390c8719bc32147eb84ce1c323f4c5ed0fcf19bc2ee47e5800a003c0bd415182a2103a3f1c4790a611f8633285f08fbf000403385970cd216ca2d7c0fd01f603be02d80ef0b5e166e00085998b3616623eec5a90bed1f6e33586128fb30d3c10184f08faf04ec09a80748fab058c0b780148fa7119c0c981c48fa30b241b34309861200521b7c52d017e0e021b4c36909f60dba3e7c189097610c23e6c0c307a609dc1bf850f04550ec619e83b107dd) (ReplayFast.packedGroup 6 0x1ddc352886b110203840be80b5017200fc404826d0aba0bcc0ac8223123613dc27e824d029200042e7815e923722f41b686e5058a02840568427080e1a2a179c75f03da069c22887bd080610f4179842702ee1c7a077c75f01de246604c89178dca2456132871e81df07b4123812f055e17c42ea85bb08ae2414021803f0bea18cc2f785c9041e1ddc352886b02fa069c0ad871f04ca1b941d780fb076203bc07e4913922607b4455482f867e20ba489c54d09aa1b1443e875f0b26091c13982a70be216ec2ea838f0f12012422d890490a322f4428491181421a2a487c26d1011243610782b304710b3e16788ee921712e4291854e91df099c38e42cf859e1d2a3bcc273110d1d2e13387128d9f0b6c259843c859f0b3c367874a8e9302641d7874910ed1d2e3a5877891ab0bb420c876f8c7617f23a5c8d3048e14c4223826704d21d2c1c7871b08de118c38b870d0d961c641648049024a026416e876e8e970e5c23b871a8e9316e43ed88788d9f0b3c35b86cf0ef11d161be88d505dd176e2ed85a912091b3e46981ed048e23bc3918531088e242c2f785f10fb616ec2ea890500921d141c784710e921d2c1a982690a4222f4367490b848e07b413482af024a1b3a484c12f055d23be46988ef11c1240e29c8273109d23be12381ed09aa083c13382690a62111c48185f10b7617544828049120e111c107824711fa0e5c23486cb0132036c43580b502fa08ec0d381e102b2066c4778222920f0e3c3f54905841e06b40d5815902fa088c11e808f016a0372481c2a7055e09b413981250472175c373854b0aca10e40f18485099d240611c823d023623fe04280ca91fb04bc09286dc8e5f1cbc00980090022199a47dc24703da04bc17882ac859f15f416782670e350b3e16788f291f30d4c440837f11ef18742db48f5847608f40f0814d033523ce133870491070bc415742cf8d6e0b3c44148ed8c66196a472c2690da122f604c83af06d5220e2c08774859f234c12381ed0ada15fc470820f059e22f444148e3847608f40f0819a910707b410782470ada15fc441826d04e608e43d687bf02fa04bc22888ec910707b42b6857f11c6220c2f68451101e1e9c43987be859f07b410782470ada15fc16788bd82b2099c111808f11ce04bc47485ed0be2203c2dd8881016a08ec136872110e714e442745f78806117c21242cf83da083c123856d0afe0b3c2fb826d04e608e43d687b702fa04bc22b88ec8bef07b42b6857f11ca17dc234820f048e238c2f685f10c3a203c2ea8353117a1aa443987b6917b14e4292884f0aa21e942598457034e05f411e88bd088521ce22b81a702fa207c11e8005001e0214111826702f517de2b6857f0efe17dc3c542cf841e15b42bf840308be0e5c439826d04e6202411c85d70d52065428f808b058205e416748738ada15fc22f840311c617b42f7880f0fb6151c1348423058a23cc373809910e60da2479c5390806151c21182f3087a12cc29285508bef14e4139852507a217dc47148f1833623be0078007016523b60d385a50be60aba441c20f048e07b42b6857f11c617b42f8880f0b7617540d3817d047a02d447688eb0f5a220404c888291db1e9c440809904d21b7a475c5390f9923a612382ae91cf099c38a42f18bea18cc2f885ff0b76091c17848e5848e07b42b6857f0092116c0d685d90b4a16fc30186330be6238c13982f10f59238e12382a691c3099c38148df887a11040f184d091bb153c3fe837c91b70ea41d6860a91b314e413982a711af19b43e648d587960ce41fd484f8a4a213a469c2670d5d1f3629184b90aa11ade35b87cd115511362958185089a23461ff8432915b1164164866e91571d7c43ec25d0e3d214612f86e4906f026437247e9808604b407047cf8092116c0d647cd8d6e1de21b2c00906c91dee2c0856d0ec11de6130877584ce1c1a3b1c5810e0d1ade35b871d0ec61ade35b874d0e3e09bc10486c50e16099437287738fd2221a3b7c76f01c11dc62e685bc8edf16f42e682ec8edb0cf441046b784ce09a435786b70e251da62be876588c614c2178c12f05e10d9600880130c510bc6024845b067e21d4178836507dd1ca609383af0e5221da3b1c2670f8d1d3e13087068d6f091436580990e0a09bc35b8887071e17c438a85bb017e2202261c39d09851d1e2c0857f0ea91ca619f85bb11591c2e12082430d591bbe22f84030dab109c212832105ad1ade04c81250d6e09bc38246b7855217c42dd80e100921c3220fc41f02f517e62938228891b132c204848c85730ae42fc87de8d2f101428f4325864a0c841bd4695857a0dea2f4c52d0bd1005635080148d1f1a6c36a468b8d4e1ada33dc6790d1519a635186688ccf1a1433346658d121992331c6970ed1198634f86628cbf19ec33046598d3a197a32bc6a90cb118d633e86568c531a0431a43338d2218a209fc333027d0c3634a830c8bf31a4c2fc45eb805a17aa15fc03b057d0ae634682b885c30ccc17042df86660b7a186c68f0619004e009830c80130024186401180220c3200ac77300291b563b680148d6f1de400a468b8d6e0052334c7750029199e39480148ccb1d3c00a46638ee20052330c6d50029197e3b780148cb31dec00a46578dde005231ac70b002918a63b180148bf31d9400a45eb8d160052183c3070029)) (q (ReplayFast.packedGroup 6 0x12f622884bb09b912de25e84b71041249600c80250385248e2358442924315740f2829c9107220c316491f8f9a202c21a491d889e0b7417748cf8c66233c1b345a38b460df244dc5250972226a474c12f03da23a2343c687047523c62f983828fff0cfc1f645f78f9a141421745e38bc6177c312867311e1108e11c823d04da02d43ff84fe85af17dc16b8422923720141b348a5840e229248cc35306f9244e175842f11ef190c2fd41498922052240ec81d0c6d23d6285842e8edb102428f44f3868a1db2275c46f08460c740efc4f309d6077c26948f389fa17b430e880f11e30dfc283884e901b19b440642d780520b5a0d1c44b07fe068a476c47d0a6123962b18565079609b41f688ad90260ab2455c3cb0ac5228619f845b09b9220e3ed836a901b04bc40641a38c3e188c31d85cd0c02106417681a308652206217864b0c8e1894339837d10ef141c3a2487586a60dac1be87db0c3d18fe31f8366905f023c11146138c26036a403c57d1035137e1d7833f0256137a3e7c37f11ee036a394c213114118c629d851e8bb70b742ed46078ada14c22f9c6250c9517662b685648b7f11cc29845ad8be20a9226fc3ef11da137a2d3c5cd0c61165e12381ed0f9d135e479874c8757201c2b1421f88061102101c6490be5078e0f081e30ac907de10181f68173111c04c821f0f8602e437f847d08d611cc3c487bd0f6a0a0e164852107fe14a416e86071062184430b86430b9a10bc26b82ea821b18242dd85f10b9d02e60cf836101f2033c05c87b508be11c43de8789021a16fc31286090ebe14a416e88bf016a02fc39e820f1106202411e828311e104362ec80b90f6a11c43c4804908be1ef410f87c30132111c43e875f048e04940f681ab02fa061439e820f10d502e610f87c3088e1e4c3bb86a50a4202e43de84690f120b2408686410756186c2d4860911550eae164852101320da41b688ad0756142c0ae8596821b02642d38830817310440cf821f017210b41c7848080b703ec07e810d00b616b42d94597882e056c049421f88f211dc23786ff0f121ed429082c9013221f43af86090c2620c205cc7ab075e049c04c85970f8602e439e821f105e1bfa10fc5970f86091410f87b508e21ca43c4421f875e026443b864c81731eac2cb87c3075e049c04c80cf11021bfc10f80b910ea0fbc19f878908d211c43da864d0c3616a406d80b5041e23d42e84883841e1744404823d029a0a0c0cd482f88fa11cc41745978a5e1f8c23b846f0dfe1e243da8749043f091c45540b98f561b1444186ff017211dc23787890e921ed205cc6c5011e1eac09383af11061bfc43a84470f261ddc35287c307de0cfc1a2878908d211c43de87b507fe193429486110c36087c32185a901b6165c05a823b047a05f40f08431033612ec0a380b890eb18dc31685a90fb621d4326878908e21ed2441c7ab075e1b14093808f08f2220623e84730f8620be3c4882f0f6921de30d85a910af049c05f80da8c9b14843f745e18c0217822cbc03f012e0382106c5090aa102f614282390476065c42b40b9817a02e43ef420b841608342cb45db8a56114c326850d0a16218c2ed837c8c9b14ac0c282410866193432585e50c4a218c287837c9047114c16e852905da0bbc1628339084613ac1fe8807896610ba3a2c52507a2153a0d2c20f01be038405a808f047a17440be815903491ade220843d03c60662305c36d0c260372304c2470132049443a45db8c4a178a2e8c20f0445173e0f688068b8b0914123872489b7137c26d8345067a208a250c27f041221cc401889e85ff15e4298427d880612820ebc1d705fd02ee10480bb04f9167e28584328b3b131429f8562897f08244314493897e154220ac28704750d5e10a8666835b00fc0ae81ac84fb09f411540938926124420a860b0b3e0d5c049836c8abf1e54009800900221a2a27ec12f0551127624e854a873b02d4452431983da1c1a189c12b05510c461d483ea85e700c401780de85e3098447242cf86260c441b4424d84ce076613486ca834f0b04161851e83430dac18c836c800300040af86fe83171674339414b8a72149c1378209055217b43f385b5101e0d1c1148855049e03bc2a98551016e02ec0ec814b073a03c40c585d10b89057e13386e88293124c30440ef84e623aa000c6b7059e1cf43d086c50e9a1f1c00087c310fa1d7c12380ef0f1201240a48531088e11bc23187b50f7a148416483ff0a520b7417685fb0c0a17f432185db0c7610cc0d084188293091c07787890aea16243e587ab04e604bc15485f10b7621dc48b40ef88ee0e3c29887ab0aea04bc3e58273120619b415440018e7a1d3436287a1000214c4223887d0ebe091c0f680ef0f1201242ed86050c36189c0a487b510321ef40af87ab06a60b74294874482bf07b4123812f1105052629082c906a624641b640ef871e11c43d580ef0f6901860cd800f0195000610786a70d8a1e5448987cb0af215dc3af87ab048e07b409782af0bda17bc2f882f10b6a1f6c2dd85d50f1203bc3da84710002023c04c82230dca05640bc81690d1601840be81491012157417941498ebe07b40d384510f7a100c107808b0a3e15641794061847208f42ad855f118a0224045810b0a3e0e940308405002100063da835308e215dc3d585790ebe04bc0f68247041e) (ReplayFast.packedGroup 6 0x1f7431782ab07de09c4279402782d6174423e82fb004e071c0e181fb129523b6465847d0a62235e2b685770f55232e121829f01421354042847d119623b445a838f04b609a439984d7051a23f429c82730f4e235c15548ed871e1eb2465c29f0142135423e88cb0fea22d2465c0a1025e0a7c26a808508fa22d4413c25b09ae240c1398826919309cc428c25b09ad028623e80a10a61062e29c89030412062a151c3af02ab09a436640a1929a214405081550d8102861c78291025e0f44292838906fe02842be825b04d2135c37080ad8a7209cc48640a1825e0f441218525010a1cf415184f70a421ed40b885d101421b941d783eb127218ac136861d11922022050c6a7014202b444bc7290d150a8e09783d10a4a15741d786e51106225c33b89030545220e13982a384b2135a148c7ab0afa1ea2042c085110623b4148817105461ec42be87b4854705ac1518721125e1c6a428c7ef0afa24bc3e547ef8f8615b43e242a3871205ac1c787150a4a0f44211857d129a0dfc15185210aba0ebc323c2690dc115761f5862b0c5a18743ed855501a21fba211c16b0e3d0dfe3d0857d0f390a46428838f041e02140b58171071223b40f384d505221c5c38c871305ee1c540a2c35302890bde38f856d0e41051629483d1028a12e40be8422828b12e429288cb06fe191c05a8673047609b40a2429188fa064c0e282f708861574148494d929a162c2c087c2929b1d6c2be875e90a32144042816b1299253e3a985810f4125361c48712922319942c5801490a302140b588ed11060e3c48783610e8e24443af857910a124461a985810ef61c941e8852504d221dc36847478e8e1eaa487c2430e051cfe3b082430e7d21463e587a10f561cf41a983d1048617a43af861f02e21f6c3da852110a1220e042816b0d5d200e44183ea810b02143c8c6af04ce1b12150c56d0d890a3e3f181558afa1b12042c15508fa079c0e3804f038219bc2988085051e0a842c6c5750afa1f2a150c0390eb61e443e282430e7206340c788c5101200540648074851f15e42c587c4810b11f429881e7038e0e3c0aa8389009e07043378803010a16343af408585420a8c1218039121e135c108822304b202cc04287950e7a063c1478808921f1e8429c87ab0a4a0f4449c873d075e06342e889110dc9200e2c0857d0eb61e743d482a10546090c29283d10e7206342e880150142096c37084d7075e199e29c893882ab0e2423e81e7038e013c0e0817d09aa25342a688030a6222d417d838f05ee0554111826704b609a426b80b30a7202144a787530e8e0bc429283d10cce049c1d78725121e24e24a7c2a105461c4c38a86cb0a4a251e1e8890d875e24e245ac9470a61200e4a6847d03ce071c027858d0381199e29280bf04fe2434401884e82ab153426a803902fa146c1078155042a109c34783090cb2199c46f8525017e0dfc330458d88fa224c1c485310b1a1eac29283d1116a055410a868a916b1e841a9858d0f56088c12f82b30dca02cc1d78085116a202439e494d91da25344a785810f95253e26a872104ce251a4a6c47d03ce071c02781c10cde15b42bc83890f2a1d7c121873d129700e40c6818f118a174403a8809019202cc1328628866f0cdc19a8562929312142694877875e22d21bfc3d10972232c32586470c4a19cc43b837e921b082413f823091970ffc2248430908b095c381484184ae135a337c47d09cf014c0e341198232032a21dc3db0a82159a15fc219057d01f60e0807d0385102e459819308d610ec205829109ce07122aec21b047207942ae823d0116102c42084d08817146c20482390aba1342173c7db0c7619ba148c035032611ac46589230882144c28d840b047a08e40d3811b03ca012c03a428d851a064c107823d006e11ac40f839301d20b7c422844102de058c28981a6851b064c1078239047a046c01b846b1166232c04285d1121a05ac1488949038a0b9c491828d12410b9e17b82de851b11ac0c9820f047a00dc46588b3018a243411c80850ba205ac1488949038a05c40ac808b02360944146825b0a3e01d41fe805305be248c40084b30b121b2c390820f047209b411e80b50d8a1eac3da8789024e0f4429284ff084619c433a84fb0c761894319838307da0b9c1728418852315b4148826a9293083c0c98239047a046c0fb81dd116611ac400829d05be096c4a3c38f0b25251648d83e691bb191c339864b0c4a14941be85070a9d220616e852507a22204282850b11b9105e1b6850b082d250e0ff81f5050a01d4236c0c7047d11762b7846c84fb117413e4941898e158c08f85648a13142444f40198446006402b493f8cda13f20c0c18102fe1f7a287c469072d143629580bf05ba14341c0850f0a1608b449ec5e10865143629586270c461794300822d0a1a10ca0ccc46303311d0e10982150e85082e10585b283c304bc42780df0b5219da0ccc4c70aae22e4221840b03c2066249dc50f070124e62a9882507d524de29580bf126b0b7445f49338be20a9a3a2c4b9101e1d12498c5750a611dbe20b876f05d524be2ba87e2925b1914495c7db06cd247e25c891e9253190c21a45a38b460f9a410c3d3079a2082343c6010c2d0eae1e583aa8a2f145c29f8541047608e41ef80cb0ad2003c21c819b08f2133a08bc113022e1a1a493c2c506f5))) (q (q (ReplayFast.packedGroup 6 0x76e17583e506cd0676026885d038e076c0ce42ef925617f2096c341025a0bbc3b880de86b30cfc22782ea864b1fd43e54321830a114c286430785221e0216fc2470b9d0b5e30e864311ea0e02147c21b0cd1094e0ff84e6837b11d442d41b787fa142c3f88426822f153c40f40d1880610f446f8305090a0b5a03ec03b05bd015e03e80570385012e0ff804b038d01de00c801f004e136c39f8253051e22cc08b85bf00ee034414881bc81a3113c291889b05ba06dc29082c901a10a4622784b91101073e0e78485095d0a3e279801f00321dd4121828f11c2164a147c57f09e506de1c281b684a71ce4121875a8033228c3f1857d051e006427942518896234206ac00f0e51006614787e30b12228c23c801f004e00641cb8359041e153c16f84790b1215f426a87cb05221e243af868b0a4a0f4409780a306ba17440ac817102d61ed412882591106135c12988730a721ef433a893905ba112c1ff8625074e249c06a426b860a0b62129c19304a6110a128c54f08f20a34135830706ba0fd4192837b05b20c14190831d04a10c9619283c687eb0c2c2a281510ff10c961828325063e09460a8851f04a208e40c781af09a613b2183c2bd06020c1c16083c706f500661078163031a01f400c43f3868204c41f743c386820fb21b7c44b07fe17021acc16f0162174206ac38306fa035427d88d486a3025c20c43378d121a14121867885170b24290841885130f44427850706f908c616e82c90a42112c1ff8230803300640e1423181a210ca08dc23d023608e2068c6450c961f6c312883101a222fa03bc75704861cd200fc92f00ee1f0c130842b00ee1f0c3c880270eb6090c00f8738822f1d641218736819b00d401c882d0d0101de21585bf00ee1ed4130842b0b7e01dc3da84d50f22009c3ab8243003e1cd203bc79100ee033408b877504ce243a0dec73304861d520dbc73104861d4a043c53b0ace158c0f28086822f10ac26a8027003d021e26783050616121413483c30a95007e29d8337116614c42df820f04ce007c1118269036606ec0b1816f037a08e411e8299006e032c462808b0a3e103c182830b091201942b1821d07bd007e10784910a760cdc45985310b7e045c14c88ff047a00e40c681b9036e231404381a70162007c1cb821d0ac6133c185848906be147a10ec3f507e6020a043c53b0146021c1cb851f081e1224243856307e2152a08bc20f09222024245811d11fd033603b842b0a6222cc3c880270f121ef406684f281b302e448b40cd841e111c066842304450336353808f05061e8405180b1112d025e312864080ef10ac2988447116613543c885bf004e045c30b826d05160a0426b82610d4a1e4c3bb86a70f2a1e243de873d05120ffc104807703fe097c37280b90f420e143d582dd017e025c01e80d9019a05f410e81be81b314ac49e8230812f049c19f80bf05ba14ac48e85fb0c0a1f9c30e86430b5208c41b7838306a203640c3835907a6025c3ef421d82c605bc110821d0d1620a407a830b0a82103c3fc463d896622aa30bc42b09aa045c3c880270a9a185c2eb887c8c2f22cc29884470ace15941e584b304c21e243de873d07fe15ee29582dd017e23c4217451784c21a9a08bc287022e0cd601b8039047d045e143857b09160cd429881170a2e15ee039883b0922086c0654517850e122c19a83f507ba23042bd4117822e07fc0db8075023a08fa08bc2870a620adc08b8517050e0adc08b848b116620f4267830b07bd167e290882a8abb15942b1811f07bd10ae2b6842b0d8914761ae851d02c605bc160454f806e00e411e442b8a5e15e42b68027085613ce39e82430ebd136e3a882430e5510ae2a6842b02d60bda260c54d05ed10ae107856d044610ac26080b109b6063434544db903e00d40e144c18aee0e5a248c18f052e08e2215c57701460e5a19cc44b07fe0b2430a863d10f21064047815904450bf60e0801b03890bee0b681c685e3086443742b38a320dea13dc59f070104661628339007a0bf2044c0890231094e11c823d02362482050c52304f613042a840858192211a013c027010a028436386c5071e094c35e42a182560ebc401425384c21ad4134882702561aaa050c02708fa0a84298402788fa009c29880a10ef610ac17f87ca814311f417d838f0712009c05084d50a9a094c45a87530eaa0f44178826904b60ebc093828d09ae0fac3ac85390e8a18aa129c02705f611f41c785310712083c050889304be0acc146823b016a1d1c3d0825309ae14e43de852507a212e42aa87fd0a9d0bee013847d05f610ac17f88930f9510ae3b086070ebd0bee013847d05f60e24298894f071e1d1c248842b0ebd124629383d105e20d4c43b442b87a217a412987fb09ae19cc13f887285f711f439288930e79009e042802708fa0e24298838f0f2e04bc3d0856d104e1e8a027c4d704ae1c4a013c36104860284042847d119614c42b688ed025e1cf43ca82fb0e3e05ac01385d104ca023c372828d075e1ef424887b50856073c33781c1038e013c4a544918a521ddc3c986a50a421934224855d0c2e0f4c1e6864909b50bee24788cb08fa14c42b687770f261a943ca82430e7a23b409783610142021438f816b04ae174426b8265011e1b9414683af0f7a14a4013842b0f6a1484248864d0aba186c30a83d3079a) (ReplayFast.packedGroup 6 0x10bc26e850508020d0c19d80a107ae242a288c84b038a071c347817d02e60dbc3d2437f88e611e43d284490f510ce622486010a210c1e27183930786013c18387590ea21704148894d0fc50c1e1e8838d07260ce42e8830702c605ac0b781710f3619844138197018a1b7c12d880902560ebc26b826d0ccd0ce6107854f071a027405280a701c6202441f826d0cc6069c32f85330b350c1e1c683930ba205ac0b88827060e1df4148879d06fe1f8a183c20f0726065c12d888d09ae0c1c48181450ce61b843c283af0671209e13488270e252246148879c860f0c1c3d8488b813a029c347482f8272222a150c6e50f6a0a840b8882e90f3203c30e88790f11222e099807490f30b74144469585821a5209cc051027203aa410c1331041070e0ac81c290070cd4401823e87870c9402783c30dda1d543ac875d07260e343a8875307a217041a982dd05220df40d18757129a206a0d1c52103450f0e1e187ab0786239a31fc3ff059218fc20c43c3809e138c1c683c30c431d2c3d043c387260f0c1e888270f7a1e2437282dd02560ebc310809a904f096426b89030cea1ef43c4862505ba026a1e1c39304d2096c26b853904e60f4448186750c4a026c1e1859b825624320d1c2c903450f0e36f82dd0dad0d8e014837a825304a41e1409b87a2246204ac3af0fb621fc1b180950136056c2cd47fd92061d321b1c2c90c761f6c1b188788ec3048c1f5404f841e013c0c9840b10ca0314071886f0445013e02784e391de1f1a1e4c09d014e19a208ac2650e39013e442804f0ed21d7c3b481150f5509f6271843c822b1da43e58769071a04543d08393032f0f441a986e50f121ed409583af0a420b2448d83ea822b1da413e871e809f22141c6850b0726034402787610eaa1d4c3a886d10eae1d6c1e88353075e1484164833f1289013e442804f015b239c3d5404f8726142c1c680d1009e1e2c3d186e70f6e1f141a9812b075e1484164891b1111013e1c9804f0de21b5c3c2812b03da209c3c4404f871a02b43ce86db07a204ac3ff862b101e240c02740ad8726142c1c680d1111604541e8871f04ae1b9426b812b0159045612d84d704e6045405a819587a221cc3fe8554822b096c13385d110ca20240cb8195053a05ec08a83c89117083c2a7809d014e038c4328809032a09b40d386590cbe14cc29083af07a2220c427488584d22452205c1930a1611ac205488386a619c433a87db0c4a233a068c45f01a12206073887690fb0c4c336c66d120521de09c81bc90df058c0b7866890b714943d147df801e1f7a426c5250f15212605180b1034d20f629287c8906b14fc2a080129067133414b856a906308d42b4473f83261cfa09bc13d026e01d2416c5250f8920ae29287ac80b714943e54017802e016a410c13900e9207e22f821e8bb314ec2ec47d18a820b423ddc54f0e521c42335c18d0cd501760b9805d00551ebe13684b3079615a2280c1ed114113d628084f50fa1102e22084430a3608f411c80c503ca102a265c5250f5d10fe29d85710ac504fe222813f087d1026265840908890bf629487ba857f146c0c9844105fa0afa34bc53f0d2d207629f84c50ad5200e0c78074900315041688426857f086c15f42d185aa0b44186801100260af23f8c21710991f7e0ca8116851f086414747d783c6066a3bdc3a70ef51ebe29487be8f2b235c44587ca8ef7123c42147718a5214b439b47478a5a1ce23a2c5290e311d0e1e587fe8cdf19bc41945b18cde16c239fc66f128502f633780bc83ef19bc0fb40098cde0022008c66f0021004e3378012850b19bc14245998cde1662394c66f11890a4e33782928e2319bc42441f38cde07ca0dec66f03791c06337880080eb19bc03a46f98cde1f5a2d2c5a503511a1e10b823c8bc70f442f1466f8f2a099c38846058c0a0ab2102c1c5038605ac10242af826207bc157464d85ba0df2320c1ed054d185e19f881d07dd181610184dc8bfb19b442745f984de0c4a2d0c1310b4110861bd842100520be416c4503830a06aa276c20909d90fde09288a8860f1ebc18387a4845f0e3c03e422787e20fdc2b141ab845e140c11340dd809206ac44280dc8bd7065411c45db8dea07b43d445cf85221ef22e0c7550eb61d443b082910eb116c6255849b0025141e37a86f10a0e1be22cfc84f0e6515162a2845708b61e022a2c7b108b21e12285c39300f9011e02388ae8a0f1bec148870089db09fc2fc435784260d5a275c5130acd139e2ee822a81b3036429844e582ce05d434544db84da09bc2b384d38a86135a1dac5d7076a152a25ec05101d5052e121814a807f149401f44b1893e13aa096c2410bb50116022812c846314a411844ad807200ec2214413895a0c1425840938826024a19cc521067100fe1e888f2805f00bc01f41b789f206da0c5c52503150a262928288882f148420b44b7865e12da0c0c32d104100ce019818087af0cb41eb42b98bd60ae216bc52905ad0a0e2278282837b153c41a401d837a007206ac00d01a907a60f484bc8893112444d41998aea0662190c2450641073e27281ce895f112c2cf4077819e01da246c40311210d9629f848c85c31c441b2420b84221d0a09fc03b027d010e01d82e0807f010c01f820a8857227c2f285b087eb0e9c1b3438187fe14841a982dd059210cc1a0c68706d9)) (q (ReplayFast.packedGroup 6 0x68400c88b30b7e06dc10780cf0f721e143d882dd0a420b241ff823102fa08f448080b50ba222fc0ac8350836f01740698267071e1c3414f83ad048e090c03c805d01a615fc0d088b304ce14c410781b70ba2096c0d984d7047a02d438c827311d619d43128934836f0a7c1d68247048601e4067805d01a615fc0d088b304ce14c4223820f120205f412d84d70e3209cc29c82dd123d06861d6824702be034e1d680cf07d6009c3c483ad019e0fac00c87c3075a033c02e83eb004e10440b88473053e091c12180790ba2110c0be808f0a9a006419786a50eee1ef422784b906a60b74212826d032e17b430881b7085e0bcc48f88dd01a613dc29a82ab034207bc0f583d68887249402b4425841e108e4048239016a05f41794411875a0fac14f8247048601e406780190f86104421185d088230eb42a6805d07d60a7c123824300f2033c00c832f011e1ef414187b487d7091c37f43d5845e03421ddc3bb0a95094612880190d81094638586b083fb190c1ff8251114a07f21d6c4e30f220e061c8805c86ff0d4c326432f88d608bc380432d8b121d92179c4b9089e0bca188c44b07010bce16e88bf0be610d2167c86f0df90aee13c831080bb017405642a1904a1ffa10ac25b014101762a6829f0182085415082bb0d8a0b3c26b805d122d0ba612c86e4859f153414f821501410aee362829f048e1bfc00c859301b10a863e3821591ce0a84097825b09ae14e41398947049901761d7809904e604bc02e888680f301dc375405d80f217d4319812f042a017203cc5f10bea16ec319807901c108561ea832f127218b43ed83ac80bb0fbc02e85ed0bde17c440787db0b760bcc19680e106d20eb416782bb05d208541bf43ad89ee229a1d4c1710f650dfe195860f0c1a0a54033853509250cf640982a885430304469427f88e60faa10ac551042a154a13ec3ad067a0fba10ac3d5096d06562028424818303043e587f5018303040ca87aa833b146c11140f1800e03c20cbc4b90c86203c2fb41958182239a0c5c215013a088a078c4730339030606080f1071a1f1a078c27f0181030e39b873905221caa060c0c106fe1e82060c37f0ebe110c1c9844306fe125c13c807d00661e2406084f70a42213c3da867508e605c42df86250b26026c16e87bd080609f424640c186a60f443c487930eee09e40cb84d70ffa14e41048195031619dc44180c10186170c1d783a910aa093c24180f10b8e236a0cbc35307a20964108819708220a8224bc04f0e79110e1bf87c6879f0994371437f8e961dd41e7824d04f20f441bf43eb880a125c212432f87aa1d82196c32f065a13fa1e7c04f11c10f0e05084d686232114188437f875e04ac094893885df115416482ef05d50dbe30883668627099c38c42e580fa08a203cc07907dd0a260c2836e806700cc1c687c7006609fe1c688ee83af07b445687fe806702b4442804f00661c9437687530da21d741c9850b0ea2075c27c85210eae08a43ac818505ba114c04d85f30865075e0eb827f0e82096c3af41d78ebe0f441d7888310e6096c3a04033910a013c01986eb0de61b2413c83af02560f4449c86ff025314e44284033910a013c271839300661b9439e827904820dfc3d0812b075e1ddc3c483d106a6204409689390c5618dc31684f70a6a14dc40787dd0fb613fc15681d706cd00ce01982410e621b341e888110c56203c48188508067142c1c9824d0066096c1884033806613dc2fe831280670dfc09583c30ece1e343be83d1025a1e6c114879908b20c4c2f685ef0bea1f9c30e880f0c7618cc327884f0512214c09483ed00661414172815d08310f0e18985f50c660f44408437f82561c9c398872b075e0f441a983eb127218ac31b862d09ee14d429b861d101e1f743ed809b09fe0ab41b382dd03af07b416381d68247048c2d0402380460b62114c45f04510d0e0ac84188457126c0088009066508a620186b70882001c0a686ee806708a411580c100650d06259817d08850cd638b82c90e190c4613c82730e450c1e290887a85db11e40fb81c4815302a4334429d806e00e40378071066a1a1c14e423385220cca0f8c1390e31070e1078809047202d40be836f05ba23c20dcc6df0dc20a4436b416d83da236209cc70d05221c6a099c4b309fd028612b871e80bb0f3c188404f809e0f0c05087ad0f7e07c402e809d014e038c099405d871a1e8c1a983930f1617440ac81710f6e1484225863f00ba0ebc3734133907e195a02ec3930f160b741c687a3026602d407488bf0c3e188c31d85cd0c0204e402e87b707fe112c164836f083205f40e1405d818e0314354866b0cae05cc42e81c7046a08cc0fb87110f8a01741628358827311cc23c87b70f8a0b241ac4133907e0e4c3c582dd071a1e8c3548139026600f40268657043608f40be818f036206e403a80f3011a146436a87b708960b241b788f705d904ce09c883f0d5203ac43b882f0266086c0c788030cae16640df816d0e4107c605087c882c305840df81f103f601d2050c3c3009e138c1c9838d060e1e9c3aa877f0f2e028441f886502fa0d0444585d0868305640b887a50a420ffc22582c90fda0dba19dc35305920d0422440a187261dfc16e838d0f2e1a6c34c876b016a031406380e9117e188c3fd86010c9219cc1bf851103ce07dc3d4844f0972) (ReplayFast.packedGroup 6 0x7b41c2877f101a240a118c23102be09a412382670e2a070436541a584d20124123853911fa0af415681a90bda17c440785bb0baa069405f859e857b07b42ed81c10dc108c61c280cf04f208c41cb41d79056015c3cb40a98152094402b86f30f2e091c0eb42798a9a213402b877c84a302a402b879c84631534118825100ae1d2a118c0a900ae1bcc3ce8545009208c413486da846307b412383f704621cc20ebc3d1025e075a0f8c8c9003107ae3f1879c835707c438a413b827606f200cc0190f8d016e09283ce803300cc00c82bd03d61eac067854d053e016c177873d09e609e405f85e3003a05f40d542ef8a9a016c02b87a10d4e033c15d41eb8dfe00cc12382bd0f5602840f542bb81aa11cc0b885d106f202c405182c3084d0a9e33684fc8513100421741e1889e114437841c3817e1f9c30e82a6816f0a7c1218078807f00cc067839680330834019829f00321cf427982bb017e0e1401f87aa803302dc37f87890066033c14f82bd0f56070c00c81e10dca09640f5c4d70ffa09cc49f41e18066033c14f81c3003207041e141c38a9a1f0c0f585ce816f1e24019854d00b608341238049016e1cf413c80bf070a1eac0f085e30a1106a643380de816f1ed410682bd0f561e242a6805b122e00cc09784590092091c0e1826d055200fc2f680b510f202dc0d441c387a200cc097820f08b201241238809038608e405a80b702fa0a2406f42bd870a0832153c93b113d0a8605880a3002902de0198247019e056405b85d10e3202c4051819d0c510a262d285bc8353083c404823d04da05f415487e10351078613c80bf03c10836054820c84a30cb4265420d80ae1e8205dc0bf0fce02ec1a081aa816f00cc09285d104ae023c26b838101c102a62a680b710b5027e04f80a8834f160c24e404f80520af2019c04f016e069c3cf854d053e00cc39d8527070e03020d3c04f071a02dc02780330a9a0a7c3988527034d013e01980b70d761b0c1c283890d7a1ae41e886c504d21aac095825b0d66070448182a104a100ce05b854d053e0a24019879f070e20f40274033816e0a24019838d0a9a0a7c379840b041a1e6a144c033016e1aec36186ad07121ae4362888d04d20e14360828d0d7a0a4435f403389c61e440cf854d053e00ca106c523034f0e44060415d89ca1c7a019c3910a4a00ca0adc24309ce017205dc5270fce203c106889e8127026422b82c90c1202ec2dc815b02ba1f6c31d836d082e0d5404940138012004c0d340b78a4a02da10dc3af02560aac409888883d707ac2c988b2816f02dc02b88ee812b148404a42178a420cea078c17301e1025622c809483fb148417741eb865a0cba0e0c27310f9026e292809a836f14b41444161801a05820cec2190fbd065e2948310811b086c04640798b8a01e209ec52906fd03be10c85ea81bb04f425e40238646008a06dc20f06ad034e02881be816f015c3e3405d824a026406d405780ba02dc06e80d3016e037402e80c900ae037402e83610a9a06dc3de4057816e037402e805701a716242df4057816e037402e8057019315fc2df405780ae0d4402e405783d6033c17180dd016e0324069801d02fa03bc3e1401d88e605c402b8443033a0072077c44f0a1a1cf2069c7c303d603bc16e844f032e17b406e80b701920aa4153812503ce11cc0b880d30382135c0be8539123d03be3e1826d04e6135c10b842281bb03bc17980dc81df037407781fc85cf049404c8613060d093e092809910d107f602e857f016e22cc18940ef81ba02dc0fe888d00ba03bc4834129890e103a077c0ef019204a405f89370c4e179412d834709ad04a6290873902aa026419d40ef80ba0e3c3f5805d0afe14c4223812906a60b241ff852101de05fc0478639068617420fec0dd049e0172077c3530a420c1c0bf861081bb0374077417f85ba187445d81fc81bb02dc02e847901b903be3e181eb01421ed426b82730a7202dc064805d0a9a148407787bd08d60cbc39e822f04120d4c0bf889e81df135c07786770fba1de448b40b785ce057c05b43d58f9a202c22442e780ba0e3c173805d016e03241f583ad8a9a0d8420883d5075a1e0c3c281ed11b22142208c57f10350eb61b0854d07aa09a412d84d7075a1b840b686de87d70b9c05b87eb016e0bcc13482670d9602641ebc6090b721f6c183422b8e1a16c411543ad8c120e0642c8778846307b411842f384ce1c5a173c05d016e093e1c888d2816f017405b83810d8a06b62c480d883430c14258417f8856177c1fe8673118e10f206ec5890a6102ee22b82c90b2e0b9c2e940b78a9a017406481a10dfe07ac06e82f30e7a1f0c0f680b70f6a117c20180c9054e17b430e87e7017e227c45f86cf0fed02de0f680c9054e17c42ea85ed101e16d43f387770d4a115c0d683ad07ae135c29c8209017613b41a3824f0aa605fc05b84c287af0ba41d6c5f10b7601743048351871e1e22179c7c303da0d840db838f0f1215140248231926607be2dd85d5120903763e181ed0a9a0d84136827304f2135c39e8211101208e40db838f016a05f412c87890a8a20dc06e41eb87021b120dbc38f07a9068637f87bd0f8603240f688d901e7085426b40d384ae096436540c981a623bc06987c6811b0324079808c81a70a7c1d68247048601e4067805d01a615fc298838f088e)))) (q (q (q (ReplayFast.packedGroup 6 0x43437b82e7060e02d430d823d0fba16a421c82a501c210fc11381e7007a087442181d30dd1024e04c87850f620f5c37d408b80660064271820f0aee14c41c7814b01f20d8406780930172175c05082990166120400388ff01961744045841b0c6102ce10780c904ce02cc38680990e2e0a0c38c40b381321e143dc87b105ce0e740cb409389c600cc2bb85310032052c07c8361019e1f8c23780070172175c050829904ce23fc06587e50ba1001e1078809047a0a5c0cd800f000e053405985d0806700cc06c84e30aee052c1b0810f11660e3c17280fd0e4e1a0c396872b0dd61ce4049873481fb14b407e40938a42024a087c4e3071e036401987710296049400b810f01fa1cac375873903da05b2087c4e301b21dc40a58099033e032407e873702661cac141873481fb056c428403381b2138c0a5829f021e15dc00c85d70ee206441c784d50132096c26b815b02661cac30480490b7203f43ed859d060e1cbc019873482b7005c10480bf02b50366271857701b1069e1a68870834b01d439484cd0ac9064625183ba82db0a9442c860882ab14b40e1414b849a245a08ec4631261043e2bb822f033211e4263815f095a155c49187d90a2606441498941053503f60cf822f03321cdc16e87710aee0f2c1ed89190c4605540d185cd0c021cbc39a84950295030e43185e1089902ee19e88888153083c2a740178032005c1924067832e1e1200bc019019e005c029c24700ce099c02940a182da0472033c7c7003e1bfa030c34507dd017626e83ed0966179a017c40f0a3d005e01780168063181c23e8396805f00bc01880cf06c209b426a80190bae0474477403184b6135c13788e080270c34009402f8032175c1368361019e00bc40480b5006204743e040318032175c1a98361019e15bc22e816d04d2159c17e86e30796019a017c03104da018400c85d700ba09a447e802f0f821ea43f786e10ace02641e588f8805f00642eb835304da15bc22e8567079615543e78627013216a42f286cd0dc61b6436986df01be09d413b892f0d920614017822c80bb09b403080190bae0d4c2b8856704d20f2c02e8067824a02643e740618ee211743a3405d8d9a09bc42840318032175c1368031021e02fc396873b02661ce42b685d908ba159c26287370ee20f2c02e8733054609a436680610a42206c39a4061813204bc1a988bd10ea186c30a82dd0b52172c31787e901fa0fa418b832b04b6183426b827100cd01761c7843b0e561cbc02481550279005e3c986a504da1f1c0d28809016a01842a0853f09a6157c138830f01421f0c054812f122a1b9404c805d075e16e42dd85c90fb617c407e8369055e005a054c0190f2a0362050c0cf1012083c3538361125e15d4498881b017211dc37280c3072d018606787c704da202405a80190f261a9405487c300c204bc050874d04e224540dc4061841e08e440487ab0f2a159c2b2853103c60f7421c80bb00c102a61368361019e15d40d680a8834b00643c986a50e7a09d405f81a70f8606943ca812f035606e6372809900ba0ebc2dc85bb0b921f6c2f8862f01fa0da415783b1002d06ae13782590e990696137874d09a602fc13681a4834f09bc3a684d3017e09b42ba81a58ace0f2c2f486270b520174174411d841e15b440480a90a62159c11c811d11fe032c1f881e30ba20014007854b0176099c20f416d8ade15942b380a90a620fc4270854a80270044009400180d60f14000415f88c622e20aac2dd0c46068c2e686010e6a127c0a5c46f104504ce39c892f0dd503464988477072d030e1a583bd01860f7447f80cb04460014007826502f5030e2b483fb09921be205dc5770a62122c0d983dd11fe1742054c20f047220242b385650a62078c08e8439072e0f7c23b830b099d01de0b785d0807f07dc01f4057848602dc39d40538e421c7400f86e8807f014c04140338a7a0ecc0d3401d8016000c33d4019803223bc3e38019803200cc06780a9004e015c01f838900ee096c00e84d6815302a402b803f0066096c13384d7003a1c52054c0570066091c0af40778a9a075a02bc0190712083201fc38f0031007613982a6803300744778018803b0064054803f070a07c401980cf0a9a0a7c03e805708e616fc00e81710afa05f401c827f04b609a426b82bb00ee02ec20188de8177030c27687e70bda221c0dc86dc80af0064054888d00660064054803f070a07c4067854d053e015c3c2882d0f621ea41e8812f04b6135c29c81a5120624e405b86710cea0e9c06a829d0c761894150851d0ba20dec0ac8269058a0a343dc83ff08960b7420c84fb06f9015e00c80a9007e07c4019825b09ae0e1403e829f00ae01dc06880bb038204bc0cf814b02a902ee235829f00ee1ccc05d85ed110e0932068c2670355015e03e854d04ce06ac2358700807f02a400c8057019200fa02bc03f015207c400c854d0afe22cc13c84cb00ae1e643cd825b09ae14e41ea81ea815307c400c80330462096c26b88070152034437a812f026503462928057070a1bca054c80701a2091c05481a502da0ab20d2c7a90382191a0b6c0d1034902a6054827881a3104412383ad070a01f42a6825101a205b43cd41338dea0f44378807d0a9a1bec28387ff08be100c21e862b101e04ca061c0c30e6508c60f880190066096c11884d6855b) (ReplayFast.packedGroup 6 0xf6207ec9310d4503e649786a281ef1a8c23c8039006a1942076c6a301b200e401a800d0006002c1c28391071e198c00e869100021a2407680c3064219f41008479038903b635180d9044a00ec451819881cf1d9434f403388b600cc101890881c322dc31e891281b31a1400180db0a9d035e29d82870ae6159a069c56d0ab9034609b80e7107503062c0856d0181032e1a6806d08f613c44a481a681930124458400f841e003c06288e281870c4c3de40bb8432063406987ba815f007c02d408d88061182044c467057e2252043c38d04ba1c4a040c2dd018501fe25d8183086901de1e980ed07061fec088404f8eba17141c48753071e1d54383804f00ee1d6c23787570e920994368407b8692077a03bc7510eb611dc0274073817e18740aa82d70f5e0e0a027c94d0a6100fe16981cf038d00f63ba875e806704bc0434031896a0a22017c2b3085100a600c87a300021b1a011c3910a760302010c0190ec61c7200dc26f097d0016057820f000a088c132802306f60d7400d814d022e0e3438e401b84ca02a4057820f000a0964011837b06b6088c2a7835d00521474132817b00360084017807d006200ca017c881005e03aa019c35d073200cc06880cb0276042a019c135108e02240854031815e083c111854f000a008c1bd835d00521474132817b00420d6c12c8385071a02040858089108e03da014c1790065008e107854f015e088c002802302d21074027835d0079008e057820f044600a413282590a9e001401f802305b20c0c18e80d7006203fc0bd80d9001e032408980cb052e208201fc389022900f61bd86970fa2147a019c169058100be436810a800b0dc413283bf076e0ee410780af007a00cc007808d002214fc03f851f005e12242b58375000900ce10782e10a7e01fc28f8489081a00fc38e80770006083c1c68033022e066c0398297017500fe107854f058500f613283bf076e083c34b82e0800b0a64057800b06ba1ca41bd803f041e0ee405785d10782003c002825f04ca04040bd8829018a0e643af801f033e099401e86ae807f02bc1ae837b077e0edc008820f0a7e147c24483b90782003c005800504be01ec1c483df0ac616541a68265021200fc0bd822281530e2438e408180f60d6c1ae85150a3200c4057825f041e09642e8854f022e09a4132810502060b0401480810286044c0de408180da02040cd81c902be104c1948365002501ee018820f00f501fe29f876c80f702bc1118265020a0d8c0bd4031815e097c10784910152088c134826501fe041441086f90a3a05bc0b1837b0d2a20a4046803102860e6403f807b05f20b340e28235032600bc07080f9103a004207cc541074903862ca848a805f0f7c1d1830b005d00c60cf801f0e0e00c435740d98a9e20a411e814d0601035e107810b10da099411d823d0a9e1ca40a6817b035e06c404140d186ba0d6c07b40c9829a053c11c40bb8ad615dc1ef405b80b602ce01e86fe811712640ca403d816600c4067803d01aa02e405880a30d1500f6018803d0176135c047816b04ca088c103873d0dca09bc3b9403d807a02cc018873d04ca0e1404586e501fa1eaa05dc257006102e60b585d0816700043d0405b84ce00c201ec6fd006200f4018805b006202cc15485ed0fce1cec44f8209108102ce39d808b006100f6000879f041e05ac13282230dc6023c05880a3024a19a40c6883f05e2046c05a826d02c200f406c80d681430a6c2b3409385a210a2045c26f108100c638e84c100621ba2029c20f001e045c0a681570ba20dcc3184033841e21242e8817b000a1f5c08b40318e3a00c40298033019e0a3406a871f0a7614c41c285bf0a9a083c05488490ba214740d9851f023604a40a883b509120f7c2b14087867e233447240538e3e014c092825b0e06005c26b405380661b2a003c565000e159a021c513100100ce134871e80630004389401784de08242d54007879612cc2bd400180320c9400c80cf00a6005c0a580330176022c27180f900320d8414f80cf000e0a34018856d0fde000437f80b30fe100c62878530800f024c271808b041e02ec0198019029603e41b080cf008602e42eb856d014200c430380870532001c1cb847107be032c18583a1001e103c31840b9875e005c092809906c2033c05c82a90bde17c42fa83970fb616ec319836901c204641f740bb8066138c1b080cf01a1024e01980ac811700cc04584e30296026400b80bb019203f42b688b3012611a429840bb8066022c00c84e30296049400b8361053e033c2ba892f072e066416d82f508ca079c15285ed0176175c22e894103ba096c14d40bb82aa1cf2059c0b503da093a049c0b3102e0ebc092801701761bec3a487b10806117c253871a8117005c0a58125013200cc04584e306c203241d7809301fb049439e885701b3216415440c98e6603f43d540938ada021c1e580928167005c37f87890f5623ec3e14093902a0aa2045c03309c6052c497808b04ce052c07e870281171ef439e8099002e1eac37f80bf10ae177428140338066138c2bb8019029602640928531041e0e3c04588b3065a117c05c85d7012602cc37881ed10d610e421f822707b6210c38684ab045502ce0a584e3006615dc1c7808b11660cb4298845f01260064107854f06c202e42eb80cf01421ca404c8125002e)) (q (ReplayFast.packedGroup 6 0x24415c4035801a000c00580810d1e007406686a3005a11f4199833f004611cc32c83ff088e0364295807100de01a41c6852f0f1e0a4416e82c901f20d4c0708656805b00340058003005a007401c8035038a07e4314402d803a03b403d4023803a03b43518071007600e408c8143021e122426880ff00f50076351800d0006002c00e802307120cca011c00b001a000c0118015005a0074351863501b2034c33d83210321008e001800d00161a2c006800b0006008c130866480470034001800b01021a3c19f802d003a18d407380d9048200640f680230cae175c47284b30a02181432d84db0c661d0a016c0d9001a002c001852d01021a3c351802d0d161604060805d0cf500b6351800d0006002c00a89110aea006432b4023801a000c00580810d1e1a8c097838d0cf50076001800d00161a8c00e80230cca006432b856d0d15008e351800d0006002c2c0868a803b00340058003014219ec034807100de1e3c02783330a2e1a8c006800b00060204347863501ce03642968353003a0b7401180151036196429082c9036e068c322864b027a1f6c30181da804703640c2800d0016000c33280190cae0904040868f01ce0cfc0f68023006e197c09583af11ca222425989290c55007600680030016199400c86570c6a036412080810d1e039c11286a3003a00ec01c868d0d2600b4061815502760c3400a839b0a820cfc0f680370cbe04ac26f83af0292222404a862c806f003400580030cca006432b80d9044a01c40378035006e029412c80eb09ae0a6c090826f0aca12cc30240a180060034005806900e201bc3c7800101ee1992040c6a301b201c40378069001a000c0058385071e0e443c783330cf602fc00083530cca02840408634819b03b435040c38d3a033406140cb885a032a007c42d001d06463b280c2811b023406140898112030a0c1c1a50185047608e80c282f7225406140f1885a03c20bcc229018505b639f80c282d306740614161885a1d120afc42d0995056e41980c282ab102406141518ed2030a09fc13f018503be07780c2829f1bbc061414b851a030a0a1c9230185050645980c28277066406140bd817a030a09ac439018504ce0c980c2825310b4240411b88be030a08cc46b01850456216819a822710b42674111888a030a087c4410185043621e80c2821710dc0614109885a0542082c4030185040e216847e81fb1f4c06140b788c6030a04cc819018502061228049016e1a7416485210131007600e80810d4d017606780d9044a0034001800b0cca0cdc01381ed0092039c02e40cd8d4600ec01c881e816f0b8c35180d9044a00ec0cf832104521a7a040c4ab0d01013e1c986a2803b0c1418186a300e20034001800b009e020433e80cd003a199400c865700f611ac26780b70d4d034e1c686a2816f14ec069407b80e201a401c80350409009e00680030016006432b86a301b2089405b805a803b0034001800b019a1a3c040867d0d460364038806f00d203f4348847d0726007401380ff0d52128403d40ff85fe1a8a07ec0cd060601bc1ef80810cfa1a8c006800300161a3c027830500e203fc2bc80fd099e158c080c53b0d4d03fe35086a300e200ec01c86a909a20a44491869e81fb22cc35140cd810219f4050c6a3070a1a8c00680030016198c1c8801d0002033434440818a2e0204351800d0016000c33280a1072619e2050c6a300e201bc034800107121e3a040c00d0016000c28b8665009e1a840f680d904821a4422d8081009201a4038806f00021e3c351800d0006002c1c2868f00bb036405f8019001a000c005865700e201bc034833f025e037c0d485bd0b7609b413786490c5e0f642a1805c8103145c02786790d22067c18283030d460364112807100760e341c880810d3a08a426780d9001a002c00186650a5a1a8c00c86570046034c35340238d46008c3534081801a002c00186650d460e44181806f07be0e341af801901b2090407c862901fa147c05082070416030c137808081fb095c00680030016199400c86570d460364112807100de0a6c275856d0d4d0286351800d0016000c33280190cae0364112807100de00ec01c851f0882084429780a081f3175c35340998132182a07bc25d0c5101ee1ec82550d4d013e35180d9044a0034001800b09aa01ec076867d01ce1a441c98389003a198c0008517009d03b60068003001603dc07c866500321aa2073c447007600e422984590d3e087c34e407b89aa1a8c06c807100de01a40068003001603b435480190d12244407b867d01ce1e3c07e80c300f61a44190838d0cf103f635180ed0d52006400584d5001a000c488876481cf03b4354801900161354351800d0006244407386a301da002c26a800d00061aa400c8911085a01ec348868901fa03fc07b867d01b206140cb407b860a11dc03d40fd8d520064344800b001a000c080801d0133026407e41018d52006434480f70cfa03640c2842d00161354351800d0006244429383910d1e0b7404d86230346180434e843307fa0682076c51701d903fe430869c81fb097c32f40ed801a00ec35180d9044a03e40cc80c30cfa03b42ba881b0d3a03f423b869101fe0c8400e40ff81b2003400580030cca09040c286a3060601c40378069006a00dc1c6866307be065c26d808f010203ac104814104b2) (ReplayFast.packedGroup 6 0xc374871f007200ec04c87170a420e4c19a8531016e1c6c1a9870d00960d9c30a862f04d21b2c3a7812b1111012e38f802f0e2600e4020c3af03b100ee1a983930e1a14c4223816105ba00ec39085d70082206c38b83350a420ffc0d1813d0796158c2598913085e0f9449640418e36010409e83cb01ae159c383831904da086c0ec4041867e0b74384867f0c4618742e686010c560d64023807f00620b1c0c082610e0e0f9c1f680fd024d00ee38682dd02c204e404d881b03461c5a01cc0390d5d00de1a9870d0e2e0cd449681b6805f1c741c686ae80431c7438f802105ed000e38e803b00061c842978036800700bc38e803b08e61c5c23e870d08f21c6c00c8707071a1c4c38f852100061c0c29183ff04aa1c14104853906a60ce201dc71d0e3e181c39080210a6100be017871e8073033438e402f8e3a0464303802f00421c8201bc0370232181c38f40378b7e1c5c1c9870d08960ffc1c687130a420cd4497871b019a0b741a9833f0e3e07f43bd876e805b00b438e402f82821c72016c01901221c82015c26709c9009612686e4803b00641924015809a0bea001c0150726000c00e80a10fa900560cf801d01420b3a001c01d033e009406282cf004a03a400180c700820314171801d006e033405e802f005605cc0b2803b002900ae01280c7000603a40178037008202f40af80cd071a02d400e81590056012c16e88bf012e00b2017c0410b1601bc11a82b6805b0ffc225828a80571edc14887b0804b20ec027803901d600bc012883907910096017805101a21e7c00e883b009e00e40758025051e10543e4808f006e00ac3e08217075100ae01681ff003a20ec027803901d6009406980df11860744083802a80a300bc41d804f007203ac17180ab01e100be01c838d005e033201cc01d03620144016823e805f20ec02780eb1146007441d804f007221940be802e809722443d140398af202f40dd8530805f0c9401b82e3003a023c1488171007100ae032832701590076015804b00ba0074075802f019a06341e440398f0a1e740cb87b080570174025802b00a206d403b402f806e00ac025802f007201541c9805f056e08043e0405f805a0ac406587c080ab00e400e805d02fa00dc02a805f00d200b4158805101ba071c04780f108f2021c03387b080d30074404405f805616fc078405580aa017200ec05d031e00ac00e405d805604dc02082b108d90156015838d0096063c0c6809f00aa0134075801d818e08d442f801c80ab00e4025802b0f8219a4062820101ba01da01cc02f0056083c01b8039071a16fc1c980550f461e2c3db833f024a1f2c1d782630dcd0156148877d028a1e0201dc2330cad00e6025802b00720adc01d802c8073012c02080c700560ac411f81b501d620e404f803901e1012e09a80ae8073015400182b70082031c41c8038807700dc01787c905221e1c10780cf01fe11d43d98145071500be015820f0f760a1c42f402b805e01540158075037d00ae017839300aa000c0c7818d0076031406380e30cd2007402582f90056017c38e403b831a00e61e480ea805f00bc01682b500a206fc0e3818d046a14bc1e480dc805f00ec00180370072063c0c68809018a031c07480e30082071c29780f10f8e16142a3802f020500ee06680c10f8d00e603a823f01d206fa017c0d1005e0dd421480390112144c20280f7022615aa01cc39f01c900be0178068806f04cc02e8037037e014401d403780ba01ec099803b00da083c0bd80a102c605bc14380370072134409f403b841e00ea09bc1bf015e014403b402f82e60b5401740d986360c54175403586ba00d2056c30301b202b408f83e0826b07d4027412586a60b740fe40df81a6037a050c09d018a0282091c4c900390256092804901290386104826f048222643204023804613ba06fc0df01c201da07ec0fd0245049e07e88da824303f414a411581fa16ca087c14d02290436052826502031abc000870681ff07fc12987f3038d03f63c982670e1d01ce294807281f314a40bf4053871a014a03fc45100fd0246067809081ef0f8c2c840f187c60e52076c3e3078d039e1f1833080d70f8c03540e587c60f7a056c3fb015903861fc80ac81bf0d3c05640d9869602b2069c58f015903461c380ac819b0e4405640c3870a02b2060c587015902fe09a8238817b15e414382b6815f013c0c780e5107501ee03d80fc8143083c41d80dd009e00b411b80ea811b142c0bc403f81e211cc026889d00fa023401f810c812b091c0f785ac8123067c05740898a920ada040c15b003901ee0448051005901de01682b680eb0ad4236804080e7083c4048239016a05f406f85b70c3a190c13d400380060342038c003030501be00182ec80d3000c34a405d800605b2027c003026d011600188488083000c337403b800602f201cc003058500de0018308806b000c160402d80060a12013c0030e51008e00181f2803b000c03a400d820a046c213400b8d16099c31440078ab20432001c01d0d460034005800301021a3c066802d08fa0ccc0118291005a1a8c297800d0016000c00e819f006a19ec013866501021a3c23e8333019a0cfc01184730cb20ffc22380d90a56195c00f8101017e143416e8007008a06240c380730d1609b414085b70bf6098c26b891d0cbe0104093885700ee))) (q (q (ReplayFast.packedGroup 6 0x9242d780ef0596092c32e400d81e6003401d803d003a15b4362803b007a00742b680050f4200ec01e801d0ada15d43e180110013000c052808f00fe1b941d7812b00120e4c3c48889100a21fa004c003013a1a2c0ae8225000a1ed41c98407029e03840044011801a000c05380550d89003600680cf000a00ec01980790ea500360008074800700ec01980030f6a0044006819f007a001402782150726174411184d7011a00cc28d80690f86038439e40118066003e01e800500f10036001803d001a00040198011001e1b12008c04f00a61bda007c0030ba2088c28d800980661ed401980050dfe0e4c2398008801b00143104009807e1b52001c0050c4200f4001800d00220024019873c8013067c00c807f041e0c942e8888500660094015800f018a223c004401180021e42006c0330dfe00cc001806f0e79000e01e800100fe00740058885042a00cc26b86c504de009437f83af0256014c1c9892f00a2062c11187890436084c22a888903ce1a2c315862d0006013432187db0c7604640df84f507fe12bc0be84d90861002e120801d044a01fc10a8033110a135c13780250012006c2fc400980021b141c9811d0f121f0c003c1ed0435001603a8019064a00cc002838d041e0844006807e800b0e34019888500260014003800906e61742004c04100be00d2003c0070066001403f80090aea147c2ad823b016a0e2400c86e50d8a1fbc37f8789025607b412380c8800b00cc00a8004801300cc002838d0012002c00880158712005a008c35d0a2a0e3408b837303c6043c111400b871a00cc009400980120e3400380150066001403f851f0a7e150c00f80110162028c005883507120ddc1bc800d0a620884442890101aa054c094802100ce13a419440218a62111c03f806500c6009c37f8021048e1b12010c02102561b143c4804905ba01ca010c6d70d56012416e812f00e5007e0278092802301fc01980070a3e150c00f806f00fe0a7c1c6888500d6001c28f853f0012005400285d10a62010402f805b00ba0e24005812900b202140088021063e0c741bd40218046020c091400980fe00cc0038015001201840258005071a0e242988129002702443624009802614fc41a80110012002a009c013090a008200ac5410ff1001e0198015000e1464002807f110a00bc2e88531009e0424182830b01da1082017c07f042a007a00dc5ed0fce006c39e401f89ae0e3401c40158a2601140ab840d000e0e34002829f006608541c4890109ae00bc1e58043003e0052021c73d0d8a1e24137812d016500be28984eb0ac60794089892f002f005c023873d00ee1b1200bc29f002b1c2c00a40078a26001403f856d005e001c0228157015615b403f8901042a003601c84d6800f14641bd83890446013c020826b0211001614f807f002e083c002814b07120034021804100be00d410a80330442016c02e838d00d601640058085000e144c036802f06f60b64181831d01ca020c040406d8a26047429880710216020c2b180e706060392003c20f010a0e2403e80050a3e150407280f51052001c298806d0ac202fa036c8310221001e29780068087083c04385d10162028c0b4800a801b013c082800d023601b416880430ff1021e0558222802f03cc1c680330d8a02441c6873d0dfe1b14122807f00661cf4362812f002d01fe061803b007a033403dc03300f3188400086c4806f0d4c1ff82c9006e0dba03bc3210f1101d601d803c802b01e43584003802a000a015c02b0005008e011800280df02e4001406d8116000a034c6190005019e0e6800280cb0754001406380c6000a030c4a50005017e0b3800280bb0744001405b8396000a02bc1fb0005014e0b5800280a31f0401d875b00a2024436080190f861fbc298853b071a05041c985bf088e1e743c287b106a6014c29082c907fe123c01b88430c220fd202ac56d0b021b1c00c86b480a70ffc25780370c7101463e280190079013e0bb8002809712a4001402f805e000a020c175000500ee12e8002805f010400c8575005e099401d87ef025e0e9c37282df0bea18cc44483890f11011e02d86ac805f00bc020804700960e34356404b8166015c1bb85d0808f0104048803a808309743af40398d8a00e439e402f82d609741d38389071a1b1401e8789005e04bc44486370fba23a437f403b871a1b1201cc12f0486005a018c3cd07a614a416e844f067e00c428081e9096a06041f985a7008d00c622786530caa190c2ff8031024201fc0238114806f14a416e861d0c860eac09e403384ce000a017c94d003216343f7402d82620182010c5630aca047c07240038e3e09843838003005a1ba412380210032175c38e8721005e00dc386803902a21c6c18c80328073000c01780370e1a0984383802d0dd201240108019019e040438982690d96091c2eb871d0e4204bc2298039041e014c16e804500e6088c1368297012a043c0f681170e36206c3f2403980060984383802d0dd200dc38683210e0500de0018261019e04040548712805f1c7c1308003019e1c7408080c30e25000e010804f0e0e1c7c017871300761c0c01c871d0d5e000c37483930e1a00dc38d83190482010430b812b049900de357871d072600ec381802f0e26000c374819110361c5c0258521006d013e130871e807700bc38986af0e3a) (ReplayFast.packedGroup 3 0x3e2003c0050c42000c086807f001e029c04e80e3072600cc34587890426085426b86e500121cf441f823b0dfe09b4003400f800a01ea006c00d000a003c0148074801f00342bc856d001d00360068003014e027406d801100a600cc01d803d00320c9439e87bb00ae02ec3454011802216042b6801d007900460068003014e0274052800500fe1e8439e868b02ba1ddc35286e50dfe00ec10a83af007a135c00e812b0aea1f0c0f680110f6a0e4c0a7878903c214a4444833f09be0b741a9862f0b4617fc06c8030802307b409583af028e1a943bb808f0a420d4c1b5861b0c2a1f742e5862f055603ec13e802d04da)) (q (ReplayFast.packedGroup 1 0x1b140068393006614c43e180b70fc6206c00680190a62111c00286210006023c03f86e50f961e2437f87b5075e0d4c290887f001600dc308873d0a66) (ReplayFast.packedGroup 0 0x4e3007600f401980050c420004001810d000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1954953 : (runProg 6 (evenMask 217) (s1954953,get4 s1954953 0) p1954953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h22 h43 h60 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1954953 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1226,(R u57 Z2499 57),Z3656⟩,⟨(R u71 Z369 71),Z1583,Z2696,(R Z3902 u22 22)⟩,⟨(R u94 Z688 94),(R u101 Z1890 101),(R u57 Z2921 57),Z3998⟩,⟨Z922,(R (R u43 Z2194 43) u44 44),Z3303,Z4108⟩⟩,⟨⟨(R u65 Z67 65),(R u94 (R u90 Z1331 90) 94),Z2583,Z3719⟩,⟨(R u90 Z472 90),Z1611,Z2792,Z3932⟩,⟨Z758,(R u101 Z1937 101),(R u57 Z2954 57),(R Z4016 u22 22)⟩,⟨Z971,(R u101 Z2313 101),Z3328,(R Z4138 u62 62)⟩⟩,⟨⟨Z156,Z1399,(R Z2644 u123 123),Z3782⟩,⟨(R u43 Z509 43),(R u101 (R u65 Z1703 65) 101),Z2824,Z3956⟩,⟨Z808,Z2029,(R u121 Z3143 121),Z4050⟩,⟨(R Z1018 u92 92),Z2374,Z3439,(R Z4162 u60 60)⟩⟩,⟨⟨Z288,(R u94 (R u90 Z1539 90) 94),Z2677,Z3839⟩,⟨(R Z572 u44 44),(R Z1817 u107 107),Z2886,Z3976⟩,⟨Z891,Z2117,Z3252,Z4078⟩,⟨(R u71 Z1172 71),(R Z2434 u107 107),Z3577,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1248 57),(R u121 Z2525 121),Z3665⟩,⟨(R u65 Z424 65),Z1588,(R u101 Z2738 101),Z3910⟩,⟨(R u94 Z698 94),(R u101 Z1899 101),(R u57 Z2925 57),(R Z4003 u22 22)⟩,⟨Z935,(R u108 Z2263 108),Z3307,(R Z4112 u62 62)⟩⟩,⟨⟨(R u65 Z71 65),Z1363,(R Z2592 u122 122),Z3756⟩,⟨Z481,(R (R Z1629 u30 30) u64 64),Z2798,Z3938⟩,⟨Z773,Z1957,(R u57 (R u43 Z3013 43) 57),Z4037⟩,⟨Z994,Z2330,Z3339,Z4149⟩⟩,⟨⟨Z161,Z1459,Z2648,Z3789⟩,⟨Z531,Z1726,Z2841,Z3960⟩,⟨(R u1 Z817 1),Z2049,(R u94 Z3200 94),Z4058⟩,⟨(R Z1070 u69 69),Z2381,Z3452,(R Z4166 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 (R u90 Z1545 90) 94),Z2681,Z3868⟩,⟨(R u108 Z581 108),Z1831,Z2904,(R Z3980 u22 22)⟩,⟨(R u90 Z899 90),(R Z2139 u44 44),(R Z3262 u123 123),Z4086⟩,⟨Z1189,(R Z2457 u44 44),Z3596,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u90 Z1268 90) 121),Z2541,Z3707⟩,⟨Z441,Z1592,Z2754,Z3916⟩,⟨Z728,(R u37 Z1906 37),(R u57 Z2929 57),(R Z4007 u22 22)⟩,⟨Z950,(R u108 Z2268 108),Z3311,Z4125⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1367,Z2616,Z3761⟩,⟨(R u90 Z486 90),(R u94 Z1634 94),Z2805,Z3943⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4041⟩,⟨Z999,Z2344,Z3382,Z4154⟩⟩,⟨⟨Z184,(R u94 Z1477 94),Z2654,Z3823⟩,⟨Z549,Z1755,Z2856,Z3965⟩,⟨(R u65 Z847 65),Z2058,(R Z3233 u64 64),Z4067⟩,⟨(R u94 Z1119 94),(R u43 Z2388 43),Z3503,(R u94 Z1119 94)⟩⟩,⟨⟨(R u71 Z328 71),Z1555,Z2687,Z3882⟩,⟨(R Z621 u5 5),(R Z1844 u44 44),Z2910,Z3987⟩,⟨(R u90 Z905 90),(R u108 Z2144 108),Z3293,Z4094⟩,⟨Z1209,(R u108 Z2462 108),Z3616,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1276 121),Z2565,Z3713⟩,⟨Z453,Z1598,Z2786,Z3925⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),(R u121 Z2942 121),(R Z4012 u22 22)⟩,⟨Z964,(R u108 (R Z2274 u107 107) 108),Z3321,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1389 u92 92) u123 123),Z2627,Z3775⟩,⟨(R u43 Z497 43),Z1659,Z2811,Z3948⟩,⟨Z795,Z2011,(R u57 Z3118 57),Z4046⟩,⟨Z1006,Z2368,Z3433,Z4158⟩⟩,⟨⟨Z191,(R u94 (R u90 Z1532 90) 94),Z2663,Z3830⟩,⟨(R Z568 u44 44),Z1761,Z2863,Z3969⟩,⟨Z864,(R u57 (R u43 Z2080 43) 57),Z3239,Z4074⟩,⟨(R u7 Z1148 7),(R u43 Z2401 43),Z3514,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1560,Z2691,Z3896⟩,⟨Z652,(R u108 Z1858 108),(R u57 Z2916 57),Z3994⟩,⟨(R u90 Z910 90),(R u108 Z2158 108),Z3297,(R Z4100 u62 62)⟩,⟨Z1219,(R u108 Z2479 108),Z3620,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1227,(R u121 Z2516 121),Z3658⟩,⟨Z386,Z1584,(R u37 Z2719 37),Z3905⟩,⟨(R u94 Z692 94),(R u101 Z1891 101),(R u57 Z2922 57),(R Z4000 u22 22)⟩,⟨Z924,(R (R u43 Z2195 43) u44 44),Z3304,Z4109⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z2588 u122 122),Z3721⟩,⟨(R u90 Z476 90),Z1623,Z2793,(R Z3934 u60 60)⟩,⟨Z768,(R u101 Z1938 101),(R u57 Z3010 57),Z4034⟩,⟨Z973,(R u101 Z2316 101),Z3333,Z4139⟩⟩,⟨⟨Z158,Z1400,(R Z2645 u123 123),Z3784⟩,⟨(R u43 Z512 43),(R u101 (R u65 Z1704 65) 101),Z2829,(R Z3957 u60 60)⟩,⟨Z809,Z2030,(R u121 Z3144 121),Z4052⟩,⟨(R Z1020 u92 92),Z2377,Z3445,(R Z4163 u62 62)⟩⟩,⟨⟨Z289,(R u94 Z1542 94),Z2678,Z3841⟩,⟨(R u108 Z576 108),Z1818,Z2887,(R Z3977 u60 60)⟩,⟨(R u90 Z892 90),Z2126,(R Z3258 u123 123),Z4080⟩,⟨(R u71 Z1174 71),Z2435,Z3578,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1250 57),(R u121 Z2529 121),Z3670⟩,⟨(R u65 Z428 65),Z1589,(R u101 Z2740 101),Z3912⟩,⟨Z700,(R u101 Z1901 101),(R u57 Z2926 57),(R Z4004 u22 22)⟩,⟨Z940,(R u108 Z2264 108),Z3308,Z4113⟩⟩,⟨⟨Z87,Z1364,(R Z2593 u122 122),Z3758⟩,⟨(R u90 Z482 90),(R (R Z1630 u30 30) u64 64),Z2799,Z3939⟩,⟨Z774,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57),Z4038⟩,⟨Z995,Z2336,Z3341,(R Z4151 u62 62)⟩⟩,⟨⟨Z179,Z1463,Z2650,Z3791⟩,⟨(R Z541 u107 107),Z1732,Z2843,(R Z3961 u22 22)⟩,⟨(R u1 Z823 1),Z2051,(R Z3205 u122 122),Z4059⟩,⟨(R u94 Z1113 94),Z2382,Z3458,(R Z4167 u62 62)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1550 94),Z2682,Z3875⟩,⟨(R Z593 u92 92),(R Z1839 u44 44),Z2906,Z3982⟩,⟨(R u90 Z901 90),(R Z2140 u44 44),(R Z3263 u123 123),Z4089⟩,⟨Z1191,(R (R Z2458 u44 44) u64 64),Z3613,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u90 Z1270 90) 121),Z2559,Z3708⟩,⟨Z444,Z1594,Z2765,Z3919⟩,⟨(R u71 Z736 71),(R u37 Z1907 37),(R u121 Z2939 121),(R Z4008 u22 22)⟩,⟨Z952,(R u108 Z2269 108),Z3314,(R Z4128 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1381,Z2618,Z3762⟩,⟨Z488,(R u94 Z1636 94),Z2806,Z3944⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),Z3105,Z4043⟩,⟨Z1000,Z2358,Z3384,(R Z4155 u60 60)⟩⟩,⟨⟨Z186,(R u94 (R u90 Z1527 90) 94),Z2657,Z3826⟩,⟨Z552,Z1757,Z2858,Z3966⟩,⟨(R u65 Z849 65),(R u57 (R u43 Z2067 43) 57),(R Z3234 u64 64),Z4070⟩,⟨(R u94 Z1122 94),(R u43 Z2389 43),Z3509,(R u94 Z1122 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1557,Z2688,Z3883⟩,⟨Z626,(R u108 Z1846 108),Z2911,Z3990⟩,⟨Z906,(R u108 Z2147 108),Z3294,Z4096⟩,⟨Z1212,(R u108 Z2466 108),Z3617,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2571,Z3715⟩,⟨Z458,Z1600,Z2788,Z3926⟩,⟨(R u71 Z748 71),(R u37 Z1911 37),(R u121 Z2943 121),(R Z4013 u22 22)⟩,⟨Z966,Z2276,Z3322,Z4135⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1390 u92 92) u123 123),Z2632,Z3776⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),Z2813,Z3951⟩,⟨Z799,Z2023,(R u121 Z3132 121),(R Z4047 u60 60)⟩,⟨Z1009,Z2369,Z3434,(R Z4159 u60 60)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u94 (R u90 Z1533 90) 94),Z2666,Z3831⟩,⟨(R Z569 u44 44),Z1765,(R Z2881 u64 64),Z3971⟩,⟨Z868,(R u121 Z2096 121),Z3241,Z4075⟩,⟨(R u71 Z1161 71),Z2411,Z3515,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1562,Z2692,Z3898⟩,⟨(R Z675 u30 30),(R u108 Z1859 108),(R u57 Z2917 57),Z3995⟩,⟨Z913,(R Z2168 u122 122),Z3300,Z4102⟩,⟨Z1220,Z2485,Z3652,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1232,(R u121 Z2519 121),Z3660⟩,⟨(R u65 Z415 65),Z1585,(R u101 Z2729 101),Z3906⟩,⟨(R u94 Z694 94),(R u101 Z1892 101),(R u57 Z2923 57),(R Z4001 u22 22)⟩,⟨Z926,(R u108 Z2261 108),Z3305,Z4110⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R Z2589 u122 122),Z3722⟩,⟨(R u90 Z478 90),(R Z1627 u30 30),Z2795,(R Z3935 u62 62)⟩,⟨Z770,(R u101 Z1939 101),(R u57 (R u43 Z3011 43) 57),Z4035⟩,⟨Z991,Z2325,Z3335,Z4147⟩⟩,⟨⟨Z159,Z1402,(R Z2646 u123 123),Z3786⟩,⟨Z522,Z1712,Z2834,(R Z3958 u62 62)⟩,⟨Z810,Z2031,(R u121 Z3150 121),Z4053⟩,⟨(R Z1021 u92 92),Z2378,Z3446,Z4164⟩⟩,⟨⟨(R Z298 u69 69),(R u94 (R u90 Z1543 90) 94),Z2679,Z3861⟩,⟨Z577,Z1819,Z2889,(R Z3978 u62 62)⟩,⟨Z894,Z2135,(R Z3259 u123 123),Z4083⟩,⟨(R u71 Z1175 71),Z2437,Z3579,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1251 57),(R u121 Z2532 121),Z3689⟩,⟨Z436,Z1590,Z2748,Z3913⟩,⟨(R u7 Z719 7),(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),(R Z4005 u22 22)⟩,⟨Z945,(R u108 Z2265 108),Z3309,Z4114⟩⟩,⟨⟨Z88,Z1365,Z2594,Z3759⟩,⟨(R u90 Z483 90),(R Z1631 u64 64),Z2801,Z3940⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R u57 (R u43 Z3015 43) 57),Z4039⟩,⟨Z996,Z2340,Z3373,Z4152⟩⟩,⟨⟨Z181,(R Z1469 u30 30),Z2651,Z3792⟩,⟨(R Z544 u107 107),Z1749,Z2850,Z3963⟩,⟨(R u65 Z840 65),Z2056,Z3211,(R Z4063 u62 62)⟩,⟨(R u94 Z1116 94),(R u43 Z2383 43),Z3463,(R u94 Z1116 94)⟩⟩,⟨⟨(R u71 Z321 71),Z1553,Z2683,Z3880⟩,⟨Z602,(R Z1842 u44 44),Z2908,Z3984⟩,⟨Z902,(R Z2141 u44 44),Z3291,Z4090⟩,⟨Z1200,(R (R Z2460 u44 44) u64 64),Z3614,Z1200⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u90 Z1271 90) 121),Z2560,Z3710⟩,⟨Z447,Z1595,Z2780,Z3920⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),(R u121 Z2940 121),(R Z4010 u22 22)⟩,⟨Z958,(R u108 (R Z2270 u107 107) 108),Z3316,(R Z4129 u62 62)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1384,Z2619,Z3763⟩,⟨Z493,Z1641,Z2807,Z3945⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57),Z4044⟩,⟨Z1002,Z2361,Z3390,(R Z4156 u62 62)⟩⟩,⟨⟨Z187,(R u94 Z1530 94),Z2659,Z3828⟩,⟨Z554,Z1758,Z2859,Z3967⟩,⟨(R u65 Z851 65),(R u57 Z2070 57),(R Z3235 u64 64),Z4072⟩,⟨Z1125,Z2392,Z3510,Z1125⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1558,Z2689,Z3885⟩,⟨(R Z649 u69 69),(R u108 Z1849 108),(R u57 Z2914 57),Z3992⟩,⟨(R u90 Z907 90),(R u108 Z2154 108),Z3295,(R Z4098 u60 60)⟩,⟨Z1213,(R u108 Z2468 108),Z3618,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 (R u90 Z1319 90) 94),Z2577,Z3716⟩,⟨(R u90 Z469 90),Z1603,Z2790,Z3928⟩,⟨(R u71 Z749 71),(R u101 Z1932 101),(R u121 Z2944 121),(R (R Z4014 u22 22) u60 60)⟩,⟨Z969,(R u37 Z2291 37),Z3325,Z4136⟩⟩,⟨⟨Z141,(R (R Z1391 u92 92) u123 123),(R Z2641 u123 123),Z3778⟩,⟨(R u43 Z500 43),(R u101 (R u65 Z1692 65) 101),Z2815,Z3953⟩,⟨Z801,Z2025,(R u121 Z3137 121),(R Z4048 u62 62)⟩,⟨Z1012,Z2370,Z3436,(R Z4160 u62 62)⟩⟩,⟨⟨Z284,(R u94 (R u90 Z1537 90) 94),Z2674,Z3833⟩,⟨(R Z570 u44 44),(R u43 Z1773 43),(R Z2884 u64 64),Z3973⟩,⟨Z880,(R u121 Z2100 121),Z3246,(R Z4076 u60 60)⟩,⟨(R u71 Z1163 71),Z2418,Z3572,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1565,Z2693,Z3900⟩,⟨(R Z678 u30 30),Z1867,(R u57 Z2918 57),(R Z3996 u60 60)⟩,⟨Z917,(R (R u43 Z2191 43) u44 44),Z3301,Z4105⟩,⟨Z1224,Z2488,Z3653,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1235,(R u121 Z2523 121),Z3663⟩,⟨(R u65 Z422 65),Z1586,(R u101 Z2732 101),Z3908⟩,⟨(R u94 Z695 94),(R u101 Z1898 101),(R u57 Z2924 57),(R Z4002 u22 22)⟩,⟨Z932,(R u108 Z2262 108),Z3306,(R Z4111 u60 60)⟩⟩,⟨⟨(R u65 Z70 65),Z1362,(R Z2591 u122 122),Z3724⟩,⟨(R u90 Z480 90),(R (R Z1628 u30 30) u64 64),Z2797,(R Z3936 u62 62)⟩,⟨Z771,(R u101 Z1940 101),(R u57 Z3012 57),Z4036⟩,⟨Z992,Z2329,Z3337,Z4148⟩⟩,⟨⟨Z160,Z1411,Z2647,Z3787⟩,⟨Z525,Z1723,Z2837,Z3959⟩,⟨Z811,Z2034,(R u94 Z3199 94),Z4055⟩,⟨(R Z1022 u92 92),Z2379,Z3449,(R (R Z4165 u60 60) u62 62)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 (R u90 Z1544 90) 94),Z2680,Z3866⟩,⟨(R u108 Z579 108),Z1824,Z2894,Z3979⟩,⟨(R u90 Z895 90),(R Z2138 u44 44),(R Z3260 u123 123),Z4085⟩,⟨Z1182,(R (R Z2456 u44 44) u64 64),Z3589,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u90 Z1265 90) 121),Z2537,Z3690⟩,⟨Z440,Z1591,Z2753,Z3914⟩,⟨(R u7 Z722 7),Z1905,(R u57 Z2928 57),(R Z4006 u22 22)⟩,⟨Z948,(R u108 Z2266 108),Z3310,Z4115⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1366,Z2615,Z3760⟩,⟨(R u90 Z485 90),(R (R Z1632 u30 30) u64 64),Z2803,(R Z3941 u22 22)⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),(R u108 Z3095 108),Z4040⟩,⟨Z997,Z2342,Z3375,Z4153⟩⟩,⟨⟨Z183,(R Z1470 u30 30),Z2653,Z3820⟩,⟨Z546,Z1754,Z2855,Z3964⟩,⟨(R u65 Z845 65),Z2057,(R Z3232 u64 64),Z4066⟩,⟨(R u94 Z1117 94),Z2385,Z3495,(R u94 Z1117 94)⟩⟩,⟨⟨(R u71 Z327 71),Z1554,Z2684,Z3881⟩,⟨Z605,(R Z1843 u44 44),Z2909,Z3986⟩,⟨(R u90 Z904 90),(R Z2143 u44 44),Z3292,Z4092⟩,⟨Z1202,(R (R Z2461 u44 44) u64 64),Z3615,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1274 121),Z2562,Z3712⟩,⟨Z451,Z1597,Z2784,Z3922⟩,⟨(R u71 Z740 71),(R u37 Z1909 37),(R u121 Z2941 121),(R Z4011 u22 22)⟩,⟨Z961,(R u108 (R Z2271 u107 107) 108),Z3319,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1388 u92 92),Z2621,Z3764⟩,⟨Z496,(R Z1657 u92 92),Z2808,Z3947⟩,⟨Z790,(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57),Z4045⟩,⟨Z1003,Z2362,Z3432,Z4157⟩⟩,⟨⟨Z189,(R u94 (R u90 Z1531 90) 94),Z2660,Z3829⟩,⟨Z567,Z1760,Z2862,Z3968⟩,⟨(R u65 Z853 65),(R u57 Z2074 57),(R Z3236 u64 64),Z4073⟩,⟨(R u7 Z1139 7),(R u43 Z2394 43),Z3512,(R u7 Z1139 7)⟩⟩,⟨⟨Z334,Z1559,Z2690,Z3886⟩,⟨(R Z651 u69 69),(R u108 Z1853 108),(R u57 Z2915 57),Z3993⟩,⟨(R u90 Z908 90),(R u108 Z2156 108),Z3296,(R Z4099 u62 62)⟩,⟨Z1215,(R u108 Z2473 108),Z3619,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 (R u90 Z1320 90) 94),Z2580,Z3718⟩,⟨Z470,Z1606,Z2791,Z3930⟩,⟨(R u71 Z751 71),(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z4015 u22 22) u62 62)⟩,⟨Z970,(R u101 Z2304 101),Z3327,(R Z4137 u60 60)⟩⟩,⟨⟨Z155,(R (R Z1392 u92 92) u123 123),(R Z2642 u123 123),Z3780⟩,⟨(R u43 Z503 43),(R u101 (R u65 Z1698 65) 101),Z2821,Z3955⟩,⟨Z807,Z2028,(R u121 Z3142 121),Z4049⟩,⟨(R Z1017 u92 92),Z2373,Z3437,Z4161⟩⟩,⟨⟨Z285,(R u94 (R u90 Z1538 90) 94),Z2675,Z3837⟩,⟨(R Z571 u44 44),(R Z1813 u107 107),(R Z2885 u64 64),Z3975⟩,⟨(R (R Z889 u22 22) u26 26),(R Z2112 u107 107),Z3247,(R Z4077 u62 62)⟩,⟨(R u71 Z1165 71),(R Z2430 u107 107),Z3575,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1566,Z2694,(R Z3901 u22 22)⟩,⟨(R u94 Z681 94),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),(R Z3997 u62 62)⟩,⟨Z919,(R (R u43 Z2193 43) u44 44),Z3302,Z4107⟩,⟨Z1225,(R u57 Z2490 57),Z3654,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1954953 ok1954953)
