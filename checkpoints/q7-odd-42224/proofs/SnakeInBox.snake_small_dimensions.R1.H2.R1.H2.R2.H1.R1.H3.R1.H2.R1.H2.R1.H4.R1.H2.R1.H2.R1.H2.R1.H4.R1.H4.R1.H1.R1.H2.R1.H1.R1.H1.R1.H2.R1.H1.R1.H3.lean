import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2401355 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12550824083) (lf 16175145129) (lf 141839281831940)) (node (lf 99516071190661) (lf 12752126112) (lf 2056371) (lf 99516071190661)) (node (lf 12819095703) (lf 14698569875) (lf 3408153) (lf 12819095703)) (node (lf 89464347826477860678582308) (lf 9298167940976811278492) (lf 3482023) (lf 89464347826477860678582308))) (node (node (lf 10268778629) (lf 100617327796375) (lf 62129722466349) (lf 10268778629)) (node (lf 47832447000599) (lf 21878194247) (lf 16577650871) (lf 47832447000599)) (node (lf 1306066984232058915) (lf 9076798002144061571270) (lf 3473717) (lf 1306066984232058915)) (node (lf 32438613270563) (lf 106390194929471084095537232) (lf 3473791) (lf 32438613270563))) (node (node (lf 1433759) (lf 1414164371814563866) (lf 8855504637150434525356) (lf 1433759)) (node (lf 88520954929289) (lf 1044953874766004360) (lf 139105000063196) (lf 88520954929289)) (node (lf 125905692565667) (lf 15101272217) (lf 3227975) (lf 125905692565667)) (node (lf 7449485359) (lf 13134568226422339960868) (lf 1867876) (lf 7449485359))) (node (node (lf 7748434236364146507923) (lf 69823216705591) (lf 1144045712696983726) (lf 7748434236364146507923)) (node (lf 1286173) (lf 1712209) (lf 70927023743073) (lf 1286173)) (node (lf 56628003282983) (lf 53332555702301) (lf 3440993) (lf 56628003282983)) (node (lf 11879686313) (lf 8781695141208057757862) (lf 11879686313) (lf 11879686313)))) (node (node (node (lf 10872832132) (lf 12148162724) (lf 15906726115) (lf 10872832132)) (node (lf 117108525670533) (lf 12752126112) (lf 1126035161941164210) (lf 117108525670533)) (node (lf 53328528777241) (lf 121510330785941) (lf 3522841) (lf 53328528777241)) (node (lf 97318121824421) (lf 69825498701911) (lf 3187075) (lf 97318121824421))) (node (node (lf 11342585993) (lf 855784546461073558) (lf 139104127639781) (lf 11342585993)) (node (lf 100615985488019) (lf 14027382981) (lf 16980599003) (lf 100615985488019)) (node (lf 11476983971) (lf 9076798002144061472918) (lf 3408183) (lf 11476983971)) (node (lf 129205167055019) (lf 106390194929469984315408416) (lf 1277980) (lf 129205167055019))) (node (node (lf 5435957257) (lf 1126004372998013082) (lf 69826572574823) (lf 5435957257)) (node (lf 972865490711117960) (lf 15705260236) (lf 1720445434923434046) (lf 972865490711117960)) (node (lf 125905424130181) (lf 14967087323) (lf 3244363) (lf 125905424130181)) (node (lf 12819226795) (lf 1044961022799544484) (lf 2080894) (lf 12819226795))) (node (node (lf 15944596496389) (lf 69823216672799) (lf 111225898279995991998988336) (lf 15944596496389)) (node (lf 720662262378037388) (lf 15101206733) (lf 3227907) (lf 720662262378037388)) (node (lf 127005875314855) (lf 139103053766869) (lf 3375461) (lf 127005875314855)) (node (lf 16174686377) (lf 1908841) (lf 16174686377) (lf 16174686377)))) (node (node (node (lf 11074117765) (lf 12148048020) (lf 16040943787) (lf 11074117765)) (node (lf 7822122132367603810436) (lf 15369609413) (lf 827477) (lf 7822122132367603810436)) (node (lf 10805829785) (lf 990909030104334484) (lf 3375401) (lf 10805829785)) (node (lf 128104984289447) (lf 123710025195679) (lf 3416479) (lf 128104984289447))) (node (node (lf 24740957888517) (lf 1107989974220062870) (lf 132507057823949) (lf 24740957888517)) (node (lf 963857191877664914) (lf 15638143173) (lf 17114816699) (lf 963857191877664914)) (node (lf 29140078370853) (lf 48934106603545) (lf 3522871) (lf 29140078370853)) (node (lf 1053944579064430763) (lf 1013431976446263456) (lf 125356405981236) (lf 1053944579064430763))) (node (node (lf 14026940553) (lf 68723570860085) (lf 140203907735783) (lf 14026940553)) (node (lf 50031738724379) (lf 14832771277) (lf 140203773386943) (lf 50031738724379)) (node (lf 125906229436549) (lf 14967070931) (lf 3424599) (lf 125906229436549)) (node (lf 16040583343) (lf 1612349146718330950) (lf 16040583343) (lf 16040583343))) (node (node (lf 46732801155093) (lf 12819325087) (lf 1085498367650955440) (lf 46732801155093)) (node (lf 990879889489035404) (lf 15101206673) (lf 3482023) (lf 990879889489035404)) (node (lf 1035923583082487970) (lf 139103322218709) (lf 3506535) (lf 1035923583082487970)) (node (lf 12282405043) (lf 62129454227497) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 1122313) (lf 1396146674501730326) (lf 68726792478765) (lf 1122313)) (node (lf 30238247673875) (lf 125908377247941) (lf 17114783959) (lf 30238247673875)) (node (lf 15100813469) (lf 1540279456911376406) (lf 3522861) (lf 15100813469)) (node (lf 1044931881915957384) (lf 1008928926708973726) (lf 3539325) (lf 1044931881915957384))) (node (node (lf 918828891648401540) (lf 31339772715033) (lf 139104127590605) (lf 918828891648401540)) (node (lf 84628054252200188107210772) (lf 972891882010476680) (lf 14020102025498287898684) (lf 84628054252200188107210772)) (node (lf 95119098552483) (lf 14564384981) (lf 3277119) (lf 95119098552483)) (node (lf 1062946280693907620) (lf 15369789603) (lf 125358553464916) (lf 1062946280693907620))) (node (node (lf 10403094675) (lf 33538661785629) (lf 140203773452463) (lf 10403094675)) (node (lf 120407194820755) (lf 13758931085) (lf 1148555359906676926) (lf 120407194820755)) (node (lf 1368103) (lf 1810525) (lf 3490139) (lf 1368103)) (node (lf 62125695639569) (lf 131407277777095) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 117108525670547) (lf 17114325175) (lf 2023635) (lf 117108525670547)) (node (lf 10805829783) (lf 14698586323) (lf 3260687) (lf 10805829783)) (node (lf 57727112241189) (lf 121510330736797) (lf 3309935) (lf 57727112241189)) (node (lf 12550856883) (lf 16175145191) (lf 12550856883) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 1925227) (lf 1204357)) (node (lf 117108257235077) (lf 1556656) (lf 1859795) (lf 117108257235077)) (node (lf 14966579351) (lf 981902380739747986) (lf 3424537) (lf 14966579351)) (node (lf 89464347790445215167578120) (lf 1826911) (lf 3539313) (lf 89464347790445215167578120))) (node (node (lf 11342520453) (lf 105015642742935) (lf 68726792233005) (lf 11342520453)) (node (lf 100615582834835) (lf 21878325319) (lf 1144050110474928310) (lf 100615582834835)) (node (lf 11208532131) (lf 8191327264458147414166) (lf 3506485) (lf 11208532131)) (node (lf 58827831877675) (lf 106389051217826615441096736) (lf 3506559) (lf 58827831877675))) (node (node (lf 11678236816) (lf 855786745484361882) (lf 9298240007368015970476) (lf 11678236816)) (node (lf 720660063086346376) (lf 181426532859980) (lf 16980476124) (lf 720660063086346376)) (node (lf 125906229436579) (lf 1008925627905638552) (lf 3342663) (lf 125906229436579)) (node (lf 11879702699) (lf 130307497681061) (lf 1884262) (lf 11879702699))) (node (node (lf 1220629) (lf 69823216705583) (lf 1974385) (lf 1220629)) (node (lf 85837127663781805736280084) (lf 62128917192781) (lf 70926889525345) (lf 85837127663781805736280084)) (node (lf 56628540153895) (lf 68725987057693) (lf 3490145) (lf 56628540153895)) (node (lf 11879686289) (lf 9076843046387410583718) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 10000343173) (lf 12148162708) (lf 16846266603) (lf 10000343173)) (node (lf 117110136348821) (lf 1441952) (lf 1024101) (lf 117110136348821)) (node (lf 53328528744465) (lf 990910679573217476) (lf 3522845) (lf 53328528744465)) (node (lf 92919941079177) (lf 53332690001951) (lf 3219847) (lf 92919941079177))) (node (node (lf 11342651529) (lf 1107989974220161190) (lf 130307900350637) (lf 11342651529)) (node (lf 118209782145171) (lf 14564253893) (lf 16980598971) (lf 118209782145171)) (node (lf 8338730055520019054755) (lf 9076798001593970114710) (lf 3424567) (lf 8338730055520019054755)) (node (lf 129205167022243) (lf 123710025212113) (lf 1376296) (lf 129205167022243))) (node (node (lf 9731940489) (lf 1126002723126591642) (lf 62129856897071) (lf 9731940489)) (node (lf 1269787) (lf 1679437) (lf 1720445434923302974) (lf 1269787)) (node (lf 99517413499013) (lf 14832853203) (lf 3178833) (lf 99517413499013)) (node (lf 16040452267) (lf 1062975421309026468) (lf 16040452267) (lf 16040452267))) (node (node (lf 29139004497941) (lf 11732696719070832476190) (lf 111225898279995991730552880) (lf 29139004497941)) (node (lf 990879889489084564) (lf 16174948557) (lf 3252619) (lf 990879889489084564)) (node (lf 127005875298467) (lf 121510733455517) (lf 3359079) (lf 127005875298467)) (node (lf 132503030800529) (lf 62129454243941) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 11074183301) (lf 1499191) (lf 9224444023324234498218) (lf 11074183301)) (node (lf 7822230220957885309074) (lf 15369674949) (lf 827445) (lf 7822230220957885309074)) (node (lf 15100813471) (lf 990910679573102740) (lf 3408169) (lf 15100813471)) (node (lf 792726454291169416) (lf 140202833862871) (lf 3441021) (lf 792726454291169416))) (node (node (lf 42334217805837) (lf 9076653868811560468630) (lf 132507057823917) (lf 42334217805837)) (node (lf 963870386419859607) (lf 15637979273) (lf 16846250171) (lf 963870386419859607)) (node (lf 24741763391493) (lf 53332287348761) (lf 3359035) (lf 24741763391493)) (node (lf 1417261) (lf 1013430876934635680) (lf 1474612) (lf 1417261))) (node (node (lf 11879587985) (lf 33539064438813) (lf 132507192058031) (lf 11879587985)) (node (lf 102815008792731) (lf 15906513101) (lf 1148555360443678942) (lf 102815008792731)) (node (lf 6641602578041397330052) (lf 16846151899) (lf 3473751) (lf 6641602578041397330052)) (node (lf 1450033) (lf 1612349146718330918) (lf 1450033) (lf 1450033))) (node (node (lf 99516071190675) (lf 17114325179) (lf 1085497268139327664) (lf 99516071190675)) (node (lf 4228128799) (lf 16174948497) (lf 3547567) (lf 4228128799)) (node (lf 1035927981531660455) (lf 123709890928797) (lf 3178857) (lf 1035927981531660455)) (node (lf 12550840499) (lf 1621357445551800420) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 22541666164741) (lf 11437260579666835849238) (lf 68727060930661) (lf 22541666164741)) (node (lf 47830433718291) (lf 125908377182341) (lf 17114783927) (lf 47830433718291)) (node (lf 10805780625) (lf 12617996333166656798742) (lf 3375413) (lf 10805780625)) (node (lf 1044931881915941000) (lf 1144037465621479582) (lf 3359103) (lf 1044931881915941000))) (node (node (lf 148437157003280) (lf 31339638497305) (lf 139104127590573) (lf 148437157003280)) (node (lf 84628054252196339615170568) (lf 1044949476048404616) (lf 139105000063196) (lf 84628054252196339615170568)) (node (lf 99517145063587) (lf 14564384921) (lf 3350935) (lf 99517145063587)) (node (lf 1062946280693907596) (lf 15772475619) (lf 1736788) (lf 1062946280693907596))) (node (node (lf 12013707411) (lf 68723570810909) (lf 1080995317913796782) (lf 12013707411)) (node (lf 120409073868947) (lf 15906611405) (lf 1148553160883421374) (lf 120409073868947)) (node (lf 30239321546787) (lf 53332555816989) (lf 3318163) (lf 30239321546787)) (node (lf 11879702701) (lf 131407143297191) (lf 11879702701) (lf 11879702701))) (node (node (lf 117110136283283) (lf 17114325167) (lf 2023603) (lf 117110136283283)) (node (lf 10671579287) (lf 14295916691) (lf 3293455) (lf 10671579287)) (node (lf 57727649128487) (lf 139103053717661) (lf 3375473) (lf 57727649128487)) (node (lf 12282388643) (lf 15638257833) (lf 12282388643) (lf 12282388643))))) (node (node (node (node (lf 1335429) (lf 11363464596172608667668) (lf 7449976939) (lf 1335429)) (node (lf 117110136316053) (lf 1556640) (lf 1859763) (lf 117110136316053)) (node (lf 14966841503) (lf 1744981) (lf 3473689) (lf 14966841503)) (node (lf 89464347826477860678582280) (lf 53332690034775) (lf 3252619) (lf 89464347826477860678582280))) (node (node (lf 92919001391241) (lf 135802505322647) (lf 132507057873125) (lf 92919001391241)) (node (lf 100615985504407) (lf 15503909063) (lf 17114833147) (lf 100615985504407)) (node (lf 11476967587) (lf 9076798002144061571222) (lf 3522869) (lf 11476967587)) (node (lf 102815948431523) (lf 106390194929471084095537184) (lf 3539327) (lf 102815948431523))) (node (node (lf 1187857) (lf 1126004372998078634) (lf 1957999) (lf 1187857)) (node (lf 972861642219094152) (lf 1794253) (lf 2089087) (lf 972861642219094152)) (node (lf 99517145063557) (lf 1794139) (lf 3162443) (lf 99517145063557)) (node (lf 11879702695) (lf 1062977070778040516) (lf 1966192) (lf 11879702695))) (node (node (lf 15944596496403) (lf 69823216705567) (lf 62129856946257) (lf 15944596496403)) (node (lf 88521223397525) (lf 62128917192721) (lf 3187075) (lf 88521223397525)) (node (lf 100616656707747) (lf 123709890978005) (lf 3514795) (lf 100616656707747)) (node (lf 132503030833297) (lf 9076870068535266164902) (lf 132503030833297) (lf 132503030833297)))) (node (node (node (lf 11074084997) (lf 99517749035156) (lf 15906726059) (lf 11074084997)) (node (lf 117110136283269) (lf 1613893) (lf 1024085) (lf 117110136283269)) (node (lf 10625756950164884652048) (lf 990910679573217428) (lf 3326241) (lf 10625756950164884652048)) (node (lf 128104447402149) (lf 69825498701855) (lf 3375485) (lf 128104447402149))) (node (node (lf 756688309946753156) (lf 1107989974220161174) (lf 139104127639725) (lf 756688309946753156)) (node (lf 118209782210711) (lf 14564335815) (lf 17114816747) (lf 118209782210711)) (node (lf 1351717) (lf 1777753) (lf 3473719) (lf 1351717)) (node (lf 837765199746654370) (lf 1013431976714764448) (lf 1409068) (lf 837765199746654370))) (node (node (lf 10805715085) (lf 33539064504365) (lf 13503584177088541573166) (lf 10805715085)) (node (lf 32437673631771) (lf 7315529805) (lf 14093889002892771967038) (lf 32437673631771)) (node (lf 125906229502117) (lf 16846135515) (lf 3359063) (lf 125906229502117)) (node (lf 12819226791) (lf 1062977070777794724) (lf 12819226791) (lf 12819226791))) (node (node (lf 46731190542357) (lf 12819325111) (lf 111225898279994892218925104) (lf 46731190542357)) (node (lf 990879889489084556) (lf 132505178579089) (lf 3350935) (lf 990879889489084556)) (node (lf 127005875364007) (lf 139103053766813) (lf 3424615) (lf 127005875364007)) (node (lf 16174686353) (lf 57731273498665) (lf 16174686353) (lf 16174686353)))) (node (node (node (lf 13221666949) (lf 1396149973103861798) (lf 1941613) (lf 13221666949)) (node (lf 7822230220957885309060) (lf 14295801989) (lf 696373) (lf 7822230220957885309060)) (node (lf 10805813401) (lf 1540282755513507910) (lf 3457321) (lf 10805813401)) (node (lf 1044931881915957412) (lf 140202833862815) (lf 3473789) (lf 1044931881915957412))) (node (node (lf 95118293082253) (lf 31339772813353) (lf 139104396091597) (lf 95118293082253)) (node (lf 963870386419851410) (lf 15638143113) (lf 16846119099) (lf 963870386419851410)) (node (lf 55528357437477) (lf 53332287332377) (lf 3391803) (lf 55528357437477)) (node (lf 90673421238059478307602444) (lf 15504023779) (lf 1490998) (lf 90673421238059478307602444))) (node (node (lf 14027071633) (lf 68723570860077) (lf 140203907735727) (lf 14027071633)) (node (lf 102814874558611) (lf 14832738501) (lf 1148555360443678910) (lf 102814874558611)) (node (lf 8412490009117514285188) (lf 14967070875) (lf 3490135) (lf 8412490009117514285188)) (node (lf 26941055115281) (lf 13208364209916567142438) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 117108257235091) (lf 12819292335) (lf 2056439) (lf 117108257235091)) (node (lf 6375612447) (lf 1080987069898653840) (lf 3211535) (lf 6375612447)) (node (lf 1035927981531652258) (lf 139103322218653) (lf 3228009) (lf 1035927981531652258)) (node (lf 12148170915) (lf 132506789404901) (lf 12148170915) (lf 12148170915)))) (node (node (node (lf 22541666230281) (lf 1396149973036613654) (lf 62129722662957) (lf 22541666230281)) (node (lf 30238650343447) (lf 1026937276964839556) (lf 16577781975) (lf 30238650343447)) (node (lf 15100813457) (lf 1540282755446259734) (lf 3391797) (lf 15100813457)) (node (lf 1400875) (lf 1843297) (lf 3383707) (lf 1400875))) (node (node (lf 1302673) (lf 1414164371881812010) (lf 130307497500845) (lf 1302673)) (node (lf 84628054252200188107210760) (lf 1044953874094915720) (lf 16980590828) (lf 84628054252200188107210760)) (node (lf 125905424130211) (lf 15101272277) (lf 3547567) (lf 125905424130211)) (node (lf 1062944631225090188) (lf 15504007331) (lf 1753174) (lf 1062944631225090188))) (node (node (lf 14161191059) (lf 68723570745373) (lf 1144046262788374702) (lf 14161191059)) (node (lf 981871590655615122) (lf 14832738445) (lf 70927023841393) (lf 981871590655615122)) (node (lf 56627600613411) (lf 68725987057749) (lf 3375457) (lf 56627600613411)) (node (lf 11879702697) (lf 9076870068535266394310) (lf 11879702697) (lf 11879702697))) (node (node (lf 99516339658901) (lf 17114325151) (lf 2056419) (lf 99516339658901)) (node (lf 12819095707) (lf 14698602707) (lf 3326223) (lf 12819095707)) (node (lf 57728185999399) (lf 139103053652125) (lf 3408241) (lf 57728185999399)) (node (lf 12282388627) (lf 16175145189) (lf 12282388627) (lf 12282388627))))) (node (node (node (node (lf 1335443) (lf 99517816152213) (lf 16040960235) (lf 1335443)) (node (lf 99516339626117) (lf 12752126112) (lf 1728691) (lf 99516339626117)) (node (lf 53328528793625) (lf 119311307530437) (lf 3490073) (lf 53328528793625)) (node (lf 89464347826477860678565896) (lf 69825498701915) (lf 3449251) (lf 89464347826477860678565896))) (node (node (lf 10268844169) (lf 135801968320663) (lf 139104396091627) (lf 10268844169)) (node (lf 118209782161559) (lf 15436792007) (lf 16980599019) (lf 118209782161559)) (node (lf 12013838499) (lf 9076770979996205891734) (lf 3359031) (lf 12013838499)) (node (lf 129205167038635) (lf 106390194929471083827036192) (lf 1245208) (lf 129205167038635))) (node (node (lf 2214731785) (lf 1126004372998078618) (lf 62129856929895) (lf 2214731785)) (node (lf 972865490711134344) (lf 1925339) (lf 1720445434923434078) (lf 972865490711134344)) (node (lf 125906229469349) (lf 1558297154291458074) (lf 3195211) (lf 125906229469349)) (node (lf 11745452199) (lf 1062977070778040484) (lf 2064508) (lf 11745452199))) (node (node (lf 46730922074131) (lf 69823216672815) (lf 111225898279995991999184944) (lf 46730922074131)) (node (lf 121506572230805) (lf 1513271052884082704) (lf 3195139) (lf 121506572230805)) (node (lf 100617059377319) (lf 139103322218715) (lf 3539297) (lf 100617059377319)) (node (lf 11879653521) (lf 9076870067985174806694) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 13221568645) (lf 99517749035156) (lf 16846282987) (lf 13221568645)) (node (lf 6641530511650192507012) (lf 14295867589) (lf 1024053) (lf 6641530511650192507012)) (node (lf 10805829789) (lf 972894631594852500) (lf 3359011) (lf 10805829789)) (node (lf 97318121824393) (lf 140202833862875) (lf 3391869) (lf 97318121824393))) (node (node (lf 24740957921293) (lf 1107986125593821334) (lf 139104396091621) (lf 24740957921293)) (node (lf 819742003801809042) (lf 15638143175) (lf 17114816731) (lf 819742003801809042)) (node (lf 24741763391523) (lf 53332287348821) (lf 3506487) (lf 24741763391523)) (node (lf 1053937981860438178) (lf 1013431976714698912) (lf 116560312827956) (lf 1053937981860438178))) (node (node (lf 10805715081) (lf 33539064504349) (lf 132507192090855) (lf 10805715081)) (node (lf 32437539397651) (lf 14027432133) (lf 140204578824383) (lf 32437539397651)) (node (lf 125905692565637) (lf 14832853147) (lf 3408215) (lf 125905692565637)) (node (lf 16040452263) (lf 1892455) (lf 16040452263) (lf 16040452263))) (node (node (lf 46730922074117) (lf 12819325103) (lf 132507192107217) (lf 46730922074117)) (node (lf 990878240020267148) (lf 16175079633) (lf 3449251) (lf 990878240020267148)) (node (lf 819750800968704162) (lf 123709890928845) (lf 3457383) (lf 819750800968704162)) (node (lf 8855234388183685070992) (lf 62129454243881) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 13221798021) (lf 1396149973103861782) (lf 62129722712109) (lf 13221798021)) (node (lf 1237015) (lf 15369543813) (lf 17114783975) (lf 1237015)) (node (lf 10805813393) (lf 1540282755513507862) (lf 3522857) (lf 10805813393)) (node (lf 1044928033423917192) (lf 140202699612319) (lf 3506557) (lf 1044928033423917192))) (node (node (lf 112711552966797) (lf 31339772813337) (lf 132507057627309) (lf 112711552966797)) (node (lf 1253401) (lf 1044953874766020804) (lf 2072701) (lf 1253401)) (node (lf 29140078338053) (lf 123709622509781) (lf 3522875) (lf 29140078338053)) (node (lf 792728653582860428) (lf 15772459235) (lf 1523770) (lf 792728653582860428))) (node (node (lf 10134659219) (lf 68723570860061) (lf 140203773485287) (lf 10134659219)) (node (lf 120409073885339) (lf 15906480325) (lf 1148555360443547838) (lf 120409073885339)) (node (lf 8412526040113556504708) (lf 9224371956933029675162) (lf 3539287) (lf 8412526040113556504708)) (node (lf 62125695672361) (lf 1612349146650951718) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 99516339626131) (lf 12819292319) (lf 2023651) (lf 99516339626131)) (node (lf 10805829787) (lf 14430150867) (lf 3244303) (lf 10805829787)) (node (lf 1384489) (lf 139103053717709) (lf 3285391) (lf 1384489)) (node (lf 12148170899) (lf 15638257893) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 92918464454789) (lf 105015642841239) (lf 68727060930605) (lf 92918464454789)) (node (lf 47830836387863) (lf 1630279) (lf 16577781943) (lf 47830836387863)) (node (lf 8264866511433774596240) (lf 122610110881943) (lf 3424565) (lf 8264866511433774596240)) (node (lf 32438747504683) (lf 53332555735073) (lf 3441023) (lf 32438747504683))) (node (node (lf 1433745) (lf 1414164371881811994) (lf 139104127393965) (lf 1433745)) (node (lf 84628054252200188107194376) (lf 1044953874766020744) (lf 16980590812) (lf 84628054252200188107194376)) (node (lf 99517413499043) (lf 14564368537) (lf 3162439) (lf 99517413499043)) (node (lf 1062946280693858444) (lf 1876069) (lf 1835104) (lf 1062946280693858444))) (node (node (lf 10403111059) (lf 1564735) (lf 1144046262788341934) (lf 10403111059)) (node (lf 981886983952621714) (lf 15906480269) (lf 70927023841377) (lf 981886983952621714)) (node (lf 30239724216359) (lf 53332555767837) (lf 3408225) (lf 30239724216359)) (node (lf 16174686383) (lf 9076870068535266394278) (lf 16174686383) (lf 16174686383))) (node (node (lf 117108525703317) (lf 105015911309487) (lf 2056403) (lf 117108525703317)) (node (lf 14966579355) (lf 14430134419) (lf 3375385) (lf 14966579355)) (node (lf 57727112241161) (lf 8265136760400524181660) (lf 3457393) (lf 57727112241161)) (node (lf 12550824099) (lf 15638241449) (lf 12550824099) (lf 12550824099))))))
set_option maxRecDepth 524288 in
private def p2401355 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b2e11c86c68c03073c0b74329829a0ca21d0c60107411b260f8820c888f07dc0fa800885c711b423382e505c6111a363c2610c6214ac33846c584c2196429585f88d870c040fb84888d830ed42ef46bf8026002235ec3f90d77127c1de816b07bd1ae60a68208820f0984264409d820e027405e463584f218d235bc1f700111ad61da83f7078d04ce35984e9003604ca359c12f02b60602358c3b907951abe24d81f104f208aa356c42f09751aae0f8820a8d5310ec26046a7888a0f7a352c14b04211a1e22484c68bdf0a4434345ed85220fdc1e2454b87de11242f744e58bda119a173c2e709ca152a351c43908520b22350c159045608bc080805701611a0e2a684fe8123001c00280908ceb0a5c1e2464183e2082230dc3dd07c6073c22e4315898e149418a45f98892132229fc4f70a7e0a8a2c0c5810b59167611c80bf0172007433a4121834204822c8c4a7095210e41644087810e01dc004458b83ee01dc10545898bb619622c2c6590bf206022c0c4bf0986129c254857f887e0b222bac663097d15be0cf84ea8ab7075c23641ef807a07ba16ec1a509f20b2216cc3b7091106ee16b82dd03760b6418842d785b60b5c18842b5896a14ec12341e3856a0c3a0edc1db03c6156a2b2c47b0c35156e30a804301a6090a2acc1ff04950f96243831087c30f8423b83e48a77036c004450d8a76143201dc55b007515062c285748a7f16142a040018b16000229ec5890a7d145e29e85168a3314f428c45358b2214d21a3c565068d15562b285548a1f16042bf44fb8b0215ba090c59d02410d1e2ac83468243143c090403b89f600ea27bc4f70075139e19884e68c47138432045518802154229cc1f50c45072e0e5868281cf039c29c469f88920f4a34ec49d054a0f72273c0a1062d00062738000803f007c0c945378a7a14da299c59d0a651a6e1dc812a8d3302ac1164697834a091227cc4b30489120625080ad04590b7616d82dd03750ca621983cc81bb03741234323864611e4194426b893a0a94194424984d613e401d424384921204121469587f21144238469384be0912348c16704551a3e1a5834906411a3604b83168d1709dc13a8042859f079c16744db8936136426b8481081e08ac0b4845a818f029c06344d989b611d426c468983f2091a343c3fd0789194e01186528d0b12842444683882206ba2a8c1eb005206621c2c385062913be0508109062e0e942778550886b10d425d42fd864e0ca417e839a8d030784141467f83e6083a33ec479061519ee17b8339061919e6114818b041919de1068487061d19d604e809909d519ce0b285f28ce3028410b466f822e1852336c2810b0f078c0ed80428a1304241d445038b0e140a279c4f30a1113d627a803a8cd713f405f4515810a082a278c08b04150a1e0f7828681bf03fc06f41c389e214520d8c1c3036117662408475000e015c2ec822f039a08b2334c1470411199e0a6820e8ccb0fd41e34549815608ba161c5490585198e25285c88cbf017c32f40c18182064a330c40108e5061e0b2822a826704cc0c3465f81f6037a283c5650a0d197614b83c88cb70ed424e82a507ee0f8a32cc1630429195e1f681630301195631684bd05aa18ba328c3690ca115362ce854c8aef07e413682468a7301641a780dc89f313e42bb85388ca705240cb405380a6010a328c2f90621193e1da829307ee0f22326c14905360f22325c0a50085192617c830a8c8f1094322c3b70789190e041830e83bf07b40ef80428a8b0bcc02144e589ca1514161464188920e24266463f880e11740e881cb048918b626184bf084e10d4316463d84c2085a31dc293078918e6250822c8c6f0ee41e34635893608b2319c1a50495185613786148c630e24265462f894e18b625482c88beb09ec13e80428ad717d42b5462b840207fc00445b98b6616c624a85ba8b5f16e42d784910b6118a609e81968c4f0ed41e24625829a10ec1e34623827e08222dcc493092a16e2310c2a5093a0c9a30fc2fb061d187623b83c68c3711d4123461985260f2230bc1650325185613880428c27059c3098275046311ec118461384ea08a2285c4f30a150b3e0ee8042857f04ec104429d857e0af4167829c89df13bc2b0460589060ee4302830e8c230a941f1460380f6180a307c1f700e6082a306c43b0979182e19f8075018918260f9820886830d042df4607867e16ea302c0750011180e17d80608c03131c2ffc59b0ab917f616a84c28bf707dc10545f98bb614422fbc08508f6082a2fac59d0af5149e13084ca889702e4293859d09fd111e22584470a8f00ec16184f50b16151a2f9c22b045e0404058430789060c1c1e445f186f612fa2b1c5650ac515f62c7857c8bdf119c26385ed8b3615ea2f5c1f700f6082a2b6c5870ad914c627985308bd30a6c1e5459b8b3a166a2f3c56d0b0e167a2f2c389074914ae2cf85870a55178e18b85258b3e161c2a8451d82c60f4a280c4f30a4913f628e85910a0113b62a1803b09da13f22f0c3630749177e219814d078d163e2c8858e8bbb16742b545db8b3a149a2ecc00902e2015c11745d78006001c0aa44eb800200ec273858b09e913a600084eb09d1175600082c309d216142a4451f89de147a2e9c5910a39174605085cf86660c621b0c2e306c20ea22e6c35b070a0e922e5c2930615) (q (ReplayFast.packedGroup 6 0x694002862b01da156434ac379059119ce21586728d1b00d430a4673887a0b22332c4bd05b612fa329c261042918ce0f9820a8c630da438844fd89fa0812315c0d7096a18ac31945798286083a137c10b003a02f201dc03b0af106a6259826f035209122acc4b30ab1188e09f800889f3103427c45ff884e12f22f7c1590d4d17b61b484ba804b00940614323865e0c8a0ecc01d03b10c8e270832283b30b940ec4133847204ca277c4e10c61112e19a84ee85bb08dc22541ff83fe0b722ecc0030bb1017e25a805e8aff0ffc37a4565876a19922a4c3b50bd9149621885ee885b12842a443d789421c0a1d0c42f0bfd0cae216857e856b04a40b840b58d2a02d2155c1a7049509fe21684bc84a3138c25c420181420ccc36d41bf882a12e20d7c293061d04962dd82f70b79036e137824b024a06ba02fc0db0402001c00182c7056a092c13781ae803f1c1438685ab0b66124c2e0801f0b6e09b40fc805f0942061c116827f015600240a482ae80bf1c142d9801f0b6e1c342d584930b8213841ce84630b7a0e2429282a707fe09b405b8251055604f40a48009037e0f5c23b805f0e1e0d0c31182b680bf052409e800907ae11dc1ff826d0c76188c15d818b0452017c2b241bf83ce00a415d80550511007e2d987050e1a16ac24985c109c20e7423180b7037e007c2de833307fe14942e182a708921a1c2d185550ac6094409e814900120aac1958029057a0aec1a182e105f60e841d3835902120c44236c0790b510cae0a4813d0012149415383ff0b7a0ccc1ce868b07ae11dc387832b05ea0aec0c5868d04510aae14985b884a30ffc05b82ab04a211b433983d7001111b623b86190b710f5e345809f02ce1bea195c43905fb123c2e3425187fe0a5c37a86230799027e329809f0455007e0df85b30e0a1c342d584930b8213841ce84c5094211b42e1801f08921a1c0ac816702ca168427d8251055f12841ff82ab0df6120400484850cb90aae0f386f884a312840a48009015616e41eb829f06720bf20dfc5b30e0a1c342d584930b8213841c183890dee16f4236801f02ca06fc0a4800901560bfc19283390b7106fe38685ab0e0a13842d984930b821bdc1c485bd08da007c0b38383037e120424284870656088419282ab055e0f220dfc70d0b5616cc24985c103ce00a41ff819a803f170c00f81fb030e04f41dc825f0d1604ac2fc81e7033a16940c98537009608f4128824d0b8e16b421d81be803f15240048149003e1a2c11480ad0e2a010a00fc1e7003d1c560ee827505051c4e04480088e13128402f452582d20fec23685bd06661494308c68b0052079c0cc4525893e08a41158097090a0f8c1ef829f088a1492236c3fb093e05a4152846d07c6079c0ee870888db05a41fd846d0c21194e1ff865288db121423b816907f611b2388c37705911c3e1ff83c48c8b0a4c1ff86448e1b08ec2d9470b894e10a425e432b890e08841954709890a12063458481008509fe0fc816704fe08aa383c22b090e0c82382c5b3046e16d22f3c0050016179c00a819b079207141da81748ce7001c339470385fe02ac1954701802e0f9237ec22f020208aa007c00f03250c0e18184888ce707ec339418783f6061a2b5c56b08cd1bd6011829705751b6601a80ec80bf017c37a446d84560664014868a8837112420d83eb08da119c12f857b045617740ac86fc8c630fac22486d88c470b4c17a446d883611b215fc1f5057d167e1308630846312ac118456d828a0842266c54d0d190c8e1c483230892056426645058a0a0a02191c4490dfa0c8c2b680970b3e08b412f86228dff0c3403d800888ab09ec22a84d48df707f434586fb008515c6203846089df0d7c27743238712112437e83230ae10876130821c8dfb0fac1e946fb815208b237cc02903351bde24d84a10b920e242de46f581f602c2379c07f067e0c4a2a4c1fd0a9108c60f98246845308c411446f18392073409546ef84a608fa1d2c27905050e1e1ad83870749182e051860a8d83125c360416d893e05b2360c45904f6135234ac0c901f203122ffc3f50c4d15161fa86c08a0b045c0878042820b1a542a2804988a2125c269810509a9011e0248047074d11b61f586ee81e702842798531017a03cc33841d98216076405e846d0a1e1412275c15f02b613aa057c103015d132e26585ff0749139627284c88003019c03780008ddf17e422484e48ddb11e418743d588920f52375c1030169179e0058013032d178608485e087ab17e42f383d487a30fac22483d08dd30fac34f45258d9a149418d423383f6127c0b582328897112c10b46e7864e0c840818057015d178e29783238aaa0c5a17ec323064e0bf4243810509011336115822f04be025c2f184cc8dcb0da41864643852a190a371c5ff0d991b8620e8466812b12a41b484be8127024c00180948dbf07d40a182088dbb0ee40a186188db7042405c4655885e12f432a847d07891b6627286cc8daf05040a780088dab0ce418746d3867e0c3a325c1c70c951a5e0ff86968da3080406a82468c9704a40d7428d851a0ae2276c1f104550a861e983d102c213b415040bf803601a405f416d8d1608ac116816d0c951b3e0fd809f83fa002204dc09f013613aa2c4c1350cae1624288457d85260f24241830e8ac315f423345038a061582366c389098d) (ReplayFast.packedGroup 6 0x542e140e581ca170a326c64d0b85114622885c2899313242e146bb8eaa170a213c3cf084d15962b285c28d6b1cf42e1469d879e1c7a091c1230b85180630085c2893f127c2e1409f813e170a0b5c16b0b850ad61e782b484d709ac2e141c7838e170a336c6c10b8515162a285c2820b04142e1464f8d3a170a30dc61b0b85189e31385c2846708cc2e143a18742170a024c0490b8505b60b685c28a9315242e146218d6a170a30bc6bd0b85176635d85c28b270f3c2ec45718c9e170a251c6210b850f6e1ed85c2854b0a942e1445388a6170a22cc4590b85115e22b85c2889f113c2e143bd877a170a0b4c1690b850f661ec85c2892f125c2e1449d893a170a1fdc3fb0b850fde1fb85c287f30fe42e14173879e05ca0b8c3cf02e1116e1e7845a82eb0f3c0ba43e787ce170a1f0c3e10b850f7e1ef85c287c70f8c2e143dd87ba170a22fc3cf08bd0eee1dd85c2876b0ed42e142a7879e0a9a1fac3f50b8510861e784a2821705341db8420808f042c02340df891e16ca02cc05901bd147e13681f90489100609e8616872f0cfc33640c78676031a0dfc2f3007e10042388571072d020e0318083040a181428f83c50b2606fa39dc293067e1cea3afc3fd0c75180e0fb8602842b099c10a472781421c9a3aec28b050a09dc16747358ca20b22379c6730d610a3e1bc828f0de518b61ff873481bf0d5406f456f86c6138c37444378c5a10dc2538630819f08fc11e80cd019e15ba3adc54d062d1d6609881808e9f01ac100474b87fa1952330c0a10cc213fc383c5db04311ba620f825d0971005624e82f7091207d400a466180da0802072c007077a0392228c49708a10aae02c805b055518e616282c708810f462ee859b0dd20f442fc868702b20a7c12f83830e0d03160f88638816b02d4062464d8e66193a226c0f9016100ee01d844c8bff12140fe864d001109fe13f86f885330a643a744378bfe1be2077c2db08850136077804d01d50b7605082dc872f0bcc33042ed8b6616ac2d481f10e9504be1cb84d6824304bc0ae812083cb0bb40f284368c7302ac31c41a1834208f23a9c4b30ea50aae25982aa826f04dc10243cd85220f322f2c3330bc91d5e05085bc8c6f01ec399458783e617ac2f78208861718dc399873500110af605083330b0d0ade1858051851e0b22005c293057a0adc028802d001a002c2be475589060ef400a45878b0e19c235fc1f10d7d1d4e206824a8cd704b410244318cd608121e6c43107991d4625982d88d7f17ac35f474f88620f1221bc43708e5005600a86fe810f084410481f5010d1cae03a872a8e9b0a4c1ff873b8c321cec2be4565876a0fd42b283c502d6005e00b80088e97162c35f42158bb6057c10a45f380be1cca24fc49f0be51c760f986b88cff050438e45f1894a17c220dc4dd0835027e24f809e86fb12841be45e78292179a321c3ed0a3917ce0fd85f288670cfc32141c787ea10ca012c11b004905ae24f816a8253071c0944461893e170a0a5c14b0cfd109e2388473084e11823a4c00b0325061e250818706f9037616384b301b9188e09d85aa8bdf052c31144c98bb6166c32985ef099118de0a186368e8f021c2d440378b5a16a401b80868e8b0c64341c68301751d0e0f886be8e8312ac25f4047808e02f221fc43f09810206040815104211cf6149873d0c9d1cfe14986770e7b0c0c187473b8106181239cc1f700e60832388c3b70e211b9617c86e48e6f084410581f702751cd614b83cc8e5b112439646a581021a9238dc733041d189638d820a8c030fdc1da862482470f8c1ee81230c011cce0a8814300111cc639085ba851b0b84146472f865e16ea396c5dd07a519b6015829307fe0af2314c5c107fe0af4314866c8e57020c0044413876e104a394c29307fa0ada393c389062d1c9624685c68a17142c2b34723860a16e2390c4910b811c7e0fc824504560ad60e382b48e3b10ec35844cd899a08b238dc0730102002209dc13b028a002235fc2bf04161afc104416b877a05aa38cc00d002e0aea2f9c0070be510ae03d808d0011108621583ca8067108401981b483db07b4239429b8536053c1e5471782360444021442588621094164471586da16a2389c149027a00220b5c16b07c518a60b286288d33009c021407f80fe16a21bec6cf0d32002204fc169030e027a03cc0790e250db61b6837d05911c4621483ca848312b416c41b7848206740db470f85fe122214cc29905911c361dc84888e1314941644703852a002234ac36b0d291be625f866506d20b222f9c16b0be51bd60fd81fd0d7d1a9e091816e88a311441ef40af815e0c82346c2f70d1910ce1da84330c750056185801506190d4e1a984888d1b0ce42e5466f809e00b2336c2970011196e25584c08cb3170c2de865b0b8118ae14983128bc716ec2d4837b0b8d16be0f886688b0f0e242f140db81b6091a2acc22b0e1208a2181c14302a20ac617d8008825304a40b74243826208120ffc14d0cfd076e18882b1061906f604586aa837708d432c413f8132086207ec5350a510396152830281a708d42da4037800a18ac0d281db006e06dc09f81bd01a616ba01bc0050c5600dc34681fe81a7069407e8697000a18ac0ff847f01a6076c0dd40d3834a090c06980e50cd903f6346866f0ab203f42c3828a837b050433981bc8ab3))) (q (ReplayFast.packedGroup 6 0x7ec3678057015a003c0b4828906f6047c1b8405783fa02a4114404d8452028c144844d045611e4114805700c208a402b81eb000e000c1158477009a1a040ab863b087217f2026c4790502044c08f837b03b500a62d3804b0452025c2e385b3007a024c0148551032606642e283ff01b208ac2ac84a109361bdc2de80b10b920ccc0018007003e1d6c0ab84ff009a0c9c2d440d9890e07f40fd86cf0162005c00986d481270474144404b8d16044c2a880358b6609b42db82790b921a2c12f85c7060a17143b9801f012616942808537009616b406c824f0b52178c08b803501e2013403c80cb027206da06cc23d047e0674065804d0b5201ac1028493025a170421d81b8809b0dec08b86d8809709b42db868b008a097c182824d092608fc2e080cb01b216a42f1811701da0134025840100f10366126806b026e16fa060c03901bd02a622682888127097c13c85f90b9101860ca81930566078a01cc5ab00721afc2dd40398b561904311842d0b7a07ac35785c9043e169c19880390b1616a435580570c2608a4021825f02261bdc084835f099615443b940398b561904311842d0b7a051c2e0809f03e213b411780c10225008e04f821f0b5607a40f082cf03ba079c0e9802302ca063c0c481910c8216cc24985c1044603ec00486fb015211dc23c861d04e210e4351842900720364030809306da043c07640fb84ee0abc1118585052e18b40a482a7057610e4351847709060bd41c8822d06ce03ec1ab40238b56027c0e982cf04ee07840f381eb045203ec11085b3092617041ff82230b0a1c4c37e81970c3a008c21480090d361b040d842218c4619020e9c1d30b920b3c0ee81e9044218d40f8822785fa16ca110c27707c9074e167827703a608a40c4822704421702113c4930c8216ca110c2770b8e088c116847704e2182a0e9c5c703d2171426e844903c216b420f82cf03a602a405685bd054e136c0b2818f0442089c004841b0b8218a42bf82e108d215ec2cd86cd067a182e24685ba89b702a430585c10e26136a305c4930e8616ca26dc3ff0446065c37e802308ee187400483c90d360a44206844287cb040c26d432388561b2204fc09f0b5505a636783e500261d2204fc46102d20fec30884ed0b66124c04f85c0844b124c2d94223890a0524367421f804a16aa066c0d1019a151a052c277014903063458279043e088c11285510b920c8c2e2402582ee030401286230b661c4c015c4930b81009601580250c1616e2060c75d0cda03023bcc34907311dde39585ba8eeb1b3c0b647738b8a13842e4430787fe0c1a3b8c36f0b950bc617880428e070bec381470f867a1a4617783b28cdb077438b4397867e172a0a4c149072d0f1e1da83c682271d743b88113059e0a0a240c1f70e1d104638b80c884e30ffc30c40a389421a2c348848080e7035436880db0496018413884110c9e02ca012c07301460092040c60f0102002230ac615048907ae13b80a9045104163368104837f07ac0df47718d1604743ae476f829a18821e8c4a107a11a3e24e82a50d1d1db6089811d00851ab62c286ac809f013c021476b876a0a4c39a85250c8e0b223b4c2ef08a7047408984528e6b0be41b285ca8d7707c423084888bfb0a4c3b187348643127417b8320802b1aec00a459384721b122c2c7690b0a16e22c8c003000e054a2c2c59107d21dac0a68147025a198c25585b70e6616ac2d6860f07ee0ff42d385c503ae16142c985b48b0b09840b182390b09164e2c986aa8b23164425484a708fa0f142fe82c88ed712a423e86a30c5e0a441e541ef808207ba3b4c5910c5e0ddc26143538b36167a1a8c35106a51d9e178811d07611d9619e86448e9f0fdc1da863a86430a9419042b7856e11c61b884be88a7010c0ef845308e116fe12980ce85330b1414c4075867e01d21cec2370e9d0ade19e82b686870e741a1411f873a047a1c0c39d07010dfe1ce837e85eb0e7417a439b873a0e6a1ccc39d07310ec61d885be875f0ebc2df43ad875a16fa1d9c3b30b7d047608e85be8227044c2df436786ce16fa1b2c3650b7d0cde19b85be85e30bc42df42ef85de16fa1d5c3ab0b7d0e561ca85be87230e442df438f871e16fa1c9c3930b7d0dbe1b785be85d30ba42df437386e616fa1bac3750b7d0dc61b885be823304642df433d867a16fa3b1c4290c751d8621c8548856f11fc25384a9056d1d6624e82a507c50c6e19980a106351d561ee861b080e189a264c26109911816149833f0c09052e046814a81831c5c0b380c10c2504be257812e8dcf127415286e68e9b10b413a8170830b04cc0c2801d09ed19e61fe8618872f0ffc32e410583be0412012c1f10c26009438b868b0cf2030a168c2d505a20b0203ac2930e9a0e5c09e8149054e002417b8075061d1cf61dc80088afb0fd41da8450860f0a4c2be830706211c7e1da84888db70fbc20f81d708921374272464d85f61ccc18346458c9a01ec35a44a38672128a097c5f5025e010a15bc631056d003e00b800e834310a432240cf8342033a360c615048d1af62fa84d6850b075c3ac40a5814a08a2047c013011d014e14281c501f2014a023c389057a028413382690636011c29f45c385ee127424443cf85b60b22067c253019d090e12c824286430ce4190432780d61b6a057c0af064d06fe1e781be802b) (q (ReplayFast.packedGroup 6 0x77a014c1190b51000623180010b920274039834502c60ed41df817b02f205f41f484df01be177c2d6809f0b6e095401485a9015a03642c684b906b20d7404385ba81b3166c264859f093a16f2056c3b507d2177c2d68463077e02b2014c4df06c600a4056c41908460b0c2a083f28053095413084b90b1a16642998519005206d204fc05f0e66182204ec3e90b8e19541df85c700e600042e4817f02fa058c0ac8659013a16ec056829701b21dcc1c4872f0b7218040388447013e169c10780a109ce018c34140d98b8e161401840ad82c605f4000807302b20efc32c809d0b8e161401885c707d20ed41e2843b079216ec3b98723013f172403887330b4e017c36385b6813b171c2c282c7076a17241f4830501460be4318861905261dcc3548311072e16b401580630b4e011c2d4824300a901ce1f48163013a020c03985c70d461d3a041c3b5084a18ea039c0830002172404e83bf02fa058c0ac865901be1d3c3398293076a0fa430c84df096e0c14109814302a21ccc158842b088e1ad418882d70c0e03bc1c085a708161b1c039409d8b7612341f485c7013a19542e2409d8b8e1a8c1f481630b0a0efc04180010b9205f40ac84e10cb21d842dc8071061613042d3837f057a1b1c12f86d10b6d020e04185bb013a123406c85c6813b1a8c392407380e616da041c1630eca1d3c040c5b300cf1a8c17e404982a2111a022c1410b5900060b183e9092e056402483b507be115c2be80010b4e011403385c700e216e417c8631072d01c636f808080df1ccc108406787d212dc24682c5076a16ec303874f0c320be422181af02821dda022c16307d2125c0ac8049076a0f7c2be85c50002169c022845702f205f416482910ec2171c271806700de16ec3a7828f0c8a0b6c2d485b30c560d8c12d808280df1d8439240678ec2171c2d3848d0c0d011622c871708ae125c1a080ad008a0b24174815707620e5434c4045895e0e3c087400182b201241df81630afa19641f48497076a0f7c22c845707c60a7c0bf817d02b6057c0bb80a100021db404e85bb00e20cc43a2831900de019c2d9855709d203cc27b8045025e027c339876e813b1d3c19e80a3079e02b2000c15900920efc0b1865907d2125c1da83e3053e00042e840558c6e16ca000c15900920efc0b1857d0b8a1964199805501420fa424b83b507be1114262817f02f605f40ad815f0aae153c2a984f301e6163c28780bd017609bc27a8249021200042d485bb0be21d3c30c85c7082a138c24784690b660e7c0a680fb04a1015602a815900920efc0b1865907d2125c1da83e3053e05f41c1809d0aae14c4338409d81420c7202ac16302fa01241f4849702b20ed41ef83e3053e0efc32c81050142116422b84d70962129425785b70b8e0b24165854905a60b6c21e82170b5a14a429782550a6a141c2aa823d03460154050817f02fa057c199809d070a09bc2a341058142125c26884cf042e14bc2aa85cf021e0cb418c404982c617040ac83e907e21714228847d00920412038c0a100e205a6198874482cf0ef40044165873a01ac27e411787e2045a0aec5850c19055e16a82d107b20ae20a4c15d0d3d05161da8754827b186c20383dc827309a42758218826f0ddc21a411d83ca16b208bc56b0c85044e22483ef02c6107c0eb86db08ce099c134857b0b06176c28b813f0309043e3b386bc81ff138436640fb84aa16b201cc13d007100ae2dd837b01f6024c01540478666146c291854d0a0e158c02340fb8b760dec2d9808789e2021c223808b0e0103e638285a681ef000c2da40e388fa0eec25e8665088103761c1809704d503662c284bc819f0d8c28440c7817e1672013c085004e1042062c295011a0c3a060c35501fe0e62056c76d075a0ecc1ca82f081570dc43b4870e81530bdc19b830c81470cf439a409f8bea0a1a049c585097d01862c2871e80af1c5c34c80c680a7014c14140558eda0eba027c41504a10136381831280730ee4138403585de0cf43b282a70e5100c61b384be805f0da43244029806200bc06740238b5617ac15f8623001f10ac10840038b56044c00185ab001e027c10f8023054e16bc320818b031a051435f83430539008e014800303e2080c2d5800f02ce0564011809f043e169c05180390b8e0bb42d78641044204242e0818d0d7e03142dd825f06be01343b98035051501362d385bb066a02ac17f84a10b92132c1c1832507ae0ab414f84270b8a0fac1ea4039800616ac00781650072051c025c48b0b8100e6191860a8053008c1d2400380460e942d5809f004600a4001403580aa109a00fc2c106720a9a001c5ab043e027c011800f0e4616ec2d380df0006044c01a86808007059c39180df0b8e117c2e285c90b76169c08980350ee614142d687230b7616cc0b285a70b5201ac12c8003003e124c24182fb05f2170400487130d4617a2001c5a9021207e425582470502147c06580f70c96037427c80030982061c1ac85bd01c6142c2f2401f8b5a16cc2d482590b4e01ac00f87230b7605940b381ad0926170402585850e4616ec0b2816705120ffc01c84bb082618c201cc5850bfe00e2025c4770dee1a1c2d285010cd609c201cc489045a0f0c07c804f033500a614181bf0d15003e01c85b9007216ac011809f043e169c06085c7009608a4014804d03fa) (ReplayFast.packedGroup 6 0xc61da815f088e169c2da80a1066208e42e4803f006207340e48104806316d40508331047205dc0188129002f0f8414f801680630ed40af84470b921c942c28761097a064c02e86a30b6e1b2c018410587be0f8423a829f0c2a0c642db85570a62194a072c3b502be111c2da85bb0b92111439285850ec212f431f805d0b6e194c2958106810f111c399808681631a4c2db4035876a0efc2de86590c9e073c01a4081805601c42dc405d8ee6024c385823e806b117420381770d4e0f1a00bc3190aae14c410c4005828200ac1f4805d010202c40a18461078e189c01a801702d61764002845d058e103c07240b180ba0fa40a0802b076a02c42ec800902be16e2058c3e902820ed42308081027a00ac1ed840708ba09d427685b8800b09d4020803f000a1dd405840878d360022040c05d07d205040a18461076a0efc01585c908c60fcc2b9853d054602041ee816b0aca11bc00487190cb902061da85250b7a16ec0bf8081069605e41e38627002e0aa430b80870d5a111408285c682ff109416483c70c4e113c30b8016810316ec23083b50102122401a8179885e1c9202ec1fd0282118401585bb076a0174180848901031614392405d805601742c2814480bb0fa40a083b503fa11840bb848900ba020435183c70d56077c0ae41458e4a16ea075c0eb0b51050e23083b5054a193c0b5814300121b3c17f83d709120d44207870902fd050e1da864f054a0a5c0a28627079211bc38c414187de1714055c74b0103171c015860a808f0bcc0f64035890a19d4367402b87d2011c01583ed07de17042e282930c8e00d42e386310d5900d62e4803501bd007e00f82ba806b0a4c3238177030e1d2c36e85a70b8e10ac11782a70b7a00d4005864d06220d64040808f8d2a16a2040c4df06660e2408480690bc2132c2da855d04be07c426640798b660bf41b486ac805700ac03c80a306ca17041f881790b8901e6015833d07d201e42e283f10b821d3c322808080f30cf43b580ab0b8101560de85a8805700ac2e385c900aa012c26f82930ae21d3c0e38415084a08cc06f40558056171c2e283f10b8215c43a7807908fe102c02a82c50336053406f40558592015416b40798b8a0fc42e080470056171c2b883b500f2122417d873301bd01e61da80df02be111a02dc12700f2016a015c047060a0fa421b85c507e2170414983b50ae21d3c2c287630d4618c401582f90ca20e5c244805b80b6081c047404787d2092402385c107e2171402584370b8d01a61b184df07120ccc11c80a103f20af42f0806900ca09a42ae85670bb613cc0c740ab81560272023c74f008e1d940518080808f1d3c2b8829308c216d40a0847908ee0c142e481430b8e0e843b181950d461dcc318802b0ca20e5c2d480630b4e08e436580470b6e090c0d985b282871d3c20a8571052611842da814108f211ec25b84df01be061c0a681430466169c215842504721b2c15e83110b6e097c27c80ee849311dc1f483ed07de17042e2863b085e171c23b82490c31015624780548493037c2f58732847b09542db423385f20ed40a881430366111c21585b7062209541ac834d0972122435d858d02820d4c2da417f893a05fa0b6c33f02d9082617c84a90d75059e1b585a8802712140b3820b00260822058c007016208ca0cfc4a90061033611e86ef033e033211fc3670591032606480c3063e1baa045c08b0b5105b60f8802702d906be04281af06061cea117c2f7067206ba0c4c29301460622111c163050a14442ee851c8443096410fc02b0b51085e1b985a880b301641d7403383ae04c40194179867a05e434841e383c60a02101c1f50e19061e149833f010a187c0c3420185621b4a013c03f004d07fe17b84a283f70ed42c286410d561aec02e8732831301140c441b183ee01ec0d841f9821217942818200809b013418641ef83aa1ce20d9c1b30be507ae0d9863881c706cc07141e7887e16b20f2c29b0b59078e0d981ee83c31a942d6414b829616b20efc1b30b2107762a285ac838f071c2d640ef836603ba0edc2ab0b5907560d985d683a709fc2d641d1865616b20e5c5870b5906fe2f785ac83731c742d641b78cfe16b20dac1ff0b5906c633385ac835b1a5c2d640db8366036a02fc1b300bd069e36b85ac834b0ca42d641a38366072a0cec1a70b59066e0d98442833306cc2204197834a16b20aac1b302a9054e0d98152832b10ec2d6414f829e16b20c9c4ab04890646136869c831f09bc27581398272086a0c6c1d108b505760ae85ac8077075c0ea803a8317120c219860483131bcc2d64187810a1ccc33b418583ea15e20bfc2a50c3505f60eb86e082f710742ad417985de0fe42294169882a107c1e5814d829a16b20afc15107ee19720adc33d0b95055e29c85ac8217042c2d6414188ea11ec23b85c30b79046622484e10bba166c26383ef08920b941c4838d0541043e31985b6820b137c1c4832f062903f62d982fd086e16e207dc04b0b8d03ce24283bd0c49036613082550c7a03f411f40ad80c6022c0b485ba800300042e0809d000217041f885c5013f10dc398409d8916171a039c4370b7500061f48163076a01cc16282c7013a12dc000809f0366110c31d860a813f0ed41f485ad01be05341e48297088e1ae2000c09d00e60004051860a810f114c23983af0722)))) (q (q (ReplayFast.packedGroup 6 0x138400385bd0d960af42db825f029612ac0f982310326014c0d6853b033a0b22003c00f002600140038102802b05ac00a405182d6130a009c721002616ea026c091011a0132010c6ab02ae10aa00ac09503a2130a009c0050b82122c2e383710b0100362368050800b1704245800f0b8e02bc0bb817f0e620adc05980050b6a1904355816d03aa10ac009849f041205f2002c0b3001e07b42e3817f0e620adc27085c1015e0fc40eb800d083a00142db84ab03e6005428a85bd0b4e0e2419980a10472042415e81d904ce09a427b853f00ca155c18d4005842602cc00781ed0b8e1cc415b84e1015e00142d386cb00b1001610980b3001e07b42e3817f0e620adc27080af02ee02140f7833f0a2a03cc00281f5004102ce00781ed0b8e1cc415b84e1015e075c2e0841d0892045c05985b50af613bc2de833907a1001600781ed0b8210740eb83f104c213942228135054a127419d83e702b2001428885690af6060c1e080b500320a32002c5db0b360012057c731004605fa02cc1030b790036025800d0052171c0b781cd097e1d0431782e905be016204fc64f03be1d640e78140801b003c0bf873101161aac2da81ed09c2171c01e81b302ee16f400685a70d96043a01ec5ab057e1d1c2fd803c80e701cc2e2409d8b7616f409283390dcd022604582110bd606fa028c0890011003e02585c70cc6003c0e98730804f08e40b1811f0cc207aa00bc715097d003e2e0848b001d004623f8107020a0b2402881650621003e008800f02fe07b4231809d021a03b42e3866301c6005c0cc84bf008e04e409f81290ef20bdc24082a5015d005e0f6846301da198c0bd40118e620c142f185750b8d003608a807d041618cc10881f502aa003400880c3002e03a41a7865e801f05fc007817703de07b4231809d021a03b42e38663008e066409c813f0252010c0938699004e046c064817b00f9003e07d817f0cc602740c680e3021a03b425f8199027204a409f8779090216ac0f082bf0276003c0bd409d81f605fc0238663013a17042d38175013e06642e281d70b6a08e409a81630b12195c12f85110272176c0808757043105d6331817f01da16ac0f08175004605ea0bac17f057e011c0f482830086049c0ba855083c30afc3a3820b0ada1ada04ec5c1013a05fc0f6846301da1704331819903f205ec01385f703c107e633184bf096e12442f141ed8b821714245809f0b8d07ae08085bc81db03ec33184710e6101660b7801700b203b20ccc4bd0cca101c0cc41e7800e169a0f0c0430271077e20484070c9d07360b784c2826712a42f64027867e009a032c51709e61acc0998065018d0726078812f0272040406040af867202ba023c11301ea011a0bdc4bf097a19940f5817a838f041409e41c1822603d409c41a587fa0a4c0d241bd81aa091a0d9c16b011619ea00ac339002a1a3c0be41af83e21a12021c129024e010a0cbc0f5022604f20cac107020a0b220c7c23d0b8d040e19c8102831b1d2c04f417f844a17020bec1ff02fa0c820a9c54d01420e24199831682070bdc0ff83210dce040c372815282fb040c0a9411f827e063409e40e181c2047a0bdc0e106fd05e6070838081d303a42d440ed81da16a20b7c3750b51022604485a8822b04542d4416b86f616a203bc0770b5101f603e85a882cb0de42d440d781ae16a206ac0d50b51057e262842082a713141cd4143898a117a0a0c4c508b904fe26985c8827b135c2e4413989aa1722097c4d90b9104a613e85c8824f09ec2e4411d84e61722089c2790b91043624b85c8820f12bc2e44105895a1722080c4990b9103d624d85c881e312c42e440cd84a60332072c2390225037611a8222817708dc0b2403b838200ea019c259006502d61f8817a81670fc40be40b1890e1c6a018c23b006102b61da815e81570edc3b1409185621bfa03cc4a700f1020621582d680f310a4209406785621222029c37703cd011e0f884ed00a608b201ec62304210006000803d0b66011c2e283ef05260ed424b857100ce0be4257848900b6194417e405b824e0c143bb805a80cf00f42d980470b8a0fbc033874e808f00f41f481770526191c0408047076a0ee403c82c905d60f3400f800d02a604740164079807a01e2040c18b008f1d7c21785c701be00f6040800107d205dc04880470ebe00f42124047812200041f48177090a0ee4215820d08fa11dc22a8293076e0ed40a883c3008e04bc01682c905d6007a01ec6dd08560a4c17c8311069e0d24257822f0ebe19e439981510d86180c24d8497016600f4080802d003e11bc26c409180020fa42e283ef0ae21b741da849702be1d3c0a682b10856111c16b85fd0482066a040c3e9060a181c0d7405d81460cf414983fd0c8e0b2414c84830ee100d61c985c8806301ac121402b832e092a010c009004202d200bc0f10b51001e0f0860f02ae0022002c52701ba0872000c00100561cc2000c02b07d205042dd80050b6a00040558081092a16cc0bb85b50b4e08e401a80e5076a057c22380a10b760cc42e480070e66002410780630122038400b829f05460f741f0854308ea04a428680310a5e141c2aa80bb0172139c00e80f507120432018c6530162086a00bc0a1066208e418c80ad0aae007400d8531027e04e2003c5a70b6a0284198823902ee001c018816f002d) (q (ReplayFast.packedGroup 6 0xe400583e900a6050433e80eb009a120c243816d0102051c0eb844908ce15ec2d380e50bba16d435083d28033008c06f4005800e002419e804b0146014c00882f7016605bc0bf83590032007c06f80c500f6001402785ab010211241f78147004200ae37481d70ac1008608582c8803f13742e24019867a0bdc0bf80a3006a04043b382c90086071a004c5c70012004e305801301bd00262e3860b00aa089c01580110b4e16ac2de80090b6a07c400c84e309be171407a8113003e08aa00cc0070b4e16ac00485b5004209740f883330212000400c80f5022608ac00f85c50ade107c0eb85950b2e143c2b185cd0bc20e2c171401f800e01bc0be8171007e01040444019800e0ccc08483630bca0e242ae855f099615342cd858f04be0c5c34384b9012e171420a822d00de00ea004c0070666042402983630472058c05080690012138c2e2806f043214bc2838563017a006400f82e105d60bcc1d1819500860e0c09e812f08ee11bc08d4009800e01a4050816304720ccc084800106c600242db8257043214a4296852f0b1e13ec28385630972147413780cf0b9a0b34202846505cd0026003816304720d8c078811d00b2171400486e90e0e1632004c17b029606b40044059830601bc0be81f301e2047412282470346072202ac2270c1600e602c8039009e1214215820c8057171c00880df005601543054089838a0384144405580a60bdc059816f0672031403d8005035e0d340bc842b05b6041c074402b8c16001c06f801100a60bdc059816f0672031403d8005009e169c2da85ab0856111c064811701d2171416d84e302f20b1c1a7834d01de12240808593005616da027c059024900ee23b8094802300441138145067a085c04580ea802300ec008822680771c9401d85ba805307cc16384b5005100ee0038053044e015404580c302de0cb4047831106b205940b385e30592169c01e85b5011216f402f8403000208e40b180a1013a063c10c85290a5a14bc2c781c309f6155428e8727062e0e2c01d8181025a045c032804f0b890276003808b011e01540f980e30966083c0af80c9023a06f2047c2fb0161018602f82c8801b00e4006808f00a6047c18882fb027d001e00380ad02ea018203bc6410d5601dc0644007800e018403ec129033e024425e401180fa0042014c0d701b61822003c061000e02b40868129020a12f425f809106961b0c0b4809e800f0184056809d0b5616d403885a7047206342e284e1000e16ec07980290b7a0e2436582bd089616dc12f823101ae035404880d8815b001c2dc4037806e02ba030c0070289005e0948135002d00a60308028813b0fec041c083057e1cdc0fb809d0011027e056800880c30414079809e8053127408280f3054a048c07d4007800e00a4029833f01e60454055802f059100a6014846100c2001a040c04b0b8900a60148081021a171c030c053027603b404882f90ca2016c03040f9825204d437c4081800e020400380f900a604ec079817d012210ac32840f9800e055c18285b3044203e42d385b500a604ec0768103012204b42de865102a6018c28d8204810304ec051811501020b22014c4b7000f0bf400385b3005203cc0be40058e7a00120c1c1a5000905fe3b8800480f301e40024087810e0012000c001000905f636e800482f706c4002417583f600120b7c22f000905b60c4800482d3080c002414f829e00120aec1a10009056e0c5800482b3069c002414d829a00120abc15d000901c6038800482ab0794002415183720012022c0450009042e0858004828f05a4002414182b60012056c0ad0009024e0498004827f1c4c00240b18162001201cc03900090186030800482771d3c00241358e160012094c5850009028e0518004824b09c4002411f860e0012055c0ab000901d603a800482371d7c00241178cf2001208ac7610009041e31b8004820b0ed400240fb8c420012079c3f7000903b62b8800481d718ac00240e98d620012071c7510009002e005800481b30c2c00240cb8b5e0012064c7330009030e39f8004816f1c4400240b5836e0012059c68d000902be0da800481531b7c002409d8bce001204ac63b000902463518004810b0b6400240838cd20012040c429000901ce0a8800480df0ff40024067878a0012032c3cb0009017e1db800480bb10bc0024059828e0012029c293000901261ff8004805310ac3554013830e0012003c0050b66001c0c385a680230014307806e800f171c00985b3000e001408683b50e9e15c41fb86dd015a0124158848901020652003c00700221d9400240118b6a02dc1828069013a00142da8069045e16f2003c005011606140038005021a022c1da8571015a00440248066800f0014044808b0b6a08e40038217005202a407585bd0196028406c85b703e6035438d40078b6a137c0298007000a0224231808b030a07cc107873305f603543a780810ea6066a029c4df011616d42e28053000f16dc36580070b79014e00283f503ba07cc107873300be020a025c05d0009004e00285b30b56051c2b84007800a05f40b3868c800b1c842dd8007000a00840bf40078e42001c2dd400f873a054c27f400782fe003c3908013000a079c01185b50472001c02585c700e6138436281cb0b6d001e00285b503ce003c01182390e42004c02585c700e6) (ReplayFast.packedGroup 5 0x97c03186ed0271003e2d985c5001e16c200dc5b30b6a16c40038009000a014c03a833f02b6003c2d5802f0b8a0004048844900ca03740a78045002100660538057039e08a200bc11103c500560038025025215dc0c8851f0cfa1bb415a80a501cd003603f816b06250026004800b80fa0012004c007000a04a4006818d0b4e00642dd800b002e12f425f8047026a02442da80090692009c2d5400b800e00642dd8005031a171422484e10016032c3208077015201cc064810906be00542de86e30bc90056003874d06f9002e0038005031a17142708449003216ec19a85b5003604241af806d001600242d583ef047200540eb84ff0a2215742bd80bf01721acc1c3836108ce026420b85d48017001c002818d0b8a002c0a885ab0b2616da00dc007031a171401e85930b6e07cc01b80290122196c38a81a9028601e40d58747021d006607c8004801b16e40038005001a005c0ab8129001e169c2d985c50212096403580190b7a0ccc00f85b501ee044c0cb8001047604c401880c10862146c29185210d12006c00e8507038616dc05c82850242058404d401f866601ac12c810901420e7405d82dd09fe04b4098825f0a9a16ac18b8125070611dc09e401980a604a417b80b302de040431880b700b60212006c00d0b71005600383ef021213842ee8119042a05241d48503018d00360038005001e003400985c509c216f42d385b300060e241998015021200642f283a706b204642c0851b0061006600384490aba166c07f4015800e000c00a805103ae10542a5401380a604a417b80b302de12841b4837700c20b2424486f5016d0036003800f001a001400985c5089216f42d385b30b6a16ac0b183ef01ba1cb400a84ff0739004e003800f001a014c00280b302de171422484e100260fa431885a70b6616d42d580b70b2603742db81db02b1004e059837706d202ac164400f80a600140378012801b00140ae801902ee16f42d385b301ee003c006401982ba18c405940138252017409b806702660182002c5c700260012008c72b04010016002860a8017053432080098092020a002c0070012014c051833d000a0a9c06f8039001600441b781950592017c061808d00f60c242158447019205a403280f5081a101c0438173007e1bc4016812f07560ae2008c039067a028c02981410cfa03ac0268483090e11fc17d80c9011a03a4008801905d20b2200cc2b90cde0eca008c007081a101c09581c10272049c0b9400b800e006400282a700120cf406f803900160fa402580a300a6004400f802306b20dbc2e284490042107c0154023800e0024025801f00320014153833d01be))) (q (ReplayFast.packedGroup 2 0x3400a85bd0b6e0e2407f85a50b46168429b85190a1e003c0eb803308ce11ac20b82e5019a0994131854706b603441a3400f80a60cfc017809102b6055405a8010800316cc00d800f0b62001c00281570b6a0024094830500a601d419f821f0b5600040b180d3050a03742888513088a176c2e981bb0486) (q (ReplayFast.packedGroup 1 0x1c400480050252000401280fd0006055c08981c1032e005c00c87790125000e2dc800701fa171422484e10002000c1f785b300120014029833f0026) (ReplayFast.packedGroup 0 0xb0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2401355 : (runProg 5 (evenMask 217) (s2401355,get4 s2401355 0) p2401355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h58 h60 h92 h94 h100 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2401355 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1280 121),(R u100 Z2692 100),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z480,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u121 Z2941 121),Z480⟩,⟨(R u71 Z748 71),(R u121 Z2109 121),Z3433,(R u71 Z748 71)⟩,⟨Z992,Z2379,Z3830,Z992⟩⟩,⟨⟨(R u100 Z182 100),Z1381,Z2769,(R u100 Z182 100)⟩,⟨Z503,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u121 Z3041 121),Z503⟩,⟨(R (R Z833 u25 25) u49 49),Z2217,Z3568,(R (R Z833 u25 25) u49 49)⟩,⟨Z1028,Z2456,Z3884,Z1028⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1473 u25 25) u61 61),Z2802,(R u71 Z330 71)⟩,⟨Z577,(R u100 Z1870 100),(R (R Z3209 u94 94) u122 122),Z577⟩,⟨Z897,(R u100 Z2267 100),Z3645,Z897⟩,⟨(R u7 Z1139 7),(R Z2564 u49 49),(R (R Z4155 u60 60) u124 124),(R u7 Z1139 7)⟩⟩,⟨⟨Z436,Z1566,(R Z2858 u103 103),Z436⟩,⟨Z652,Z2011,Z3272,Z652⟩,⟨Z924,Z2344,Z3760,Z924⟩,⟨(R u96 Z1219 96),Z2643,(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2732 101),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z484,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u121 Z2945 121) u122 122),Z484⟩,⟨Z771,Z2150,Z3439,Z771⟩,⟨Z997,Z2388,Z3866,Z997⟩⟩,⟨⟨(R u100 Z186 100),(R Z1388 u92 92),Z2784,(R u100 Z186 100)⟩,⟨Z531,(R u100 Z1845 100),(R u121 Z3137 121),Z531⟩,⟨(R u65 Z849 65),Z2221,Z3574,(R u65 Z849 65)⟩,⟨Z1064,Z2461,(R (R Z3977 u60 60) u124 124),Z1064⟩⟩,⟨⟨(R u7 Z341 7),(R Z1497 u94 94),Z2811,(R u7 Z341 7)⟩,⟨(R Z598 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3233 u59 59) u61 61),(R Z598 u92 92)⟩,⟨Z906,(R u101 Z2304 101),Z3665,Z906⟩,⟨(R u71 Z1169 71),(R Z2591 u122 122),(R (R Z4166 u60 60) u124 124),(R u71 Z1169 71)⟩⟩,⟨⟨Z451,Z1572,Z2883,Z451⟩,⟨(R Z699 u94 94),(R u100 Z2048 100),Z3321,(R Z699 u94 94)⟩,⟨Z952,Z2361,Z3775,Z952⟩,⟨(R u96 Z1226 96),Z2647,(R u96 Z1226 96),(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2742 101),(R u65 Z67 65)⟩,⟨Z488,(R u100 Z1750 100),(R u58 (R u57 Z2954 57) 58),Z488⟩,⟨(R u96 Z790 96),(R Z2168 u122 122),Z3508,(R u96 Z790 96)⟩,⟨Z1003,Z2412,Z3875,Z1003⟩⟩,⟨⟨Z264,(R Z1392 u92 92),Z2791,Z264⟩,⟨(R Z541 u67 67),(R u100 Z1858 100),(R u121 Z3144 121),(R Z541 u67 67)⟩,⟨Z875,Z2227,Z3579,Z875⟩,⟨(R Z1073 u69 69),(R Z2486 u128 128),Z4028,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z367 71),Z1507,Z2837,(R u71 Z367 71)⟩,⟨Z609,(R u101 Z1933 101),Z3257,Z609⟩,⟨Z910,(R u101 Z2313 101),Z3719,Z910⟩,⟨(R u71 Z1175 71),(R (R Z2615 u49 49) u59 59),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z456,(R u96 Z1582 96),(R Z2910 u128 128),Z456⟩,⟨(R Z704 u94 94),(R u100 Z2055 100),Z3335,(R Z704 u94 94)⟩,⟨(R Z966 u67 67),Z2367,Z3791,(R Z966 u67 67)⟩,⟨(R u121 Z1265 121),Z2660,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1365 u25 25) u59 59),Z2762,Z141⟩,⟨Z496,Z1755,(R u121 Z3037 121),Z496⟩,⟨(R u96 Z800 96),(R (R Z2194 u41 41) u59 59),Z3534,(R u96 Z800 96)⟩,⟨(R Z1021 u92 92),(R Z2430 u103 103),Z3879,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1402,Z2796,(R Z296 u69 69)⟩,⟨Z569,(R u100 Z1866 100),(R Z3182 u61 61),Z569⟩,⟨Z891,(R u100 Z2251 100),Z3610,Z891⟩,⟨(R Z1124 u94 94),(R u121 Z2523 121),Z4134,(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z418 65),Z1517,Z2850,(R u65 Z418 65)⟩,⟨Z638,(R u101 Z1938 101),(R Z3261 u128 128),Z638⟩,⟨Z917,Z2329,Z3739,Z917⟩,⟨Z1201,Z2626,Z1201,Z1201⟩⟩,⟨⟨Z473,(R u96 Z1586 96),(R u121 Z2937 121),Z473⟩,⟨(R u71 Z736 71),(R u121 Z2096 121),Z3386,(R u71 Z736 71)⟩,⟨Z974,Z2373,Z3824,Z974⟩,⟨(R u121 Z1274 121),(R u100 Z2679 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,Z2700,(R u65 Z21 65)⟩,⟨Z481,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R u121 Z2942 121),Z481⟩,⟨(R u71 Z749 71),(R Z2112 u97 97),Z3434,(R u71 Z749 71)⟩,⟨Z993,Z2382,Z3832,Z993⟩⟩,⟨⟨(R u100 Z183 100),Z1384,Z2773,(R u100 Z183 100)⟩,⟨Z522,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R Z3050 u124 124),Z522⟩,⟨(R u65 Z840 65),Z2218,Z3569,(R u65 Z840 65)⟩,⟨Z1032,Z2457,Z3885,Z1032⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1494 u94 94),Z2803,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z593 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z593 u92 92)⟩,⟨Z899,(R Z2272 u124 124),Z3651,Z899⟩,⟨(R u71 Z1158 71),Z2574,(R (R Z4159 u60 60) u124 124),(R u71 Z1158 71)⟩⟩,⟨⟨Z440,Z1568,Z2859,Z440⟩,⟨Z675,Z2025,Z3278,Z675⟩,⟨Z926,Z2345,Z3762,Z926⟩,⟨(R u96 Z1222 96),Z2644,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2734 101),(R u65 Z63 65)⟩,⟨Z485,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R u58 (R u57 Z2951 57) 58),Z485⟩,⟨Z776,(R Z2164 u122 122),Z3458,Z776⟩,⟨Z999,Z2389,Z3868,Z999⟩⟩,⟨⟨(R u100 Z187 100),(R Z1389 u92 92),Z2786,(R u100 Z187 100)⟩,⟨Z535,(R u100 Z1846 100),(R u121 Z3138 121),Z535⟩,⟨Z859,Z2222,Z3575,Z859⟩,⟨Z1067,Z2463,(R (R Z3996 u60 60) u124 124),Z1067⟩⟩,⟨⟨(R u71 Z361 71),(R Z1498 u94 94),Z2813,(R u71 Z361 71)⟩,⟨Z599,Z1905,(R (R Z3234 u59 59) u61 61),Z599⟩,⟨Z907,(R u101 Z2307 101),Z3689,Z907⟩,⟨(R u71 Z1171 71),(R Z2592 u122 122),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z452,(R Z1577 u32 32),Z2884,Z452⟩,⟨(R Z701 u94 94),(R u100 Z2049 100),Z3322,(R Z701 u94 94)⟩,⟨Z958,Z2362,Z3784,Z958⟩,⟨Z1227,Z2648,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1341,Z2748,(R u65 Z69 65)⟩,⟨Z489,(R u100 Z1752 100),(R u58 (R u57 Z2955 57) 58),Z489⟩,⟨(R u96 Z794 96),(R Z2169 u122 122),Z3509,(R u96 Z794 96)⟩,⟨(R Z1017 u92 92),Z2414,Z3876,(R Z1017 u92 92)⟩⟩,⟨⟨Z267,Z1393,Z2792,Z267⟩,⟨(R Z544 u67 67),(R u100 Z1860 100),(R u121 Z3149 121),(R Z544 u67 67)⟩,⟨Z876,Z2230,Z3589,Z876⟩,⟨Z1076,(R Z2487 u128 128),(R (R Z4031 u60 60) u124 124),Z1076⟩⟩,⟨⟨(R u71 Z368 71),Z1508,Z2839,(R u71 Z368 71)⟩,⟨Z628,(R u101 Z1934 101),(R Z3258 u128 128),Z628⟩,⟨Z911,(R u101 Z2316 101),Z3721,Z911⟩,⟨Z1182,(R (R Z2616 u49 49) u59 59),Z1182,Z1182⟩⟩,⟨⟨Z469,(R u96 Z1583 96),(R Z2911 u128 128),Z469⟩,⟨(R u7 Z713 7),(R u100 Z2056 100),Z3339,(R u7 Z713 7)⟩,⟨(R Z968 u67 67),Z2368,Z3793,(R Z968 u67 67)⟩,⟨(R u121 Z1268 121),(R (R Z2668 u36 36) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z155,(R Z1366 u59 59),Z2764,Z155⟩,⟨Z497,Z1758,(R u121 Z3038 121),Z497⟩,⟨(R u96 Z801 96),(R Z2195 u59 59),Z3563,(R u96 Z801 96)⟩,⟨(R Z1022 u92 92),(R Z2432 u103 103),Z3880,(R Z1022 u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1408,Z2797,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z570,(R u100 Z1867 100),(R (R Z3205 u122 122) u128 128),Z570⟩,⟨Z892,(R u100 Z2258 100),Z3613,Z892⟩,⟨(R Z1126 u94 94),(R u121 Z2525 121),(R (R Z4137 u60 60) u124 124),(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z421 65),Z1519,(R Z2855 u103 103),(R u65 Z421 65)⟩,⟨Z644,(R u101 Z1939 101),(R Z3262 u128 128),Z644⟩,⟨Z919,Z2333,Z3756,Z919⟩,⟨(R u96 Z1210 96),Z2639,(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z476,(R u96 Z1588 96),(R u121 Z2938 121),Z476⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),Z3388,(R u71 Z742 71)⟩,⟨Z977,Z2374,Z3826,Z977⟩,⟨(R u121 Z1276 121),(R u100 Z2683 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1309 u25 25),(R u37 Z2703 37),(R u65 Z22 65)⟩,⟨Z482,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R u121 Z2943 121),Z482⟩,⟨(R u71 Z751 71),Z2117,Z3436,(R u71 Z751 71)⟩,⟨Z995,Z2383,Z3854,Z995⟩⟩,⟨⟨Z184,Z1386,Z2780,Z184⟩,⟨Z525,(R u100 Z1799 100),(R u121 Z3132 121),Z525⟩,⟨(R u65 Z843 65),Z2219,Z3570,(R u65 Z843 65)⟩,⟨Z1054,Z2458,Z3886,Z1054⟩⟩,⟨⟨Z334,(R Z1495 u94 94),Z2806,Z334⟩,⟨(R Z596 u92 92),(R u101 Z1891 101),Z3211,(R Z596 u92 92)⟩,⟨Z904,Z2276,Z3661,Z904⟩,⟨(R u71 Z1161 71),(R Z2588 u122 122),(R (R Z4162 u60 60) u124 124),(R u71 Z1161 71)⟩⟩,⟨⟨Z441,Z1569,Z2862,Z441⟩,⟨Z679,Z2031,Z3318,Z679⟩,⟨Z945,Z2356,Z3763,Z945⟩,⟨Z1224,Z2645,Z1224,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1338 u92 92) u122 122),(R u101 Z2736 101),(R u65 Z64 65)⟩,⟨Z486,Z1712,(R u58 (R u57 Z2952 57) 58),Z486⟩,⟨(R Z782 u32 32),(R Z2166 u122 122),Z3475,(R Z782 u32 32)⟩,⟨Z1000,Z2392,Z3873,Z1000⟩⟩,⟨⟨(R Z188 u67 67),(R Z1390 u92 92),Z2788,(R Z188 u67 67)⟩,⟨Z538,(R u100 Z1849 100),(R u121 Z3142 121),Z538⟩,⟨Z864,Z2223,Z3577,Z864⟩,⟨(R Z1070 u69 69),(R Z2484 u128 128),(R (R Z4014 u60 60) u124 124),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),Z1505,(R Z2830 u39 39),(R u71 Z362 71)⟩,⟨Z602,(R u37 Z1908 37),(R Z3236 u59 59),Z602⟩,⟨Z908,(R u101 Z2310 101),Z3716,Z908⟩,⟨(R u71 Z1172 71),(R Z2593 u122 122),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z453,(R u96 Z1580 96),Z2885,Z453⟩,⟨(R Z702 u94 94),Z2053,Z3328,(R Z702 u94 94)⟩,⟨Z961,Z2365,Z3787,Z961⟩,⟨(R u96 Z1228 96),Z2651,(R u96 Z1228 96),(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1363 u25 25) u59 59),Z2753,(R u65 Z70 65)⟩,⟨Z492,(R u100 Z1753 100),(R u58 (R u57 Z2956 57) 58),Z492⟩,⟨(R u96 Z796 96),(R (R Z2191 u41 41) u59 59),Z3512,(R u96 Z796 96)⟩,⟨(R Z1018 u92 92),Z2418,Z3877,(R Z1018 u92 92)⟩⟩,⟨⟨Z287,Z1396,Z2793,Z287⟩,⟨(R Z545 u67 67),(R u100 Z1864 100),(R u121 Z3150 121),(R Z545 u67 67)⟩,⟨Z877,Z2236,Z3591,Z877⟩,⟨Z1102,(R u121 Z2516 121),(R (R Z4047 u60 60) u124 124),Z1102⟩⟩,⟨⟨(R u71 Z369 71),Z1509,Z2841,(R u71 Z369 71)⟩,⟨Z631,(R u101 Z1936 101),(R Z3259 u128 128),Z631⟩,⟨Z913,(R u101 Z2317 101),Z3722,Z913⟩,⟨Z1194,(R Z2619 u59 59),Z1194,Z1194⟩⟩,⟨⟨Z470,(R u96 Z1584 96),(R u121 Z2935 121),Z470⟩,⟨(R u7 Z714 7),(R Z2061 u103 103),Z3384,(R u7 Z714 7)⟩,⟨(R Z969 u67 67),Z2371,Z3795,(R Z969 u67 67)⟩,⟨(R u121 Z1270 121),Z2674,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1367 u25 25) u59 59),Z2766,Z158⟩,⟨Z499,(R Z1763 u97 97),(R u121 Z3039 121),Z499⟩,⟨(R u96 Z804 96),(R (R Z2196 u41 41) u59 59),Z3564,(R u96 Z804 96)⟩,⟨Z1023,Z2435,Z3881,Z1023⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1469 u25 25) u61 61),Z2798,(R u71 Z320 71)⟩,⟨Z571,(R u100 Z1868 100),(R (R (R Z3206 u94 94) u122 122) u128 128),Z571⟩,⟨Z894,(R u100 Z2260 100),Z3620,Z894⟩,⟨(R Z1127 u94 94),(R u121 Z2529 121),(R (R Z4144 u60 60) u124 124),(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z422 65),Z1520,(R Z2856 u103 103),(R u65 Z422 65)⟩,⟨(R Z647 u69 69),(R u101 Z1940 101),Z3266,(R Z647 u69 69)⟩,⟨Z921,Z2341,Z3758,Z921⟩,⟨(R u96 Z1213 96),Z2641,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z478,(R u96 Z1589 96),(R u121 Z2939 121),Z478⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),Z3390,(R u71 Z745 71)⟩,⟨Z979,Z2375,Z3827,Z979⟩,⟨(R u121 Z1277 121),(R u100 Z2685 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1322,(R u101 Z2729 101),(R u65 Z31 65)⟩,⟨Z483,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u121 Z2944 121),Z483⟩,⟨Z765,Z2145,Z3437,Z765⟩,⟨Z996,Z2385,Z3861,Z996⟩⟩,⟨⟨(R u100 Z185 100),Z1387,Z2781,(R u100 Z185 100)⟩,⟨Z529,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3136 121),Z529⟩,⟨(R u65 Z845 65),Z2220,Z3572,(R u65 Z845 65)⟩,⟨Z1058,Z2460,(R (R Z3957 u60 60) u124 124),Z1058⟩⟩,⟨⟨(R u7 Z339 7),(R Z1496 u94 94),Z2807,(R u7 Z339 7)⟩,⟨(R Z597 u92 92),(R u101 Z1901 101),(R (R Z3232 u59 59) u61 61),(R Z597 u92 92)⟩,⟨Z905,(R (R Z2299 u41 41) u61 61),Z3663,Z905⟩,⟨(R u71 Z1167 71),(R Z2589 u122 122),(R (R Z4165 u60 60) u124 124),(R u71 Z1167 71)⟩⟩,⟨⟨Z444,Z1571,Z2881,Z444⟩,⟨Z685,(R (R Z2034 u36 36) u39 39),Z3319,Z685⟩,⟨Z948,Z2358,Z3764,Z948⟩,⟨(R u96 Z1225 96),Z2646,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1339 u94 94) u122 122),(R u101 Z2740 101),(R u65 Z65 65)⟩,⟨Z487,(R u100 Z1749 100),(R u58 (R u57 Z2953 57) 58),Z487⟩,⟨(R u96 Z787 96),(R Z2167 u122 122),Z3477,(R u96 Z787 96)⟩,⟨Z1002,Z2411,Z3874,Z1002⟩⟩,⟨⟨Z261,(R Z1391 u92 92),Z2790,Z261⟩,⟨(R Z540 u67 67),(R u100 Z1852 100),(R u121 Z3143 121),(R Z540 u67 67)⟩,⟨Z865,Z2224,Z3578,Z865⟩,⟨(R Z1072 u69 69),(R Z2485 u128 128),Z4025,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1506,Z2833,(R u71 Z365 71)⟩,⟨Z605,(R u101 Z1932 101),Z3252,Z605⟩,⟨Z909,(R u101 Z2311 101),Z3718,Z909⟩,⟨(R u71 Z1174 71),Z2594,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z455,(R u96 Z1581 96),Z2888,Z455⟩,⟨(R Z703 u94 94),(R u100 Z2054 100),Z3333,(R Z703 u94 94)⟩,⟨(R Z964 u67 67),Z2366,Z3789,(R Z964 u67 67)⟩,⟨Z1231,Z2654,Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1364 u25 25) u59 59),Z2757,(R u65 Z71 65)⟩,⟨Z493,(R u100 Z1754 100),(R u121 Z3036 121),Z493⟩,⟨(R u96 Z798 96),(R (R Z2193 u41 41) u59 59),Z3515,(R u96 Z798 96)⟩,⟨(R Z1020 u92 92),Z2424,Z3878,(R Z1020 u92 92)⟩⟩,⟨⟨Z293,Z1397,Z2795,Z293⟩,⟨Z546,(R u100 Z1865 100),Z3158,Z546⟩,⟨Z881,Z2250,Z3596,Z881⟩,⟨(R Z1123 u94 94),(R u121 Z2519 121),(R (R Z4062 u60 60) u124 124),(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),Z1510,Z2843,(R u65 Z415 65)⟩,⟨Z635,(R u101 Z1937 101),(R Z3260 u128 128),Z635⟩,⟨Z915,Z2325,Z3724,Z915⟩,⟨Z1195,(R (R Z2620 u49 49) u59 59),Z1195,Z1195⟩⟩,⟨⟨Z472,(R u96 Z1585 96),(R u121 Z2936 121),Z472⟩,⟨(R u71 Z733 71),(R u121 Z2093 121),Z3385,(R u71 Z733 71)⟩,⟨Z970,Z2372,Z3823,Z970⟩,⟨(R u121 Z1271 121),(R u100 Z2676 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z179,Z1379,Z2768,Z179⟩,⟨Z500,Z1765,(R u121 Z3040 121),Z500⟩,⟨Z806,Z2203,Z3566,Z806⟩,⟨Z1025,Z2450,Z3883,Z1025⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1470 u25 25) u61 61),Z2799,(R u71 Z321 71)⟩,⟨Z572,(R u100 Z1869 100),(R (R (R Z3207 u94 94) u122 122) u128 128),Z572⟩,⟨Z895,(R u100 Z2264 100),Z3642,Z895⟩,⟨(R Z1128 u94 94),Z2541,(R (R Z4150 u60 60) u124 124),(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),Z1553,(R Z2857 u103 103),(R u65 Z424 65)⟩,⟨(R Z651 u69 69),(R u101 Z1941 101),Z3267,(R Z651 u69 69)⟩,⟨Z922,Z2342,Z3759,Z922⟩,⟨(R u96 Z1217 96),Z2642,(R u96 Z1217 96),(R u96 Z1217 96)⟩⟩,⟨⟨Z479,Z1590,(R u121 Z2940 121),Z479⟩,⟨(R u71 Z746 71),(R u121 Z2106 121),Z3432,(R u71 Z746 71)⟩,⟨Z980,Z2377,Z3829,Z980⟩,⟨(R u121 Z1279 121),(R u100 Z2689 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2401355 ok2401355)
