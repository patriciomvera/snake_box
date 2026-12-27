import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (lf 792728653582860428) (lf 794649) (lf 3227943)) (node (lf 5570224147) (lf 105015777091735) (lf 59930162274341) (lf 3285391)) (node (lf 2214846487) (lf 106115691372703) (lf 139104127639781) (lf 102264782405656)) (node (lf 55528894341157) (lf 7315529805) (lf 8389501021) (lf 12885426228))) (node (node (node (lf 1368199) (lf 131955623329876) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 139103322218715) (lf 3359031)) (node (lf 14228357269) (lf 105015911211163) (lf 7047274597) (lf 3539321)) (node (lf 12819095703) (lf 4362592305) (lf 62129856929895) (lf 100066027552796)) (node (lf 56628540203047) (lf 1958095) (lf 17114833089) (lf 109963377180726))) (node (node (node (lf 112160656195725) (lf 138553766936676) (lf 112160656195725) (lf 112160656195725)) (lf 97318524526761) (lf 9298167940976811344028) (lf 3227973)) (node (lf 88520954929301) (lf 4362510365) (lf 7047028777) (lf 11274616839)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 13577312605488510992464) (lf 11274715176)) (node (lf 10920940892388331929636) (lf 1744981) (lf 3252619) (lf 117660227125306))) (node (node (lf 2214731785) (lf 3557187619) (lf 8265145767599913156766) (lf 3211615)) (node (lf 120409073901723) (lf 69823350956087) (lf 1925291) (lf 14228185172)) (node (lf 10699336765825203077155) (lf 936859236700815496) (lf 974935) (lf 100067101294636)) (node (lf 102815948431523) (lf 47834326425623) (lf 3178773) (lf 138551351017536)))) (node (node (node (node (lf 1409359877) (lf 15034081376) (lf 1409359877) (lf 1409359877)) (lf 1062946280693858444) (lf 14832853147) (lf 3408169)) (node (lf 29139004465171) (lf 101167352037526) (lf 1603338648727093284) (lf 3441009)) (node (lf 6375596059) (lf 105015911309487) (lf 132507057823917) (lf 13892780056)) (node (lf 125905424130211) (lf 15906480325) (lf 2089087) (lf 1695796))) (node (node (node (lf 22541666164741) (lf 125358687682646) (lf 22541666164741) (lf 22541666164741)) (lf 8781505959783715651750) (lf 139103053766813) (lf 3244349)) (node (lf 47832447000599) (lf 104466155389082) (lf 62129454243881) (lf 3391869)) (node (lf 1318945) (lf 12953575585) (lf 62129856897071) (lf 109961632350236)) (node (lf 96218610196643) (lf 62128917192721) (lf 16980517089) (lf 123157516910646))) (node (node (node (lf 9961593105864873607174) (lf 139653412798566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 69825498701915) (lf 3342663)) (node (lf 101715094446217) (lf 8389140509) (lf 128108608430249) (lf 425991)) (node (lf 106113677893777) (lf 125358554316997) (lf 16175177961) (lf 11274838056)) (node (lf 6789194545579406164104) (lf 6241820693) (lf 3350935) (lf 131953878499386))) (node (node (lf 5436219409) (lf 3691405331) (lf 15101321437) (lf 3514795)) (node (lf 6241361947) (lf 69823216705591) (lf 62129722712109) (lf 15301640199)) (node (lf 11476983971) (lf 1044949476249731208) (lf 8523800631) (lf 109962706092076)) (node (lf 129205167055019) (lf 14899929238) (lf 3195163) (lf 15033172035)))) (node (node (node (node (lf 4630683653) (lf 16107823216) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 68725718605909) (lf 3260715)) (node (lf 46732801155093) (lf 106115288719513) (lf 13208400242012188368966) (lf 3391859)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 139104127590605) (lf 125354526933016)) (node (lf 1368103) (lf 1695823) (lf 14093884496544902529086) (lf 15301640244))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605737) (lf 139103322218701) (lf 3277119)) (node (lf 84023517438318590189256710) (lf 4362559517) (lf 7584161893) (lf 3383707)) (node (lf 53328528777233) (lf 565315) (lf 110621361578709332567638062) (lf 117658213859356)) (node (lf 127005338443943) (lf 123709085524113) (lf 139654890127584) (lf 138550679928886))) (node (node (lf 1695889) (lf 106114751766673) (lf 69825364451359) (lf 3260747)) (node (lf 828746454143238280) (lf 8388976669) (lf 1080992019110461640) (lf 12482723847)) (node (lf 123705863905425) (lf 127008023060679) (lf 1007735) (lf 117659019165736)) (node (lf 8560118009301034123400) (lf 14765695172) (lf 3227913) (lf 109964048269376))) (node (node (lf 10805715081) (lf 1387137825643986964) (lf 1892581) (lf 3457381)) (node (lf 88521223397517) (lf 69823216672799) (lf 62129722662957) (lf 16912449543)) (node (lf 29139809902627) (lf 1794253) (lf 25233899624) (lf 123156845821996)) (node (lf 1417261) (lf 794711) (lf 3211553) (lf 13893173320)))) (node (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (lf 11879702695) (lf 68725718556749) (lf 3375413)) (node (lf 83418980732527781374738436) (lf 101717040758936) (lf 131407277777095) (lf 3424633)) (node (lf 14966595743) (lf 9371810785588751483038) (lf 9298240007368016167116) (lf 139648178307096)) (node (lf 56628003282983) (lf 909391) (lf 17114587327) (lf 17046683700))) (node (node (node (lf 756688309946753158) (lf 138553498501216) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446953) (lf 121510330736797) (lf 3440961)) (node (lf 118209782210711) (lf 8389091381) (lf 7047258153) (lf 10200743943)) (node (lf 106113677910173) (lf 55531042054213) (lf 9372026984762365821102) (lf 131951865233436)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 3162371) (lf 109963645616186))) (node (node (lf 1695903) (lf 132504104607913) (lf 123710025195679) (lf 3244369)) (node (lf 10404368998033204142098) (lf 11658900732827557789724) (lf 1941739) (lf 13422878792)) (node (lf 1335331) (lf 40136939708425) (lf 679987) (lf 131952670539816)) (node (lf 10994736874783114616866) (lf 120960574849172) (lf 3260687) (lf 123158187999296))) (node (node (lf 7674638256168252833928) (lf 11437512784544503578662) (lf 1892515) (lf 3359083)) (node (lf 720662262378037388) (lf 106115691405487) (lf 68726792429613) (lf 92369177608216)) (node (lf 55528357437477) (lf 1925339) (lf 8523833451) (lf 138550008840236)) (node (lf 97318390292621) (lf 6510256153) (lf 3359011) (lf 125357748158536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228774996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062946280693907620) (lf 598041) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 855785096552431766) (lf 1603340847951945796) (lf 3309935)) (node (lf 4228128799) (lf 140200686117047) (lf 130307900350637) (lf 105563317338136)) (node (lf 55528894275589) (lf 14832771277) (lf 1711436586065690716) (lf 548916))) (node (node (node (lf 1630343) (lf 138552693194836) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 123709890977949) (lf 3424567)) (node (lf 1237015) (lf 104466155389082) (lf 57731273498665) (lf 3187075)) (node (lf 14966579351) (lf 1441187619047604256) (lf 69826572574827) (lf 102265050841116)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 17114734817) (lf 13893025846))) (node (node (node (lf 112161729937549) (lf 139653278580836) (lf 112161729937549) (lf 112161729937549)) (lf 106114751783085) (lf 9298154428528259072156) (lf 3342661)) (node (lf 101715094462613) (lf 8389140533) (lf 128108608659657) (lf 11275395112)) (node (lf 88521223381137) (lf 117111747322053) (lf 13577312605488510992432) (lf 100066832859176)) (node (lf 10920940888539839889416) (lf 51132995624981) (lf 3285391) (lf 123157785346106))) (node (node (lf 3288473609) (lf 3557187603) (lf 9371954918371161129118) (lf 3318163)) (node (lf 119857371906203) (lf 69823350956079) (lf 1941613) (lf 14362402902)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 974903) (lf 102266124582956)) (node (lf 129204227498147) (lf 52232641372183) (lf 3211543) (lf 139650862661696)))) (node (node (node (node (lf 2483101701) (lf 15301640271) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 14967070875) (lf 3522857)) (node (lf 46732801122323) (lf 855785096552431766) (lf 13134568226422339960868) (lf 3457393)) (node (lf 4228112407) (lf 105015911309471) (lf 139104396091597) (lf 116558433779736)) (node (lf 125905692565667) (lf 13758931085) (lf 69827243663423) (lf 14227767348))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 123709890928845) (lf 3277117)) (node (lf 30238650327059) (lf 12550750362) (lf 7047274569) (lf 3416479)) (node (lf 35736342749213) (lf 12953526449) (lf 69826572574767) (lf 10469629980)) (node (lf 100616656707747) (lf 101553310987325458780586000) (lf 16980517057) (lf 125356540198966))) (node (node (node (lf 1187975) (lf 138554572243056) (lf 1187975) (lf 1187975)) (lf 106114751766697) (lf 69825498701911) (lf 3162443)) (node (lf 6789122479188201341064) (lf 3557138461) (lf 132506789388489) (lf 1105972)) (node (lf 123705863938193) (lf 1630279) (lf 16175177905) (lf 109962437656616)) (node (lf 8560118009301034123428) (lf 5704818709) (lf 3416479) (lf 138550948364346))) (node (node (lf 9731940489) (lf 3959840787) (lf 15101321377) (lf 3375461)) (node (lf 2214830101) (lf 69823216705583) (lf 68726792478821) (lf 15301927012)) (node (lf 1368227) (lf 745539) (lf 7986798679) (lf 13892943916)) (node (lf 129205167022243) (lf 14430027926) (lf 3244315) (lf 15301640259)))) (node (node (node (node (lf 4630814725) (lf 16912449615) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 51133398294557) (lf 3309867)) (node (lf 29139004465157) (lf 101717107875993) (lf 13208400242012188368934) (lf 3252619)) (node (lf 10805829787) (lf 140200551833775) (lf 139104127590573) (lf 126454038577176)) (node (lf 25841275035683) (lf 663631) (lf 14093884496544902398014) (lf 15435874356))) (node (node (node (lf 110511187435657) (lf 125359358771296) (lf 110511187435657) (lf 110511187435657)) (lf 62125695672361) (lf 123709890863261) (lf 3309887)) (node (lf 100615985504407) (lf 8389140539) (lf 62129454227529) (lf 3408255)) (node (lf 53330676293661) (lf 581699) (lf 140203773452463) (lf 123155772080156)) (node (lf 127005875314855) (lf 132505178546321) (lf 139654890127552) (lf 139650191573046))) (node (node (lf 1302663) (lf 132504104607917) (lf 69825364418591) (lf 3293515)) (node (lf 828750302635278472) (lf 11658630516849915559964) (lf 1080992019110461608) (lf 12483354682)) (node (lf 123708011454617) (lf 1035941177416278150) (lf 974899) (lf 123156577386536)) (node (lf 8560118009301034107016) (lf 120960574849172) (lf 3162383) (lf 13893107776))) (node (node (lf 14026940553) (lf 1499191) (lf 1925349) (lf 3539301)) (node (lf 121506572230805) (lf 96111964126363120197550110) (lf 68727060930637) (lf 16912539772)) (node (lf 55528088969251) (lf 1925325) (lf 8523849851) (lf 125355869110316)) (node (lf 3288703013) (lf 712777) (lf 3244321) (lf 116561655005256)))) (node (node (node (node (lf 581639) (lf 123159530176596) (lf 581639) (lf 581639)) (lf 12819243183) (lf 51132995575837) (lf 3391797)) (node (lf 117108525703317) (lf 105565532782744) (lf 1071984270166769830) (lf 3449251)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 8855504637150434525356) (lf 92369446043676)) (node (lf 56628540153895) (lf 1712335) (lf 140203706269886) (lf 102266795671606))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 139103053717661) (lf 3522881)) (node (lf 819742003801809030) (lf 8389091373) (lf 7584161865) (lf 10201653272)) (node (lf 123705863954589) (lf 55531042086981) (lf 9372022478413690945710) (lf 138548935098396)) (node (lf 8486322024707295297670) (lf 6107603027) (lf 3187075) (lf 12482895930))) (node (node (lf 1695919) (lf 132503030800529) (lf 140202833862871) (lf 3260753)) (node (lf 102815008792731) (lf 1564735) (lf 15906726059) (lf 1695751)) (node (lf 2617548835) (lf 44535120437257) (lf 1666398940255895602) (lf 138549740404776)) (node (lf 10994736881380318609451) (lf 1761367) (lf 3293455) (lf 125357211287616))) (node (node (lf 1543675923) (lf 11437512784544503578646) (lf 1925283) (lf 3391851)) (node (lf 990879889489084564) (lf 106115691405471) (lf 110016824868412175078228012) (lf 94568200896536)) (node (lf 29139809902597) (lf 128657491869900) (lf 8523833435) (lf 139649520484396)) (node (lf 95119232770189) (lf 696393) (lf 3522851) (lf 126457259802696))))) (node (node (node (node (node (lf 1335431) (lf 14362992726) (lf 1335431) (lf 1335431)) (lf 1062946280693907596) (lf 6376087579) (lf 3326247)) (node (lf 1220629) (lf 104465954168998) (lf 1603340847951945764) (lf 3375473)) (node (lf 6375612447) (lf 140200686117039) (lf 139104127639725) (lf 10201096216)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 16980484317) (lf 13422362676))) (node (node (node (lf 1122313) (lf 139652204838996) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 139103053766869) (lf 3522871)) (node (lf 30238247673875) (lf 12752216234) (lf 7584161895) (lf 3219847)) (node (lf 14966841503) (lf 12953575609) (lf 62129856929839) (lf 105563585773596)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 17114734785) (lf 116560447045686))) (node (node (node (lf 385041) (lf 131956831289446) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 9298167940976408625308) (lf 3227975)) (node (lf 101715094462601) (lf 4362444829) (lf 128108608659625) (lf 11543085063)) (node (lf 106113677893785) (lf 125908377215173) (lf 13577312605488242360368) (lf 102265856147496)) (node (lf 10920940892388331929608) (lf 46734814781461) (lf 3293443) (lf 125356808634426))) (node (node (lf 5435957257) (lf 3959873587) (lf 1843297) (lf 3342687)) (node (lf 119859250970779) (lf 69823350956063) (lf 62129722712165) (lf 15033171975)) (node (lf 11476967587) (lf 1044945627757707400) (lf 8523800679) (lf 105564659515436)) (node (lf 129205167038635) (lf 14899929286) (lf 3227927) (lf 1695811)))) (node (node (node (node (lf 4630585349) (lf 15302516836) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 122060556427418) (lf 3195179)) (node (lf 29139004497941) (lf 104465886920854) (lf 130307497435301) (lf 3482023)) (node (lf 6375596055) (lf 140200551866551) (lf 139104396091565) (lf 117657945423896)) (node (lf 125905692598437) (lf 15906611405) (lf 69826438225983) (lf 14362001460))) (node (node (node (lf 40134926016521) (lf 131955757547606) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 139103322218709) (lf 3326269)) (node (lf 47832446984211) (lf 4362559541) (lf 7047274537) (lf 3441021)) (node (lf 53328528793625) (lf 12953460897) (lf 69826438324327) (lf 13892812828)) (node (lf 127004935774371) (lf 123709085556937) (lf 16980385985) (lf 126456051843126))) (node (node (node (lf 1302673) (lf 139654083887216) (lf 1302673) (lf 1302673)) (lf 97318390276241) (lf 69825498701855) (lf 3195211)) (node (lf 720660063086346376) (lf 8389042221) (lf 128108474212521) (lf 12214255623)) (node (lf 123708011454621) (lf 56630687899719) (lf 16174948529) (lf 13892911144)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 3547567) (lf 139650460008506))) (node (node (lf 10805715085) (lf 3557187621) (lf 15101305041) (lf 3391845)) (node (lf 6241394717) (lf 69823216705567) (lf 68727060930661) (lf 15436144742)) (node (lf 1400995) (lf 12175328519692063703106) (lf 7986798647) (lf 116559775957036)) (node (lf 1053937981860438178) (lf 122060220711062) (lf 3522847) (lf 16107044931)))) (node (node (node (node (lf 73735) (lf 16913129596) (lf 73735) (lf 73735)) (lf 7449600047) (lf 68725987057749) (lf 3178801)) (node (lf 46732801187861) (lf 106115288604825) (lf 13208400238713586106406) (lf 3375481)) (node (lf 10805829783) (lf 140200551833759) (lf 130307497500845) (lf 131951596797976)) (node (lf 30239321546787) (lf 647239) (lf 14093884496544365527102) (lf 16107044916))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446957) (lf 139103322218653) (lf 3350935)) (node (lf 118208171548823) (lf 3959857197) (lf 62129454227497) (lf 3441023)) (node (lf 87046200935750735069642768) (lf 680003) (lf 9372026984762366017742) (lf 125354795368476)) (node (lf 127005875298467) (lf 8855446076609906966728) (lf 139654889996480) (lf 105565599039546))) (node (node (lf 1433735) (lf 132503030833297) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 828750302635262088) (lf 11658900736126495391788) (lf 13355992209000642732074) (lf 12885426183)) (node (lf 123708011454609) (lf 1035945575865442438) (lf 1007699) (lf 125355600674856)) (node (lf 1400875) (lf 14765695124) (lf 3211535) (lf 116561118134336))) (node (node (lf 11879587985) (lf 34638307581975) (lf 1876131) (lf 3359079)) (node (lf 121506572230797) (lf 96114251527134608856825886) (lf 62129722466349) (lf 17046757502)) (node (lf 55528894275619) (lf 1794255) (lf 8389615723) (lf 126455380754476)) (node (lf 7315267629) (lf 712729) (lf 3277089) (lf 117661166649416)))) (node (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 68725718556701) (lf 3473717)) (node (lf 10470228117) (lf 1531963) (lf 1908841) (lf 3473785)) (node (lf 12819095707) (lf 9371806279240076607646) (lf 9298226494919463764140) (lf 94568469331996)) (node (lf 30239724199971) (lf 1695943) (lf 17114833137) (lf 105565330604086))) (node (node (node (lf 112711552868493) (lf 126459138850916) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446929) (lf 139103053652125) (lf 3547567)) (node (lf 963857191877664902) (lf 8389091357) (lf 7584161833) (lf 10469212167)) (node (lf 106113677910169) (lf 55531042021381) (lf 1974385) (lf 139648446742556)) (node (lf 1384489) (lf 5704933395) (lf 3195139) (lf 13893058618))) (node (node (lf 927837191354318982) (lf 3691421747) (lf 123710025162911) (lf 3227987)) (node (lf 120407194837147) (lf 35738356244535) (lf 1958123) (lf 1695879)) (node (lf 2885984291) (lf 110514274869385) (lf 1040503) (lf 139649252048936)) (node (lf 96218878664867) (lf 6376054855) (lf 3326223) (lf 126456722931776))) (node (node (lf 5570207763) (lf 11437512780695877238806) (lf 128658297356450) (lf 3441003)) (node (lf 990879889489084556) (lf 140200686117051) (lf 139104396091627) (lf 10200973336)) (node (lf 55528894308389) (lf 1679437) (lf 8523833403) (lf 12214255668)) (node (lf 130303739125901) (lf 696345) (lf 3227941) (lf 131954818023496))))) (node (node (node (node (node (lf 1327238) (lf 15033172047) (lf 1327238) (lf 1327238)) (lf 1062944631225090188) (lf 14967087323) (lf 3375401)) (node (lf 29138736029715) (lf 104465954168982) (lf 13134568226422339960868) (lf 3408241)) (node (lf 2080595991) (lf 140200686117023) (lf 139104396091621) (lf 109961363914776)) (node (lf 95119098552483) (lf 14832738501) (lf 16980476124) (lf 647220))) (node (node (node (lf 22541129293829) (lf 123159664394326) (lf 22541129293829) (lf 22541129293829)) (lf 16040583343) (lf 121510733455517) (lf 3359035)) (node (lf 30238650343447) (lf 12752216218) (lf 62129454243913) (lf 3375485)) (node (lf 8191210140627843104918) (lf 12953575601) (lf 69826572574823) (lf 10469531676)) (node (lf 88859811120685952352403462) (lf 62128917192777) (lf 17114603713) (lf 117659958689846))) (node (node (node (lf 385055) (lf 138553901154406) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 1826911) (lf 3293511)) (node (lf 88520954912905) (lf 8389140525) (lf 132506789404873) (lf 11543830572)) (node (lf 123705863938201) (lf 125358017413317) (lf 13577312604388730732592) (lf 105564391079976)) (node (lf 10920940892388331913224) (lf 6241820741) (lf 3326211) (lf 126456320278586))) (node (node (lf 5436088337) (lf 3691405347) (lf 12986944728738600452128) (lf 3490145)) (node (lf 1286173) (lf 34638576148511) (lf 68727060930667) (lf 15033491552)) (node (lf 1351843) (lf 1044949476249747592) (lf 8523800663) (lf 11543273516)) (node (lf 102816082649251) (lf 122060220711062) (lf 3277079) (lf 14227767363)))) (node (node (node (node (lf 2483200005) (lf 15436734566) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 1810525) (lf 3244331)) (node (lf 29138736029701) (lf 106115288719529) (lf 1892455) (lf 3359091)) (node (lf 6375858207) (lf 140200551866543) (lf 132507057627309) (lf 123155503644696)) (node (lf 125355601207458) (lf 14832738445) (lf 14093884496544902529118) (lf 15033172020))) (node (node (node (lf 79791760533807327459983364) (lf 138552827412566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446959) (lf 123709890928797) (lf 3244351)) (node (lf 47832447049751) (lf 4362559533) (lf 57731273269289) (lf 3359103)) (node (lf 35736342732817) (lf 869299194036617376) (lf 69826438291503) (lf 116558702215196)) (node (lf 100617059377319) (lf 132506252353737) (lf 16175079617) (lf 131953610063926))) (node (node (node (lf 1433745) (lf 139654889193596) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 69825364451415) (lf 3244363)) (node (lf 828750302635278484) (lf 8389042205) (lf 132506789159081) (lf 12214919222)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 8892402629997261095088) (lf 116559507521576)) (node (lf 8560118005452542083208) (lf 12544200348022960848916) (lf 3211529) (lf 12885450816))) (node (node (lf 11879456909) (lf 3557072917) (lf 1013431976714698912) (lf 3424613)) (node (lf 88521223397525) (lf 69823216672815) (lf 62129722662989) (lf 16107233392)) (node (lf 1351717) (lf 1695949) (lf 7986667575) (lf 117659287601196)) (node (lf 1053944579064422562) (lf 712789) (lf 3178785) (lf 16912449603)))) (node (node (node (node (lf 188423) (lf 17047347326) (lf 188423) (lf 188423)) (lf 11879702699) (lf 68725987057693) (lf 3326257)) (node (lf 46732801122309) (lf 105565532897448) (lf 108203214782563847118569510) (lf 3408249)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 139104127393965) (lf 138548666662936)) (node (lf 30239724216359) (lf 778319) (lf 14093884494345342271550) (lf 16912449588))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 35737416572945) (lf 139103053717709) (lf 3375425)) (node (lf 118209782161559) (lf 3959857181) (lf 7047258185) (lf 3473791)) (node (lf 88521357631641) (lf 1613893) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 139654084690112) (lf 12482797626))) (node (node (lf 1433759) (lf 106114751733905) (lf 123710025195735) (lf 3178833)) (node (lf 1269787) (lf 11658900736126495326236) (lf 16040960235) (lf 12886007872)) (node (lf 8264866511433774596240) (lf 1646665) (lf 1007667) (lf 126455112319016)) (node (lf 10994520702001000833058) (lf 14295793812) (lf 3244303) (lf 117660629778496))) (node (node (lf 14027202705) (lf 11437260579116744491030) (lf 1925351) (lf 3424615)) (node (lf 121506572181645) (lf 106115691405495) (lf 68726792429645) (lf 85772107743256)) (node (lf 29140078370853) (lf 1925327) (lf 8389615675) (lf 131952938975276)) (node (lf 7315234853) (lf 794709) (lf 3326241) (lf 123158724870216)))) (node (node (node (node (lf 1237127) (lf 126458065109076) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 123709890978005) (lf 3522869)) (node (lf 14228324501) (lf 94905178124557991190806554) (lf 62129454243941) (lf 3506553)) (node (lf 14966579355) (lf 1581121) (lf 1957999) (lf 10469408796)) (node (lf 56628540137507) (lf 1827023) (lf 17114833121) (lf 12214362166))) (node (node (node (lf 112711552966797) (lf 131956697071716) (lf 112711552966797) (lf 112711552966797)) (lf 91880723694654925561987088) (lf 9298167940976811344076) (lf 3178821)) (node (lf 1253401) (lf 4362510381) (lf 62129453998121) (lf 10470088732)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 62129856946225) (lf 94569274638376)) (node (lf 26940786663461) (lf 102157552558725185994768402) (lf 3227907) (lf 116560715481146))) (node (node (lf 1187857) (lf 3959857203) (lf 140202699612375) (lf 3391829)) (node (lf 120409073885339) (lf 69823350956091) (lf 16040943787) (lf 14227767303)) (node (lf 2886000675) (lf 1044949476249747652) (lf 974951) (lf 11543150636)) (node (lf 102816082665643) (lf 52232641470487) (lf 3391763) (lf 131954281152576))) (node (node (lf 1812127763) (lf 11437512784544503480342) (lf 1876069) (lf 3195245)) (node (lf 990879889489035404) (lf 106115691372719) (lf 132507057873069) (lf 100065759117336)) (node (lf 55528088969221) (lf 5436448837) (lf 2072701) (lf 12482723892)) (node (lf 130303739076749) (lf 794697) (lf 3211559) (lf 138551887888456))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1724fec18102ee1d524fdc45b07c927e644f871a93ef1b0c26086d891df095c477431586260c5402e497388b625ca4efc9df0fb527d6018807893e70fec3e8486b86e621aa4f8c01f000d27be25e857093db263c2388834888b0fbc4134441888a0dc422049eb850a06bc4f4c05d13cf02cc14349e5906a11c441949e381460fa24f0c6d300b9277e23887dc93bb028c4edc44707d1276600389d7830e078410049d5806a07424e9c6ad0b0527462b98592939f00ec0a180fe8b731a8c2dc80028c831a4c32049cd85b609e2106c20d0a85272e01b81d093931a6434d86888ba31a4c2e8403980e2031c01c49c785861f8a4e2c65506d9270e200883a938305f425a81c68c13128c4c48609090926fe12e827c91f30a24143822311f126f601b8364936b00944da498186a225fc4c049bb814e029443e49b982fa241a4dbc339090526d60c881c48adf02a42b7827a9367036c15149b184a2090c02e4615847e185402445d58baa01224d7c34d092126b608f80e4935700fc10349a98a2e264a4d3c1b30509269643284849347158c3d9464f8c9e0db2304c8ed0c11268605b83ea89670ce4259848a933f06440e0499d89e212124cdc0b7050d26662af88488ca302dc14982868b870db42e18650932f028c4844995832212524c9c03f0411226e0f28206827f04fc44d4991816e0a224c7c56d033609e24c6c49d0905262e00b801904f92626251819b038112be0cd84af0385261e21283d8930b0bdc15346318812038a2f0c5d90d0218c204cc003013216e435185e09307062c003498188ee0dea4bfc45707c925f6059805c8493092402e4977896212944bb496b92d625c635f897112f71afc4bcc479000d25de39a897588e21cda4b8c737094221fc39a48b5806e22d24b5c97112d61cca4b8c5710c961cf42af85610ac61cdc398872108b625c437b8973816e0fa24b8c4030e5225be1a883e48c9715742b845bb8b76192c1b6496b92d625b620086f692d715c42af85610ac60ffc39b87310e421ca44b4c0b71211259e153840b0b3525962b48527095221722cbc06300c20c8a2cac11f0816118a2a8c5970aa216524b1c5530aae164a4b0c145028e1f624afc24b128125762b482e904f5256e15282db0c7525660f082a492af253402e895581b60c2c153494d83be25324a1c1df1285254e293854092a3138c2c3494f86a20fb2326c64d06d9253618482a4835306a402e494b83fa03f24a4c30f062201724a3c3f70fb1251617487e29287036c02e4941830e072249fc3f70f1524f60f082aa9277026c48c4939828e033249bc0df06f524d61f586e2921723c4266890a8b93172432a48ff85f223fa499c3f7101124c62258592925f2244152492d8482017244bc89700b924ae18782a49253026c066492783c20aa2492c2db050d248e15f82ad0ec52486182830700b9247e0e8816303a5247617b828692370afc1618778923310ec1ea491788f60dea48ac189039d244e25884a50eaa11c43ab491189c6153a487c4b1121b1294445c88b0e21242e1b7839b073a0d241b0490986a20faa0d4c1a9000d172e2e58904916b074445a81d28353061c12081a90399186e2b1825d0c3609c2483c25d04e124162508488920706ac003490187ee1b9a43bc27110ee122247fc2fb00b923f60d5828291f7086c47cc11700b923de36b887e91eb06ac14448f38142032a478c39b073a0d9a432c8650cd923be123805c8d0f1a1c476c6ab0cd923ae365887e91d3028406648e780ba23960ee8006911711c438945cb8cda172c34b88ca8c7712c4191863b111615c2471c4710f252386258857091bf12c424445e98bc61a942f448dd8dde001a46dc8db0496093c3ef48db8eca09643bb48d9830e235e3658006911f223c33648d583b218342ff48d3831a13340e648d18d8e001a467c187000d1836352860c919b144c2c348cb894215c2464c3af06cd231e2528570918b1b84401805c91871b5c00348c1868a13341b2466f8d3619ba45fc6d3000d22f62cf87d88c231a0430848bb82a6034a303c8810c0d22e608f80e2916f0e1c1a348b582c6001a459c2e90b2522c623a87f8915f01241b685d5115b1a943264669866e0f5a333c6690ccd19de45586848c4b1a6c33b45cd8b9a1892455c6b10d5d22a634d8698914f19d424948a5823602ea206c0df0819228e28988a18876161a311c6b50d36188a44fc43308460dea3fac3f50fe922762e6861e9137054402e48998d1e156a44bc0db054d22562b6849291270644249489183c2001a2eec0490b92177230dc61b111f172c34b8570911b00ec03c41bb82d206ea445c5cd0d4122261dc855a82cb0824102816503dd221e35586a8910b220434a48838d6219d2440c6b10c4121fe23a800690fb000c02485bd0d4a175243dc0030b8317042df4879890a21de30e86718d1a19c243ac5cd0c7521ce1f68871814609ea32fc6ab0cbd21be001836d0b7e21b6349864e90d70de42214869800617242e348678d522196355869690c7188413d48618d56186a30ac5d30d46185242fc2a1040904ee0a5813b00b921760cd849290b710a421e837a8a530684294849290b321641f883ff0fe9216641383f30fed215e1f884010e19206640c83f1103521563d684a50f5d214e1a283d090a3214441e84a5107d214625884a11089) (q (ReplayFast.packedGroup 6 0x1ac41f38675145d0c3e2078387018a092c354825104860c3c51585a707de290415c87450da61f043e689ef097a017405a845d0d2a0f9c358834b06a219d447487c68d5320443d1874d04ba27bc2d386950d32205c358869b0ae61884356858309da203435483ef10091aa61ce839f07ce028c13e819b08db11c4407430f818a090c1288327017e249c073830e81ef007c00e88ba818b03dc354857f0782281c1c3832f052a169c2368469018a21ae1678720818b0fbc2bf83c1088621ac2618a45114e15cc12e840f0b060b3c276896b12e227e439887350d2a1ac4310867501892916167873c89870b3c39c40c5945e0f9c05180c504fa0d9c0cd84c30e6d28be1a583510e6e23a60cd8527092d1aa647486a8861f0c3c44f80f303ca0aa2354c57f0782281c07b832f0b4e0e1c354889f12170ae43de46a9852a103c520890b0d521aac34b857113de244a485c2b90f9a15cc2c184ed08e61f12474c57f0782281c07b832f052a11a42d38387081e0fbc219839d10221e8c485874d102e201412e86950d3215cc358869b0c421ab42c184ed101a0f9c06280c311d1283e293849292730f9c40248e9927223c405184c304fa066c40744339302227a07bc57f0782281c50280f70866007c00e88e8886715fc1e0844310d623fc21948a78d521aac34b82cf12d510ce15c82cf114d03de05f838701ce10cc2118a0f003e1b7400e86ef0d9e0c3c1bd88bb010a03dc14a86c3097a186c0b7820909b60802507c3870afe0f045028a2f141d28ae15c879a941f0fbc1c3840f078215fc5208a2b0d521aac34b8571093a129415c87bd0f82283c3e34a2b85b60ae43de89210f9a15cc2c184ed0f8a29143a289ef08e228aa522c295099a22d2520c2b90f9128be2bf8a05140e103c17e88ff102e20443d185731216097434a86990d421ac434d863d0c421ab430f8a410b06021407b84e3145e09c2221c36f06ea110a521ca110f8d290616d87a304ba09ec1928a378146033a502ca07076200cc03c803b064a28121c1ca0b059a0e0c51b4a3f814600940664a3d947a0332516c19b145928f607982a6945b11c43ba49ed8eea11c43b94383844a0b341c389ed070628b41218a3c924f249c02e4a3d8afe0f04511844107ee1b9c02e8a27124f036c4934a2d920228b251dc22d047628e617a85e18bc201222ecc6810bb128d61fb87a8945b15fc1e08225059a0e1c4f68383140e28d2513c2b90f8510fe1f18494870727b42bf83c10882281c1288033007601e41978383087e102420380f901860fa422249ed85b627b4480857f0782288c47f8a32942311c43e249ed8afe0f042208a070096013c1288033007601e41c1843f0812101c07c8007142227b42b1855f144225bc3d649ed810a0fdc3d48753106e09744f784bd0d2a186c358817d0c4227b44194a11852a061c48f895f040213240dd43878b5e0e1c50549a38aba268a505c3f707fa1c3a1c3c5af070e28da504c17d0ee50e1e2d78a09003a00cc01b8a2d0afe0f045038253144e16945088445070e282c1fb87a910760ba43e14a098b5e282451bc3f70ee128262d78a09120215fc1e08a0704a611044468a2d146b289c519c2b914630fdc3e14a278882289c0798927924e001a513ca25144e0e3421f4a2f82de0822516c57f0782288c16d892111fe28442228a0b070f131c1c34a0b945615c41fb8a0a94571a54358862105721e6c3a287c7145309744c7444587ee1112513ca230882289421f838f01f2250e4a18204944b10241534a2386de0dd421f4a218ac2158c3d3488d87662232504c259099e0a545044a1f85b6274437a88ff0f99287603c838f0076110a50dc3ef0edd229e44f8722861f007c00e86bf12721aea14bc6b1114d089611287470f3a0a5c4ef830f01221c0c04a8725010a0b343b287d3128e10cc211814706f6033c051825d0ac615c434a86b10c4209ec15c82db14331ed44c0c1e505490c3e4a3825d059a1d9418784e313021f6c0be887990f209c24c0c38d0fa6140c1bd842309af0b3c392430f859a26043b242258f3a08942b1857105721ed434a86b10c420c3c1668765128e260404a80910e4a1c0c219803709ad260615c87b50fa6186c167816f0e4a10cc211837b03ca081c469c0f50555135e12e87d3010a0254392842312720dec05181e504f60b6c15243c5878a1222187c563059a1d943e9838d061e1f6c281837b059e1c942118946861f0e3427182cd0eca1b5c3e9840f078215fc23f8981099e14641bc886b09ae15c421f869908ca1a6c35682b90b061ed42b987e307de0ff43eb870308b625842cd830f062211b402e824d11a5260627185710d2e1aac3368483066e0fdc1fe87d90e0600dc236836891a700ec4fa453b91121f5a112c49d059a1d943e983f707de0ff43ec87d70e0600dc4c087dd094a12843ef88db0fb60ebc28488d30a9e168c11284dd0a75285e3a3857113bf12e425689de942b0e841ce849a94271bb40034a118aba15844cc88171062131c507c981070d283601a89ff0509282e41a84ad14160a543a94a0b8dce1d4c2678259116928260e880211169281e0a281530881281605080d49407129425d87fa870f0d441c3843f080e0f924ccc55d1331280601b80d293030d444c08387870e0e0c1af490b902e15744f7874d006e242a4ffc30105fe) (ReplayFast.packedGroup 6 0x1b5c03a83f707de1f643eb813f016e0864146407580ea23ea10dc9010dae24bc1fb87d9044a06a408b80c504aa086c062857f06320494237854d0b65095636b87d3062e0c52112c1a9022e1b5c3e9857f0616091415041a9835222ea0fdc98103fa095401f81fb06f6037c15141fd844a07f412a4383807609520d4c1a912010c5e027804d06320fec3e88599111906a60d4811709ae1b5c3e9814312ad06a636b892f0352045c2bf82a1861a16ca0d4c1170dae1f4c06284d703520c24185805d00760a8407e850f09fe24da08bc4d7022e22ea12ac09f01fd045e08b8382848b0954122805c835306a418b43838706240228ac6b111310e0e36b892e862f0894150831703f60a9218bc94301f90a8601d838283fb07f415241a98a1e13fc1bd80df12960aa208bc1a904361e740628117062e049409083ef07d21f5a08bc21b0dae1f4c08b805d007601d412a824d139e03f43ef8747010a037c15084bd0c3605bc0be82070fb6140e28a850306f5045e08b811d01fa07e4155453b8d620eec44c422781b2000c2e085ea8353240436b87d30afe06a40a38143129216d20d4c1a90f3a1b5c3e980c5128e089c2d189490fbe00ec4e78433010a05bc4c1861b09621f6a113c2db0f3a158c062857f0fc616cc2b983fb0fa20ebc5278447024a164c18d86af044e1ac434a86a70ae2160c24e89108353240420a89610fb21e742b186d70fa603142bf853b0ae20fec24e87d114a216cc0d489df0e8d29462cc8949111b0ec423741a9806e293c4468125035114ee20a896105b609742b186d70fa6031434a86a10d6218f4310868f0d5e187c13d8891014625243f1857313a2111c29d4a4f875e11ba29dc3e90a75281e4558694912300ec4e78433088302140b78906886703f41508200818b0b3406284330eca1b1c4e9844106560cb415c8763130a03cc44844418882274a479c44707c9110622083c10afe281c148832e9123033c221c0b71435110617b82b90ec510ce062843311221104479857f0782090c128832708860cac52589e9149b0fbc1fe870c93d302e414348f3878215fc2208243140e09441938443052223cc4f44a4785220a1a1c7c38d071e0812220c441124d28161fe871893d7007c010828c888315fc1e08a070522110419746a385721f32220c3c10afe281c14888f30886110417b89ff140a1a8a479c01f003a23ca351c2b90d45234e14989ea91770ff438148918866135a33ac6b10cea1242219c0c511a6224415c84330d520e741cf83ef100a227e05b83e68867227c19388bb052210ca45dc14d113e090c128832708d2292c0298a4711762862525c05d1493007c0108282948f02cc09380f3019d27863de89e0913f053444f832f05221aa415c8432947b12f4325443387fa10cc380489f85720bdc44f8a1987fa1c0244fc2f70f7a1b4c4ff83c10afe2814351489191a61f4c44f8a190fa6234c448821b113e03142078a3d04aa00ec12687df0e8e12f448086d703ca0c343f1886709c613b410389830fb528f636b87d3018a01741858900945f00dc06a4a23919e080a448c8d30fa6227c4488a1985722862448c8d3018a288c3ef87d3113e103c44884e30a061f6c25888670fc60c3448048678ae6192c433858294471f4c44f84ff11231f4c448890185721ed2469c0c5128e234c4808251048615fc1e08a2300ba27fc505829113cd28b637c817d0e21234e48080c5128e15fc1e08a230cab0fdc2228a0b070e02dc4b08291065e034c01989fe8bef05f441f40c5859a03142fb83fb0ed1171e00185c70c6a19541b683bb0ab5225e16782b90e451a8e1fd87b88bef03142fb83fb0f4117de35185f7018a0fec44b82b90f71225e1fd8897059e1ca244bc3fb0db21fc444b83fb0fe2227c0f288d30ac6224410084e309fe140c0b787fd0ff212c42b8861b0d2e0f2c50ec6ab0cda122a44bc24304a223fc44b49f985fa0a924f9c453089e22ba448c89f03ca234c10246a3818a27ca2fbc0c5070d17be1a583ea8ba70db42e485f6884706440e8430f861e01221c3c3fb07ee1fda1c1c00703c20812187c5d30d4617ba112c891040503161668225070e0e0c062830f0846274e1fe86fa8847108c493c3fd059e1bda211c42307fa1bfa211c42304961aa449386ef0d761b0c44f8091097a186c0be84730dd5249e35488a711770944121805d11fe036c15481e5113d108e21183fd0d75108e0a6842305320cbc2d386a9114e103c47f803b07fa1c5438c86f90ae6227c4f781e50d32081434d84e313a5108e1e0857f0d52108c453c3fd10c70ae438046a987fa1c22211c423029a1aa447f84328d530ec401a8a1c818b0e1c18780c50ec21ddc35486c7859e1c72354c25d0afe0f04503840f0d5208ac363873f13de12f434a86a10d6218f4310860b05721d8c453886313de1a6434d86ad0b0613b45168772914f09f413c81c501460b6c0128a3c8d8f1dac363824704ae0a5401b805d117602d450d46a98d52218e2b985a70ef51aa6207857f0782281c363825d0d521cfc4f786990d361ab42c184ed0ee61dac239889e8d530a5401b88b5117612740518571065e1a5416d86b110c50316062830f8b4e268a062c0c504a20c3c207838704961aa412185a710d60fbc2618a45059e117435f805c88bb1cc422e896b0e3625c43988695016a))) (q (ReplayFast.packedGroup 6 0xcc1d980788c5b037c4c240e181c22612313c0db06160aa2310c30d0549090e12182510c2d187e3aa84ed0eb1185e47f89b300b9182e38d817d0e69181612e827a8c03097413c45fd83be07842de805c8bf7081427f837a8bf3078446145ed8dce001a2f5c6f3000d179635d80068bc31b3c00345df8dc2001a2edc6e3000d176635f80068baf1bac00345c98dea001a2e3c6c3000d171636c80068b831b741bd45bf8046001a0ddc02103750d561ce835486a70e741a945bd8dba001a151c39506660a8a2ccc6350c59165631a861686db198c1b640498cc60122001c6630005156e33186468a9b1a0432d43418d260d0229cc6930c0114de34985fc8a6b1a4c2f245318d261912294c6a50c9907f635281fc89af1a9433f41618c7a0582088c63d0221135631e860a88c71aac23144598d561162041c6ab01051316346868a88bb1ac422e44558d621152231c6910ab5118633e84d488bb19e426a44598cf613521a0c65d06810db6329836c82c317ec0b044558bf20582088c5ed0221020e2ef80828093176c02444338bae0122001c5c500050f3611c8a3a8793005c4dd43bf8abe231a1dbc55f11950ed62b685288757141444d4383894212121a7c26512b9069e00c81a6834700640d141a5803206921a0c335077d0cfe1cc8530863b0cc41a04317872e115217fc331067d00be00a802e8547006c1a742a187260eaa058c01701610956186859a844b0e6c1da40bd803e02f205dc01f017506ee10e81ba837300840dc421f874214da10dc445103108261cf846283bb0e8429a41a9874214e20b8c39f08c100e600e803882cb0e7c2ca4117803e2292026c39f073606a201ec04d112e03140b2803d009a249a01ec117007a0a4417b832e807b013408b80c504aa086c01e886a824f0d444de403d87de0fdc1fd8573017e097416786bd0e4e1cac4b587290e661cc434a86990d4225c42d786b10d3618f439c86210d1e0a84356860b044a1c6c22e803d012e022c1e4858309e6139c276826f03ba1cd417782a3033625d201ec57304ba0b3c4b586a10c7a187c34c869b0d121ab434a86b105421abc347890702de049c2c184e30412080c0ef81e500ba0ec401e846f08ae0dea093c25d0e561c9c35e8573082210642c0817105de087c1d181270b1e111c237417184ba15cc2c881278a4605c44368126844b097414a832f05b623fc13c827b0062064405181d10392032c24e8224854709f40e081c30162018c2f382998bb2012212ac56310d5086e08b804d07ee29142d382cf0e65077613c81950b8d013602686a9009a0774453417b8b22150c116821a824f104409341718b7e09c40bd817100060ef42ad421b8b1e150c087823b03f7178417941dd83ba013408b80c507820bdc0fd41dd809a1aa40ee804d114d082e1b688ad0cc107fe25284b1148507f62de800283bb013408b80c50782077419782990782233c0fe41dd870623fa026c0c502ca01320d4c46f101105961cd839f08de24ca093c41906d9013608b80c50afe0134148832f05ee0bfc18089ff007603f4072837106f2059400381270b5e11d428c4127822e1954026c117018a013419782950352169c2d7892f14560a8c4d182b90e8a1f2425e8255024e186c10d808503fd049e0b7817d1326080c3e2820b01f6030c00381dd03c60174093837a8417082c47342a3934628ac27183ef14821a8c15c8745054612f41e488668547097427187b70da21eec3a287c1097a27bc30d88670d2a1a640be841108321ac434d87c505421a24281845708de0e8c2a3822d043d049e22c812685431abc31082f104f604344e842558076273c1048225810a05bc30d422381460faa10fc5410a8e148c11d88ae83ff03fc07d803f041607fc02e41a9835228ca105c0dd06f6001c4c181e3040507fe4728983040506a6497804d822e031410582b90352013449081ff0b5e268c16d80bf0f361f343db86d10e8a1f2412e8573097a27bc34a86b10c421a3c357827904f6263c50f81950f8e043410f861b012e022c00185bd0d4a178c44480b0843f05f4508420b818a045c0d48a3283ff013449089a303520a5411285af03fe082c04280fb023a0c7410f820302de063415c821b8f9a1f243e284ed096215c44338697079a2872105c1a9009a248414a82250b5e07fc2bf821b007e095410f820302de063415c879b0f921f14258861a83ff15fc10d803f13460b6c27181ff0416021407d811d063a088c0e581c9093a00dc2b886950d2e1ac435586af0cda0ae43e687c90f7215cc2c8852704de1f1c25984c50f89082e105825580ba049409080d3006e0edc237420b837a268c16d820b0446072c24e85710d2a1ac431086af05721e6c3e687b70da21eec3e4825d0c3609e42b9859110ce056c2918527082210640d2836d0b92181210dc0fd0436047418e80e5043e0dc41bc820113061462112c2950afe16c41c384cf1169086e07e8205023a087c18e404d8352013c026831d07ee169c51342198d62189a0d4c2fd11fe268c01d89cf086603f4042885f09c627641fb81a90b5e00ec2198219043627bc2b884b9130620fa10dc03b086605bc35086970c7a1aac30f866d11221ebc4c184bd090a1eaa10cc16f0e861d6430d898309621d520d4c16f0f521d4c30d8983097220ca08bc1a9022e086c1fe87030fa6) (q (ReplayFast.packedGroup 6 0xdea55dc42d14d12aae264835109350fb61ce839f07d917062e08006952305f4131808704e11b4e56287c30da62aea518c19103911b4e54882c10f6a2b143e182950da62b143e18a31157d278e16d89e294631e6c51887bf05821ed416787cb15a21614548829505961d8c12580371556080c0e481d3099206ea518cac514612b4e2c384e309052b462b182cf0f960b043da85ab0f9212c42b8869711da2b3e4a88acd952e0f42565c4891593021454d428b81660a2a561c4f111fb060424246d38f7a1b4c1ff83f10f721f0401b80b711f92afe1ff87b891fb23f4069814f13fd2aee200870095232a443808ac5157d2a463a28ac315221ee416087b50b5a0ffc3e14a9189722a4455d4ac78d7e0f4255dc571155a2aec3e34a91897205f456287c307ee1a5c4768485097205f456287c3059e1f2c16087b50b561f2427787b70da20d5c34b88ed119616843e6855d0d42135444e869511561eec3df8ac704e2155c1308263091216e400681c7047608b429f8a90958f1a5c04288ed0c7f19a424445b98b7218fc17f4ac585821ed42d68ac3859e1f2a560c35113f523f614980b711fa22fa55fc4010f852af614980b301a52aee2b085630f8225a43cd411581aa04540684ab983660a4c1424ab78526264255ac17510f52ace0be848a95630524558485b8f7a216a558c13900b92abe03180650a8d2ab62af84ad0ae129864768a609557061c45f4677893e19da554c9b70f7121f60cb819510f92a9e2078a9a8bdf2204441827d092a028c2f74aa591da120a33bc6ab0a4e19da551c09b07a52a8645586aa953f23b454b499389da264a54ec4b502fa070254dc33707b12a662958523115d2a361d384a712a5283e24f8565151926be24f8a0e8acf159c29389ae931b0cdc4c64a97866e120a54ac4a310b92a4e28b858695231a9c2c74a8f87d60f9409180ba951b149c2484497869a125a545c2e3045e0c8a480c4e512012a2629386ab0aa215e435349e393c609ea543c0a307cd2a1621283d4950715ec2c7488982fa2222540c4f10a8529fe0be848894fb14141bd4a7b89b2146a45bc8b707a9298e1598a6284b7087412d4a79830609c253bc9590bd5096e0b481ec8493096c1244a7585821f82539c2a30a62193a538c3e9105d29be27784e510dd29b608a80ba94d7026c1ea4a69868e0f42533c5570b2125f614889ff050a0a1c0db897c94cb099c13481fc94c70b0c3bf4a6189f21a4a311c26505d2263c31186e094bb11c423a8a1291d723ac3c84a198f5611d42f04525845a149206cc0a301b1260e4c18a190f7d114e3278531115e114c15149839306297415c86fc94bf0cf40bf848894bb260c1fe8a5b85721e2a52cc2b305721e0252bc265131d2956174859094a7293c4194a5188ea2372527c4750bd9293620187f29497148c2c84a4588e2266251dc16f0909260e4c1874f07fa1be2519c521092100a6014817f038d260e4c1871707fa208a0adc1c702b60712515c1a7038914962928542944f13bc2944a1f834e070250ec3030509282640a837a9307260c3858a09097212b440e8471103d28263df8a090f16161c412855d0ae20ad43b6869711da138c289899310392846401837a8747111c1d1846e9413167c200881a91c7238c3c849e78a1a145c4ec49df8a0e14444ecc81106f526f62b1877c937708cc11c87649307260c50c49b385e20bbc2ea499382fa12120b9c1730909260e1fe89830e0616b450546b18a8e1ac41d485d49307260c38a85a9141509ae13583bd08c5260e4c182df0afa157425e85710d2a22ac47d85930e26111c1fd8a4d12de1c1a4c1c7190b3e282a005c1c1001607124b8c93104ca1e7a4aec5a10b5a20ea45ec8bd0fc5252e4a5884d0b5220ea4a5c59f0b3a20da4a3c393073215124a1c5ad0b5620da49bc9370fc616743ef49378b4216ac42646618cc20c5a176c57d021a0bb2081c103020a164a499c399072e163a498c3350a2924be2be844d05d91ac62a38543074a1ac2175c57d05d614ac2c84921919624842444927877a1452490c33b0a5124463a6837a920313bc32748fb85be1b82473c1910509239616d832e919f149c2b2858e9197139424248bb8a4613942a142ed85da164a45ac4b50d2519de33b8542915b14042c348a78fa60dea452c2ad0f91226e0bb8a08913323343e2489185c60b94219488989461212436c5110a0221ae3c4837a90bf1e8c1bd46878d0e150a40cc95109091fd647684888dc315f435546bf866e1222358c5230a511abe2b389308d57159429385908d5315b40cd84a309291a9e224844d115d1a9625a84848d470ab43e544b389e212ca34dc84708f217aa34cc7130c2711e42f245e981460d3a0ecc44701b30d2c1f340038006184c0ec407f80fe03642f480b0880b22ac2c84227880a089a349c17909091a462b482788d1f20cc25c87528d1b09341208a4a8d17061c0d58289050a02cc184805d006209340e4468185ee0a4419789e7136119fe1258295065d19f607180b9023e0fa233dc80908021c22323c647101119e63f8866d87fe2022331c5e507ea176a32ec7a908021bfa32dc5ed0802179232ac857104e0fd43874653907619361f888308c8f0fc440246458e32100c400463d8c7a1fd4383463d87e6100c38646358c6a1c3c20187f68c6b10041ff87068767) (ReplayFast.packedGroup 6 0x2c5448b809f0c4e0324122850f040903260f0809f0c42245c1b985210afe07742d982f70191027e48b83730a4226ac002893d03c22c540c58159048627e44eb820504020e3c271850f070a05bc0ee80c905b623fc0a4807901fe021404f803302c61ebc55087aa82c70cfc25181630f2220fc41e825d04e22c7430c416382c61e543c987990a4e2b5c2b68573080a19aa0b1c9b90c32187444086711452122c40f83390ff503260f08b15000a090c1008163122e08141c2838f13562b741148617156201e407f80c9013d0cfe3ae87550e9e1d5c3a187590e8215cc2b28ad704ba19ac339866f0a2a227435685830786241a0acc917000a078458a8959067e01d40ac8187125a081c06d8b2282b314840ac87470a070b0c3a0433f83c22c5a0acc159067e25620acc159122e14840f08b15040a143c28187de867f05640de8917127a078458a818b04560cfc10384e30a1e20fc42287af0bee182219fc22b05b6056449e81e1162a062c0b785fb0c0d05662908005127a078458a818b0b9a2ca45938239163205f43be81590f320b8433b4159800a24f40f08b15031617342908b29037a14f411c84a30afe0564152894900be0cfa58cc2c30f21173649e81e1162a062c29085cd04720b0c59545cd9632173248bc93d122d181e42287af107e181c3ca4b2b8f221e4c3be84ed0c112ca60b7820104861f6c0be878095431eb43d98ad90ae62a843354b1d915622045148b1d0f652c9e41e817d0f2509fe25a817f067a2c4213bc27f0aa609da592c74f09722072444c4b50d0e2222591c38d01f92c6616d895890fb220c4558a0f119e0d2c479481393ba164a303c9890c0e28a2290c93d0a42204c53e8adf1095204e0f08b15163114864d58005127a078458a818b0a4227e431082a505b60c444a4892d00be204c420875510161fac3ed881d0f5629f425e82390ac6277c10386950d4205bc44088750f221814300832310fa186a409c0050a4207841528949162a0c4449682db0c4227e44d5893d01ce204c53e8b18902712c402f81e11046204c3f787e10eb61ec411c856313be18ec34a86a10d2e220426a88ed1646081c0b781c1164e1e5a591c7ef0de207c414e815909c612140be817f05b218a443d8269131e2c8a290c93d03c22c540c585210456059c5924b278c36181443ec0970116040443e4b25927a078458a818b040e138c53e8841109e157425885710d3a13142a18527164711e4423452193ae081453e8841109e1d6c25c8520964313b44334a3b85861e72290c64b0d2e23b4290492d800a275c126892c8a43081410084e314750cfe59082db16461b243c187910f2e1e043c986770abe2ab43cc863b0d2a1a841868881110613543be898f10ba0ed40cd82690a4209fc080833e964705f442082c30fb517de3ac85f70f2921962b8886507052c863a0875b05861d1a58fc42f08dd17363ee87810fb61e742e689928a070b0c3ca418b8316140c1034b1d8ae61aaa58dc2390e8117ee0f082a50556047458a8005127a09142fd4b1982ce081a357c5730d5d2c5e0b38200962b24f458a4a7d8a2e29f258ac03f122d17ee102850f0bf526ae49e89ab0d06245a589c7950d561e4a251cb13094620f4254883e8947128c25a884496271d543ac849f0ead173612e85cd131d03ce1e880f307ad26ae23a81e1116e26ac1e880f3055526ae0f083470712059c4d54b1189da122a341c34308720f4219fc3990baa01240fe8683001608e419f4b0f85d21a42586c425086e217a49ec0df12792c2e17c82a88d0f149c343465d88fe29a20f4c5af0cba1ea40f483f707aa1e92584c4b7136d2c1e4d18570960b037c07e465d8b5e1ea41fb87a501361972581c3f70f4907a63be8b05063e1b3c3d180c50f4a2c0c0f482b9059a1e6c3b0825309fe0794102803b0c2d07a6582831f018a1e94581804f0d9e1e8c15c879b11fe07a41524b058b561ec2581c439084e217a580c2b90ef92bfe0ef820095fb037c153430f861e04d257dc963131d17362e6867295bf143c27f8a0892670a5401880ca88a70ccc229444b8666112a345c0050d1505ee499817a88a70e5c2294a9987322a6243ec01910f921762b6885c93e70e5c4f946a7872e1a9a2b5c56b0ce9091e147824688970e5c22549e7851e2b7a4c9c4a9132516e619885b88d170a4c34548f995ca23e22b3c49f0acd277e2b1857092bb14144f345018a02277a45ec95d11790d563b5837a86a71ef41bd41d580460d5207ac02306a5035e06b80f5053e07541024a3387760ef44348649138a0a8c5194af984720702579c0850cd1283640b837a848f283412b824715e5112e225844914e528360d984c914192bde00f8af580460faa579c9ff13d20172578c2f705092bbe0d7830905092bb60c084f115ad2bae1a383d895d32b940034121851204841424ae792060a2245bc8b707ad2b9600f802105110aee15d8797056a1de215dc2b905761d7a56dc285120700844814a0d95b6283256fc2f7050e0a140d78adf04ae017408d89848cef15cc276867695c71f5c11a876e95c31f6c11a877295bf2ac41974a0d941a074246cc8d90ebd2b76197822915612b6e00e802103a12b662768ad7893e121256ac565135d2b4624f849286930dbc1cd839d06920d7a562c03703a502f608d80bc94eb0b3c53a4abf8e5a)))) (q (q (ReplayFast.packedGroup 6 0xe7c1d08a33101e2aac4a781910366028c13b87a2867f200c19c87f1004a11fc350889d0d2a22ac202839f0742241c13887a30aae095440b86ab101e13241a441ef880a0e741cd809104de1c240f7833706721fc401b836083df009425887f50d2d07b61f78802836b091440a80250a7a233421a85b68177016c15687d280b7091440a838f00b60b6c34a88ab004a02ec3de86e10c4d02ee02d80bb100a1e2416d869511020bdc3d1833f0c0902ee05d824503dd02ee1ed864680b714243de80bb080a0dd402d805906ee0a9c07181450cfe07b415240bb836a016405d870907da0fd44024509836a1e8c34a8881048a20541ce839f04ca153c2d187090ade142413d45a38f12101415b82b50e5a1dac1c2c1450cfd06d60128385102e101414781b5101e149c25286951106224c20284e7851e0a1219fc0a307d909162738817048a1f4c2d3833e8a9710141ce839b099a17ea273c607004a14f42c4857f0b6209143e9839b073e203427684b10f12219c167840f0e5a053423744cb849600f224bc40f10cd101601c874c87bf12c44ef43c380721d340d98a1486db129432542878ae21294313403987be1dac1b687d3050e00e41ba837706de0acc1e1835287bf0db43e982c700710db63c4803912160f7c3d1825d007200942b189ef0d2a22ac440840505b60bf43568605102e0db44024405850e0a9a1efc28700720dd41bb836f07be1f4c15982c706a60f0c3b543638ac20d8a1efc287007226143de82b90f110f0e1e182aa85e70cec241428786ea0164071837706ea0dbc2d18353080a009401c878913de1a5444088ab050e1e8c12e82f305b6181416186ad0fa6201417e881706db15cc2c983df0a290bce3c484cb0ed60ddc1ba836f0b461872143c78906ee0dd41b785a306a60bcc17b828685e7186401c428786ee0dd41b785a306a60e841cf8255102e00e42a58273080a00944f7869d098a1a5445588830d2215fc25e853d0fca1b6c1c8831f028a0a4419785b10456119414380b7100a06d440785270d56233c0bd8545021e113c27984e706da16ec319865705e601141088497054106d60da8284880b0e7c1d0855d0ac6101440b45a386ea016414e80e489970b3401cc8150072132c3e9454f85d20e3a265c4cb0b5a20222a4c19b135d0e3e2d0881683df16b440a403980720ddc1ba836f05b60e1440b82df06a607bc152431b886a254201cc81506361e8c1c780390d2111b6293846c80730e841cf8255102e15744968025047206f41ce839b073e152440283f307de1fc4401842d08de04a431d880d068a0f4c01c8360871f205418d87a3125a0dd41bb839b073e0dbc3de838f0e12152440283ef100610b4237814705622afa246c6950ae10c6e3c488150996202418d859f102d0c6e139831f06ea016c02c837706de1624156831b057e12341a944cb88ca0cfa246c5d10ed50e161cf83a10b35069e0b981a6836b06d42de4231857e0a942fe876a804b1a44118833f0dba009443f8348804b00943a6848d07090d8e3578804804b0e841cd83631022168c2a7822b073a0e7c1f2880507e61fc4478835f068a009440684b90ae21a8426a81c702fa1e2219fc39d073e0cfa118c917102a08c42d4881084631e241b7837506ee1a1c4088917102a08c4265831f00b601642ce831b055a18761a985d192b216f2265c81506c60e741cf87890c8e161c30e837506ee0dbc1fe880308760b0455f4231893a24e435088110996135440886870ed617443a681790461174644788108a3b00bc2e88432846319e433d84c7099e1474407874d0f4608c44c4493993be1e8c496c51d0cf5132e40684cb0cf1245e12286868b4715742d18816911f133c33c4865833609da343c8110fa61a1c3a684cf0b5e19e2343c7d310221a1c2d78808908b09945874687908a1a1c3d1849d0ac615c434a888107e220143c48563073a0e7c12e8a8704f90f861f08494908b1a1c3d1819b0c4d1abe1ce839f07c91ab61ce839f10e51a1e3e986870d231c241c7c39d073e0e3a343c8110b5e14722a4c39d073e227a28ec39d073e1a1a1b1c8110a920d8a284c0a312710d8e408839d073e0d8c2d7833e8a03157c2e6436390220dd41b185010a12257456f82450fa514263e9880d0972138c1bb836f0ed614740bc82310b3a205c2ae85cd0ae2203c3508a1509aa267a280c81106ea142428088150ed60b343c44687913e191a33bc17d038519ce4e682a48a970dd41bb839f06de0e842bb857306a6095440b43858fe20e741cf83f307090d8e3c488110a921d341b1837512ba2b7c2a585af0c31189e40784790b79186616187d280f701ec13e43638e9a20443b583630c321f4a2a5c6790cf6123601b88f086c70ddc1b785ab0a3a16bc40485490a960e741cd84010e1219e414a803706c612342d7880908021c240e980370cf1187644f87088c330afc3c4461784ba0b84348460985b61aba303c4750b7917ee1a2835e8b9b1284432450f911e1212245c5890635101612a87a283df016c1bb81ef03db05b40f641ef83de0f0e0f085bc871f0fd41c2c3e510090d2640183fb06921fc219fc3e50c8d0916161878883df016c1bb816d03dd08a60c88af0840312942af888f15d9077623a884283170afc3c9416388f2027a0acc5270c9627242a140c98d0e2b5a04fc00503c2) (q (ReplayFast.packedGroup 6 0x12664e7855886270b0416182bf055a1bdc37d870104db14842f242458a2e10f42c340b98e5a02e42d38244836b0ff452640b981722664396855f0b3e0dba05cc0b9036a158c25341b58172268c2cf872c81731cb40da855d017e226c1c8826d02760c344f580b8827704ec52c82c30f6904ee35187e081730e741cf80b9102e116c2cd853302760c4c52c82c3007a1a043da4313873e1f84156885e81732bdc22d83e503660fa405c84990b360c4c18a82810276093458f85bf00e6250224cc5330932017409d824d163e01cc2df81870399226e396888f8aba167c202480f901e21e61608877855a1c8a439c82f05721f020f6c1ed1069217e53b87ca902f1f541618822902b0ab445f48118faa0ab43df480f8f6a0adc392426d8ac209b43eb41d981460762303c28f0c0e0084578480d8abe1584415426d8ac2157c510882b036609b2404c0390c69200e21b837a8c8b200c41f84b70ff902ee3d8879b0e4202ec3b085870a2e1414322885e900b0c341464803897612c43fc474d8782016402d435f86be1b6e1a1837a8d5b120c1bd8337130d09b615687c1061a09b4153464588be1032136c0bd051909162ae8405133106d63a686ad0e5a169c401826d0e5a1ab42ae80bf1332210c2b088310c8a0914217841f0e7a02340da46458aba1b6a122c55d0ac220c44cc80bf100a09144bf83510c8909162ae8809141906d6122884d036a1912404c55d0b5e2134122808507a6100c1a18800900b11dc4cc48038d5a200c396426d8e5a1ab42d386ad0e5a200c2ae884f108605f425c86db085a09b2401c5a714891ef615b873a8d5b15842af872d0d5a100c3de87dd0fae2b043e847bd8d5a1cb416184030f7a167c3ff47bd8ac2157c2cf87bc8fe320ac3f2c4790bb51f4e3d588cd0ec11ef64238ac1105d1e8e21688528f130ff440d476b804a2ba23a6c55f0eae11e42e3472d8ac2157c2008835104e11e457b80068e1318642f546dd855a1d12357c2c10e651ab605f855d0eba1abc322855d0d5a1b6e1fe88248d5b15743568390836b0d4423b81b506862832356c42d0d591abe2ae89c28d5b214c421817d097209b2348c81b086a1cba346c54b0ec91a2e0428aa68d0f0c3453b4681849a156233dc437114d19e64fe889b0e7d19b61a888f28caf00942f04647804a171a319c4731419058e2e48025804a058a04fc025013d091e01282468c4f0094477461d804a29f2290c0250a41186601289aa8c0f00944f345fd804a2ac22fdc02512f9092601282488ba300944d845cd804a1a322e0c0250d15090e012824286f700941bd45bd804a1a022ddc02513fd01d60128074862b009418a45a3804a234a2b5c02511f104fe012813e8ab300944ab4553804a23fa02ec02500b904ee012813a8a9f00940b180068a9700940b188c286df0dbc4234509804a058c2f544a794761ec2236c50514191026424840588f217221f6c77b059a213a1e1c0f901fe102407243a189da12121cfc91b0fc20b343b2439d94ea1cec1cdc2c30e490e464e3884e871f28942e04377804a1cf40b185c886eb10ec02c81e50e390dbe16187dc86c701cc03b81d086c311e42f0434985821c8219fc2c10e350cee16187b0850f0b0c3ad426d8aa60f541e88085066e21da122c55302fa12d42768878846313c445a41ef88e220a20f6c4790bd906d626383af06bd05861ea881e81771ec43d2843b0e41016e411873b0872109c50440598876109421b8abe80a3076c0b0403988f227c4484402586c6009401c8286809b129c1a6856a80731e2402d87d3048a2054026803908760b043964039848a20542c384e30072014402d82db004a14f41cf83a1017500e60da8051009a016c3e980250d3a131434a8883048a205401c86db0722152c406859f0962205c17082e30f46016440785cd0a4e05d45688543034608f429c8890836b016c3e98245102a0134012869d098a1fc425d81b5101a07b42c388cd09c61dac11a85430a8e0e9c404859f08da205a0f6c245102a10b433641b588fe091440a804d06de2aec33c40bb8b3616da028c245102a013402d87d3004a1a5c476869511020afc3b582c10e5a10ec2c388cd09c6203425880510f46097413d80a307da20140548709048a205421d8a97154501460128245102a1a8443a805b0fa60afc3b5804d05821cb421d82ad0f7a233440684b10b0e138c34e84c50d2e23b434a88ab110614f436d839b073e0e8412a88170b6e01441ab8b1f025218ec545823d00b2203c3558527141e15e42bd85510a82120c1bf845280b3101426483c280a31abc40283a1073e095440b8245102a10ec466880d0d2a220c01287f10ace189a026c05b0fa61b7402c805101761ef402682db0461013602d87d3057e1dac0f6880501761ef434a8881073a0e7c1d082c10e5a013440681b504aa1e8c12e8872809b016c3e982c10e5a200c34b88ed0cbe1a8444e80250fca1b6c1c884b103de09b4026855907760ef41388a79090605d4537404d879e0ff41fb840f009a1c240a3880884db200c0f681ef004a12c440280bb0f7a1a5444188810fca0e441cf83a106720cec19e87f1067e09b40ba83490a2a0d8440783750f46095440b85790af629cc50743758d2a22043564361880a0e845558191036618043d143498fe220144418881080a00943f286db0722) (ReplayFast.packedGroup 6 0xfdc0f7c8110f1501ae02d81ef00d518ce3c983ff0f0a25a440b41ef87e207ba260c2c106bb0b243cb41ef85821e4c3c680b707d60d440b4c3ff0f0901ae1f8805b00d605a42b884b903de130423c89690b8905a641583f70232207a035c3f100d502ee3ba809f813e284a035c69700b601ac39b871f0e620e740b28969017505961e0847702d20f5205dc729098211c4406407192ba1e4a035c05b0fe2255405b89e707d602ec011805d0286033403580f902ca0fa202dc05b0fb201c43e182ad0f1d01c63c7848f05821ccc15f863280b701c4140805b06b91826157876e80e301c4304809b00b60d7426d407180b621e4038888f87e220bc161878c90f3016c038885900b601c430484ad07e21e34556869711da25fc469843b0a0e161c19b882909c62aca304c05b04360d7605b83eb016e16fc0b58288818714842ef4071816e034406780710ad5016e1fb805b0f021f541ae80c30136230c407860905010d7602d83f70faa123c08c828187e21f5a02dc3f700b60a041ae878b013625f438f435d9022026c43c428187ee123c140878b07e21e3408cc0b702310a0602d835d016e0a0242cc3f10ea10d7602d83f7091e204408c8281855a0fc43e0411987d603d41f483d507ae101c1ae82090232033202dc05b0502030c46b8609102d1a061628587111e1d7a304c3e902da1822140c05b050202dc40b428180b61d0425682810f2e2ab434a88831156205c1f5834b07d2111c34089d08503016c1fb878b0502205e1f8878c85030fac01183e907aa101c21b800708f621aa02dc3f700b61d3c140809b067d0a061fb805b0e9e123c1f88751016e0fac01180f507aa0fa41eb8343080e001c23d891080b70fdc02d80c3091e0a0440b848f0502136a40bc2bf05821c742ec83e903c218260b282aa8503026c2ef809f00db0afc3b6405b87ee01b405b828100b6136e1f8899e80b72ab434a88ab09b620244c0805a89b70a9c15280df04362164469843b0686161c26d837a80db1824036839c8d030b6c4ca406d8c1212b455682bf0d2a0fdc036821d87e225fa0b4c0590e5d01b6247821d129a05a418583eb0696008c07a867500ba217c066807500da0b0439787390a1a0f541ba82048c1312b455682bf0d2a220c1f88609043626ac3b74609891e1a0447f828d138e0faa02dc0e70586205c02d860891ff2bd447f49e78d020fac0b4802311fd2736247816891ff0c2c184805d10be23fa4e4c47306f526564ca828c938f06441a584948a7715ec29d46758a4e19d24e1c18703920904126805c93630afc3b84423893a108a48fc91f0bbd26be05b829315cd26ae30c85da934715f412f85148a0f161c28385b68c6718cc3b841dd83ba1722030c061061d18ce04f85ec837310a421e863282d305a40dc434d8e6e0d34394499f8f1a25fe160873090bf007442f4169851a05a4152497d8562203c3bf480d8e3e1cbc394880d0e6925ce4b9875f058a1c7a4b9c2bf043b0b0438e41b9851a0a9410e81b892bb11e446b49578da61f12124c29303662b94090824908e21e542588790929324f43e1455b8ab6180a4a0c2bf0ee224f601285ec92731bd43e6854f0ef524b63df891b0ed9247625c81ee922b23e421289148c13026c30c89cf0ab2007c01086f30bb61824146491b804a177a485c43b11f3161c447c50d0b6d205604d85de901b0ce44768a7e9013246c3cb82c70ebd0a1e14387408f5b248c3bf82af0ebd1b7640a88d68d0f298c09d879689331b743a041b78a121de205dc1b706120a3205cc0bb0abe126441a899901721c4c406856312e61eb224cc0bb101a157c2b187ad01721c4c05b899911f2157c05d84050176157c3ee85631332126405d80b90abe1c4c49d861385821cda202c3f7103d02ee20288090b4e02ec2b184051012167c25340bb817606cc3438ab70c2502ee40480bb080a158405c86f912e61d42404c56306c2223c0d98687156e2024343488f8d0e02ec447875291f30c0c523488f817602e437c87e592d21a8e1ff874a8d0f02ec202856101721c343a882930366287430984050ac21f5c343830d055a1f02343c56101762ae43a840bb8176158c1b040bb880a02ec181861305222924343856111f220bc43982cf059a1cc43b781450b791a1e20285a101750cee4ac85e4817710142b185610c2602ec19d87d712e61e7219dc0bb0c26158c343833b080a25cc35144998932129a351c5610fc91a1e44780bb8d46158c05d84a70176101424cc2c30d0d02ee05d890b08e2184c2b18a35016e10142bf82bf055a12641fb87710f8614842f64499858206f443c896b0e6a182c40286a1097216740c884d515f21ce205dc613080a158c05d84988fe70ffc3f9449985860b0440b84a7073a04ec1cf86f301360c344c0805b0931245621b847706f502ee2bf890b0c2610142b182c1057e0ab448e89150175247640d891792761cca48ac613058225a41ff87f312761ca2485c6130436158448582c3105d242e51084050ac20b0415f82ad0e621dbc3e0809b08760c344f584988d0f04ec343839e91ff050c06644058aba101247cc0b7148d04f60a7813d00b923c605b891c91df00cc06a46138172184a18ac2930629234e21d8aa28ba7174c09a431595ca0c542d1489b8356245242fc03300b91cb63ee86a388f2230a340c0f51341))) (q (ReplayFast.packedGroup 6 0x14241ce4a23816a034a510c03101a9285e11a8a809423133c46449ff866612424fecaa50d2d03260bc84f1019127ae2c4831f00b6282a4eec75f12b2235a4edc0df122127264fe8738938b1dcc23ac47511a126ae01285e48a23265c38f443d887a14424cac5e30e3516662be85790af60b642cc89c484230844249497d8a2e229a288c5110b0d25ee28281e5040525d649e8732929310a4582494192b2176249cc2bf04db1bec2bf826c926315ec22485928c331004505870a80b7016c3f18619109e245616482c7056624e439e439180b618641c848d391a61dea0b1c1630ef5186602d86190f31242e25c89de91a725642e4461980b61f8c2bf82c1057e0ab430c873c8fe324ec41246198c321dea357c3f7104918663e685210b91142e3f288528233142c08c405b80b61e3c02d87d90c321a0615687c28c33016c3ec86af00b625043ec43ab885210f44e4406d88e620ca02dc06d00b61e041d5839f073a186409d43ab80b601b449d87f0818714140f283ab04060934020405b80b6030c1bac79705921c7c4f58a628187016c161839d13560e7a02dc05b00da030c365893b0e3e25f4162875f0d02109421b886b0a0a07942db824f1445030e036805b05820afc49d871d101e23e41ba80590a0a16dc1278203030e1762036c3f70faa01b441182c30f1501b61fb87d50f160b041fb878b0e5e20441fb878b0faa030c036485988e62842061c57f0185204e3ee89090fa11a3e04b8a7889fb15fc29088d6888b11cc435439787320e5c2a8443f830e1782035c24115fd016e03587d900b620e416382c90ee21ccc159894880b710fc035805b106a111448a8770888b01ac3ec843f12760b14399411989fa0dea02dc06b0fb21d4c02d87a90dca1fa440380bf023110fe03580bf100e1fa4372805b0f521d4c3ec881b023220d4238868f04361f642b88695115622041708995070d046617084ad155a1a54350843f09aa04621a4c34915590a0644088ab10261812035c06b0502111439287e10feb0b3c3c0444580d61e04222828100d61fc646187250596203c3b288f903c210941ae4349910a28a2140c05b00d6111449d82810f3a285c34a87810fc20d2417487b50c320e7a1a4c25d0691186630c88c28f4f1fbc2b9893086bb0a944ff82aa846f0d54456877282cb25ec39b406b80d611140b2823686932204455827b13ba274211bc35d0e3e1e5c4048a630c32235a035c1650e82016c2228165017e1df411b83490f2601ac340434992761c7a0b2c16506920b0c283c3f1105d0d260b28859088a05941a482bf017e08dc28382c10e3a1cdc47c847700b1141e05f844502ca0d2411b82bf0a0e234c48587f1066e1dcc33c869709721fd21a4c05b0691141e160805b069202fc11b89750876141a11bc2e1046e2ab421f869486930fc43d34165888a059416184c106911c2625c857086931cec15f87790e121a1a19fc3ff0ffd0596222893b067e0b0402d844512760d244ed83db017e182c39a823709721cdc30d808502c9276e222805b12760d241ed80bf0582276a14bc527052d28763f082cf0e4a152e1cf854b027528562a885930af62a62506c3b9077a02c24ffc11d01c527ae3cb82c713d527f63bb89f1804a23724f5c75f132f009446b497f804a175a32bc657057e1d8244ac19b095a2252222c97f08890f161e2846292ff25fc4cb49c794ce09e24bfc97f017e0fdc4e3821a93b708dc4ba49c787b6271c2388b2513b5279e2be8813069d276e2b8869505c2276c22387f311e722ac44088f293b715c434a88ab1102258c13d80a312121fca4e3c237103d23ce1a8894f014623ca4d5c5090275265e1fb874e846f08dc556499586a2265c479c27b11e6258a4bfc05b160521963b089590bc121764bf879a900710944014647802e006413b45e38c8e1cfa187c067061d10fe4418881033612b4329843f10c90466441888105c2066c4c7865310ca21741338269021a14bc05885e30bce04640fe491d923a1da24bfc6570ec1247601285c4911f1dcc19c87688b17118c2c584928ca722044558afa846f12b41708236892b0ce448242378d42135434a88ab110622040cd898f10ca217424a826912c6005c1cc852f0666113405885e30bce299408cc299046e002a02dc05b0f32016c08c883b0ca625a42e7c3ff1001046602d87e30b9e194c08c82c10e79046604d81188b9f016c4478824805f173c01748ff855a1f32447c05b07ee20ea43bc1630f9911161fb87d480b7016c3c787d9088a016c3c787d910ee1aba26dc42506f5016e02d84db11fe223a26dc4db00b7016c4d78280918300dc460489b907a133444d8a1289b721dc26d88ff935e016a43bc05b135e21da2dfc8f50b7d1f962128437139119ee05b89a10696283c31286b513b6233a035c425086e11dc435405b80d61f643c7805b088b0b0c41c405b80d61e3c02d87d905821ccc48589b080b701ac02d883510360e1c4b48444871f109433d421d8b0e26044ac8437071d01ae035805b0e5901ae3f2806b11fe205c04d821c91ff086c3f2c06b00b602dc3f2809b07d616fc23c86130f251f9602d83f7103e25a43f9406b80d62164035805b0fca1d5a3f8c3f10ae22474415406b80d61fc443cc0e712f91fc6035880d0fe21a1a43bc93b04351fc649d87f0901b21dc38f47f180d6) (q (ReplayFast.packedGroup 6 0x8f4117801b025217045744129852604a200dc5710d2a22ac13985270cea15441a5801b088e227c2cb82e482b727ac29e8a6307ba0d3400a807900c20afc0b2815b0645059625284b10b2e27b20adc29308ca15c434a869d110622ac262810502ca1dac14987750366110c1444105872e149c35585450a8627fc2a885790af60e0403381050ba504a63ba81b3051202dc17240618a7a298c03c83dd069a005414982d906160c24288823506461b2c02e803100c212742528793036609240e8406187ba005429e8a6313d601e41a681290a220a4c2b886950d3a22ac26280610f2606cc14480b71531018638f8435046a0e8a00ac53d00f2064c00a86370c7222ac4548a7d07de192c2be88fb07f612f42c987570e9619b43a8401583260d344f5853d00f2298c18f8015101e248c1568499086a1b4453e84bd0d2a1a8434b88ab113a1354476802f113100560c9853d00f22c6c19184990efe1eb415784bd0a7a298c4f5834d0e3e10d40c9877f0afa1e0c58d82730afe119403c85710d2a1a8434b869d110622ac26a84c5072e00540cc82eb0b22040c291830f00c2151c0e3815b145617fc26b817f0f2213ec456868f06fa21aa0bfc17f04d5064e29e85390325156e3c687930f0a02dc4a745218eea11e4468434d8a7a0d321eec3dd0e02125615686fc87bb14f4531834d0a41068e4d586f68037192c34b88ed0d42227434a88ab1106149c355867515aa15442bc857b034609bc242849509de006a0d1c55704e205d41ee83fb0346156c15140c98466032242ac56d1529049e264812688a70c7c43c40d98aca0362140c0b905010e4e2b488f28037006c229430f87260c3a14bc565052d030e1b980c28ceb159433a482b837a260a3ddc005138515262b285488d830a44478468f8852233230cc14f1265181605c86048c0302e430045cd817227ba2e3c4650c31166618f868687170e2c1a345218dee24e437e43a38a4e15141d1855083270d3453180790afe27ac2b886950d421a5c34e88ab10ea227426a88ed098a00542cc82bf0326165c017871b0a42171a2cbc57f0b2e10d42908a1e8b2f222439a8431084211cc55f402f82fa00bc1988488832727ac5318079069a15c435088750d2a22ac34b88ed0d3a131426a80150b320afc44e873f0ece2714017c23906460e5c4f5846502fa2a744e085970b9a09c4347808b0326040c2bd848912420ce401745cd8aae098c0818a5f0325166628884650e3e10d43a0823506460e5c4758783046a15fc2cc8a17020614ac552434d869a159e1608493894a01c209fc29313d60fbc249830b06122b9402e813f0062034c05b878c8a7312f448943b1897a1be21a6c079034e0b044ae85710f261a542938675115615441a58447113e2a62190c791119a0634218842112f621aa171c4ef05e50b7e160875e834f0b0437e407985b60b7c17080790f361df415f886480f3069c03c82df0e020a4c16d8a8680f3069c41582db14c601e425284b111160a4c4d38a03006e226a03cc2db05b227ac2b8869511060afc55b82e30526194452489a7064225541a685cd00f10d3616d83ef10a90c8614989a71492194455b871d0e6e1cc44448a0f111a0d3203cc1470b8223342ac8031007601e42ed83b11426175c2b385c485cb0fbc57142e386761bea16cc9eb0dfa0a4c32889a70e3e1e4c36084350a4e129434e851115fa131450b886d0f21069e41582df14c627ac16c8a7d0e461a8434b869d086a135447684c50efe0afc3b182df0efe1d1425e8239119a1f144e0894705be1dfc11c8a9d0da21eec17182e1112214e40d342d990560b6c53189eb13b615c435086970d3a135447684c5002a0b6415f8aa713d60b6c4ed85710d42135434b88ed0d3a131400a82d9057e2adc1728ab1064227044a3c06515410b964f582db057e2adc2b8869d098a0c844a388910a720b9255bc4350862108438e8981157d0b9615f82db05ca2ac64448afd046e256450fc8cd0bad08de11b843d0ee5222639a88cd0e390b962b883210d2e23b435084d505c60b8454e81a792a222240d342d98642251c16d82a50afe1b2c38f8741086a2bf44aa886d0f220b6402f805d03ce235a16cc32105ca0b8c17082df11220a6429c862b143e0b62436c86d0b0d287e06484f102e605e450f49db897a12c438d8755086a0a9c21e88ad13b52a9e39f89590b8d2a963c3830f154325442a34a7d83fe15c2415c2c114f91b062b883ef094a20aa00ac01500321b0411c84bd03892a661f7878c94fb0b7c53e877e950f266c540c3ef0f8129f616d82c513b9223601b894d054e04fc55e80e300ba18c4205888c94eb028c0664a738aa219d42ab857b04f60f8c18b436186c215c242ac6fb0ca21dba349c3ef062d0d861b088548be70acc38045a3852629242d1449387de222c1498651050a06cc415419380c204d40c9887b0be5066629384930aa215140cc8105061d166634984ef09e21662349c6930a8e120c1bf859894df0fec3ff40bb81761f1a533c5110efd018600a8060932b26543a24a638b120c7c2d94a59894a0b844ef8a070d55293620c84f70b05249605b892481b3220433a80d904f5291e29485ff034926de4db8784817702ec39b4a2b82b628aa135c26b03f929164f887389477057c0d24a358662120a288c5110ebd032625480c89467) (ReplayFast.packedGroup 6 0xf5203ec09900fa118a058c3130df902be0d186fa80f30b0437b406f93561c02030c61d0b0d011e0d9828c808b0ff400040438f6e15f44b8402f8662237c3f5401b89c205b423e401595fa10f4456837a8003157400d80010c7222a42b8810707be129447182ad1485000600d800109260ab40ff40018a7a298c03c89eb08ca018400d880d086a192c34a869d115613141cb87ad119a00040228047045e0bac545852b026a1edc3e285910a8617c445d817e800327ac29e807900360054531846500c200bc325869500de0974440860501b2203405887ad086a233430b819111560e5c323869711da0ab43e387c5008608f4000810d015e15443e0851f0a7e2aac554404393d614f403c801b002a298c23280610c961a5444088ab0c8e203421a804281b322ac29386e10cea15441f1844701b21f02037c53d00f2006c531802f13d61194030880d002a192c34a88ab072e220432384350efe21141a782eb05da01bc0004015802a006c09540b1805e006c24c406f847a010e0978322803700bc030853d14c627ac081801b00de18e4454896b0ae20f7c0a3843507f6127425288e3057e010a037c01b13d614f4531802f0162051c21a8101093a129425884bb00de010e2f181290eea1dcc3b48237087a00dc4a4804311a101be21a814703e20afc3a087930f221e14436843d006e252446b8043831206b4021806f0399040629e8a63016227ac21a810300f201840178465063e192c34a8697110222ac4768647072e0414080823d045e042430286170322178c0ad8025119a175c000810d015e15442ed851f0a4e14fc2418a1306722aac2e2415b8322192c34a88810c0a1a5c47688ab02b6043405785510ede147c293853f0eea2aac238888f09062b820adc64b0d2a220430288ab072e191c00041018a7a01e44f5846500c2040c058864b0d2a22ac34e84c511020c8c080815b008a14ac09a85430a8a17d41c0854d07f60a820adc53d00f227ac232806114c6192c34a88ab020622043238435025f25440ad41058c961a5444086470d3a13144558235064625440ad852b0a8502c60308977020627ac29e8a6300f20184017896b0d2a220438d80490e3e185c302871d08ca02c4115823d045e04144448735086210840c6897b157d04160c8896b0d2e23b434a88ab0e361af43958001021a02bc2a887310a3e149c29f873709062aac19c8728800322ac00040b1820627ac29e8a6300f201844b5869511021a7426288ab11061c9c395846506460404082873708e21cd445d819308ca25ac34e84c50d2a220c45581050e6e1af40ad84e3025d012615f871e8037040c0b28639115215c41ef890c800301242ee82990c0619942f3801b034a00041f780b082cb14f453180610dee05941364193808a14ac09a85910a8617c40bfc57b144d059629e8a6300c21bdc4f584350d72040c03c8465046a0c8c2c384e3121e192c34a869d098a150c455852b02b7192c34a869d11021314080830f0a8d040e00a80610e42195c3be402f80c227ac232853d00f2298c18f8239020600bc25e864b0d2a1a8434e8881115603b443a84c50c8e0c8c080830f0a8e0c6c09fc80f0e3d04be2c38431084211dc55f412b8f360ab43be4103847201844f584650a7a01e4531802f097a192c34a86a10d3a220445580ed10ea1314323832302020c3c2a384e3020504a60128a1e82131c7c27e875e8207161c21a843108422afc1ae81eb0bb1040608081030aae09ea017c53d14c6018400a807913d61c843668107086a12f434a86a10d2e22ac43a889d09aa23b43be82bf005e1f4a030c45300c218e445485670ae1041e00a853d06c103b645588810a56065c4e340eb91562204084810712c609ea030c2c100c21ad445484930ae1018600a853d00f20184191812f01d501864f5853d14c60b1411582390252018407380ec82531d04190875e81db08e424983ef0c961a5c4768695110208bc171877d0e821e0c4cf80ed12c6154413c851f0a4e06441fd879315561e12076c39708a2043413d82770aae099c2c886ab0a46291a075c01513d6119429e8079064603ac076812b0926192c1f781290d2e1a74295865f098a04fa094c64b07de1a5c34e865f098a04fc29388e30c961a5c476869511020fbc1cb82e30efa191c3c185d50bba28543328128827f0e5c2a885910a8615142aa85790af60e041e783170662082a094c65f062e0dac1dd857b079e0cf4532846280c308bc11e89eb0efa124c3c1839708ca192c34a8697110223b432385dd0cca006c3c984710f2201842a88a150a7e0bca030c44708ca192c34a83971102191c2ee866500361e4c030844f0f1a0e4c1fd878480c30e5c2ee86650d25006e440852714e61aaa00ac53d00f20f7400d80150c6e18e445588a900c20ab453e406194fa0fbc2be88fb07f6164c223855a802b006c03082ad07ba00545408293016e23d436e406180360f7400a8293069a27ac232853d00f2298c3bf871f0afa10d424985710d2a1a5c45588ed05d6164c2c88b130a4606cc030823d0a7e264423887910f061b243c682f313e50186191857d0d9215c434a869d115613141758103061e2a8200dc3dd002a0d3429e8a6313d6006c31c88a90c9612942588165057e04fa00dc9eb0a7a298c03c83dd069a005414981bd063e018415f816502b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2238c0050ab1116e00285528843001443f405d800a017210fc79d0e4207a43d74007800a001a00dc48f003502ee247821e807300e405d41cf839e02ea023c04701750fae4b780ba874725e405d438d934e02ea093c12701750d9e24784a2848f091c05d4365929e02ea1a8c48f16250cf64b480ba86332aac05d42f38bf602ea0ddc909017506c60d880ba835b06b405d41b386a202ea0c5c533017503de23c80ba81eb06cc05d40cd899202ea050c4c70175027e24781ba811f126c05d405b891e214202ac4770175014e24784d28097123c2684023891e03d2010c389071a0f4200fc62b05a500760478a78800b008c002801f0632008c002801f00b6062c365842100420f040c586f3003a001400f8153019a205416785d88043062c37980210ac60154029804b00460074002801f0bbe0fbc1fb83fd06ce1b8c37386bb0ae20f9c34a86a1088e116c455889d0dea274427d82e113c21b5c07b8153052a033436586c3010a028448389b902ee16bc37588d10dde11c4187809e8317008c002801f05e6177c1f783f70dc61b9c1f3845b0dea062c2d686d685e7008c00f82f30db20fcc49a42f386ca1e8c37582f3074612e436142f385e60d94216869711da161c216833c86cb008c002801f063317b41f8893485e700842b1805500a6012c011801d000a007c2b8849d06ce231418c85ed07e20ffc37186d912120d941a282f28633012c02a80530042158c2b88367118a0c641d186d9095612dc37684710dd50e8e24e8023003a0d941a28a110dd612c43774367893a008c00e801f07de0fdc1fd86e30dce1b641b38909075e02ec25286ee863300842b1857109260e8c4fb40218a8a008202dc3eb0cc5008602d829d0d9e01540298021003e14242c483188a1300142e486cf0046152c37385390bbe0ff435d83ef0a121b8a29cc0050b9214e42a586e700460e8c4fd86d907e61b8a2a5c6cf0046152c4d083f10dc5152e23280050cb514e629c86d70a8b2bdc367800515ca0a44331431986320a3229cc6f30566016a284c45b113d016e367805500a6012c011801f13c20fac00285090de6016c331450f894207cc242405b803e008440286f5000a0a3417b88c30aba007402d818b0d960b042ec81471251142600f8021051a0bdc2bf842089271b0c2ae8023003a15c451e849d13ee2324377418b800a177c02285a90ddd058625c850e81771e4c05d8161106a062c2d687dc8317124c0c587750a121e4a288c69711da2b0a249c4930f8d142604f861289270ab43c9440585220cbc11585d10166032c4da828285cf16f44a6813c82c31e4c05d816105ce10dc20242e782c21e4c17380e705960adc3ba87c709260dec2128404892707941bc835c85cf058439b84290925058617383f702c113f634b88ed0741135e0a28295145d0dbe54b898683a700dc14a81d285cf10143c982e70f8e1004389809b09f90b9e173836f0eea1e4c04d82cb0e6d11f617b82a486df027c39b836f0f26135c23e884686df1e4c1b787dd0b5602ea27ec2b70e6d135e167879286df119418f879301720dbc16082bf0e6e1dd428688a1103e27ac26b40ed85de03b227dc57d1165137e2788a3d0d2e23b445a44d78b3a212225ac26d0d2d107620e8b20893300dc511449386f611ec50940bb908e0b3416782b901750ce619c80fc88fb161c1ff87fb08fa214c428447d89c602e42b8869711da214c1e88a971079118e04d80fe88ab152c3c041cf806e13240e74451881626b2227c0b9134510c650e87808183030453644218dae1b2c16186f287c70f7444b87bc87bb1e5c15e871e8793064430043bb817215843c6437d86fa1d92133c34304cd0e8e216846507a2214c19b894b0b3e1bd40038843096210b42c384e313fa15c423c8998872f15c434b88ed15a500b6016823b03890e4e2be8a54870305dc0e0437d8a0a25f21b5c68d0e490d862ba84eb0b050d363208658867b138c566406f8df601bc37b43398bfa077c585432389622c42190c1eb05490c6e4d28312862f14fc4c4431381722382118c66f04610c3e4418964861706ac3dd430985ba295a179ca130942175a173c4010e250436173810d0c090bb60be81c685cb09541f442d9952e0f5a00ac30d00290abe0c18ab485330b0439e82bf04f31dec156887684ef2204438426d91da1a920cbc4c1032d099e26c837a846f1d7c38f857704cd0886186828482e308dc2cd859f02e1087e26f8221043d09ae53b877884cf265c3bf4255881622e2124c9410e3908f612a8967117108de26f825a845f12d41d041db83b61152105c355034b11ec4684165834a0594397831f04161db43c5891b1021082e0d281ff857e1e2a0b2c1a502c907564bf87c4839b1e4c1a8878c832f1cec0cb87790a1216620cbc1f11011064e0c98196836f1ca448e87b8834b04d40ad85a9008a068e3ca8199855a0b0415f89c90f91065e15682c30f95064e15f82c3031306dc39d417f857a1dfa057c717015e17ca0b2c2c10f15056e2ae8589063e016c4f5870a826b0c7c09a40af8e2e0b1c16480ae826b16644048375058628ca097c27904f606840cf83c8820f127c083412b88762b1a094c77705822912084c6db07a1041e2938a16820b11c40ea40d98ad20362081c2650add0136293804c8203064456a40d9915622044f34099813a) (q (ReplayFast.packedGroup 6 0xb20bbc4cf02ed0a3614a828c84af053c12b43938ad20e4a234c56909f51196213840c87c70a741f1445787021a4203cc5ab00f110d623285b0885f11942da415788ca055a216c4650b6d0896232822484131194104400388de000a0a8c151000505560aa800282830504001442b88ae000a20fc41f0005054e0a98002875f0ebc00143ad88d6000a1ccc46900050e56215800287230eb4001438d885e000a0a3c1470005052e0a58002871310d400143878b5e000a1c0c42d00050dfe2d4800286db167c00143598b4e000a0a6c14d00050d362d6800280f316742d48078868f116c15243398172108440584a10672220c246417784b205da19cc39507321242196c8a1048a11b20adc47b000d01e61968003080202e41c8807901720e4438c815b06721c5c21d82bf11f21bea19cc2c3065b02e41c88003049b1004381400380061e3a0d8c55f0b9612bc1ac86a8813b039c04e40038362000c15c87c3059e25d2120c24d0482017218ac03106290c9e2678ac485430dfc17f834d05410bce05d859a851b053c51041b183621e3a121c14f05e506c600182cd0ee105de14a89ca81e7090c24781f901b60ce206bcaad074501b625083a280071e3c41c8003098e035c03684250b0e1f644a1853d06f20dc4527851a80db035c3b884c7000620e40bb80f30f521f644a1806d1006294c0c084b103622b2430d4267830212c44ce406d84ce080403642678caa18d40fbc1b3151d03ce3b887d901e61d4c0fb8654843711cc12d41f7851e086c399860703ed086e07382b70f860bdc4c289e901c503ce3ec80f312850426401810881e712f43ec821b0e1e02e42b884030d421fdc26a82b503e61f0c0c88985051a02f433e80f304ce228210dc2f703ef0ad43e141779072000c06b817683db0e241e841b1830212c4278848711da1a5c32588bc82ef1dc4165891681af131c41c800303621f642d581f70ea605dc40180d70b5620dc46688330962161c28b84e303ee1d4c12580b90ae21a5c47683d1131a074c1a341b1800620e4263817710061f642d581f70ea620dc4668833117a086c39981b10f520a3c189869511060adc3e182f702030e34080828483631c3c04687d90b5620dc40181f101721b943f4880704ba07b425288c70a4e186c34a869d1102131446685871066138c0c1820d0a86150403481b0841b0bbc295820d0c01086e41c8003098e1f642d58837043605dc40181f70ea6092c4d4837b0d1e228441984e309620c4c34b822791da2b3210dc0031072131c3ec85ab03ee035c3a941778fb216ac0fb8753049605dc28288a10e660adc3e141f7906e07dc10d8473106e07dc2d0883b147a1a8444e821b11421ccc419817d056e1f0c0f2822708fa241c3d44227906e07dc2d0883b147a086c4508733011a1c3c419869511060b9c3d4854900a9086e401858683ef12f405c84e30a2620cc0be84b50ae105de4bd80d7830e17b2026c03101a5000e40d8839098e1f6445e8943009a12f451e86950d42086444e84d502ee097c2be82b50ee2000c3d481f704e2021404880950e1e1ccc4b0800505b60c9c23b89cf0076161406b80f883ef05f4529410d8a4e2972001ca3d0d42227415a8695115602e4175857d0432220437287e90c4621141c982e909f60654291810d000626e44f2400384be025c04a808b0006089c14f41779072131c45e804d0fb2250c51e869711da1a5425e881b0f861e24387817703ee086c1e586c10f520c3c52e8489106507de51e86a109aa227425e89070f520a4417b82e70ee2239c0f941778e1e28f434a817d02ee20cc3b882e70f520c3c52e41f384660e02026c81b0ea6013450541b1825e0bc430a40cb83ee07cc2a1404d9072131c3ec8943117a206c05c82950362149c1b686950d422204455889d009a1ea41c987c30996032c1968493043612641c340cb8fb20a54065803108b60cbc1528145027a1ccc0ef84b6899702e4293836d0d2a22ac3d483930f8609744408191013e19ca065c7d9052a07240b78907010a02543998961065e032c16d80a30c09013626387d9107222f44a181b106da1a5c476869511560a5440d84cb104e0ee402687f7006e134426981d1099a20cc576844f0ee20b9c3e144d3852a0c9c145849289a302e434a88830a4e129444944cb852a1b043e189250dc10a2629380b90726073e50388c68363132c3ec80b90ae21a5434b888111da297441981cf032203d40d887a9027a180416d867f15861dc20e7c4cb0fb20a5440d82890f5213440e7838689a302e42b886a1113a1a5444087d9052a05bc4838085012a1ccc4b08a37069e18143e182db065e0a9c06d849285130a5414480b70435132e25889e48993006c31044c793620b04399893d0d0112de1658770864b237415c83250f91018e0cd825d017209f4514810b131219dc10780630a39095e12b89f489570784012835c864b0b3c1668739004a1dda01ac7c9006a1f7a0b5c4010e2900d625584e311ba11fc0b3816b02da03dc152850108b60c9c19285f70396072401a804a8957294441f440592b2001a002c00508090b9e00282e68673001419c44a3800a132a24dc0050a9d0e8e00283a2827b001409e4247800a091a249c0050c4d0bce00282f2891f00142e84243800a090a23cc0050b7900f6002803c88ef00142dd4075800a) (ReplayFast.packedGroup 6 0x1ea095c54303fe150204cc269124d00ae04c802b07fa0fdc2b340998ebe1db404c812b034a1da401582f70ec60aec107c3ff069906963bd802b05ee1d8c2be825f05b602e40d2873f041e073c51e86a10576227452e8679056e09c438e80851231083e3bb8079057506963bd802b05ee1d8c2be82db0172034c0e781a50eed034e07a80cd01a504ae0958777041e01e43bc420f825600ac15c87630eee0e1c1f8876f0d8205c20d2c02b02ce05c41c3412b81321dec01580b9034a1a5434b869d115623b4262812b0ef211d43b984b109da0ae43b1820f07da1cfc33c86a4841f15cc015831f04e61b1429c8527119e043c0bd85430a82083c0ffc0690a1106960158a3d118e1cfc07a84e6825711d43b680990ef61dcc258864b0d2e23b40d28679025612c4325869711da1c7415b876310320a9421b842509c20d520d2c02b051e1dcc258864b0d2a220c080409984420694015829b0ec616843bc809906aa18b43634099813211cc3bb873f0b9a0bb434b41a5805607fc0d2816702e10696015876d05361d8c2d08779013202e43bb81a50ae21a5c1b98303059e1c7421c862104b60a14179856f05db1cfc3b9867904db13b4136429b80560ae42d08778844300ac181828f15b507fe1ac802a834b00ac25e84a507da1cfa0b8c4010df502662d2802b938a02643af8765017212e42b886a109aa05c44dd8a9d03220ab43b1880900561bec34b88ed12e606943b681650ef6110c40241a58972228421d84e315660cdc55141718eee05c43af402b8ebe00ac3bb817180f20e7a015c76507fa1db404c81bd0ebe02fc14d80b9097215c435082ad0ec6135434e817d1376100c40482ed153a00a4160802b03221c7411088a10ad6138c0ff409982e2274c3b686fb0aea1d9420083f50ede0ce40d2842b081a026219cc401071a25ca0d2c1a502e2274c3b686fb08061da420083550db612320b8c5770ed21cfc09083db052615d43af8765073e25cc4aa83390c420c34110835d02e10ce63b28973073e02fc3bd816501360ce451745778e7e0fcc09045758f5a1d922b7c40310a61da22b5c53d0859159e1f783fb0df61dbc0198768824706cc0dd812307c912a625488e88247048c104455b8336154a0dfc1bf0a85134e21283d0862b026c185c71d059e1d7a179c2910df61c5c16686fc822b0cbc21a814081a70a3c180847709262752018c0310f160fbc090403185e60a4c08a88d7006202cc185809b12e500c61798151052600c42b580d2822b0454179c121006e0fcc3c2411582a20a4c08a80d5028e235c185897282a30fc4090c1211342048414980b70b7d04961798121016e0a4c4c881af01ea00c42b5805d14020494011889e806300c40a880d285e71944090c5db0ab6059c3eb82930356088409086090f81095618682a5054e095417941218ab60a4c18a812109a5156e3c6855b0e6220c40b387d7017e059404d82bf05860ab43b7882f0f8210ec4e784708ab71e340b382c10fad134e18585da82cf001c0b384d285170c04145455982a60352269c9030526134c0e4803108ee168a236c031146111563fe87f915aa2002220c3810b0d108e1c68a6a820b26bc08288c086bb0c3457e4129855a04a43e440118dfa0ae438b400180020fd437b40018e3e0fc4008871b00021cec1ce896b0d2a225c4408153052a0b3438e824b0cfe0b6c22d8601088200c4211428d851a116a000c00104fb01e439c400192d61a5c47683f10b1200043978457069a1c9415f871d06ba161c39a84e307a212c454b4001817e0fc4000834d0e4901f634a8883112900464b586951106220434b825d0ac60044256819b04fa263a008c3f114ba00441f7872e802325ac350889d0e6a26e4042845502a612e40de860b0d2e23b426a86951102097405f86bd0e4e158c1e0854f032a0d3439d857308da004403e446d96220e1c39c4455817e1c941ce846d02c903ce39c877701e61f2212cc29504b10f8622a872484b30964197427d84fa0f842c5435d80f20d722aac29d10550fb614780f515e10dde2bf82b9059e0fb41bb87cc8883158c14a80310ae21a543508881113a181430080a30322186422081c885f70a9415582fb0c61154e05c89be8a9f097433b8a3f04f9153603c87988a970fdc1bf451980f210b2265c57f059e213a1aec8cd085a0e021adc4010e3108c60f5835c83ff131433884870542151a0e3c44d08921a9c27784ca804f08ec01381c6825f017c097400d8962192c11886a10d2e1a2426a88ed09e205e411981c7090e151c557800d06b60a820aac37106f214620a0c14102aa01720f7c1ef03fe1db20f7c91b063e07ba2a2c4f90a0114e62b981cf839e1aaa019c0b70522054c069803308ee266a299c40b04110d7e20f8852814306cc1f280a106bd14ae1c683d4867301e4216814680c70ce403145298672240228ec33910dd04be19c812e83f70ce40fd45098672185227dc3391511134619c8a3889970ce435844c7867226ca25fc339115d12de19c85c2896b0ce429444af86721772251c3390ba9126619c864e88670ce421943cd86720f321d7c045114a1e521afc3af085606cc02a835e891b0e541e8446f940e192a19cc3a306721e1a236c38107a904be2b6812e88d70c7c251423d861a08f2076c56901d903ae2b480ea88c70514231402d897e))) (q (ReplayFast.packedGroup 6 0x3a0acc53d0b120c7c216869908421c44252816502b208d4007816d0365056622084e3094a05620d9c38108822a4c271850503430dec241833709a50616018877c82f70b3c39a82cd001e0ae40ea41098936003a06bc56d0bdd02861638780807310041fa83fd08061e343c5878500720e04429879101420db43cc837f0f2a192c34a888301ae0d2c50781cc81af0f94215815b021100e620083750f0200e41ac879880731e5c2b983750f020ff43c583f50f1a100c3c2840100721dfc1ee838d070e214c3ca879109da01c4293887d096219ac342818480730ff43c584030f0a100401c879106be214c1ca844480731e5c2b983750f020ff43c583f50f1a100c3c28401017e02841c3879509da00e4168871f01ae05ec12381f682f70ff4200800d0e81035e0a6838d0aba149c06b858f0d56111c16d846500060e44435832111ad035e35986b711da13140d0854280731e5c3ca84ed08020fd43c683fd0f16100c3c280a106ea003c06b80390a4e05ec35986b711da13140c2c3830906150c2a0801300d20a820bdc7950a4e003c3c0824b037a1e5c27685730aba16242c786ab021e0b6c0bd828f15de04520bdc5890d921df458382ef05361a7206bc79709da10041fa878d07fa1e2c201878501420a742b9855d06ea1b243a080d70d2a1a7444188ab098a05ec0d983e5088e164c16d840482f7149c2a4817a8143128405084b10f29057e129800e82bb05740c2407f87c601fc2d0873c80ff0d340f5872105d200042be82650ac606f4200871f051225ac34a8881043222ac1a7860108d224bc1758393056a1124291807f053e057c46a8a3a83d7059c0d486f683870ffc39441a988020d32089c2b712ad0246048826f104a228c21d884312a22b5a071c28f05ee11f4142811301c6086a089c47d00360fb2071c8cd04960a3c17b89850c0e2894197811301c506962248a82834307d428741718eb61be438d893b0e9d04b62ce8718821b0854108408f87122332015c10d0056003c09687d1069a10843fc87850b4220042d587fd02e213c42ae843b11c21a5c4768a9b011d05c604d84010e0d05b647680cc825b05b43c0807911ee0434096817082db04b408685ab02da05c2047c4b1011d05c653d88a082db10ec429412d8d0604363ea810d0b562082086c02b001e1f54086881d0f161684412855d11c2044634b88ed04cd04363ea810d14ba168441284a50aba0d3436f87e7077e1a5434e88ab098a0fc408887a5052e068433a811f8a4e0a8c3248531023e254c2a18069074a12bc17884fa823f13a427a844b15061262088c34d02ce171a086c7d50b42209408685a1104a1d3c51e869d098a12f4119854309c6161c214843d10b100ae015820f0fa9033634b864a80570ffc015408f8302121a015c43b001e0d34450836d0fc60dfc3ef855d097600ac45687db0ae21a5c476878109c623f2015c8a1087607b41bf88a10842146a007c00f0ed200ac1fd876c8057096c007c08f0eda003c3bc802b0ede0fd437d81a50615023e0158a1a801f00ac3b7800f0eca0fc41a6407b850209a2015c00f0eca00ac3bd85a10ef201ec38e82bd0ec627e40b6800680f704b4007876500561dec2d0877907ee1db43af82b90ec60bf457e868306aa0a940f588d0805704b4007876500561ddc2d5875f0ef20fdc3b682cf0e3a06940b8402b8ebe070c39f84bd00561d84066812d147a1a5434b88ed061e06cc52e87730cf2232c1f2802b0ec228f4350889d137206cc26a869501da22ac25e853d0b12003c3b285630ece1b14223811f08d21d8c03d8191011e13740d482f9054d01ee4408a9d00f6002411d8110838714842c4802b0ec212940e181d90d2a2c1a0ecc4a503b1070e09681bd07b60d5c007802b0ec21d9c36282f105de271425285270b122c1c34a869d110622ac262820b141d03362c4812d07b60d5c007802b0ec21d9c362849d038606f426680cd0ee6149c58386950d3a220c45584c5076a076450782f104170a8c095853109ca13bc294844b0af6233a0ecc8ab1102149c2b181cf0aae19d413d81d90aa1070e2c4812d0a7a10d42bf83db06ae003c01587610e7e070c105822285ab11a41a7844701460d92111c49d0b1200ac3b08b070d2a22040d9875f04461812105c62306920b5431485310546082a0e1c73f0b1204b4015876105b60ba43b182df054e047c0e183e70696082a0e1c02b0ec2028c0e1875e85bf04b40d982a7023e0f9214dc4c5025504b60078765070e1ddc1ac877b00561d842b185210a4e1294096834b0922220c134c6950c95082e2b18a3d0d2a220c254412d8a420f940078765070e1ddc25283590ef60d343bc8573088e11bc46740a7825a0bc405341db950a048a007c00f10110446440825d0aa6180408584a3086618340fe82af03b5003e0078111008a082a088c777001e0f041fe81650b3a1dea007c00f0eee01e43af40a7814e03ac2268110801f11d429e876d04d20a6c28d800f0ed21d7c16086830e390aee200836c85371364134c8a105be1c7212dc00f0ed108861fe816484171dec0ffc3f706d9069604d81a507a9070e0cd8aad110a154a0d2c4270872082a08fc11f0a65003e00784030df60ffc0d2877912760d344b98764834b100c37d831507a9003e1ff8381071a0c2c3bc40098012003c0e1407b84d2) (q (ReplayFast.packedGroup 6 0x30a02cc72512d61a5c47686a1113a108439a83a30942002c3978085055a1c8c1cd873b00f207042648721120e05bc30580c300b22b3a0e0c00b0e5e1a5c47684210e6a0e8c250842d001d042e03c839c8177076c45b407d88ae0f52022c15304a100b6124839c80170e8c0058725005a1cec38f80790e7201140ff873c805b002c39282c30e3d002e38f82150e760b3400582150e76082c016832080170cb4391800b07fa1bdc128802d87ee054a005c2150e76002c38d872102b21ce412486f707f20e1a005c32d0e461c6c256896b0d3a131434b88ed0cbe1a8426a86951102085439d831f0d7a1cf405d872100fa066c2ad8a2903aa042c26882f50c5e190429a8321017e09245068739079a264c01681c50382002c557826f0b0213cc18e83ce817711f44c2823d0b4a02ea196c21505721cea190c3fd0ded0c5e03e831707050be643088ed110e09c4559868b0b0509261678897059a0924167831f0a7a225c16682f904a2087c4b5869505b60bf41bb857300020a0439842f9912e0b3409e82f903e9090e1218250862b0ddc3cc430f8f320ddc03c884e86170c7c12e821e86130b3c38b42fb868212620f8c0350eb106ce1768006801f06cc007402b83e200aa047c08f001d0246048800e85e72a4c00742ed8956003a175c32d001d0906120800e85cf228c00742df85ce003a002c005001d0186030800e85bb0e14007406b80d6003a122c245001d030e061800e854b1eec007429f83e20e7a012c025001d0a6e4ac800e852f17e400742658cfe003a12dc48f001d094e2e0800e84a311e4007403d807a003a127c9d7001d092e4c0800e848f273c007423f92be003a119c471001d00ee01d800e83f307e400741e583ca003a118c505001d07860f0800e8447092c0074207840e003a102c205001d00fe01f800e843b145c00742038406003a10dc4ff001d0866286800e830f061c0074213849e003a06ac251001d00d63ca82131096066401a8219104100d606a829d006a077c2c342198332084c42587df042b0fdc1a6412f85b604bc22d40d58f2a1f2406a82b70e71084e3ca84c301ab07a43ca8213109603541a64213859a003c4f88a4081ab05ac06a829503d31e540cc87de81ab035404d882107ee07a2108c49311c907a63ca81e9064a212a0f4c79503320d343ef40d58f2a06643ef814503d20352105c46b001d07a601b87fd07fe0fec295882083bf10ec2128437000e08c41bd41d383be003a0e3c1e7068d027e05c84a10ae21a5c476869511060b2c00785ab013e128405c816f0c362bcc2e5409f8b420a54090847f0396064404f84550406074c2718585038d072e0e481cb006e012a0f1c2b70da5075610982150c01002612e80b90d2a22044c586a109aa22740cd8009137106361ff87a107ee1e9420086ff03c61d0c0ea87b1059a0b3c390818d0f3a0ab442e41d583c61d0c1d183f70f4a0ffc3d084010dfe24ec39081d5161a0adc3cd82cb001e10fc06141d58172214c1e887ab066e07520f1c3a307ee1e941ff87a103d2078c1e841e988021bfc1fb87a503d21ec449d8721056e0b2c2f082c10f36003c3ce81e105f507a61d18aad14321a5c476857f13260b3c3d7872103d2129a0f1c0b9066e0d143d5817d0b95071e4c683d0834f1e740908746831b026c26b41598a4e01f2096c5791495018e256856300c615c206bc0390df9018e031812d02b212b41f885a1031a066c34a826501ad06363c682b9105d05660c6815900c61a54440830907c21c941fb893b0fa9063609682b7031a168434a888106121e020c6c2bd0f2d04b60cd869511022114096873d056e066c44088450f3104b60cd869511022114096884f02b2018c1fb87f082b3018c34a84ad0336099406b8856823f100438b4063823e099434a8881131e066c422815900c60d3442741598d2a2204184819b108a047c45e83590fc1047e34a888103360c2408f82b906b21e02096c6951102066c08fc84505721e62031c2dd128900260be800900c5040640e884112761cd203ec4ad0ac601f42b840c98a4e15a434a869d110622ac2628a0f076a0694151811f0c9214c42ca85290a82150c1d4823e802b07ac2e380150e22142c09640158192161c00a8703038e138c0ac40c9831a003c08086f9002a04b4381842503d6168438c85ab0e2a03240918856831b005438181a70e2206340e3c5ab0e29069e3f288cc831b005438186fd02b2138c0c6870105ee08720c6c2b711421bda0acc15902020ec437e85710d2e23b423f86f9145a1a92096c70707fe07aa080c0150e06038c38083c10dfa0404388812d00560adc37b412d831a144c12588cd0406200c0f185e48203040403c87148203005438180e30e02168438c857d03d606f40ac86b90e0a238425886950d3a220c45584c5125e0bac15a810105b611dc2c9859100be148c28481c682030a3c0804015892a1c040968715002a1c4425886fd02b2238434b88ed1586003c0578719061a0cea00ac4950e0202bc38c81a70dee0eac00a412d815e04b20fac405001d07b61df83a283d70db41a6871902b702bc38141598abe1a62057c0af02ca056419b83d1100611ec2f2415982ca02bc0ad80af0d3205942ae815907fe0f4438383450e220756250839682b302bc0ac837f0e29056e0ad880282b3056405741cd919a) (ReplayFast.packedGroup 6 0x415682bf063e05440b18183000e059404d8519021a228410e83528307053415682c10002054415f816310b602e42ce81cd0f921f1425885710d2e23b41b6814b0136228412284e306de0d4a0b1c2311142002c0a5837f075e05661b6800682a30b0400082bf0211053616081928033024c044851c802f005c00c85530d99051e0a3800682970fdc005414783a624aa09fc3ff06fd04be4968000824b12c42888312815f1004057400b8f1607bc005405b80b60e8a091c1590745045e1c683d881ff03fc00040f3859e0ae40794115884e0002088c1170f09008e20081b50246045420f837b00aa100409180bf0c7a008c08841238b8a22c408a865d0369045609181150fa1048e05f81a90ffe035c08bc2cf05720b340db4115880206d41ca81150ffe00842c34115817e0b0c06b40d98d2a0ba406c411187320f92086c41f07a9042e4db8790818b1e540cc879510960314410410581421e5a081c0b91379038e443847f0c3e160c20781f10962089a05dc33702de0c8a053c1470001027e086810f0255024609d81090739023e535800080ff0cdc207841707a601ee04d800080170b04000400780fe002c45e809f000d002e1ad800b104a0fdc3cc808f062a213c03d88bc811f0c544278799057e002c41283f71179002e18a884f0f320f040158799001601ee16080a680171e64047875d0842210c18a884f00f2213445e84b90f3205f403d8273160e1a5c47686a109aa0c5c1ff880100161932015c2bf0055023e3cc80910f320a6404788bc813f1e6415687cd05820afc012c0250001023e0ee86af0782023c427879901760c7c04f802b859600ac000409f811e213c05d829508fe027c000843b0136051416e816308c603ec517811d0716261c072409f8b9e1e64047884f0176088c03d835708120fc404f40bb8a321e62047c799099600041fb8825013624543f18295028a28bc2e7407b811e01ec3ae87b302a20d6a047c0bb0e32023c03f80e307fa20941c0885281c7200405d84030e3102ee3d9807b0eba023c09280e3104a041405d40e38f6601ec3ae83ef0249023e3cc807b0eba1ecc081871902ce1f8c47f80e3011d040e081884281c701fc03d875d0f661e6415a87cd01c60afc3f141038f3201ec18781f106261a5c47684b100fe1ecc1a687e3055a0ff41608ac30f9a2094000823305d6052c01d894881870e3400040bb87e62002048c377109d023e03d875d0f66094c2e4407d8a32023a03dc07b00fa02443cc80a784f20002052c423000102463cc82bf00f701f400087b30f3202e43f18315109e153442684bd0ae21a8444e84d500f60a4404882b503e608a43e640918fc605142a6884d097a1e640b187cd04be0244421817d04e202140028477060200ec1e140918372073203dc7b300fa000418a884f0f3202e42a6884d097a15c4350889d09aa1a5c476807b0a9a213425e87e3078210ec01580a50e321e640b187cd04be153442682e7108605f41388091074502960a2809b048e11dc002407f862a213a03ec7b30f320b0415b82cb0fc61f3417b88d280f72814412405f829a000202cc1090001012638b882f02061f2a016c2950e81000638f84210e6a00b439c896b0d2e23b4133805f0e7600041a68048800300044b6400b87d6048c2038ac68003108402c860b12d61a8444e804900021c8416f872304be09c4042800b084201643058735005a1ce4258810b12d5002e00583d70e5d017e21080590c161c6c39a802d0e7225ac1368696800300b439c80590e3625ac34b88ed08421cd430586a109aa0c5c44e89b9010a0974258800b0e5e017c39e80010e6201ec39d80bb00f901ee276857305f1017e02f85a10091017e4b580590e36108439a802d0e721a5c476860b045e1cea02cc02d0e7225ac34a8881009201fc391805f0dee059c390807b0e760b34026826502a604f402c8434809b0b6c22d83290c0a028c026407b8092017c37b81670e4200b439c807f0e4606f4005872f0b420d3439e81df0b0e001c27181c101ed017e01687390092108403f87230e6a12c44b5869711da1a8444e805f003a060c12e84850e4213b4071873a80bf00b439c8049084201fc39187350962029416d82fd05ee017c39e872100021cc403d8573069a1cea052c115022d017e016873902220124210807f0e4606f405c8735096225ac34e84c50d2a22ac44086a1063e1c9c35e82db05fa0bdc22d873d0e42017c00080a7025a24c412e812f0c02181439880a3014a06ec39483a7018613bc25f819d0a390446016873908421cd4088896a822f0124016873900fe04fa08ac02d0e720124210807f0e461cd44b5869711da045c1f6828f01c62bb41428223035e095408a41c1805a1ce42108735096225ac34e84c500920c7c39386bd00022a340644117817e045c390840103821cf400082e50e6107061ac8048818708342848546805b030c2bf8049070e1c7c016896c827f0a9c391410b8d2e23b435f40c3809216ac39d404d852a013202cc1d313f1012639280490e4a1c7c161871f12d61cec085805906da070202cc71f00b21c8439d8421074604fc264851880b31cec13e873b12d614f40e0836d12da0164005872f0746108439a84a10e4a0ab4391896b0a7a07041b681c306ae1a5c47680bf07ae002419b8343150a1c6c4828abf02de)))) (q (q (ReplayFast.packedGroup 6 0x229c14b821b0137026c102416180f6034a099c3f702121f843fa84ed037a1c0c09f88e10d2e23b425880e580f60b62012c177026e1004012408f91da062a012c16101ca0b1403380e502c2009409b814b03b604cc0a58125011e1bf2072c02503d204240b080b103d60394099c16303450396033813702660b0411c81ed08a601f42c3842510d603940f2810312b507b603382c1043a08c4435842503da157c1dd8103067a29a20f6c239026618ec16d81f508a507ae11380b083d30f040e2816183d205ec0f4802500ce04dc3c083f7021207ac3ce816109c6161c1c780e503c505860be80b902c107ae3c083f7021207ac271817d017212e42c38937071e15c4350869709aa23b418b805483d71e040be85010e5907a601281370e060fdc08cc2270211034e0698118804b00940c1c401026d00962188025050d037e3a286a300f6034c47780ae804b10c40cb843103d2019c01280b1026e019c00781830592037c2cc418382f2151431940df80f6060c06980e5054e02f406f886a804b166416484b9020615c434b8a61004a003c46b41c5829604da032c065038907a608481b787ee04de0db813683cf11440f741c7859a035a0dcc3870f2906d60cc819316021e6a0d5c2cd0e8106860f1877e83172a6c243417b85961e020acc3ef034d04fe2b08563034d04de09f813702b2130209fc1370fea04fa0bbc747001e1d0201cc00f0071055e1fe8108829f003c06b414383d61c5a0a0c06709da12e40be831a826f050409b81590f2d050609b800f027f05643f0413782460b1c091800f0afe235c0128598815f051c057805c814f029c0234123820e1e0208cc0ff0137051c057809a820f15fc50e4101851e0bdc0608aef0281019e033884102f61e42003c18b000d03be51081c881cf29641d140d3828604dc06940e58306092a000c0ff0002045407240d9829204e4069c14700b902760a2809d065d0306111828f065d011e061807b008d027604e825a80cf019c11787da80cf1e4406082cb069a10042d5883f069a054438880d30eaa059c3d583f11052019c3e280d903d9019e0a8834d0e22034c3aa81670f560fc441480c10b5620fc37483f7103a07b403e86950d3a13141d18223063e129429381d905b60bc417782650256053c09e84e303a6019a069c0c10f22034c15b87c481a716ac41f815105be048c3d540d185b61b8406940c1869a10041a6857f0e220fdc08040bd83aa00fc07f40af836a027606d82a6813700ec02e40678082081202bc82300f61e5c02b82cb0445015e197806700ae17ac0a781c70279015e1978057013a052202bc32f00ae017404e813880af013c02b80e701de17ac0f382a880cf0cbc0a083ad15de0304538820902a60cba030c0b90ae21a5c47686a1113a1a544408167052a1ec4483808500c21ffc0338145013609941978259056a124c42581cd0f96036c25980fb0186208a04dc0b90ae21a5444086a1113a059c3d88907010a097414a82db146e09ea033c0b90ae21a8444e81670f62241c34b88ed012a208c042863e80c3059c3d88907010a0a5401b855901a2028c2a9819102ee0732018c38b07ad00360cb800d001e00c409f87848063002c01881db063e003c0e780d700f6029c023c1ff013500c618f800b058a073c1c0807d14d1006e1c08060801b006c00780af063e0dfc0f4800b070215743c884b10ae21a5c476800d0b0e088403e84e3034100362ae84b10ae21a74262869711da0d5c1e08235001a13c408381ab0a8e1d0428f80310c76019c241848500260a82018c2db05c21df401880f5008e0a9c18c80bc815f08bc18f837f03d2157425885710d2a22ac007877f11f601c2030c07b150a018200dc0af045208bc007881707b60e8c08c8121016e0fa400d89cd055604740ab41198016003c3be82e1063e04641db8695058a07640f48219042a161a08cc1db00f606e408c8586845f003c3c84229801608a415882268453003c3bf422783b6023a08cc119039d08861188440842b10940d9420d83b6161c10c81ce84130fd438b41ff871603fa0aac15505d907e61c387e083e7100c3ff41c9835e06a402e41ab8962285a059c7df06fe1f8203ac1ab006e0a940e480b3157a01d414141ef807603f20efc0fd03f20aa20dcc11507a9026e03d809a82af102c0dc4021804229a207cc2b70f69039e07381568083039c020400181f2000207ec0fd000103ee07d800083bb0e240004137826e000209cc139000100ee01d800081df03bc0004149829200020a1c143000105160a2800083b710ec000403f807e00020eac4390001037e06f800081bb037400040db81b60002078c0f10001073e2c4842c839b162421a41c38b1210ba0e0c5890b6506e62c48208800f166c00341b786b2001a0dac311000d06be183800683530c14003419d88be001a0c5c18b000d066617e800683270c0c0034183861a001a0b2c5a5000d058e2ce800682a316840034091853e02420a6c565039d04a625c8a7e822f157c2e540eb85e203aa086c2910515008e201802280170884005410980161f5204dc117000101f621b82f2801f0afc160800102120afc0a8814d01360434160800100f204a418f807d055a1f14189869711da12c428c800e82a3053415f82c101360ab415d806e821b002c1fe814b03d5026e05f814d0582) (q (ReplayFast.packedGroup 6 0xfcc43e878c81bf0b2405340d98f020b3c05340b5814207c41bf813506fe10c2050c38703e1023e0f883f70e9e1fcc08482950056057c2678037123d011e0f883f7104616ac0844035835a08fa015c0670056001426f8035038e023c1ff80b506ae028401a82d102a6011a05ac08f006a0fec06c408f806a071c050803501be023c05a81aa811f00d404781aa81bf0b343c240b5806a0b4401cc2950071023e01a80d9014200d408880df02a60fbc14a8a0107460a5400280350ae600ac29e82cd011e1e3445580b504220d4206fc3f701b30b343c540cb82ae056a050c035059a028205cc34d0eb502be29e81cc806b00d40578797000a00341078780806700cc54c40b1869a1e5a01ac0af000a00343cb8035069a1e0201ac02b000a019c26f80b1006a02bc3a0877d02ce035a058c00507e20034015853d00b6019c05786c90f060e8c064864a815f00ac0928066806b0014006802b006a019a047c0670056127c00285270cd61a140658ad88073051401c407f8a3e16341e4831880ef22ac44082d4805700ac1688077059600ae047807f00561e5416383870f01023e015808f01ad02762968458813701b4033408f805601fc050800500ce13e42ae83f70f1601ec04d817909721c244338697081e023a04dc1450e8200b407c4087851a096203fc02b00ef1e540028797001a16ac3c0402b859a00aa029c3fd028500ae002800d0056014c0598055870e0d3442540538746014c02a816b0b56047a029c0670302001408b83370aba1c2415a81bd001a02fc0048055028a087c148807f00a61f2436082f708fa2614416832f01b60fcc10b805d0ffa217c03b836880ff16ac3e586c10a0d01f60c8810c80ab0014006807d0fbd00ae0f88005001a00ac1bf81f8805701541fb802b023d01f603c87e080ab0e8c0f88055070e019c25080bf000a06041fb81710056018202ac005001a1f842a58118800b060c002402581e20aa2002c00500fa009409b8067010e015403f86fd01360af43bf819913b9026e04d8145081e1054058878b007601ec0e480fb065e096c08d80ce813705943ca84b901be158c1dd8103036a266a03fc2cf057201fc38080af01b101fe0be84b9017215c415c869711da0e840b287c90332027202ac00500fa015437e82cf01dd0156033800500fa009402a82bd0342066414d82cf11ad01560338005010e12e409b80250522040c2b8807d00aa026c3ca84ed01be10543c5807f13f9037e2b88697110e13b411b85828163103c20a80ff00f61e2a02ac067000a021c25c80250522040c2b8869711da05f41d08067000a021c25c80250522040c2b886a1113a05f415c814500fa0c7c185821f04e20214004816506561f2401e8821017a01540b0811513b100260be86a109aa1a5444184b903620022043c00501620374002807d004a019c1678741010e0af400240dd859e1bf2058c00500fa009409b81b701ba059405886fd0df2088c43180d98332036419740b1820a0ae40a281330162037a099c74f0f7e06641324105828a1d043c5826500f600e40e480bd044a00ec12b40dd800a01f406e86fd01df0ae403740dd800a01f40128295005a0ae44ca40af81aa02ba058c223028a01ec01c832f017a08940e4803b13e9001603e802500ce02c4002879703c606641354087834206641328147027900160588137000a047a003c0870b71001603e8025020a02c43cb80b900ce051403d80ef0eb612e438486a109aa001c3d881930009001e08280b1004a01f43cb8067026e0cfc03d80ef0eb602e438486a109aa1a5c476817d02ca212c18b86951102051405e813300aa1d3450480ff01f6037401d840b000e0172099c2db035e06a4302885f14e903be0a2829501de0992082c13701620fdc41140a9814602a40dd878c81f30fdc1ff878b00721e12069c74f02ce1e9203ec3a300fa04dc06980d7059a047a069c07d01a6035a03ec07d026e03e40b483ff059a1ffa07cc07d026e034c0b4407d80fa019c07c84f104021d040bc850081f3009404d879502a20b3442540d3826e0fdc015407d80ce04dc0de809b03e20804012807d01620b443cb40b182a2009204dc165004901f614a81bd028a05940f88039040224fa01cc07b145d00d61d182010f01009601c803502f6009201cc035058a009201ac137006a09340a78035826600d401282bf020900d6012829f0f010096012809b0072058c01a403981f2009409b8039029e034c0c2403981f204dc01c809b00ce003c1ef82b10d2e23b4258814b00fa1dfc05884db159d02c61bc81b2807303e401c80f9074602c4033849f013604fc1ef869711da04ea09fc1c501f104ee0ed85870462138c03e806700f61ab207cc09b126e04dc200813707e21c0c09d80250f0206f43eb81a701f2019c01281bd027e238434a88810f0209740de813f11860bb414d819d13c504ee04d8133836e0462072ca9f0d2d026e09b84010266065c0998025026e019c09d806d0135034e1f881210319026e0a580b1006a0b2406984e3001e026a069c00f0dfa003c072409b84260acc3bf80d303aa045443581e50135034e03d80d30efd04ee0998137004a019c058800f096213b40a580e5859206144ef869711da0392099c067026e00940c187e10f020b3c09987810e060fdc084813b11b600d40b081d5022a) (ReplayFast.packedGroup 6 0x2c414a8265003609741a682db04f6028c5008a6e8027019c51a802b000a18a43158537096e232c241852308ba004c0ae40078006001c010878b059e0d34411402187fa008406e80530043019c01484b9006e001c0108022806f001c0588067005212e4002855d0ae21a8444e800702a600ac04a81e31372094400d4029800e00a41c3805a805300a40038021014100a60038067016201b401580070052006c04a8153000a157403385710c361a5415b816f11021b4c05c8035852a088c13282db08b611b4300402982ce02e200dc34d0f61001e00d80050006002c36a87cf0212157403380290e8e1e0404a82cf016612c432586950d421a5c34e88831156227432f88ed098a00d412e8907056e29e402283ef05c61f5c0268041077a01241e78037090203ac003404d800a157429d4049877a0f3c1fd8337024e1f42022c0050006002c0338109003600a43c082cf016612c432586a1113a025401a82b704ba29e4483869d098a1a5c476869511561f8436a87cf0aba103c209841b01d200dc02083bd0106028c05687d712a22c24409404180ce05d400282af03fa14742948523025a22ec2a08069098d00de12e88ab1106019c25880050006002c36a87cf021215742938ad5076a00dc1de8099010615e40558275015a12d43308550806f019c0ba802b000a0abc28e860f0a5215e40eb809c806b0014001800b02b20422014c01b000a000c00586d50f9e042403384b90f020254167817d07f602cc3e88a3d0c361a5435086970f3a220c44e88ed04e209841318a5f10d219241f787d7054602dc50781ba804f0014033851d03fa04b445d823b098d0086002841d00cd006e00280030195001e01580050a4e0ed40954003800e00ac00d8003004215fc02c86868043001c09180028037001c00182c90fe9000e0038005001a1f841c080b30006230c51e86950d3a220c262858701ee138c00e400780360294003401b8042006c011c2cf0371008602a801b80360b3c0bf834d0036000c167853d004e05bc46b802b00460082013c0670972001427e864a80470dc417640218056078401082070046080a00dc02b00360d341ab80050006019c25c855d000e054c1e080b10de21fbc0be81e3147a011434a86a10d2e1ec444084d511da186c04280930112153c0ca88690c86009c17f84ef0909006e00d802902fe02c200dc067005202c427680030972001424b80290006019c25c8005005602c4325869711da235c0f0806707a202ec00d4029800e000c03384b9005605f416781e3008a0d343d8861b010a19a4013c00500ce28f434b88ed0251008e06a8040804300ac0aa4007800e035a00ec067097200142938501037e2b5200dc02b07a200841c58206800f001c00d83870649006e0a08002800f001c02a400f870e212a003c14300ce000c0be84b90056001451e86a10d2e22744768023000e09cc007834d0186006c3e5825f159609c200dc34d0311003e1ab80670006001451e86a1113a2a4434b88ed09aa1a54455817d0972157418f83c1011a0adc1a682710de2155c13086a5091213bc2dc8027005208b429f85910b1e043c0fd400780ce000c0028a3d0d4222740a1802b003a0d343d889b9011a0622001c0050006001c3a385030019001e05a800500060d343ad857300ce14f425880e30199000e05a800f0006001c00d8035000a15cc3c080e7030900d6003801b0afe024200dc005000e00ac00687810fc20e04461801b030e00d43da8037052601d201bc79d05120e8a01ac02b000a161c0f0829b04a60874155811d0482122c127804f0081001e0a98295006e00e429e802b000a019c258804d0ae60b3c46b8035047e064456a86250d6a099416d83508007000c05a8007000a14f42bf81c0800f02d403384b1000a000c015800d0fc20e042c384e306fa192c07284d28007001c039804901ae02d403384ed09620c7c01580050572219c16786d1081e027c001404980e6001c00780b50092019c002855d063e238434a88810dfa1dfc364877d069e027c054407380e602d4003831f0d9203d2039c02b0202012605a8067000e00142ae831f11c21a5444080f8800f02d403380050056088c00780b106261a54455834d000e007408987cb051e034402f832e800f00ac0808006803b001403383130d2a22041a687b10f960ba42be82810091001e0a180b500ce12c4002831f001e0d5c1e0802b069a1bc43d887970c96097434a86a10d3a220c44e84c5003a01cc2938ad5076a067c05382f10256138c27780d902de045c003861a81b30d34111820303c217aa053c3f503b220ba039c34d0d35003e007807301b2029c06f878081b3029c16180d8814f001400687e1070200842c34073816a003c29e8645014e013416780ee809b02c4002806702ce054c015864b0d2a220415b82650da60d3402687b0801f02d40028073001a003c077407380e6008e011814280e702d407880730daa027c3964073800a02d42ae806711c21a54440802b00e6040407cc01701eb0e8c04fc067000a1574470869d098a1a544558883096213b42b9802b0a4e14e404f88ce80e702d4002855d00ce238434a82b90f7203e41d1400380be0a3c06080f508ee079c0018073047e22fa07cc0050ae615fc03383f310fa21ca078c0b501df01c43c28067000a157447086950ae6))) (q (ReplayFast.packedGroup 6 0xc002855d00ce0fc41d184a10ae21a54440801700f207c41ff80c8803f000c0c68003000a15740338001003600ac1d184a10ae21a5444082cf0eb6088c14a82b700c21f2c0b78035039a04f4194832700d6015c01840158f0200142ae8067002a007c384869511060e8c00280670efa16ac2a48794803f00ac00a8013000600142ae8067005a1b243be85ab0e82026c1f88795044615c43c68695110601c40648ad503b20d5c0c882db0096074413280c7116d00560098003000a157400080670f2e105c1ff83f10d921df400a84b90e12219c34a86a10d3e13ac27b888309aa199c1d186a910aa066c22582a30a5e194c32482f1095e04c4233806900c9005601580010006105c00f879502be1e14016874111b20c9a009c013002a008200ec079039d0056001801d08020052010c013000600142ae8067003a004437f86b907e201e4386871500b623841ff870703ee0024064401d8002004418440138006100437e4001803600040848003005600141068001000a070c001400b800a00343f04001803600043f380030016089c009400b80020cc403387ef0f060074005874902fa045a005c0010016000c0b38012803b000400d87e70fde002c001802700271004382400b800a019c00083a30942002c0b68a348017019c00080050ae6004c1d184a10aba138c27681f10016010c134400b8002004c3a4801b0fce00ac00580110e0a01ec04340138f3e00142ae8067066a242c34a851504ba1e0a000c00100231004001400b8272052412d845b00ba074c012820480030e8c0088001002a09cc00285650056006c0a2829105be16ac0b382270f160d9c41080d30f7e15f42b8814d0d420b6c26a800b065d000601480110056000c002814505220944009807b0001004e0158011028a0a44002801b000607340af832f08ee00ec1d987f280230e8c01580050022004c37f85ab0e2a01bc14486fc80270e8c03380110942000c002856500560c7c00d8145044e1b7c3d283f10f1615c434a800911061d3c0478ad5052a16ac1328289019206443df835708b6012c01d836304ad004601580110746007400285650056019c0a2807b0942004c0118021005e09743ad8571052a099434a82db04ee033a011c31f0006008c002402f800a15cc03384a10056051403d80bd0aca0c7c12e85710d2a220428a80170572027c0f8802f15d600e44ca402f8056057c0338003000a15c434b88870d2a22ac44083f1028a01ec05e801b081e0454433836109c613dc017826505b609ec498808105f500be0158745005e2442009c3a300ce004c3d8890b00121e5a009c3a300661df40318012806700142b2831f00ce05f43848501001213b410f402f83ca0bb40c78202803b006c033870b0f4a007448580090f1500a60158011802201ba013c02b000600140a2829100f6090c000c1cd02be0cbc23b830100760002011c0af043d008603d8741007222da00fc00500ce12c4590401d80060014057808e80370fdc00140138056299a007c1a100cd002e01580670456096c03e8a9c800f1e3436081a08007001c001800b005604bc001800b001e296c411400f8006002c1a681088017004c002857f0006002c0078a1d001e0014001800b0f01004e003800f00260014001800b01661f840ee802b06d61ed43c0825f00ce05f400284b9147a1a8434b889d11da254455983cb04e1003e003805f000a000c005802b001e15fc00d8387018a1e54079803c8037003c002857300ce004c25c864b0d2e221c526869d098a23b445480070006002c2768867146a05cc20784110042006c2aa8067002612e4002800f0c9613b443380210d2e23b400e80330215007600280030016001c00980670972003c2b9864b11521a742628697110e2934276855d11da28d40b988670822008400d86951106007413f88ab11021b243be8027069e02b43c680770215006e015801b003d008634b88ed09720f1c559401b8056001430884b70a46118429281d6801f0d34007800700be019c00984b9000a000c005802b147a1a543508697110223b4058817d005e232c1fe814300420a7412880170036019c0be889d005600144dc80ed04ba022c04b82d70c5218ac43d8611032a0142010c34d000a004c0338a3d0d2e1a8405888ed02fa12e444e855d0f9615f412f83c504e1004e00280030016004c3c081070056001c00980050006002c03380b309621e043a3864b0d2a00843ce83fd028604841b583b9089e1ed2010c0050006002c00980b300ce12c432586951156220400387810e8e00ac1b587b5051211a41c983fb07de1f4403f87d68027028400980050042001c02f802b00ce000c00584b10c9613b434a869710ce22ac476840f00461d0401e82b901aa096c3a2847701b6038412580fd007e2442011c067004213b4002800700be00ac060810104161dfc0688b090f09004e05080050042001c02f802b0006002c03384b109da219c20780130e8200f415c80d504b61d1406d845b03bd004e1fe8067004213b425880050c961a5c47688670832104434a88810ae6001c02f8003001600ac10586fd0efa004c584829505a61e142f48a008043028405c800500ce12c432586951156001c02f802b0042059c1a680c10202050c3e580d103e5008600280670962192c34a8881000e017c015855d00a6) (q (ReplayFast.packedGroup 3 0xc3d2800f0015000e00d80070dbe042400980bf000600142ae8067000200ac1f8800b003e0e8c25085710d2a1a74004888311561314023874f15aa14f429380c904460a540c8819f034a2a340e584e509de05bc00c861a8017006c3c54007800e1e0400e8001059e002a003c0150026019c000802b000e003e16f81e2800f00ac00180050002001c3cb82df0b56003c3ca857d002e205c002867b00cd001e001881700ce00041ed82bd000d005e3198002802b005400b801f0fc20076001801d0009007e1678000802f0054001818d002a005c002855d00ce1c2400980bf00120e8a00bc015000606340098015003e) (ReplayFast.packedGroup 2 0x21080010056019c003800306621f3c002878300221c140b3874902fa078c08b8242800b001c00187cf066600142ae80670f3e1e0c12e83a3094215c434a88830f4e283c2d587ec800f001400082c90019000e000801b0056019c00980070212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h66 h73 h90 h113 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4113,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1123 u94 94),(R u60 (R u44 Z2242 44) 60),Z3501⟩,⟨(R u1 Z402 1),Z1373,Z2560,Z3823⟩,⟨(R u7 Z710 7),Z1585,Z2784,Z3944⟩,⟨Z882,(R u37 Z1908 37),(R u30 Z3178 30),(R Z4019 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4136,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2358,Z3572⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1487,(R u60 Z2649 60),Z3864⟩,⟨(R u71 Z748 71),(R u30 Z1608 30),Z2807,Z3963⟩,⟨Z935,(R u101 (R u71 Z2000 71) 101),(R u128 Z3294 128),Z4038⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4156,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1209,Z2378,Z3635⟩,⟨Z573,(R u30 Z1512 30),(R u60 Z2667 60),Z3899⟩,⟨Z794,Z1735,(R Z2880 u64 64),(R Z3981 u90 90)⟩,⟨(R Z992 u28 28),Z2117,Z3322,Z4057⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1244 57),Z2430,Z3752⟩,⟨Z641,Z1560,(R u113 (R u101 Z2745 101) 113),Z3922⟩,⟨(R Z833 u49 49),(R Z1866 u108 108),(R u60 (R u57 Z3002 57) 60),Z4000⟩,⟨Z1054,Z2185,Z3412,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1128 u94 94),(R u101 Z2311 101),Z3509⟩,⟨Z446,(R (R Z1391 u89 89) u123 123),(R (R Z2565 u49 49) u58 58),Z3828⟩,⟨(R u7 Z720 7),Z1590,Z2792,Z3950⟩,⟨Z894,(R u101 Z1937 101),Z3211,(R Z4024 u90 90)⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,Z1177,Z2365,Z3601⟩,⟨Z503,(R (R Z1497 u94 94) u125 125),Z2654,Z3874⟩,⟨Z758,(R u128 Z1642 128),Z2813,Z3968⟩,⟨Z944,Z2031,(R u128 Z3304 128),Z4043⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4161,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1215,Z2385,Z3651⟩,⟨Z586,(R u30 Z1516 30),Z2683,(R Z3903 u90 90)⟩,⟨Z798,(R (R Z1763 u66 66) u97 97),(R u128 Z2896 128),Z3985⟩,⟨Z1017,(R u44 Z2130 44),Z3328,Z4061⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1251 57),(R u128 Z2464 128),Z3763⟩,⟨(R u30 Z662 30),Z1566,Z2757,Z3927⟩,⟨(R u65 Z849 65),(R Z1870 u108 108),(R u57 Z3012 57),Z4005⟩,⟨Z1064,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3443,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4125,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1146 7),Z2335,Z3522⟩,⟨Z456,Z1426,(R Z2615 u49 49),Z3835⟩,⟨Z728,Z1595,Z2796,Z3954⟩,⟨Z917,Z1958,(R Z3233 u64 64),(R Z4028 u90 90)⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z1193,Z2369,Z3610⟩,⟨Z515,(R u30 Z1503 30),(R u60 Z2658 60),Z3881⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),Z2830,Z3972⟩,⟨Z950,Z2055,(R u128 (R Z3311 u124 124) 128),Z4048⟩⟩,⟨⟨(R u71 Z322 71),Z1222,Z2398,Z3666⟩,⟨(R Z596 u108 108),(R u30 Z1520 30),(R Z2694 u124 124),Z3907⟩,⟨Z802,Z1799,(R u57 Z2919 57),Z3991⟩,⟨Z1021,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3353,Z4067⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1312 u28 28) u58 58),(R u121 (R u113 Z2516 113) 121),Z3780⟩,⟨Z680,Z1572,Z2766,Z3935⟩,⟨Z866,(R u101 Z1891 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4010⟩,⟨Z1076,(R u60 (R u44 Z2229 44) 60),Z3470,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4132,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),Z2346,Z3563⟩,⟨Z462,(R (R Z1444 u90 90) u124 124),Z2626,Z3860⟩,⟨(R u71 Z740 71),Z1603,Z2800,Z3959⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),(R u128 Z3247 128),(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4151,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1200,Z2373,Z3616⟩,⟨Z538,(R u30 Z1507 30),(R u60 Z2662 60),Z3895⟩,⟨Z787,Z1726,Z2856,Z3976⟩,⟨Z966,(R u57 Z2067 57),Z3317,Z4053⟩⟩,⟨⟨(R u71 Z331 71),Z1226,Z2412,Z3691⟩,⟨(R Z621 u5 5),(R u30 Z1525 30),(R u113 (R u101 Z2732 101) 113),Z3916⟩,⟨Z811,Z1822,(R u57 Z2928 57),Z3995⟩,⟨(R Z1046 u5 5),(R (R Z2168 u105 105) u122 122),Z3386,Z4072⟩⟩,⟨⟨Z386,(R Z1363 u28 28),(R u121 (R u113 Z2529 113) 121),Z3801⟩,⟨(R Z699 u94 94),Z1581,Z2771,Z3940⟩,⟨Z877,(R u101 Z1901 101),(R u57 Z3116 57),Z4015⟩,⟨Z1105,(R u44 Z2236 44),Z3477,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1124 u94 94),(R u60 (R u44 Z2243 44) 60),Z3505⟩,⟨Z410,(R Z1388 u89 89),(R (R Z2562 u49 49) u58 58),Z3824⟩,⟨(R u7 Z713 7),Z1586,Z2786,Z3945⟩,⟨Z884,(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64),(R Z4020 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2359,Z3575⟩,⟨Z493,(R (R Z1494 u89 89) u94 94),Z2651,Z3866⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),Z2808,Z3964⟩,⟨Z938,Z2011,(R u128 Z3298 128),Z4040⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4157,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1210,Z2380,Z3641⟩,⟨Z575,(R u30 Z1513 30),Z2676,Z3900⟩,⟨Z795,Z1749,(R Z2881 u64 64),Z3982⟩,⟨(R Z994 u28 28),Z2124,Z3324,Z4058⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1245 57),Z2432,Z3756⟩,⟨(R (R Z647 u69 69) u73 73),Z1562,Z2753,Z3924⟩,⟨(R u65 Z840 65),Z1867,(R u60 (R u57 Z3003 57) 60),Z4001⟩,⟨Z1056,Z2188,Z3424,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u101 Z2317 101),Z3515⟩,⟨Z450,(R Z1392 u123 123),(R Z2567 u58 58),Z3829⟩,⟨(R u7 Z722 7),Z1591,Z2793,Z3951⟩,⟨Z897,(R u101 Z1938 101),Z3226,(R Z4025 u90 90)⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,Z1182,Z2366,Z3602⟩,⟨Z505,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u60 Z2655 60),Z3875⟩,⟨Z761,(R u128 Z1650 128),Z2815,Z3969⟩,⟨Z945,Z2033,(R u128 Z3305 128),Z4044⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4163,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1219,Z2388,Z3661⟩,⟨Z593,(R u30 Z1517 30),Z2685,(R Z3904 u90 90)⟩,⟨Z799,Z1765,(R u128 Z2900 128),Z3987⟩,⟨Z1018,(R u44 Z2132 44),Z3331,Z4063⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1254 57),(R u128 Z2471 128),Z3775⟩,⟨(R u30 Z664 30),Z1568,Z2758,Z3928⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1882 37),(R u57 Z3013 57),Z4007⟩,⟨Z1067,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3445,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4128,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1148 7),Z2336,Z3524⟩,⟨Z457,Z1428,(R Z2616 u49 49),Z3854⟩,⟨(R u71 Z733 71),Z1597,Z2797,Z3955⟩,⟨Z918,(R u37 (R u7 Z1962 7) 37),(R Z3234 u64 64),(R Z4029 u90 90)⟩⟩,⟨⟨⟨Z185,Z4147,Z185,Z185⟩,Z1195,Z2370,Z3611⟩,⟨Z525,(R u30 Z1504 30),Z2659,Z3882⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),Z2850,Z3973⟩,⟨Z952,Z2056,(R u128 (R Z3312 u124 124) 128),Z4049⟩⟩,⟨⟨(R u71 Z327 71),Z1223,Z2401,Z3668⟩,⟨(R Z597 u108 108),(R u30 Z1521 30),(R Z2695 u124 124),Z3908⟩,⟨Z803,(R Z1814 u97 97),(R u57 Z2922 57),Z3992⟩,⟨Z1022,(R (R Z2165 u105 105) u108 108),Z3382,Z4069⟩⟩,⟨⟨(R u71 Z367 71),Z1341,(R u121 (R u113 Z2519 113) 121),Z3783⟩,⟨Z685,Z1574,Z2767,Z3936⟩,⟨Z868,(R u101 Z1892 101),(R u57 Z3106 57),Z4011⟩,⟨(R u30 Z1087 30),(R u60 (R u44 Z2231 44) 60),Z3471,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4133,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),Z2347,Z3564⟩,⟨Z479,(R (R Z1446 u90 90) u124 124),(R Z2645 u123 123),Z3861⟩,⟨(R u71 Z742 71),Z1604,Z2802,Z3960⟩,⟨Z926,(R u101 (R u71 Z1988 71) 101),(R (R Z3263 u123 123) u125 125),Z4034⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,Z1201,Z2374,Z3619⟩,⟨(R Z540 u73 73),(R u30 Z1509 30),(R u60 Z2664 60),Z3896⟩,⟨Z788,Z1729,Z2858,Z3978⟩,⟨Z969,(R u57 Z2070 57),Z3318,Z4054⟩⟩,⟨⟨(R u71 Z332 71),Z1227,Z2414,Z3692⟩,⟨Z628,Z1553,(R u101 Z2736 101),Z3918⟩,⟨(R u1 Z814 1),Z1831,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3997⟩,⟨(R Z1047 u5 5),Z2170,Z3388,Z4073⟩⟩,⟨⟨(R u1 Z389 1),(R Z1364 u28 28),(R u121 (R u113 Z2532 113) 121),Z3803⟩,⟨(R Z701 u94 94),Z1582,Z2778,Z3941⟩,⟨Z878,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3117 57),Z4016⟩,⟨Z1108,(R u60 (R u44 Z2237 44) 60),Z3486,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1126 u94 94),(R u37 Z2291 37),Z3506⟩,⟨Z440,(R (R Z1389 u89 89) u123 123),(R (R Z2563 u49 49) u58 58),Z3826⟩,⟨(R u7 Z714 7),Z1588,Z2788,Z3946⟩,⟨Z885,(R u101 Z1934 101),(R u128 Z3198 128),(R Z4022 u90 90)⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R u71 Z1174 71),Z2361,Z3579⟩,⟨Z496,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u60 Z2652 60),Z3868⟩,⟨(R u71 Z751 71),(R u128 Z1639 128),Z2810,Z3965⟩,⟨Z940,Z2025,(R u128 Z3299 128),Z4041⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4158,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1212,Z2381,Z3645⟩,⟨Z580,(R u30 Z1514 30),Z2677,Z3901⟩,⟨Z796,Z1752,(R Z2884 u64 64),Z3983⟩,⟨(R Z995 u28 28),Z2126,Z3325,Z4059⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1248 57),Z2435,Z3757⟩,⟨(R (R Z651 u69 69) u73 73),Z1563,Z2754,Z3925⟩,⟨(R u65 Z843 65),(R Z1868 u108 108),(R u57 Z3010 57),Z4002⟩,⟨Z1058,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3425,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨Z452,(R (R Z1393 u89 89) u123 123),Z2586,Z3830⟩,⟨(R u7 Z723 7),Z1592,Z2794,Z3952⟩,⟨Z903,(R u101 Z1939 101),Z3231,(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z160,Z4143,Z160,Z160⟩,Z1189,Z2367,Z3604⟩,⟨Z509,(R u30 Z1501 30),(R u60 Z2656 60),Z3876⟩,⟨Z765,(R u128 Z1652 128),Z2817,Z3970⟩,⟨Z947,Z2048,(R u128 Z3306 128),Z4045⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4164,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1220,Z2392,Z3663⟩,⟨(R Z594 u108 108),(R u30 Z1518 30),Z2689,Z3905⟩,⟨Z800,Z1773,(R u128 Z2905 128),Z3989⟩,⟨Z1019,Z2135,Z3339,Z4064⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1293 30),(R u128 Z2475 128),Z3776⟩,⟨(R u30 Z668 30),Z1569,Z2764,Z3930⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R Z1888 u5 5) 37),(R u57 Z3014 57),Z4008⟩,⟨(R Z1072 u69 69),(R (R Z2222 u105 105) u123 123),Z3467,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4129,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),Z2341,Z3545⟩,⟨Z459,Z1437,(R Z2618 u49 49),Z3858⟩,⟨(R u71 Z736 71),Z1598,Z2798,Z3956⟩,⟨Z919,(R u37 (R u7 Z1971 7) 37),(R Z3235 u64 64),(R Z4030 u90 90)⟩⟩,⟨⟨⟨Z186,Z4148,Z186,Z186⟩,Z1197,Z2371,Z3613⟩,⟨Z526,(R u30 Z1505 30),Z2660,Z3883⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),Z2853,Z3974⟩,⟨Z958,Z2058,(R u128 (R Z3313 u124 124) 128),Z4050⟩⟩,⟨⟨(R u71 Z328 71),Z1224,Z2404,Z3670⟩,⟨(R Z598 u108 108),(R u30 Z1522 30),(R Z2722 u49 49),Z3909⟩,⟨Z804,(R Z1817 u97 97),(R u57 Z2924 57),Z3993⟩,⟨Z1023,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3384,Z4070⟩⟩,⟨⟨(R u71 Z368 71),Z1358,(R u121 (R u113 Z2523 113) 121),Z3784⟩,⟨Z687,Z1577,Z2769,Z3938⟩,⟨Z873,(R u101 Z1895 101),(R u57 Z3110 57),Z4012⟩,⟨(R u30 Z1091 30),(R u60 (R u44 Z2233 44) 60),Z3472,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4134,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2348,Z3568⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1447,Z2647,Z3862⟩,⟨(R u71 Z745 71),Z1605,Z2804,Z3961⟩,⟨Z928,(R u101 (R u71 Z1997 71) 101),(R u128 Z3292 128),Z4035⟩⟩,⟨⟨⟨Z289,Z4153,Z289,Z289⟩,Z1202,Z2375,Z3620⟩,⟨(R Z541 u73 73),(R u30 Z1510 30),(R u60 Z2665 60),Z3897⟩,⟨Z790,Z1732,Z2859,Z3979⟩,⟨Z970,(R u57 Z2074 57),Z3319,Z4055⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1239 57),Z2415,Z3701⟩,⟨Z629,Z1554,(R u113 (R u101 Z2738 101) 113),Z3920⟩,⟨(R u1 Z817 1),Z1848,(R u60 (R u57 Z3000 57) 60),Z3998⟩,⟨Z1050,(R u44 Z2175 44),Z3390,Z4074⟩⟩,⟨⟨(R u1 Z396 1),(R Z1365 u28 28),(R u113 (R Z2537 u97 97) 113),Z3805⟩,⟨(R Z702 u94 94),Z1583,Z2781,(R Z3942 u90 90)⟩,⟨Z879,Z1905,(R u57 Z3118 57),(R Z4017 u90 90)⟩,⟨Z1112,(R u60 (R u44 Z2239 44) 60),Z3491,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4118,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1127 u94 94),(R u101 Z2304 101),Z3508⟩,⟨Z443,(R (R Z1390 u89 89) u123 123),(R Z2564 u49 49),Z3827⟩,⟨(R u7 Z716 7),Z1589,Z2790,Z3948⟩,⟨Z891,(R u101 Z1936 101),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z153,Z4140,Z153,Z153⟩,(R u71 Z1175 71),Z2362,Z3589⟩,⟨Z499,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2653,Z3873⟩,⟨Z754,(R u128 Z1641 128),Z2811,Z3966⟩,⟨Z943,Z2028,(R u128 Z3300 128),Z4042⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4160,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1213,Z2382,Z3649⟩,⟨Z583,(R u30 Z1515 30),Z2679,Z3902⟩,⟨Z797,(R (R Z1761 u66 66) u97 97),(R Z2885 u64 64),Z3984⟩,⟨(R Z996 u28 28),(R u44 Z2128 44),Z3327,Z4060⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1250 57),(R Z2459 u64 64),Z3762⟩,⟨Z652,Z1565,Z2755,Z3926⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z1869 u108 108),(R u57 Z3011 57),Z4003⟩,⟨Z1060,(R (R Z2218 u105 105) u108 108),Z3427,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1137 7),Z2329,Z3521⟩,⟨Z454,Z1425,Z2594,Z3833⟩,⟨(R u7 Z725 7),Z1594,Z2795,Z3953⟩,⟨(R (R Z914 u66 66) u90 90),(R u101 Z1940 101),(R Z3232 u64 64),(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z163,Z4145,Z163,Z163⟩,Z1191,Z2368,Z3609⟩,⟨Z512,(R u30 Z1502 30),Z2657,Z3880⟩,⟨Z772,(R Z1653 u94 94),Z2824,Z3971⟩,⟨Z948,Z2054,(R u128 Z3310 128),Z4046⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4167,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1221,Z2394,Z3665⟩,⟨(R Z595 u108 108),(R u30 Z1519 30),Z2692,Z3906⟩,⟨Z801,Z1787,Z2908,Z3990⟩,⟨Z1020,(R Z2142 u58 58),Z3352,Z4065⟩⟩,⟨⟨(R u71 Z363 71),(R u30 Z1305 30),(R Z2483 u108 108),Z3778⟩,⟨Z679,Z1571,Z2765,Z3932⟩,⟨Z864,(R u101 Z1889 101),(R u57 Z3015 57),Z4009⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2226 44) 60),Z3469,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),Z2345,Z3551⟩,⟨Z460,(R (R Z1442 u90 90) u124 124),Z2619,Z3859⟩,⟨(R u71 Z739 71),Z1600,Z2799,Z3958⟩,⟨Z922,(R u37 (R u7 Z1973 7) 37),(R Z3236 u64 64),(R Z4032 u90 90)⟩⟩,⟨⟨⟨Z187,Z4149,Z187,Z187⟩,Z1199,Z2372,Z3614⟩,⟨Z529,(R u30 Z1506 30),(R u60 Z2661 60),Z3884⟩,⟨Z785,Z1712,Z2855,Z3975⟩,⟨Z961,Z2060,(R u128 (R Z3315 u124 124) 128),Z4051⟩⟩,⟨⟨(R u71 Z330 71),Z1225,Z2409,Z3689⟩,⟨Z599,(R u30 Z1524 30),(R u101 Z2729 101),Z3910⟩,⟨Z806,Z1818,(R u57 Z2925 57),Z3994⟩,⟨(R Z1044 u5 5),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3385,Z4071⟩⟩,⟨⟨(R u71 Z370 71),(R Z1362 u28 28),(R u121 (R u113 Z2525 113) 121),Z3787⟩,⟨Z696,Z1580,Z2770,Z3939⟩,⟨Z875,(R u101 Z1896 101),(R u57 Z3112 57),Z4013⟩,⟨(R u30 Z1094 30),(R u60 (R u44 Z2235 44) 60),Z3475,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4135,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2356,Z3570⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1473,Z2648,Z3863⟩,⟨(R u71 Z746 71),Z1606,Z2806,(R Z3962 u90 90)⟩,⟨Z932,(R u101 (R u71 Z1999 71) 101),(R u128 Z3293 128),Z4036⟩⟩,⟨⟨⟨Z293,Z4154,Z293,Z293⟩,Z1203,Z2376,Z3632⟩,⟨Z546,(R u30 Z1511 30),Z2666,Z3898⟩,⟨Z791,Z1734,Z2863,Z3980⟩,⟨Z971,Z2086,Z3321,Z4056⟩⟩,⟨⟨Z334,(R u57 Z1242 57),Z2420,Z3708⟩,⟨Z635,Z1557,(R u101 Z2742 101),Z3921⟩,⟨(R u1 Z823 1),(R Z1865 u108 108),(R u60 (R u57 Z3001 57) 60),(R Z3999 u90 90)⟩,⟨Z1051,Z2183,Z3403,Z4075⟩⟩,⟨⟨(R u1 Z398 1),(R Z1366 u28 28),Z2541,Z3811⟩,⟨(R Z704 u94 94),Z1584,Z2783,Z3943⟩,⟨Z880,(R u37 Z1906 37),Z3158,(R Z4018 u90 90)⟩,⟨Z1121,(R u60 (R u44 Z2240 44) 60),Z3500,Z4112⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
