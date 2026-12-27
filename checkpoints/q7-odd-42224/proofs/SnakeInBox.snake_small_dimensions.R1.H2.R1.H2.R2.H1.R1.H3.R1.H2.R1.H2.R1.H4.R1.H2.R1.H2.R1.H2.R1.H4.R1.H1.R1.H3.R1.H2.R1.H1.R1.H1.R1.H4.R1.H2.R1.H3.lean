import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116561655005256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 51133398294557) (lf 3326223)) (node (lf 1812127763) (lf 16980091053) (lf 1925351) (lf 3342673)) (node (lf 8117414157133615890572) (lf 8560262142083443769480) (lf 68726792233005) (lf 3539325)) (node (lf 56628540153895) (lf 12544182333624451366932) (lf 7986798647) (lf 126454307012636))) (node (node (node (lf 40133315338245) (lf 16107823216) (lf 40133315338245) (lf 40133315338245)) (lf 16174686381) (lf 123709890928845) (lf 3457315)) (node (lf 47830836387863) (lf 12819325087) (lf 13208400238713586106406) (lf 3318163)) (node (lf 12819095703) (lf 5167947789) (lf 62129856897071) (lf 1105987)) (node (lf 8486322024707295297670) (lf 122060287959238) (lf 8255135803) (lf 131952670539816))) (node (node (node (lf 94568470151309) (lf 131955757547606) (lf 94568470151309) (lf 94568470151309)) (lf 4228309031) (lf 53332690001951) (lf 3473719)) (node (lf 1677893641) (lf 12617908384) (lf 132506789404873) (lf 3424615)) (node (lf 10805813401) (lf 1695943) (lf 1974385) (lf 2031751)) (node (lf 58826892337187) (lf 123709622509781) (lf 14093884496544902398014) (lf 139649520484396))) (node (node (node (lf 927837191354318982) (lf 16913465468) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366643761306) (lf 106389051217826615441096736) (lf 3424585)) (node (lf 32437539397651) (lf 98530627489893313900199942) (lf 15906726059) (lf 3506545)) (node (lf 1400995) (lf 132506252353741) (lf 1085498367919587536) (lf 126454038577176)) (node (lf 97318390292645) (lf 123709622395033) (lf 3285391) (lf 117660227125306)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131954818023496) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695688745) (lf 53332555767837) (lf 3408153)) (node (lf 46730922074131) (lf 16980091037) (lf 7315431461) (lf 3424597)) (node (lf 6375596059) (lf 876623) (lf 139104396091597) (lf 3441023)) (node (lf 88858040197222780681601030) (lf 120960776315076) (lf 2040024) (lf 139648446742556))) (node (node (node (lf 40134926016521) (lf 16913129596) (lf 40134926016521) (lf 40134926016521)) (lf 16174686353) (lf 139103322218653) (lf 3408169)) (node (lf 100615985504407) (lf 17114325175) (lf 1908841) (lf 3473761)) (node (lf 1318945) (lf 15906513101) (lf 110621361578709332567638062) (lf 1105999)) (node (lf 89464347790445215167578120) (lf 122060220711062) (lf 1711436586065559612) (lf 100067101294636))) (node (node (node (lf 647199) (lf 126458870415456) (lf 647199) (lf 647199)) (lf 105015642742935) (lf 140202833862871) (lf 3522875)) (node (lf 88520954929301) (lf 1613893) (lf 128108608430249) (lf 3359083)) (node (lf 123705863905425) (lf 53331750395977) (lf 13577312605488510992464) (lf 85772107743256)) (node (lf 1053937981860438178) (lf 136904298930391) (lf 140203773386943) (lf 13893025846))) (node (node (lf 5435957257) (lf 68723570860061) (lf 123710025212121) (lf 3162443)) (node (lf 10404369013426501148690) (lf 1646665) (lf 68727060930667) (lf 3424627)) (node (lf 3020202019) (lf 132506252353681) (lf 1085497268139327664) (lf 139648178307096)) (node (lf 3154468903) (lf 8265118743802991411352) (lf 3424517) (lf 16644522042)))) (node (node (node (node (lf 319495) (lf 14227767375) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 68725718556749) (lf 3277083)) (node (lf 46731190509573) (lf 69823216705591) (lf 195720049623076) (lf 3359063)) (node (lf 86441664369572614550798358) (lf 1925325) (lf 1135039063399415980) (lf 10201653272)) (node (lf 127004935774371) (lf 990910679573102740) (lf 8523849851) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 8265136760400524181660) (lf 3244331)) (node (lf 819742003801809030) (lf 140200551833775) (lf 62129454243913) (lf 3375461)) (node (lf 53328528777241) (lf 15906611405) (lf 140203907735783) (lf 14362001415)) (node (lf 792726454291169416) (lf 48934106603545) (lf 16980476124) (lf 13892943916))) (node (node (node (lf 1302673) (lf 139653010145376) (lf 1302673) (lf 1302673)) (lf 12282282134) (lf 140202699612319) (lf 3178821)) (node (lf 88520954912905) (lf 5704884293) (lf 136904835670185) (lf 3211631)) (node (lf 1335331) (lf 53331750363153) (lf 13577312604388730732592) (lf 102264782405656)) (node (lf 59926403964965) (lf 136903762043033) (lf 140203706269886) (lf 126456051843126))) (node (node (lf 10805715081) (lf 16980091067) (lf 123710025113761) (lf 3293515)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 68726792478765) (lf 3187075)) (node (lf 11342749859) (lf 5704933395) (lf 1007699) (lf 102265050841116)) (node (lf 7449600047) (lf 14967087323) (lf 3522821) (lf 14227767363)))) (node (node (node (node (lf 1368199) (lf 15033172047) (lf 1368199) (lf 1368199)) (lf 16174686383) (lf 123709890978005) (lf 3178785)) (node (lf 116558702772373) (lf 69823216672799) (lf 61029808136231) (lf 3490135)) (node (lf 14966595743) (lf 128657491869900) (lf 1957999) (lf 11275395112)) (node (lf 127005875298467) (lf 103367511432038939215151126) (lf 8523833451) (lf 116559507521576))) (node (node (node (lf 900812294115631238) (lf 138552693194836) (lf 900812294115631238) (lf 900812294115631238)) (lf 1540244) (lf 53332690034775) (lf 3522861)) (node (lf 1253401) (lf 12752224432) (lf 7584161833) (lf 3506533)) (node (lf 10805829789) (lf 647239) (lf 140203773452463) (lf 15436144742)) (node (lf 1044931881915941000) (lf 53332287332425) (lf 139104060407996) (lf 126455380754476))) (node (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 3260743)) (node (lf 972861642219094152) (lf 117111747322053) (lf 1925227) (lf 3408241)) (node (lf 11208532131) (lf 101553901283135817486237712) (lf 132507192074417) (lf 13892780056)) (node (lf 90673421238059478307651620) (lf 136903762026697) (lf 3195139) (lf 139650191573046))) (node (node (lf 14027071633) (lf 1548461) (lf 1013431976714764448) (lf 3178833)) (node (lf 85837127663781805736230924) (lf 8560262142083443769540) (lf 68727060930605) (lf 3416479)) (node (lf 1368103) (lf 1744981) (lf 8523800679) (lf 13892812828)) (node (lf 12819226795) (lf 53332555817045) (lf 3211535) (lf 2031683))))) (node (node (node (node (node (lf 1335431) (lf 117661166649416) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 68725718605853) (lf 3358995)) (node (lf 82814444134824463330082835) (lf 16980091037) (lf 1892515) (lf 3277139)) (node (lf 1302559) (lf 8560262142083443753096) (lf 139104396091627) (lf 3359103)) (node (lf 30239724199971) (lf 12544200348022960848916) (lf 7986667575) (lf 131951865233436))) (node (node (node (lf 40133852209157) (lf 2031695) (lf 40133852209157) (lf 40133852209157)) (lf 11879653521) (lf 139103322218709) (lf 3211559)) (node (lf 47832447000599) (lf 17114325179) (lf 131407277777063) (lf 3375457)) (node (lf 14966579351) (lf 100344827939109294114897932) (lf 69826572574767) (lf 13422362631)) (node (lf 1384489) (lf 999917878962077846) (lf 2072701) (lf 16644374568))) (node (node (node (lf 112161729937549) (lf 16644751446) (lf 112161729937549) (lf 112161729937549)) (lf 3691307031) (lf 69825498701855) (lf 3359035)) (node (lf 2214797321) (lf 565315) (lf 132506789404841) (lf 3457383)) (node (lf 10805813393) (lf 1827023) (lf 62129856946257) (lf 16912449543)) (node (lf 58827831877675) (lf 119311441764553) (lf 14093884496544365527102) (lf 102266795671606))) (node (node (node (lf 1187857) (lf 17047683198) (lf 1187857) (lf 1187857)) (lf 1548349) (lf 12986944728738600517664) (lf 3457353)) (node (lf 50031738724379) (lf 98531217785703672605851654) (lf 16040943787) (lf 3539313)) (node (lf 1351717) (lf 132506252353737) (lf 1085498367919587504) (lf 131951596797976)) (node (lf 8707709976289488486564) (lf 136904298930329) (lf 3326211) (lf 123157785346106)))) (node (node (node (node (lf 1105927) (lf 16644636744) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 68725987057741) (lf 3490073)) (node (lf 46731190509587) (lf 1564735) (lf 195720318353476) (lf 3473749)) (node (lf 4228112407) (lf 12175328519692063703106) (lf 139104396091565) (lf 3473791)) (node (lf 88859811084653856798556166) (lf 120960776315028) (lf 16712007896) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 17046683727) (lf 40134926082057) (lf 40134926082057)) (lf 8855234388183685070992) (lf 139103053717709) (lf 3424553)) (node (lf 118208171548823) (lf 17114325167) (lf 7584161895) (lf 3490145)) (node (lf 18144022470681) (lf 14832738501) (lf 110621361574202983892762670) (lf 1695879)) (node (lf 97318121824393) (lf 1777753) (lf 14020088513050138345532) (lf 102266124582956))) (node (node (node (lf 647215) (lf 131956428636256) (lf 647215) (lf 647215)) (lf 104465886920854) (lf 123710025162911) (lf 3277119)) (node (lf 119307280507029) (lf 5167980613) (lf 136905372803273) (lf 3441003)) (node (lf 15100813465) (lf 62127843418185) (lf 13577312605488510992432) (lf 92369177608216)) (node (lf 1053944579064422562) (lf 123709622509721) (lf 17114710238) (lf 116560447045686))) (node (node (lf 5436088337) (lf 68723570745373) (lf 123710025212113) (lf 3195211)) (node (lf 102815008792731) (lf 44535120453701) (lf 62129722712109) (lf 3506547)) (node (lf 3020234789) (lf 8855446076609906966672) (lf 1007735) (lf 92369446043676)) (node (lf 7449468971) (lf 9150593986187843141784) (lf 3482023) (lf 138550948364346)))) (node (node (node (node (lf 581639) (lf 14228774996) (lf 581639) (lf 581639)) (lf 11879702701) (lf 68725718556701) (lf 3522845)) (node (lf 10537345173) (lf 69823216705583) (lf 195720318058532) (lf 3408215)) (node (lf 10805829787) (lf 1794255) (lf 1080994218401956012) (lf 10469212167)) (node (lf 100617059377319) (lf 1761367) (lf 8389615723) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 126458065109076) (lf 110512261177481) (lf 110512261177481)) (lf 3959840787) (lf 9298167940976811278492) (lf 3309867)) (node (lf 963857191877664902) (lf 140200551833759) (lf 62129454243881) (lf 3391845)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 132507192058031) (lf 14362402902)) (node (lf 1044931881915957412) (lf 53332287348809) (lf 16980476092) (lf 116559775957036))) (node (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 104465886920854) (lf 140202699579551) (lf 3227973)) (node (lf 119307817394325) (lf 5167947781) (lf 1117024664621465800) (lf 3285391)) (node (lf 2886000675) (lf 62127843385361) (lf 132507192107241) (lf 10201096216)) (node (lf 33538393350181) (lf 123709622493385) (lf 140203706269886) (lf 131953610063926))) (node (node (lf 11879456905) (lf 12685107373) (lf 123709890961569) (lf 3342667)) (node (lf 18143888236557) (lf 99135754527527676485877768) (lf 8389533805) (lf 3219847)) (node (lf 11611185315) (lf 6107619411) (lf 1007667) (lf 10469531676)) (node (lf 11879702695) (lf 14832853147) (lf 3547567) (lf 14362001475)))) (node (node (node (node (lf 1630343) (lf 15034081376) (lf 1630343) (lf 1630343)) (lf 11879686313) (lf 139103322218715) (lf 3277089)) (node (lf 1237015) (lf 11732412989545260630046) (lf 65427854647335) (lf 3539287)) (node (lf 10671579287) (lf 1679437) (lf 62129856929895) (lf 11543830572)) (node (lf 127005875364007) (lf 103367511405016791359471638) (lf 8523833435) (lf 117659019165736))) (node (node (node (lf 24740957921293) (lf 139652204838996) (lf 24740957921293) (lf 24740957921293)) (lf 1343636) (lf 69825498701915) (lf 3359031)) (node (lf 18143619768341) (lf 12752224416) (lf 7047028777) (lf 3539301)) (node (lf 10805829785) (lf 778319) (lf 8855513644349823500462) (lf 16107044871)) (node (lf 32438747504683) (lf 53332287332377) (lf 2089087) (lf 131952938975276))) (node (node (node (lf 1433759) (lf 16644964464) (lf 1433759) (lf 1433759)) (lf 94905178115550791936065562) (lf 1843297) (lf 3342663)) (node (lf 972865490711134344) (lf 13691846853) (lf 13355992209000642732074) (lf 3441009)) (node (lf 11476967587) (lf 101553901350691461298487312) (lf 132507057856689) (lf 116558433779736)) (node (lf 90673421238059478307651596) (lf 119311307448473) (lf 3227907) (lf 109963645616186))) (node (node (lf 7674638256168252833928) (lf 1548445) (lf 1013431976714698912) (lf 3244369)) (node (lf 121506572230805) (lf 7969930299079227113608) (lf 8389501005) (lf 3441021)) (node (lf 30239321546787) (lf 46734814781461) (lf 8523800663) (lf 116558702215196)) (node (lf 16040452267) (lf 68725987057755) (lf 3244303) (lf 16912449603))))) (node (node (node (node (node (lf 1327238) (lf 123158724870216) (lf 1327238) (lf 1327238)) (lf 26941189365801) (lf 53332555767885) (lf 3522835)) (node (lf 1220629) (lf 12684992669) (lf 1925283) (lf 3375445)) (node (lf 4228128799) (lf 647245) (lf 132507057873069) (lf 3383707)) (node (lf 56628540137507) (lf 12544200349672429617172) (lf 16712007896) (lf 16644276252))) (node (node (node (lf 40134925950981) (lf 2031823) (lf 40134925950981) (lf 40134925950981)) (lf 16174686377) (lf 123709890928797) (lf 3227943)) (node (lf 47832446984211) (lf 12819292335) (lf 16040911015) (lf 3408225)) (node (lf 14966841503) (lf 14027432133) (lf 69826438324327) (lf 13422878792)) (node (lf 22542605918217) (lf 122060287959190) (lf 1711436586065690716) (lf 138549740404776))) (node (node (node (lf 112161730035853) (lf 138552827412566) (lf 112161730035853) (lf 112161730035853)) (lf 30239992635415) (lf 123710025195735) (lf 3391803)) (node (lf 48930482233353) (lf 581699) (lf 136904835915977) (lf 3506535)) (node (lf 15100813469) (lf 1958095) (lf 62129856716849) (lf 16912539772)) (node (lf 10994736881380318601250) (lf 136903762043093) (lf 14093884494345342271550) (lf 109963377180726))) (node (node (node (lf 5435957261) (lf 139654889193596) (lf 5435957261) (lf 5435957261)) (lf 33539064438813) (lf 12986944728738332016672) (lf 3490121)) (node (lf 50029859659795) (lf 127008023060679) (lf 1941613) (lf 3359091)) (node (lf 24741763391523) (lf 123709085524113) (lf 1085498367919390896) (lf 16644243480)) (node (lf 8707709976289488437388) (lf 136903761928345) (lf 3350935) (lf 126456320278586)))) (node (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 53332555702301) (lf 3522841)) (node (lf 15944596496389) (lf 34638576148527) (lf 195720318353444) (lf 3490133)) (node (lf 6375596055) (lf 1695949) (lf 132507057627309) (lf 3506559)) (node (lf 96218610196643) (lf 118761551593620) (lf 16712007896) (lf 100066832859176))) (node (node (node (lf 79790579942186610048679940) (lf 17047347326) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959873587) (lf 139103053717661) (lf 3506473)) (node (lf 118209782161559) (lf 17114325151) (lf 7047274569) (lf 3514795)) (node (lf 53328528793629) (lf 15906480325) (lf 132507192090855) (lf 14227767303)) (node (lf 128104984289447) (lf 53332287348821) (lf 1711436585126035516) (lf 11543273516))) (node (node (node (lf 9961593105864873607174) (lf 16644833376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12752183462) (lf 140202833862815) (lf 3350935)) (node (lf 88520954929289) (lf 5704851525) (lf 136905372803241) (lf 3457387)) (node (lf 15100813457) (lf 62128917192781) (lf 111225344864161882050265136) (lf 94568200896536)) (node (lf 1417261) (lf 136903762043081) (lf 17114710206) (lf 117659958689846))) (node (node (lf 10805715085) (lf 1548475) (lf 123710025212065) (lf 3244363)) (node (lf 119857371906203) (lf 48933703852103) (lf 8389501035) (lf 3252619)) (node (lf 2751766533) (lf 5839167571) (lf 974931) (lf 94568469331996)) (node (lf 4228243495) (lf 1794139) (lf 3490053) (lf 139650460008506)))) (node (node (node (node (lf 1122439) (lf 14362001487) (lf 1122439) (lf 1122439)) (lf 11879702697) (lf 68725718491165) (lf 3440927)) (node (lf 14295441557) (lf 69823216705567) (lf 1603340847951675428) (lf 3424599)) (node (lf 10805829783) (lf 1925327) (lf 1135037413930401964) (lf 10470088732)) (node (lf 127005875314855) (lf 52232641372183) (lf 8389615707) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 131955623329876) (lf 110512261243017) (lf 110512261243017)) (lf 12617810068) (lf 9298154428528259072156) (lf 3326251)) (node (lf 7896026205551489900678) (lf 9371806279240076607646) (lf 57731273269289) (lf 3424613)) (node (lf 10625473221738958618640) (lf 1695823) (lf 140203907735727) (lf 15033171975)) (node (lf 1044928033423917192) (lf 53332287348761) (lf 16980345020) (lf 117659287601196))) (node (node (node (lf 1695889) (lf 16644882534) (lf 1695889) (lf 1695889)) (lf 3691323417) (lf 8265145767599913156766) (lf 3342661)) (node (lf 720660063086346376) (lf 5704818693) (lf 1080992019110232232) (lf 3309935)) (node (lf 3422871587) (lf 62128917192721) (lf 132507192107217) (lf 109961363914776)) (node (lf 59927477723173) (lf 136904298930389) (lf 3162371) (lf 16644489270))) (node (node (lf 14026940553) (lf 12685107357) (lf 123709890896033) (lf 3440973)) (node (lf 15944730714125) (lf 99135754527527676485861384) (lf 7584194637) (lf 3375485)) (node (lf 11611218085) (lf 5839151123) (lf 679987) (lf 109961632350236)) (node (lf 12819243183) (lf 14967070875) (lf 3293449) (lf 15033172035)))) (node (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 139103053766869) (lf 3359011)) (node (lf 30238247673875) (lf 12819325111) (lf 13208400242012188368966) (lf 3359067)) (node (lf 12819095707) (lf 5436448837) (lf 69826572574827) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 103367511432038939215052822) (lf 8523833403) (lf 123156577386536))) (node (node (node (lf 24740957888517) (lf 123159664394326) (lf 24740957888517) (lf 24740957888517)) (lf 12617810068) (lf 53332690034719) (lf 3408183)) (node (lf 13745439023113) (lf 104466222547104) (lf 62129453998121) (lf 3359079)) (node (lf 123705863954585) (lf 909391) (lf 9372026984762365821102) (lf 16107233392)) (node (lf 58827026571307) (lf 48933972287513) (lf 14093884496544902529118) (lf 16644407340))) (node (node (node (lf 1695903) (lf 138554572243056) (lf 1695903) (lf 1695903)) (lf 104466222637226) (lf 53332690051153) (lf 3375433)) (node (lf 972865490711117960) (lf 14228750533) (lf 16040960235) (lf 3457393)) (node (lf 1351843) (lf 123709085556937) (lf 132507057660081) (lf 117657945423896)) (node (lf 90673421238057828838834188) (lf 136903762026649) (lf 3252619) (lf 13893058618))) (node (node (lf 1543675923) (lf 2072765) (lf 1013431976446263456) (lf 3260753)) (node (lf 121508719730843) (lf 8560226109437932765320) (lf 8389500973) (lf 3473789)) (node (lf 56627600613411) (lf 12544200349672429731908) (lf 8523800631) (lf 117658213859356)) (node (lf 12819226791) (lf 53332555816989) (lf 3260687) (lf 13422420040))))) (node (node (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (lf 62125695688749) (lf 68725987057749) (lf 3277079)) (node (lf 15944596496403) (lf 16980091053) (lf 15705358498) (lf 3391829)) (node (lf 6375612447) (lf 745551) (lf 139104127639725) (lf 3408255)) (node (lf 56628540203047) (lf 121510599237781) (lf 2040040) (lf 138548935098396))) (node (node (node (lf 40133852274697) (lf 16912449615) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 139103322218701) (lf 3309863)) (node (lf 84023517438318590189256710) (lf 12819292319) (lf 1071984270166769830) (lf 3440993)) (node (lf 8191210140627843104918) (lf 14832771277) (lf 69826438291503) (lf 1695751)) (node (lf 57727649128487) (lf 118761685827734) (lf 1711436586065690684) (lf 139649252048936))) (node (node (node (lf 647185) (lf 139652339056726) (lf 647185) (lf 647185)) (lf 93696104730988573316399126) (lf 140202833862875) (lf 3440955)) (node (lf 84628054144109948558278664) (lf 680003) (lf 136904835915945) (lf 3539303)) (node (lf 10805780625) (lf 1712209) (lf 62129722499121) (lf 17046757502)) (node (lf 102815948431523) (lf 123709622509769) (lf 115457101795695841518534718) (lf 12214460470))) (node (node (lf 3288473609) (lf 68723570860077) (lf 12986944727638820388896) (lf 3539273)) (node (lf 10404368998033204142098) (lf 1035941177416278150) (lf 7584194667) (lf 3391859)) (node (lf 2751766563) (lf 132505178546321) (lf 1085498367650955440) (lf 138548666662936)) (node (lf 7449485359) (lf 9150593986187843240136) (lf 3416479) (lf 131953878499386)))) (node (node (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (lf 62125695672337) (lf 68725987057693) (lf 3195163)) (node (lf 46731190542357) (lf 34638576148511) (lf 1603340847951675428) (lf 3539285)) (node (lf 6375858207) (lf 1794253) (lf 139104127393965) (lf 10200743943)) (node (lf 100616656707747) (lf 120960574849172) (lf 16712007896) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 3691405331) (lf 139103053652125) (lf 3522857)) (node (lf 118209782210711) (lf 140200551866551) (lf 7047274537) (lf 3539297)) (node (lf 18143888220177) (lf 13758931085) (lf 140203907735787) (lf 14228185172)) (node (lf 128104984289445) (lf 48934106603593) (lf 139104127525053) (lf 109962706092076))) (node (node (node (lf 1187975) (lf 138553498501216) (lf 1187975) (lf 1187975)) (lf 12752183446) (lf 140202699612375) (lf 3547567)) (node (lf 119307817394327) (lf 4899512325) (lf 132506789159081) (lf 3539307)) (node (lf 8264866511433774596240) (lf 62128917192777) (lf 13577312605488242360368) (lf 100065759117336)) (node (lf 26941055131685) (lf 119311441666201) (lf 17114579134) (lf 123157516910646))) (node (node (lf 11879456909) (lf 12685107357) (lf 123710025179297) (lf 3260747)) (node (lf 119859250970779) (lf 99135754527527676485877828) (lf 7315742765) (lf 3449251)) (node (lf 3020201989) (lf 6107603027) (lf 974899) (lf 100066027552796)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 3514795) (lf 13422362691)))) (node (node (node (node (lf 1237127) (lf 14362992726) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 105181121531399715726917660) (lf 3522847)) (node (lf 14295474325) (lf 69823216672815) (lf 1892455) (lf 3473751)) (node (lf 12819112095) (lf 1925339) (lf 1135039063399170220) (lf 11274616839)) (node (lf 100617059360931) (lf 103367511432038939215151174) (lf 8389615675) (lf 13892911144))) (node (node (node (lf 900803498022609030) (lf 16644735060) (lf 900803498022609030) (lf 900803498022609030)) (lf 1540260) (lf 1826911) (lf 3457325)) (node (lf 963870386419851398) (lf 12819341489) (lf 7584161865) (lf 3457381)) (node (lf 10625756950164884619280) (lf 663631) (lf 140203773485287) (lf 15033491552)) (node (lf 1044931881915957384) (lf 48934106505241) (lf 139104060407996) (lf 123156845821996))) (node (node (node (lf 1302663) (lf 138553901154406) (lf 1302663) (lf 1302663)) (lf 94905178124558541550665770) (lf 9371954918371161129118) (lf 3227975)) (node (lf 972865490711134356) (lf 97926090784102505085681668) (lf 1117020816129196200) (lf 3375473)) (node (lf 10699336765825203077155) (lf 101553310987325458780586000) (lf 132507192107185) (lf 10201194520)) (node (lf 59926403915789) (lf 123709622493337) (lf 3187075) (lf 138550679928886))) (node (node (lf 11879587985) (lf 16980091067) (lf 1013431976714764496) (lf 3457357)) (node (lf 85837127663781805736280084) (lf 128106595131529) (lf 7584194605) (lf 3391869)) (node (lf 94569275629730) (lf 102157552558725185994768402) (lf 1666398940255895602) (lf 10469629980)) (node (lf 16040468655) (lf 1810525) (lf 3162383) (lf 16107044931)))) (node (node (node (node (lf 13745036271621) (lf 16107044943) (lf 13745036271621) (lf 13745036271621)) (lf 11879686289) (lf 139103053766813) (lf 3391779)) (node (lf 47830433718291) (lf 12819325103) (lf 13208400242012188368934) (lf 3277149)) (node (lf 14966579355) (lf 7315529805) (lf 69826572574823) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 122610110881943) (lf 8255266875) (lf 126455112319016))) (node (node (node (lf 42334217805837) (lf 126458199326806) (lf 42334217805837) (lf 42334217805837)) (lf 1499191) (lf 69825498701911) (lf 3424567)) (node (lf 1677910037) (lf 12752126112) (lf 136905372803303) (lf 3408231)) (node (lf 15100813471) (lf 1712335) (lf 9372022478413690945710) (lf 2031623)) (node (lf 32438613270563) (lf 53332287234073) (lf 14093884496544902529086) (lf 138550008840236))) (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 104466222637210) (lf 12986944728738600517712) (lf 3408201)) (node (lf 32437673631771) (lf 56630687899719) (lf 1941739) (lf 3482023)) (node (lf 1368227) (lf 132505178579145) (lf 132506789224625) (lf 123155503644696)) (node (lf 90673421238059478307602444) (lf 136904298930377) (lf 3260675) (lf 116560715481146))) (node (node (lf 5570207763) (lf 12684992669) (lf 1013430876934635680) (lf 3293521)) (node (lf 6936696433977169445004) (lf 8560262138234951729288) (lf 7315497005) (lf 3506557)) (node (lf 56628003282983) (lf 12544200349672429731860) (lf 7986798679) (lf 123155772080156)) (node (lf 16040452263) (lf 68725718605909) (lf 3293455) (lf 13893173320))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d21bdc37b092127ce1b6837e93e31ce400249ef8ace15a419884dd063127b6090806086570cac19382f8857b0a9c152806081d70a8c137825f057a03ac4af49eb84462422159c2b10566018243fc31110fd243e1a2833f0acd1a36346890f0b5927a6111806093cf0db41cd49e5869e15424f1c24d03260184054824e93c3005c00d83a893bf1c7c03044e389c607224eec5910b81175637885d50001194e376865293b7026c1cd49d987ca134401a830293af12c416f89d585de0e5c348865c91fb21642c087d88def23f437b49d384360ae2068c07101a200da4e8c4a1112e1bd24e7c4cd0b1527362cb89cb881e16a2339c673061527264c6848c938f0d4417949c5832609324e1c27b046927062b985ab0d6e12324dfc36d075e0b341c089bd9222122a4ddc40706fd26e60bc8250936f0b3424549b58b5626ce4a7837e93630f242c449af8d6a122a4d6c199119126ae26684f310bd26a62d388bd0aa1269e0c788c8843f0b7c2504213843e084c03049a58d6e122a4d1c34f134304c4233491f8b4a1ade48f86b693230efc4c8460b921e182a306c4f30b4d17ce2f9860c8bf317e4026499f85be12724cec0950471266e04b8238933313142c2499787be16224cac3e50b11264e0ca824c8c571bbc3154991869e119a336c66d0615263e45f897c931b1acc314498b895212324c4c2cd096e12524c3c3d10b152616204897c930713dc246497d877225f24c0c43708c125fe16688fa92fb0b341c2497b87a216224bcc3e30b1125de14085b6819b03340d84975899e15a2337c18f0499178618585e10cdd25ce08d80ee92e312f41a782f292df02b4128493b8b2e0a442be893b0b4d1a46382869092db0a7412f496b87e603b24b4c14704460afa4b3c26d046d192e2fe86d30c95259608c807700c1258e0548060915b22b43214217842e01824b0c4830009257e114821900c1257615585cc92b7140c4acc509063119a603b81f700c1175e2eb86690615255e28f843f0b8525561aa855092a716442d345c586da0e62034c2f100d20bba2e1c5c50ad6170a4a8c59d04ad15be2b785730b81253e37d86898dde1a224a2c0931289253628f85489297026411c494989a2161a335c66b0615251e1318238928b0a2411c4913853e244a497c43f0b81044e089825f04c2045c4974943812608e24a0c4cb0b0924fe26883df0b1510b6216893d850616d249dc5c112731c0c37a493785560ab40304935836e05640dc4933880e119a467c8cf0d7924c614e824e925f07e4030492d850216d2495c173050d24a627283f70b61249e0ba82868cb314c42e646078c0e1b4c32c49258b2213f42d349239132128246dc5970b510bfe46d83e505fd2486154824e8c6f077c31b85a6923f1b7c37e491d87b2162a48dc099047524660a583e301b5245e15485cc922b05d4474491385420182488c6b70dbe1a2a485c1931215243e35686fe921b07d408b806092170a9412546138be6184a31bc6fd0dbe18da484c21500c1241e36c86b38df21aca482c171046d179e24a86b30bce1b642a849038546097a480c26b04ca1faa47fc27d046d23f62f386a508cd0c961f288e485ff0c0417f832505b923ee1b6838091f3142c2d948f7850216ca307c6f30c1d23d639e800491e71d0400248bf88ce1a1e45f868691e3086c11287ba91df086c0ba81b091db0fdc1c448eb8e360012474c279046d0a1e1438236916b1c4445a458f87ca163a473c3d911cb13442c748e387ca0f6c41b48e18e5e204c03046b58dde1ad246fc71f00090e4604a839091bb08940db48db812a0f6c06c43cf87ca0f3c42148d9844a159a46bc7030d45047e08f80ec91ab0cac16d48d3878a1622468c15d046d233e38286d6919b0a442e048cb809a0c2c2fc86f30cd523261268251024202ca463c42d0b691aae35686aa918b0f742c548c388c6230637b88bf8df21a9245ec8a10db122ee38186d68d831bbc36048b9812a22de13e82388e071c1438148b590ee08da459c43f08c518fe377863e91630e64457c7090d2b1bbc34a488b89ca16ca2d7c88b0b5d1b962bb85a90dca22b638286f49157104c2d445af8b5e202a454c6e50aed180604b823c8bcb01342f286008bd704fc0a680608b5f22943e285af101a172c29888070e4a1ffc17385190b9e0a2c15187db0b2e08b42c088930f26060424f86bf0d86179c2f586e70c8215dc123825501360ea43aa8803113a0db440048a7810a08e2452c2a90b9d228e1e888028bdf17bc34648a18df21bda44fc8930f2522761ee85888b5f222c2e585cf0b5e21f613e85b48b5f1ffc29888070a6a1464392888109ca142c2a985570b5e1ebc15682a900c21f1444d8793058201c443e489b8b0205ac0c0848d093e226635888978e0a1af231dc7050c7522560ae8486912713342c3489181f203dc01e80e101be223e000804d0bb21bcc2fc45dd875616222edc0010bba176a446c6df0d6d222e25485871015222620e842b0631221e37c8686910b021411e488380020c2c2ed86ed0cd9220613e85b290ff0c5c21a487d836e06e40ac81a090f7165c2d345e3800217942f148798a6a173243bc171000921d63ed87df059a0df2439c15b000921c60c0849e90df160c05183b5073521b620f842f063121ae0c38521093d21a61a6840d08cd219e1fe843908c5) (ReplayFast.packedGroup 6 0x25f44b84acd8ce21902565c2db0711258e15e824d049e066c4b14ac989de1bc2563c37306ea220a562c0a1013e223a561c27b0ee12b06127839f0b9d2afe1a783bd005613cc166848b14920bd245dc5bd1176152245ec953117a152a545ca8b046d2af628c849c957708dc0b986c895732abc27e8ab7911a1bf42d34ab58af610fc2de4ab38b4e22f42a44ab1844209e41604aaf89fa1bc2556c2cd0976122a555c7b7046e05cc3694aa989f208344d44aa7909226c441f4aa58f6a26c43db48fb876223ea551c3bb080e2a542d24a9f8cc61a2a460c8ab11822a7a4f9c3b113e504ce1dd8355026624ca550c0df025603da54fc3bd069e04c449940bb880e0db42bd843f13760e6405d8462953b101c1a785a505ea198437d4a9b857a0aea54cc23702e623d254bc28f051a17b254ac6fb0d120e12549c6fb0d120df2455c59704d222aa548c52f0b952a3e0b18490951b1c4c3b988ca94db193c14b8a6d11952a2e0b988de95130b540b68490950f0a442df4a8586de0df2541c51d0b7d2a0613d82790ed929fe19b833b08bd29f628d849c94c30b0453082ba8a571b4429544f585520932273c4f509ce122433985e306e202241c04a7b90260c6253cc50b0a1e208418c4299886e172a14bc299052e17e253bc167091929d6078809894e70564126469f84660dc430f45e1845a22a21fcc3f908c5105e2f0869f082d0fbe1b783f908760fba083c105020e1702538c33d067616f2537c59d052629b629185be94d70dc44544a698f2e0c62533c70b0ce21272532c6210e11298e1408a4e94c30a9c4af498d931a06a252fc34f05ea197c3598a2694bb058c0b5823704f21efa52dc4bd13c9296628f85790b79295e273848c943b23cc2578a1c94ab120c4794a5381360942528c0e104b5293e16082bb054e084a526c849107e0db451b45d786b2175c33c4a4b859a28d651a82f094931acc32f4a478d761242522c9110919290e26e853a948305e451fc24d04a204840594a3d8f920c6251dc9070a9528e635586e0946f0eec047840906fd28d632f86b3092128ce2ce892e946302144a348c982f22322517c59d1459179e10684f7069e179a497c57b125d28b62bc851f0b7d28ae12a87668b0b132c2c24a298b02060425784a0944f12ec512c2cd0921288e13d8238944309543b24a1f8876110c4654a1d8906215250dc1bf02ad17de28c889a813b0dc404e85f68417082c01d81de92b31ec44ac87ba94330dc41bf4a1789ee26222c2c3cd0b0928560b9823694230d344654a0f8976283a500c4bf0b0d260e0b18236925724ac3664971908a0f34406486b9256237a395c02b077e25c2382c2550f511be60dd888e8de713dc44d46f182d61232377c20d0aa11bb60b589828dd716742e046e9897e1612373c05104551b7e3ca8791111d044e02b81128dbb160c43546d38e6e0012367c74500091b3638880048d971c7400246c98e5e0012361c73300091ab638a80048d431d1c002469d8e32001234cc72500091a0e39583188cff1ca400242e786820b9a326c72b00090b8e19c82e285c30ce417042e3858a0b8a170c2c505c118d6326863486171a84185404d8d42013233ec6a10cfd17d635085f480031b4c000466b8da619f2312c6ed0c49195e37686568c9f1bcc33545d98de617622f8c6f10be1044632781108107193c04140098c9e0022317c64f0c5d18e632786388c431bbc31045e98dde17a2330c6ef0cc1187e37c861e8bff1be42ff46458df219122efc6ad0bbd19de35686988ccb1ab433246158dbe1852302c6df0c09180e36f86028ceb1b7c36e46718dbe1b0a331c6df0cc51876382861c87df1c141f741578e0a055a2fbc7050bed15de37585768c431ba42bb461f8dce15da26dc6cb09b5187636484da8c2f1b3c26d46158d9a136a1f7c69d07dd0dde3418376864719d419146058cee0c8a185c6710615055e30e81568c0718840ab45ff8c3e055a088c617022117ee30a81108107181404145f78c06020a026c5ff009917c62fb804c8bdb17ec02640098be200222f4c5e90011177e2f680088003177c000489184ca22424f7c3b31401275e48789ee92cb15fc4eb411380ba044a44dc4af113521ae1d88a108ba716044354189802206220c5c01103150dde16383768a530cf42944359866e0d62295c33d0a550b5e16182d6805b003401642e380260b8a170c01305c10d5e19b835686b70cdc1ad40a7801e029a157c2af0ba519a61a286688a7f0d0c4b24039802a00e201bc015006d0dae19f836a8167005c05940b7802e02da058c017016102d600b80b4833f00640cf453b868a14ea0cec0190339068600c81a088af0d0c22b453d868a14f222cc34308b111561a1845489c70d1429f41fb83f6138a068c01501a103ee07d896a94270aa415f4a1186da028c1cc45fd8bfa0132325c2a90ba50a6e325829a8bb317640004a0f859a0bc2324c64f0c91190e3828642921b01dc48648a98e0a22a2506c4370741282e057824e94130fc42e746bd8e0a1af424e4a07802e006412549df8fba277a193c32706621592502c4dd0b99280e151825c86f70dec1be4a0188be0bac1cb4619809a04d42fb86f10c3127fe0298051056927f61a1833f08f927ee28f849e93f30c3418984348c97192c02645fd8da617f24fbc7e30fda10fc3f049f581e2)) (q (ReplayFast.packedGroup 6 0x1f8c1a78aa915171eac13c8a8a964716443f682a9122e128c1264b2196222c7c3a88587095216244d883d50fc21f7c58a89be963f16241d582870fd622741f283d107c61f7c3ed87e10fc60db443a4a9d8b0e12a42c482870fd613443ed84f3163e1f7c4db86b90bde2a743a883d107c61f843f1840715ad2a762c384d10fb60a1c3f584f309522c7c3ef89b70d7217bc1668589153a2c5a58fc89d11a61c7c4d388de963b0f644a04b1b8ab2245a58cc0b3049d26f608a824e8427050c09c82bd042521d616684b705d213cc1bc8407137a21d258bc3ab050e1fac47d83850fc2101c1e487e2873f0e7c1274b15810a023c511877089d313a42c985a69627148c28e88ca9187230c2d4494d869e12c44a64b11850e13cc3f54aa3898e129a54eca57010a08ea060c4f3059a12dc55180c115392c3e27984b713512c361e688e4961713cc1a789b712661aac35c4b0989620b7c1794b07895615e457949fb895627ea582c57b0a3e267a581c23b0472058c131848d15e31adc2d649f7913a2bc2457c1810f8605e416f83b30afe116c1c987e9050e09343f5828b05521fb44fb89dd115e0e72580c09504752bfe164848a95fb147c45e4afb850e1fac557848d11d31eac0b188e895f324844fb4af7957a0e7257ac4af10e1084e10982b8874f0d3c23240b1874e0e8409180b095e7147c24e48b1849a0944145809b1162170a343c68706f92b862cc8ae095e30b343ef4aef86da0e5a571c2ef093a225c32e4ae18b36232a569c2cb09152b460b1801d040606c2508c59b0b7923de1aa8a108a17142c47b41f78ad215840fb84e2940b132c2c749b3895a2bba496c4c70b0d222627b854a90d70f644cc44e7866216d2143c92d0fc61c7c2c384a9140a21ac3a8827d13661f9c1438ad30b661eac27288890fca131c262878f0fb608340b5802b069e09543e185510dc618bc27348898b0e0a1c4d98497111213544c5c3d90b11222650287e10afe09f414385b309ca26cc3f38587095224b43f184d10fb60d3c16f898b0fda16d420e888909ba290e2e585cd055a11524c5c51f129a233e467849c850f2814496886b0b0e0a1c3c784d11315222e12a87c2850f161c502886b0fbe09f43a887e109522b8c2da83f713e61a2c446888b050d26ce13e8a05125a21ac2c384cb15a2262e1f4858892cb0aac29d486b92ca1e3c2c389b30fca12fc3f38ae10d162234435898b09ca290a435c16b10d61eaa570c58907ba1f7c1f28a050fc224b43f18ad707ee102457049b38b120f743ef83e50fb60b344b2878f140a1f841b683ab0b0e12a42bf82df13660e5c577c6930d2e1acc331867109220bc40d284a0936725942c483e50b0e125c26a8a050fc21f6c16f857f07ba1f7c1b683ab095224b421b89f70b9614642a9849d0b621afc1fb888710e9259650287e10b120f743ef836d07ca1f6c2c383ab095224b43f184cd098e1f9c3f282cd069e15fc16f82ef12ca197421b89b313ed2bb628c85ca95d7127436286c10cee1c241cb8ae98ae22ad2143c48d0de2058c14387aa940b28144bd8750940b2b645024a4389ee23dc3d54a05910216241e687db11a61f7c2c384a91486133426387e70fca281454dc6b5136d290e49687e30f1e2b8c13e823702c618b41fb85b4940b1b6c35387db125a1f8c1a785410b120eac2c384a9092e25343f68a050ee204c42048461086e173c2e582ab148528163ee871f050616d426a841f085e2b9c18c89371409263e04781310812263a484cae715360af409c890905712b9e0a18ae584460b02571c085116d2b8649e877095b7221c349492d8b0e24b43d589b10fc22b543ef858907be1f6c56c8adb0fca131c3c7816b13161ae443e85ef07ee2b5a56cc4e5110124b63ee892d0502109c20d8ad90b652b6e256836d075e2b6c16683f715bf122c56ec91106f92b6e1d782df0afe0db416689bf09161ac435c86910cca0e6c1cb82ef05e210dc1a380bd08ee0f8c3a84ad98a0e0c6256bc36d06f21f6c1d7887495ab0f542c44ad38b6616d4283888895a316cc28185b511131f744444abd8cee1b1252ec4dd0b65295e0b888de944f198c35448d591aa0e2a4d9c897157a172a464c6210df522ae0478413136622aa433c3c5074118b616684bb12fa10064888494842f089c10b417f8952023c0bf886710ba10043d284d1098e203442b8ad10a870b341de857f05be26fc47d86850d16225c331849d0a860bba139c17504e608da200c86710ba05fc25480b90e8a209c3fd874314ae215c262880d077a00ac1668ad30c5a1ae4200868b0cc60bd44d882550fae29744c4854709cf23240d44401859a0ef40478385144e10040b684e695a7023c2f788fb15a326c44224a578346219c0bf8497132e13524b8c2e10cae19b2273c48b02ce139a433c17f0952133426587a5101a0b3404789b114ba2114248891111f505fe2c4884f15a21024098808f10ce05fc3d248bf8476093c1288159054a067a433c85d07761344406834f117e25c20bfcad110ba102409883bb011e12a441387fb0e862b4c40684c5079a215c422897114ba15fc342868b0d12225c44686a70922295c246846705a2150c1aa846310ce127c220817f11952b4e42e83bb069e263a568c409011e12a444984cb0f4a20344be82cd0d16223452e8490959f0454058497193e6) (q (ReplayFast.packedGroup 6 0xf141a788e1059a26dc4d786b90d4e199423080c305e90a6628c829888a7023c2a1439f8a8206b42c4887512920e7c10a82b9057e114c14185cf08de2cc2229c215057216242c3887504f62cc43c383d502fe20e21cfc541125a0e7c2c483ab0b0e12a456685cf0b9a10dc28c89e9101a215c3eb8a5d108a0f14229883900c205fc111878712ca0afa52ec58105be028c57b849c93d32b3455e439f80b21d142e6827d14ba14ea0d6c2a9140e0aa45ab85cf0686161c4f4839f12ca06b415f49e98b122d5c15485cf068611bc22689e914250e7e1548b310b9e0d0c1cf4b3180a6016c10a8b30873f0aa42c385cf073e06b611181ad00c2048c125439f85520afc4de85cf125a162448b853b062e0e7c22a4b63877e2d861a786f696bf26942d548b584361c6c29f45eb8a7e0ae42f582c090eb21d413188b496bb14fc15182b890eb21d45ae8766919f233c2a44b5d8eb21c4455ec27d08e724b42c488930a7e16cc2da82c105720cc42398117126e2b9c55e87db06312af6198831709ba10c42e588d308a921d6449876309e624b43b085890756161c25489490eaa21d43af834f162e1d6c469875d0afe0b7c56885a70ae2165c14382a30b9e173421b8519072e2af424e4ad189e61bd437d86fd112e198435a867509420bcc59d855102f22b4243ac4f307561d4c387875707aa26c43ad875d059a26dc1b6857f05be1ac435c86b514921a4444b85ef0df60d2c1a9839b072e12741be84e9021a148443a4b5b82c625b25a8cb510b4d235646a838c96b3005c00c82508def04c420786f696af064c158824c935b12b416686890d6a26b44be496d89e62adc59d411b849e046c4b64b55822a02ca5a9c32d0ad12d462cb8286969f09ac3bd4a33852228ca45ec4f311792d360b888ea969709d411c468d811e104c346837e9693255c11b4b47846e2d160b886a096871bec249c6b509252d0611b8b3582e223d2595cb350499255e0b886d291630db42bf843f12ae147c0bc88b0951713cc5458b3a92af147c2bd8b2b15d21b0404d8709049e0a2c4ab4b3f853a0ae259ec1710d9d21e61558878967713cc59cc4ab09192cde2bc89fa966b063c367460b8c16031a599c4dd09c52cc60a782be965f22844924ae9887e147c59586c50d8219dc3848ae907312cb61168291048d2cae255849e91ef00d40dc454591ee151430e411b823602ca594c03901b52c9e20989f29187103c46149cb8b22272a592c77906311a1e343845e95d70b7c2bd83b3087e2baa4adc82512b52c863f682690f112c4602e805f05692b5e1328258959b0d141a185ca87fb0ff421d846294af0d3c22f42538152094a328c3fd0876117a2eac5d50ca20b5a4aec53912b9282631285ec8b7310bc28485b892cb050c4b249a3844a06ca4b2c13900c11fae1e183a08fcf140c2d947e385520aec15c89bd0cd11f6e1f88a0912ca172a3e1c5cb024a17323c7c6b3155d1c7e2b885aa850f2c943e18a5704f61dc438f878f1642161c26887db1622224c3f3858907560a1c3f58ad70d4a16b437d86b5159a1f7c1ea89a30fc52c9652b827b0ee2162414387eb081e104c3f183d50fbd2b5e52b827b0ee21c7c3c78b210b0e2c442c482870fd61acc4508acd0b5a1f7c2078ad68def1bdc2d64b23834206c2590c26314af08dc38f8a570f1d2c0e1e2858a95af0f543f1453f8446085449b82bb0a7e173a566c71f0f1e12a458884d1136e1f6a545c6b712a517ae15585ea94a72b3425049f794a61a5a0cec4bf0339261e56d89f28cb30eec2038462833b14c432c84a7090607f40ce48d78b82235c23148e9878a02c20b3c4ed02ce220a462c58101460b7c4f3488b8d66122a38fc7c30e3e222a43ac3ff11951f8604385da8f871d443e189950fb51f0e3a88a8b0f1e1f0c4bc87e28f871f0c3f284c7118a1f8443a858a918b1f0c58187e48f871c7c3e1858105d20a1c3f584ad13ee261c3f083b305be23143ef840715ae23a43428243163f1a444f349f7895a133458887e7069e25ec3f083b305be27dc524c48b14920bba58bc2cd080e2c564d285ac96230a1c3f584cd09e61f9a581c3d115f7131c2c54af98d7e2a7e443837c95171d44545897b0fc12a2e54587e50b1221d614387eb07560f8c1ee87e30fbe0db443a8a010fcd27464e885a8953b0b344ea4a8b8b120f8c3f183dd0fbe0a1c3f584b505d21c7c3e1858303020b7c20388e894a719c42504439888210e446548e995ae1284457c6710d151c7e2c3858907561c7c44984cb097e1e3c3ed87e5115e1d4444e83d107c627dc3ef87e106da0b7c2bf89b313ce0e5c04d8af8915f161c38f84bf0fca132c3ed88930f1e16241d584a9005622bc3f189b107aa1f843ef82df059a2c541788a9f162d22be38f8587097e1f9426587db11261e3c2548589050e1fac45787e1078a1f7c1668b15080e25f4345888d155e23a424848af8fb60b7c2bf88af09421afc3598aaf151522be0bc8a53115d26b6248808502c608ea38fc5870952162414387eb0fce2a743c78b1f0ea22c4438f87db07be0f641e687e30fbe1f842038b03010a27cc345888d15f51c7e3f38a9d0b0e0a1c3f582e909aa2c8c38f826316411c7e5888b1f0ea2162411c8237010a058c38f87df059a26244888b168e3f1c7c46989ad11bd2c8654e878f0b0e12a414387eb1642) (ReplayFast.packedGroup 6 0xb341714b5b880e0e1231bc4fd02d618da2dbc5030b6d16f62e081f10b791b5602686d496970b0415d8229126d0d5627e83548dd30f144748b1d0dd12cbe11282c0962f23443654abf844a1e32538c4e104b929b620f85b4947b140c51e49ed802a0b0415d81f500e627b252ac4af157127be0498b4a92e305fc3c346e98dd20b9a458c3e3139d195e01780d48bcf15fc52a45c58afa29b228bc3ad11610b8e0b585e6858b12dc55f410b858a25c204ec0890139003e20385910b521bd43818ab5075a1a441b6857b087e0e5c37d868906fa1bfc35589ef125e07c42e2810b067a003c231845f00d617b432b82e3063a17c433c851f06b1144628883110a2d29562588a5494db29c45364545866e1512574c57f15d102ee1d680ba8bcf12f42f344738afe2cba161c2c308e529761db8a5c962712b458b47db862e1f6a109c27f04252b1e19e8b1288730cec21c48718b0221c2562c00f1589287e19d8a1e8d7b15fc35e4971867625c20d6c3b70359114e2558452931f0ef44c745d585861752546c2c7158d150e25885428eef1ddc54646df8e2e1b7a4d3c003134d273613489cc960b12ac58248c5875e23125abc23114350276117809c936f12b44db4b2d8afa2cb21f7c59b07dd25662838958822701440894a7981261b32283c50714f12d463d88318967b1f7418c47e9904a0c62173c01b05cd196e14387e88bc70dbc1b885e30cb619cc1708a7c966309ec5a348af86da0b7c1d782cd09420e064578380965f0ebc16f836d095a0b3424886b10d721a4433285ef07360bc41c0809b003a021406c4b2385de11741be4a9f953e197a52ac2df0d621ae43488a550cca0e6c28d82ef06962b1a58fc8970c012c2e28385b295cf1adc2d54ad184ee16d2447c025111d2af6028802f016e036a2a3c82d063115162a38544956f12b4246429f853e09840ad81c8953709f411c8251010a26ba52ac4b105be1af2517ca5510a9282e166838093d3063c4794971887e10ec4b849d387ee25f24d7c09b018d046e14e811a92730af45058060916b0a74126411b84e2046a445c49709a921d6141890890df0a044e948698962147c5754779811e2612233c40908cd1cde49c8a2e8e5f2cbc3834601895a12822ffc1c30c3917ae256821e86a30d4417a453f84861282239c2cb059e220a0d6c4ad059a23141cf849081870944090824c817f16442de4071912601c405f873d10422af442e4071818602fc43a89491126161c2c481ad10961cf44108809095217fc48a82870f76165c27e826700e221041e28835080e0d561668b5e80e3224c39e88210bfe0a1c48a87bb04ce13f43e9822d0b2e24b442985810b120eac2c384a9103e1cec3fb82df01461c540c28ab70916123416582cf02c62b1c03881c304f61e0c20785ab0dea190c44b825704821282061c0bf10ea252444985870b1224b44d881ad101212a41d583d510a621043e98915106a23143dd82cd0d2613f444540c184c609d45a840bf818616241d58587095224b42a08875129206b427980c107aa26c41aa84730a7e17ac40e8813017e205a29fc7390e5e02fc39944738ffe1c942f540bf936e15fc2a182df0d6202fc58f435584c613cc13c827b04da0a1c2cb83550b2e13cc2d384f30df62a6c3e5882f0f6620cc3f8872d102218021aac801100611843ba40c18b1213cc1d58587095224b406087fd0e461fbc3ff8725100e20143e289150bfe1ebc143859704ce169c4b686f50e021bec37f816302d205bc44b86130d6a1aac2e9848b00e209ec3ba840f02621bdc43483551122023c04385d480e324b4482853f0ef20b040298071164503062c384a9125a030440d87cf10921cdc48a87b70bfe0a1c239877f04f62b9c3bc45ff84da2d72239c26b0b02165c1168472830b08b42c08185037e05a425085ff0d7d1c561cd85778cee15da26dc51b0386136a300c2df045a165c2c084f30dea1bec44b88a90d6a128424e8b3b0916061428d816f05962b1a239c73510321fd427985a712da1bd437d816902de225c45486b5136e122c41882cb11a620f416f8a7d158d030627985890756161c254892d069e21bc060826304f61dbc3c08581162e1dec13688d3050e1df42cb82df15a2169a060c0c1035f241432640c18b120eac23984f310de24b42c380c10f021c5429f877905820ae40298071120a0a8c0d082870362165c1338b5a818311cc57387790e7206bc15182870b2e099c060896d0e5e058c30041af89520aec15c8129035e2c2c11a80970e5d1de649b853f057111ce279886f08e60a1c2cb80c1116a204c3d88779012e05d44e148b593d222d44d78a5385820ae4155896493d3005400c88ef0e3526be48a876c90df2d84131826904d60a1c239c2a3159a22d415c446186da104c04789b4873f19dc35c40c38b120eac2c384a9125a150443a8949035a0e7c14582ab055a0a8c14380c30e86209c3fd87451052203442b87d7126e08b4031822308c21e1c0bf883911a60f54422884f05be028c239801d0cce05e459e81b08ccf1604529824688e704c41a780a305be1604584865d0cce18ec34888970be6091c437839d0ba6031c0c2837508820234447446184f62b9a061c5890756161c2548541159a09f423985b50b66005400c804f0e4a0fdc272833111de144c18b84dd0b9610dc23484550e6e)))) (q (q (ReplayFast.packedGroup 6 0x2aba13bc277046d235e21f88d687f310ec1fc4ac186ea01f41cd438186da0b341c08b04956b12c45794a6382e21b22530c2cd15ba1242433c50310cd251616689b28a8f1e141ee877a885f10bc2a3411d802a2512077c0ef023a03fa529c59711510ea621f8aee86f7115c1d4433f859a1acc443837b12f902b6056833e949f014408b803901a9292e2d988609473003c40649fb8f36003c3cc49f982e223ca4f6c90511e527ae171874c856725a4159402d85e201a401649e396ce23ca19fc33f04a1265e0a3813b00c1261e58d82be92cb23ec2c4496390ca15f43eb495f8f7a143428287e8889f113c2e540ab81ae0374055802f00c10ace5ac82b30729253e4a783ad0772200a4a7c82f076620024a2c03100c123f647e85790afa1f4249cc4c709a20b9a49bc7690af61d7218ac315109124c620f842f0fd1244e2158318921b0be4484c2d90631241e0cc8a3e91f70aa4560421384261baa43ac80f09a21e9a3f1c91716b21f8a436c0b900e1219e20f8318905b16043e948298efa15fc3c04825904a1e4c256879e904b12ec2578806904315fc420481d8afe1e6a40dc57f1079205e3da857f0f71015602a886c902701544f647ff80aa27aa3eec05514a51f2602a8b4a8f63015443a479780aa24e23acc0551211084e02a82128e1b01544b246eb80aa293a326c05512c5085e02a82168c970154530461580aa298a18cc05506310af602a82bc8937015448642b380aa0aca24cc055126d03ae02a80ea872b01544f1434580aa257a1a1c0551225018602a806081df03fc08083f301dd0d0625b84f315650cfe0cc88f2862b120c36942af90aa133442941af936e241c2a4405d8a3a185202ac05d105206bc02a40bb86da072a02ec82500aa261c05d881b1362205c49f87ff062a017456a881309e62c1444c89b68177017418a805506820cfc2c8851f055e205c4348ab50ffe1c1c26886b30176204c1ec82f9059213cc255848a8177164402e83150a3e0abc40b8ab50e1a1aac33b8707110e21a43ff8055067e0db41d6840701760df43ac82c913b10abe1a0834307420d041a188671026164418a805d079a1ffc27982ae862b0154496881c80ab01543cb4313806e06c2186c2df072d0a7e1e883a2853713e42d341c9853e097a0b0c18113f5015602a8824814312e455c405f82ba05da02ac29b0eb209543e4864b0142206c4d8881705361d6412a87c915aa05843ff802b00ba12f402a8129061901560d1805d0a82017c02a8345039208aa186cad510260b342bd83b706260c541868145164a023c47d86850d1e1a2c38185f30cc6031c178809b072a093c498828b0dd61f721a2c33f068611ec160827d04f627e214dc0a112f2206a0b0c0a1132e206a050c0a10f9209543ac8161132a1ffa0b0c161113a204a0b0c97b102e05844c341cb859a13cc1be81c7929e16920b0c36d00ba0d3c1d98313062a0c3421f82e3059a1ec43438409164a1934065c0931385028602e834106861624050881710ce0f3440987ff05c607243d840a1930e16242c3805d01961ffc1ec84c50142204a065c43f0726161c2548589019601741a782e90756116c1898315061a1d641f481c912961ec4592820d09ee04c42a88a39074d032e02e834f087e16241d58313062a0c3444e881306da0b343438409080e2c944a288288143145c40e405d904a028440d805d0eb20f8c065405d904220941a2833f00ba158426587ff097e2074050881b1362205c16f84cd0f2e159411087b102d612a401583b715aa292c40940a1904220941a2833f00ba158426687970aca08843d8816b097e207426587ff040612a41a08343159a1d641df802b0142205c4338813059a124435886bb0d721c0c317866503520bc40bc8181093612643e48161116a20b412687dd051616742df40a1959a1d64410833f00ba0d14412856504421ec42b084cb0ffe12fc40e84cd0f2e12a412a87c902c220b405081c71051028621f82550f920b7c2bf802b077e05ac55781cb0d621aec35c8ab915d61a44381862f0cca099c5b2839d125e00a4050829a959b20944108345067e01742b084bf103a2b34416857909961ffc2668797113a162440983ab07a2205c588c2cd06da10fc16f89b3072d1c9e13b8238866b05d411a429b8e4e0cd414d49fd84e216ca4a5c097144519360b9864c921f09f44a5464b82c220b2304c0931445071e02e888082c30d0c1a2864a80bb017441240cb829627f202ec1c702c213944108315061a072428a85870ab612fc265881d0ffe243c13e85890756068c1a0805d068608dc11c817702b2094406582c10eb202cc094802b10ce2a6c40986090d6626da487c7c90626017413e82c1057209543ac814101da2b341308b10839309e448781c892470b7c49189b6921f125c18a8895046d0abe203821d923e26da0e3c8210f2e071c10e8825099a243a0e5c313062a0d0c18683450b2e164459e82af1059072640e84830c99071e3cb81af062a0c3428a41af84fa06ba0b0c05f062a071c0b081c8838f072c0e3864c930f2b3441641cb80be0c540b081ca8dbb261c36e4a3b94762ce20b6c4b902da0b5424a4b67833209325b2c1ef03ce06a25b0c85b09e621825aec591125d286625c84bb10111256279849489cf139c2d940298052271a044c089143128ee28f8a3a85c7) (ReplayFast.packedGroup 6 0xf3452687608df3161c25484cb055f0d5440340d984fa098c39c88570df2036415783c5144d0abe06c876111ce201c2c582af164e2e4c3c046f990ae098c3cf826d04f609e43f287810f721be444e87608df31be42c984f90df62d8c35a8807123a12a455746f9881e165c4298b1d151a201a34fc6fb0d6a1a7a363c259115a169a34fc4f3170512262cb86b3110e122434f816680bb16740e1805c8b27103c2c9462f950e2b3210fc2c10572051c1a141038b3a09644a880df01c21be2067ca35123e227450288010f321f0c41d8a011066040c2c4897907a220c4417821f10722d74383870b0d66060457387cb01a6033c45f421f84fa0b040698238820708843d987990f8620ec50288010976040c131827d1072164455c410384520864470813b0206015c11087b304061e643e1883b140a200432582bb0f960d0c09087df165216740c0857902d612ec39687f110220eac1f183d1106220bc10f843f05be2d2c5968655030a1b1c36280a50a4e18bc33281a90052223a3e1ca05100216242c383d1097e20bc41989870f962d2c35f86b3163e2b9c11482190ab21f0c4704b1f8276051c43c88e095cf0b04558827d0f662b3441c49878b120aa412780cf130d2b3e0a382c08e5f1cbc5ae4a8d963e2a1e27e8ae6923f227441a4641959a13f448f438d85ee0e3210fc6410ce2087a51ac89d1469299e1ba8373151a0b0c5bc4a35912620d244cc5eb11322ada32aca670b8d03260648ace8c6b0b5c0e286350ca90b661c482d916310c8627f81df0642123a34ac59d150d17ee16f8a348883110406f839d0d2a17ea0fbc35f03ed2e9635388b293a717bc4e985b48d6f1adc56649a5934a16925d1c34f1551164e27c826b0b5913b62c984ed0b49194e329867a968701c43cc45c186ce159a084c29504b204242e0467389fa2d0a2dfc673147d07ae149825703d616fa5d0c30f062e144a5cfc3c507112d96098840f04ca13f42cb85ab0e02184c31c820b112208160dd820503b12c9618783170a2924464888b80963f12ec55745c3802e2c921a9c34b06a6170a36ac33d0daa14a2581cb1f0cb902c61e280b116052c9e2798b6294c720c41e2883c92b317342e784370a32297213ac275046e266c53145078a0e256428187ba923716cc0b18b648563023c593419f849e0944158819f02b2246a4bac36712e9219e5ce85b2880b10144334b9d89be0c62228c4510b9d1bb625986ec9737132c2c34b998d76123a339c673033d03be03780ee95b722bc404417d86de0dfa0b2c16502fa2d5a398c40901ed097e19d825e8cd72e0456d8b7a87eb20543354217842e13342b4425f86722bbc40a411f84be173c1fa811e8cd71fcc39888ca8c2319ac3084b7596ea1f3a3c8c7f911261e425cbc843172b224c3cd4a858f821ef4038878a892308c40df895082cf2a14248816709152c662428318950b0ffc54249f182b228fa459c3b51165244e48985b482bb05744f84673947e016c0fe8b188adf167406f84430ade2b5a270c4e104c1140612a876e89e3140427886729727025c46a42db85b60e3a1adc5f10cf20d6a5c8cb59144d2e3e12a87ce971b2e343cf84bd100d2e3625884b30f252e2e04d817915e52e260bc8b3688cb0cdc19c8464944f269c002446588ca289c1794a3d84ea266a4f1c7b9120e23aa125c2550f95065e0cb824a9273278c42a47e78a1228f2058c939016110ae2da842b083a1f9c18c4b85802600442504b7989f6122a57ac4f3170902b605688548bc70db42f14a47811a291a530c20d16f1248e2568a6089d715fc49144db89d6136a570c58115e90ea61d683a88bc715b42f145c38b862b8229fc57f0a7d291e1678a46947712ac51d421f8afe087a1c0c3af070106be25881ae8e1715fc3854af38afe2bca527c121149d248e256892289b7167c26d43a98af60ea25a5c583169505862bc8160915f15fc4574b7b8afe2dea2f5c57f0bd5281e13d8b168caf051c32b433584fa2412197c27906690b6e19782da872b281c1ca4a8f89be121a4edc36d059a25fc4dc80850d622a3c11d497f86da25fc34289b985be1a444ed89b8970f24444db4b85859a2e0e25b848a97030ebc4bf4b7f8c4a06220a9c15303150a163c5828502e705cc11b4b7989662de2523c03d02de008c0048a4696fb2ddc11d45e18bc21bd24dcc897137218025bdc36d075e0c32442c163110922be25688ae917b147c25588bc96f305ac27b8a3a96ef27e43d146f1895e1bc25a6c15911e505ce0b9817582ea2d320b9c1730f152dd611b824d16e70564369417382e61a725a1c2cd168616925b8c15d0da52cf63d08b3d0ed527b64f687a2867f12ec19f45b9851216e25b7c28904720a244828a7883db07b424f486785a20e122dcc5b90b6a219c2d9459b8b3610ec2e04859901e163c42c461f88261dfa06cc3dd01b114fe16f84ad0c3e1c5435f853e96db241434c4b6b920a1ab25b4c9050d912d9e4fc82348b870cf419d85c296cb13944c4470b8e1619c410fc4b5043d295e21f83b314ad2a7e25b82cd153e0bba570cac715c216fa2c7c4c50b1d244e20e8912969706042f54b3d8b6a139c2d9841f0a0629a243bc2cd0f5d036606c803515ed036604a80d90476005c43b4b25802a036257bc09511a92bce2f583b305be2bda56ec7b50f5e21a43dd4acd895e)) (q (ReplayFast.packedGroup 6 0x1c640fbc1f70e660c6c18041f793621d02076c807003102fe00c80bf06520cb43a0801b002a0f7c17d4019817e0ca41968311061e1d0438e805900ae006c00a80030da603b400c872505f60bf41d583cd09a2132c262873308aa1c6439e80bb0a76028c0c08ae90b961a8200cc0030da60a7c39e80ed0e3a1d04027805900ae006447080bf06620cb45cf873306be1ce41bd81f686bf02e43a0871d000609544348719058b01c4350429f8e3a0a7c076401981da1c7400c873d053f20fc0fb4019817e000c36980ed00321d141a7898f0d5a0a0c27340198a82006400a85a3058a1444477871883ef095438c40ed80061b4c3a0871101da1c640fb86c905360f44399829f0e4a0db41af873d097602fc27283910e8a143c171871a87230b341dc840715bd0d7e1dc84bb017e1394284850d0e8a1c6c20382cd02d610041be429f817e0ca41968741003600541f282fa83ef02fc19683310e820f741c840ed817e0ca4196874113b21c9441f873d06220c3c02c801b003207dc3a0883f06220c3c02c829b06f60a7a05fc0bf0e321d0407689490e4906b62c3874081db06b4187805706be115439980bf0e32000c36980ed062201641d1837b0a76172a1d1c73d0e82016400d80190e8e14f443483a283ef14f40fb83a395461ce21afc74106be1c441e8829a86f724b43a0435f8e820d7c05f886d0e310d7e0d6830f00ae006c00b837a835b1d044d880bf0e3203b439e8733035a0c6e56a8740835b1d0400186c906020eac1ef83e30d9a002e38e80a30e4a1d0400c80150e421ca4005892d11de02ec38d81ad059a13dc0b781690bce26da180c0030d921d0438e8015002e246449f858d0d9a1c9426380bb0a8606b4042808f02c6270c35640bf8e8202fc42a871105360f941e887250e82005c00a8919061e015c22a873300061b4c44e86c901da1cf42e782a311be0bfc440874485ff0db41d684070b2e072a14fc53b07a2290a0cec2a30b9902fe076873d061e1d040ce80bf0e721314392800310ae1d043a38057002a000c00b89190da6115c1a789e10e6610fc1d9829b07ba1b2416682e306da1a1c47583f7080e25dc3a2429b8b121d0205fc71d0e8e15f43a0805900ae013c00d80150006005c28f818110aa1c4448c81f70da6115c39283e507462cdc39986c1087e1c2414d80bf13be27f43a2419d81da1cf402c83110a7a0c3c00d80190006129c05d819d0e4a215c0fbc7470e82015c00d80150006005c48c86d308ae21a414f8732833b006c3a0871d002a005c12a82ff0e2103b63a0871d000603b441f871909761c941af830107ca2122076c05900ae013c07688e10e82227443940ed8e8203b4500873881db03b43a0849703ee1c940ce883f0e321c740c0830f00ae006c00b88af0e6626c41bd41f78622132c0fb419d810a20fc38c80030e3a21243a3883f0e321c740c08741000615f400a80171232170c36983d10e660b7c4fb83a881db0c6c18787410e3a08fc02b801b0e421ca4005800310661b4c41f8719033a02ec2c0818110a61c94439889d0d920ee43dc858911021ab407683d10e8a104c3f2873311be0db44578b4b09d6248c04884890d7d21ce001883f0e32215e424871c90ab095438e4853907e1c6438e874100062814424c2550d9920fe3a084cd0032005446e48338e82201c38c88b100e10c063a0801b002a132c18048078e821c7412a89790e211f9613689028fa30ffc0be47b98282005400b809301a91e7e27985488533275414c8ae28e3b2d6438e478182462ca206cc59701b114ae10084e289d30a04585440b880e236a1fdc3fb09d2254c2d6840b0c9e14aa14ec29d04b91c2e137876102861c341a1870a8ec30aec1608229068516561b38053099e159c599897489c30a0c2d943fb8b2a0fec2d2429b8b3a233206cc26705350276070809c817702ec3e880bb01b209b43f2827d10ae165c13c87b904f61e041318849081e138442a858707ca2274254880706aa20ca270c58910a902ee3b080d904c609f442b826d0fca165c05d885304f21ee427c84e110aa09ec3c0879f1092162456a83ab08c220ca3cfc4e101b209e43dc827d10ae02ec42984f904da1f942cb827b0f02098c5b183b5100e1184419898b10a9138605d885301b209f442b827b0f0209b43f2883f10aa2a9c27088d303921d8441988c1100d02ee3cf884901761d843e8c97910a91f0e20983548f3f02ec3b080d904da1f9413e88570b2e09e43dc827b0f02098c2078855140a201c2c483dd1066161c254835489c325ec41f40bb90aa02ec3e8825511261e7a13bc911142d07261e6858881f71c9c13b82a101f613840e4412f825e03e226ac5890b0e0f9426a470b84320ae20bdc17b14351c1e20489a08df321cc4b3456f85820aec15387fe855f1a245d240bb817621520aec16b16c902ee05d80d982ba08da05dc0bb1092036456a883281b3162406c827b0f01036605d884904c60eac1f183c90ec220fc047836d04da09f413c87e510ae1ee42cb84130df226d427c88528177098c22d80d9106609b413d827d04f21f943c088570f72165c204856f1126214c2c986fb0d120abc1d58707100e23043b083d1017620fa157c58b11ca12a4157456f8b2e1c2c2c44295852a15ba385c79f0812116c37c88530b261bec3448707100e2e345d1470787ca) (q (ReplayFast.packedGroup 6 0xf4c05d43df87be02ea251c4a304991be61b68a9c8dd70cf419c83370952133440f86d389e6233a366c33d06720cdc25682cd15c5197619c8337005612d4179865d112e1a5619c833d093906560ca8a3e8d0709e411c40cd86d6064c066890a8cdb12c453e8601093a19b40f78b7e8437086c13c82b882e7073413c8172823f133c47b40d390f2034c08f465382e2064424489a285af0c7416b865306ad02ee05d884c8c8308b4529461f85fe0ae40a380ea8c2b09b410f431590f20daa069c29b01a5030634184d68177030411b83150ebe03044ce883116921e7430a81630da6250c11c8a150efe02143db841304d613f41c188050176190430f4383859a12ec24786b90d6a17bc37d871f07050306369848301821e7436683150ebe03043ce895704760254418861501261dfc209826310620c543af8615064a13cc402868395e226da060c3150ebe030444e883081830c543af89950c3e18542798263100a26dc35a86fb018216b230fc3150ebe212c502897b100a20f440d84b5113a20c41d7861f13b61f3a30fc3150ebe25ec40d883d1096281440286150e6a1fd440c83af03020b7c25a8b4b128a13ac45782cd0d7e13ec56088870d662a240b340c18182187a320c541062a13543af43158d2a20c434183150c2a1bac2c886f915561a544188683062a18543758591159a1ad437d864108261dfc492861504ce298432d84c31095190632086148df31be430a46eb862a1a0c34a88310c2a214436486eb0df3098c13d82790efe1edc209862e8dd7214434186eb05522e3a375c25516e91b262cb865b03f709b40f0c2370546280c15c85cd02b607840fd41c78826071c15846958d921a0e3ce83150d061a54366c89310951a0e05c86828d930de42c48a63062a0f6440283c501722e3c364861504f21edc27e816b14822262364c23716e628fa34ac51f0c2a13cc2bc85910e6a20643ce8b4904c609b413c88bd12a625b414387b7041e081c37a8169112e1c0c59b8a2d0d2a29640c4810f14111a0e03888508cd305ac50b465584fa08dc0bb890f02b2234c51f464d89be16ca2b9c5730c9704ec02c4615909e09f45b882368bcf13a4489445181d6114402745958922006a29bc537171209322b9c1f705720a941b5456f820e0afa159c2a90565074e0ea81d30a950e7e16f857f13ce0e7c4db42938b3a0a4c2938654804f009c4e3453b966a259a03bc2bb03e6045403b804e8a230734288452b90b6033c3b14003800615ba109c0030425130e001870a8937000c3b0449980061be210fc003043d085e00182168723000c29d436b8006265a055c00301550d1600187fe8687000c3ee42ff80061f2217dc0030f610b160018796857b000c3ac429b80061c3214cc0030dd508d600184c283ef000c32541ad80061852083c0030579040e001849a81d7000c24c40d3800603aa030c0030cd10166001834480af000c1a1404f8006018200dc26502050066221810708c500160018004802b15cc2ba89b48017101c25b82cd09e60e442b889a4800700543a0800301a6002c369852b035a134434c834f00321c7411f805900ae013c00d81f70b76147c43486c311d223840d784e509e613dc36788eb13fa0ad443741f78e82000c00a82c501a7000c00586d3002a14ac3a081ad09a21a641a7801909521c742c0805900ae013c14d83ab07a20f7436188e110d20b7c166836d05321a8200cc0150e82121c0d640158006005434e87410e3a227442440178d7e1b145bd88870cca2c8a00ac003002e1b3400a86990d3a07dc001804f00b2015c47080150d320a6c3a0800307a21b0c1b682cd00161b4c1dc84bb00321c743dc86ad08120df4342868b0d12225c44686750d4e2d2c27188f5069e295c35083010d06034c16082bb04060a8c32d82ff0d9e16cc2da84e507e22bb42a640d38006002c369834f077204a40698933046a246c36740158e8200641f282dd002907de00180170d9a013c02c805711c21a7400586d30f721ab420480030976098c136827d04f2196c36788eb0b2e0d5200bc0030b29005600587410032013c00d80150b1a0bec265836a80171d0438e8003002e0f8c366800b04aa1a72005c7410006005c1f186cd009e016402b83d511c20f7c1e486c30756002c2954017802e07dc295459590aa1a7200bc71d00061a743a08017002a2464424452b907e1cf224bc4970a55163e24b859489ab125c26a40bb8b1e02ea2dfc4970b7d067e24b819e8b87266405d453d892e2a3a29dc961017514e648380ba8a6f264c05d4533892e2092298c497102d14b624b88288a1f125c47e44e3940202ea26bcafb0175134e4ae80ba8993125c3ed44c790d602ea262c92d0175130e32680ba8337066c05d4191832202ea0ccc19901750b9617280ba898314cc05d44a3894602ea25fc5390175129e29b80ba894b14b405d4483890602ea0cac1950175122626180ba890f131c05d4481899202ea22bc49709ad100626280ba8747130405d41a1892e06821bdc53101750d7e25280ba8653125c44a431b892e121a180c48101750b9e24b84e2853f125c26940ed892e0b9a05fc4bf0175006600c883f01da1c6200cc0bf00321d04001873d053e0eac1f183d507921b3436487330602002c38c4301800600643a083e310ad0bf6196833107110a7e39e801901da) (ReplayFast.packedGroup 6 0x262081c587099a1e642a0805902060aec0fb828b0f96033c284c2550eb5040e081813b022a1d6c127824a88d7161c266879904da130c24d823908d6016409d809888d709b430a8b3f08d5085e2c3854110f2085c1b580cf05160afc2ac85cc842f132c10b875b0a1214361f485888a1313343cc8965049511ae125875a842f21e410b8509088e14343d9846b0c9d142643c82170b9e15540758509029a2ac210bc5410bfa173c14580eb055a0aa406783690f961d6c10b82550f3117f62268059009e05341b485fd0ac9193e43c81cd0a1215542268059009e05341b485670bfb172415f45558b9e2a442e580eb14f615540a6833108f51426592850b0f66161c235c5fd107211ac2a985090a06172c2238a7a8bfb132c40084cd0f3202fc56686b1112e1c6c41785eb169616c60bc84f50f9511ae2d985b1084e106c53d852f1522173423582b70ac91436286850514f507e60fc804e8bf3133c38c45f1812a035a195c5970c5d0b7613d814503ed01261b183a3078e0b942f6804908fe0cac16e45ed829a04fc38442d985b200120dac2e50fd60e8c0da45e581c2021c07b45e384d6178c42f8b1d1126203c3d388d30b12138c42383d509fa05ac12a840f151a22643ec859702f222d43f645e38bc6262c40745e389f209ac5b1871e847b09f411e45dd8bb60ce22ebc36d075e0dfa023c0470cd91656023859487f7011c1fd458b808e299a082c04702090576023815c8037011c00d4573808e175a20bc047082d059e023816689e3011c278456b808e220a1adc04706b5153e02385e28587011c1614521808e2b12259c047152d0a5e0238296890f011c465430b808e0c2a232c0470c9d0fd602385e48683011c2fe433d808e17e2026c04700990cee02385f08673011c2f64337808e2242184c36108fd0c1e0a6810680b7016c37343058ae607da17cc24509410bce25c88770f5e00ac52f42078a42081c2a74047808e208a12fc365029a02ea025c171031e19bc0618107068a00cc0d8404985ca0f1c17c40478bba121c2c384a908ca1ff419d88110966209c19c8337067a1e54023840714fe1a8c35386910cc2097c179897b00561d5a023c587095211943fe8309060e0c140258049008e0d0438d83f4890f161c25484650ffa121c2c485dd07920d0440a44878ada15ac23287fd0966209c19d8811080e0ee453f86a5110e22842d48a31137511960e488150b0e12a42658401103e15fc36943418966209c19d881106720cdc37c82cd0afe292427184f3103d0cf619d88110d9a131219dc8230b0e0d043ab87210e661ff4386881507660cec41184b3104e0cf419c83370952121c3ca802b0cba0bcc05f8661103e1b6c3cf4341913a208a19dc7330ffa208c1848307060a012c02480470682098c4ce87570e5219fc1fa83c509ae1e5401587330ffa1c84411899d0eae0efc1848307060a012c02480470676162c4cd84a90eee04c4232467f933a0e4c2c187c70a7219fa394c82306120c1c182804b0092011c394434190460c2418383050096012402383410e5315fc46983f486831ccc3fe83410e52207a1a0c56b0966209c19e833706811ca62718822836b0d8c1e9844505ca0c044864191832206d2392c41906311c86411871f87aa1622369c4b3104e0cf419c83370da501e623c807908ed1c3646988228cef109c38644b3896619dc411871b8792162234ac553089d12ce25983350cfd12ce3ca84b30cee0ce44118695103e25ec0e487570ffa1cac33086db067a0cdc56c85488d2b208c33b85850ffa0ce419b858911a60eac40882cd15b22922259c677072212d425988230ffa161440f46778e6a20541c8857f0e361c8434a86c50cee1c94408871f0e52207c411833b067a13443fe8869105622743ab8a5d0f8e1ce613e87e28e6b0e4438f8729111620541c8857f0e361c8434a86c50cee1c9440887339316208a394c8230e421c6c1c888150afe1a5436286770e4a204438f84cb099a1ff43ca83b30cba22743ab472586760ce41d68aee8e4312a438fc58710451c6e411871b10291c761f185888e370e442bf858907560f7c1ea87fd0d9a204238cc3630ad11be619d8339066e1be2388c12905811c3620d83188847108c2da470b88ee11fc08c814d0e13013c02c84c10acd1bae1f0814b08fd165613285948d8f15fc4dc44418afe25fa096c12d08810a4e2bf82928c33165c36341eb8b3a07aa082c1050c3104262ce810882f705a40bd44878dd6121a069c2a301a5009e1df8026861b15fc186447d8af22ad222dc11713790f9e22d83e6829f116c0a7443388b610ca218c45b08610fae22d83ea87d3116c1f4445588b6115205dc47d017511ee23d80ba88f311e405d447788ee02ea23fc47f017505260a480ba829b053405d413d827a02ea09fc13f0175111622280ba8837106c05d4419883202ea0a5c14b017511be23780ba87830f0405d43cb879602ea1e3c3c701750f861f080ba88eb11d405d436986d202ea238c47101750d961b280ba86c70d8c05d446d88da02ea235c46b0175112e22580ba889b113405d4447888e02ea224c44901750d861b080ba8843108405d4427884e02ea1aec35d0175109621280ba885310a405d446988d202ea1ebc3d70175108e21180ba87c70f8c05d43c9879202ea1eac3d5017505160a280ba87a7))))) (q (q (q (ReplayFast.packedGroup 6 0xcb43d9800b0f5e0f941b941a5865a1ecc3df874d05f61e2c3de87bb06e60eac1f183d107ca101c3da87af06da21dc1be86850d16225c3318587017e0b7c2f58923034a283a1cac36d0f5e21dc57c8b4a86e716243de432d8e9a22743de42fb8f7a131419287af095a22743d98877112625ec2c487bb0f6a0eac1f1800b05be0db41a787bf153e24a452442b787be170a00bc58112f628143da87af05be12d42c4889d07560f8c3d982cd145226cc1b6801684a700f401d81b9845a06e2128c5250386185c3248950847709fc15f40378f4627a401b40c387820e8204dc73701b100de5bb803680970ec427e8460806f23cc3d180c3145e094c0d8801d11fe21840d984f50eca012c45a824d04a2269c01b865b013601d448a87bd04ce08dc13d87850f7a202c43088630b2212a414f87c3106e08ec0428485092e159428a8331065a0e241d583c1056704c430589ca81871e8c1a289e90185094e00187a2849312bc376816b1319064e07180df090d063e2e485ae82e30b2c27f8a4881b716841b98714819b052c1eb80dc805f12b4512400382e2094c0c780030d86064c066802f01b6094c0c783d111e508561e788a31015000e0668193005e035404280db04a605e41c88003028e0f8c10a88af1015085601780cd0326036c00183d700b906e6248801a835720244578834805f094c066802f035615ba0a3c03507c2036a001c3910326033400182630566051c0dc8035064a036c1ed8215057e089442f8835001e23fc42e4215820e0adc2c7885a8373051c1c9819304a605e4066800307220854124828b020e0adc017865701b606e404283e7099a2b6c06742498326093a10ac24904a5064e12981930429094e06680030bfa0d1415b8252849322744f44215815209244b4804e828f0e4c1598391028e2274192894f042a20ec407834f00160a74432840905f61e2210ac8690a2e20020a3c0cd042a0afc0a38106842b03340018223056e0e52066c2150199051e1c882b310c621a44058035028e088c4b481b10492036c28b88e28cbb0fc422a45fd83620334017856e827b052409e804e8bc705241b280ba8b630f4c2b0c36308fd0c3e187836108f6049422c4509866a1ab21ccc3630ac102961ba80a5073113863ad8751147a1d22269c26d022512661368ac2842b08541b5406b80d6118a22dc03507b603720b8c171000910be19a800480d701ac22f438b82960afa1adc0030bfa04fc1a282b8863b281c3b742a189a60daa14ec36d05be2a7a130c36b01b9097612e8261054225aa139c2550fb104362708503021a24f211ec50309c1043620f842e81832cc40868865018209cc0b9c26d09320a72060c7ed0f1203043b48b210b2e05cc43185890e36161c11e805d0756211c4d5846082e7068c1ad831d02e61f021adc85f1126218a18ec0c10ed2164c27c86fb16c61a24407886301821da44738b0d10760ac442342eb87820e2a139c86305d620ec11ec58904e6219443e8387168a08f2139cb310f12224c42f858907aa068c18e80c10ed2178c59387c104e62c82175c2eb07561624431431d90ea161a175c2eb059a203c4a4886285d70c74432827d05d61a2c44681a30b6613944318587098a26dc43a414f93fe053a18ec31d10c6068c449858710be002c43a431d863a1a4c06087690fb2218c085871b098a203c462884685d703041758768863b03043b4888705d72cc43c4808f070a0fdc209887d10c90a6e0a580dc821b09f45a340c18182218a065c10d03de0d6a060cb45168e098c14d8325101e20ec065827d04f2224c3c488650f82217c20984fd00160f8c060429b968a2c0213ac41f1279092e13681f7167e116c02c40d384da034a02ec05d106d07ee09f844b0175017e133887a80bb040c02e883904fa0a6c0fd805f046d07ee02e824a821713441ef858c80bb20dc14d87b3106a13dc0fd883b0b2209d43ef826701b21bd437d86fd112e1c0c35a80a10f321314255851f15162bf45838a5909160174559816f041e0bac18e810b05ad02861338591014109d641a81fb107620dc4b381630a120a6c3d984c504ea2d3c545450985361ecc41a883703f620ec2c385b1100212a42c489670b2213dc3cc817702b222d43e5865d069e0f8c284465d841a26a4135877b13de14222d8c4d1080229843cc41fb8b6207ec3ef45b1906e161c364883505361ecc13385b109a210043cc816b12d916c614d87b304ce20dc2c384a90b120eac364883509ee1cb43f888010b620d3c06c8ab313522aa437a86fb03ce080c10787990d221ad42628b3b0a3605bc0b4848b05960c34417897b0eb62c9c3bd834384f60d0a186c58b08720c322d8c29b0f6620dc41a85b1041a1e642c483e300e116c641b858907c61d6c2c3829b0f662d0c40084a9106a05ac015865d035209542d8465d82d613dc4e4411385720aec08983448c9f0d1415f45fd820e0534001455581c2038c2b5446b85720aec09f834481df05040498343057603bc07541f990fa220427381e58a260c5c21841e3858201b60f281e300da045c0fc429b84f22aea13fc13f029a013a125c83904fa2da210bc3690175084e13f82128207085c41d8587095213343cc846b0fbe1674081826304f209f43d98ab91071040e2c384cd0f32150408182b905820a2c067875b0496026615282390536) (ReplayFast.packedGroup 6 0x142c00b456f94c20e422a8c87d04fa193433b454f8e3e1d6a298c3df12810d9e1b183a30bd90c0e2c4876483cf15440f3854880630d9c0188302887b0d8c21e41378682186c09b452d87962bda294c4990471148614885c68a13040c41a45078522099c39744bd86c61baa252c591026210fc1da88c2894312943f444858b2213f42d542bd8b0e134440684cd10ba000c3b382bd0f0e05fc41c84c50e3e21a443288a5086e0aa44908b8b04990af613d82bc88cb2004203880c80e7005c50a8698807301cc01c445b926a068222ac279142a001221ec13d017510b6116829112a10ffe5818a0e87cf101c2d241cb859a164427981ca879f165c2f0430d89e6279214bc2cf0a4108861108016840f0db416684bb05be15fc1e741cb8d3e169209dc05102761e020c4c5d9052d05562c8840702d619ca023c2890311009e0d187730f0a14243c384f30b2e009c085871b098a1dd43be84ab0a5a0b7c38f877b09d60b344db83af06da1ac4524839f039622a444b834b07fe09140aa8046804f14243c3859709e61e143b9871307ce2dac1318a810c1a1bd437d86fd0d22225c33086b50cea161c2c4898b113a131446984a907561dd43a4852d12da1df4245834f05be05bc0b482cb040e29f4013830c87cf1dec00583e687f7139427b85b30502005a1f3c9490ee90ea616682d10a9d0e8638f877a81370a4404d402d8cc619c401641f189de13fc23241ed88762842077c1f103d900b6077802d0bea189a0f7cb850c0212740f78a1f0a521b54368843d08c90e56132859d15ae12442aa4373841e2552196c42d00b90bee01b87d4845f08bc2e542e585ca283214dc3e105350bd620789a084c302540188260856b025422d42898c4a0ce2117c5cd024a1152104ca8902cd07d61178a6a83cb0aec0f282b880ef01dc15c41e5827e01620e3c3c1071103be24e84a103de0622063c9670cb5005e00b80b9038e0de406387bb05121ef407781f5033f132c28640ef84121e2c06387bb0f7a005c05c81c709c60a2407787bf080e0eec1bc85850f5e00ac0f287a9049626b43d586fb056a03c4098808f04d21de44e5868f0f8217cc4d7819e856b071c06387bb002e02e4104878b03ca1ea41bc88eb15020a8611b81f70423026453941c7818e1eec3de82a10f66031c3dd87bd038e2c743d741c7838e031c3dd87bd09c614c414480170f6a03bc3df82df096a09543d4824b04221eac207813104d2165c15a824d02f2274215ac289002e0ed414582a911ae1f02104c7bd018e224c3dd41c791a61ef2063c0c70f5e1ef417a87b504120ad41448017076a03bc3df84f306da071c34688ab0b22098c32d81e10f810bd606387af03921ef215ac98b0f650826104878b002e1c14108ca81002e02e415a82368413031c3d789490f79031e00b828901de1efc3de80c70f16002c3d984c511a602e42a082e915ba2a12063c2f505d221dc17d82f50f7a12f400b802b05120d3c1df80ef0f7e1eb43d9832d11a61abc35286a70d521ed42f986b31142198433a8b0909e629dc16789e50a92080c104821107f614841318711018d0bee3de84bd002e00ac144834f077e03bc3df87ad010a0bec3d9832d11a61a9435386a90f6a22843308675161213cc4f285490412251c1fd42f5897a005c0158289069e0efc07787bf05ea197c33088870d4e0cb43838b5b1502229a196c0ef0f7e0a243d98373081e0cb21b9c7b30512005c4c88131065b1db4540899a85e709f43bc868b111a260c01740ef8f7a0bcc4c587bd04fa03bc17985b509ce16cc1448431062e2e6c28942f381de09f43de82890f5e0bcc2a085890b6616d42738513062e10c41c3823885e703bc3b6827d0f7a0a2400b87bb09c616cc2da84e50a0e10743d98b870ef103be13e87bd0512005c196878b01de1ebc1df88b7010a025c3d9823702c60bcc3dd84e3005e274c35c432d866a23aa077c0170f7a07243da832d0f52028c14483b504fa161c26584010f76060457480ef0f810cb600b80b911fe0ad64f888ea85130dcc14482b50f161ef41e487b507aa1ecc1ef87af002e13142a182fb810a023c5408238856b0a243de83df0792150400b80b9034609543d485871116278a144c289154a1ef2144c7bb0f7a0a24150c78b099a07d2144c7bb0f7a005c27181f5099607943d787a9076e162416e83d50eda1ecc047844083eb161c3de41e584aa005a0d2ca131636161a077c5b509ce16cc20f8b5109ba17342e5805b824a197200bc7bd07521ea43a682fb0f16016c00b84e280b70cb43a687bd034a016c3e08587132a0e8417d888b054203bc13e81f881df0a0c15d82a301dd016e1d483a10f7a0694196874d05f61ecc144897b0f6a0eb43d4878b00b607942718a05072907963d9897b0f6a0db42be81e50f5616741168a651465079656889fd0662079202dc5bb0506050415d82c103ea16d42d9841f0a0e150402d80fb05690ea61d087bd034a0cb43d9874d05f61e2c2c4858712f60eac1f287b50f5e0db41d480bf0f7621dc1a783e7087e0a2434343e7834a1ce43e0428987ee10242da82890ed90ea64bd87b506da16241f287af0b0e12a41d5853105be0ea43e08877079f25145bd84370b961464571849d08ba2be21d4c7af0f6a0b7c298894507510e863a6871d0f7906963de874d0e3a1ef43a681a50f7e)) (q (ReplayFast.packedGroup 6 0x21e4069865b0b0e138c2c4889305d214642ac8207022e234c1e4838111f608ee08183550fad045e1a18881002e034c32d85870952224c17483ad0e3e08ec08b810305520bfc02ac05506d6098c4b882af0a010eb600b80d30cb6161c25484e3112606941d48b970f4a1dac16f86c909fa099c20786bd0dea16aa1d4c017048a099c1d442078686034c32d8587095216241d584e311260ba444e871d12f6187c081835506d6081c42243a9802e09140f186c9081e18ba1d3c5590b0d0bbe01786b90cca1ac434882cd05be11cc1d7836d16f60f8c177845d124506de22d81b6870325ec11f86e90206161438d84e30b0e034c299865b06aa0d0c1d3838112e201521aac533002e1b2420382670c5e0d543c9438191021a540d64055802e1d243aa805504ca0e021d3c533002e098c13e836b04aa1d243aa8381855e1d9a1b5c27d04c6005c3d287930ed60abe36487c2829f21e40a741a592422d540d2407f80fe0dda14cc0cb0f410a16098828480d315fc0344285855e27ca134c2d50751091651587d683c714043a4416791421acc2798aff02cd072e16f836d059a0df43428691112e1b1c45489e70bd609143a741678b2e09a447685aa804b12ec166818116960b7c27588af0d7e0ffc4a284fb1582221c359802502cd01b6036858880e71d5412a879280db0f541f18279075a1c6c1fd807300da1b0a039c3df04f201ca036c29903c60214036836b074e21f420d842714d101b602e806d09c613140f782850ed61e9420981ca80db01745c0868b111a09e41c089b7005e07bc2728163044207e403681e483c709e41d683c900ba02140d181e3094615443b3874f14f21d2420985d70d0a225c02e8b4b0396138c0f744a38792068c0f18279075a095436541e384f20eb40f1429981821e9c2c4871b04f20f8c1d6876904e6078e14c85bf03c628fa24ec2730ed1119e42e845591ea09f4468401788aa005a0e6c1cd174101b6036801687f71a0c00b43cd839a195210dc21b002d0eb650a8016874f13a400b439b839a2c92197c32f002d0dae493801685330a6400b435b91de005a022c1cd00890cb60e68514863f07342894177839a05da020c1cd0081010e0e680428457073411542f98a0a005a13cc279002d07be41a885d02b207bc42f885b0b0e0be42c8840701961e840aa84fd1012169435b840083df20d442e8159080e216c2c386c903de005c18f826304ce078432d431f8952032c3d0862f06aa1004404415990b620d438d884106da0c7c3e9858907560f8c3b181730cb6056413d88ab0f05056642d858907c61c6c11b8a3f02b223d218fc36b0ec6032c12a87a085f3005c0f7c2791531078e0cd827e822709b430a81130446015a0d5ca950b55032e038885a810f21f413e84c9035901a616f83ad06da101c16684ad06fa1a1434586890d22225c331888d0df62dec03482ef136e13b418f81ee80e30f3404387630e3a01c404383a70f06104c3b180030fa60de4262832512f620b44048841129e0db416f82cd095a248c1be81630d0a259c34888970cb60e6c17c8a52810f01c41d38783098a023c1bc873b010e217420981e30e36042c420882110120ec41b689f3035619ac16f82cd095a1a1434589bf0d22225c33184fb0736127403480cb05dd078e043885d00e20e9c3c184c5129220243bc868b111a00bc4db816309ca13f400b88f1043609e40f1408780e20e9c3c184c5010e1a14348832d05e62524404432d84fa01c4262871b02160d6c4208809118a1f4a043c071074e1e0c262808f010e1c6c085884117022022043c08f08120bcc4f9832c80e301c429d865a80e3142446980710fa6000c5c8408384660384043837501061a6c1cd40718a120fec42f889d00e10fee1d387830a12234c42082910a560f3413484a50e3d0f3642e833511e90e9e13d8b4086d71c7442d434187be1622196c8090392210218ac59915050a0607d87668427155412d41f99562005a0b0c27d062a0bfa0a7c36b057d04d61fa8680822f21e413f40fb81f621f420e80550ec903ee13e84e710cd015609a8755023616242c380fb0ec621f42a8875b022e01545b784e913d61d2a08bc11b0b12161c07d827d0aa2045c0d64135823616242c380fb0ec604d4200411784fa16cc4958ba081f709f42d9887d0aa223e42dc855b0996154c0d682b905820fa408b80fb089e053a09ac27d0aa215040b0874b16de04d20b0c5410b0e046c3a7827d0b66139443e85510346222c0e488ff02c62ce4358889702c22b843b48519099208ba0d6c87d09ce10c209ac91503f1046e2a88765079a138c3b185890b0e128c3b484010eaa0d3c26883a709520eac3a5870f0ea60fec0d6875b065a234c3a4875d023624dc21f87510b3a22ec28e85230426005c106826506821b5c37186d90dc2190c38186390d661aac14a820b064204d2109c2810bcd06b62a8834f13120b8c35c80170d56084c0d687490252119a251c2a90946245a1e6c3cd0eca134428585b90ca905c61a48170872f15dc1cb43cd8eca16242c3876309a2222c1e683d90eb609f43ae85510fc6145c3b444d18eca1344038876889a31d9444987630aa216242c384c509a2147c3aa834f10d21d741e2875b07f606ba2d7c20d11110e9e0b188fe868313dc3774135869e0d0450f84870c360e9c32881348b1f) (q (ReplayFast.packedGroup 6 0x164425285a910061c0437d86ff11a6184c34486ab0a120eec04784050112196438383f90e6203e4221806506b218440744073881e04c4391802d139a129437a87010df61bfc40186430e06184c34486ab11a614241dd8a37011e101438385750ada2a8407c806506b207ac09a404b8e36012a036c71f0205012e0258145000e09ec16e8b2f00e62c5a025c77510060024008880f0b22001c3aa85410b120f542848011002e004e135804a8023004c008853100da1f14003889300e501b600885310026203400480070eaa15042c488930e3e0f24284806d01321dd2036c145050610a453681e50b6e0c3c18c40138b1200442a0800707aa0f24284801301a601b42a880cf8ece21143d287d7011e2e043428691118a1312036c0d300220f2403680ce81a7004c2a0801107aa142400380d301d6046c3b340eb83460262069c0110aa2001c12240138022001c00980d300da0912069c55105ba1e1a067c845057a1e92036c0110aa1004e00885510f0e1e940a2827b165d004600880130206162443e8387116d004e009806c8023004c008806d91261e92008c8930a82004c036827d09c6004443e83f7167a0bcc04780990f261e342c2879b087e1b72036c013000e224c3a54013800e0a04009806d11a6161440680cf0eea0a0c0038255063a23fc0fb82110d31033e0d1800701e2033c00b406d8026068c003801700da03c42c384cb101a033e12a83cd0f8902660788017000e161c1e6817e80db004c003806d033e161a03bc255063901b64a58b1d0ee9004e0d1800705d20efc00b801300da01dc13e8099118e02961e681e281330ba4003850c80ef1e1c2c4894b07d101b600b816b09c600ac00388d302060954017831d0d7617cc036878704f60a84367406d800e09f40fb812901322a6c035c077049d004e27180f10026234c2c3810305e625c2009c0f109c6005c25d81a30022001c009865b00d60f343fd8845087e0b7c149802985be12ec01583bf034616fc51f815102f217ac57986c50cca0bc4014829680d7138c003824504fa0bcc21581028027068c125826d12ce0914568817702b60972008c00910ca224c004810d0b1e1e9c0038769001f0f34139400d880e164421f800f125e118c03585bd04d60412003c893140a001c11f80090a820044006801b0cb6004c4b1880d01a61e944328291019e03ac2714013805a005c4bd801309c500b61338016802715042cb84fd00260a4428380cf1626200a009c009101e1e9c00982cd0976101c5af401b84da045c10f822900ad003644e8011000e138c29985410a1225ec004827d001a1e6c3d38793087e19ac44282ee801b09f400b85410a12138c4bd894f0b020024006818102d6006c40787ef100610fc1b6887d0b66139c1fb84e50a060c64246889b15be0fb435886b90a4a0b5416886910bde02941bf856b010a2d5c39382868037005c4bd84e3001208bc423816b005e1ae42f786bb0c721ac432187f304fa21f42d984e707ee1394281892312fa0c642ba808504ea1c9c3be865b012205ec13282910416006a008c3e3000e08fc004814b0b1a02fc008838b05822274016836913fe02ec23f84c304e20fc443f8435092e0c9a016c3e30b1a00441c5814b005a001c11f8b2912f602da003c0090a82001c1f18a05139e163425480bf00220e2c14580cf0242041c3e2878d00da1c6c11787cc8243001c1f18a050296273c2c68011071600b40048369017611fc1f8897b08b100b60288121165100460a580590abe04ec05d400789c602e40048541002204b432d8a05029e1f6428787c50f1a167425689cf07560f741e885090f9a0b341b6843f05be0bbc5bd866b072e001c34b82310059053e0048003060a22744bd87a704c627ec13e87a4825b00441368305157e087a08bc2bb0c96087a075c3b31621004e44e8102802300242c4889d07ca0f442c3805d0952004440782150f8a0c14131827d1471004600480170022211c3e68155060a09f40694011845e005a006c013001a00441ff872281a725ec422405585f20c62011c4b5133d002601183a7001201545cd889e80ab2e6c0d1800900aa034c3e280eb04aa1d52075c0230012063c0a740d38552053c0d2405580120e044b287c48047002448b85cd055a03ac02c80550f8a008c1b48567099a002438e807280ab132c2e040238b9a0ab402c828b033a196c2e5891700121504449834309c62e6c3e287930702197443e880d07520d54067400980aa21e422882290046172c22784470012058410340238b0e154c08b40098012015443c845104520d0c069865b09c6162417481a507d20ea420e887c8013138c02a887908a208a41a1806307da005c069865b0b0e12a42c483ab11261e445cb87170e961dac40e82df047606943c68185045a028c4ac8083051604b433381870dbe0cf404682cf02de008c01e81f100122e6211dc05510f2114411483430b0e12a444982e90e3e09fc081836b05fd08be0b582ee80ab005c069865b0b0e12a42c4889305d221e411d85530ab6245c2e58343055e08bc1f1871f04fe11a408182ff10fa0152157c5870476156c2a9891701a6196c271858911260ba4469897b07920e04081831d0e9e1f9c1aa817e8477034c32d84e311260ba44408117122e173415680eb00b215941b4822f11a60e0411d41179102) (ReplayFast.packedGroup 6 0x320dcc265037109161328252847b167c128409f800e1352041c09f010508ee106824884670ebc14e4231876211820e4c3b9067d06d620481c8809306d4024418f800e063a0c9c59f0325008e2bf8022845f12e42d7422787c210f210fc3af073d05ee118817a843b0eec383407d844e01f2108c3e10bc507a6003895e82a707a40a94209800e256a038c00700e1081e4058007101107de39f80070e7507c6223800e815f02bc22583a483c71d94003876283c31fe400387f680d701ac12641d186c22d4a096c22d05221bec323826304f209ec242842d004e105409641cb89ca13f452541c9811e04c407c406780ce0d420d7c8c90b4d06b6224800e834f08940a7401183d6004412c412f845a094c097859482af05ac0df823114ee055c0d381d8834b0ce424385db038608cc52841018202009a0cfcacd145d06761fb8484833322d40cc88f2831f10242038027031e21820c9c4ef0bfd063e11e8283126216d20c1c1f7060e07920bbc26d14e10586133865a82b7286400384bb1015055620f802680af09b402b4151866a1a6209ec26d0575045600385690aca115c26040c9837e070c2b540b5822a032417580b4815704f41e580aa80430b342ce81d109fe0e5409a80910042177a0a7c14b0581051611285f8827713bc246413584ae2b5c0dd8192825b070c1ca41298f46001c14c4097812e009a08dc2670815041608288d10d3904163d181050f32046c4c5879282371e8c00b8007053209f43d284f904f6009c082879904c6001c14c889d02361c7a090c4f9127610fc38f411b96c61d2a08bc27b004d043602c838a8013165c32386fb04ae09642d581bb01c6037c004410584c61e8c0038017053209f43d284f9020a09ec136871b004e196c3cd84130b2e16ac37d868905621c743a54105820a1e4c13187a3000e09f43d28017053213e420385ad0df61a2413d8027132a1d2c15881c90f3504163d1800704fa1e940058298820711540f740d79026035a075c1cf08861512074c51f035d039e40688691089034e21280268183083427c8a5a817f0f4c1b38560810f0514013400f90c6003c0438768801f003c431801701821e9c003885f02d61c6c2c4871f108e0f7c41d880f04ee02140478a23004d003e05c8863002e03043d380bf01e2161c069800f10c9034e003885f04d6164c59386fb101e1ad45668400817f009c13d88d10d41021e38e8087014b1824013408781e2005c003808710ca09f44ce85b3039a06b2043c017000e217c2c986fb0dfa1ad433a801701821e9c003885f041a12e4566830d10b101f626785c080af015c0f2405380a60982039c3c305b101b6246848b02de05a42ea406983320012025c653000900b627e8278804f1e140038783004e1dac034802d0f1201b4025877b0b0e222c0e489950efa1d2412a85170edd01b60348027000e161c0368588805b01a401380070b0e1624016806d87be222a016c02d0f0e1624034800700da1dd41ec808680db001c2c3802700d20ba4445406980961dec01687870b0e10043ba80270ed6001c3c1801705c61c74052404b913a1d2400b802d0f0e009c3b58255079a0c72016c0070f06009c3b58017005a29843c4816b16761ad437d80d90ee212640f0402d804e1dac00b816b000e1e0c25c820d0b0e10043ba802d0e9200ac02581a902f2095418e817309ea0a1c05087888097009c3b580070f0612e400b820d0c5218ac35986db0cd20c341d0402d8b12001c3c1871d0016151a013c0070f06009c24c8b6a805312dc3c940258306180a008c0e70c1e0cf2004c3f509e1001e004871b0052001c2a0800911a6142400880730096224c3a58155002d002600380290ea6012c17480110a821d74004802506f20fa42c68069017d00960258007005201cc00888930e96138c25a80170b222ae4016826b09c1002601480070a9e00a400388930e96002449b875d002201cc2c8804b09c612d416f836d075e1d4c38782cd004a25143a789e708821b1c0e5807d0d0a1ac420882088053034c081894b002201b4074840f01a6040c469804b09c612b403980070efa10fc57585270052224c3b540298ee61df401481e281d3004400b84fd01a6040c46984e3009601cc03685910b4a1bec37f86b50d562adc566816312ce196c01680e9025204c4075822512961daa075c2c1057e09ec145872f0ef903a6069810311a601cc03688b31729034e271801100e601b42c8804b080e005c27e821c80db01b42c3804b059a02fc26684a9077a00440398591002e1c6c27e89b70d621ae434886650132034c3cd876b118a0b7450340d380560954178831d05be0b743be405780ae053424d409984d61f0a039c04b0a82001c004876900e61c7c28483bd059a161c25484cd017e1e9c01580170e3605ac2fd884680e7161c008854100e6234c28484070012001c3b4804b099a1e9c00b84fd02d618b4042808f14461e22039c009000e012c00880730206224c3d3849d002e252c12587890cb62c842078597151901ce00488470096001c3b483bf00220ba41bc8407059a0db41f4837d139e163434587a7017e198c01582df141d012e5cd804a80cb09ac252404b8022150400387550012203c02580650eea130c32d802d002e09ec27189250df61ad45668b6d0f250196032826b002d0196039840f0262)))) (q (q (ReplayFast.packedGroup 6 0x160c051873f0ff2018c21b880b00f6032c0bb84ad0a7e0b7c5238375030a0e7433385d90d36061c19e812b01be044203dc9f90a8223cc241815f053e06ca022c14d07560edc4058365006611fc03d8421008903f638f805d0026045a06ec84300e21c7c08584c50306017440184ab013102de027803904f2089a05ac281007202d4327814b08de0c0a05ac039050202d400b84fd035a0984027865b04ce165c0548227016e1d943ae874f0e3e042c3ad875501a3087c26240b7829a051c55e83d707c620dc421880b06da0b3410b8413022d02a60a683ab157a02a43ae40b584ba0a8c32740a9829a0eac55e87650e3e042c3ad83af0ea9022e08b82ba80a3070c09a404388420c2201cc043016a1e8c430801704d600e415087d502e6196c2cb8a5504ba01a41264039802e02d4430808b0eca052c1eb80510faa097415f824d0be202540f980a901ba047401c40518eca0f5c0a587a302d608fc2f88095143a037400e878f0c5203440d48051030203f2028c14b07ae17c402880530a5a02da07ec04f034103460a58203041a0afc42d8275009e02dc0d68148812f0f0404b842108321fa413d80d0816b1c7c0454097835a0b7405a84788117010c04b87a310c220dc209808b011e03f40b584fd04d60e0c40582550faa09740b9824d0cb6165c009862f1086066c0d683c704be0b1207ec043012e1e8c4308837011609e403580d784aa1f52045c4130e7e1fe400b876502d613f4135814b143a270406b865b0b2e16ac31786f50e021bec32186130c721ad41058a890276123c16881350516022c49c87d4811705ec14784b3051a04dc2ed808b066d035e130813c812f010c003801700ba041438e871b03de05ac2c4858709ee12e41d583df012e05fc0ad409781fa1d544018a450561010e043801701ae034c08b809702020b6c1e9847f06ca0d7402140d781ae045c035831c81af005c11f81ff0f46288408b80870126060c06b82bb149e00e409241ff80ba045c0438007020a1c7438d81ef03060aec2c4804f07be01bc0ff825502b507fe25c816b04aa1d743aa8277054a02140ff42a184aa1e8a10bca930b55051e05b81468293052410b424386c60a842fc40fd882602642b880fc843f087c12184ea854b0db41d780fd89fa03f20adc5510ecd00a60ad802905310a8e12e89c504fd0a86056847685370d8c1d182cf015a1c2a0fec08704ba0afc0fe834482ef0894244817684e3013c149424f84c20a4a06ac2a310f9009e0a0810101aa009c0aa8972845709d40278059159d035e0a583e101ae0a6a091c095056a048a029c3db00a508a608b814105760b0413a805882ef093c2b3836902ed01ae12e806a844f053457242218446013a0e6c27d002e001c078c87d0b66139c0e680f0843309f4211871d05dd07fe1fb810083fb0a0414b4177809e05da0fcc34905d507a62b585550b422b5a0f2c28d09661f8419b41b990b612dc40541a182ee0a4c15f8271045505de127829282eb025c11c412387ae2352086c29103720b4c09a40fd859a2b7a061c1ad018503460d6800e819b09840bb405588320cc4086805481770d8c2a8814b07c2041c05d80fd07e201644fa89d7012a0e3406640ad81a2154c2ab80ad0aa20cc426e8175036607fc09181e50342093a0f2c4dd0aa6155c2a88175036607fc150835e8343057c0d04175865a05d2068c4df015a0cc42a8822503ca09fc23a856701a20cb40fe821a83cb154419681f88307021c08b82c0809f09d4139804e824f133c1b188d8824b037406a83cb016d048e05681a3000e00da086c55109be0cb207ec14b01760fc409185f113e902b600387a30aa221840c1833107ee052c056823f0036005c32d81610b2e041c07e83f108d227d42f881230c5e02dc024852c820f052c08b81e505820864092805881fb052c198855101fa27d41eb809501760d8c46a40fd8aa20e6c00b40ad8296001c2a8886109ca0fdc3ea830504c603f412e8107054a16441b480ad044e02ec40583d7106e16ac37d86b5155902b62a8800710c203f412e8591054e0c1413183f707e207a414e862f015903f6182826302961544003886106620fdc1c5810d044208a42ae80a901fa0a042c8862f046903f605d812707ae03f41f989f48307154400382f305fa1e8c12a81830fa90bf600387648307060c1cd827885f3097414b42f386622e72178c0070f46001c12a87d5022e060a068c4cf065a0cbc068835a824b04941138093149d08c6430884303c61644118416182c22182177ca75116d0bae27f840d007e0b2c30242e784fa10aa171c27d13d90b761e081ad07490b3e1d18398857b0b7c1db82f0855f03642c982ad812e14a2155c2fd159502f627b89b70d72199416684b1077a0b7c2a182ab017a0bc2155c4f7043d0aa628c800e81e303c421840ff81e210ca022c0f1008901060788040804f03fc01342a38852009a09cc139004d050e0a1802682830504013426f84de009a049c093004d03f607e8026854316ec173429d8b761162007c5cb001d0a5e2e7800e8527173400742838ba2003a140c44d001d09ee253800e84eb0ab400742738556003a138c4bf001d0986151800e84bb0aa400742538a6a003a128c52f001d093e1bd800e84931724007413584ca04d2090c26702410026133800882cf12ac0b3400d8af6) (q (ReplayFast.packedGroup 6 0x1c3c3b385890b26103c4a483ab0dfa1bfc3aa86750d560d3c00581f906e615240f3845f00ba146c21c88d30eb900b60168104809f160425584f704ce03642cb822d162a1bd44b688a9112e05a4134402d822e00b41118345009e04e415d4037804e000c0028541000e078c43084fd006e0184033865b04c2092c01985f7052501862a0811700d609540194037820a00dc02dc65b04c2134a01bc007000a000c2a081e3004e218408282fb044a00b4037883704d6103c09884fd0b2e16ac38086130bca160437a86410dfe1aac37d86b50dfa07dc0f0805b006e202c2568a47156e07e424581690592000403080630a320c9c038831701fd01c62a081e103ee001c430826b081e13f42cb85ab0dea04c438086130bca12b452386fd03f21bec35a8ab702d2018c28c86ff0d560cb42b2834705e9018e44b8643045a16040c9849f048207a201bc005020a08940168131099e018c128803680df09ac207813109fa165c2d587010c26179437f86ab0df61a2437a854103ee07841dd808f00121f445ad81b5080a2a8410382d50076018c06480450a321874146848680c70894267807d0ace013c1a38981050501861c4838f07d602141c980f701c60dda02dc225005a001c2a08005077e0ed41038843099e00dc188831701fe01ca01bc3290636057c4d1402d822e0ae41608143009d009e13e806b0006001407d8027034601dc01680f1006e035a029c85b006f161c2c483d9111500b613e806b004e2204272887d0a82082401983f10552226a013c42f02090076130826f049e0a5c15d82b902320182007c5b30b6a05541044003800a009c00780030346027c4058861159a1ad436d80c110b608a400d80670cb5000e0828005004e003c00e8299000600dc2c0802d069e160425584f70226196c11680531202016c00585970b26103c02e896d13522acc37286f50dfa22740b4816f039e146c163864303f21cfc109405b869e218444e897b00ba2114204823280a7050408b82bb04420b02016c80b101a22742c4811300ba0854143811b06da0f3a00ec541000e08a400d820710c209ac207865b09fa165c2d586fb0d6a2adc4db816316020172007c0050b46220443e827d0662003c016831f019a014c45c80f1003a119a029c00f05c500b611582b90c960aea007c27d10fa0014003802d001d00de17d87c50fae227400587ca804f016c27b8995006e00143d1816b004e218459d86b50df6164c02f80930a51009e01b89950f46016c2a08005110209f4273802d063e033400e80f100a609c200ec27d00d61f540c0814101260aec160823b009e01bc00e802680b700dc02d8995000a1e8c42d801b0cb6019c430827d00c60c143ea406784ca103c1954063806e26543d1888110fa09f4272820911360fc428c822b0505016e4ca822910b500de0d1805b053212ac27b8005006e0c9400187d50ff21cfc2c082e310c2164c37a86fb112e1ad459c848b02c605a4580883704d21904063405b806a000c11284cf036e24d4129853d0ac500de1928117006d014606d856a80831de4166868f0d16184c446802f0916075c0ea81b4807f0b3420489b715be1ac435d86b90d6a15c41b783710c8618e42f78985012200fc064825b04ae010407a80df01de05a40ed8067034900fe01f8349064501060ee80f504b500e61348a36806f024c5b3400f8526003c4bd805a80671f5400387d2800b1544002402d8b66139c26e831e800b00e4002886100e21c7c08588390e362034422802d03fa000c26284530ecd00b601688610e36042c406871f1072068c019871d019d00ce043808a805b218438d810b101a1c7c41c81a304ba09d40278033068a033c0c14009811e104c1de82cd035500160048005052d002601c81a3000a010417d873f0ff20a2c1308275009e196c1a28063029a165c116802d006e210c0518583044e098c0c1827909fa004c41b8051048e05e403a83f7084200242d587250d6a1bd426c8643026a01e41e9825e80f3202c18084ad15a501d623d807500f101ee12b82590376054c06f828880f327e40d840518b2e18f431f86450012095c20a8050806f02e4031865b0346010401b82fb0e7e1fe41138263030609e402288370782030c12f80ed012d011627e822d0b2e023c20980090b561a2437a87010dfe190c04e861304ae096455081bf038606ec19b8135067a03cc16885d9070a05bc06285de805b098432d8597009e053401c8275068a068c0028041006e1d940a7821104c6202c022884301522af41eb883706da0b3403c8413005a085a03cc275068a060a022c039000a01040278211101609d41a2814f04c6098432d859704e60f2c055814900f2032c5b083f70b561bec35a8af5012a20da020c2f9052e1c6c1308275009e196c1a282270b2e010400b80fd01b9010638d8033021601c4279871f0eba1d6c3aa80d10e9d00ce0a683e31579001605a803905020d140f88033057e021c13f814d08da11bc2388589043627e403d80450a2201040c68004808306c40d982f7008200141998b1880f702e4002818d062501161298126806702d414081ad00720d140d1828b04c2013c124865b0b2e02dc11380dd01fa0bec0518583045a060c009883713f2011403d83d300fa00cc1c880cb0362059c0bc863d048d01ee2cb8281068a060c0d182fb045a) (ReplayFast.packedGroup 6 0xe42007c003000e05ac00084f7041a28ec51740098006000400e80090216041453082b68013000c0048001004e2984050865b001e0c7403488b4801f003c0134023800212ac001851f09ee1ac436b86f50045007600080030ade0074012c9490209004621d801080472cec0e98952803b00040018009003a009c05082ac803b000400480030b2213dc41b83e70df61ad400e802189722aba00ec003000213dc0048591106e0f9c39f87f905f628bc00dc0030afa1bf433a86fb0d6a1bd438188970002164427b851f09562cec52c85d30a9615240f680ea801f0294510400980060004004800f020a005653084010b0d003e08b8905085e1b3a004c001000615bc013400785c62182000c007001e00040ac871f10b5001e010801b000e012c082800904aa00cc05c853911e5002600a8001000e002441b802100960414007801d04d6081c001859100460fdc546402387820aac565830906c204fc13f805902290086007801d04d6001c0048837002a081c0fb80010036000c2c88579095a0084082845704aa00ac566862f00661ac435c83f70806092c44b86650cb605940128843076e0b7c15e80230106149416140258782071c56580af00b20742010c01d001e0054103801b095a291c001857904d6001c004883703ee07842c884fd0002068c17d89ed00ae196c1168291025a08f435a8621156e122c0b482c90596162c1ca88430c86071c37a819c80130054103801b0006003c2c884fd003a09ac00440158002001c010883707a600541b380bf0536010c20c84a0802b003c0008007004220dc012826b002a04141e98363003602e4001859109fa168c31783f70b6211dc09f827f00b200a414e839b0aca23cc05985190402226c0cb803280530d8c1e98477088a0b62012c08701a616c2010c00106c6006c05c80070006003c2c884fd0b4600741358413046216ac02483c703f61bd42bc862f00b21c0c09482fb0486049c21b80570a32148432d401d8002006c17882250305006e00080070eca052c00e801b106e0f5c0218af7017612f200dc001003a041c003800f020a28740b585a30036058432d81f703c2000c2c884fd0826121431789c10dea1c0437d86430c721ad41058ac9091e0b24166802f101600cc1f083a3006208d200ec0010296001c00e8123106d0076000801d040e069c08b8007001e168c00d8161000613f420984850df61ad44db8036803b12f40568144802b00042a8800306c6049c0a2805507a60e6c26e85b108ee242409f81c70539003e00085510039000600181e103ee00840f1800110b60a64065816b001e04c400a85a309fa1644135840f004a07bc4e5862f0cb61c0437d86ff098e09b411c86130d6a1aac1038029010a00ac1df813b14ee123c07b82b307fa020416140158002119a007c001022e119c2d1817503dd000601081e303ee07840018007001e1644016826b081e00043178015006600940cc865a804b000c13589250e0218e427e816b04161bec35a86130dea1c0c321840f0262055c14a85e502ba02342ec82050679005601081e304aa0006001800f005a09ac49287010c261bd438186430042078c032840f0262001c0fb81e105f615f400a89ed04da196c14885e50b36091424880f9011a000403f8640802b000c2be800f005a09ac49286ff0d561bec34487010c261bd438186fd081e00840f181310b2213f40fb81e10776023c00481b5043a0fe40448019002a101401e803b06b215cc33d86790bb60cec0b481c1004900b60038117005a05d441b402d805a000c007859109fa001c1f386fb0d6a067a01bc65311e500b60038027822e27b2007c021003a09f417382ef001d0086010885b113a040a010c0a5004200740168026805f0434001402d84d6000c2c88007143a2ae2013c12900420074052826b0722089427e8007004e20dc04a8b7c804f001c589880b16ee047a010c0a5000e07dc0f0800304fa0b8c1c8802702d6006c1828579095e063c32d803304ca08b4148802d077200bc0e486b10d721afc32f864310e200fc21682450a4a0082016c0b905c606040018291045a09942ce8579005a1ac431d8643112e07d4454824704b228a41b680df05c2181c053402d85c609f40e586f0804f216c21588368007000c00b401d90c2001c42e4005845a01ec1234003872200140018027006e00b40d18039003a01043b388610b0e1624445817f07b20172020c6b70b2500760028003004e00dc016811700d60c7412a801c8073014c0f7401d83c61d9c27b8acd003a1ad432d86fb00bd00b614c810500b600e40358105005a018413280630b0e16244a483ab009e01040288b270f8900e6016810500c204c425584f704c609b432d80630b0e16244a483ab009e01040288593081e2c9c2cb86f712da1bd438086fb0e460d340b488970c261a2435a85e5091600e403640518fae0974595404f8ff62c9c3f74041845a16044a484ab09ee010402e88d3009e164c59385970dee06bc37d872310060d341ba86b500d9013e116858109561d0c406884501460b7c0c2804f0106291c0b88050809f136c3608a7c808312ac204804102fe1c8c0274063826212ac27b87f90e7e218417d8593081e165c11686f50e021bf44b688970c2619d40b4816f0ba617941b981e50bb2186406f833c80c312ac27b87650ea6))) (q (ReplayFast.packedGroup 5 0x1aac37d86890dea1c0c00287ef0e460414003857d0036135c1d58019001a1d540998089001e196c4b3826d0472058c0428493080a05f416a8ac70b8a18740de81c10bb9003e00084f7000616441f386ff0d5604cc2be86f50e06190c133893b045a007c1488010801b0eac05c800d0429002600380090e3e000400381050012131438e815b0e36017400980bd001e2112009c00700120014406800f84320352004c105000e13140018005000e0414004800111a6003c43480e7066a1b0a004c105000a0174004800f82a22032004c001020a001c1a784c5000213dc0748002800f000c000800f0012028432d826d000e1f5411b8b4d1169001e0018001001e0024050865b000e09b44ce8a2080130004001800f0b220014405854103721cfc3fc84f705f615f44f6802704c609b44a9865b0dea1bec148822d0c861c0c35a861904ae124418a810903d60384071835305862c3c0e78494800f0004001800714c228ba003c001000a202c41b8007000616442a081b90132009a003c39110c200144058837059a00042a081b90ff2000c27b851f136e1ac435c86b5112e17bc36d847d166e2c144a681791086001c10686f30a9a1f541a582ed116a196c0c9827d047202144b78a0b070a0bbc1b78416800b00144c580090002000c009859104d6183437d86b5004200940024013800a000c0008015000a0d040018005001226540828b0d039a20e43b388450812023c142400580120ba400084f70006003c2c8826b0c1a1c0437d86fd0c721ad433a801306f200140b5820d0972028453b822f0c6e0764564848f0642148c01e8634800b004c1bc800f00061644000800904d6183438086390dea1c0c321863b0e7e1fe417484f70f460bec2be801d07a600a44f6802b04da1d9432d8291045a2b5c5378245092200b4070884301460014596820f0316077c311816f0bb100a600185910002183437d86b509ee147c255896d117a2acc245816f041e0b5a009c00f00061644000800904d6183437e86750df61ad438086390dea1cfc3fc82e909ee20dc009816b041a12e40508aa9041605b453b822f03b20c8409d8523038a18c431985db0cfa013418580e507de0d5a009c009001e20dc0018591000209ac30686f50e061cfc3fc87a305f615f400e802900561d940098843078e007c32d802d04da0a2c235402d85ca277200fc08f0826000c2c8800104d6183438086130dea190c37d8291025e0114122816f05aa007c2f4402b890200d447989f9032100a6001857d0b22000430686f50e0625b445e8a2d03ea05a40b7820f0311007617d800f00061644000800904d6183439f87f90036) (q (ReplayFast.packedGroup 3 0x4140048591000a131425585790046225c3818b85166e28b452c828b01de043c23584d304c6196c4b688bd013605a41078046800b00040018009020a001c00284f70016227415786f50dfa1bfc44b87030cea1aac006800f069e253426b83ab078a06543a782f50639003e00185910f8a14dc1458b5d145a200c1e284d6801b00240008003000e002c15786fd0cea2274082800509ee08fc058800d129a0e42006c89d0eaa200c09080650559002e0048001001a002c02e400d8002000c00485910b460414003800509ee200423283e70dea225c381800d0f8a14dc1458a2d0989003600084f7000600242c883e70dfe) (ReplayFast.packedGroup 0 0x2e000c002856f0001001600380030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h50 h58 h60 h64 h66 h73 h90 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4105,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1175 71),Z2336,Z3390⟩,⟨(R u1 Z398 1),(R u96 Z1541 96),(R u121 (R u113 Z2525 113) 121),Z3696⟩,⟨Z704,Z1869,Z2773,Z3879⟩,⟨Z926,(R Z2141 u58 58),(R u57 Z3014 57),Z3975⟩⟩,⟨⟨⟨Z154,Z4125,Z154,Z154⟩,(R u96 Z1223 96),Z2366,Z3483⟩,⟨Z500,(R u96 Z1582 96),(R Z2618 u49 49),Z3756⟩,⟨(R u71 Z748 71),(R u37 Z1912 37),Z2813,Z3913⟩,⟨Z969,(R (R Z2217 u105 105) u123 123),(R u57 Z3124 57),Z3995⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4143,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u28 Z1346 28),Z2389,Z3577⟩,⟨(R u28 Z560 28),(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2679,Z3787⟩,⟨(R u96 Z796 96),(R u101 (R u71 Z1997 71) 101),Z2859,(R Z3934 u60 60)⟩,⟨Z1030,Z2250,(R Z3234 u64 64),Z4016⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4165 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1498 u89 89) u125 125),Z2457,Z3654⟩,⟨Z605,Z1787,(R u101 Z2736 101),Z3831⟩,⟨(R u113 (R u65 Z856 65) 113),Z2051,(R Z2906 u128 128),Z3955⟩,⟨Z1103,Z2267,Z3324,Z4057⟩⟩⟩,⟨⟨⟨⟨Z61,Z4110,Z61,Z61⟩,Z1189,Z2342,Z3433⟩,⟨Z444,(R u90 Z1545 90),(R u50 Z2560 50),Z3710⟩,⟨(R u7 Z720 7),(R u37 Z1880 37),Z2793,Z3883⟩,⟨Z938,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3979⟩⟩,⟨⟨⟨Z160,Z4129,Z160,Z160⟩,(R u96 Z1228 96),Z2371,Z3509⟩,⟨Z525,(R u96 Z1586 96),Z2647,Z3761⟩,⟨Z758,(R u101 Z1934 101),Z2830,Z3919⟩,⟨Z993,(R (R Z2222 u105 105) u123 123),(R (R Z3181 u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4148,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1384,Z2414,Z3596⟩,⟨Z573,Z1712,Z2683,Z3801⟩,⟨Z802,Z2022,(R Z2880 u64 64),Z3939⟩,⟨(R Z1072 u69 69),Z2255,Z3257,Z4040⟩⟩,⟨⟨(R u7 Z341 7),Z1510,Z2462,Z3661⟩,⟨(R Z625 u5 5),Z1818,Z2755,Z3837⟩,⟨(R u50 Z871 50),Z2057,(R Z2911 u128 128),Z3959⟩,⟨(R u7 Z1141 7),Z2271,Z3332,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,Z2346,Z3446⟩,⟨Z458,Z1566,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3716⟩,⟨Z728,(R u101 Z1892 101),(R Z2801 u114 114),Z3896⟩,⟨Z947,(R Z2169 u122 122),(R u57 Z3106 57),Z3985⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,(R u57 Z1253 57),Z2377,Z3521⟩,⟨(R Z540 u73 73),Z1597,Z2653,Z3775⟩,⟨Z771,(R u101 Z1939 101),Z2837,Z3923⟩,⟨(R Z1017 u92 92),Z2227,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4152,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2424,Z3632⟩,⟨Z583,(R u50 Z1729 50),Z2693,Z3820⟩,⟨Z811,Z2029,(R Z2885 u64 64),Z3944⟩,⟨Z1083,Z2259,(R (R Z3262 u123 123) u128 128),Z4045⟩⟩,⟨⟨(R u71 Z365 71),(R u96 Z1530 96),Z2470,Z3668⟩,⟨Z652,Z1842,Z2762,Z3866⟩,⟨(R u90 Z892 90),(R u57 Z2074 57),(R u57 Z2924 57),Z3964⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),Z3338,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4118,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1217 96),Z2356,Z3469⟩,⟨(R (R Z488 u66 66) u73 73),Z1572,Z2613,Z3722⟩,⟨(R u71 Z740 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2806,Z3900⟩,⟨Z958,Z2193,(R u57 Z3116 57),Z3990⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4138,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2383,Z3534⟩,⟨Z546,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R u50 Z2660 50),Z3782⟩,⟨(R u96 Z787 96),(R u37 (R u7 Z1971 7) 37),Z2850,Z3930⟩,⟨(R Z1022 u92 92),Z2234,(R (R Z3209 u122 122) u125 125),Z4012⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1470,Z2434,Z3647⟩,⟨(R Z596 u92 92),Z1749,Z2700,Z3827⟩,⟨(R u65 Z840 65),Z2034,Z2892,Z3950⟩,⟨Z1098,Z2263,Z3319,Z4049⟩⟩,⟨⟨(R u71 Z369 71),(R u96 (R u90 Z1537 90) 96),(R Z2484 u128 128),Z3689⟩,⟨Z678,Z1865,Z2768,Z3875⟩,⟨Z917,Z2117,(R u57 Z3010 57),Z3970⟩,⟨(R u71 Z1169 71),Z2330,Z3384,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2339,Z3401⟩,⟨Z410,(R u96 Z1542 96),(R u121 (R u113 Z2529 113) 121),Z3703⟩,⟨Z705,Z1870,Z2781,Z3880⟩,⟨Z928,(R Z2142 u58 58),(R u57 Z3015 57),Z3976⟩⟩,⟨⟨⟨Z156,(R Z4126 u60 60),Z156,Z156⟩,(R u96 Z1225 96),Z2367,Z3500⟩,⟨Z503,(R u96 Z1583 96),Z2627,Z3758⟩,⟨(R u71 Z749 71),Z1931,Z2815,Z3915⟩,⟨Z970,(R Z2218 u105 105),Z3158,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4144 u60 60),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u28 Z1349 28),Z2392,Z3589⟩,⟨(R u28 Z563 28),(R u37 (R u1 Z1666 1) 37),Z2680,Z3789⟩,⟨(R u96 Z798 96),(R u101 (R u71 Z1999 71) 101),Z2862,Z3935⟩,⟨Z1032,Z2251,(R Z3235 u64 64),Z4034⟩⟩,⟨⟨⟨Z334,(R Z4166 u60 60),Z334,Z334⟩,Z1500,(R Z2458 u64 64),Z3656⟩,⟨Z609,Z1788,(R u101 Z2742 101),Z3832⟩,⟨Z864,Z2054,(R Z2907 u128 128),Z3956⟩,⟨Z1124,Z2268,Z3327,Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4111 u60 60),Z88,Z88⟩,Z1194,Z2343,Z3437⟩,⟨Z447,Z1553,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3712⟩,⟨(R u7 Z722 7),(R u37 (R Z1888 u5 5) 37),Z2794,Z3884⟩,⟨Z940,(R (R Z2166 u105 105) u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,Z1231,Z2372,Z3510⟩,⟨Z526,(R u96 Z1588 96),(R u50 Z2648 50),Z3762⟩,⟨Z759,(R u101 Z1936 101),Z2832,Z3920⟩,⟨Z1002,Z2223,(R Z3183 u58 58),Z4001⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4149,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1388 u89 89) u92 92),Z2415,Z3610⟩,⟨Z576,(R u50 Z1724 50),Z2690,Z3805⟩,⟨(R u96 Z803 96),Z2023,(R Z2881 u64 64),Z3940⟩,⟨(R Z1075 u69 69),Z2256,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4041⟩⟩,⟨⟨(R u7 Z343 7),Z1520,Z2463,Z3663⟩,⟨Z628,Z1819,Z2757,Z3840⟩,⟨(R u50 Z877 50),Z2061,(R u57 Z2919 57),Z3960⟩,⟨(R u7 Z1145 7),Z2274,Z3335,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u96 Z1210 96),Z2348,Z3458⟩,⟨(R u90 Z478 90),Z1568,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3718⟩,⟨(R u71 Z733 71),(R u101 Z1895 101),(R Z2802 u114 114),Z3897⟩,⟨Z948,Z2170,(R u57 Z3110 57),Z3987⟩⟩,⟨⟨⟨Z186,Z4135,Z186,Z186⟩,(R u57 Z1254 57),Z2379,Z3524⟩,⟨(R Z541 u73 73),Z1598,Z2654,Z3776⟩,⟨Z776,Z1957,Z2839,Z3924⟩,⟨(R Z1018 u92 92),Z2228,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1392 u92 92) u123 123),Z2427,Z3635⟩,⟨Z585,(R u50 Z1731 50),(R Z2694 u114 114),Z3823⟩,⟨(R u1 Z823 1),Z2030,Z2886,Z3946⟩,⟨Z1087,Z2260,(R (R Z3263 u123 123) u125 125),Z4046⟩⟩,⟨⟨(R u71 Z366 71),(R u90 Z1531 90),Z2474,Z3670⟩,⟨Z654,Z1843,(R u50 Z2764 50),Z3868⟩,⟨(R u90 Z895 90),(R u57 Z2076 57),(R u57 Z2925 57),Z3966⟩,⟨(R u71 Z1161 71),(R u101 Z2311 101),Z3339,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4119,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1219 96),Z2358,Z3472⟩,⟨Z493,(R Z1574 u32 32),Z2614,Z3724⟩,⟨(R u71 Z742 71),Z1905,Z2807,Z3902⟩,⟨Z961,Z2194,(R u57 Z3117 57),Z3991⟩⟩,⟨⟨⟨Z261,Z4139,Z261,Z261⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2385,Z3572⟩,⟨Z547,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u50 Z2663 50),Z3783⟩,⟨(R u96 Z790 96),(R u37 (R u7 Z1973 7) 37),Z2855,Z3931⟩,⟨Z1025,Z2236,Z3211,Z4013⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4162 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1472,Z2435,Z3651⟩,⟨(R Z597 u92 92),(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2722 u49 49),Z3828⟩,⟨(R u65 Z843 65),Z2035,Z2898,Z3951⟩,⟨Z1100,Z2264,Z3321,Z4053⟩⟩,⟨⟨Z386,(R u96 (R u90 Z1538 90) 96),(R Z2485 u128 128),Z3691⟩,⟨Z685,Z1866,(R u50 Z2770 50),Z3876⟩,⟨Z919,Z2126,(R u57 Z3011 57),Z3971⟩,⟨(R u71 Z1171 71),Z2332,Z3385,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4107,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1183,Z2340,Z3410⟩,⟨Z440,(R u90 Z1543 90),(R u121 (R u113 Z2532 113) 121),Z3707⟩,⟨(R u7 Z713 7),(R u37 Z1873 37),Z2783,Z3881⟩,⟨Z932,(R Z2143 u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z157,(R Z4127 u60 60),Z157,Z157⟩,(R u96 Z1226 96),Z2368,Z3501⟩,⟨Z509,(R u96 Z1584 96),(R u113 Z2633 113),Z3759⟩,⟨(R u71 Z751 71),(R u101 Z1932 101),Z2817,Z3916⟩,⟨Z973,(R (R Z2219 u105 105) u123 123),(R (R Z3179 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4145,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1355,Z2409,Z3591⟩,⟨Z564,(R u37 (R u1 Z1672 1) 37),Z2681,Z3791⟩,⟨(R u96 Z800 96),(R u101 (R u71 Z2000 71) 101),Z2869,Z3936⟩,⟨(R Z1049 u5 5),Z2252,(R Z3236 u64 64),Z4038⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4167,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1508,(R Z2460 u64 64),Z3658⟩,⟨Z612,Z1799,Z2753,Z3833⟩,⟨Z865,Z2055,(R Z2909 u128 128),(R Z3957 u60 60)⟩,⟨Z1128,Z2269,Z3328,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4112,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1195,Z2344,Z3439⟩,⟨Z451,Z1564,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3713⟩,⟨(R u7 Z723 7),(R u101 Z1889 101),Z2795,Z3885⟩,⟨Z944,(R (R Z2167 u105 105) u122 122),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z162,Z4131,Z162,Z162⟩,(R u57 Z1248 57),Z2374,Z3514⟩,⟨Z529,(R u96 Z1589 96),(R u50 Z2650 50),Z3763⟩,⟨Z762,(R u101 Z1937 101),Z2833,Z3921⟩,⟨Z1003,Z2224,(R (R Z3184 u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4150 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2418,Z3613⟩,⟨Z577,(R u50 Z1726 50),Z2691,Z3806⟩,⟨(R u96 Z804 96),Z2025,Z2882,Z3941⟩,⟨Z1076,Z2257,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4042⟩⟩,⟨⟨(R u71 Z362 71),(R u96 (R u90 Z1527 90) 96),Z2465,Z3665⟩,⟨(R (R Z647 u69 69) u73 73),Z1823,(R u50 Z2758 50),Z3854⟩,⟨(R u50 Z880 50),(R u57 Z2067 57),(R u57 Z2921 57),Z3961⟩,⟨(R u7 Z1146 7),Z2276,Z3336,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1213 96),Z2349,Z3463⟩,⟨(R u90 Z482 90),Z1569,(R (R u50 Z2567 50) u58 58),Z3719⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),(R Z2804 u114 114),Z3898⟩,⟨Z952,Z2188,(R u57 Z3111 57),Z3988⟩⟩,⟨⟨⟨Z187,Z4136,Z187,Z187⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2380,Z3525⟩,⟨Z544,Z1605,Z2657,Z3778⟩,⟨(R Z779 u32 32),Z1958,Z2841,Z3925⟩,⟨(R Z1020 u92 92),Z2230,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4159 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1402 28),Z2430,Z3641⟩,⟨(R Z593 u92 92),(R u50 Z1732 50),(R Z2696 u114 114),Z3824⟩,⟨(R u1 Z825 1),Z2031,Z2888,Z3948⟩,⟨Z1094,Z2261,Z3317,(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1532 90),Z2476,Z3674⟩,⟨Z657,Z1844,(R u50 Z2765 50),Z3873⟩,⟨(R u90 Z901 90),(R u57 Z2080 57),(R u57 Z2928 57),Z3968⟩,⟨(R u71 Z1163 71),(R u101 Z2317 101),Z3357,Z4089⟩⟩⟩,⟨⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z1221,Z2361,Z3477⟩,⟨Z496,(R u96 Z1580 96),(R Z2615 u49 49),Z3733⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),Z2808,Z3906⟩,⟨Z964,Z2195,(R u57 Z3118 57),Z3992⟩⟩,⟨⟨⟨Z264,Z4140,Z264,Z264⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2386,Z3574⟩,⟨Z548,(R (R u96 Z1656 96) u128 128),Z2666,Z3784⟩,⟨Z791,(R u37 (R u7 Z1974 7) 37),Z2856,Z3932⟩,⟨Z1027,Z2238,(R Z3232 u64 64),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4163,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1495 u89 89) u125 125),Z2437,Z3652⟩,⟨(R Z598 u92 92),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u101 Z2729 101),Z3829⟩,⟨(R u113 (R u65 Z847 65) 113),Z2048,Z2901,Z3952⟩,⟨Z1101,Z2265,Z3322,Z4055⟩⟩,⟨⟨(R u1 Z389 1),(R u96 (R u90 Z1539 90) 96),(R Z2486 u128 128),Z3692⟩,⟨Z688,Z1867,(R u50 Z2771 50),Z3877⟩,⟨Z921,(R Z2138 u58 58),(R u57 Z3012 57),Z3972⟩,⟨(R u71 Z1172 71),Z2333,Z3386,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1186,Z2341,Z3427⟩,⟨Z441,(R u90 Z1544 90),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3708⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),Z2788,Z3882⟩,⟨Z935,Z2156,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3978⟩⟩,⟨⟨⟨Z159,Z4128,Z159,Z159⟩,Z1227,Z2369,Z3505⟩,⟨Z515,(R u96 Z1585 96),(R Z2645 u123 123),Z3760⟩,⟨Z754,(R u101 Z1933 101),Z2824,Z3918⟩,⟨Z977,(R (R Z2220 u105 105) u123 123),(R (R Z3180 u58 58) u64 64),Z3998⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4146,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1367,Z2411,Z3593⟩,⟨Z568,(R u37 (R u1 Z1677 1) 37),Z2682,Z3792⟩,⟨(R u96 Z801 96),Z2011,Z2875,Z3938⟩,⟨Z1054,Z2254,Z3237,Z4039⟩⟩,⟨⟨(R u7 Z340 7),Z1509,(R Z2461 u64 64),Z3660⟩,⟨(R Z621 u5 5),(R Z1814 u97 97),(R u50 Z2754 50),Z3835⟩,⟨(R u50 Z868 50),Z2056,(R Z2910 u128 128),Z3958⟩,⟨(R u7 Z1139 7),Z2270,Z3331,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1198,Z2345,Z3443⟩,⟨Z453,Z1565,(R u50 (R Z2564 u49 49) 50),Z3715⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),Z2799,Z3895⟩,⟨Z945,(R (R Z2168 u105 105) u122 122),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3983⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,(R u57 Z1251 57),Z2375,Z3515⟩,⟨Z538,Z1592,(R u50 Z2651 50),Z3764⟩,⟨Z769,(R u101 Z1938 101),Z2834,Z3922⟩,⟨Z1009,Z2225,Z3204,Z4005⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4151,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2420,Z3620⟩,⟨Z579,(R u50 Z1728 50),Z2692,Z3809⟩,⟨Z806,Z2028,(R Z2884 u64 64),Z3943⟩,⟨Z1077,Z2258,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4043⟩⟩,⟨⟨(R u71 Z363 71),(R u96 Z1529 96),Z2468,Z3666⟩,⟨(R (R Z651 u69 69) u73 73),Z1839,(R u50 Z2760 50),Z3861⟩,⟨(R u50 Z883 50),(R u57 Z2070 57),(R u57 Z2922 57),Z3963⟩,⟨(R u7 Z1148 7),Z2299,Z3337,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1215,Z2353,Z3467⟩,⟨(R u90 Z485 90),Z1571,Z2594,Z3721⟩,⟨(R u71 Z739 71),(R u101 Z1901 101),(R Z2805 u114 114),Z3899⟩,⟨Z954,Z2191,(R u57 Z3112 57),Z3989⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4137 u60 60),(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2382,Z3531⟩,⟨(R Z545 u73 73),(R u96 Z1634 96),(R u50 Z2659 50),Z3780⟩,⟨(R Z783 u32 32),(R u37 (R u7 Z1962 7) 37),Z2843,Z3926⟩,⟨(R Z1021 u92 92),Z2232,(R (R Z3208 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4160,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1469,Z2432,Z3645⟩,⟨(R Z595 u92 92),Z1734,(R Z2697 u114 114),Z3826⟩,⟨(R Z833 u49 49),Z2033,Z2889,Z3949⟩,⟨Z1095,Z2262,Z3318,Z4048⟩⟩,⟨⟨(R u71 Z368 71),(R u90 Z1533 90),(R Z2482 u128 128),Z3675⟩,⟨Z675,Z1860,(R u50 Z2766 50),Z3874⟩,⟨(R (R Z913 u66 66) u114 114),Z2086,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3969⟩,⟨(R u71 Z1165 71),Z2329,Z3382,Z4095⟩⟩⟩,⟨⟨⟨⟨Z152,Z4124,Z152,Z152⟩,(R u96 Z1222 96),Z2365,Z3479⟩,⟨Z497,(R u96 Z1581 96),(R Z2616 u49 49),Z3746⟩,⟨(R u71 Z746 71),(R u37 Z1908 37),Z2811,Z3908⟩,⟨Z966,Z2203,(R u57 Z3123 57),Z3994⟩⟩,⟨⟨⟨Z267,Z4142,Z267,Z267⟩,Z1341,Z2388,Z3575⟩,⟨(R u28 Z549 28),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2678,Z3786⟩,⟨(R u96 Z794 96),(R u101 (R u71 Z1988 71) 101),Z2858,(R Z3933 u60 60)⟩,⟨Z1028,Z2241,(R Z3233 u64 64),Z4015⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4164,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1496 u89 89) u125 125),(R Z2456 u64 64),Z3653⟩,⟨Z602,Z1773,(R u113 (R u101 Z2732 101) 113),Z3830⟩,⟨(R u113 (R u65 Z853 65) 113),Z2049,Z2904,Z3953⟩,⟨Z1102,Z2266,Z3323,Z4056⟩⟩,⟨⟨(R u1 Z396 1),(R u96 Z1540 96),(R Z2487 u128 128),Z3694⟩,⟨Z699,Z1868,(R u50 Z2772 50),Z3878⟩,⟨Z924,(R Z2140 u58 58),(R u57 Z3013 57),Z3973⟩,⟨(R u71 Z1174 71),Z2335,Z3388,Z4104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
