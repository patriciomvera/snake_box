import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2455182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033860192) (lf 155653) (lf 155653)) (lf 2617548835) (lf 46734143692805) (lf 4501501009324950700074)) (node (lf 95118293082253) (lf 3837174991453258285064) (lf 15906611405) (lf 7986798647)) (node (lf 117108525703317) (lf 12819226791) (lf 53332287332425) (lf 3326231)) (node (lf 120409073868947) (lf 34638710399003) (lf 140202833862875) (lf 3219847))) (node (node (node (lf 2483101701) (lf 15302344762) (lf 2483101701) (lf 2483101701)) (lf 95119098552483) (lf 7896134315035445444742) (lf 8523735147)) (node (lf 1302663) (lf 58827831877675) (lf 53331750363153) (lf 68726725247036)) (node (lf 47832447049751) (lf 106114751766697) (lf 123709622493385) (lf 3309867)) (node (lf 990879889489084556) (lf 1564735) (lf 141302345474257) (lf 16912539772))) (node (node (node (lf 188423) (lf 1867971) (lf 188423) (lf 188423)) (lf 8412490009117514285188) (lf 110514274869385) (lf 7449747505)) (node (lf 10805715085) (lf 59926672416805) (lf 46734814781461) (lf 141304359002337)) (node (lf 13745439023113) (lf 34638307581975) (lf 68725987057755) (lf 3227973)) (node (lf 10671579287) (lf 106115691372703) (lf 4353927054535982596134) (lf 92369446043676))) (node (node (node (lf 79791760533807327459983364) (lf 117661971955796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127004935774371) (lf 1925325) (lf 679987)) (node (lf 1220629) (lf 1433647) (lf 4353854988144777674774) (lf 3326211)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 123709890928797) (lf 3227987)) (node (lf 88521357631641) (lf 141300197695665) (lf 860201) (lf 100067101294636)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047126142) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2886000675) (lf 125907840344261) (lf 1941613)) (node (lf 112710479093893) (lf 92919941079177) (lf 663631) (lf 8389615707)) (node (lf 99516339626117) (lf 1450033) (lf 48933972287513) (lf 3326235)) (node (lf 18143888236565) (lf 4501284809600976371738) (lf 140202699612375) (lf 11543830572))) (node (node (node (lf 4630683653) (lf 14362869846) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 44535120453701) (lf 8523735087)) (node (lf 1187857) (lf 102816082665643) (lf 123709085556937) (lf 69826438225983)) (node (lf 118207768879251) (lf 797232803100295312) (lf 1008925627905638600) (lf 3195197)) (node (lf 2214846487) (lf 69823216705583) (lf 9445746397716005126304) (lf 12080840728))) (node (node (node (lf 1237127) (lf 17047249022) (lf 1237127) (lf 1237127)) (lf 56627600613411) (lf 119310502109321) (lf 60480387940400)) (node (lf 14026940553) (lf 3984766960640735870988) (lf 396363501956268052) (lf 141304291885280)) (node (lf 3246879176145877778452) (lf 4353683833214512447510) (lf 53332555767885) (lf 3260743)) (node (lf 14966579351) (lf 105015911309487) (lf 130857454854310) (lf 109961632350236))) (node (node (node (lf 110511187370117) (lf 15302574166) (lf 110511187370117) (lf 110511187370117)) (lf 127005875298467) (lf 1053962173398220994) (lf 2072757)) (node (lf 46731190542357) (lf 7449468971) (lf 118761685827734) (lf 3326221)) (node (lf 50031738740763) (lf 101717107974313) (lf 1826911) (lf 3244383)) (node (lf 123705863954585) (lf 1153027620231119008) (lf 128108608659625) (lf 138550008840236)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 7822338331541218279556) (lf 8389501005)) (node (lf 139271) (lf 97318121808009) (lf 1712335) (lf 8523833403)) (node (lf 7822230218758660702340) (lf 26941055115281) (lf 6510288921) (lf 3178789)) (node (lf 33537050976269) (lf 104466155389082) (lf 9371950412022486253726) (lf 12483354682))) (node (node (node (lf 13221568645) (lf 17047224446) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 48933166964745) (lf 131407411994799)) (node (lf 2214731785) (lf 102816082649251) (lf 5839167571) (lf 572024230268092478)) (node (lf 100615985488019) (lf 3959840803) (lf 6376104027) (lf 3326269)) (node (lf 6375596059) (lf 11732412989545260630046) (lf 7181459491) (lf 13087473688))) (node (node (node (lf 22541129293829) (lf 138551887888456) (lf 22541129293829) (lf 22541129293829)) (lf 30239724199971) (lf 8560262138234951729288) (lf 974947)) (node (lf 1204243) (lf 97318390243469) (lf 121510330671253) (lf 3187075)) (node (lf 88520954929301) (lf 855785096552431766) (lf 53332555702301) (lf 3244363)) (node (lf 53328528793629) (lf 140200551866527) (lf 1908841) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 15302656096) (lf 110512261177481) (lf 110512261177481)) (lf 8486322024707362447494) (lf 6241755205) (lf 1040503)) (node (lf 10182981046450943836164) (lf 4058562945784431853606) (lf 5973401685) (lf 3260687)) (node (lf 87421711769747) (lf 101717107875993) (lf 69825498701911) (lf 3228003)) (node (lf 106113677893777) (lf 565315) (lf 128108541313192) (lf 1573044)))) (node (node (node (node (lf 1597603) (lf 12886425658) (lf 1597603) (lf 1597603)) (lf 1351717) (lf 98530627489893313900199942) (lf 130307497500845)) (node (lf 647215) (lf 8560081976655523119240) (lf 1712209) (lf 68726792364093)) (node (lf 30238247673875) (lf 11215841098488869093392) (lf 119311441764505) (lf 3211559)) (node (lf 121506572230805) (lf 68723570745373) (lf 436900846807679008) (lf 14362001415))) (node (node (node (lf 11074183301) (lf 14228676692) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 3837283095438648967176) (lf 1076488969238724782)) (node (lf 5436088337) (lf 1053944578930204834) (lf 5839151123) (lf 140754603065534)) (node (lf 7895918115861830975622) (lf 34638441930803) (lf 14967087323) (lf 3326271)) (node (lf 3468267126628559306774) (lf 106115691405487) (lf 61029942616135) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 1867983) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 876635) (lf 1007699)) (node (lf 3025491222364862709779) (lf 8707655931444491223180) (lf 52232641372183) (lf 3252619)) (node (lf 6789122479188201341064) (lf 855785096552431766) (lf 68725718491165) (lf 3178833)) (node (lf 53328528777233) (lf 9371806279240076607646) (lf 7047274569) (lf 13087604776))) (node (node (node (lf 1155085) (lf 17047519358) (lf 1155085) (lf 1155085)) (lf 26940786647049) (lf 14832771277) (lf 8523800679)) (node (lf 99516339626131) (lf 16040468655) (lf 53332287348761) (lf 3326229)) (node (lf 120407060603027) (lf 106115288604825) (lf 69825364451359) (lf 3285391)) (node (lf 123705863905425) (lf 1614019) (lf 7315742763) (lf 1474639))))) (node (node (node (node (node (lf 286725) (lf 1867956) (lf 286725) (lf 286725)) (lf 2885984291) (lf 11953832472922519257092) (lf 15906726059)) (node (lf 112710479126669) (lf 3837174995301750325256) (lf 14832738445) (lf 7986667575)) (node (lf 99516071190661) (lf 16040452263) (lf 6510288981) (lf 3195163)) (node (lf 981871590655615122) (lf 4501284810151336230954) (lf 140202833862871) (lf 10201653272))) (node (node (node (lf 4630585349) (lf 138550948364346) (lf 4630585349) (lf 4630585349)) (lf 99517145063587) (lf 8486430125394151096454) (lf 7449960495)) (node (lf 1433759) (lf 32438747488291) (lf 5436416017) (lf 140754468831452)) (node (lf 84023517438318590189256710) (lf 97318390276241) (lf 123709622493337) (lf 3178801)) (node (lf 990879889489035404) (lf 34638576148527) (lf 141302345441489) (lf 17046683655))) (node (node (node (lf 319495) (lf 16912449603) (lf 319495) (lf 319495)) (lf 1368103) (lf 128106595147913) (lf 7315529777)) (node (lf 11879456909) (lf 59927477755949) (lf 51132995510293) (lf 141304359002305)) (node (lf 18143619768329) (lf 2287648496959042666518) (lf 53332555816989) (lf 3342661)) (node (lf 12819095707) (lf 140200686117047) (lf 4353900032388126785574) (lf 12080873500))) (node (node (node (lf 92918464454789) (lf 15302557780) (lf 92918464454789) (lf 92918464454789)) (lf 100617059377319) (lf 1794243) (lf 549504032302579762)) (node (lf 46730922074131) (lf 3288719399) (lf 122060287959238) (lf 3350935)) (node (lf 7969822190145161560200) (lf 3825655833) (lf 123709890863261) (lf 3277149)) (node (lf 106113677910173) (lf 141300197695649) (lf 7047028777) (lf 11543273516)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (lf 6644097059) (lf 125908377215173) (lf 8389501035)) (node (lf 112711552966797) (lf 128104447402149) (lf 647239) (lf 8389615675)) (node (lf 117110136348821) (lf 26941189365801) (lf 5973385241) (lf 3178785)) (node (lf 33537051025429) (lf 104466155389082) (lf 140202699579551) (lf 1474567))) (node (node (node (lf 4630814725) (lf 15033958496) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 40136939708425) (lf 69826438324271)) (node (lf 1140957193) (lf 129204361732267) (lf 123709085524113) (lf 572024230805094494)) (node (lf 100615985504407) (lf 3959873587) (lf 977398781112287384) (lf 3244349)) (node (lf 4228128799) (lf 69823216705567) (lf 9445746396616225063072) (lf 102264782405656))) (node (node (node (lf 1368199) (lf 116561655005256) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 8560262142083443769540) (lf 60480119504944)) (node (lf 11879587985) (lf 97318390292621) (lf 414377900465750036) (lf 141304291655872)) (node (lf 3246879172297385738248) (lf 4353710855362368028694) (lf 68725987057749) (lf 3342663)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 1071984270166769830) (lf 116558702215196))) (node (node (node (lf 110512261111941) (lf 126458199326806) (lf 110512261111941) (lf 110512261111941)) (lf 127005875364007) (lf 5436448837) (lf 1876181)) (node (lf 46730922074117) (lf 4228243495) (lf 122060220711062) (lf 3162383)) (node (lf 10404368998033204142098) (lf 101717107974297) (lf 53332690034775) (lf 3277151)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 128108608430249) (lf 139649520484396)))) (node (node (node (node (lf 1335431) (lf 15302311990) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 8412670172895966150788) (lf 8389500973)) (node (lf 253969) (lf 128104984289445) (lf 1695943) (lf 8255266875)) (node (lf 7822230220957683957892) (lf 3288703017) (lf 5973286937) (lf 3227941)) (node (lf 51131384569877) (lf 12550750362) (lf 1843297) (lf 1105987))) (node (node (node (lf 10000375941) (lf 13422362691) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 44535120437257) (lf 140203773485231)) (node (lf 3288473609) (lf 129205167055019) (lf 6107603027) (lf 572022031244836926)) (node (lf 118209782145171) (lf 3959840787) (lf 6376087579) (lf 3211583)) (node (lf 4228112407) (lf 11732696719070832476190) (lf 13060772241828601151522) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 14228774996) (lf 22541666164741) (lf 22541666164741)) (lf 56628003266595) (lf 8560262142083443769480) (lf 974931)) (node (lf 1543675923) (lf 130303739076749) (lf 990910679573102740) (lf 3195139)) (node (lf 88520954929289) (lf 104465954168998) (lf 68725987057693) (lf 3260747)) (node (lf 53328528793625) (lf 140200551833775) (lf 860263) (lf 139648446742556))) (node (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (lf 8486322024707295297670) (lf 7315497029) (lf 974951)) (node (lf 86321931657363) (lf 11879702699) (lf 48934106603545) (lf 3293455)) (node (lf 102815008792731) (lf 106115288703145) (lf 53332690001951) (lf 3309923)) (node (lf 123705863938193) (lf 581699) (lf 128108407095464) (lf 1474627)))) (node (node (node (node (lf 873787397950718084) (lf 13087752250) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391523) (lf 98531217785703672605851654) (lf 1135037413930598604)) (node (lf 9961593105864873607174) (lf 8560118005452542083208) (lf 5436448841) (lf 68727664902236)) (node (lf 30238650343447) (lf 97318524526761) (lf 123709622509769) (lf 3309863)) (node (lf 88521223348365) (lf 1423171021246398492) (lf 436899747296051232) (lf 14362402902))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 3837319124235667931144) (lf 1144045712696787118)) (node (lf 5436219409) (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 140754602934462)) (node (lf 7896026205551422750854) (lf 34638441930775) (lf 14967070875) (lf 3350935)) (node (lf 10805829787) (lf 106115691405471) (lf 61029808365639) (lf 15302066200))) (node (node (node (lf 40133852274697) (lf 16913129596) (lf 40133852274697) (lf 40133852274697)) (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 1007667)) (node (lf 10134659219) (lf 1062946280693907596) (lf 4353854988144777773126) (lf 3260675)) (node (lf 7969714099905612644488) (lf 104465886920854) (lf 105181121517887267174711324) (lf 3211601)) (node (lf 53328528744465) (lf 141300197744825) (lf 7047274537) (lf 15302197288))) (node (node (node (lf 9887797121271134789636) (lf 139654889193596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 2066251531580122365960) (lf 14027432077) (lf 8523800663)) (node (lf 117110136283283) (lf 11745452199) (lf 5973401673) (lf 3211543)) (node (lf 120409073885339) (lf 833265998702641304) (lf 69825364418591) (lf 3309935)) (node (lf 123708011454617) (lf 1630403) (lf 7449960547) (lf 1695924))))) (node (node (node (node (node (lf 286727) (lf 15436513382) (lf 286727) (lf 286727)) (lf 3422855203) (lf 11953868503918561476612) (lf 16040943787)) (node (lf 112711552868493) (lf 3837174995301750308872) (lf 15906480269) (lf 8523849851)) (node (lf 117108257235077) (lf 16040583343) (lf 53332287332377) (lf 3244315)) (node (lf 981886983952621714) (lf 4501284810151336230938) (lf 123710025162911) (lf 10469212167))) (node (node (node (lf 1409392645) (lf 1572931) (lf 1409392645) (lf 1409392645)) (lf 125905424130211) (lf 8486466157489704943750) (lf 8523735143)) (node (lf 1695903) (lf 58827831861283) (lf 6510223377) (lf 2089087)) (node (lf 84023517546408279781031942) (lf 106114751766673) (lf 119311307448473) (lf 3211569)) (node (lf 1302559) (lf 34638576148511) (lf 8302034753247350751392) (lf 17046757502))) (node (node (node (lf 581639) (lf 16913031292) (lf 581639) (lf 581639)) (lf 25841275035683) (lf 128107132035269) (lf 60480388137040)) (node (lf 14026940557) (lf 59927477723173) (lf 414379549934633028) (lf 141304358772929)) (node (lf 18143619751945) (lf 4353710855362368127014) (lf 68725718605909) (lf 3211591)) (node (lf 14966579355) (lf 140200686117039) (lf 4353927054535982366758) (lf 12886179868))) (node (node (node (lf 110510650499205) (lf 138552693194836) (lf 110510650499205) (lf 110510650499205)) (lf 127005338443943) (lf 1925315) (lf 2072805)) (node (lf 46731190509587) (lf 4228259887) (lf 999917878962077846) (lf 3293449)) (node (lf 1269787) (lf 3825541145) (lf 121510330736797) (lf 3162463)) (node (lf 123705863954589) (lf 869299194036617376) (lf 7047028777) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (lf 6644129827) (lf 117111478853765) (lf 7315742765)) (node (lf 918820095555379332) (lf 97318121824393) (lf 778319) (lf 8523833451)) (node (lf 117110136283269) (lf 3288719405) (lf 6510288969) (lf 3211553)) (node (lf 33537319477269) (lf 12752216234) (lf 8265145767599913156766) (lf 1474695))) (node (node (node (lf 10000343173) (lf 1867968) (lf 10000343173) (lf 10000343173)) (lf 99517413531813) (lf 57729796874311) (lf 110621361574202983892762670)) (node (lf 2214731789) (lf 102815948431523) (lf 941365585509941392) (lf 572024230805094462)) (node (lf 118208171548823) (lf 3691405347) (lf 1008925627771322520) (lf 3277117)) (node (lf 6375612447) (lf 69823216672815) (lf 7181492323) (lf 12886147096))) (node (node (node (lf 1630343) (lf 117661166649416) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 7969930299079227113608) (lf 59380607877168)) (node (lf 14027202705) (lf 130303739125925) (lf 414379549934518292) (lf 141304157438144)) (node (lf 3246879176145877778440) (lf 4353710854812276670486) (lf 53332555767837) (lf 3162443)) (node (lf 1318945) (lf 140200551866551) (lf 127558852591782) (lf 117658213859356))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 6241787981) (lf 1876149)) (node (lf 46731190509573) (lf 7449468967) (lf 1777753) (lf 3211535)) (node (lf 10404369013426501156891) (lf 106115288719529) (lf 69825498701915) (lf 3318163)) (node (lf 106113677893785) (lf 9445602264933327044768) (lf 128108474212521) (lf 12215287862)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 11476983971) (lf 1630279) (lf 68726792233005)) (node (lf 385041) (lf 6789194545579406164104) (lf 1827023) (lf 8255135803)) (node (lf 1237015) (lf 3288702993) (lf 123709622509781) (lf 3309861)) (node (lf 3394345040695296950284) (lf 68723570860077) (lf 436900847076180048) (lf 13422878792))) (node (node (node (lf 11074117765) (lf 13423370312) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 3837319128084159971396) (lf 140203773452463)) (node (lf 5435957257) (lf 129205167022243) (lf 5704933395) (lf 141304358887647)) (node (lf 118209782210711) (lf 101167217803412) (lf 6107586587) (lf 3277119)) (node (lf 6375596055) (lf 11732696719070564040734) (lf 1062977070777794724) (lf 116558433779736))) (node (node (node (lf 40133852209157) (lf 15033172047) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137507) (lf 745549) (lf 974899)) (node (lf 1812127763) (lf 792728653582860428) (lf 1761367) (lf 3219847)) (node (lf 119307817394327) (lf 104465954168982) (lf 68725718556749) (lf 3293515)) (node (lf 18143888220177) (lf 140200551833759) (lf 7047274569) (lf 12080971816))) (node (node (node (lf 7379382255801213173892) (lf 15436906598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1384489) (lf 7315628109) (lf 974935)) (node (lf 99516071190675) (lf 11879702695) (lf 53332287348809) (lf 3326223)) (node (lf 120407194837147) (lf 106115288703129) (lf 69825498701855) (lf 3211631)) (node (lf 123708011454621) (lf 680003) (lf 1925227) (lf 1597620)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 98531217821735768159698950) (lf 1957999)) (node (lf 1302673) (lf 8560118009301034123400) (lf 6510223437) (lf 68727664902204)) (node (lf 47832447000599) (lf 106114751783085) (lf 123709622509721) (lf 3326247)) (node (lf 720662262378037388) (lf 1423205656064114716) (lf 123710025212065) (lf 1867783))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 3837319128084159971336) (lf 7449976913)) (node (lf 2951695242168969035784) (lf 1417261) (lf 1744981) (lf 1153061708313116862)) (node (lf 1253401) (lf 34638307680279) (lf 1810525) (lf 3178821)) (node (lf 10805829783) (lf 140200686117051) (lf 61029808136231) (lf 138548666662936))) (node (node (node (lf 40134926016521) (lf 17046683727) (lf 40134926016521) (lf 40134926016521)) (lf 96218610196643) (lf 1679555) (lf 811091)) (node (lf 10403094675) (lf 1062944631225090188) (lf 4353854988144777773078) (lf 3285391)) (node (lf 7969822190145161576596) (lf 1515577) (lf 123709890977949) (lf 3244369)) (node (lf 10625473221738958618640) (lf 141300197744817) (lf 57731273269289) (lf 138549740404776))) (node (node (lf 86321394720901) (lf 3837174995301750325284) (lf 14832738501) (lf 8523800631)) (node (lf 86321931657349) (lf 12819226795) (lf 48934106505241) (lf 3227927)) (node (lf 102815008776339) (lf 1531963) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 123708011454609) (lf 1613893) (lf 8255299691) (lf 14228553812))))) (node (node (node (node (node (lf 286739) (lf 16912908412) (lf 286739) (lf 286739)) (lf 6644080675) (lf 117111747322053) (lf 130857723322538)) (node (lf 95118293049477) (lf 97318121824421) (lf 8707854109071898083468) (lf 8389615723)) (node (lf 117110136316053) (lf 8781505959783715651750) (lf 5973385289) (lf 3277083)) (node (lf 1286173) (lf 4501275802401721630746) (lf 140202833862815) (lf 11275395112))) (node (node (node (lf 2483200005) (lf 14228652116) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 1646665) (lf 7449927727)) (node (lf 927837191354318982) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 69827243663423)) (node (lf 100615582834835) (lf 106114751733905) (lf 123709622395033) (lf 3178813)) (node (lf 2214846491) (lf 69823216705591) (lf 9445746397716005191840) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 17046683715) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 114912455598217) (lf 60480388137008)) (node (lf 11879456905) (lf 3984712917445207425036) (lf 414379549934632980) (lf 141304224555201)) (node (lf 3246771085906328846344) (lf 4353710855362368126998) (lf 68725718605853) (lf 3227975)) (node (lf 12819095703) (lf 140200686117023) (lf 130857454854342) (lf 10469531676))) (node (node (node (lf 92919001325701) (lf 139652204838996) (lf 92919001325701) (lf 92919001325701)) (lf 127005875314855) (lf 1925339) (lf 2072789)) (node (lf 15944596496389) (lf 7449485359) (lf 122060287959190) (lf 3326217)) (node (lf 50031738724379) (lf 106115288719541) (lf 9298167940976811344076) (lf 3211615)) (node (lf 106113677910169) (lf 1153027620231119024) (lf 128108608659657) (lf 15302230060)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 3615787041520735256611) (lf 125907571875973) (lf 68726792478765)) (node (lf 918828892453707908) (lf 128104984289447) (lf 909391) (lf 8523833435)) (node (lf 7822122132367603810436) (lf 3288719401) (lf 53332287234073) (lf 3326241)) (node (lf 51131384602653) (lf 12752216218) (lf 9371954918371161129118) (lf 12214255623))) (node (node (node (lf 11074084997) (lf 16913006716) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 44535120453641) (lf 140203773485287)) (node (lf 5435957261) (lf 129205167038635) (lf 1008921229322190992) (lf 572024230804963390)) (node (lf 118209782161559) (lf 3691405331) (lf 1794139) (lf 3309885)) (node (lf 2080595991) (lf 69823216672799) (lf 6913024035) (lf 10201096216))) (node (node (node (lf 1122313) (lf 15302459464) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 8560226109437932765320) (lf 1007735)) (node (lf 7674638256168252833928) (lf 130303739125901) (lf 121510599237829) (lf 3162371)) (node (lf 3246879176145877762056) (lf 105015642742935) (lf 68725987057741) (lf 3195211)) (node (lf 18144022470681) (lf 140200551866543) (lf 130857387475110) (lf 15302098972))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 8486285992611741450374) (lf 7315529805) (lf 1745077)) (node (lf 10182728842672787832836) (lf 7449600047) (lf 53332287348821) (lf 3244303)) (node (lf 10404369013426501148690) (lf 106115288719513) (lf 53332690034719) (lf 3342687)) (node (lf 123705863938201) (lf 1153027619828400288) (lf 128108541542600) (lf 12483723322)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 93469629776035) (lf 56630687899719) (lf 130307900350637)) (node (lf 385055) (lf 8560118009301034123428) (lf 1958095) (lf 2072701)) (node (lf 17044108140563) (lf 3288670225) (lf 119311441764553) (lf 3326245)) (node (lf 88521223397517) (lf 68723570860061) (lf 436900847076180000) (lf 14228185172))) (node (node (node (lf 13221601413) (lf 1695811) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 3246987285079943315464) (lf 1144045712696983758)) (node (lf 3288604689) (lf 1053937981860438178) (lf 6107619411) (lf 140754603065566)) (node (lf 6715326495144419672198) (lf 1499191) (lf 4501428942933745877018) (lf 3309887)) (node (lf 6375858207) (lf 106115691405495) (lf 1892455) (lf 117657945423896))) (node (node (node (lf 40134925950981) (lf 1867855) (lf 40134925950981) (lf 40134925950981)) (lf 56628540203047) (lf 876611) (lf 1007715)) (node (lf 5570224147) (lf 1062946280693907620) (lf 47834326425623) (lf 3227907)) (node (lf 119309428007061) (lf 101167352037526) (lf 68725718556701) (lf 3342667)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 7047274537) (lf 12886278184))) (node (node (node (lf 7379454313395251101828) (lf 16913301628) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786663433) (lf 6241755149) (lf 974903)) (node (lf 117108257235091) (lf 12819243183) (lf 6510288983) (lf 3277077)) (node (lf 102814874558611) (lf 101716973658265) (lf 69825364451415) (lf 3244399)) (node (lf 106113677861009) (lf 811075) (lf 7449976939) (lf 13423247432)))) (node (node (node (node (lf 1409359877) (lf 117660227125306) (lf 1409359877) (lf 1409359877)) (lf 1315075282931302404) (lf 127008023060679) (lf 7449960551)) (node (lf 1433745) (lf 8560118009301034107016) (lf 6510223433) (lf 68727664771132)) (node (lf 47832446984211) (lf 106114751783081) (lf 119311441666201) (lf 3244331)) (node (lf 990879889489084564) (lf 1423205656064000028) (lf 141302345474265) (lf 1867911))) (node (node (node (lf 73735) (lf 1867843) (lf 73735) (lf 73735)) (lf 125906229436549) (lf 3837319128084159954952) (lf 7449976881)) (node (lf 9731940489) (lf 33538393350181) (lf 51132995624981) (lf 140203706269886)) (node (lf 18143619768341) (lf 30239992635415) (lf 53332555817045) (lf 3195205)) (node (lf 12819112095) (lf 106115691372719) (lf 4353927054535982596166) (lf 139648178307096))) (node (node (node (lf 40134926082057) (lf 17047347326) (lf 40134926082057) (lf 40134926082057)) (lf 100616656707747) (lf 1794253) (lf 811059)) (node (lf 10403111059) (lf 1062946280693858444) (lf 4353827965996922093590) (lf 3293443)) (node (lf 7969822186296669536392) (lf 31339772715033) (lf 121510733455517) (lf 3342673)) (node (lf 10625756950164884652048) (lf 141300197744801) (lf 860233) (lf 12081004588))) (node (node (lf 95117487743109) (lf 3837138962656239321096) (lf 13758931085) (lf 7986798679)) (node (lf 99516339658901) (lf 16040452267) (lf 5973401625) (lf 3277079)) (node (lf 120409073901723) (lf 34638710399019) (lf 105785658223678075989245982) (lf 3187075)) (node (lf 1335331) (lf 46734412161093) (lf 7449960491) (lf 14362771542))))))
set_option maxRecDepth 524288 in
private def p2455182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2536020894c925b0fdc4aa49178a0224b247dc4f1127120ae1b28916814b029441548f389e62762476c5e9131d22de29288fa911b0fec479474d865623b2316c36d116d096e021825a84b3010c12c44bb87ea12ea2d9c3f70b65100e1f884028aff123c316457d891a15fa256c48d0af910161f8840480c300fc030441d808a107220dc045083510660228418894f1224253412580820492091c0410245125e24b874c88230fe42084077808e01da03ac04700e9124624884ac895f12442574139809204e209dc049027518e617d888c84e3012c138426f809609ba2c7c4970c7109b6025826c84e7012c1394495892a163a31bc4970c6d18ee24b863a8b2312542c8458d892a1632212c3fb084910861fd842088470fec211496d85fe25b209bc049026d26be46d86c50b0e1af44d785a893bf126432549dd929e1a7a4edc6c50b06169a4ecc4b1023a1372228c41f08a11bc6378809a91ef002447b86fa92031ab4323830f0d56191c0db8317076324041d846d38da600224ebc6250d592756127828093a70fdc33149d18c8a19343108317113d273e2b486be939b152c34d49cb8b261b2245ec0cb117927262a5869e938f04cc1aa49938a96264c4a949c582ee0e3a1c3c16b070d1c16156838c8daf05ac00486d70e09270e31e859a826b04d41aa49c186de0d52241c48109060b6a469c37111a526fe024804b06a126f648c815c937701cc0b149b98d0a1a6a4dbc12b06a926d62bd8577113d26ce27185690b291c2e385809a8853165421484da9363026c0ee870b8dd61dfc38549af8932187432549ad848618742e549ab8da21cf24d4c30f062e269e1d989019202026a378c7790de1269625283170c95268e1bd83e4926719c449947b98a06142c3dc49a18cea19dc407441387f2104a4cfc3a107d526760e683ea9337236c053831d07d5266608a8348932f12c427884c4932b0abc1c649938cb21a6a4c8c12909cd263e11885b4931b045435948d386aa0d4c09588d29317098c1a949898072044a4c3c3a10c3a1ab24c2c1c7014d226630e889893070f041df80a6916b0c9c45a498187a60f54053497f825e05824bec41712e925ee03680ce92f31a7c4bbc659098925d625884de92e7127c3264971809e0a0213dc04f04f525be342869e92db181415b496b855a085a4b4c0710539259e25b856b09b5259634286ae8d9f1dfc36780088e831df43a04963904e19bc3f84961905a19b43f8495f8232052a45cc36d11712576345895b8aa61a7a4acc37306691d5e3ab845a92af128421e48bb86ae0d5418088ba88a301cc22849558b5a16bc44249538a96131a4a3c04f128d254620f85c6929f1964263494d82360464443494b893e10fa4a4c2490b85251e1218282928b04743418346871705cc1c54943864a0c74053472386321c8c04d494183ae166a49fc50f126d249e1b289268ddb1bb404d4185838a061249ec09b0eb21dfc375493b84ce0d4a49cc4b1098d24b6074892c926f127c2cd493582660d5a499c677102d1d463a8845a926312c4262491981be2462497c12f06a924b60eb892692570ff426649298a12249e02f814e924b0e84491c30907c924860a98294923f097c1a94753843a0a1236ec45b0dba1d4a36ac32b0232046c33b80090da61b54376809b123b092c1d1834492370bec10a82ba923307040c2491780be144c0a549158bc6127c21e4913825e0d5a488c41f0bce1732487c681049e0d12486c5e9052d242e02080430691242612785dd0501241e1db838e920b07dc193837907d9240e102821e92031bc43bc873491ff032c053412d825a139a47ec12b014d23ee034840d08a11d3606582f9014d1b46368874d08b523e631285710c9d23de3c086d291eb129432648f3884a17ac21048f18d0a1a72359c4b109b91ac621d80b50869193e359864f0d6123be32a865b0d5d23b633e83a7068d23ae32d869e8797239c053817307960e3a473c2a911cd23a620f84ea8e9f1d3c22d48e787920e32472c3cf07a2029a471c3a7106123862a584cc91bf0ab41c948bf877222fa46ec2a907720e32467c5710d5d20ae0dd838f072606fc46741ef83da07bc41548db878a0f1c05348d9853a084414f48d78a96166a46ac3b706a9234e13180a691a30ab416b48cf85fa029a466c3d506a9232e133829a8e931de43a448c9883e13a2463c68b0d3d231612f835691870f0c35c48c180360fe41fd8450917f0eec05348b984c622e245ec2f7117706fc05348b9877e0d4245bc31f04c60a7245ac31f014d22ce1de838e8e071e0438148b1864208b41b98294915f08c42f68298915b149407b815e9157153428184cc915308b43f348399072006a40dc4b109e213223c8c81b0f22006a360c6c110551f5e1ba83770fad229e33488a58cde2192451c3a70d5d2286313861f113f026c22d86ed0f021d3a44ec35306ae071c09c489b8bd2172209bc1c101be04da44cc5690d55225e12785c0909b13fc42648958aae1a7a449c173071d224634085c10cbe0d2237ac74b0dc7026c37186f4911f154c2cb488d842a09ca445c3fd0991222616f82db04260aea443c00901361b4c3c086ec8db3002436bc6d90dad2216004845b0dae1df43a847238dd61dfc391488383ea0faa232c4650035220626e8661068d21fe24e85510b3521f62a1856b0b2d) (ReplayFast.packedGroup 6 0xc3c512873d13a11c7e36c86cf0da61c7c388821f13b20c3c18b86ed054e28e242ac24714860d141a4830f062e06cc44f477b8eb2131c42d865309661cf4368875d90aa2824362885c8eb30fd41f884c48c47285c4fc89ab10b509e633b89a1126620444ed880c841f1b1440b411786ca142c0a7805900a624a43ae811708b61d3c368877b0e8a1d6c39e84a70806191432684c910360c3c13b86530cba10642e1857e822f0d94285814f00b205244948a07022e0cc42d882a50c02188c51c86eb0eb2129c326827904ee083a51cc1b3035e0e2208bc3650a16053c02c8053029224a45038117061e283452881b3035e1b3c39e87590806129c26486450cc228e24e8ca210805242e3ce883f10ae1a2c34d854b0a8a155443886c510f219c45028a0b0e1602e44e8478f92161e3a42dc929029e133402984028ebb0d942858671140a281c494814f1422016442d89d086671224247864481b30d94285864d0c8e02e453f81a9034e20ac0a584a700a61d7436c8333096a036253fc1df0e161c34311874e822f193432384a70eba1d6c3ac86d90e9e045c31186ea94fb27bc50b889e911703844454a7b90ae20fc3ce889e94f3146c2d34a778cd21f5253ac61f0b7d29ce40d812494e30cac53583a107460fac36f830914861b62537ca6d0db21d4e029875294db086c123827c94d70d1441a834694d31c4410f4a678786299a4d7c9af1335299e1b383e894cb10642e14a638db2298614282010505297e1358306942319c45084a5d83ae052212dc25b0505296e4188a5594aa201a36ac32b0cee0d9436f86d504960d2252cc6230c8d295e10c828494ab20c4336887694a70e941a34a518a16038c08b8148949f0f0c1a94a4d87860d5249ec6470c9a0bb442dc93d094d214e42d8019001e005c00d477f90a61dfa525c3110509276e28d89da949319d43594a478cee1fb2522c3af075a1bb2521c247065a0d240a08282948319944104a3f8cd21ea251ec1d90b3527a632689e9094a1bb2010c27d00420a0a51dc6d30db21bb43118750947317fc1c44a3780be0a0251ac9d30656202a519c53f0b2d28c62d785c2940f010401f814c90e715bc2cb48318cd2281a360c6c10d861b1c43946c18d8220c2517c489091e192a101c203145b082413e4a2b8e82100a514c6d1144f1cf42014a25861e017c511c49f05060bb43254a2180a600ac1424245848a081c13e4a1f893a15242ca4a1b8e321d9c50d825a943b063c2634a1b8d220e9c4a286af1433283c2564a1787ea0fc42644a15861209f2509c8090d861fc2508c691141627d40a44a0f896614c42634a078cca200a47bc1db140d1b5e47b81248a6714cc36b49f58d2206d44fa4a0d8dd61bb439e86d3096a131c26484710805282e0d581ad0d5d1c2e38581de8daf035436b4a09891e123435549d387ea274a503c059062e129405e49e98c9a191c24e89e8940b1a441d48a038c521ab2500c61d0b9127fe11c833493fb189433c86aa93f7037408849f9896614fc26349f786ae0f6c1ad49f587561aba3bfc00f0efd27ce1f783e90782250a4f8c243022a0d6a4f7c041007e052a4f6c4150c3a171a479c7fb11e527ae34889d685f30be42c749e98c421d3a467c67b119d275e33c89d693cf1b7c3a3841a93cb126432649e38ada15d444f49e180b2076c0a749d980be178c14249b780a60a024c7c4b5023203624aac317050924de25a84c691e7006400b800f0ee5223633e824b0689213624e889e909317fc004c0090e420a9a422c50500be178c24f8929087e130c2cd4841874e19f4195835f0e9a20d41a2483d80be143c48a477f80321dfa41ac24b106920e63b584ac906b091c4a647f5880213323f2c3130c991f66123821b05011bd624586f508390ca604e83288f6319f41a247a18382037c09d479b876e0dbc1f289b712851e5e190837907c91e564ca80168f131e2442687b28f1313ec28987b68f0f144428687b2859b0b3c166803c8f071e041c7406380c6033a1c5c31d064a22fc1c580a68f030604231477f802e1dc236ac0410da90296286893681430284052477d8d0623ca00dc7a100351de63c187788ee71e343b947718f2e20e23b6c79b0ee11d963cf876c8ec31e943b247558f0e1d8239dc7890ea918e63ca873a8927124c44643fb809a0fea234c04b0c71109624984248843124c21044238926108a20ec48b0839106e245841a8833122c20c441d87e6107220dc3f3083510661f9841880330064234400f801e11a200bc01708d1006e422801a8ef31ec400d47738fea006a3b8c83d00351db6420801a8ecb212400d47618fb2006a3aac7e500351cee41a801a88c7118c00d43fb87f6006a22ec45d00350fe61fc801a8dc31cec37047398e761ce2398c73b0e611c7639d871c8e2f1cec38b470f8e761c3a384c73b0e111c0639d87008df31cec37c46e98e761ba2373c73b0dcd116e3b6845a81371db404d40098eda0022372c76d0dc91b6e3bc86da8ddf1df437744bb8efa12ea389c77d0e251bf63be86fc8e8f1df43a3474f8f021d3a369c7810da51cfe3c0873e8e531e0439446eb8efe1baa379c77f0ec916ce3b985b28ddf1dc42d944bb8ec212ea22dc75508b5026e379809a8dd71bac04d46df8dde026a004c6df00111b6e36d80088dc31b8400446d586c61b52214c4f50851)) (q (ReplayFast.packedGroup 6 0x16418b8a0d94c2280e142899b8d9e29a2152c457054a24b639b88178cda1f9a39bc737102319b43e74737834a19b439b480f874a29aa39bc1a301020d9442c879f13b6266c40988790f4a0cac1d38a6a8e070c3c52c43b58cda1e72152c4570dda026c38186d30e6e05ac19885b1054a198c1c486710cee0ed2406c45706ca142c199868b0d3615542a2854b0d3a0e5c4f7811715062944184830f07d60fbc38583a106ce06b40d48a111056052c524827904ee0d2c40b8811101e24b440649a18a160d940a78149125229fa1c3c661096a0e1a496c58314f1036606c87ef01b21faa42ac341050521163a78a451406227a420c54b13711fae33688208d9312d419786628c6709a42e440d981b218c61bf87a88adf0cac3f5437f8cda1eea06cca5b01b21ff41b2868b0eba1fc41bf869d0d3e1fcc3fc86130c16155c2a585450fbe1f0c40087570d8a20240bcc6710406038407180eb0346067c0408087011605e2101c3650a1619c450287570e2e1d3c508820315190dfe3f8868b06ca142c3ae8697072a0e5c3ef878b0fe61fe43e1837f0c62182434c856f10021b144048671140a18cc07080e301d6068c0cf8081010e022c0b281790e961d0c3ab84b30a6e13142bc85770806017c36483170946192c21e862508391b2642086f10e161bfc092814c82f3059450286090ff61e343fc87f30f161b840ff877302f205c400b8943014e0aac16b82190d920eac371877b80b20c5c53046c986621ab41c4863f145918ce1b2850b098e1334508877b096612d453e80b70eae01645108a610dc115be3fd878d0ff21fcc3c583650a16164c31186c901c2038c07581a3033e01e404080870116059447b88db108a215429784b30a6e23cc26285690ade1afc31980a702e21dcc0ff86d30d9e1bb439e8a25080521561b2850b0c4603ac07187fb0f1a1fe43f9878b0eae1b840ff833110aa1dcc3f6817902e2037c00b835b014e0c0c1558606908b0d94285862301d61fe43f9878b0ca619cc2628805108a14bc29b88f30ad218bc35f48458da2268439e81d3108a100a318c37f072e1f0c3fd878d0ff21fcc3c583950fbe1fc434583650eba1a6c2a5854510021d4436288090ce224cc07080e301d612fc0d1819f0db20204043808b03fe0cc442a87730cc61fb40bc8171125a260c00b8943014e2014155863114bd24ce345869b0a8a152c3ae8a8d1506045a1bfc7f90fe61e2c1cb87f10d161d74305869b0a96200436288090ce2281431086470d561ab418b81b7074e0dfc36f8a0d0c02038c07585b10db1217e1d386ac8fd70e9c1c447a58ce224cc3d2885f0fa61fac4edc9db03452a463368878951f12cc2624a8d8e9e1d9c3ab870f0a160d94508867114fa077c1d48929029e1abc02984ad1452206a545c66d105929ce31586ac941b0d94285870b0dda1b7c4948149029e1cfc37e8053141a100c0038a728f471e8c423889e81b3296c06c8a8693b702041b3898313b52a260e9811b02992a1e3368862950b017c21d490b8656242c44f830f04960a0a540c5131095290e31086ac8d9b0f9409a894281b31a2c3ae80d90d3a1a7c309860b0aae152c2a286cd01c2038c075866d105a215c3e7883f0f3a1f9c43887570346067c37086c502ca0cc443c8a4307091b3633686cc94ff014c2858a1706ca1d5c36887010e7a100c264881b0cc2194c25a890b024a06cc48cc1af0709242e02c805314d60e941d1889e8d9b142c1b28a17105a215c43887570e9e1b1438b88790ce228145088a7b0407016418b814f14c20a1414180b9043e192c51086250992198450d40d98d160d94285875d072a0e5c33686cd01b2038407180eb1216182c41688570f9e20fc3ce87e710e2068c0cf86c502ca21e43388a430d5e1ab431e863f12321d5c10186e1028a298248cc5690a5e15dc48c886909ce13ac28d8415109e281e02f843c84071a2c1b2875d0eae281c370866104060e22485c0eb01c60384345869b0666151425f8a07121620b2503c6cd0d160d94285875d140e20b43e7883f0fce21c40d1819f0d8a059443c867114861ab431087570dc20cc4331820d0711290e1d083a713b60d9c40940d9872e1a2c1b2850b0eba27bc50b882d1486182c34c885710e21dec47d84c70d8a036432984b3096a21e419b8757140a282c38086e3024a01640a54a43905a242c08bc50b0d161a6c2a28333142e1d7408b46cd8d160d94285875d0d2e164c2a586c90d9a1a6c3ac89ab0c1621643cf87cf0f3a1f9c31180e101c603ac0d18079010223dc46d89db06ce204c33b832b0daa091c52183490c8604fc46b46d586ca19dc1958a6b074a1b6436a49db866a0b441f246239356278431181d313b51d762aa820f8c221a6a06cc50b142e1a2c53f875d072e0e5406c860b0d3213342638661096612d41b289ef0eae1b44387873d041e1c7e02c8317029629844e88a210e3d083e53f8365041e077c4e881a9105503662858365142e27bc53f868b0d360ccc2a28a83041e2a0432680d90e9e29843ad805f094d2a0e18b80b90c992a06285833314fe083c5284a7f8cee24cc362881094a30d94285833313de191c06c8a7f0bfe0cc451cc1ab034e0e22107c36513de0c3c3858a11035606a40a582770696083c40849db93561d644f784cd13f226824d5c489091a16524d0c89f0da2) (q (ReplayFast.packedGroup 6 0x78c0534a0d922205ac4a849ed8cda1fba4f2c0370cd611fc20849db816602d432649af816a02c42cc49ab921e093c32f85c08c1f1a1c307869c933f076c0a648878496091c44344fd8d02047427e8417133d268613c86ec933f0d2449cc66109bd24ce0a5892d81c603ac369485586be21540a649298a822476344869e92171a7c34e84750a821d4247ec5730ad6227a3f1c1f103c6260c3f1480b8bae202a450c60b0d0e1a72444c6290c42227a441c02d00720a6a42dc1d7111d213612185c4901f017425187ea9017189c32547eb8baa105c21e47e392860f9a3f0c49f0b311e964eb86570b7d1dee20b85c48e3f1a3438f47378962136a38fc68f113d139608a84e48e2b19742df47038d1e1aaa36ac4a510991a6624f85e30c95188e32c82768bf30c9c1f7447d88fa16d2282c349068a1b6c0d986ff0245140632984b1096a170c1dac6d30e8a10621d1c2fb042a0ada1bfc8d51045039e02980e7029d0cc632d86ac84d70dbc4c1835306aa09ac47e42a5896e12e44424279865a0cbc36942778cf615c435542458cf6136c4f686aa8407140426689f907fe227a0b5c30304d903561c280d507060e142fc816b0e121d5a0efc6130d3906a62798938834f141425281db11ad05e62fd8662822f193432384a5093a228206cc54b096219ec2b8895309ba04fc2cb4099874a0e8c36f40038bc2000a048c39512dd000e00187ef0fd6000e00187a900061ff452d80d900061fc4048868b0d3e152c40085550a8a00143e187fb0f1a1a7430586130fbe045c404809906f605c61f483ef064a236a08bc7c30fbe1fe43f9875706ca05e2048ca5b01b2000c3f883650a1600143e187fb0f1a1fe43f9878b072a1f7c345875d01220dec3f683e907de19dc195880d0f260e841928943068a243c46d81c3048e20240cf86af0d5a03843108a0f12161d3c4f08a1a81231a2c1b2850b0eba00143e187fb0f1a1fe43f9878b072a1f7c0d388010132202408b86090d32182c04883eb077e260c04081a303420b6c16f888901ba084c01c846481230d942858671140a0c244a181a502e212cc26284c70052038c506809100be1bb439f89d082e30d943388a050406227c07180eb0121045e1b2850b072a1f7c3c687fb000a1f0c34581a710020264404875d0ff21fcc3c5869b0a8a06a40ef8621022e1d5c07080e301d61b840d1819f03fe021c0408773130605c44a1888283bf191c41b86ac81330f0c04c8882835319c433a88090ffe0f0c2c188830b520c244f241a78eba1fec3c687f30f161f7c2a5869b0c16188c07080e301d6068c0cf80870102260c1f5830912860b2c16881710ee607fc36782170e22090c10f827c8007000c1bf4169835206d42cb409986120c944d74003950e296c06c8a8b00060a92049c2ed05ce09f2002c68b072e2252001c3650d16182c30986110006038407480e301d609dc04982790122203c002409181222842002c50b01c203a413b80eb01c6001425984c50e3e0ed41b281690daa02620b4c3310cc6082c1068207050209f402f8309061e100c1f5873d07421bac0b4838881330d9436786d30e221cf410f840313b20c2418783ef0dda0d9c39b87e0800b0d9428580e101d209dc07580e308b61c540028997098a1984122836501c209dc3bd86dd0e0e1d3c3ad870d0df61d4440586d901321c0c0ef816b024a0c3c151814d0712017c17784a70c95001607480e301d6038413b877b0da21cf422d871506ca1304201805f000a069a3bdc0e10e3f19dc3d28a67070f19b440942798a161a2c070861301d209dc07580e3135619b43f387cf10b21e7c3ce89db0346204c03c88f70cee03841b2873714e1024e34583650a16000c070861301d209dc07580e30c22182c2a58545098612fc40787510126024402c831714c5024e070827706ca1d3c22d87450e2a024c0d38245807e00160218005043e0a020d3c0e104ee1d441b286d910160cc43818663061e0912049c6750ce61e9420e8a67150a09e2001c6110c26182c1b2850b0d1627bc50b80930d3e188c26384cd072e198425984b5101e1b44001873d0e3d000e28584cd06ca1d3c22d86d10e1a1c8439e885b03be025c3bd8a390806000c15340938a160d9450b86110c26182c34586990aae152c2a2880f08b61b740d387210e2a1c1c04a809300b20c5c5308285054e087c1c38a210991069e2858a1706ca27bc3a789a10fc61c3426481df0cc206ac0d383848fc7142c50b874f0e1a0d944f789a10fc6014c0ef81a90295203e33688568fc7142c50b836513de1d3c36889a10e1a1cf40ef877b0805026604c832b101e227a04cc32b01321f8a41bc309133d2036195891c8fc70e8c53547938656046c529477b86ca0cce41581a912510a961b2868b0d3615542a2869d072e0e5419982a5022e038407180eb076a09dc3ab86e10ef60ccc3ab86e106621b74383880b113e05ac18782a30c8e0bbc1c44277906e1e4c3f187c713b609da405c0e112591c0e3368a7a84ef28d433b880a822f0d9428583330d161a6c2aa85450a961a741cb8a17022e24cc3a786d115061d14386875b0eea1cf40ef8097035a06a4524882b0296106425380530c8a1934201857f04ee132433984578cba170a152c36506661a2c34d85450d3a0e5c1ca8457101a038407180eb097e0ed438182a51423) (ReplayFast.packedGroup 6 0x15c427a8a5e960f0e345838392961b103c2da48ad8c4a22b2585c6d50e3e1ab2584c4b1096a048a583c1c3030527fe08189fe89cb093c2ed85c5112210542724b0586620d12468c22711a10186010806096071a143ae86d496031b6c37b80ee82d717342e3821102d52bee05b8afa8eab0d141a3811f110d09b6170826c847f198c35385c0845708fc1158754915b170432b89fc87f722b408283fa958b2b1426e4ac18bb2105c56048cb84ce17a453c88ca95b323fc31c4ac195822b6257fc1b309b92bf64d7828295f702ec2cc4af98ada28ca57bc4b901a6137a57ac6910d592b6626d86590cba1abc56c85c284df0e341a982fb04dd20ee1f983f5107615c426d4af384ee16ec33147c9882e1f22573c041008a1382023c04715cd2bc62b88a48954b199c41349e783b22a92245c48b13cd1e66020804512ea1e62577c09d037e05640178076923303cc07e876c81ab246406a489d802a22724b5c96b10112bb63358826919b04ac4664a5184ce2942575c1f703ce029a574c12f11a9003e007801700321d92024c3710091260613485cc809301244c088d295cf01bc0534ae586e2299a540c50b150101362e7804d0b9121ae339867510d52b8e2ef884e95c319ac4304adf8cd621e244ec2691139103620684d295bb06cc0a64adb822a2b661218ad787420d423fdc59b0a6215f2009c7fb0025031e3fd80c6916b1fec45a41bb8ff606ea528c7fb14a104c63fd813095631fec55847e38ff61f8a507c7fb141d05c63fd817084d71fec13546cd8ff61b324f9c7fb13e5003e3fd800e802f1fec00b47958ff61e524a1c7fb12850e2e3fd838a80331fec00c479b8ff61e6a4c1c7fb130522f63fd88bc93031fec4c048db8ff6236a469c7fb11a522ee3fd88ba917f1fec45f40a78ff6029a56aca791219102e20584d288db165c236859895a702d43254a3d894a28f242cc36312891fee3fd885895a3184c4dc4acf80ea0a52566c41709b5156630885590d411fee33687fa95970dbc564c1ed07c92b1e0eb8596943b063450e4ac58cb227f2561c0ff0669085610a826c958304542704abf8aa62af61cc896e92b3093c1a148df845a25623d8c4d70b850d2e069834885bb0cbc08c834885a70cac3d8401391be0ab416982dd002620b21a1c34b0caa0d0a50dc5451435004e15682d30026237c16e838b05aa089c401496b8cf61ffa472c65f0ca20d121ebc6d30eb6129a169c2d30e090f2e130896a85bb08a416e861715790b4e156801311be022c0408019117e23941c981c307960f5c538830505a6181a55ec61900312ace4eb880492af01744ab47b1874e1ec246fc17b11bd24de071893690bb18f4314859b0b2a076c42e4a958d1e15b43558a8d8c7a1652492c9250c8d29be1ca869c94d70ee41c84a2f896215c433d84da94531abc17786aa85670ee4159838c930b05ec1c746038c060e32063c04707de0fa417b80c7130928062cb85990c421504244499f8de21bfc092496b844225aa4c7c243140124f61bc806d02b1132e33e84ca8087010c49e450f80b2267a280c3f50a01016e02d850e8023038c4c7400b8022002a504c54b12dd24061f88a28908b282448044cb94122112101c4cb040524f6517893c822f28bc08b45018cba140251dc35f14dd286e2478a3a93c70d7c53549a1896e286a06cc4ef01b100fe01f89a08a1f143c4ab488989de2a3236ac48f1111122624486d491fb123447e48818d062202443c043110d26ae34089aa936b12344da485d891a278a38ac67f0e2904c60088130854b0fd415247a390ba1e8a45dc049117529e62f48a7894eb0db4559495d872e2572405c30f101527b61ca89ec941b179c506498f865e263a524c4f114911bd602286f481430274050449386ca1f52026c04d092510960268424884701342114a5d896612d43708a5c84df08541374a5d8e961d5c20c8a749343016402989a089f3047427c8a5c8f070274036813b02c1002e0c080150016119c3c18a95072517562ea84170e29192605c80b70c911c5638a84de9577099c55a41c1864e070255cc28707c92ade3358802956b17a42e64ab38c5a098c18f8ab3005e0a5a44ec0491139108602684209567027c03a862c9563260c09a80a6955f0edc1a943c984c60f241a94aad82720d52555c3630fd923fe2ea862511fd2aa613085c8954f04cc2754aa589421662300c6850d550d5e08a897485431f3c0848a968097187c15086008093012402583569547075c2a9859a9543098c1e9835288af115c26f4a9f900e0e543ef4a9d8c2623c209cc0df0271226620f89511132138a54dc237053d2a6634289d6952f1d9407c87ce952b0bf415b4a938cfa291437685750d5d2a3633d85710d660cec46741319306029c098835489970fd41f884ca838301c414f4139838204e2541c26906ad00b60ae802d02c129fe2ab81a894f70a5c063829a94f308dc11283fb0b9923fe20b867b0ae216fc32b86aa837706ec47f4a7185fa0c0410b4a69929e1a6a533c26706ad298e093835694bf127c2ca4a598c4a1702528c379064e0c7c4c180a706b304ac1ac4a39824e22b2516c12f0a3213a2512c32707c924762a3891c832706340c9859a9443150c2b68594943715ac21448cb86e2232a508c37102560582173c2e705c6170221cc43f087213ec20e4a0f83e2)))) (q (q (ReplayFast.packedGroup 6 0x79c4a1425d856209724bdc32712f50afe14082bf0505004e00a82ad00262c1a0c2c185141d13460c284d082ab06140aa4a9b830a2a6a43ac18510e914660c28518967b061459e4aef830a2bba5abc18516ad29460c28a5095d7061457548b5830a22d20ddc18503752ac60c28ab08fc706143f14171830a05c2135c18504d527ce0c289f28f0306143c04943830a250a1fcc18507f1118e0c28462918306144604465830a11921c5c185071511760c2845c8f3706143cd4983830a260a45ec1851179236e0c288da91a706144694497830a125a45fc185117d029e0c280a696c3152c3504a31883228c236bc0410dad2cc62ba8a0b0b2d2b5e28b84e2900b0c4c32345b7882e176431285d5022a2b5c24742f98b6e0be2302c5b70c090a6e14d8804931f263c402433186622012554caa91009299e533880486d30da4402493b9276201255dcabb100909be2db826e9197232c402416b82d62012541ca83100929465288804913b2274402486b8b6e21aa44dc89b100926064c0880488a311444024ae595ca2012026c04d10092b5656a880491d323a44024ab38b6e2aca1e5c3cb1009226644c8804956b2ad44024a7994f220124a8c951100928365068804848b0914402426b84d62012319c633100923b64768804921b2434402491192222012464c8c910090996132880484c30984402426984d2201220fc41f100918d631a88048c5f18bc402426784ce20122f4c5e9100917ae2f588048bcf179c40244698b6e11a2138c5b704e1163e2db858e84e716dc13945cf8b9e20122e5c5cb100917262e488048b9b173440245c78b8e201231bc5b70c6d10962db84248bdf16dc2f744238b6e108a2f8c5b70be127661f583e906420dea248c545166111ee23d849093ab093c2e040b384fa02cc14049af80be2752171c05f06c6276448482e305011e7e4a781168f1b076c4d741858f1a19b43cf401980320aea06ec0dd0309031e063815c96831a2c0ef44d180e604bc4bf88b915d5133e26784d102c528861db838c93cf127c5108b0f0ae215442cc89e703a21b545a0864a82ab2bac0aa88b8959701cc1bc829e90bb11cc42e497f8a3e25fa54dc3ef07d20c9445f4875917e21d2539c3b7159528060338a9a929f1a242a0869a8fcb184c3f2494186261d4a0d8c3ad036100be01780ce91471a4445141df872a077a455c6a91401073e08d81cf02910b8e17186f4886715341b1850b0cee03a40a78149115627e44a78597128210cc05a811b004611ac201873d0de61bac368857d075a29ca5afc68b072a27225aec39911e125062a68940941f0fbc1f483c1116923162ab88fa8a33283c0d044f589ea12842ca43fb8052100a14dc0730bd60a6a0afc0730a320dc40978a2d118a0fec0af460f8c1e194458e8750961b17b458641858a7606125adc30f062e1bc2094c12909d12c2e1e18b0a96b3154c4ef4b5787de0f9c0fb88be804b009406986d896ab0d241a281b302452d4e33a87fe958b19ec562424d8c4e09342e24b5180ba2d3e18b828290bf1a4442f4b4d8aae1a6a5a5c68b0cc524ce08e84b109be1df41a48945048e093c12581b70916106c02c89330e891fd607587f4964b17745924b49862e0c3c44f49df8c260e64350444f93be113a2dfc61f0b7d283e50782a914d52d1e07484f8968b0ad41c64b4389ba136c090848a96831aac32782e50e3d2cfe1088352967b2bac4b04b3b8cea105c2ec85c296730d9c1a94add83562b7259bc11d10d9242e3a8868912152cd61958858912719841a248759126029a402c8750cda2012599c7ff0cd221b253fc0e914fd24e634189388b83174c2e042c58c8e0b1413e46058c0a0bfc2c74b318966131a597c2790416198a596c6750e6d19462aa8650965718141d146518c2a1a82105c65104160d2258ec689163911fe011840284bb097410b403788fe00da588c805083e1ffa547c545151d2c2e1b5892e935b0d141a3825704aa25322dfc5ad0b7d24e608e8938931f19f44c7493992722512198c11d066226b41a1440d820a1032577c03b07f11de602b8b1081f7043407d87788fcf08cc3f3436986d224ea533c36914cd0cc633e8331128929763348802836318a41258b04835f06c40d788ef068d26fe33487ec8c1b12c44df44e58d021392025c60d009528be2778a2e88a317ac22849bf8ca62972246c48d16152176310885c8eab1a0c3aa44e586c21392366c9bf0d9922361d6888c915b19e4456448f8cf2123a0e3c1c715dd175633f85d48d270d944ec404b8d26012a001c275000508b61bb822c88a3147c228448b808a122a574c36f15d124f60fb893c8f73164c3dc4ac386ea2b0a10ac2fb04292ca62f0828293e327c40a64b278c32185c479425b94c2096a104c20904b12c9602f828296471dbc2564b2180da058a3f3c223003508b63e787e7045a2b0a58fc3f307ee16fa58ec5450d3d14d656085d9082e1aa42e2422b846a08aa0b7c535096a05ba4c7c2d3131e1ab201bc0370821267e020899e952f1f3c3f38013152d2c5e0758b16963709e44f14437886e10fc2ec841c85d70bac2e04b198dce1d7a4d7c9af02992c5e029814e8a93152424e859a962b1a3c2b686ae8f7314443dc87b4962703d408187608f4b1e944ba4b1180ba221a3d2c7450835123e31287a4891b123c246864e961f) (ReplayFast.packedGroup 6 0xd0432585950c9a292426e85f708ea12dc36e876304110e762b88ae709aa20ec1ce848b135e259c31184e18c421b54244847788da16542a889b0873b15c457384d51076279c5cd42c989ee15c433b8ae709aa20ec3c283ad075e196438f89af08ea2c3a104c5950b3207642ad409b8f8e1e141d683af0ae213dc26a867706c6047441d8ae7067a1374270878d0692196425b84150916090c13b861d0b96174404d805f173d026e2b8811d0cee13dc270841506c61e1419e834904861f1c26e865904ee18742e585d1075a0ebc573878d01361c6c5228729091612dc26a883b0d2e0e9c12c820904022c3c4f386d508ea11dc4f4839d05921c8a19ec661067a137211fc23f06911ec62b8865d0b76136a11fc7b1047d16ee32b85bb04ed1f1e3c2857109ee2b142e9834111591e16467868514b51de61b087dd0c9f1a1444444f58cde2a1a057c0730a4a058a056c0ad015e1662250c0b90b2911c62b884f706c219dc3c287c70bca128446788810c9e23bc347868d0242047c1a282ed048e1de42448595087e11c438f888500560142250c36109ee1e143e385e50ae219dc1d78b9d09ba198432c84b9096e0d2413b82470ef22e842508afb09ea10fc1428471005618844424ba18f8e1de43c28b9f893e297c36a8471087d2e761d683af06c213dc3c285e50ae204741a08afd173726c43f04afd8ae22bf457dc57115f5242e0a4890b029520e636e883897331b743b54387870e1fb25cbc36d04ce2aba518c11d02361b7c4a6874714612e565b4817d014d2e4e192807f05bd2d3e187827c95cb01645a742c38c960b0c322498b9306262c55842f585ea09ca45dc8b5064e05cc5b4459392fe04bc2c988ba86d703d4093836a95b703f407987608e2b189438a848f15b61712028c31700a20a12465cae5024e232a5c8c6130c8d07ce0f980a6928f184c2f0831312e5114e2e5894708a52e3e45f838c971b02a44d64ac189f615c45604b8b86e60f9c1f480a111690a9615284dc91b70f1c46d88b503fa0fba0f5c37307ce0fa40f588b485fb0e5c48e40c185be0b5c06081bf837e0bf230dc45f08ce186a0f3c37503cd2e260f581fd014d2e1e127805f0bba2c943ec821d06160c444a64b8583ea0faa1afc35f0bb90bf617e80a69707160c35d4b8180e20a625bfca9b07ce07f445f4b7d825e0dbc0fd816100de260c4974b7b820e0dd40ae47eb8e821d4202ac417093e1fac26f84e100aa12e42b986d90dbd242e058870a8ff31fe44854a6f8ff229ba5b7c7f916dd279e3fc89e688671fe42194b5b8ff22d6a307c7f90c1d2d263fc8b4883571fe40d548858ff222124d6c7f913591de63fc877896371fe458d499f8ff2267a38fc7f90e3d1d563fc875487631fe41d849b18ff226c2306c7f90c1900fe3fc803e8e471fe43914a938ff22a4a443c7f9110d03563fc80d4854b1fe415249a78ff2269a101c7f9040527a63fc89e881331fe404c470b8ff21c2a4f1c7f913c529163fc8a44913f1fe444f49018ff2240253ec7f914f9116e3fc845a8da31fe436846dd8ff21b723a7c7f90e9d1d5e3fc87568dc71fe437146f18ff21bc2376c7f90dd9026e3fc809a8dd71fe437548358ff220d23a8c7f90ea11b7e3fc86de93531fe44d4494d8ff2253249acabb04ce24d42104b7984ce226a5bbc98313810ca60518328867f197c19f85c296a3197c19f8b3a968712ac22648a9846a22a259ec627061a192a42bc5030a9627723fcc7f910ad112e20f851b08952c8627887368ff319b43fc4ad7883e2b5a566c52703f616aa219c1d7086524ce1af89328a6b19e429a49ad8d0226b2560c6791581213633c884c935f1a0c5a141ab835626c2490c67f159917762ee89ae836319f40d841af8cfa06ba2ebc379124109362eb824c8bc7178c5a8497b86f22c82094c51f0251228e0fb897a90bf19f442f48018cfa228a268c36f09a106161b681848b27027c59e440d8a4a1032294c5930a5114b62c9852c8acf164c2b346cb8b261b2a257c593095d12562c984948b1b164c2c645a58b4a20022d4c5a91001169e2d388008b5716ac40041f983f220020fec1fd100107960f2880083d307a440041eb83d620022aec55d100107ee0fd88008a2b1454400451d8a3a200228dc51b1001149e29388008b43168440045a38b462002255c4ab100116762ce88008b0b161440045878b0e20022c0c5811001160e2c188008ac7158c40044a9895220022b0c561100107ce0f988008b3f167c40045238a462002362c6c5100107d60fa88008d8f1b1c40045218a42200223ec48108f92dd620f85cc940f17942898a0696e704742704acd89f62b325b8c59b0b2e02ec47e498f874e263a191c37513fd0c6e191831b014d24865758263124222e2537ca3b0506016436f48718d1629ba14dc26105352006438866d10012d2e1958b4a964307dc5904b6f8d0a0cac1ca83a7000a1d344788b1d0ca20352464c1f704d50dae1b5893d13060d5228cc2b508c90e2e1c58943059605cc28c4129883e04a228bc51711912db645a83e496d72bac0b0415f82be108c5164b69917e0e3a3f1c7e313e52d9e1bc83dd06b222d2426c6250ba6105c42685b696cb0f941c7817311692d8e1b8893a960f04ac0534a0f823a1d32319c2690c66261e4c38352837b0fa417a81bd0196029a0f3ca9b16ae)) (q (ReplayFast.packedGroup 6 0xedc203c87913d62082152c1f705490d4e4c184af123e117219cc04d09a21094292844d06e212ac4c1835284ef0dc423b40af86e2293a047c371147214942f684d100920a2c1498aef088a101c1098221099e023c1e1891e811f134404781f715d6260c183861d071a21e443488210d2209da047c371015e040404788a30671133e026837103f612e450884cf020216ac2d2808f0d8a164445184671306029c31b8306881b123c2f6886280771094119803b00721ff4292840d097225ec2268479095d123e024828b009a123c26e84db00920134270877089bb01341b8812706a229341d083b710ce12de4f5881c891f0134211804905160a4c1b88a2d01ee137425b848f08c61d841e185ef06a22abc118812b0f221cec27a86c31682006a27ac3c306e21aec1f6858d03f512de26e80f7009a108c51684b7009213d4270876c89eb0134024828b06e213ec2db44e1844a17ba26ec04d0092136e11b85ee897307ec2918162896f012442580f7091e18e411b848a891f0124112848a81ef049c07b8474891717bc026447791722daa23ac37111722bac0ac428980920dc4144806d13060d42214c0730a4e0582024c04908520612235cad90ec110d62e9843516262022214c4290bad115e27d84170bb20a36339845680930a34131846b009111c61a783e480930124146826315d60dc40b0806d1306234a235caeb06e204ac1a78b6c889f2bac1b8897b160e057219dc06d0673260c1f2428d86e22d9c19c8294820b15a4553404982aa13b402683710092147436285270a461b1c08283e50742260c1db806d052a0a7c12f834f0ba20564070833b051e113c146884b109a219a227ca9915b50a36462828d091e1f4a147c86f13d6207a146c8c50f91041619383dd11a501260aa804d06e20a3c22788b5064e2d9c09580491316097c14681590a520414216444f809a0a3c0aa837107ca260c1e1806d13960a7c33285ee885b108c516842c851f013426884250a4a01cc0aa84ed06e211c418488b5064e2d9c09580490486097c147815901c211ac43788611232174c31287cd089e1534495446b939619a402685d308d6272a238c4d100e601340aa837107ca2b2c14a83c30ba217b412189cb0cd221a4235ca13086b15c4456433d8d8e0cf2216c0f70eda18e45608760871714e42c6433d925e13b452683511396090c291886710ca212c43086850a6a275a19dc87b10a22134436433980da260c2eb83e4809b0dc41338a51009a0ce414a404d809a0ce6036826a809b099c1b8826b013e01341b4836b044608cc48983c306710136133837112262d8c1e1896b0742232c5cb804d0c3a21e457a8820809b099c026433988ca18ec02642a586e20f9213dc47308de10d20f4c1f903d2029a11fc26116e90826385814c8403149c4dd41d990221f0a0bfc17f072102b625089b10b2d026e3c285710402026c19d8a48813713dc2b882010efa1e141d3820903b2026c1d08b2d149202b408a8341105e208c3e887bd138a2b0c0f682c901fe0dd43f3821902b20c2413d87dc840313d410440ad8cee15c427b86010f0a0cf426a883b0d0a076410482a5075a0e9c11f84a1015a2bec2a785410402135c33185bb0bf6106c12cc7470ea1080657384dd069212e42de841b0e8a1d2c394874f0e3a17fc2fb869d07360b1c1008259043a1b4a0ecc20903b20ce42a988a6867308240ec86770ae20ce430088a686731e141d784f70ae219dc104833915ce0eb4250859703ae135441d82a50ab608fe2b8833d075a0ebc24587b10b7216f411f41d98cee13dc2b88785067a2b9c26a883b075a0ebc258854d165a076426284a10b2a16ec235871f0cc50ce604d8785074e0e8435283390ef2193c417882313962e2a19cc3630f0a0cec19c809b075a0ebc33b88a50aa61a142b884f70942274c57384dd0c0212dc27042a5854a13d42a68b0e85930dd456442a589ee0a9447f85df093e09dc325864515f60b22152c6a50136272c3c286a7161e188427b85710fc2073433b8ae709aa20ec04d8785075e0e9c1d082a51032208c1f483750a82153c3d581db09950a963c283a1054a1f142388b8b0f810a9627b85710fc2073433b8ae70a7a127c2ef809b0f0a0e84216882f07d62e2c1f4837506120e2c3ee835d0f7a19343f4805f14c2047423a8753054910b62a584f48413026c3c283ad075e0e9c1d084f70d4a1fcc3c588070fde1fc434282090fee272c2ef8b0f0a7a154c2a0854f0f8609dc45586d5039a2bec1f589e90716184c3ef4429863e2baa104c09b100e109c104839d956e1ff2104c6850f0a0eb41d7857109ee19dc258854b067a28bc57984f7165a128424541d9894212c42628429135d026e27b8677085a026c3e38785075a0ebc1d383a10ae21354352839d01522bec25084a50a7a192c2cc864d0c3a07340ec860909b6082423b87ab0f4e0e3443a82fb009908261048a7689b71b2c351447786f229041f2866511761f3a236c26108c510b604d87c70f0a0eb41d7857109ee135433b883b15ce154413b86590d1e1a3426d842d0942177c20d87450e9e11b423a8648885b122c38f842d08ed156e4b384e08aa313dc2b887c70ba21e1435386650cce09142588862894312842cb42098bc219dc27b84d506c220ec04d87c70d2e1e141d683af0ae20e7457e8317094a) (q (ReplayFast.packedGroup 6 0x26ac12788910366010433b85c5163e016c37186f10e961cd441683a1027a093c2ed836110060ed43e7895d0766026c33784190a4a218a1dacac30592086450a405b86c2093c2ed88910c6219dc58f8547082614442e282dd0082046c0fc85af13560ed4172853b08322e1c2ee805f0a82252c015805a8a8f093c2ed8361023a2242209c6310826296a2a0c0b7124e08ac4cd4413849e176c1b0867711222c7c0fc89ab15ca104c020811b0cae16bc2d6851300be2c942ee813f029e0c3c385805b005610fc24d8643113e151c34d441386c2176c1278ae50cee0b7458f81f90b8a22442d78045076a106408d830f082514ee3a2874b0da61b8c11589e08a7319bc43143b5964a00841da413f828204fc115885505ca253229ac4a70dc61d7a292c6770bb60d8412784170a4a131c11582250a09149620b86770bb60d84487824f069206cc2a285550e9e1b4437d871116aa000406984c908562424141821f05ca0c4444f44dd8d8a137227ec41f0b9a2544121861d160913d633787a889c326c4058895489bb236c0f544db93060f9a268c32b0cc5133e024893a89770c5415c43bb8476057a118c5ed04622b2a0bfc3bb02fd12de08e892d0f4912be08e84f3029512b6118815e88bb11742318566891f2d04403448b89121912025c5ad009511de5bc8267130d11d62ef897288e707ec36283ec88e315cc57f446f825e0dbc4e0859300de260a077c8fb132e00a4077446b8a822a544a7420f8a9e083a1b5c49f0e9e227c3a2841d0d6210f401180b111ae0daa22fc4911732286222bc50b0739113e51484a10dd9113609286d70dfe16bc124874914c911162d7824914b110d64f9815e84af24b40d4405b849e1a0444b88910b5e253202ac41700b619fc27e811d04aa095c02a442d8c22227a212cb1b0dd9104e3a386de881b13bc262440786ea07ec36383e887832d040af43718cd220221b5c3f10fd6101205cc0b902990d6636c81210dbd0d5e28a84e282f305e43a7435186a2166a1a9c56d0e050d462988598869f14fc262434b937e2052175c4c5096a12cc44241f385de0baa0f2c1e503e50cf618a88f486772aac3d443398ad216a2183c7ed01361ffa17cc691131d0ae6251864c854b221c1a442898bc21894144429d842a0e32144c24f05110a3e0e983af051d0a4e29381fb02c50a460eb80a4838b14ec0e2858c822f174c08b41798bfa05e2030c06116510a3e08d81af0aea06e2145c3bd16c90a26456856909c909de0e9887284bf15a4490423f897e198a11ac6870d121d42115c01f004e0a02112c32f069503de32380f70c8907e633b89d4837b0cb452289e283071aac35683af095905462f28150808f011c4bf403b8962149c04f806f0076222c0b1415f902e1f7a0a9c1bd07cd05461b28a3680eb027403a404984ce17ac024412788e611bc21f40f781761c8a06bc5eb047d02be2b6868f15f228a42508b311361018e25884ef0ae20912026c0d7023a12ea024c36d0782260c45a89688077029c02381f91686058420a83568037012400d829106e20a240a9833a80370dc4031891300c60dc414588b5007601240578277022a049c07b850302a20134070803908c61db42588af112a61d8400d86c309e901360a880af04ee049c024804d046a08dc3b9404d815e25ec1b8816303da0734227804904ee049c0a88aef007603dc281804d084a018c14588b5053a17bc2268499095e117c230845d030608bc0af84f50d86166c2a6854b0fa1057e1df8637060e2da415c415181ee02bc026842500c60dc414588b5007612f4024800d042608940af8151089e25ec1df8aa1060e18dc2308413095e11320a8c06306e20a2c45a80490446089401d80af04ee049c25e804d02a226241f28a7307420f0c203415f809208940318371051622d4245829c81ef03dc02481558446089440140f7809202bc1b881fb02c600e413b81270eda1d9401d84f1009200e4093811500c60dc414588b5053a013433985ed12fa18e2057c06306e203dc53180ae81ef0124111822502aa018c1b8828b116a0a7402685ef0a4e0f941d083c3076e0a3c47c8808815f0124057877304ea08ac3b240af811e0122031c04906e2098c1438aeb08e2018a047c233046e200a031c47500c6012401c825f015e023c1b58764811f0edc1e183a1011e0132057c3b707860e84024804d046a023e40489eb0fdd018e1b8804904c62bac55c403b86e2023c3168aeb052602bc01d8771024e11d40b08a4d01ee018c1a840f790ce01341d083b7096d018e024828704860dc4526804d125e0fb4430843508520cf201dc08f015e18b45758049009a0dc401c803508ea113c095812f116a029c14e8063069e24142d1803b0a5102be1498049009a0dc40af80af01ee08cc01c8475022a04ac45a829d04861ffc22b87f6852701241b8821111b222d4145c3c106b103de1458523015e03dc026815f009211943b68293050e0be45b388c308d50a4e057828b0a460dc414e824301ee01340af876d0c720dc422b811508ea2934216428b815e03dc026815f0c5a2bac1b882771422045445a88d9053a18e43b6824308ad02be026815f084a03dc3168aeb06e2149445b8a11118222d446c408f809a01241b882930516123c26885ed084a00ec20685251472023c2268339015e0d4c02682a50742) (ReplayFast.packedGroup 6 0xd84169804d0191016e47d89f9098e2c2437f86fd0de21da42be84a0809b0cac1b0890f11c601142ed824f00620e84169895d00b5011633b85db049e08a4018832b06c2243c1d283a1066e1e3c1a482d3101a008c02287bf11c6144407d887b028601dc08e818f0b360d443b487670a9e152c02681788287093c2ed8361039a050c141830913960faa07dc24f06c20b4c022837080ef093c57282290c82127c03b4045808a19dc2ed824f00620cac1b0890f074a0e8419b878f101a008c30e81f90f5a02c410f82c501f61ef2162c68b09ea1ed4144c54b1386273210fc4f50f7102c64d880b1016e0a0a0fcc3610656243c1d080230c3a273c018851106c219dc12785db04520cac48783a1066e1e3c1a4880d06fa008c10f81f884530fcc1fb85c2843f25842888023049e176c1b08337039a050c141830904ea19042ca853d000619bc4d141f9849e2b942cc87e10c8201de0108a30808b00c41958361121e0e9433b83370f1e093c1a4880d0046176c03b87ad104a011203bc67706c2176c018895d0656243c1d283370f1e093c1a4880d004601dc3de8843008901de03b815b86560d8448783a1027f008c30e80fb8d861ae203bc67706c2176c018832b121e0e9419b878f049e0d24169880d00461efc42380458a22075c07381d7049e187c572887f1462227c24f835080630cac1b0890f0742093c16980230c3a00c403b804501930dc443d40458cee0d84195834905a6011435e85830192160c195867706c20d2451f811d1665032659b87bc80ef00c412783610656243c1d082d30046187403b80c910f6101c40440d183f2057a03bc3a100ee238a064c361049e0b4c1958031121e0e84011861d00ef1ae4022c6c10d8a20ba018c32b0cee0d8419b824f0692008c2ed868b146a0114068813d01f600c41cb82fd0d3a22845a085590c7e1d3c3ab827d00421bec38b821f000e081c5aa85c309ae198a018c32b0692045413a89630d8a0b140fd852300622dec3e140318a46158408085ab09a6056c22380c9006201da07dc2d301f50346022867706c2093c16980230bb6034407dcadf10cd034619b868b146a093c1958349121e0e941d0878f101a1a2c30e824f0c3e2d040af813f0f5a1ed436280d10d7a0e5c17e85590b061a7c5a4889f0f6e1eec29e80210bc61ea408f88850f6607fc29080fb081504fe5a0815f022a0474572813f01a20e5c17e8559113d04fe41388290a2a160c27340458cee0cdc3458a3506560d8448783a50742093c1a482d3101a008c30e8005008a1d745a0815f027e03444b0413f8046187c12785db06c219dc3df850b15ca1e8c25984910cc616bc09f40d18d8a1af42c1858712862e143d3811d0f9901161958361121e0e84011861d01a208a414481fb0d8a01141e0428986c2008c30e832b121e0e840688a8b045108ee2598b090e021d5a114c7f103f61b1435e858703f21a5c247815e83f3250c1f540d1800a0cac1b0890f0742093c16985db11c6016e3e983b51011008e0118569047608a433b81f90cae1aac548402380b60344011851d09c908ee02d80d1004614742c184e484531fc411d80d1004608a41d0828917062022144c05b01a2008c28e82888477016c06880230a3a1b14144880882e3197c2d78504816b058406d8162808b0dd40b8402394b6034402d813d049e176c1b08677045207e42e288910cbe197402281b3004602d41cf8b5b0dfe0e0420b8b5501a608ea1c0c229049e0d842ed8677112206cc1c085c5008a016c09e80d1073e0c3c371874b061207ec1d0841909b222b41f583e50d8a0dd4404439f8702191c3258611085e129c58c806087030c5c569423b886210ac264823a816b016c2ed824f027a08a433b83610b8a22440d9804503f216bc32f828105060c4c18b8b5b061e1b7c37f8713016a2d54000821e816b19dc2ed824f06c217140228283061e08a444881b3062e1b7c1848281004607e42d78657163e0e84068805b023e136436c86ab045600ac40d8525100621e41ba84728047176c12782290cee0d842e28891036601140fc85af0cae2c7c0688829105a1dec08f84d90d56008c1408283062e26a404c86d9045600ac1c0402386c2008c323864b0042184405a83d680470d8418b89a901321b6411580230703206c57642c5950e1ff2068c0d109da19dc2ed824f0b8a10541b08891022a13a406884f70a0608ee57088688453176c1b089aa831f1fec2cc40d186c2176c127853b01a20c4c16240d18a76104c0fc85ad0cba195c32f83610bb626ac12788910366010433b85c5163e016c09e815f0702086411d8229047a09f45ad86ff031e2d540688772831f06cc020809b09b2063a1c0c15f0a76104c0fc85ad0b5e197432b83610bb626ac12788910366010433b85c5163e016c09e84a50136047c26c818f04fa00844cd418f85ca0c5c5ad89a90e5a0e040c786430912253c29b8543073d063e2ca8599031e26c2252c5db04ea129418482e5062e1b8c3a58419084e127c2f886450c120b7c4f285b4894b1a643258419094a1d2c37380608a77104c0fc865714b62724292c66d0cd61ff2209c82d14ba21dc1b085db135607e432e824f00b614ec2098525016514ee416836105ca09f4292c21910060dd419a866f01c2254c431441394ba21dc0fc85ad0b5e197432f83610bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x14921e3c3c70a490f161e2852487a70f4c29243d587aa14922c4c5890a49162e2c585248b3318d429243bd877a14921e1c3c30a49120e35a8524879b0f3429241e989061c2a01dc1e90075057e347815e88bf285c22f44b78d0612da2c9c65d0c1906ae33d81aa80c3178403042eb8eb20baa2c1c67b0e2916064f7890a85c71794171455f8d0624ca0c1c67d030513be27d884c88e7178440243f589de11ca0bec5df02f908ee1fa823a888b19e4222434f89660d3a29dc6850d590cfe32a833e8a27144c49341af875e06ba284c8a90abd133e1b684ce84df0d9c13740c18a4e2df2020c8bd01810096020802489bb14243fa420b8cbe082a23dc01b14e908de11b8b0c818b031423d42e985d221220f2c1e503b1101e30e89cf0a490fde2c0852482a70d9c59c815306a90a2e2d785c0845b187c3138488842f160c29241ef8a9625e4450853b0ff2063e0148a2a827f07bc09f839f0cde296c43186130a961a841bc813f14b619a41cf81ef07320e540ec882103da063c14589ca827f07bc07080ff020e0764431866910ee215c1cc813e83df0de440184dd0cde14944318a5b0d0a07bc10b80ff112a076210bca9d073d07be401813f07320e540ec88211586088c11981ee827f1a5c1bc801b080e22a409f822d0eca0e5c410821707950b26401836f07ee14941e18669119a21dc4ae81d90cde0b244318b5f06410fde4018669100619bc43186a506de21dc5af895d07ee076229fc6710cea19dc401852510d22c2c40940fb8a7e03ea2c8c5550c2a1a6a2c7c621172116361b287da86630d8c198455f85ae04ea138c98503b1085e10b801305ae062630d8188842f0ab41d28271042d150e054896500ee26d20d1c1a303b1067e0cf81d889fb0854303429d89fa2dd41d0829c870b157c0ec42a7950204f4153438386da262a153c66f0089059e1c18385054e059c2a1458581d21ff22bec3a7166915d64108869141e204a2b0c5770a6d156e1218970825b14742c2812c83df156c0bb80f303de067c459853d15a214922adc7730cda1d922a8c1b113d115361bc831f07c90c6e342854c845f0c6c117813a8217042c0ec454d8c2627322a3c4430b9d150e22d872085e70bcc053454180da02d43c141018202076229dc6110a9e1a82292ca91101114863bb86df0afe2692228c40f08a112d628f84b48a0b15840ec44f586e22ab21fbc9cb07ed07d60fa81d889e70de43eb87d486a30e5c4634181971e0a2415f417d893e143421f4085871a0e3c0a1818102fa029c1a8831b010a0aa2272c671140908c616b823089af0a241f244d38a8a1a143ae875114da28ec37786c8896b17ac03980d702522302252c6870c16273219cc33912c9123e0fd831089071bd441e89b088e715ac519403b8076029a22bc09d0075115635289ca889f232418841ab8a961a142b88a09119e165c2508a29073206aa155c2ab014d026636c8098889b05a42264447865605a452940e5896a039426343bb877622a43ed415f89e615dc122413f827e057a118c23102bd10c6593815e857b0af454f442f96fe057a209cb9302bd079e0f3815e818303040af4329857a0ca2203c9ff02bd0c8e191815e8027004c0af431b8636057a1fbc7e302bd0f5e476815e87970f2c0af43c193b2057a1daca9b02bd0e9646e815e87470af4595439f91be057a1c0c70502bd002e15e800a86ef0af41d143718d9a057a166c2cd02bd0d463ca815e864b1e5c0af43219286057a18ec48302bd0c463cd815e86170af44b64305932a057a17ec8e702bd0b7e457815e85bb22c40af40818102057a03fc07f02bd0aae155815e859f0b3c0af42d185a2057a165c2cb02bd0b6e18e815e855f0abc0af42d98c2e057a043c08702bd0ab6156815e85af0c840af4241857a090215bc2bd056d0b5616c815e858b0b6c0af408b8116057a042c08502bd0b0630c815e857f0b5c0af42a985be057a117c22f02bd0886110815e844f089c0af42398472057a11ec23d02bd0a26192815e84df0edc557815311a9087602c8a4a84370edc13740b386ca19dc12785db05ba008c285828904360a04059809300a628c44ac834904f20aa210dc24f05ba087410d86d30e8a0afc47283430b86047420c42bf8436093c16e821d0da60bbc1548349023625341888a6e85530bbc39987450cbe0cac2e184190efa1aa40db83b28513093c02f85dd170e2c943ec821d12b20c4418586d915ba1b7a10fc05f06ca054414182bf05821a720fcc0e312bd063e1bb8b5717160c9c45f418991a2057a0bcc3050b1d056e45f83e482870aa40af413f81ea237a09dc2d502bd03ee259856d0d1e11543388b31089e27e41a780fb0e7e0fea07dc50d14bd0326312802280ef1a34521404d8f4204ec04e8b68808b115c3d440318656008c12785db06c219dc19b880d121e1e3c1d083a50062011409e804d00ee02c44b080fb027e03240ad83b50286201a0adc7d102871a2c14440c9808a01dc4b085db06c2032207dc5db06c2140c064c0c90f9619bc3e140c9849e0cac48783a1076a0e7203bc04d008a04f433b85db049e08a4018832b06c2243c1d283a1066e1e3c1a482d3101a008c03b85030a9a016c30e861f139e15342cb8595143e0624244823b0d2a14da02dc50300b501de0188077154a056c026407792ba229c403404d849e) (ReplayFast.packedGroup 6 0x20845108aaf11aa241c1bb82fb0272037c0bd846108ca2ac42b3803503e2068a03ac015102620b411382110cde218c5af8aaf10410056020882d00ea20840658109002a084c07c810f877a0e3200ac109001a0054065851100ea208409e83350cde0384431810f092a152c3098a688213032c1b1883f0f3a04240b783348213032c0848363107e1e740b7c0e1054213e421985388213032c41680751042010441f879d0cde218c08483a504721d945ca860703e205ba084c51110c6152c49b882d06c620fc3ce80f9077a184c1c6838f16b22734534894f061605dc34380eb0a4a08cc2b487db143e17841898a6d110903e634b8454819720b403a8821008216ac34280cb03ea19bc43180f9066a04240b786130d3614f40d1819f006a05dc3b2416f905a0e9411c814f0eca02040bb819c82a7090456880350c310426113822301aa1f6a07cc0410cee0d8c03a8821105a032c33788630a1607d42d5883f0f3a038415080f90212124454b80d50fb608cc12e814f01520c9c1f283a10a76259458181b5035a05220a7cb6902e6029a06ac67706c61a14309869b107e1e742f080c90626163c26940cb905a01042d58075107e1e7429c80ab8d0a0d8c285855701d226e43058611039e124426384cb0eae0754384814f02de02ac0ca407580ea19bc002886280eb20b402080d50d1616ac1d389d701960df419b813d03ea077c41687db07760e7c16b82a102120f941308a7105ba0a5c1ec85eb00e90356065804112ba20b43ed868b0d2e11545a083bb073e0b5c3378863139a1824154819b010217741f240cb86560df41b18677066e0104416883f0f3a032c43484ff023a1e4c2ba880d069216ac123850f0dda19bc431854b04ad032e1b186770082032c406879300621a2c34b85e108aa083c06a84a50a71035628884d5107e1e7429087410e8e107441e8539019b069c44f834f07f61242065c04106fa0d8c09e882d0b562d041d384970e9a200408a85690cde000c2cf84e6814315a42dc4041905a20fc3ce804101421a1433880cb0742033441083b7117e204c0548363051e2c5429d820f0da903365a080cc8197033419c882d07ce0fa40658309014219c406680410a2220fc3ce826f1716204c3ed8363157e078c14780a70c261784170846b13d102860668041105a054c409836301aa0f9c1f480cb1682208405082f3171d035633b882d107e0e841de8821072a1a2c195895d10e224a41a3861501a90336020882d019a06ec1de85dd10420a244ae81f107dd06ee41683e707d20b6c19081bb03c625740e1c38f1041054e1e18152819b01044168685019a204c1378821037e0e5c4ad41bf886a078c0f8832109b50336020882d0136033441083b5105a20fc3ce866f074a218c050843302cf07c405340cd813621a41b18511027a20fc3ce874d10be200408a8569019a0cd433780e110c6264c470854b10b903361dd80310cde23a429684e6808320b406681eb074201041f78435076a0a2416b8321102620842ee87db034a070c33b83630d160cac446885902ce200403b808d044e0b44150819c811b0cd433780e110c6142c3ae845e80830e8441681f5171207f40df83c507720efc4108813092e1f6c1dd839f0a12010401984850119125e4168b8905c207d40b3c363072e0cac342883f05a61a74123860b0c22059a0f5c3e707d20b6c5c440cd905a03340f583e707d20ca40fa84970c260e6447885ae819b20b406684b5877a0ce65a08820819b12d440983a10cee20b430d88bf03fa2b441f7853d019a0ce230dc68503be20822fcc1fd0bf112d6416861304de21c441042338466088c3b243d187a2185a1e7c3cf0969186629e81a28c2f05cc1c744818fda2dcc3d4447987da22d4112c5870b6d05c62ed8361049e08941158479083205c42e144798e8a1d2c13c870116a909665038595083a15b412c417d842e16da03fc05f02f900be03f848108f200bc1544413847a0b04209460d810e03f40d144b582860e3217ac00d11060bd4500445188a212d2303c363168e10ca300c3a5014d17fe10b83568bfb2a0428387b28bf7142c53445f18fba008c40a45ef80da17761e383c5014d0ade1e185b682ff1f541b087ec8147119c05182b702fd175e0bd89068a670de40f683ee87131a441c485330d5d145628a821709cd172e04081a08b8b15a408a88e8859706841658390803f00a400f817c8b830f342d74495855a004c0bd8392839313a40e48494807b021c01e45bd835a02c22dcc61d0b591036258840c83b301a407e8162830f168c2dc85cf042e10820bcc58902f101c603884ab0102033a0bcc5b902f216da062c0c50345043e0c3810e8227061c089408d830e02320cec19d03b106860d081d88ac7158c0ec455d8aba07620f0c1e103b1078e0f181d8810302040ec4087810e076203ec07d03b106660cc81d881fb03f40ec4109821207620cdc19b03b107c60f881d883db07b40ec40f381e6076207cc0f903b103fe07f81d88107020c0ec408b81160762044c08903b115962b281d882f705ec0ec417582ea07620b9c17303b1065e0cb81d882ef05dc0ec43d98d4a0f6224ac6a5092916ee352863a8a4b1afc29245b98d6e14922dbc6bb0a4916be35c85248b5b1af429245878b0e14922d5c6c50a49168e3178524879f0f3c29243d187a2)) (q (ReplayFast.packedGroup 6 0x16ac09f87db0bc203fc19a82190a7e013c00a881306c2032429d82810c3a090c2e485cf088617ca00ac1fb13060edc05f819d034615742cf89bc801f00243dd882d027e1f6c2f080ff0612003c1ee8015009e00964168375066a0864142827f06c2090c59c8812802b16ac18480ff06ea0cd40fd815902c614742cf81a3033e0b4406187a1019609aa007c0090f7603fc416837503f60fa400a882d00121eec07f8375066a04fc0e38321001e12d200ac1fb0a4e031c149400f85ee00243dd882d027e03fc1ba8335038e0c840538613018618644dc4009905a00541b987db0bc2003c029882d002a0d9c409800907420ef4410832b10b221a42ee80a9001e19dc1b987db06ba20fc3ce8793101a0d1c4f181150a2a218c28580050e162c5a007c009074220b400a8367102619dc1b987db06ba20fc3ce800f077a177441080a90d160cac0188793101a21641a386f5041e03344348115107a218c28b884e801f20b400a83671026144400483a10cee0dcc3ed835d107e1e74342828f0a762c5403b820f0daa1d444f0850f15ca23dc1238024801301f40048065105a00541b987db06ce204c41f879d001e14442a986070522216c431884f0ad216dc04d80c915ae21a2007c82d001200541b38813107e1e740078b890cde218c0198005079e2082007c82d0012019400a836710260fac1908539107e1e74019822480130194416801506e61f6c1b3881306ba04f441f879d00fa00240fa83eb064219bc431803f0172161c41080030b5a00c42ae85630b46003a004c82d00fa019400a83730fb60d9c409835d107e1e740418165019e0024410817306420fac0f88600801319dc342820f0a2211ac0d8828f05a61d341d3856f048e046403b848d001227840138050819f20b403e80650172035441040b9879e0f4419080a703e20faa041c1c301060352044c5990b5d020e288882d002a0dcc3ed835d06ce204c33b883f0f3a1a1414781b108d6083c1c7882105a61d341d3824700ee12343a889e1004a23da03ec065105a00541b987db06ba0d9c409883f0f3a184c189807d105a00541b987db0626184c323861d00ca014c2d7407d8c8e18744a785af051e1542032c82d002a0dcc3ed835d06ce204c34b883f0f3a0f841f180b90a22115406d861316b20c4c4388a6d0fca11cc4a3894f0ea6208424c849d0c3a213c1c7838d02ca05dc0bd821500ca2d14158800f029e020c067804f1512045c2a385c880cb20b400a836710260a843b28089001e0acc0a7806500fa033a044c83f0f3a02240d1853d0aca1a6c43186870022221206dc82d002a0d9c409883f0f3a035441083cf071e0e341c082af01b6181c29c40db905a053c0bb817b054202043b2800f005e068a06ac82d002a0dcc3ed835d06ce204c33b883f0f3a1a2c3c9880d041e14e4066c0310a2219dc2a584a5034e227c29086ed069e27e42598741125a2d2c0668207107a268417140b9905a16ac029c539105a00541b987db06ba0d9c409883f0f3a035401fc0330d0a1d7401f811d00a500fe28581b10cee023407180eb015600fc0248208807f016401f82a481570ebc50581af03720d0c03b8579048e2212046c58114160522029c0410d0a19dc3ae850b0362046c029849100ea2b941a0896500ee117a03ac6850dc62c0c3b7818280a7046c08c8677006606c434280eb02820124376894d106a1ca413c82810736081c11f869e80932b9418b82471405010633b80330d0a1d74285832b16de0b4c2be874d074e217c3c98801048e046403b845f01d60ba41c44033800a02aa00ac82d002a204c01980410cde218c285855701d2014c309800510420edc53f886906e223540e68b89022a05241e4858c808314e44168041006616ac3428015102602e41d089d700ea178457180490fb501d60208015102600cc03a882d01720f744c185ab0a161a141d089d701b6135404083b7097a07d4338853b12ca01dc07c87db07760e7c1338a67011a038416e8115035a013c0a340f9827a0d94001853d0b4226e406786090c7e013c52b82a881b7020441681f5027a227415083350346067410c83bb0b4204e41b285e1019e156c4fb40b980ea142c416803303ea01042d58685002a204c09e883f07ca0dc418482d710d21f6c1b285e10eba036c31289fd0b0613bc323864b0aee1364305874f0eb6129c02c80b881b720b41f2828905b60dc444e84f502620a840ce80870ec901d6416803303ea01042d58015102601d41f2830901960da459c82690542054c19a40cb8ba618945c84075905a0edc19c4053905a010401989b90b5500ce020869708aa01d419a8015102620b41e18b3904860d5408a85110f3a038401981ff123e09a43ed85d306ca20ac0a481d70296042c02988630a02254a019c015102620b41e1835501b6038408a80750a220a843b2855303ae0434019886301960d943ed8a690c12184c16b82a8819714440a44075802a204c41680750072032c1e18355167e036c3b240cb81f2010203ac0151026010434b807506ca11543ed8233077620b41e18b3904c60a1c0988b5903e20f9203ac075043200544098041027a1a5c06583bb047219bc3b288630bc211542a58511002a204c416883f0f3a0f0c59c89c7048621a4140827d0352051418784a50a922dc2065c697105a2d64337886316be) (q (ReplayFast.packedGroup 6 0x10744ab827b148a2a4c0a18756855b07c415882d706f20ab211fc23f0fdd0ab616482bb082108fe403868503e21ff42a585030f161fcc3f684d50ce20b4c17482f903c2111c42f85d10fee0bb42fb820f06d507ae23381eb055a05fc26a852f0ce207c43fe88070fda1fcc3c587d50fee141c2a5868513721794598820f047d0bce30482e885e307c4403861305d1089e16582d7044d0ba63fe8841100d0b9e3fe88070fda2dbc3f742e38f521fdc41e87d485bf00dc15442ad85422544147830305590b763fe87a90fee245c3ea42ad854216ec4a841eb88ce07c415882cb05ae0b2415482bf006e07ac4a84265821623ca0e2c2650559061e0c382a1038907560fd85ab06f217e40ea42db84ae09bc42942d987e20fcc41982a705a9096624f89b90c22182c12c407f8faa1ea403f87f685ab1794542400985ea0022168c41300110b3e2288008847b08f400442cb895a0022118c23100110b261eb8008858b11dc00442c18862002215dca0100110ae649a8008856f11f400442b18bd20022156c89b00110a9655d800885472ad400442a18bce0022149ca0d00110a462058008851f2444004428b921a002211bc23700110a1e56a8008850329e4004427f93da0022138c2df001109be16c800884b7103c004425785820022129c5b5001109262048008848317b400440158b56005211fc1b10c160daa11cc61316b908ce125830f165108be336800884431f543f78129877a04a20f8c66b0011078e1568221057d077e02b843a83130db41db81df00a5050e315853a814f078c0f88321117e029c0a181890589089637e82250db1067624a819d0ee5089e1548081035d016638c86ed00b20c5c12d419d82ee2da4040819c844b0d84123832d16a906760f8819c835f0e940a7405180a20c82008c88502da06bc00840c186de07d406087ff09e2115c13540bf938202fc1f24223862e0ae210ac11f06b107260e484e2842707041c14211864e0c7c0a742098d0a275c1d083e50612032a0fec50b06c624e420a833083ef19f4522896483d70bfc2dd41e78d2213420f0c8010b8a1d320b6c6dd110a1c1c0b6801083bf0f240b34197877a0e02043c1a3033e021c0634189832e0e420c0c18105120624190416b88ea1774491416187da0e842ee806d052a05ac0b041db877a0c920eac5dd07d1073e0458486838f0924145863f04f907162d185c883870e845c685dc837f0b5c29941bb8b2e0c844ce41b987ca149419481c50716067a0cdc1ed033500961de8025011218745c8830907d6059e0f1816683372d043f783bd0a9a06561f28327029d06262ee81e307d106061f383ef03e2177205cc3bd06da02e20bac3bd07c905ae08a816a82df17742d74119803607dc08c416b84860d320b4c58911d105960f08175033d058e0f9862704a60a8c17382f082a705a42b986b282a30aa415f8081010e11a4567414b80be27c40a840df925e037c1e98046828f172c4fd81a2828b16dc068c5ab0b0e1674068413f8bf21772094c13f116a161c094413f8b56045a09cc2d7022d04c62d583ed061204c209ac2d7085d04c645a85870b5a18745c8412d96821fba06ec0810b9603740d141298b5616da08cc3790a81045e0fa83ea821b21c43f7410b8b4616ba084c1fb009d041e2558acc820700143f740ff8b5607ec1b783c307d103e61908587056d03d61b781be809f16ac1de804e81bf0f5409a40db92360b5206ac61d0b81033e07081a2818f12540bb877281870f3c1e880a6817f04ac19040b98792053c0f88a24813716ac0fa83c306da11e2041c1f50b560ef41f44065879a0c12017c081034606740bd81770ace0c74017806480fb03f4079845c80cb0ab422e405385ae0db41f2405182e60b2a027c5b707d6161c19040098012200a01fc17b007e05ec2e581a1117e0b3c1c8403f83e22da201ac3bd04e1003600682bb045d00961de85ae802b0fdc15b400f8a2201fc24f893f07fe16540ed88fd03d1002652d800f0012152c29c4009905a00243dd802506460054007803501c203fc08380f512ba218c3b2882114d20ab41138609030100d641680090f760094191813f0fb6178400a800f06ea14fc34b879d066a0864113866f0eca218c252803510421a2c1a882c90eba204c1b08031088e2034056803f09c2029201fc83f0f3a213c09488690ad623f42068051120100d61ba81e7074a11545758b95077a135a012c0090f7620b409f87db0bc20054007883f0c26251c18987e516822d644a7849d104203fc33788630a9612944e689b90da219641de873d098a11fc0124015801e140c29c400f801e00243dd8015020e218c2ab810301ea1d94070882d0d2e23ec00289df10d2208409680130642062200ac00f105a00243dd81fb002a204c33788630aae001441089df0621005600a804f00121eec416813f0fb617841ba83350432003c0fd853f06c20a1418483ef07ca16ac1d0866f0d0a14ec431863f1699005600487bb105a04fc1ba8335001e07ec29f829302b2058c25c884f0be60454276851d10c6001443484210aae208425884df13be105c227816a801f20b400487bb03f60dd429f80ff027e0cd400783ef07ca16ac1d08685002a0a4c0ac81630be614742cf89d70346067c01a87a101be18cc3b24015905a00243dd81fb06ea003c1f283a107de) (ReplayFast.packedGroup 6 0x1fcc3c588070f5201d4342809501261ffa006c7f1002600dc13a85ab001a00fc0df400d802600dc0268275001a00fe403801996820882006c013025216ac03381e503e20b5c16583c1002e0f1c2ee825704de020409d800d003215740a340378fe20134009803f00f2201c3f78b4106f207d401b82d705960c94160828b06020f642ae816501e60a1a03cc03f05620cec03ac7ed05f21fba01fc013009a01e401f81f5148e07c43fe87ed100e1fdc30985df137214f42a28555097601d4210808d01e603f43b98261054502361bc819f02e61e8445a893d02b501d60f887fd0d0a1e2c3f983790562135428e8075034a0ebc45a86af0a760aec2b4861d13222aa43b940798676004c026803f06fa07d415881f1148e1ff43f687f30f16201c3fb80450f52177c30989b911e214f403c84d50efa07f429585690d52169424c82c280f3177c30984bb13721514342859103ea02c403c8075012e046c04640758daa01d41d6853a80f314f407080eb098612fc06681a30cc608342d8820b00f2081c3a7811b02820b1c3a280af017610da058c661065a03342648401002209e405840cd81d624b400880b18ece02b63108182807f00fc00b404d8fe2004c026806703ca2954094812d00e316ac16b813900e21772026c7f1002602c419d804d015a1fb2026c04d0fd902c60fa82b106f2149c03980b503b223040aa829a815b1fbc40387f303e20ac452380ad05ce08c2056c6850f161fcc0f887fd084e1ea404a81e10ffd025627884b1023a1df40fe89750af60eb420d85810e8a03ac59784b6809b004c04a839d14aa004c0fa80ad06f2149c03982cf085202d402640ad8d0a0ac452380450f5202b43ff811d03fa25d41d08415071a171c1d182a2815b146c44c4095844e00fe160855d007d024e24a829280c30adc2b3405b948a01da009c22f0fe208bc00940358a06152c4bb89cc802720c43f68035002607c43fe88070fe61f54281854b00b617843098947094a1f944e68a69129e127432c8751031e131202dc80703e21ff428187d50a961e2c3f9817f148e02c42f084a50ffe23ec49881530052016c3fb89a107fe1d3c3a88b490eea1c4c34c857f012a024c17789030ea9016e0f887fd0a96140c49888fb005212c425287f3084e07bc02d8193143a12741fa8a2b0ea1016e0f887fd0fe61e2c3ea850302fe152c2f088fb084e03340148a4702a6129402d861d00c202b4290856b0e82122c308840280c30254125880d061e0e6c03086e50e5d016e0f887fd0fe61e2c3ea85030bc223ec21380cd0542291c0a985c70b92105402d896715ee152436e86f701dd033625b832d0abd02c60f887fd0a061f542a5878b0fe605fc52384d5019a1fdc2f280a5093e12942ca8569035a035c09e80b112ba28f43f783bd0a4a187434c8645061e18441b58203031a24a2058c0b1083a1d2c3a3870f0a4202540ee40b1922a255c02b81e903ba092c187870d0d3209e4177834480b71f543c5817f148e090c058805b04d9035e3fb87d50f161fcc0f887fd00fe0b7417187a9085608cc00740cd89aa07c43fe854b0faa05fc5238293051e090c2f080cd00b625740cb87ee80b707fc281878b0fe612543f7832b101a111c1a4805b01a608ac58040cd8bc21e2c3f98433092a1fbc345880d0f261d7406640358fda050c0098067006a0cec575880706ba0ac40f880d70c26056429487f7023205aa0acc2b100ce2bac0f887fd0a0601cc06b86130a9629a435080e104fe05641de87a1071d050e01a833b06ba004c16781f10ffa019c57582b102d2035e16b82cb064a17bc14f403580260e7406b80350a06291c3cc8067100e1fcc0b481430ffe152c5af842704fe0e6447d8153077a184c4e6865b02da1ea41bc81ed032905b60d38945023a12dc4d382510691019e2cc81c4806b201c3ff854b132e23ec1fe80e10592182416089cd0d161fbc1de83cb006a0e3c1c68a7f0f020b3403387a88287140c40387f302d2152c307865112f22774213818e81af050c06b81698a06201c3fb854b16be1fbc1de86130bbe127c32284070b29035e15880d712a20c2c52a854b0c261a84087827e8287291c28188070a96050c3fb80170c120b044e68b6114d2127c3458193006a1fba0a1c78b0fe61354158823112a20a3c3d485a3048610cc0a18609058227340b4865b1331050e16582d7057e089c48d401390622584117801281f70a8414e401385e2004a057c74f113e05b4522832d04a20d12009c1eb03e20b7c18382af03d6004c057803702fe08fa06dc1e70dde1d4201bc1f105620b2c16b8379059209ec14b803708c2036a057c51f083e0722009c2af09aa07ac009880706fa04f4342801702fe19c40f887fd0fda1fcc3c587d50a06152c4e68b31015e03ec30581b1147a10b2057c1f10ffa140c3c58671015e050a157c1eb03e20abc16fc60904ae09bc16d89b90a961dfa157c33b055e08fe3f687ef047e15b440042af89aa07ac0098807002e07c43dc87fd0f521fcc3fb87d50a96096200bc1f105960b5c16f82c88027004c14982cb05ae0b2411b82bf04920fe4157801683d707ac0f882f283d70bc40f542ad96be1fba143c2b1057611b414341eb83d60c1a13dc2310559050e33881f10ffa201c3f687f30f161fdc3ea850314121a142f282e907361cac39487310e8e)))) (q (q (ReplayFast.packedGroup 6 0x463f88011000e005c02e880700660cdc1ce81f10aae17f43f9878b0f521fdc3ea858509ba179402f882b066629fc07286d7024a29845ad86fe802f004400388070d0a19c40f887fd0f52155c00289b90fde182453f801680231fc400880070052017402181f50ce207c43fe87f30f16201c02287a90fde1fdc34280670faa179402f80030a7a15742b189b9012224dc26e88f3024e17d4272804d00b61a4c321863f062e281c35586ad136a0eac37a405b80be266c102820714c2198c18b84b309820ccc53e40518ce21a4c0a580b714161c2a026c127087e0bac3218a60808707c45cb87fd0bfa0edc1be8671066e1fcc3c588070f521f543fb86850bca017c01c821f0b22090c1ad81151056053407180eb1416184c1898ad1108a12ec5308a1a8073175c1db81f505820c144798563011601340d181a1055200e40bb81108053004400384cf002607d42678043073a0a84213867103e2201c3d487d50fde1a14001853d0aba158c4dc809111e618242fa804900a21d74258815f11f6265c014890080870e7440386850bae0edc26782a1084e07d43f980450f521f5402d85910086182430189b911e614f42a282490952121422581a30ffe1784189858f01c225043688a271035010e3388685076e175c02d8591099e1f541508427002e12c4122857b00ea08642f0861306260874021827c80eb175c1db82a104a60e3c124825b144205dc28c88f280b70c1416088f30ac6092425481ce80af0b74019c26705620a9423d836d08422ac415c805a80231fc401980570021019e1b682c480af1fc40198007172e0e7440381f10f72152c3ac805680230e74008880680bb001c1ae801312760ae413382b11306016e1408a7a802307c43dc854b0eb20ab400880578f521f543fb80d904b100ce33881f1000e0a8401987fd100e1a144e682ad00c61824024805185421ffc5888951130218743b981050d55012612d823d04a500ce3f8839d100e0a843388685139a018c304801785421ffc5888951051e260430e86ab0ad22a9c3b9825b04a608f41d18a208027124c3d440079062001a006c0b50225001e11780070026201c00687f10b5607c43fe8557000a1fbc1de89df01122e24027400d800e07c43fe88070aae1e2c3f987ed148e1a14006817f0faa005c3fb850712de26e407281b10c16184401980490962265c47d8401031615843a78051110901263428557009203b40c68191031608943a884b30a6e15e436f805d062e128c05e40498a0e124426687510802089200bc2a1084e05fc0f886850ffa155c3f987ed148e00144dc87ef0c16184407d87ff096213c44cb88fb01da100c39e82450aee1b42006c007100e07c43fe8557157a07c43f887fd0aae0034008c9b90c12005a006c78b0fe61fb411880330f51001e003800d100e00443f84041892a021c306803781e61dca008c7d5002616ac00886130bc221c401287ee8023004c0fa85ab009e06041bd8037002201042d385a902ae0312020c1f50b56161c06e83210bba045a01bc55d0ac60b0447985a309fa061a008c5270b56041c2d38acd0bba0fdc2548264800f00dc006817f03e2291c00987fd0fda1fcc3c588070fee1f5434285e50a0e004409e80070b22184c1898ad10446163c53685450996116c3a8874f0b661d1c0fb86c90af6089420e8040804f0cb41238a6d106e0d12003c1f10ffa141c342878b0fe61d7400383a70e9a0b4c03b89f50476091c0f385b308b62a3c248840101a62c02003c5e50d0a001c258805707361cac39687290e8e014401380490db6198c08f86ef068e182c1118a44804f1794342875d0a0e10040138a8f0446016c36e40578d0a1d7434e88a1163a1d443a7845b0eae1d1c01380510dc216cc3644051865a091c2f18a450689009e2f2840100ae206c21c80270c860a12003c5e50a0e1a14028839b0e561c9c3a386f3083a010411280070d921bbc22c80ac80a31794342875d0362141c34e88a1163a1d443a787570e8e1d9c20e8183008218f421e805d148a07dc37181b5068e0cbc0554049865a0cbc36d40418802077a008c00d02fe201c3ea80370fee17940f887fd0d0a1e2c3f987ed00261ea402f804116de16443ec831315a225042c78545002101063f6817f0faa17943d481f10ffa141c02f81f90f161fcc52381b1008204743be84af029a15ec07580490e150106020850700be07e4028839b0e561ca43a3841d05aa281c20084a3037a1b62028c6850eba1a744508b1d0ea21b743a3876b083a060c31e8a06806f00dc3f8403f8aba014201bc037002607d4150800d02fe07c452387fd100e1f5401f85270c26178418989b90a7a2e44326861d0932254422985a50ffe10542b48b2080a3158c479403f900e1a143c587f30fda07c43fe82a1084e00340bf8a4700261ea403a809501f61ffa01bc00d007e00da026c289117e014201fc13d02fe291c0f887fd0fda1fcc40387d50d0a00fc3f783a705a60784123874d100201dc3ff875d024208ec2bb80da807f1a143ea878b0fe61fb40f887fd084e05fc523837d01261ffc27885e103621d7401f839b0e561cb4398874708361cdc2bb857b0eae2d6c30586210c8d00fe0f887fd0d0a1d74278878b0fe6109c58e88a10ea21d1c20d8737136a02a40d7403780260034150842702fe291c0f887fd0fda) (ReplayFast.packedGroup 6 0x174c54c84f3124900c611887d4801f08bc0078806805b16ac1e180f9022d003e005800f005a00be00385db0626184c01480cb172204342d580d4805b109c0f881f50fe61e2c3d480450ffa00a401c80030fde14f401f868b0bea1d7401683c30b560512016c007126e176c4fe89d7088a06dc016845f01d61b8401b82ea805b15dc47d80eb110900a600382750fda0dec00880c90105003e003800b0fe61e2c3ea800f03e21ff4014833701361a1430980cb13fa275c4dc8315061a06dc1d885450aaa012c44f4029800e002c3ea81f10ffa003c3c584270fda174c309810d02521a1454c862501961d7432283ad075e0c5429a400f800e1f543c581f5005201c416b82cb0fda2a6431285d307420eb41d383af0fde03dc304823703c602143b9400b845e002c1ce800f100e140c0f6813d005a00bc3c587ff035600ea017c36f025e25fc0378b76805b001c2a585030ce604f4213802f0bb61fcc3c583870626184c0168a6902a605c2017c54b0faa0de430989b90335003e005800f001607b41b780f508aa0f0c05f400f846200440f6839d097a1254020807d033a096c0348032801708bc40380310a96003c00587ef057a231a007c00f0052002c0188013100e00a4213878b0f521f5401787ee806f1d0c201402f800e19cc34589cd0bb6140c2a589370eb2069c3ae802f069e27e413b80eb08061cf437586cf038e081c0b1402f800e176c252854b0a061d64368874f0e7a1d14017840313a22c5c0e98b48805f001c2ed854b0a0619cc3ac88e1132e131407584190cba25242c9402984820b5c165836d052e0704131898302ce014a007c00b0062003c1568806801f0cec00580310022201c16b80070a96140c3398759059609043f6878b0f521fbc19589370d16273430482bf04a611a41fe8271132e238422484410ffe03ac27484e3022a15a41a483470942095404c400b801e00c400580150026201c21387f30f5200a43ea401581720db41e4816708aa0612005c00f00620cec00580070fda1fcc3c587a901661f52005c00b100e023c0aa877302ee001c1c783a1006e0ef2005c00b048212f40308807000e002c120854b0f52005412e8167005e23cc15a8b45021e0e8401bc68515650056003854b0a061d6400582410fda1e2c3d48015049200bc12981cd02ce18242e9833d094a166c2cb82e1139a253c2fd84890cb603ac0db89ac802b084400a402f8492094c3048485019e17ea00ac007048223cc15982731702053a005c00b002a05540478462802b001c0bd800b08ce090400a80a308c622d4035829904e60ddc535401582f6119c120825d029e0c9c5c083770725003e01884bd002a0edc2eb8305005e0b6c42980a7001d00be00386730a06152c0c4833706fa109c3c587a90faa00945048685166203641cd872b0e8e2acc20c81a7049a0ec200ac807000e0cec01885030ce612f400a837b0fda1f5412783a5035e059c144802f07ca03841d0889312a500d61848174806308bc1ce402d8f3e001a00ac00704820b5c16583a5035e12541398b808023001c3f687d500621fba007c3b705fa241c30b814f02ee0c8401782d10221001e418822f0fe2003c0038011100e07c43fe8557000a1fbc4ef844e8023001c007836f002200542d5808301ea04b44034015800e003c00881f10ffa201c01d8007078600d2008c6710022003c0f6800706de006c0f887fd0fe61e2c40387d50fee1a142f28507007a1d7401687ff002a0c4c5c88b410c2612ec2c786290fde26d44c688d4802b0dbc0f6802d0ffe1a140f887fd0ce21d743c587f3089e1fbc272801507ca0e842a18982805b04bc28e8a83005a00dc0ae403d80221fdc403800f000e006c3ea8455128e03d2008c00f000e0044403836f03da037c5a983c303e21ff401a80c10077152c281861300361f541e181ed06de29a45af80e108e61fbc30e8ae9037100d60f6836f002a0f92019c23d00790046150800f03da001c1b781f10ce20044432826b013e0274023886d09e200ec0f888650ae2292403181150d220dfa00ac28904d50046338800f000e07c43fe80c1001e001c0f887fd0d0a11544e6861301e9003e3f888070022003c00383c303e21ff43d485570b0a00542d588fb002f05f43ff401583e21ff42ab8007002a017402b40158f52075c0f88585008a1ff400384cf002623ec56381490b8a1ffa007c0070022005c02e803307861ea43fb87d5002a251c2f281f10ffa152c02f878b0fe602940e980250fde1a2c4e6860b001e0c3c51140258bae0194061890711e60b440634017800e00441e184cf00260e7400b8015802a16ac08581f50b5607c43ea88f30bc2158c0018025009d005e2a581f10f72133c1508427066e1fcc3c587a90faa17840d38029002e1fbc345875d139a1824305804301d600d43298b53098a0a3c1fe84030486094c39e873f04321b4413e8277061e0162021c7f30a960a8421388e113f223ec1fe87510ffe094c3a0828f0432100c12189b6806b0a8402484cf0faa17843c5842701d600d412182690ee6010c1fe840304a6240439e821904ee2d3c375404385420f0c20687ff1622254409984eb0ad2162c24181ba806b0a84213828f0b9a1ffc20a899712ce240200bc5d7002e241a014c5e10a96184c4a087e50d36127411a8a2b0069005e1608049018d)) (q (ReplayFast.packedGroup 6 0xe840504003804a001c001800b000200dc342827500121fcc3fb802106de123c3f7800d072e001c2778018801b001c13a802113ae0e8400d4003804a001c00580090d0a009c00189fd0aee15ec00384d50f12176c339878b0fee1ea420b880f140e16fc12686ed09361d3a001c007001609d400985db0d0a27f42b48a990742002422280270d2e0004211878b0fee1ffc02287a9001a008400a835703ea1ff401c87ef00060ea429e84dd126e266c028402785b21eba005c00b004b20c4403400b8002002c3ea802503f60de41048006804b07ec41880070faa0094403400b8016001c312800909aa1e243fb87d50f52175408e87ed06da13ba00cc0070d0a1894339853b13fa247445085590031009619283a11531007e15385fd0f6900660db88388017002c0008831001b1e2c00688068017001c000800b0ffe1f5441888070d0a00540fd8ab307420c9200ac007000220c440386850012108c3d489fd006615a41ab87fc80171e2c41888070016003600386130d0a032c4eb89fd13720c3418a81b70a621b8c591400b9062201c34281f5000e1f5431280090fee17643c589d713fa0e840db80530fda0e9c1d687ef01ee182411340019062003400580150032000200dc1ed06de02fa00cc36f0786002440387f70faa251c01387ef12ba07b405f400180121e1c00088070fee1ea424f8aa28003001c0048787002a004c005800d066e108c3c588070fee1ea43ea82e300fe006424f880b082e00943ff87ef0d16083c000801b097a152c29689b28037017c20287430e821ba437c807b11ee1b7c0e98513029a034c07840018002007c289882b13c2074c4cf40158012003400d878706da002c1e188070fee1ea424f8aa3002a1fbc5a082d707ca073446b839c801b20c400385d3001600243c588070fee1fb4286849f001a04f4018817f00221f541be89471016093c2f180350aa6166c0e886f1134e1bfc4878959065e2d440914035827a1e2c0f680410a7a166c2de8594806300243fb849f0a1a0de4018861316822d6423a87ef03da00d2018c02b0aa60d442cd87ef039a076a015c00705ae0b2c1bc81ed064a17740368081052a11a409d400d800e19cc00487f7093e14343f6878b0fe6174c005833b0f522a8c02a87ff0032003400887d500fe0df4405805f049e178c1af8a89050600ac4d48424801b001c00582cb05ae003401882c104de05e2018c00705520afc040860502dd006600387a900121fdc24f850d0f161fcc2e98613167a0434322833d129e0ef430e861f0a4a15a43f0859503a6153c44f400d800e002c00487f7093e174c211800d0c120b0432285890c3a149427184eb07be17742968137070a172a006c00705ae0b2c004815105520afc1ed80810116181429285890b160aac479400b90620e74005831b14b5002e00386790c4a174c1ce8b1f000e19e431283530ba6140c004878b100e1fdc342854b0eba14ec252849f16621d3c32588d70e4a0b945a480b706310026418822f100e08bc018800d03e2006407f8019001600243fe855713be04240084009800e00640fd8527001609041bc8008801b00c400c81fb001607c401d400980e60804004800c807708e411880210622040c3fe40218042001a018c22f006100ce00385570d0a275c4fe89b9036e182c30880e90a1629fc22f4031803200c40f8800b0ffa005e2ab85ab06a21ea43f78a7f077a005a018c1f1001600cc01881f10032002c26a80070d0a2a644dc860b0c2227f40db87a9008a1ff42c2845e80671ea43ff8a7f0ff900c60f8800b0aae1ff200cc22f0032201a013c21b000d00661178019004e002c213803103e200cc1cc83970ffe1fbc27b8311039a2bac4478571079d00ce3f987ff0ffa13dc0f788568063002c00c8427006207c43f6800710d6176c2a983070046093c11480330f161ffc3fe84f70962254c0a98a1d032621f41164033800e093c01185db04ea05fc4ae855311d61a7c01d878f121e0d2432b865909ee0bbc23885c3134e136425040318faa002c01880268033295401381f1045e04f4005803308de001c339855309aa109c3ea80190fe61e2c3f680110ffa008c1de85030c3a05c42928a690ad22a3201dc0070ce6176c4ae85530d3e23ac32b87ed000e093c48783490b8607cc0d9841907661ce43a540198032001a019c00b0063154c4ef8230804f08bc403800b004e07c43fe87a90aa616140d487fe804f295411784d50016109c013833703e200c400385530fe61ea402287fd0faa19cc00980e903ae176c0738149126e1132018c1f1004e002c3fe87a901d200c41cc885680630db412082cb0425009e00584d503e21fcc3c587a90ffa10cc3f640218faa006606487ec801f14f40a3400b845e201c005800f006200ec019801900420dbc041812c8043001c18986130f161fcc2d585db04ea19cc0fa817f070e0044011824f077a1874313817d0b5a1ffc0138283004215a427889db042a1aca01dc019000e00de18980ca80671ff429381010a0a0a42018c0070016003c00c85db0a4e00c407a85ab0d0a001c07a85ab06de07d431289d7074227f41f2856906120c84325812b093205740e581990b4900c61c380070016003c00c82750046187401885ab03ea004402083bd01a216b2018c0c9000d00660188019006207d400386250c26) (q (ReplayFast.packedGroup 3 0x143ea817f0022093c01183bd0c3a05f400687fe800b16ac1bc8005027e001c1bc80090fee17640fd8130800b001c1bc87ed0b5619cc01582d7059604d43f7832b06f207ec2d58161000a148c3fe400d800e1764339841709f60a3419f834516760e8432e825f0b59002e012800b0006000400b839c8017002c000800301361f54017802c8017001c19d80090002000c00686730b56108c3fb87a90fda003c00b87fd0bfe1ffc20b811d1272120400585d4801f001c3f687a900121fdc3f9833b0002000c2d581f500521f541108b41065604e40f885dd03861ff4040801d001e1372006c00708461e242ff801e8017) (ReplayFast.packedGroup 2 0x22f0fe208bc0008003001603fc00380010016000c0048423000a003c0bf8011001a085c28e84e2802300141a5400d8b560024418800710a217c43ee886d0c3a093c006400f8002000c0ea800a800b00040058003000e16ac00487f70fda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455182 : (runProg 6 (evenMask 217) (s2455182,get4 s2455182 0) p2455182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h50 h56 h58 h60 h64 h94 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2455182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z814 1),Z1727,(R Z2722 u181 181)⟩,⟨Z287,(R Z994 u148 148),(R u101 Z1939 101),(R u57 Z3014 57)⟩,⟨Z479,(R u71 Z1172 71),Z2234,Z3430⟩,⟨Z644,Z1450,Z2411,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4059 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,Z891,Z1813,(R u56 Z2808 56)⟩,⟨(R u71 Z327 71),Z1032,Z2029,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z512,Z1219,Z2260,Z3524⟩,⟨(R Z702 u94 94),Z1553,Z2475,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4092 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z913,Z1848,(R u56 Z2869 56)⟩,⟨(R u71 Z362 71),Z1089,Z2126,Z3293⟩,⟨Z548,Z1358,Z2332,Z3635⟩,⟨(R u71 Z742 71),Z1585,(R Z2616 u179 179),Z3960⟩⟩,⟨⟨⟨Z163,Z4132,Z163,Z163⟩,Z947,(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨Z440,Z1129,(R Z2195 u171 171),Z3327⟩,⟨Z597,(R u60 Z1403 60),Z2368,Z3701⟩,⟨Z785,Z1650,(R u60 (R u56 Z2665 56) 60),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z823 1),Z1750,Z2753⟩,⟨Z291,Z999,(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57)⟩,⟨Z483,Z1182,Z2238,Z3449⟩,⟨Z653,(R Z1473 u157 157),Z2420,Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4071 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,Z1819,(R u56 Z2815 56)⟩,⟨Z334,Z1051,Z2048,Z3231⟩,⟨Z523,(R Z1231 u120 120),(R Z2270 u124 124),Z3599⟩,⟨(R u7 Z710 7),Z1568,Z2485,(R Z3942 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z921,Z1859,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u71 Z367 71),(R Z1101 u150 150),(R (R Z2141 u58 58) u170 170),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z569 u140 140),(R Z1365 u155 155),Z2340,Z3647⟩,⟨(R u71 Z749 71),Z1590,(R (R Z2642 u113 113) u123 123),Z3968⟩⟩,⟨⟨⟨Z182,(R Z4141 u50 50),Z182,Z182⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z453,(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),Z3380⟩,⟨Z615,Z1422,Z2382,Z3753⟩,⟨Z791,(R Z1655 u94 94),Z2677,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),Z1760,(R u56 Z2767 56)⟩,⟨(R u7 Z303 7),Z1008,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨Z490,Z1194,(R u60 Z2242 60),Z3488⟩,⟨Z669,(R (R Z1497 u94 94) u125 125),Z2434,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,Z1827,Z2845⟩,⟨(R u7 Z339 7),Z1060,(R u57 Z2067 57),(R (R Z3235 u64 64) u191 191)⟩,⟨Z531,(R u57 Z1253 57),(R u37 Z2278 37),Z3604⟩,⟨(R u7 Z720 7),(R Z1574 u32 32),(R u57 Z2506 57),Z3947⟩⟩,⟨⟨⟨Z153,Z4112,Z153,Z153⟩,Z928,Z1868,(R u57 Z2920 57)⟩,⟨Z387,Z1114,Z2161,Z3318⟩,⟨Z573,(R Z1388 u89 89),Z2344,Z3665⟩,⟨Z762,Z1595,Z2647,Z3978⟩⟩,⟨⟨⟨Z186,(R Z4147 u50 50),Z186,Z186⟩,Z968,(R u37 Z1910 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z465 u26 26),(R Z1151 u151 151),(R u60 Z2226 60),Z3386⟩,⟨Z626,Z1428,Z2388,Z3769⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),(R (R Z2698 u120 120) u124 124),(R (R Z4019 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4050 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,Z864,Z1787,Z2798⟩,⟨(R u7 Z316 7),Z1019,Z2011,Z3178⟩,⟨Z496,(R Z1203 u32 32),Z2253,Z3500⟩,⟨Z685,Z1520,(R (R Z2460 u64 64) u176 176),Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,(R Z1841 u164 164),(R Z2855 u120 120)⟩,⟨(R u7 Z343 7),(R Z1074 u69 69),(R u57 Z2080 57),(R (R Z3259 u123 123) u125 125)⟩,⟨Z541,Z1342,(R u101 Z2304 101),Z3612⟩,⟨(R Z728 u143 143),Z1581,Z2600,Z3953⟩⟩,⟨⟨⟨Z158,(R Z4121 u50 50),Z158,Z158⟩,Z940,(R u37 Z1885 37),(R u57 Z2924 57)⟩,⟨(R Z410 u137 137),Z1125,Z2188,Z3322⟩,⟨Z593,(R Z1392 u123 123),Z2349,Z3689⟩,⟨Z773,Z1605,(R u60 Z2655 60),Z3986⟩⟩,⟨⟨⟨Z247,(R Z4157 u50 50),Z247,Z247⟩,Z982,(R u101 Z1933 101),(R u57 Z3010 57)⟩,⟨Z472,(R u71 Z1165 71),Z2230,Z3420⟩,⟨Z632,Z1437,Z2398,Z3823⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),(R u37 Z2710 37),(R Z4023 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4028 u26 26) u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z817 1),(R Z1735 u50 50),(R u101 Z2736 101)⟩,⟨Z288,(R Z995 u148 148),(R u101 Z1940 101),(R u57 Z3015 57)⟩,⟨Z480,(R u71 Z1174 71),(R u60 Z2235 60),Z3443⟩,⟨(R Z647 u69 69),(R Z1469 u157 157),Z2414,Z3896⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4063,(R u1 Z39 1),(R u1 Z39 1)⟩,Z892,Z1814,(R u56 Z2810 56)⟩,⟨(R u71 Z330 71),Z1034,(R u56 Z2030 56),(R (R Z3208 u94 94) u125 125)⟩,⟨Z515,Z1220,Z2262,Z3545⟩,⟨(R Z704 u94 94),Z1564,Z2478,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,Z1854,(R u56 Z2875 56)⟩,⟨(R u71 Z363 71),Z1091,Z2135,Z3294⟩,⟨Z551,(R Z1362 u155 155),Z2333,Z3641⟩,⟨(R u71 Z745 71),Z1586,(R Z2618 u179 179),(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z179,(R Z4134 u50 50),Z179,Z179⟩,Z948,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z444,(R u7 Z1135 7),(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨Z598,(R u60 Z1404 60),Z2370,Z3746⟩,⟨Z787,Z1651,(R u56 Z2666 56),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z827 1),Z1752,(R u56 Z2755 56)⟩,⟨Z293,Z1000,(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57)⟩,⟨Z485,Z1183,(R u60 Z2239 60),Z3469⟩,⟨Z658,(R (R Z1494 u89 89) u94 94),Z2427,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4072 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1822,Z2821⟩,⟨(R u7 Z335 7),Z1053,Z2055,(R (R Z3232 u64 64) u191 191)⟩,⟨Z525,(R u57 Z1248 57),(R Z2273 u124 124),Z3601⟩,⟨(R u7 Z713 7),Z1569,Z2487,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4105,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,Z1865,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u71 Z368 71),Z1105,(R (R Z2142 u58 58) u170 170),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z570 u140 140),(R Z1366 u155 155),Z2341,Z3651⟩,⟨Z754,Z1591,(R Z2643 u113 113),Z3971⟩⟩,⟨⟨⟨Z183,Z4142,Z183,Z183⟩,Z961,(R u37 Z1906 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z455,(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨(R Z621 u5 5),Z1423,Z2383,Z3754⟩,⟨Z794,(R Z1656 u94 94),Z2683,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1763,(R u56 Z2768 56)⟩,⟨(R u7 Z304 7),Z1009,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨Z491,(R u56 Z1195 56),(R u60 Z2243 60),Z3491⟩,⟨Z671,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2435,Z3913⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4079,(R u65 Z66 65),(R u65 Z66 65)⟩,Z904,Z1831,Z2847⟩,⟨(R u7 Z340 7),Z1064,(R u57 Z2070 57),(R (R Z3236 u64 64) u191 191)⟩,⟨Z535,(R u57 Z1254 57),(R u37 Z2291 37),Z3608⟩,⟨(R u7 Z722 7),(R Z1577 u32 32),(R Z2511 u50 50),Z3948⟩⟩,⟨⟨⟨Z155,Z4115,Z155,Z155⟩,Z930,Z1869,(R u57 Z2921 57)⟩,⟨(R u1 Z389 1),Z1121,(R Z2165 u105 105),Z3319⟩,⟨Z577,(R (R Z1389 u89 89) u123 123),Z2345,Z3666⟩,⟨Z765,Z1597,(R u60 (R u56 Z2652 56) 60),Z3979⟩⟩,⟨⟨⟨Z187,Z4152,Z187,Z187⟩,Z969,(R u37 Z1911 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z467,(R u71 Z1158 71),Z2227,Z3388⟩,⟨Z628,Z1431,Z2389,Z3773⟩,⟨Z799,(R u37 (R u1 Z1672 1) 37),(R (R Z2699 u120 120) u124 124),(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z865,Z1788,(R Z2800 u120 120)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1020,(R u56 Z2023 56),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z499,Z1209,Z2254,Z3505⟩,⟨Z689,(R (R Z1521 u26 26) u32 32),(R (R Z2461 u64 64) u176 176),Z3924⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R Z1842 u164 164),(R Z2856 u120 120)⟩,⟨(R u7 Z344 7),(R Z1075 u69 69),Z2086,(R (R Z3260 u123 123) u125 125)⟩,⟨Z545,Z1347,(R u101 Z2317 101),Z3613⟩,⟨(R u71 Z733 71),Z1582,Z2606,(R Z3954 u50 50)⟩⟩,⟨⟨⟨Z159,Z4129,Z159,Z159⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57)⟩,⟨(R u65 Z415 65),(R Z1126 u94 94),(R Z2191 u171 171),Z3323⟩,⟨Z594,(R (R Z1393 u89 89) u123 123),Z2354,Z3690⟩,⟨Z776,Z1639,(R u60 Z2656 60),(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4167,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z991 u148 148),(R u101 Z1935 101),(R u57 Z3011 57)⟩,⟨Z476,(R u71 Z1167 71),(R u60 Z2231 60),Z3424⟩,⟨Z635,(R Z1444 u124 124),Z2401,Z3824⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),(R Z4024 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4029 u26 26),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u1 Z819 1),(R Z1737 u50 50),(R u101 Z2742 101)⟩,⟨Z289,(R Z996 u148 148),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨Z481,(R u71 Z1175 71),Z2236,Z3445⟩,⟨(R Z651 u69 69),(R Z1470 u157 157),Z2415,Z3897⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4065 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,Z894,Z1817,(R u56 Z2811 56)⟩,⟨(R u71 Z331 71),Z1041,(R u56 Z2031 56),Z3211⟩,⟨Z519,Z1222,Z2264,Z3546⟩,⟨Z705,Z1565,Z2483,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z918,Z1856,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u71 Z364 71),Z1094,(R (R Z2138 u58 58) u170 170),Z3300⟩,⟨Z557,(R Z1363 u155 155),Z2335,Z3644⟩,⟨(R u71 Z746 71),Z1588,(R Z2619 u179 179),(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z180,Z4138,Z180,Z180⟩,Z950,(R u101 Z1899 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z447,(R u7 Z1137 7),(R Z2218 u105 105),Z3357⟩,⟨Z599,(R u60 Z1414 60),Z2373,Z3750⟩,⟨Z788,(R Z1653 u94 94),(R u60 Z2667 60),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z830 1),Z1753,(R u56 Z2757 56)⟩,⟨(R Z295 u69 69),Z1002,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨Z486,(R u56 Z1186 56),(R u60 Z2240 60),Z3470⟩,⟨Z664,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2430,(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4073 u32 32) u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,Z901,Z1824,Z2832⟩,⟨(R u7 Z336 7),Z1054,(R Z2060 u120 120),(R (R Z3233 u64 64) u191 191)⟩,⟨Z526,(R u57 Z1250 57),(R Z2275 u124 124),Z3602⟩,⟨(R u7 Z714 7),Z1571,(R u57 Z2499 57),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4106,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,Z1866,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u71 Z370 71),Z1109,(R (R Z2143 u58 58) u170 170),(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z571 u140 140),(R Z1367 u155 155),Z2342,Z3661⟩,⟨Z758,Z1592,(R (R Z2644 u113 113) u123 123),Z3972⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,Z964,(R u37 Z1907 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z458,(R u7 Z1148 7),Z2223,Z3384⟩,⟨(R Z623 u5 5),Z1425,Z2385,Z3756⟩,⟨Z796,Z1657,Z2689,(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z849 65),Z1765,Z2773⟩,⟨(R u7 Z305 7),Z1017,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57)⟩,⟨Z493,(R u56 Z1198 56),Z2250,Z3495⟩,⟨(R Z674 u142 142),Z1509,(R (R Z2456 u64 64) u176 176),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,(R Z1839 u164 164),Z2850⟩,⟨(R u7 Z341 7),Z1067,(R u57 Z2074 57),Z3245⟩,⟨Z538,(R (R Z1335 u89 89) u94 94),(R u37 Z2294 37),Z3610⟩,⟨(R u7 Z723 7),(R Z1578 u32 32),(R Z2590 u113 113),Z3951⟩⟩,⟨⟨⟨Z156,Z4118,Z156,Z156⟩,Z932,(R u37 Z1875 37),(R u57 Z2922 57)⟩,⟨(R u1 Z398 1),(R Z1123 u94 94),Z2170,Z3320⟩,⟨Z579,(R (R Z1390 u89 89) u123 123),Z2346,Z3668⟩,⟨Z769,Z1598,(R u56 Z2653 56),(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z189,(R Z4153 u50 50),Z189,Z189⟩,Z970,(R u37 Z1913 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z469,(R u71 Z1161 71),Z2228,Z3390⟩,⟨Z629,Z1432,Z2392,Z3820⟩,⟨Z800,(R u37 (R u1 Z1677 1) 37),Z2700,(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4056,Z35,Z35⟩,Z876,Z1791,Z2806⟩,⟨(R u71 Z320 71),Z1021,(R u56 Z2025 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z503,Z1210,Z2256,Z3506⟩,⟨(R Z699 u94 94),(R (R Z1523 u26 26) u32 32),Z2465,(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,Z909,(R Z1843 u164 164),(R u56 Z2862 56)⟩,⟨(R Z360 u136 136),Z1076,Z2117,(R Z3262 u123 123)⟩,⟨Z546,Z1353,Z2329,Z3632⟩,⟨(R u71 Z736 71),Z1583,Z2613,Z3958⟩⟩,⟨⟨⟨Z160,Z4130,Z160,Z160⟩,Z944,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨(R u65 Z418 65),(R Z1127 u94 94),(R Z2193 u171 171),Z3324⟩,⟨Z595,Z1394,Z2359,Z3691⟩,⟨(R Z779 u32 32),Z1641,Z2657,Z3997⟩⟩,⟨⟨Z284,(R Z992 u148 148),(R u101 Z1936 101),(R u57 Z3012 57)⟩,⟨Z477,(R u71 Z1169 71),Z2232,Z3425⟩,⟨Z637,Z1447,Z2404,Z3854⟩,⟨Z804,Z1712,(R u37 Z2714 37),(R Z4025 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4032 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z821 1),Z1749,(R (R Z2748 u113 113) u125 125)⟩,⟨Z290,Z997,Z1957,(R u57 Z3110 57)⟩,⟨Z482,Z1177,(R u60 Z2237 60),Z3446⟩,⟨Z652,(R Z1472 u157 157),Z2418,Z3900⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4070 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1818,(R u56 Z2813 56)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1046 u5 5),Z2033,Z3226⟩,⟨Z522,Z1225,Z2267,Z3598⟩,⟨(R u7 Z707 7),Z1566,Z2484,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4101,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,Z1857,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u71 Z366 71),(R Z1099 u150 150),(R (R Z2140 u58 58) u170 170),Z3306⟩,⟨(R Z568 u140 140),(R Z1364 u155 155),Z2339,Z3645⟩,⟨(R u71 Z748 71),Z1589,(R (R Z2641 u113 113) u123 123),Z3966⟩⟩,⟨⟨⟨Z181,Z4139,Z181,Z181⟩,Z952,(R u101 Z1901 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z451,(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),Z3359⟩,⟨Z609,Z1421,Z2376,Z3752⟩,⟨Z790,(R Z1654 u94 94),Z2676,(R Z4011 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z833 u145 145),Z1754,Z2762⟩,⟨(R Z298 u69 69),Z1003,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨Z488,(R u56 Z1189 56),Z2241,Z3475⟩,⟨Z668,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2432,Z3905⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4077 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1825,Z2843⟩,⟨(R u7 Z338 7),Z1058,(R Z2061 u120 120),(R (R Z3234 u64 64) u191 191)⟩,⟨Z529,(R u57 Z1251 57),Z2276,Z3603⟩,⟨(R u7 Z716 7),Z1572,(R u57 Z2503 57),Z3946⟩⟩,⟨⟨⟨Z141,(R Z4108 u50 50),Z141,Z141⟩,Z926,Z1867,(R u57 Z2919 57)⟩,⟨Z386,Z1112,Z2154,Z3317⟩,⟨(R Z572 u140 140),Z1384,Z2343,Z3663⟩,⟨Z759,Z1594,(R (R Z2646 u113 113) u123 123),(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,Z966,(R u37 Z1908 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z461 u26 26),(R u7 Z1149 7),Z2224,Z3385⟩,⟨(R Z625 u5 5),Z1426,Z2386,Z3757⟩,⟨Z797,(R Z1658 u94 94),(R (R Z2694 u120 120) u124 124),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z859 u89 89) u113 113),Z1773,Z2786⟩,⟨(R u7 Z314 7),Z1018,(R u101 (R u71 Z2000 71) 101),Z3158⟩,⟨Z494,(R u56 Z1201 56),Z2251,Z3496⟩,⟨Z680,Z1510,(R (R Z2458 u64 64) u176 176),Z3922⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R Z1840 u164 164),(R Z2853 u120 120)⟩,⟨(R u7 Z342 7),(R Z1072 u69 69),(R u57 Z2076 57),(R (R Z3258 u123 123) u125 125)⟩,⟨Z540,Z1341,(R Z2299 u173 173),Z3611⟩,⟨(R u7 Z725 7),Z1580,Z2594,Z3952⟩⟩,⟨⟨⟨Z157,(R Z4120 u50 50),Z157,Z157⟩,Z935,(R u37 Z1883 37),(R u57 Z2923 57)⟩,⟨(R u1 Z402 1),(R Z1124 u94 94),Z2185,Z3321⟩,⟨Z588,(R (R Z1391 u89 89) u123 123),Z2348,Z3670⟩,⟨Z771,Z1604,(R u56 Z2654 56),(R Z3984 u32 32)⟩⟩,⟨⟨⟨Z190,(R Z4156 u50 50),Z190,Z190⟩,Z976,(R u37 Z1914 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z470,(R u71 Z1163 71),(R u60 Z2229 60),Z3417⟩,⟨Z631,Z1434,Z2394,Z3821⟩,⟨Z801,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),(R Z4022 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4057,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z889 u26 26) u50 50),Z1799,(R u56 Z2807 56)⟩,⟨(R u71 Z321 71),Z1022,(R u56 Z2028 56),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z509,Z1213,Z2258,Z3521⟩,⟨(R Z701 u94 94),(R (R Z1526 u26 26) u32 32),Z2473,(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4091 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z910,(R Z1844 u164 164),(R u56 Z2863 56)⟩,⟨(R u71 Z361 71),Z1087,Z2124,(R (R Z3263 u123 123) u125 125)⟩,⟨Z547,Z1355,Z2330,Z3633⟩,⟨(R u71 Z739 71),Z1584,(R Z2615 u179 179),Z3959⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,Z945,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨(R u65 Z424 65),(R Z1128 u94 94),(R Z2194 u171 171),Z3325⟩,⟨Z596,Z1402,Z2362,Z3696⟩,⟨(R Z782 u32 32),Z1642,(R u60 (R u56 Z2664 56) 60),(R Z3999 u26 26)⟩⟩,⟨⟨Z285,(R Z993 u148 148),(R u101 Z1938 101),(R u57 Z3013 57)⟩,⟨Z478,(R u71 Z1171 71),(R u60 Z2233 60),Z3427⟩,⟨Z641,Z1449,Z2408,Z3866⟩,⟨Z811,Z1723,(R u37 Z2716 37),(R Z4026 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455182 ok2455182)
