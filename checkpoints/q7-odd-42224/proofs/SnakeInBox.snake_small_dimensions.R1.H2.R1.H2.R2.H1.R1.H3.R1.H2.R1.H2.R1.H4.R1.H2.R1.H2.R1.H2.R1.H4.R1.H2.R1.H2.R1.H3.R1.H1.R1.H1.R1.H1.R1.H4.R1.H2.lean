import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2446697 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138554572243056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828761849185206420) (lf 6913024035) (lf 3293443)) (node (lf 14027202705) (lf 140750240481440) (lf 136904835915977) (lf 3285391)) (node (lf 99517413531813) (lf 15906513101) (lf 62129856929839) (lf 109961632350236)) (node (lf 130304007577765) (lf 16846135515) (lf 8523833451) (lf 139650460008506))) (node (node (lf 11074183301) (lf 1531963) (lf 1062977070778040516) (lf 3326247)) (node (lf 116560313360516) (lf 55531042086981) (lf 9150666052579047833768) (lf 3187075)) (node (lf 10847144907794593103878) (lf 1712209) (lf 9372026984762097385646) (lf 11274936360)) (node (lf 12819226795) (lf 105180088500219139439820828) (lf 141304224768237) (lf 16913031292))) (node (node (lf 110512261177481) (lf 3959791645) (lf 1071984270166999238) (lf 3309885)) (node (lf 990879889489084556) (lf 1630279) (lf 68727060930661) (lf 11543085063)) (node (lf 10920940892388331913224) (lf 8855446076609906966728) (lf 9445818464107209818288) (lf 116559775957036)) (node (lf 132503030849709) (lf 139103053652125) (lf 141304358887615) (lf 15302516836))) (node (node (lf 647215) (lf 1564847) (lf 62129454227529) (lf 3342673)) (node (lf 8338730055520019054755) (lf 876623) (lf 139104396091597) (lf 647192)) (node (lf 129205167038635) (lf 1827015) (lf 137454121795762) (lf 126455917625396)) (node (lf 3557187619) (lf 6510338141) (lf 141304224751857) (lf 125359358771296)))) (node (node (node (node (lf 13020446852) (lf 139654889193596) (lf 13020446852) (lf 13020446852)) (lf 1564839) (lf 15772475619) (lf 3547567)) (node (lf 46732801122323) (lf 565315) (lf 132506789388489) (lf 3441009)) (node (lf 125906229469349) (lf 15906611405) (lf 110621361574202983892762670) (lf 123155772080156)) (node (lf 1062944631225090188) (lf 14967070875) (lf 16980599019) (lf 1597519))) (node (node (lf 73735) (lf 138001528610971) (lf 1062977070777794724) (lf 3260715)) (node (lf 12483526811) (lf 125907840344261) (lf 15906726115) (lf 3416479)) (node (lf 15503532199) (lf 62128917192721) (lf 13577312605488510992464) (lf 125355600674856)) (node (lf 16040583343) (lf 139103053766869) (lf 1153060609606910172) (lf 116561655005256))) (node (node (lf 9887797112474236461060) (lf 8389042221) (lf 1071983720075411622) (lf 3178821)) (node (lf 10805813393) (lf 1646665) (lf 68727060930605) (lf 15301640199)) (node (lf 6789194545579406164104) (lf 1745107) (lf 974947) (lf 131952938975276)) (node (lf 11879686313) (lf 9298167940976811278492) (lf 1153061709118423230) (lf 16644694136))) (node (node (lf 1187857) (lf 17114325179) (lf 57731139051561) (lf 3318163)) (node (lf 24741763391493) (lf 1925325) (lf 139104127590573) (lf 15301640216)) (node (lf 1053937981860438178) (lf 6510256153) (lf 2039929) (lf 139650057355316)) (node (lf 12550840499) (lf 141302345490653) (lf 17249050865) (lf 138553498501216)))) (node (node (node (lf 4630683653) (lf 16711622837) (lf 1876069) (lf 3326221)) (node (lf 46732801187861) (lf 1614019) (lf 128108474212521) (lf 3359091)) (node (lf 125905692565637) (lf 663631) (lf 132507192058031) (lf 136349911810076)) (node (lf 7449485359) (lf 1810525) (lf 17114816731) (lf 15301640259))) (node (node (lf 22541129293829) (lf 1126004372998078634) (lf 108203214755541699262988326) (lf 3178801)) (node (lf 88521223397525) (lf 125907571875973) (lf 16846282987) (lf 3359103)) (node (lf 15503581351) (lf 114912724066449) (lf 13577312604388730732592) (lf 138549740404776)) (node (lf 62125695688749) (lf 139103322218709) (lf 140754468831452) (lf 131954818023496))) (node (node (lf 112710479126669) (lf 1423205655862673436) (lf 57731273498697) (lf 3211591)) (node (lf 1335331) (lf 1044949476249747652) (lf 139104396091627) (lf 10469212184)) (node (lf 8560118009301034107016) (lf 6241820755) (lf 811059) (lf 102266661453876)) (node (lf 16174686381) (lf 69825498701855) (lf 141304359002353) (lf 17047347326))) (node (node (lf 9731940489) (lf 17248542897) (lf 66527500509225) (lf 3457381)) (node (lf 55528894341157) (lf 1053962173398220994) (lf 9298240007368016167084) (lf 16912449560)) (node (lf 7315267629) (lf 8120967241) (lf 17181909176) (lf 13893058618)) (node (lf 12550824099) (lf 9445746397716005126304) (lf 17249018081) (lf 136354743648356)))) (node (node (node (lf 13221568645) (lf 12416622761) (lf 13134568226422339960868) (lf 3260687)) (node (lf 117110136283269) (lf 1613893) (lf 136904835670185) (lf 3424633)) (node (lf 8412526037914533249156) (lf 1712335) (lf 140203773452463) (lf 98967321215016)) (node (lf 11879702695) (lf 68725987057741) (lf 9372081034554964132026) (lf 16107724912))) (node (node (lf 79791760533807327459983364) (lf 9224227823600260169882) (lf 128108608413863) (lf 3522869)) (node (lf 121506572230805) (lf 125908377182341) (lf 1941613) (lf 3473791)) (node (lf 10920940892388331929636) (lf 132506252353737) (lf 132507192107185) (lf 13087637548)) (node (lf 62125695639569) (lf 139103322218653) (lf 14093884496544902398014) (lf 14227767375))) (node (node (lf 112711552966797) (lf 1432179320012783646) (lf 62129454243881) (lf 3244363)) (node (lf 12013838499) (lf 1044949476249747592) (lf 139104127639725) (lf 12482723864)) (node (lf 96218878664867) (lf 117112082825364) (lf 2056371) (lf 13893009460)) (node (lf 132503030800529) (lf 17114603743) (lf 17249067257) (lf 131955623329876))) (node (node (lf 11879456905) (lf 17248428193) (lf 128108608659625) (lf 3424615)) (node (lf 125905424130211) (lf 6241755205) (lf 9298240007367613317292) (lf 98966515908636)) (node (lf 130304007577771) (lf 1794139) (lf 2056315) (lf 126456320278586)) (node (lf 99517816152213) (lf 6913040483) (lf 3195139) (lf 136354877866086))))) (node (node (node (node (node (lf 1335429) (lf 139654083887216) (lf 1335429) (lf 1335429)) (lf 99517749035156) (lf 15504023779) (lf 3326211)) (node (lf 7674638256168252833928) (lf 1153025970560958624) (lf 136904835915945) (lf 3342703)) (node (lf 95119098552453) (lf 14832738501) (lf 69826572574823) (lf 10469629980)) (node (lf 792728653582860428) (lf 14832853147) (lf 8523833435) (lf 13422362691))) (node (node (lf 13221666949) (lf 4228341803) (lf 1062977070778040484) (lf 3408169)) (node (lf 1269787) (lf 55531042021381) (lf 9150666052578913616040) (lf 3219847)) (node (lf 11342766243) (lf 62128917192781) (lf 9372022478413690945710) (lf 13892911144)) (node (lf 16040452267) (lf 123709890978005) (lf 141304224768221) (lf 17046683715))) (node (node (lf 92368641532036) (lf 8389091373) (lf 1071984270166999206) (lf 3277119)) (node (lf 990878240020267148) (lf 12027628456416746422278) (lf 62129722662989) (lf 12080021511)) (node (lf 128104447402149) (lf 8855378520966094717072) (lf 9445818464106941382832) (lf 123156845821996)) (node (lf 11879702697) (lf 9298167940976811344076) (lf 140204578824415) (lf 16107044943))) (node (node (lf 9961593105864873607174) (lf 2089151) (lf 62129454227497) (lf 3227987)) (node (lf 1351717) (lf 12175328519692063703106) (lf 139104396091565) (lf 1695768)) (node (lf 102816082649251) (lf 14899888326) (lf 8523817079) (lf 131953475846196)) (node (lf 3557187603) (lf 6510338129) (lf 141304224751841) (lf 126458870415456)))) (node (node (node (lf 1089541) (lf 104465954128038) (lf 15504007331) (lf 3211529)) (node (lf 29139004497941) (lf 581699) (lf 132506789388457) (lf 3457393)) (node (lf 125905424130181) (lf 14832738445) (lf 132507192090855) (lf 125354795368476)) (node (lf 1062946280693858444) (lf 14698569883) (lf 16980599003) (lf 14227767363))) (node (node (lf 319495) (lf 102816351084699) (lf 1892455) (lf 3309867)) (node (lf 14631010459) (lf 112713432342661) (lf 16846266603) (lf 3441021)) (node (lf 11745419427) (lf 101553310987325458780586000) (lf 13577312605488510992432) (lf 126455112319016)) (node (lf 8781505959783715651750) (lf 121510733455517) (lf 140754468946156) (lf 123158724870216))) (node (node (lf 86321394720901) (lf 8389042205) (lf 1908841) (lf 3195205)) (node (lf 15100813469) (lf 44535120437257) (lf 68726792429645) (lf 16643981319)) (node (lf 8560118009301034123428) (lf 14698586323) (lf 974899) (lf 136350985551916)) (node (lf 97318390276241) (lf 9298167940976408625308) (lf 1153061708313116862) (lf 16912449615))) (node (node (lf 3288473609) (lf 140200551866543) (lf 66528037642313) (lf 3375461)) (node (lf 55528357437477) (lf 1794243) (lf 130307497500845) (lf 15435874328)) (node (lf 1053944579064422562) (lf 8120868937) (lf 206716307161192) (lf 13087752250)) (node (lf 12148170915) (lf 1153045214564942032) (lf 17249050849) (lf 139653010145376)))) (node (node (node (lf 4630814725) (lf 1515689) (lf 13134568226422340206660) (lf 3162383)) (node (lf 99516339626117) (lf 1630403) (lf 136905372803273) (lf 3252619)) (node (lf 125906229436549) (lf 647239) (lf 140203907735727) (lf 138548935098396)) (node (lf 4228243495) (lf 68725987057755) (lf 17114816699) (lf 15302418532))) (node (node (lf 22541666164741) (lf 1126004372998078618) (lf 108203214782563847118569510) (lf 3375413)) (node (lf 88521223397517) (lf 125908377247941) (lf 16040943787) (lf 3383707)) (node (lf 1035923583082487970) (lf 132506252353741) (lf 132507192107241) (lf 139649252048936)) (node (lf 62125695688745) (lf 123709890928797) (lf 2089087) (lf 136352864600136))) (node (node (lf 112711552868493) (lf 1564735) (lf 57731273498665) (lf 3227975)) (node (lf 2617548835) (lf 936859236700815496) (lf 132507057873069) (lf 11274616856)) (node (lf 1400875) (lf 6241820741) (lf 13651140118577370775602) (lf 13087703092)) (node (lf 132503030833297) (lf 12913153249393756454942) (lf 141304359002337) (lf 123159530176596))) (node (node (lf 10805715085) (lf 17248542881) (lf 132506789404901) (lf 3539301)) (node (lf 55528894275589) (lf 1679437) (lf 8855504637150434525356) (lf 17046683672)) (node (lf 7315234853) (lf 6510157849) (lf 16712007864) (lf 116560715481146)) (node (lf 1482805) (lf 1153045214564843680) (lf 17248952545) (lf 138553766936676)))) (node (node (node (lf 10000375941) (lf 16711622837) (lf 128108474425541) (lf 3326223)) (node (lf 98966516703364) (lf 55530505183301) (lf 9150666052579048063176) (lf 3449251)) (node (lf 1368103) (lf 1695943) (lf 9372026984762366017742) (lf 102265856147496)) (node (lf 12819243183) (lf 68725987057693) (lf 2072701) (lf 16643981379))) (node (node (lf 92918464454789) (lf 3959857197) (lf 131407143526599) (lf 3359035)) (node (lf 121506840682645) (lf 7822338331541218279556) (lf 62129722712165) (lf 3539327)) (node (lf 89464347790445215167578120) (lf 123709085524113) (lf 132507057856689) (lf 109962706092076)) (node (lf 11215841098488869093392) (lf 139103053717709) (lf 14093884496544365527102) (lf 14228774996))) (node (node (lf 918828892453707908) (lf 1564859) (lf 66527500755017) (lf 3260747)) (node (lf 15235063971) (lf 1044949476249731208) (lf 139104396091621) (lf 548888)) (node (lf 102816082665643) (lf 990909030104334484) (lf 1859795) (lf 116560312827956)) (node (lf 16174686353) (lf 17114587355) (lf 141304358904033) (lf 136353669906516))) (node (node (lf 14026940553) (lf 104465954111648) (lf 136905372803303) (lf 3539303)) (node (lf 99517413499043) (lf 7315628109) (lf 1957999) (lf 102265050841116)) (node (lf 95119232770189) (lf 6376104027) (lf 8523849851) (lf 131953878499386)) (node (lf 101716973625493) (lf 7181475939) (lf 3227907) (lf 138553901154406))))) (node (node (node (node (node (lf 1597573) (lf 138555109113976) (lf 1597573) (lf 1597573)) (lf 101167217803412) (lf 15772459235) (lf 3350935)) (node (lf 1220629) (lf 140749837828256) (lf 128108608430249) (lf 3375473)) (node (lf 125905692598437) (lf 15906480325) (lf 62129856897071) (lf 13892812828)) (node (lf 1062946280693907620) (lf 14967070931) (lf 8523833403) (lf 13423370312))) (node (node (lf 13221798021) (lf 94905178124557991190806554) (lf 1044961022799544484) (lf 3424553)) (node (lf 32437673615379) (lf 97926090784102505085681668) (lf 109412288176133265261609002) (lf 3375485)) (node (lf 127004935774371) (lf 62128917192777) (lf 1974385) (lf 116559507521576)) (node (lf 12819226791) (lf 139103322218715) (lf 139105067180253) (lf 17047249022))) (node (node (lf 109960827576452) (lf 8389091357) (lf 1044962122311188646) (lf 3350935)) (node (lf 990879889489035404) (lf 15503794375) (lf 62129722662957) (lf 647175)) (node (lf 97318121824393) (lf 8855446076609906966672) (lf 9445818463007429755056) (lf 125355869110316)) (node (lf 132503030849705) (lf 8265136760400524181660) (lf 1153061709118554334) (lf 16107823216))) (node (node (lf 1433745) (lf 17114325167) (lf 66527500738633) (lf 3277149)) (node (lf 55528088969251) (lf 1679555) (lf 132507057627309) (lf 14227767320)) (node (lf 129205167055019) (lf 6510256201) (lf 8121147495) (lf 136351522422836)) (node (lf 3959840787) (lf 6510321745) (lf 17249050873) (lf 131956428636256)))) (node (node (node (lf 2483101701) (lf 1515701) (lf 15772442787) (lf 3227913)) (node (lf 29138736029701) (lf 680003) (lf 136904835899593) (lf 3482023)) (node (lf 99517413499013) (lf 15906480269) (lf 140203907735787) (lf 126454307012636)) (node (lf 3288719399) (lf 16846119067) (lf 16980598971) (lf 14228676692))) (node (node (lf 581639) (lf 138001260044443) (lf 108203214782563847118798918) (lf 3326251)) (node (lf 14631256219) (lf 125908377215173) (lf 15906726059) (lf 3473789)) (node (lf 127005338427555) (lf 123709085556937) (lf 111225344864161882050265136) (lf 131952670539816)) (node (lf 1450033) (lf 139103053766813) (lf 140754468946140) (lf 125357748158536))) (node (node (lf 95117487743109) (lf 8388976669) (lf 62129454243941) (lf 3227973)) (node (lf 15100813457) (lf 4899512329) (lf 68726792429613) (lf 16912449543)) (node (lf 8560118005452542083208) (lf 1794259) (lf 1007715) (lf 138550008840236)) (node (lf 132503030833321) (lf 1826911) (lf 1148555359906676926) (lf 16913129596))) (node (node (lf 5435957257) (lf 17114325167) (lf 66528037642281) (lf 3391845)) (node (lf 55528894308389) (lf 1925315) (lf 139104127393965) (lf 16107044888)) (node (lf 1417261) (lf 5704851481) (lf 17181909224) (lf 109963645616186)) (node (lf 1532083) (lf 1013431976714698912) (lf 141303956250849) (lf 126459138850916)))) (node (node (node (lf 10000343173) (lf 2039993) (lf 13134568226422340206628) (lf 3211535)) (node (lf 117108525670533) (lf 1728707) (lf 136905372803241) (lf 3375481)) (node (lf 6641602578041397330052) (lf 778319) (lf 140203773485287) (lf 139648446742556)) (node (lf 7449468967) (lf 68725718605909) (lf 16846250171) (lf 15436636262))) (node (node (lf 22541666230281) (lf 1126004372998013082) (lf 128108608643239) (lf 3391797)) (node (lf 121506840682651) (lf 117111747289221) (lf 15772442795) (lf 3408255)) (node (lf 1384489) (lf 123709085556881) (lf 141303419363565) (lf 98967589650476)) (node (lf 62125695672361) (lf 139103322218701) (lf 14093884496544902529118) (lf 138551887888456))) (node (node (lf 95118293049477) (lf 69823216705583) (lf 66528037642343) (lf 3342663)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 139104127639781) (lf 11543085080)) (node (lf 10994520702001000833058) (lf 120960574963908) (lf 2056419) (lf 109963242962996)) (node (lf 11879653521) (lf 15101321435) (lf 17249067261) (lf 125358553464916))) (node (node (lf 11879456909) (lf 17248493745) (lf 136904835916005) (lf 3359079)) (node (lf 95119098552483) (lf 5436448837) (lf 9298240007368015970476) (lf 92369446043676)) (node (lf 90673421184014633310388236) (lf 8120967193) (lf 140754200363192) (lf 123157785346106)) (node (lf 1387137825643986964) (lf 1153045214430625952) (lf 9482770506747171700960) (lf 139653278580836)))) (node (node (node (lf 11074117765) (lf 136901614280873) (lf 130307766132901) (lf 3211559)) (node (lf 116558702747780) (lf 55531042054213) (lf 9150666052579048063144) (lf 3473785)) (node (lf 56627600613411) (lf 1827023) (lf 8855513644349823500462) (lf 13087604776)) (node (lf 16040468655) (lf 68725718556749) (lf 8389501021) (lf 16644595832))) (node (node (lf 110510650499205) (lf 3959857181) (lf 131407143526567) (lf 3522875)) (node (lf 720662262378037388) (lf 8412634141899923931268) (lf 68727060930667) (lf 196615)) (node (lf 10920940888539839889416) (lf 132505178546321) (lf 9445818464107210014896) (lf 11543371820)) (node (lf 97318524526761) (lf 121510330736797) (lf 14093884494345342271550) (lf 15034081376))) (node (node (lf 647185) (lf 12819325103) (lf 66527500754985) (lf 3342667)) (node (lf 11476983971) (lf 647245) (lf 132507057823949) (lf 1597464)) (node (lf 102815948431523) (lf 120960574849172) (lf 1859763) (lf 123157382692916)) (node (lf 8855234388183685070992) (lf 1144037465621479630) (lf 17249067249) (lf 138552693194836))) (node (node (lf 11879587985) (lf 140750240546992) (lf 132506789404873) (lf 3391851)) (node (lf 125905692565667) (lf 14027432133) (lf 62129856929895) (lf 10469531676)) (node (lf 130303739125925) (lf 14967087323) (lf 8389615707) (lf 136351925076026)) (node (lf 101167217918116) (lf 6778806307) (lf 3252619) (lf 139653412798566))))) (node (node (node (node (node (lf 1597603) (lf 139654620758136) (lf 1597603) (lf 1597603)) (lf 1515687) (lf 15369789603) (lf 3416479)) (node (lf 29138736029715) (lf 1597507) (lf 136905372803301) (lf 3408241)) (node (lf 99517145063557) (lf 13758931085) (lf 69826572574767) (lf 116558702215196)) (node (lf 1062946280693907596) (lf 16846151899) (lf 17114833147) (lf 647235))) (node (node (lf 7231862348606289805445) (lf 105015911211163) (lf 1062975421309026468) (lf 3522857)) (node (lf 120409073885339) (lf 117111747322053) (lf 16040960235) (lf 3391869)) (node (lf 11745435815) (lf 62127843385361) (lf 62129856946225) (lf 123156577386536)) (node (lf 16040452263) (lf 123709890977949) (lf 141304224653533) (lf 13422420040))) (node (node (lf 109962438189188) (lf 3557138461) (lf 1071984270166769830) (lf 3547567)) (node (lf 6375858207) (lf 1035941177416278210) (lf 68727060930637) (lf 14227767303)) (node (lf 128105521160357) (lf 12470404363979179180050) (lf 1007735) (lf 126455380754476)) (node (lf 16174686383) (lf 9298167940976811344028) (lf 1153061709118554302) (lf 16643981391))) (node (node (lf 13825851536) (lf 12819325103) (lf 66527500738601) (lf 3211615)) (node (lf 29140078370853) (lf 1794253) (lf 139104127590605) (lf 15033171992)) (node (lf 129205167022243) (lf 8120967253) (lf 8523800679) (lf 138550545711156)) (node (lf 1482931) (lf 123710025212113) (lf 141304224686305) (lf 136354475212896)))) (node (node (node (lf 4630585349) (lf 12416622761) (lf 8634112179769926238370) (lf 3326217)) (node (lf 46732801155093) (lf 811075) (lf 136904835899561) (lf 3539313)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 140203907735783) (lf 131951865233436)) (node (lf 4228259887) (lf 9224371956933029675162) (lf 17114816747) (lf 15033983072))) (node (node (lf 1122313) (lf 855786745484361882) (lf 108203214782563847118798886) (lf 3522861)) (node (lf 1286173) (lf 117111478853765) (lf 16040943843) (lf 3539325)) (node (lf 15503515811) (lf 132505178579145) (lf 13577312605488242360368) (lf 136350717116456)) (node (lf 26941189365801) (lf 123709890928845) (lf 139105000063196) (lf 126457259802696))) (node (node (lf 95118293082253) (lf 1423169371576303644) (lf 66527500755045) (lf 3293509)) (node (lf 123156108116112) (lf 114912455614661) (lf 132507057873125) (lf 17046683655)) (node (lf 8560118009301034123400) (lf 1744981) (lf 1007667) (lf 139649520484396)) (node (lf 11879686289) (lf 69825498701915) (lf 141304359002361) (lf 17046683727))) (node (node (lf 5436219409) (lf 17248542905) (lf 62129453998121) (lf 3424613)) (node (lf 55528088969221) (lf 1925339) (lf 9298240007368016167116) (lf 16643981336)) (node (lf 3288703013) (lf 8120868889) (lf 140754200363192) (lf 12482895930)) (node (lf 1466531) (lf 1153045214564941984) (lf 17249018097) (lf 131956697071716)))) (node (node (node (lf 11074084997) (lf 16711622825) (lf 13134550210374361710628) (lf 3244303)) (node (lf 117110136348821) (lf 1859779) (lf 132506789159081) (lf 3408249)) (node (lf 8412490009117514285188) (lf 909391) (lf 131407411994799) (lf 94569274638376)) (node (lf 7449600047) (lf 68725987057749) (lf 16846119099) (lf 16107044931))) (node (node (lf 40134926082057) (lf 1126002723126591642) (lf 131407277777063) (lf 3473717)) (node (lf 86322065875085) (lf 125907840311429) (lf 9224444023324234498218) (lf 3441023)) (node (lf 26940786663461) (lf 132505178579089) (lf 132507192107217) (lf 102266124582956)) (node (lf 62125695672337) (lf 123709890863261) (lf 14093884496544902529086) (lf 139651399532616))) (node (node (lf 112711552835717) (lf 69823216705567) (lf 62129454243913) (lf 3195211)) (node (lf 11476967587) (lf 1044945627757707400) (lf 130307900350637) (lf 12080021528)) (node (lf 10994736874783114616866) (lf 120960574963860) (lf 2056403) (lf 12080242740)) (node (lf 16174686377) (lf 140202833862875) (lf 141304358969569) (lf 126458065109076))) (node (node (lf 10805715081) (lf 17248493729) (lf 128108608659657) (lf 3408231)) (node (lf 99517145063587) (lf 7315529805) (lf 9298226494919463764140) (lf 94568469331996)) (node (lf 97318390292645) (lf 8120770585) (lf 140754200363192) (lf 125356808634426)) (node (lf 101716973740181) (lf 1859683) (lf 3162371) (lf 131956831289446)))) (node (node (node (lf 13221601413) (lf 16711622825) (lf 130307497435301) (lf 3309863)) (node (lf 116560313417877) (lf 55530236715013) (lf 9150634525732254580904) (lf 3539321)) (node (lf 56628003282983) (lf 1958095) (lf 9372026984762365821102) (lf 109962437656616)) (node (lf 11745452199) (lf 68725718556701) (lf 1711436586065690716) (lf 16912449603))) (node (node (lf 110512261111941) (lf 8389091381) (lf 131407143297191) (lf 3277117)) (node (lf 990879889489084564) (lf 8412670172895966150788) (lf 59930565189677) (lf 10469212167)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 8892402629997261095088) (lf 13892943916)) (node (lf 11879702701) (lf 139103053717661) (lf 141304358985951) (lf 15301640271))) (node (node (lf 647199) (lf 17114325179) (lf 66528037642341) (lf 3244369)) (node (lf 15235113123) (lf 745551) (lf 132507057823917) (lf 13422362648)) (node (lf 129204227498147) (lf 1728711) (lf 1728691) (lf 125356405981236)) (node (lf 3959857203) (lf 1843297) (lf 17249067233) (lf 139652204838996))) (node (node (lf 14027071633) (lf 140750240546976) (lf 132506789404841) (lf 3441003)) (node (lf 125906229436579) (lf 14832771277) (lf 69826572574827) (lf 13087506460)) (node (lf 130303739125901) (lf 14832853203) (lf 8389615675) (lf 138550948364346)) (node (lf 101167217918100) (lf 7181492323) (lf 3285391) (lf 136355548954736))))))
set_option maxRecDepth 524288 in
private def p2446697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67648885590b0e0674399881184321e94408480d8bca15ba0cec9110ab206742d1c20d03f90676488820d1222161c49e87f50b4606743d2855903fe008440685e9100606d43a788a7001120362c38911127a1fd42d1819d0ab207fc1a787a50fa222cc2c486070fa21e944068925116213b440181b50e9d181e010809c8b47161c2258467100e12762f2821b0add06762c3893d0fea038c48885590b1a1e943e888b30c0e04e410681ff033a168c010811b069e162c10580ad04c209cc489809c833b161c3d287d11166244433680e3127a1fd43038141005e24c43db855903fe00840ce849d060a0b6a24ec5870f4a1f441a78589093919b618082ff0b6106762c380e3125a24f43fa8607027224442ac81ff0042161c08d893d026a24c43db834f0f4a1f444598589033a138424ec925013906762c485870aaa127416284490a3e06740d4827c8c0f161c49887b71222188c303866d103e1d3c48c88070bca086c2b78493123a131440149198b0e245240fc5870f4a1f4445984ed125a201c48d85870fa21e9440f8918927b24442c389310f6e1e943e888b30aaa139c1548843084d189634d862492771564084893292730c1c213486d8aaa21b421049378bc61faa49ac55903fd24c62c3893106d6201a32cc65905c524ce10781fc9263161c49885e306ca1faa498c863122124be1fc8412925b2444495c5e510c524762258481123a1052494c29d08c21062493c0ad018524761fc87fc9223161c2c4858d0f021e943e888b30ed224744888806924b20342d849118bca2442491c48d0ad924862f285b0923b161c48e8768923f07240c5491d8b0e1e943e8858d0f0222cc2c489110b0e246e2f5891986ce1faa48bc5650ff924561b786f29227019c028c051018124463e887a5047a08ec38a874f101a13b42d848ed8b0e1e943e888b30b12155c476490f8246082a332c2b3084d03a607481408cb719942ffc2e30bfe196a486c0590315242e2ab88e69213067c06e816a920f0dbc3ef4905856210920cdc19b00f2019a481c16103110aee470810b029a108c212830500320aea40fc5b10b56162440f490188060b1423b844491ff08c41178597015523f645885ab060622ca243c4870bde15ba474c3a911d123ee0f6825b04651a061c180aa8c8707a40fe46198c321a0432148f98216053247bc07d00cd23d608880fd001123ce159835491d30d2c1ad48e388060ab423b842491c3042c15c842487cf0f9c416c8e90e010f9e47088db0e12112c38286ff105a0b141f3870f06720b4447888e305e2142c204844091c70a9c47148f187aa0d341b143e7858a112c22f870b11c60d2434882ad06aa0f9c168482d8e1a1c2422a870f089e1c2c22587050dfe20b447141c5838a019a416c349055a0d5441688ef899e101421048ed9042239a475c50f1129238647088db0e11227e2c3889e91c323842b548e986ee1b42473c2a706a923960ed81c700cd238e368836f0e0d238646f87150aca1c341ec86d106ee0dbc3808707058a1a4246fc5630ad5237603e819d00cd236e1ba86d091b30fe420a48d7865214c2458c5b10b5a134427088b08b7b0e241ee45bb8b7a151c2dd48d58eca03b43f848d383922302468c067118f056c46348cf82b6019a466c2ad0841232e2818528919315542d7485b8baa216a32bc65705c5231e1338230918b0f642e448c3858a1d82460c0f5029122fe0ae8236917b0efc45dc34906ad22e62c68593101122de12e8066916b0cb41fa48b38b1222c62c582f0915f09940334867829e03540a8467590ce19d2456c1f1001122ae2018420915303ec10148a781f607f2452c305060616a2451c565058a1baa450c5870b51227e28785c6913b1a34356489b855a109244cc3f9089e105a44bc5d50b0e225613185c6904b07d441284169127066c03348918386049c0a746358c6a19b2447c1c300cd2236298841911171a1c444c6a90cd9221e07b81fc910b07ac0fe488386960d5a440c5ab0b621624410487f858a111243ec1c903ae1d2243dc4e90b5521e6227856a8f1b1e34004487788aa15aa43ac55b06a919be34d866e8ed71dac00446298d0218a2439c1d70a8521c610e8577891e15da437c1e703f921b618185b090d7101c2124869881a1582433c6b30d09219603182e30c2a1a8c32b4863842215c2430c29906b1217e243856c90bb0efc2d6485b8b0e16aa42cc3b106ad215e23a856e90ab1a9c34348538a5616d4428c6b10d0919e634d8678909f0ae41ad484d8f0a210a425c66b0d631acc3584811902207f2424c58d0ac1211e34d8698908b140c295484381fe044c00448418692158241fc3bf0b5d20f61a585608c730edc1d382f08c13182431c469186920d8a2a9c6910aa520ee04b82029073013c0c5461b8caa181603186050c3520de0278066906b03240334833819a019a418c4df021e108a417c18b030e035c0b5482d87460ebc17846a78d521a9a415c21904f920a633585fd8d6619d22fdc0010bfa17ea413c415104b18dc411c68d0ce120861d483bb05e1207e1d283b505e1207600082e30bf61a4c32c481b876216a240cc6a70c6b1aa434b46318d5218d2309c6130d4218c240bc10103f9205611381869027032c140481181ee041c004480f88fe04a40a742ed85da0022406c3ad07820bc2405c2ad06a9) (q (ReplayFast.packedGroup 6 0x284e2d685b10b12162c2768a11800e1a8a507c2c505a528362d685b10b12162c2768a0b800e1daa504c0070cfd281e2d685b10b12162c2768a05800e1e32501c0070d2528060da853093ff14c4312868893fb11ec2b649fb843607fa4fcc515088127de3f084670e4d27d6027818293e7155c1ab49f185720094277818a93df05744e2800693db073c19d808293d71bcc1ba87ea93d31b741ba86a293cf165c1c749e58de6278e1bb87b693c3278437383770f5527861ba83710dbd277e202856093bb07c4175498f814e165c47d490383c2078c2fd47a58f4226d40c3830706b51e86184830506b51e7615c84270f33156c1ac479583da1e4e134859304611e3e0f882368f13155c1ac47858abe0d6a3a9c6f501da1c2a39cc29106b51c760c3818309a6137c003800502311bfe2ee898e8a6b162c48142f1835214d2163c31b058d0b0e189828b0585001e00382f0800b001417840098f32002236ec78f00111aa63d080088d471b7400446938f3a0022346c75300111a2e3ca80088cff1bfc004467d8f260022334c7a50011198e38e80088caf1ce400446538f0a0022322c78900110bae175800885270a4c0044287850e002214ac29500110b96172800885230a440044297852e00222e0c6450b8118b6322862c8c43191431046118c8a1842307c6450c1d000633480008c9f19a4327428d8d260a32325c6930ca5191e35186568bf31a8c2fc462f8d46192a313c6470c4d185e323862e8c031aa430046038d1a1a2a252c67f0949180633e84a4851b198c14640638c2e018a000c6010001170630180008a6b170425385350a3d2586201856092bb25744b0499d83da23fa15dc005057523460f688d091fb0a4447e491d875e24724a0c56510ed21e62b2887892070d2c4a048c789b2240a454c44f11b122460f688c68a1307ac454434784262242090c02b02410a36146834687a70c5c28442a5862a0f4a01cc289054900a60148038858700b4161432b86220caa46ec26913390c7e18f88dc914f0c7447b434383d6229a18cc31906850d1618c834486830c641a0451d863e14721eec31d07b90af614882bc8a370c7c28d451f863e147a290c31f0a41103e14b840e8a470c7c29142c785260b1a4a9c1a312a522062c388808b7b0c742de49db84c6177414149d98a06275e1fc842e93ab0f641f749b384b609ea117c22f136526b61628440845f26b4117499d8b261732117c22f06de267230cc5b70a5606cc2da852b018e06e412cc61904b1274e06089d1871202b2117c639069e07cc12d822f06de1b722fcc5f9000100ee01d8148939f119c23687ee938f14a429884ff03722192359c15f030918f6323863c8c771acc31d489380fa224a467c40701c122b61ec83f0845f07b44d388ad139e01640bd82f1014e08ba456c9c7115a233a4e7c0c5139b008405049cb8aa207d2456c0591159233e46780c50182060c05384ad01420bc400a89c98602020a4e3c1850316057402a80088aa71acc2a9497582ba08c2456c05502fe22b411a8231014e25d2467c8cf030527162ca82309387057c07049c18d621a524dfc227030518e61248639137126f612586f693770f341b149b986de1b5231cc639136526de1c0837d0b9126d6184830b030d26ce1b7824b0da126c62ac820a8c7318e44c149ab8b26171a31cc9ab135a08fc31c49af88da237a4d6c36f0dc518e61b786d90dba269c31c49ab847e096c4d4c36f0db1269e0f689a58b2a058411849a38a1a171a40cc57b11be20642cf49a18da603b4374499f847e1dd24cec23f0db1266e17f83090a81266611f877a932f08fc3c04995837a072c033499383a60704033499189be10a24c7c8e512f92636125898b847e1bea4c4c0ab0465186630c8062930f173428c8066846b08d42ac822e930b12e42cf498386ce0dbc373498181da1d124bfc309078525c61c08383046525864b08970857f0a4415f497d84be0a024bdc47d0a1e150a4bcc50d09a615024bbc2c506c525d62ca82f092e7049c10549718a86151418484a705e125be1b586de92db0dfc1be836292d7240437449178ac6245a4b4c30305fe0b424b3c26100cd259612d871a92c703c4073872892c30a4414982d092bf0754447495d863e0c642a1495b83aa019a4acc4cd09921fba4abc3250a612556236856a8797122421043c787960b9c1e348f9807e23e24a9c4b302d1254607a815d03051a860ae80e08d3701040a745f78d4217dc000464d8d26193234cc6990d361a22306c6930c19253e10e8204929b072413e494b86920d6a32ec21904090b8e32e82e292930d241ac4947843a15ca4a2c0ed08c605024a1c4b90b5d25061d4838e927f0d642af8202927b096c105492f853a24ba47ac5f10ae123b613d8613839e06fc03341bb8376184c031489d8b3e19c644e86709103208444085e5100d22063798587033a22043ef48b38aae0d52421c8210b42161c3e887a5033a1f7c459858d0f021554159842710861da447a823b0e9d22061bb88ed0f6d185630a80629043161c3e885890f4a06743ef88211166155c440830506a922062c3819d0fbe1e943e8888092670dd4379493187f210b2496c09703fd249605680c0923b155c1fa82fd06a9246e240856c923301640c44913893215ca486c4ed1219244610788b18252082a40fc1011265) (ReplayFast.packedGroup 6 0x1b8c2b5836b1306158c2b286df0de61bac45183d906c60fb42ab833b115e261a111c0510446196e1b78601847e1d6a111c22306de1f642f98a128743259c13d422380a20dbc121822315da1f521bdc3770f51088e1218741048a1ee43c5857f09820dd43e985df0fbe158c46f88190d2a1a5c3588889044618042dc837b07420be456084188c031eec129820d11d90e8632d83a084470fec27f8601044616da577c70901261b72263c39d098e167a576c20d03ce2bae0fe8113021e2ba607f865695cf140c0904ae586220c5c29440e587fa0392571c40308ee108a432c7bf0f221b2443241af81fe198a028c1af15be0142570c26311892b7e392836f0da503a610688e5050900ce01980e895bb08341024adb880e109a56cc03301de05020d7c051035e2b5e3788ad586de1f72069c14101a604fa569c121027d1406280852a94ef046c503c1e7041a098c10547cd8f9a001c00286a8835f01440d787730dca29dc503846708e2117423687d50f521f5c3ec87c109b6100c2c4858b14962812503c5b1140e1f6427084d1140a2ad62c585ac940f1b9455e85850ac616c425c87b90f761b1c2d68a070b12162c3a08a05036a0bcc33684e70faa03ac1ba88df0fa61a5434f869707e21ac43138889079a23240a08a2b083216e401980350072095c55a4ad1908e237a55ec8210b592aee08980ff0f192ad6326806294ef17ac5094a058f762812509c3750fa506be0288abd156a06bc233847108ba11b456886e90dbe1bac37685551422138452541af8db206742d885630dc615ac34a869f0d3a1ac431386030b5a284c36a823b0dae284417984e109ce1bb437481b501d629dc0d74a118b1616243718005142106be3718a130daa06bc2d685890ab216c425c85850dc21af436d8525036a13cc2988141157619b403685b9079a28b41f886e695a3119c23686e90dda1f0626d85a884ab2b343e041af8b0a09540d785b7032a04e2567c4e309da1f12566c4db09ce1f163e28007000a00223e0c7ef0f82138400380050cf92a9e2718aa695971d2426d874495931c3c26d870a958f16242c58758958b1cd427684d90eb12b0e29584fb1129039607284149583038c2d1c1e70b452af655e8050957f02bc04e4abd8bd6260a508c6e30b12162c5084abb84a6083410581fd0236038c09c4a358a6228d419486149573094c0f3820d155607f455b80d50415003609c800d027d2ade04986a2956b0dbc0284ab3821a1b72558c03702792abe2c580ac955b01543344aab83ce08340ff4aa98baa17ac3f54aa789d21fba552c295052e1582320c0010c812a8e2ea87ce954318740904a9f8bd617a43f24a9d8042002254dc0af1533079c10681ff0c0e07f254bc25314612a562ea85e910052a4e27485ae951f0c5c18a85b494e316141e88a70946b14c42958323146923262c282550a0e16da29dc8c9084d014602887310a761cba391c723151d2a26049810d040914ee38d8a890a761c62548c4c30cb12a3e00280070cc52a262f282150e4608ec14286130e2d01460288a8910092a2e2f7857095132a2c3ee8a8910c52a363a6810d01f61aa2544ca890de12a2e3bf8767151608543e6823b14b21d32545c5f1150e1fa2544c5f106d21fa2543c7dd150b0da43784a7f88de255a028ca570efa014453f4a838a06159c2da4a81942a1d2a53fca7f0eca28545374a7f8bd629d43f34a7d847a1c4253dc0a1018929e625d83fb082929de27f84bb0a5529d63ed8a7386d21bba538c2570b7129be11d874a87970aa41e542f18f9216c42d684d109c2162c501405185e216b42c487c90b16280c0f3820d03fe07f4010805094db0f6c2e242f183ce1df43e4820d0baa17a40ff81fd100e1ffc010858505e216242c58a0300a3014404e4a4b855211dc2104051841a079c3e48a1f01aa082c4b380ad00a10bc60f381fd03fe0bc42d7485388b2140c42942f18042027425c80e303ce287c06d80ff01aa15843f8820b08c6094c178835f08921fe451883f914961ad2535c41502720fdc08d844294d30da43f34a6790a214aa532c58909aa16ba531c11301fe1a4a530c23b0e8128160028a048a77179429d4a5f94660dcc3d44a5d84761cea52dc21514b3184c1424a21842a15ba504c005141126060738980924b0fe422984148a7708442b78a210b62249429d828494af179452ac2150ae12496108856f03ce16c42d6886f03fe16242c5841d004213cc18689250139294e43187509447139c26a87598eb2288a528c0eb0829293e253851c949b0da43f24a4b91121052524c88b0a55291e1ee8362948b16145184a43891a15ca520c207088928fe1b487aa947b08442b9486f842221ba51dc10f03f928e62208445034e147a446c1b5098a0c94446419d833a16b251bc3650dbd28d627f8646946712042b94a318ace140c2db4a0b800a282a517c4e30b61280e0028a02942b1f2450c8a14945b0f3c1e88864945700dc237814094531eec503ca19140d289e39f874909c2285e0028a16944b1d642d885ad09a213842c58a23800e00143464a218b6216b42ac821b050a06040fe4a1f81261a4a506c771141924a62628928941b28645064a139432284a50ec3430db9286e19188648c5700043158156943316b42d885890b1613b40024a17800e195a50ac5ad0b6216242c584ed1405))) (q (ReplayFast.packedGroup 6 0xa7c40e4b8d905210b25c5c28504fa099441a4b89803205225c3c0990d452e16134827c96072c0c2944b839706157c1004b8381ee041c14a4b81841217325bfc35906ae0c0c15e4b7d81ee041c004426d824e09b4105414f8296005c0a74b7b83de243a5bcc04f01812dde5b9876716eb08ec3a64b73847e090c39a4b518416053c020896692b707b412d820b024e256c5b54b318ace140c260844d166214ac1298685041617f408d8b5096e313041cb852b10ab21542cf434586020d12598c57b09822cc25b7c0f7020e1a8a2bac4990ae9221e0f58886929f024c083894e96db0c1415f4b6b906a09ea5b4c5ef0bca20025b3c5ef0fed2d9616282d696c717943ee4b618bca1fa25afc25b04f92d7613285130b8d2d6e2608b5987f2113420a4b53898215ec5a945ed8ace17b25abc5ef0fc92d562f787d896a7167c2b385030d4a17f45a8c3f9089a10ba0a8c04102a12d3e1eb85910b910f861f083e510a10f8e35686030d4a1ac4226850311960f8c2da4b4d88720b1a5a5c019057d2d260f782928c5b18b4373836d0fa52d1e0a5807902992d1605582368123024404586e49413100c08580f905261112382c70514112d0e241857296831f2426a84e714052cfe3e484e109a2280a4bdc48512f52cf62c685970f9906960d081a501c12be6274885a92730c3449c488581fe221249fc0050135227e157893e810f03b40f1808703e91926281842e84471b640ab877d04460dd43ba42238db2092c3bf85eb02ae1df4324822280db227c472806c93970d541ab8299010a272c20b4649848e2be439b45f78bee192401c41918a3209942e3418d832206342174b3b81da106259cc50b081226b259bc50b0812110a4bdc2c5088d01b64bd833d115d01ae035806d0a612cd6131831f84fe0c7c13e4b338aca11742b54b31889a2cba2bac21f0be215d2529c21b14a5299e53385b69573130455c4b2f9462140c5334b2d8d6228c2595c48f0ae52ca62bd859f10aa232a593c4750ae5294e2ec857082af055c5938a5291b3130407688d8964f055c52b877f0ee226341248737042a296c58bc0c912ce2c5a592c54d0b3d2c8e23180ed02712c8614c835a963f0064012814c963b0c9422b88ca82d7040c02a818b030612b40b54b1996321cda4ecc3491015055e0ab86d8909711342b38503126117b622689d882af085452b877f0bda1dec2ec85f10f021dd42bd83730eda290c2b987770896126424084c10e361de40ab83f90ace140c1f0884a8bdb17b43ba83730eda2c6e249857290972c6c42585b49637105407180ed0b461d4258cc0fd02221daa58bc61304f92a4625d8a90962b0d241aa4b1388121582588c3a906ad160e2c185b4961f0dcc36c4a1b8652286a492c0ed12492c36241856e961712642b64b09864a11bc2974b07898a14aa582c58b075216b2506ca0d0e6d2c0e33a842c9603087c447caff12ce223c13e4aff819207541424afd8b1216aa57dc5e314a92be657c8a0d09b22ada57cc5ab0b62162455b4af780460a5a55bc77107522ada47ec4db0b5623f42aa842095eb079c4fd4af381fa04441764af18ee213542738a0a95d3100c2224ae78abe0d5a571c5890ac12ade1dd8a0a928f12644a34975843a2ada0b4c19f02d103ce07981f483b307c44ba416981ba05a20e2c1d903892ae65248412956f040432149ed90de1d9a30dc42f085a047c30d82c293530d541ab862f80460af22bfc789060627ca25fc4bf0afd182e0f78290859b0b34007837506ce00a401c862f0c1526461568799084921462da88510a51055e2bd844b091a12043bb877909820fe42cf86a50d561ab42fe866f0c06055c20a498783a20a024b5c1d1050923d62668a50915b043c4c848a3842a23d2418c11315d1199e47a87e28cb723d43a146598bbe22b20abc5030ace14ac09b842e814b1d542408760801b055c028800d0c020dbc052400d80a20034236845d08ce112c32c87d50fae1f64201883104861d0232cc051001a11b422e846708960dbc37486eb0dda100c41882430da9192e1218aec8c5b0b143d545c1839e20e22bfc3fb14a1140602789ec801b055c028800d014a003432d8050898f0084176400d80a2003428086e30486131c36a4501801a01441b787bb04861d04263c20d14b112f6049878c832b06540c88138874306cc28043278a1a163c2e242a583a208ba111c36f0ee5079632c864b05850036006815793521dca077c40b025e110a006c05104461b9400680a5847e1b5a006c8a3001a1bb42f98982801b1a54358857f0486091436a86d1001a12e426086e9021e0dac4c186df0bbe2b8c37986eb157228c2006c4bd048a1b4412186d50afe1a5c353859f072e1b9c2ef86f303ca1b8436d857f0d2e1a9c263859f072a0b8c34a86b10ac6232432383970dce1b5437186bd014a170400682570c2616e41b583cd0dbe0fb4106833b0741003634e86030d3e189c37086bd0db6271c30a806f00da0c9c295800d02821b7c281811b01de25ac37540a58afe1a5c35384c70b3e0e54171862d0d2a1ac42b188c902ae191c3338621072e1a74301869f0c4e18ec05289c70c2a0a94037806d0b6a2b9c09f41e581a22adc06280550d4502960f28257014a089225ec2450da21a5c35386950d6215fc25e859f072e1b9c2ef86f30ac613fc55c85b69147) (q (ReplayFast.packedGroup 6 0x6aa446c72d139e1ffa316c75f0e32119c3b241ab82ba2fa4316851b0355211629588450ffa237c3fc48459666140c4034641911a2d6228dc99309ca061a0d5c15d0f2a18b4174851b04b605745f48613030603ec06a862d136a069400181ab106a29ea316c003117e096c47c41258fda03b43b040dd834a2fa40ae8003117e184c0c180fb01ba096c47c80a1136a0312044c0dd000622fc0ae861317d2060c07d81a50112166c0928a7a868b1c943ea84670fb504964da83c281bb000c45f815d0c2604945f4818301f61c745f581a5030e2db406e81f10f260224065883501920f741a2804304ba06ac0ec88f909f6155c2bc82f30c8221143168362908b211444ec72506d21b4a422c18301c6061c25c88450d7a1ba437986e50db6118c1cb8b710b3e1a9435586b10cde29e45fa8bd70a9216d2422c36906e6283c3d4464197ee1f62068c391113902265f4815d000622fc0448be71326061a044c089000622fc0ae8be9132a246440280d10306094606a8181842a2eb2070c463111a2492068c003117e05745f48beb132a022448c88050972060412881ad0fe620044f6846302ba07c407680d10272190408d866f01c21a2420587fb0f2a211440440d181da188c4448925082a1fec1fb80d0937717f4358884b15060b044dd4bf7941e1bb41b687b097cf24645ae499582ba2fa45f3408982ba1e5404446418272105408d83f701c109464ca873081a304bc0704089834a000c45f815d17d22fac11080d1015e184c4a88187030603ec48c818301c6061c25c816d0fba1b343cf87670fe62024398846711be1a7c34b860911122fd459d8551054607d412880890c811a862608818824b04943504995932a25425fac187030612e4071841497e71fc43ff84c110092fc62b5863511512fbe2c6885c97db1bc41ba880497d703f441b81888ccb03f42758664834b0d240d2483789ae20da5f4c003117e016402780070b2a234248cc4ed09b2001a38ec18709ca1c7241bc4eb000d069600188bf03e206940968007081a1fde2ca85608f1f1e3c3fb87ed08b21fba3fbc45308c61fda3c7c7290e5a113439540b986aa02e41ac41a582ba000c45f81f117d21e3c07e8407034a2464159800709ae20dc0c44919880e03f41aa8427077a135c003478f97d2057400188bf16fe24641aa83bd01721e3c003491982ba07c400182bd060a0c0c1838919030e036c44980c1045215825f4c15d000622fc47c83bd00b20d541828be78c26061a5f2cbe508c611bc3d64be58fde11a43d84be389821062096c2a7077a0d5206ec0d501ba04b44fa806697c310845efc02505212c3610e8b0c97bb16ac18485ac97b707a40ff4bd989d2162c2d748bf814e165c4ee88be97af06e40d98a2c954317e45504bd588da19bc42384150a9225525e9c25d046922362818a48833b0ee40ce429d853a22325e8c59316ad14f62a183010a792f3e02a818a82cb09740b282309347163c4d14bcd8c4e05023c7c5950f1d2f2e26784229793056c0c149c58b2e029c119483d895a2712025c0c9009603122dec4d10b55066e142819b04fd08e60f683490d22291c2de8597107a0df411c80df13dd2f1e55282ed05d616625e2c4dd099e1f32350c1f1081603d4350457f8afe2cf25e1c36d0de12f06289853c96bb139426987cc95ef0584269850b096d279e05389e68f331e6421043e38ace0f8a446c0eb111927c615a89f083cb0a2c0f248598692216227cc5930b1e16443b844f189e20ba427c4619951e18624e3cae5138d2236237888c93e3007c4f8429b85120a6a50dc3111435214e2b38852945b0c54516487f842621fa0f2c31503c927be2ad8af692b7084c4ad488f8426223a46cc45911b117de14485f682d7000c0b5406d8ba201b247cc1f113dd0aee47c82ba9413085c2b9492f88f22822280c0cd0a011ace26b86b28077072c01d445188a224ba5abc5dd16b92ce610b8b429497100c52543cb89ba0f2a513cacb144d2b3e2f88b56959b11f459c44bd812e12f2565c4d9159d2a9e26a8acc942f2a9c5654a0b8bd228ba4fcc40913f11cfe39f8a168ee31dc45054a038f92280a59ec59516791df60ab877c8d6703f43594bb9955a03123e8c7d1000a2ee2099c0dd02652efe03d8042977b13642d54bbb87460ebc0034bb98fa2001c3344bb7842e244a5dac3490fb52ece1fc845108292ec60268025002e05dc0be823301060c3c05a80aa968f08fc5a3825b0ef92d1e124827b03921d2a0a8c1d502a12c7e274818a868f1f24094840310fe11e45a3834708861a4c504851f163e129c2144baf812a1a4a5d6c25b175500ee081803a975707b4105487f92be21fa5a8c14f029603d4349487f825212145a8887e83cb0f3c0f24b4796f603e45a3896691f3124447c4b518aba04a42428b5097531a9c2cf4ba7892210825d2c2c1058a212c3b04ba38572109c29d840507520eec0024ae988f22ba25d0c60b10792e7e26a85aa973717942b84347868e049c0e18b9b002e052a5cec4c51726222c4654b9b80ca01141a3414d968e01140a6426783da049c133820a973302543464af786aa2bdc1ab4b2d84a62cb25cbc3c10b612e56105855f06c52e4e07884c516b12c062f28b00972315cc1a4848f09060b1c3488a4705ce0df44d44b8f84fa09fc0e18834853f041c36e429b8536) (ReplayFast.packedGroup 6 0x290620184df119928e601f82ab16c928563a78249101125a607684c10829247e02c8183136a008406242b789d60ada214cc030fb90ad604a82b506b90ade08882b70851049618d89710249203e11d877c887308f43be434786d21f7a092c0051549034611f8bad0ef901162b18125008a201460c8563024a159c3fc80d10e5e04a41a38bac808b158c09285670ff203443978129008a0d1c2f58bad0efa08ec50a414d88f205321a3c1250ac60344109872e808b04942b187e706d204942b185670fb62ed43fc89690efa158c09285670ff2034439781290fb6084c2d9859b08720b241a387ff08fe17a40eb880f029e011403b8284868f158c09287db01a21cbc10985b30ace166c21c82c9176a1fe429283470fe2118411e87f10fb6166c5fb83550f92008c15e80e301e20c14183891f0e95008e1aa802306ad257e18d895e92d307b42c685610812102c451835506ae008c349492f810a022c45e871091470ea442cc3bb140518be1aa8357114a18ba333c1810ef90536201892f057605322bac40314ca28e2092c12501a2159c333872b0fae21642ba8c1490b3159c33387e3024a1ebe1b487d68ccf03443338c0b024a2ce4392836d0e3d199e068812516721c941b48726842f139c2d74125914616cc2b380d1024a0b24333872b042e2e42333c56701a216cc0928b6709060dcc39341258cce11ec09285731412302438f46678e562edc3d7412588f615cc50481250e3d11ee24184810e3d0346333885901a2158c52087ff08f6159c3fc89690f660dcc3f383b3174125a6566847d058a1a444b4837d1405199e2b1866701a21fc423d85670ff20d3c5da8a410ffe2bdc3d9846903e623543e44af7959a0b143488a4d86ae0d5401182a70c161a4c501840b070e158242cc0d10ac629043ff847b0ace16cc402843910b2304a520c31b0ac6199c06887f103e6235423d834f176a15242a384631482209c26080850116105411f82490e2219bc3be874b131e1aac12d81ab0b3e269c1c88a030d260ad41ad4a418b66158c2b3847b01a210e440286670fe2118c0f988d5069e2ed43e4885987620dcc3f34439900a0d3c5da87f90f6630041d8885906a9034623d85670872034460d8a4c904b10242ca8af68fdb0d243e4c5490a9622ec1aa808505322092092c7c9058a2902068c4390cce04d42b381f30a92151c2928c1d024a1fb43c788270982301c0688414983b11ec21c8c1b9146158c2d982150ae608e460cc23f0ef92fee06888ba96c32da452a44398872228c52fcb6114a910e62b38a5f06e62fea11cc18104b610e411c4bfb94d212045b34a6994ae1ed2333c56314d21df411f856314d21df4333847b069e20145fd823d17ed305e2c4858b14052fee2b18a690efa159c33387f9080611ec1a78bb514de13a45498a650b16280c159866506b614ec5fcc0210d2529a62b385630cce1fe4201847b069e2ed40f685610b1a16542cb8805140629a41de8ba184961c42534c2b308060d6c1258711012a1a4c33282490e95199e23d834f0ace16cc33388a3042a2c9c1a4857314860b1c3488a47070e0df41258bfb06aa1c3404a841b1741199e10a8b2717361fea23dc56714d211ec3eb821506d2199a52fca570ff511ee534847b14be228c3e94a5f94d211ec10a8a5e88f729a423d8215164d11ee047847b14d20da460b8bf91832209c60587e0904f15242a580ed08c6130441381f49833302c3f44c1794d20db445187aa96cf08542b9447b94d2159c23d8a4d96ce295223dca6908f61f641b687b11816293223dc47b14d128fe1b68a3e982b0db43d74bf98bca246a534c5630fb62fe45344c138bd20bc2608c5491821303e231841497f3158c60788050bd62fe450aca150e952fe6047854b01ce07d42b18c0f100a17ac2b387f90c6e208c609836d0fe21fe43d98bf9058a11dc09788f10d262d0415888aa982704d42a4836d0f6630343ff8c11898a118c5284a15942a0ed41d28a030b122ef2607c563047e092c124877d0e221d2c60786138636184a607c56314d20c6c12d89a7131e280c02c81ab01960edc06280c10d26008400a8183031608b4180808311a13036162847d159a0ce44788c0514060b641558303116a01dc0214c0b890215cc604c20706360b144788481088e1114257840b052e0014155832d05a1301e042808f17f52b8e1b687aa90b3216401182c5054e1a4c4788a0303de102c5714c0588fa0ce41684c0386da1ed2600c7f9176a1f6c3d982c50f921a44523838706fa2ffe2b0835506ae2ff6011860a97f722ec3eb4bf98ff21ecc48087f097ef1f6c38883bf10092ca63ee8713077a0eac3e6488b877e0ea41dd87048f93102c2ad82c50d22291c1be89ee88a3114444585288f7b07b411847bb8bca16aa371c1c9045d0c761928457072e2ca218dc7c914aa0c6c2f887bc86371b8c18d831d0d221eea5fac58d0b5d2fc608d818097d703fc089829497d30efc2d84be78b1a16aa5e7c103179d2bfe080865c8f932bfc3e44b8f812e2aaa57fc6e306360c741b78afe94f7159453d4b7184b607b42c6823088f711ec2f78a208f770da43dd4b6d852a158257fc6910f7529ee2278bf09493086c0fe4a0f842e052a4f6c219110d14860d48520932b13145c9844d149123e657f88b7171d22fe24089ac843b087444341ab81ba)))) (q (q (ReplayFast.packedGroup 6 0xcd40ce806d0bae011440389170fea10a417e83b307461c54045896885fb01144cb82fc8853011460e42fd808a175c403891708520bf447882c513c90bf602287d1116a25dc042808b06ba1c5417e80cb07e925de02285d7100e245c4b4c827100630144f248b5808a175c40385f31006209c042835d06ee0a9c3db4335866a098c19a89690b22163c2c98557116a067403681f312ee18e44f18773140a0edc4f5c23d0e0d278e1d783b30566267e49f835892ef01b419a89690b22163c2c988b50aca06745ba89770bbe0f642e58519106600324bbc2b3162925a60368ae1066922d60368335033a06960d28ae08fdb0d8c1f5832d058d19661d78b14866b067403685d7008a201c19a896912ee1f7c31c824b0e2a032c3f689e3116a19624bbc04504961c544bb899784b6265a4bbc96901960ecc48e865892d301142eb88070b3625a43ef824b0e2a08fc50a80cb0f0208bc12d827511d925a602285d7100e092c38a88f913c50cd60ce833500d91fb612d800c885301142144659808a0fbc1ea87d10853166c11f8a15134e1e0219ac0450bae201c2cd83350fbe092c38a823f142a032c3c0822f039e234219ac0450bae201c48b8403069225a20cec06d033a177c19a856513d61fec13183d9118a2d3c2e585570b1e14643e68833123a25dc21443358bbe175c4cf8804833b01b40ce85d7008a201c40487f501da119c48383b10fd906766158565033a177c57085870b26163c2c887fb0efe1f3413183d90b96146441983350cb20edc4fb4335866a019a570c5df15c106766158045122e202420185eb108630fc3ef819d0e2a210c123887b0e9d30fe1d8834917fd30ae2eb8045100e20144f5c5df133f161c57044c7800a001c36e406d80da0dbc4f584c70b0e164c4cf8c1f925e1f722a4c5490ff5267e4f584c7133e164c2c38c2b183d30f63848c3b847a1dd2615c5931319307e3bf89f7847a1c4a4cfc9eb098e164c036899f13ed302e23884670f592eee11f877693ef27dc05789eb098e163c2c3855700da2ca460587f296eb08fc3bc49f793d6131c2c785910b26161c2ab855500da27dc4cfc375133d284e002811493ef0acc057877f0f9a2ca41ad80950d5219945ba44c780da131c509492f847e1dca2a4c24b0e19131e0368549098e0dd461444c7983e15244f5806d0aca151c5dd87e30fc227dc26387e5125e1304413866f047e092404286ab0eea1d0c1bb859f01121eac1c88c2b13d130a61258708983f15244f5806d0aca2eec3f18403069230a44cf42b385720acc600c00705212eee1ba806c8a9708fc3b6454993d601b46008c1f00da15242a58ba306ea1c243f089f7011603b40fa86371046105425c8bba986b001c002868a980327ac0368565186a30043fd871308060d246148c39847a1dfa600c06d0aca0dd42ea8c390fc6100c1a48263112a15842e4851503de0f6c6004c398776139c4504c378a2a225261acba3183f0dd43f44ba38baa21724f5c06d008a27aa4b4c56103da265a497c54912d101b62eb87e706d201b2475c5870b261f2660c88048b831704468406d8bae1f9c0368c1e898f177447542b58baa161c42e885b18661c4426c82470e9506962c98c1880db01142eb880704c61f6c03681a5100901b61a480450bae201c0f9854b0baa161c263892f0fe223540fa863710460ad43ff806d0ff2114c3e4889507760ea42868a02856b15242318ba2834b092c11f82490e221df43a581a5131e269c5018693077a0ad2619c5ad17ba0ea450148fd891223f2618c2ad0672122416d834911f20d6400a809a985f0dbc3e94c2d86d21f6a615c2af06b930a62c98c22984f001c3294c25812a0d6a611c1ed0ac130860f78692983f0dcc3d944c786920ab4405835907760ea45018b41080a277c21381ef098d30763ef80450bae306e1b78806980b0b145668c05054e1f42609c0450bae27ac4034c0b81da119c3e445d7842a175c2b84b35966a2252604caf714b5301e410885c9803001436e4bfb8fa60ee43834981875a28122ebc5d90bad1ff604282991301175e60085d70ad2011411f877d0496256c38a45d78bb2175c3fe80450f6e2fec1b687de97f701142cd8569047e092c50a877d0e2a06ac12d898f134e1f441de82b50cd1175e3fe80450bae2fec2e78c0386e61ed25fdc0450bae1ff41b987b68ffb01143fe89378bb217c43f545d78bae24dc40445d78b9e175c3f447fd86d230045b3848d0902124c2ec80450a8e1ccc3ef88030fea1ff4260882711b202145fd4c018bb201142f288089777216c3f44ba3882a12e442d498187220d724b1c96313021c5a5d0c2b90cfd2e46003829491f30ecc4ec431b863623e20d5c31b0355146e18d851a81bb0c6c06e4089863602220cdc31b033521fe18d887e92330c6c48c4837863620da38ec31b0e392e2e18d8b8a96d70c6c5dd41a5863606925b2c31b16d523de18d88f6962f0c6c5d14b0186362c0249fc31b127d256e18d895a911f0c6c4474af786362c5a41ac31b106901b618d806c94b70c6c52d48fd863623f20e2c31b038923b618d88ec81d30c6c0744a5986362962002c31b0009286618d8a18800f0c6c00349678636259a449c31b112522be18d88ae8dff0c6c37f49938636264a472c31b11c920ce18d883291a30c6c46848b7863622da033c31b00cd) (q (ReplayFast.packedGroup 6 0x140038aa497630b9c5d848a5836a22925eac4c117a927be07e89ee9747161c5d14641889a1902228c45708a12ee60d58bb8973b11345ce400d826a0032615cbef185531a60f38c68981b01046064a4188e629025ecc3ad17b119962038664992b01144aa4b3587be2cd24eac3b113a9324e2c687ba96bb138c5ae4bc589b62f12609c30718253246377846d0da5323e402836f0de1132e1ce84cb0b3d32361b787f0991713ac26b8758991312a4207460f8052183c1954c27800a309a643c5890b161c12642c3b911a12b4e311813c81a7034c5694c8385120a3c2094c7186da194a452c45918e10afe45282be9903150c2a284d10a45245e0f3891698ff00540a44c7d838a24740a54c7b96f61a4a63cc10d01f61a4a63bc0ff0226002263ac28b051e10b2639c16913130bbc2ca898898e303ac2628640923b24743974c6f8dea041c33f41af821206ba636c3f908a62942632cc6518d7040407b81070cad319638b810d18c931a6108886f15ea082c01080d50db931864438c610e25319e50f871098c71d2c631871098cb03ec3314c638356287a630c0930d51317e01b84710281266e4da830b133631760d1882e842f0f0410b4c438686310a4c1c9830fcd316e049800898b3079c10781fe98ab079c62a4c5783d208c2506c5ad0b1a283240fc1e7103d3156107891698a72bcc413466189c216c20c9c193085d183e307866091a316342d6428d92060a342a9483991a2074c41c4c2b8b1a30aa628c4050845313e1e08c4d89da16ba625c9830fa50bee17c82fb08312cd61ba8b3498932fac1ac4827880a209a588c34b1621311e48987009263113c49845bb862e0c542dd49958a062652622c1bd1791310e5778ab30409310626084630b3e19c459d4c3f8e7e29943a24c37860a13ca617c4670ad530ae2d68bdd0b560eb42688a04983b16143be49d587522752609c01f057906be08981ae96ff2dfc0128358981b125c19e82d8980b0fe422988f497f30ab424482d096eb049c0a4429f81ee0a7a5a7c0f7020e1e3239cc2950e712c4e0f68231041604ce0cf813295d30f043e849ef89d22b6a4bbc34b13cd247607b81070d25245e44381ff17f207f2462c58916250cd620589168473025c45e408981322a92022c045047215943758ae901120cd41ec85df13dd0cd619a80450da50aee2ae8129057625da419c3bb16d50cd65ba8ae90112177c11c804504c62d3c2ef842904c604d43788b6b07b223142e585930a3220cc48e86e50c720032044cb7504722ba402286f104c608fc12582490db21b4436a8593131e02244d3889116d61a8c46888350c2608bc19a86e496eb2ba42ea8587008a098c214806d17ba2dae00280070d452d1e2c78591000d2cd64c186e4965308fc3784ae98472158c02286f28473011411c86ee80db16440364ae1857209b608884268473295402285d904da17c402286e70bca011410a8ae1047e055c2b98a330bb217c436f823905692b8602286f094db1d2c27284d3140529362c88a6c8a9315243884a39821603e434949f989d6135c50149db800a001c33e48c187560aca0e5c03b039623043494917825e11122ebc9df05650aee23c82ba85fb162c15942b586ca1b92136c6f30ace1baa036c3db0b91011603682b5008a177c13682b513f201162eb82b500da011448b812904262eb43c082fd047a223c38a42fd8426245c0948bad0f020f7c55482fc8baf0ad403685d7008a201c2ef8a3904db0f6413182130b92172c2ac858f04da019c28e883303aa276a51cc2b5008a175c40389f98bbe01b41ec89ef8252098c10989b10b910dee1b7837a92f7136450148eb881627ba317c5d50b0e2cd215ac62f056a30bc1ba862f982601b42eb80d191d6084c06888050baa2cd22a4c3ad0782280a15ac2b50c5e15940368c1312f61fec2a4895b16e925ee036821304c617542c38ba3129a1c341238746904f135421342b58bae304c03682b5100a0346109824b168e0344388812710690ad62eb82b48c5f304c036862f12f62782317cc130bae18bc402806d02521fb610980d08c5f01b42eb85870baa0d2413187ed0852209c2e483db14060eec317497b82520d24162848512f60d8c22289f907b6170c2ae840b154a28e400249e3844a054c0c149d58776131a4cbc0a7098d25de0948b4915d125a61a7888b165123c614c88e8916b0acc21248598c1615842038290904f11e420188e1184215823f6c349058a12141b189f907b6216452642fd847e20220cec3ad0b5904b61a4812c81bb0eec1d487d080db0114036873304c603742ef88c50b0e164c395873081bb011403685d70e5e067412586f505fa0374392472b847e1c6a06ec73304c615943958249047e1c5c38d89a70b26263c06e88910cc61c8c0338335812a0ef402542fd80da175c39783670e4d06962ea8bdc833b01b402287330bae1cbc2b2872b0e62175421482630b0e17241ed8bdd0e4501b6036819d05fa0cd413181a50c72177c5a783d9118a164c2c7892f075e2dac00282930d210cd617e826300da067417e83350aca177c462859316ea01b417e85df07b2172c28c883313a90cd603682fd0bbe2d3c19a819d0bae1fc41ec88c50b96155c2c78a03116a1f6c047836d104e1ecc3ff8c0d0fd922d62ab83d90bbe24743f68519106510a62c78c3685fb) (ReplayFast.packedGroup 6 0xe2411a41c183e20e24119409f83822f0200bc6eb013e1f5c00b836f0ff1027e13c87e3013e1fec1d88d090ec209e43f185eb1a19027e684876104f234143f140178f5e1a043fd86eb04f21f8c68487611a0e092c11f82490fae1c343bc874701961a2c04f83b7074e30d465181610c260a040c188b7002e140460a409f818a027c68047af84f217c43f1468184f22bec3f145218b0e098c2ea85c884f309e437544b785de2d142ae84b70a421a0411a4279914209e42f28d2684f309e468487610ff6092c11f82490e1a1de43a381ab0d161ebc18483690fae0eac61a84ad0c26060c5ef8cb512911ebe13c8d090ec21fec11f877904921d1c125870d1a461eba450c8a11a4d1ef612d87bc984b0ca40dc8530914308546848761184a1c34123823d0e8e1de469388a10ff6163413c8c9317ba13646904c2591421fec13c83bf0f5d228613c8d090ec2092c11f82490e1a1de43a38d31016a2f4a13cc2791a221fec66887f91a121d8412582490e1a30243a342799a221fec37588a11a121d84125823f04921c343bc874704f21eba345c1ab1a3d09e60d58d091a0633bc1398279106a056c34581830222040c5ef8c250f0a15f2688ccd10ff217946884d35820631124dfc95f04f5027e04f8d33016e02843098021137e0a02699c0b117a534c6142827f039e22da604c2151811344668487611a1b16b446885b11a221de4276823b0e8d228668688a10ef233443fc8d090ec208f411f823b0e1a1fec3a385e5012a24643454d2f880e34b60f785609a57176452a4d298baa2252450cd090ec222843a38d2904921fea694c6eb118e349e1ba87f8921f07c412d890e918f16342f285ac9143342465a809b196a1c34010801b11421fec5fa88c709da30d4692c34b004532d604a8cb49a4706ac1de83ab0d1630d402a8cec838f348c0648835116e071a691c27f050a076c45b4d21986a0e0c47d4d1f80aa1a2a68ec83517a6056c0598186851b01141464d1b89b617a42d848a19a12092c3b045d18ba2228268cc489119915f62ab8230872715f41c9859e9a2f13245004033836a00ca68ac0170105344e0f487929a23162c2c48c348d430e7c35041c7838e09f2687c0990409342e4af82849a1334243fc86eb1a160dbc3eb4d0b955602643458b8f0e1a08340f381fd0686342a684c8630be21f8c6848d0d8fae0da43754d098422079c0fe81ff004224b43868d090d16342e3a380d5175a09043bc4d09821a03ec3454d078ff63416124824b047e1d1c386877901960ecc681c1ab0d1632a602a8ca8921f084c4874d0197a6030267fca65057223a40024837906e2b6a4cfc3a3133d33f6156835898670bc4619858911450a9e15782a693ef33ec4c689f699f71d9c12286f899f3156c2068c008c9f001c002850585220a541aa4433824200e4327861e857b155c2c5858906b61e8400282bc823f141408f8432827f06e409f4b8d808a0fe42298b8d12492f3e0b6887d179d19c63388c04995b1654656464d8c9a197a67bc5930462068c2e344bd897a1c1a67ac1ab0da933ce1a4856103d63272678c885170d23c625c84d9167623c45b54cef8356015439c4833875220ca676c1610c26061a5e9c83502b62f4a5f1c45f17c533ae1df89d882cf059c1184ce9952a301a48cc5b10b5a162c48c4ce78042026a672c04519c7117c2b54ce1877627d266fc551181d3376022856a99b70b9c17784f29823118c3378847182215aa66cc4c50c8122ce1d88354827306d409c481b876222cc40d4b958bfa1ac42f6884b14622a0c08d82c104a60f345ca4cd78bca1d2a557c58d155d319663285a299ab0d243d04cd3812e22ea668c3750dd521e644c88890d2e21e2667c8e301fe044c1494ccd81aa03641054ccb83ce0834105401d8042007405e49f1877a0492013c055004e27c40b0818291830d64460835698a3135c628497b89821f5226ec4ed12f5080615984dc811302241004c338b7a30ca664c3bd0756131a565c3770f69289e5658a2709a21d22663cb2508293316190852899870d34054838e922f1d9448b872e98b7131c26887e4936f2a9c12a84d10fdd20461078c59110e316a28ec1e7102112ce2e385ad136e2f742d584a7192d068e25981a30a3904e623180eb0271329e38983b70fd1074e19b81d3194d330612283e6997f264c2a049f993f21d2a1c4c389015532f6259816898d331a43f34cbb951e15ec3e54a2f877228ba0d0c1a100cd32e6083865c945f179c5174cb7899e2daa25ac5ad096a16c2600c02306aa0a9e1538c00996b06ac3454991801203ec3a44043855a0b5c168807b0086005c00a899093eb155c2c4858b13e932ce2c489d49963026434944dd89ba1082523c0990db921661a48691148e0df41c38b1500462162657c5970ac132b62cb82b29957046c2f64ca9812a0312653c4e50a89329604a86dc984b04640128c2499471a2c0d58746994302643544c9f813219fa64ec35500460a4264dc09900113266011809a979708140fe81eb0979219e2028bca838b125c0e2886688370d5420d856096ff155c2ca859713eb0acc1aa4683812a1a8a310c5ad096b1384508443184020d245bf440f88b6113c3d6402b805a00ac218428f8c421a0a113c227014200844fa428985120a3c3c8845f082d037e25a80df081d315662a872e992f))) (q (q (ReplayFast.packedGroup 6 0x35e10d884f04be344c2c9827d0b8e035c0bb8952854308743e9821b0fae28fa14fc727043a086c4898ae30fa5087621882a10fc2294c3f5821b0b7e0874452874303ce07fc1a18a46843b086c393821d053d16fe5678862886308442df874303ce0d0c21845bf83ce00a4126892d0e1110c62b984810542291c21842a18b7e086c3b082a1058e21622dfc5bf08ea28f22dfc34905420b1c34883db10c6079c2df85610bae101c151ca4706b10a861a48a43091a0ab41ac81fb10d6291a05cc0eb125100a63f480290fce179405c88630eb900a63f48029153e0a8c15083c1075a131c62d8afc85471fa40148a9f14be16b42d8858b18b500a64ea80b90eba2a64151890d0e4e27543e987e901721d74057820d155618bc57787eb110a00a43f042a38e860a8c05c820d0eb90a8e4ea80b90eba2a6c62142a193aa02e454c875c805326bc34b888908da03ac2628419054206d42368c110d1214c407589af06d61a7c34b86271112050420c806b05460cac32f860d06de00a2589c0210db9275605c875d13aa168a52fc7e5153e19824eac0b90eba2aac3f489d501721d742c68775012e291c0fd8709068609043a149d581721d7455580b90eba291c0f585a301b6210214fc6dd053e343a486c0b905fb1d7414f85a281730bf405c87430476091c3ba898f0e1102e617e8b1314be1fa43a180b903da24322dec5890b791eae4ea8c0081731f9c37383770f5608ec3ba858d11f616341a480ab0172212441f84a9054d2b36472827c955f32641ab490d84761dd229dcbdf17110bf658987e914be2e2c4ea8b71155e1c9c3f287e716860bf43f0853b0b5a2aa44868bd90e1114ee3f4858d0eea243456642fd89d214ec17e8a9297b3084c67286950bfa08f43ba81ed04b62ec64588cab0415243652f87e70fd22c4c5b887e516862e2c4ea8aaf0e4e072448684c70b160d2c5ec883f0fc212e422f8ce50d2e22245d8841305320d525e0c40b1a592ec63f48a5f16262e2c5b88aaf0e4e07245a1890d098e162c1a589d507ee2ffa5a1ca5f16261fa45b88aaf16861c9a5c5c589171613642c4883f18792dc62f484e3141632cc2d54aaf8fce1f945b8885b0fd626bc34f8609155e162441f8709187616245c5c1610f792abe4ea8bf50b5e1dd42c581df098e2e2c0fa823d010a1c2402c8aaf01852e2e4ea85af0b16038c07687e1056614ea5b8c46d008a12e427484d909da1f8426380ed0ad61a7c34b860911122cec60782990aa223a404281f49687040c07a86dc967306ac6524b3798961f9a593c8b704652c4e3e98a5f130505ce0b9816f0a5527064e08876961b0aa42468420959b08f43844577843e15da535c4a71129293e4dd87d6949708fc4ad877c9493086c1028a4903d62bba520c87d171527f612d8b5f11ef09fc0cc88f6804f08fc4fe877a80071dec4bd8003004e290410687629483290440044f182ba06ac5a240279002000c01384f10ec6290600489fd8496092438781ab0e9113c60fe8c77132205b4278497b8ef629044bd88c70ffe27f41ba86ec948312ac519c4ad0f79009e0f880088007000c01384ab0f7927f63f28a9f07622342013c00316e2096c013801b004227f4173827709e927f60018b7104b608d40138095015527a618489fc804f08d44f480270abe1e143d089fd87061f12013c2310aae009a13bc6130305000e25680030b1a25ec46881ed04b623ec13b8d250f8909de25682e7061a13b40b480ab012a031413b820a935b03c453d497b87760ea43e24003895a200400181ed04b626b44bd876304960924387874902b620d465449e985720c1427749ad841a326c0ff484f83d22922013c7a10f8a13bc4b8884e804b025415c8025003213c4309802692f70c244b887c4902b0924400422d92f61f62115c2ff0612015405a8613123e062c40a815b045a08ac5d88066916706d429544b78d460a4414a836f13d222cc3c6442b885612da06fc42b01bd068e21581a2935710ac67b4017999e005a4b0c42b149d23ae4758016929327f400b491b88563202488c42b191124064888016916322c400b48e39686005a462c42b162522fe462801685770aec00b44298852005a19ac335002d11ee23d8016915722fc00b4133885604ca2bac575002d211621588449143290400b414d829a005a3c7c42b0f1d21fe43f8016904b209400b4857961a005a0c8c191002d1fee59c80168ff326b400b47e39156005a3ebca33002d1ebe56680168ef32cdc00b4761964e005a3a3ca4b002d03be07780168e1b29ac00b46eb9236005a345c961002d1a0647180168c7f240400b41318262005a21fc43f002d04be0978016858b0b1400b45118a22005a21bc437002d146628c80168a2b145400b450b8a16005a21dc43b002d145e28b80168817102c00b41298252005a23ac475002d11fe23f801688f311e400b44838906005a242c485002d127e215849e8903120400b447788ee005a23ec47d002d11262248016888f111c00b44438886005a222c445002d110622080168a1f143c00b443d887a005a21ac435002d102620480168807100c00b45238856148a24dc42b09350b1e21582c688e711cc00b44a188561282280c857002d0f4e12f89aa849f18fc12740f388be14ba046c08d01e50a3e2ee85c884f30a3c1e941c18b26171c2e481c112a6) (ReplayFast.packedGroup 6 0x11432c872108ce15ac34e86030f0e0b7c16e806100be1b1418885e915461f0c4a189c6822b19642e087a7023207cc20187090d020ab446686e711d213a42c5834b00422f0408a470989ce1d1a2f1c68111c2178a373c007000a191232cc6590dbb00742b68699838e1f1a33dc6990a51196608c85c10f4e12142b687c70dc20dbc3dc83b1058a0d2401183350c8918362ab85890b161eaa222c2c50889178e07c86448b8315b43e3857786ee1b822b6c2150dc215a408c85710aee00742b98481044d125618a8317062215ec428448f8f9e1ac465d41198ada00743708119044f0dcc3d34119844e123c39081190f8e2d9c08c87c7062e0c4c249848d0f861efc2608b8c891f011408c87c714120c5c18983110896125424787c30f7e15f626083f9160515b608c856d0aef17c43e3456d8232122e52a87c6844f04643e387cb044e1e9c3708373085b2bec00e422782321f1c3e586e1044e178c2b681190f8e178c18b8313008a112c24c848d0e421efc1fc8b8d01da040425c867b0cee18244448be7082e1dbc14c81df103607d404787b8844f04643e387cb062e0c4c00e85e506d21ee458589230e421efc5c684b917d22f9c381823d0edd05de2f28576823305dc00e811906e21e9a08cc177003a04641b387b8823304641fc87bf07ee0c5c18882ad044e1f0c22a89410d3a180c297852909722e9c2138721036a1cf408880fd0c89089e68c84db09be1f2c124873c82ef04641fc87bf02ee1f3c11387c30bb6122c39e857d0e06092c216457d945e1f2c11f876f01961bfa113c45502ee1f3c08c83f90f7e0c5c18885df044e1a74301826309161cf457c87cb0a5e06b4409824b0e05122e124823b048e1f2c3b78c850e0510b657c87ca82ef011408c854d151e1adc42383f90f7e21dc59981770f85046602281190f7e113c08085fd0d2a15aa151c7b905430dbc370411982321f0c0228455020217f434a822682ef05dc39041c786ea1b820bbc6e102ee0dd400e417786ee1e9c24581f3038e05dc1568658838f0dbc3dc4177855a23bc1a489d911f2267a08cc1f30dc20dd41b78377003a1ee461887a682030c4c18b842c8053140c335866f0d621a2430c401d8b82183401482a1038e1f940e8801d02ee092c11f87090eea06ac42c8825199232a436e401d8afa071c56787e713c205dc1a4857d038e2b3c3f381010e4e2ccc37387e10d2e222400e82990f32226200ec6e70fc205dc15087eb0f12007407d82a2803b15f43f081c7159e1f9c53d84b900520404150875d047e092c3ba87090356007408c47898afa071c56787e70fd629ec25c80290fca05dc15085a30eba08fc12587750e1206ac41c8ca50f111fae08087270f33038c07685a30eb91b9e15081c70fca137c0bb8489055a22b441587988b831fac2e0457d8dce15f4373882b8eba1fae0bb82a10052092c11f870916721dd2373c1c70fca0a8401481d115561d74125823f0e121dd442c825b130d071e0e3875d0dce2aaa3e9c55d05721e14213839113091b9e0e385c18eba15f60bb82a1148e03ec2d141c78a4a05dc15080290b36092c11f87090eea06ac65285c10c26071c36e80258c2632a441a8d1d004a056c3c2857d06b517061508029047e1dd4125870902ee3324263c1610b2a1ef213bcaf318a105de486802902ee1c24125875c82ef254c3ba81770fd6164c15084c70b82254c3ba82a102ee1fac2c9825f03b21b7402a84c704ee056c0b086e70052166c0bc8997131e25fa373c8350c262f22263c9530eea05dc3f585930542097c0ec86dd003a05f43ca401d8542008430980551a3a031400e822b125105de4a98775054226ac0bb882b0e12096c3098d1d04f505de62587e702ee1d740148c2912a61dd40f689530eea1f4c4c187e5054226ac12d8c4b0fce05dc3ae80290af6040439389a5138a131c30984eb16ca1f840ad86e704622b8c2ab89b309022364527866a9367312c3f385731357312c10a87e6932f0a8402a80c51a02005405380671392131a4a9c029121a254a4c1c2a110561c242928c4b0fce2b3c6044953847e1d72494c2a1017a33b44cb482b90561d74486c177166d20ae12580288baf2d5c03342fd839220aa080c2fd0e1200a408082450ee90406150890d0eba04042eb490d805230a417ec2a1039202bc17e8775035624a44a9875d121a1f9c10f89b292a70a845778afe92530a840d5883517a602cc69a86dc921b00a415081ab039208bc3e986dd02060154654818302c2332242cc2a11a3a2f4c27284d3132d0bf617e823f00511fa6109827a8e8707b413489aa8cbf100c68c464d81fe168a306caab0eb90a7e2ee8bd1053e0702195c12f140d0a863a18029049a1c24150875d0c1a2e3c3e9403985ea00e4326832a8c1b0a843ae81771305175e10c86428b7f31cc3de42a1805209243a1429f906a1bfa113c04510ed087628785c6838f1c2445b804f035603240628d0115de329411341778dce05dc3f0821b110a2aac58985a282ef0a7c10e87d3043600a415081770af6071c56788a509821d0c2df8709073e167c5ca86a4838f21bc10d81c70e86043450e45bf84360d0c0578ab31491071e10e87d3053e0a8401481770af6086c2b485bf073e1c240148243114a1df40e387e48b7f00a4602866f0d5610c6266859e82ef1fac2b4826318d1)) (q (ReplayFast.packedGroup 6 0xb6e3ed85890b162814273855508960aa421380e305b50b86508883312150b7e2c585890aaa108421284e709d20b760038a1285b7162c2c4858d05b6089c5028771047a222a16dc8430ace162c2c4858d0ad61a7c30489d90ee6077c11e823b03ea1c1c3a080ad010a030c02c8a048547162c2c4875919c21d6a113c3b5077607de3ed81c786ea1b920e2caf714b1070e1c5838d0ac1046610c85d510b609f413f81d70386229c4b085ca82030cec066801c81e7083c07b812316f6259c4af80410291017e16282d080bb017c3e3805d0545017e02f856901e604642b840f3844e03cc02f857281e701743dc80f30f9615a43f08119072e112c249848d09021f0c3df83130982151c42a8ae480bf15b43c4405d80be1e9c3ae805c80bf040402f87c70ada1d5c4a38721038a071c3df84530626084458d87c2838f0d2402f87c70ada1d5c156848d14860d6404c81fb10d619120e2c05f0f8e15b43ab814584221f5a080c05f0f8e15b43ab8a5304361f3c2b387d680c311f43fc405f838e017608081190b7617ac3e787c30ac60ccc080811905c20b7c16e806100be017422f886506221d5c080811908aa11ac2f141198bbe1f1a080c48b020205143ab85c102320c443d387c302c711f4247414587961efc0b1844b062e119c232844f0f861c843d38339028a142c4394145867221cc0a283390202144421d849505b60a9c1c3837d070a220c2b08c9d03ee071224ac04100cd051619c8c0d05b205142888066828b150c0a28446891f0ce41ea82c50f5e0a9c16841638202058c1ec83330f9d0f2e08083cb0f860c5c24781630aee1e9c156857d06221d5c07987cb069227641ec8359075e1f3c04c86e7092a191420284b901fe109a247c3cb0f860c443ab88630f8d0f2e08083cb0f4e15dc24743cb855a1224477857d0dce0ebc43a83ca8afb0df41c28354866703cc40d8cba82c7158c1ec87ce82031b843d385c10eae15f4080848f066619e43e78163064e1b9a0b1c59106960e8c64e83570fca0e3c0f580970152019c0b187928dc304042be833306720ab424483eb11de0e8c373467981e6158c65d86b7108e237c22586790e42042443386e10dce0ddc1a583a310161e9a33cc45d08e2178e00b87a6891f217c3e34101891e04043e381190e0504062478101058e1a42080c0f3091e15943df844f07f2040433c86b719761f3c33b88890afa0ccc3e5833907d600741d186e70a1a172c44989790a861cf424b8c050e41123e2be8333091e0ce41f583a30f5e1b9a247c57d066625243e3848f0ac61f3c193850f149a1b9a247c7a70f7e15f44a487c708ca03cc199867b0746178c3738695064e123a33dc3491351178e2be833307461b9c19388df0f9d0cce19983af07d5005e23b8016862f0c5c3df845f08c211343e386eb0f4d0c5e1888757062e115422c87c710e21c8218bc44b06221d5c00b87a708de11ac39088570f8d005e00b82ad0d020b5c168810902262efa188c2e105be0b74030805f00ba15b42e081190f8e1e9c4098311089611b422f872110ca100c2f14311862e0c4433d8726902717043d3811901e61f2c17082df05ba018402f805d0972130443287e788ee100c46647278ada33743e3457d8f86122c409875706920b8416f82dd00c2017c02e86910fce1c9c1638565062621944ec82ad075e0e8c1ac86e70132101432281eb01fe277c2558426862703cc3e5831706260c442be472789160b14393481b95a21ada409c3490b8204643d387eb858a0d8a3f3c45508d60b143d347e587de01fc1f547e18ada1c0e3c485708d331eac30684d10b5103ce34c80f302321d5c18a88630f8e15dc38187a68f330ed42d84227844e1b823c4c2110ead1e1e41085aa8d331a64079811912561d5a3aec3730dc103ce07987a70b821d5c3ae892b0f8d1dd607480cd11ca1dbe4b3827c8ebb03cc393c5770f4d0a864758cf281e703cc3ab82a10f8e120424e42a18542071c381c6dd05451bfe1ec85c48dbb1834362c3b10b590a860e3831481e715b43e382a101e5196622c884484030b9c100429f84be0a7a06bc5d901ad047e22c811e8beb084c68545f3875625da2f8c22113ed0fce1d88bfa87bf0f7c2fa40cf87be033a1e4c3df07910f161ef83c487870f7c1e1434187be0d021eec3df07b90f1e1ef83c6803b0fcc00e43ed87da00721f8c3f100390fbe1f7801c87d70fac00e43f587ea0072066c0cd00390f561ea801c874f0e9c00e43a5874a00721d1c3a300390cfe19f801c86770cec00e4339867200721ebc3d700390f661ec801c87d30fa400e4333866600721d7c3af00390ede1db801c876b0ed400e432d865a00722edc5db00390ece1d9801c87730ee400e45eb8be600721d8c3b10039179e2f3801c8ba7174c00e45df8be200722ddc5df0039032e065801c862b17ac00e41158dfe2f4441a40f38f7215b43e386590e4217043d38119062e0c440228115089611f423b856b0f861efc34a869d0d62180c18a80f30d8a06d41df83bb07521cf438186e7177a08f4551876f0b76058412982c5069208d41c48362822b17043d38119022a162420487270f7e1b74362472789aa233236ec3b10db904562b687c70cb21c8402281150f7e119c2b586950d620c5436283bb07521b9a18ac315062e15e42c385b50f9d1b162d6856d0f8e) (ReplayFast.packedGroup 6 0x1f407482550bc501f603e88630fb5066624c8481114a1c9203ec49d0ee6068412d820d16be09fc03e895f03ba06645d5449d8faa2cd437087d9093a1c94373c967019a17d2370c7d50fb22cd40d08741093a19e413187de8c0f117c303856a893b06843a082430fba191c39281a10e8219e43ef882110b629ac24e467988be237c303cc110d3e1a5c34486271112181a323c2190c6b257c13e4607898a03ac0da8141083214c4035800f059600e22f1c20d04fe032c54c41c587b20d8a0d0c613038a1f6c10d83430c0e09f414285e30316061403981a0838b07142ff87730c6a09143ee464598ba061a31ac6070b5616c42c4858b140a071c1da46078c0e1f7427684d9140a162c2d683a5166a1f6c10883430f1a1f6c086886e8c370b14251461585ce0bbc27746078bfe1dcc12281c58e0e08340e24605858a25b22ffc25b041a184c13e454d819a019a2a3c4c117aa1aac2cf85470a9a338c31a8c0e8bc704343c6438b87161f0224ec5870ba616b45ee849c8b83133453d456d842a15b22d2c4fb12ce0cfc2a0456d8b4a17bc292856d0ee627ac0e28a608b4b1d6c10d85ef11ca09f4142826110de2bd441a86068af308ec3b945778b2615d612f856f87b217222b6c21503022d544fe45438af614464e08a308a030fcc2d6449d874a2812199c5950b2e2812113c6f300870dd41b7822700861f7c1bd89af11be2ccc3ec844b058a0ce43d7805f055228141a683d506c5010e113837706ea04d45998333135e237c22580430f620d2424e850105420d5c5bf809719821db2280c37711be112c20183750746213443388b4893b26bc3aa849d0766092c1f3449d86921ec446f844b06ae008c58a849d0566219c3bc80d5193912763aa83d50136279c2a54043858a010a243c34b0746202a199c9e50666005c64a8768844f0dbc09a84871666089a243c5690fbe0d1446f4227844e25541ba833311be273c0b18c0a86672794401816386920b140b18362844f0dbc1ba8547008a158c3b489e50fbe1fd41a482c506c60f540b18803044e327415088eb162a04bc15384b10891089e26083910b3e1aac5608bd482ef201c1b78ce90fbd043e0f3856082170d243f540bb94561b9204ec5fb00c500be1c581770666162c2c48227022603fc01782e50e4500be199822701fe150c0878113071600bc08588430b1616242bc85590bca27ec10d8501090e16c417287c50e7e194c0da809d0a060ee405d8b0904fe2cb434242278716042c24e875b0a22089c23a4511821600bc2cd838b16c616242c5886d14091276199849d01fa14442a1c38b005e0ccc2aa848d17c1144624e8333022203f463886a2893b0ccc2c5858905ba1274288875506da1b5a288c5890b160ccc16e849d071616340ab823b0e760db436a449d871600bc2aa8b0c80bb0174548449580ba207212cc05d04b106ee02e81ba8537017414d449380ba186a247c05d1469122e02e85fe88d7017432342e380ba0b8a21dc05d0c09107602e861480c70174031438b8216162c2c4838b140a305c1b78a108717042c01782d7166a29d216fc37b12dd0b6e1ba86d285af0c543cc4255819a259a09dc36f0d4500be19980e31086161c2c585890af2104425c84e709b6095420e84e90b4a107c00380050e7e0a4c2ba85030716194c16f8b4108aa0b6c51181af036a2cbc29582d704a61a3c01786270276046c66542df8666107c20e8177101a086c16f438b8b12162c199841d09ce042c50282db14460dac24e8a6286670ccc1c543cb862a16c21c5c5a30716162c2c4855514461d643b28427060624821c5c5a30666162c2c487590aaa288c21382a90eaa042c1b5875a8667042c2c685550716139c49c842705520c0c2d8831506660f2c11d874106ca1cea1e5c77306ca1db21c5c58b0b1216342aa8007000a1dc4148823b084e13a439f43338c26062a18bc7a906230ddc372410b8b1616242aa82b30216109c18885a314450a8e1bb86d6821733842c4858b0216107415183110eb2284418b85b106ee218c45143178bca0ddc60b410b8546042c2c4858b0566155c2aa8421084a0b7c27385a50b420d6c0fd856f14220ddc5a042a38b12162c159855505460c5c21042a38b12162c1598555062e109c1c582a30ca6163418b82a30eda15542c4858b0566109c07f89ef14ba1d52151c5890b160acc2aa842707160d3c19980ff05450e2e2c585890aae0084002838587760d6a199c48d05ca0cca151c31105450cce25b8c16862f16944fa410b8b12162c15985570aaa042c21384e70b4a00141ad893b062d042e08581090b12163419983bb156e222c11e8ac6866716242c582b30aae0d6c18bc333062702bc04d431186660c4418983168667162444589f4862f163411e86d8862702bc0f983730b12162c159855707620c541ad893f09ce16c2188c5890b160acc188858d0aae0c4c1ad823d156d0c4e2aa85890b160acc0f98311015e0c4c6738426862716242c582b30aae139c2d2800501360d6a188c5890b161634208888b0622139c57884e9047630fa188c5890b160acc2ab888b06b616342aa842700420c443b6865313de2972188c5891116276216dc58b0b1216342738af109d208ec39f42278b1616242c68a050ee6139c11385e5172e27aa113c58d0ee616242c58a05044e0b6c2508a0b14c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc1de879502d2082c07a87ed13b216fa3f6c7170d821d144b1865b8982196a3f5c7410fc21d342ea83bb0b591f860f98b728f9f1d043e5c1f3047a1bdc5d18b768f93048c236845504561c5a3dfc5bb04c615ba08ac1150e811d8647285408a43092c3a641158a421d344de81f3022a1d2e5bb87368a43177429285870a42225428683db144e1cfc1dd85a88d3717a461546778236275c0944667854e0ebc1aa462386ee1b522dfc3770e750e162ab85890b160a9c1c2873e8afb04bc205857c8b3b048c1ba83b10c1a0d242b08cf901520f5429a457d88fa111223cc4070e790e6610788870b4e3162177c3bf1939073616283dd0d21052620487f68247073436a847902921d343a581230422079c0fe8af5125a169c37b80d5048a199a091c74b0b7e048c3a481490e9a1cd45b9824b0efa176410a86f712b606043a78717073215f43a28a4305dd15f62bd84c11752188a1ccc1cd0daa16fc09187490e96052439a85d90e9e1d3412586f716e61df44ad8717030208541a786c107220e642ce857d0e8a258c31186310cb5188e08d825b0cee188c2f68b23026206b45b2465b810e118c444829b181e106407285f70aa202322bec1490e6a1d3412586f713b20bbe3a582150b7e17640e6863d058e0d242b9869107ba0bbc1c3857d12da23045fe841a8c7b08543b045bf8e9608542b8874a85371304237863111121a9c04380e5167629e41c9829a8b4f026432b453b812a0b9224dc6f7047a1cda0a4c74b0b36052452a447986d21d02113c5df14a907363a5865b042a1d2a0e5c8210d8904de09b852a8293335c3a641238bde1d2a07ac20d0daa1bc412486d681a326bc113880880e31cbc10c8887123a32c432e40658bd2246a01fcc550e5e073401f80d100ca1d943ed812704260d7c402824b0e2220d40b540658e5e01940e6803f01a21f6c09382130292201403880f5129a09ec1a48c7b0eca1cbc01f8127106a1c4403281cd0246072c0f684388397040c109872700e605ec58f85a112221582038c12701a2052440287db042603d45b2807103da16342df407180e21d2a0a4c7650426072c12d814886c309ec13e83df0a99072e60c876482d708fc13d825b0ef9034610480d1100a1d9409382130293092c13d88350e2103463778127042605243be825b06d203420a7c25b03da26220a4c7650246049c349822104761d2c0b58a7c81a3169c033403f8e5e31540e587db007e1a6c37780d106d21782068c76504b61f2201fcc550eca07b43be823b0e5e073410981ef184214ec0328c550eca07b43be814f007e03440a4855d1472109c3a584e90f7d052624d823b0e96282c3df40d183da1df43df8213007e0b1c2af85e112da0d8c06883dc807f30840f6877d007e05240818a6e839731543978213039a01941b0880508f218f434d81ef184214ec0e5827b077e033c1d8469b8426082a31ec4790eca084c5d6820b0efa308401d8a6e8b4f033418a828288f3201407a835f8bd230ca07ac76504b61df40ef8263100e16144b38253100a0d3c3ff835f0d7618f423c874b047a1c445fb80c9009e03142d38baf014603d44f145a7877e03245bc447984b6203a1b0cc5506c21cba1c7c25b18310d863f6876486bf094c1318a45100d07364af872e839730843c2802118fd066e109896712be1a6a038c77d04761d92032c72f039a01943a5822b0efa084c11d891680cb01944b3812919961d94115877d0dde1efc3e584850f660dcc2f040658a4a1f2c23c81c9042604a4032803b1842082c1318693039603d420589c300ee01c403d851f08920d7c1b0818b03361f3c26e85a10b4e070c1c747cf89de0f7c18483ec8f970724109812916a1073639781290ffe11fc3e581cd04262d423e5c72f0ffe11fc09487cb041e31f23e5c74b0e5e1d94115880e8713164c13481ed046208cc1c487ca837b06f45ba47cb8346173446e858f12111f1e17682eb05ca0f2432747c38bd61ffa3e0c7c90ec91efe11f8804838b0d240e243f586720fd23dccb290dad14062c685008f4f184c3a447998db21b4467a86828f27075c13d4789813233fa3c3c2190da51b9e04c86a313da1b4a31ac09905c909761a1825c8bc3084c18a86e70c69146e10981d70a3617ac13e451b8bd61b9a263c81f0de90c06110800c84bb19fc0868d0e8457084c0948bac804b166c11f824b142a1e04012871482f7073c026818a804b131c0bd8613004a34cc11587d10b2e029c680804f00aa2774593422b835601643348021123e00540c5815b0602020c033402582f6184c0d58bb917a6032c68e883501661bcc053815b04ba19a43e8851b09da00941a3417b82f60c244c787d082f705ec30985e082f7096c115823502f61e1a115c0a704561f423c3c6131a3a1e1a115c1ab045619a23c3c1ab017a008433445e183562ab40c5413f806a04fa0bbc5250f0e17840bb47878f1213443c3417782ee1bca3c4cabd075a2ba23aec24b10111d5e06e8a928e7b124444d472792ce25cc033450b8bd625aa247c47f0a1505061e883cf145a130c2474031837200c40a04321879a0c841f54721805e16b2370c4fb08061b82381c02f173d1b8623b87f880fb01f455d85a28bc722dc118450b8812142c0948442893b0e941da8a0480fb218c3ed8b3500f9126624b81d712b906861da85a880fb) (q (ReplayFast.packedGroup 6 0x71c025806504c210a43d9835f077e04b445d8349182e2f045d7435f901e1ecc5d1835f0ffe201c1df82cb0e5e06d44ca89d90fe110a613081c7077e126a130ca57038e2e3c3b241c7838e1f642f4806500fa10a43ad41c7809601940e38433111e019413087d50f521c9423788210dd61f6c3ef8463036a13146088689158511be3ea806500fa1d6c3d483110dd61f6a188c463036a131446f86790d3e1a5c34e86271112180c09c894501ca2cec29583110a6110ce13087d5098a01f43ad8525172619cc33788890c4e1a2434b823b0ee610cc39281b50272046c3a181810cb110ce03e875b04c21f545c988890d2e2c044a087da8623141c191800f08650b2e2c680a8838f17940fb831481771a74301869711121a7c31380eb059214940da84c51726128c4a2842505961c32025c04b00ca071c392859b06222d8c05d8261805e1c8410b8703130102ee032856d0fb206d4130875b01ce11bc3478627017511be032856d0fb21f542628261036a11bc3ad823b02ae231c4ab83b886231c94130875b06221f6a165c4fb059614b2188c3110fb210a634d8578862311c4022856b036a0c44238869d0c0608ec3b988d117ce0ee425c895686230dc418a426180fa179418887da838f2c043ed81c70bc102a610980a904b626fa025c2c90852012c24283bf0bca1c842d8826110b9012e288804a883f00bc41f83bf042e025c3c484f9083e20ec0f587388a230dcc1b886ee8a031314256c9ff145512161df85e9144a025c15e4429877e0b2424284ad107e155c2c6802f0b1610a2256c3bf05920af466a84ad19fe299427c82b30e720d2c2d08d2e89f30efc67f8a6511d22e441ad44ad85920af42f48cdb077e13cc4a584ad05920af42d083bf1826030c3de80ac857b0efc39085b1057a2172242c3bf090a126e463816502ad121604a8065090a0a5c11d876b0b1a07b4420448580960194242823b06e21fc43be802f080e07c44204485890a08ec587448581e20214110858d0d3620fc0f8897b09720c9423084850c6e208c5d9840b10811216078804503ea154420a866f11121a2434b853119c606d401f442581e21062025c04b00c9059611d806480970efc0578315019612cc28085890b16012c3b88007000a1ce404b823b1731012e1df85b10cda0c344e983f0803f16541d980cb012a0314025801f00ce1e140b241678b2a07c40b3439987b204062b78101115d0e2e18a86dc855f0abc04c8358870b100c212842708e613d219ec6c50b6209862ab8589186e0d520cfc52b0cae14a2091c0db199504562388ab081eb00bc34540e98bd62b32032c0651372048a06dc8f704f902a63de81ed106a067c49e406580ca1cd40548ccb0e82019439a8aab0b4603542d340a980ca1cd4131874f04b61cdc2c281230ac6094c3a08b8f0ad203d434a86b10b6e16e427d83cd15560e642d185a7106202a406d80d5022a1d3429a80e90e9214440d2c0ef0c361122074c9670a4a23942f48a2701d201fc2a0411580ca1cd43a08b8f0dee096c122873681eb098c07a874d00ca1cd43a081230732126a07ac0650e6a048c12d8741171e079c55586d50b4e0ddc2ce873a80cb1d0407a81150c461d3c12d87370b0a077c1298123008a019438b82610a2226bc34a869f034a1ac4304833d12c608f40fa86f7010a22f219ec0450dc216da130c717024601143a48261067a148423385bf142e1d3219ec56b0245098634f8609034a17a41c58963047a0e1442e86f680cb1d3c12d87370b0a259c1308253024601144af819b0a221d2419e849700ca08fc3a6419b825212140cd4115822a1b521c5c1230ad20e2c24482ad07760ea4477873e822b1d0408a84f90e9a188c09183750e9217a41d883390c1a16a41f583d5144d13e608a824b0dee188c3a08749024613e432fc5eb01960ecc1fa46238246188c39d45bf824611c4233845d0e76197c3a245218246126e38b80430da9045607a874f024601143a085210d2a1a7c34b869d0d621824444860309361d3408a874508be130411f88190e6e0e442df822b0e2e258c6078b3b0aa20a640fa808506b916fe2bd81230d82063e2a185031506031c0c7411581ea126c3a687410b7e04520c7c6190a5614a40c7865780de06ea2dfc1f303da1d2a08ac74f022a092c37b83491a5e277c32b82b9012a08fc1ad89f10e6d1486091856b135e21dc22f871702521d1410982bb0415126e3a080f50e9e045424d812309f30dd436a449b87620c5442e88d1093512ce18a86c4822b048c2ac8115005e1d1422f88df0d2a1a7c2fe8609070a258c1098bb0870b16242c5873f077615542ab855910921cdc0ef802f047a07d437b8085070a10a61ad8c13124d04560f98b770daa1d3412586f70e6e165c2ca873f077a048c48585be81eb03d408a84290b0e069427c4429842610a439b87e10c5e1d32214c26303da256c21485210ded045607a82630e821f2c39b84f903da10a43a681150e7e263c4de44298baa12ca08ac0f50e8204543e584f90e6e07b41a489df12c61d143a481230e2e11b464a869f0d2e182444488d909822cec2a3842905f216ec3f686d4834b07cc5bb40f581ea164c3e7873681eb1fac39b81a50e9a03d44ad89bc81eb1d043f58737034a1d340918115008a1d243e4856b0d2e1a7c30481ed0f7e0bcc17482630496) (ReplayFast.packedGroup 6 0x1bb422f856300ca045c26281b5114a0a5c0978ccb175a094c36c858514ce13ec0d244df87aa0fba0b2c1650dad00e60cd8038876b0f546614165876a16c41da85ad11a2284436c84ed02c90ed61da83b9087a28443688bbd048e019225ac7210e0610f221fc5e7096a10f426883b51422179c2d5443d874a0ed45b543318ac61bcc16a86df0662158c37982630ac61bcc21e88dd0b9a1b642c386f1008a1b5c2b285630de6090c195843f00c910f616a86df06e210f221fc6a3021a168a21ec5630de6159402286d7087a10fc503443d8ac61bcc16a86df038a10de1b586e486630dc41ec42d58ac61bcc2b282c509f2137c09883310aaa102421e843517020f6c0338005007a0aac16a43318aca141c08585630de613e426f8331166a04c4162820900ce173401e833b086e0b62283c331008a1b5c2b186f303ce0f644208b348a03044c23b89048663159427c84df0262158c37982c50b1e164400282ab00ce00f419882d285ab0cc416a44f98aca011436b85630de60cac35144df808a1b5c2b18a070de5131e201810e85c31624170449b86860192249ca9300c9123626f8064890b097c2ea81c0889f190c36c43ff8aca24c20f2c3bb0ba1047e22c8503064a0ca419183d109260ffc51681e5023d10ae33389da8827044c334406f874e01ba205cbdb0ef910062b687d887930e941da8a0281fb03f403243c7800e001414941018b7616441eb8100852f102c14b42ef81d611a40da83250a010b3e017887a857704140324277843e244c51b416f84360d0c43185df04ee05bc08682e505d62e3c1e4416f869e08145e5816e84ef0d0c1e38a8902c505be04c87c682c70b9417583c280df01bc1da8ca680df1f341dc8704808713242954039857622c200fc75f08ca1d5200ac2d707160ec433d4013814a1d941ba836f06ee1d6c3aa8013076227643af8163002a1da401c85e70ec6237c34a85fd174a007a01cc0a50eca0dd41b7875b06ee1d54009801f0c1a0ec42d484b9002a1da44ec875f02c62c5414c83490582230c16783f907d6104c1ea866b0d3217f44258762803f0ec458a88bb0c1a0d241b183d5155e2ff43d5886905dd00561d88b1507b2174c34882cf07d5004e052876506ee1d541b7875b06ea004c3b485bb0732163c2c88759075e242a009c0a50eca1d9c2bd836f0eb60d241bb875506ea00543a88cfb16ee0ecc32f80cb13b21d8c3af84c100260b141b183d5015a030405f804f00b22e640338759081604bc28b844880271d6c1a480a50eca140c4dd83f908be19ac3428012802b16cc3b380a50eca0dbc3ad834906ee1d541ba80150ebe121c40583b3075e1be43ac824d0b2a019413b8c8b02c212242158476802b02943b287670af60dbc3ad83770eaa0dd40b184010ec6130400a824d0df2007c43f80a50eca0dbc1ba86790e31007e06583b3014a1d942b18503007216d451883cd04a617cc1f6832d0eb2059c00f868c80731ad435c88890c0605bc29540158ece1d8c26080a50eca0dd41b7875b06ee1d540b18065002a21fc1fc850300861ad435c88890c06004e45484130a5614a4009806f0071010e3b1806503921d9c052857b0b6628c4129821304ce0d8200ac767098202943b2837506de1d6c1bb875502c608842bd85630b660d2436187190086206434a869d07221ac4301844f058a0d8c1e683d50b72094c4d38015065a1d6200ac2c5134e1d64153890b05a60d740ec80150a76026a227c5030c3110062f5865f0df22394126806504b60a042a6815b11220e3611a838d0155058e0528765089e058c22f8762823b100408e864884db09b4032447994b20192052c0a5044d0536094814c88df0e5c2cf441f8982255a1e7c1d100c90c862bd86ab0d121adc2cf85290b6a0e4419040a5814a0dcc36b435f869226ea188c9930e390b2e5cc86f883a7074c03240a58eaa029410a8b1a84c3157c2ab834d046207645528161056e0012052c7630eaa2d9c052848d0ebe295410a8b9b0ece112c2ec85df0ed215ec1fc84c1172a19ac35284130b3e0a641c88397162a1d6a11cc81f00c9065e0cb87110472098415ec5df10c509860cb82390e22087c1308217826a221c10b4261843e1c1c1b28c468473065c38882390e26087c5cd4239847e1be20cbc1970e2617c409a84c70447090c032421798de343c33f41c78b5a2ef444541978da20dd42f04193847a088a0b4c2130c5e14743b480df0f0205a411e871482d3084c31786f30bc204d45808375007d037e10981ed04b616343de820b01be064c0b48405032d037e2c687bd0456037c0cbc1ed0b1a23ec05481c30155064e54981ed04b623ec0548971015505c61e7858282df05c40b788a8825b065c0c9404b84c2071c1df804b00ca04b411c802f083e299410b8755057a13e467f82b3069634bc39c42bd812a194c003823b131e1db211cc7ad04722e3c3aa423997461edc11c85e90f6203c42628a7b06221c7c11d82cb0ed908e65f782bd0eda025c11d8754825b071c1df8065025a08e45f7885d0e4216c42c4858b085213cc3b880970476289211cc239025a071c1af88bc886706dc46b442588be1092214c5570b12162c153835a86bf0194675835f0b1a16242c58ac704761dc21afc5e9012a20fc27984a905da07bc42040f981f211e211cc239038d04b609681c684c3))) (q (q (ReplayFast.packedGroup 6 0x1a6610a8a8a8d071df411f824302de0292338c0a90e5919b65ac86410cd606b43588a9704f905be10d8571042205bc24d866d0b460436086878c8cdb19b41b482bc8cdb05bc2ec82bd0dca179433686f10de6079c1cb8aeb0af61ba426083650b3e1b7c1f187d68cdb17942f746678bca1ed22f7c5ef044505be495886f01f616640b78c9c8ccb02645e346138132043444f4599821a03ec14a45098a12080c0868294860f1624309430582ba2d120c4c55706aa32743278599060a0c1c0ae8188890b0c14184835482830d3c21e8b610ffd01960a0806482db05b4242465f930e01920b7c16f00c90c461888064867b05b419e465982da336a025c16d009509861308064870b05b41c241c7838e019232bc99b00c919260b68b768c8b32fc0324637989a019212ec25d00c9188e32280648c431d5c032461b95c201920bdc17b00c917fe2ff8064853f05b414f44f189e2019217ec2fd00c90b760b682dc8c272ef4032409f813e0192152c2a500c918364508064838305b40e0431b863601922f9c91900c9174e622806489bb137403245d182da32f22e6cc7900c906ae0d580648b7f2bfc03242b7856e01922dccb5d00c916a6359806483b30764032403b807601922d3c66500c9167640b80648b07296c032457991da01922baca1900c915be30980648adb282c03245419452019229ac9b500c914b63d28064845f08bc032452992a20192290c9a700c9145e44880648a17234c03245098a120192027c04f00c90136026806482ff05fc032415982b201920bcc17900c906fe0df806480b705b402d416182c2019227ac16d09e9136626c806489af135c03244f782da13da279c16d09e5015602a806482bb057403241c98392019208bc16d022d07760b681dc8a0f20bc0324189831201920c3c18700c9016602c806480af015c032405380a60192275c4eb00c913b62768064830b0614032418b83160192269c4d300c91396272806489c7138c03244e989d20192081c10300c903ee07d8064821b04340324111822201920e7c1cf00c9088e21e87d9100213e428388030a161ffc10d85170efa086c0f38a3b0445142e3ff8a3d0a1601942d1810d1321145e12d864317b6333454e450b8fde15ec1cb80a90e5a0d944ac87b10b3e19c42404507887a294c3ff44f9887a12d615e87fe81b7096c06d8bac887b1bb41b787d8881b090c3bd434384b62312054c0a90e1e10344008343087910fe2c985bb0ae90d0e1a1821916fa190a21ec24b0ec5103606f83438ef602a4387834303ce08f43b1434384261dec054870f048208f403288170ec50c6e20689c2815302a440887628153084c05488010636032c18a8d0a86371bb41a183750ffd02a605487d90492019421e899881530d0c3ff80a90b36084c11f877b06360f7c065842c8153084c21f80a90fb220443b184b50636290411d877a896b0d0c3ff85b3152a10b440040a9896a1dec2c980a8896b2e8c4008243087e084c43e826304f510fe37683430ffe0dd4065443d8442000c0d58bcf001110b612484298dc601921a1c3430ec615a4216870f0852218a1a1c43d0686092c40043438ad20d0a21ec70f087a2c04400443d8ad2292a216c21f110e253c00444298ffe2da42148763048a1df4126897500c910a63ff824b16d10b3e167806486871ffc2f28247047a2834032877d0b1a2f9c5de89e911f5056e0ad80648307060c0324331820a1bc2170c0270011004e00986d6857f161c2ea85c683a3142c03241c380fa1d6a0dec83700c906ee3da89d90fb9057e15582be828313b42f481d11336282a082c01914ae1bba00cc16500322cd2034c1b5160d006600c86e9069e050402586d100ca01a412386d680d30834082401982be00642d782e100d100660af80190dda17a43104019897210440a083310a4a336c671814100ca006436981b502ca119c03486970d3a22243018c6d0a5613ec0be88970de505f62d981cc82bf050403280190da603ac034816510660ea42c4815f09a2129c3768d29036a1bcc66c81cc82bf20cc2c483a902ca216c2d586f30bd21bb445281cc828301a40af86e902821bb42f484e3141616ac2c4883282bf00bc1568a9318a620ca0a0c0190ad232440af86d700d20cc420889a10ad61a7c3048141097205f436c825b134e20cc5fa417d83be08f40fa86d1010a0efc214883e82830cc400c85691922057c36b856b0d2e2224034817d0db210442b48c910da6077c4d0856b0d3e182411e81f50da202141df8429028105f620886d30b1a1ef412d81ed11f6269c4198bf5189a05f45b585a303861b5c1fb89a1181d01a603486de834b1314500415f955608341a18b868283313c478883e820b33c4555406986e2059200cc0df0db20d3c03486d700321ba4082804b03490416017810509d207245498b17030a20cc0af86a280d304d43738aaa8033037c36c80190dda17a444781a48033037c36c82130c5e1bcc2c28165026a0cc435e86db19c6117c34a869d0bfa1ac43018a71119208ec03281a5077e006412989670b7216dc03484ff0376050200cc1c904262dec5d8827b0d061e1441a86a317be00640de41a5847a1b420b2c31502ca208437985ab0b5a10f425386fe82cb0c540b2842d087e12d42d18aab041a178401081a514b20334309876e834b1b4c10686ef0dd2) (ReplayFast.packedGroup 6 0x39460782f90aa207d400886d1010e17e42fb861d022a317c036c1b3024101860cb86fb04b6006c3878017032e1bec38580d70e220f9c34b8889045607b410980df1726082c0e4812707120d8202bc5eb0a9a197a00dc077079e006c03680610df6015c37a80650df2027c28d822b042614843c98bad024e033c291807300fe0bcc0c581430a7d027e030825b0df5015e00b870b013e1be407680d70e22119c1f3869711121a7c304829b0e0e1b440a38119139601dc03086fb04b614841e7829b0e0e155c1a581d90e0a19fc27280570315046604f807700c21bec12d829b0e0e339c08c8bdf1295051e03b80610df6096c29081ed00361c54036857b002e1c2c14d870712e207ec382411982ba267204fc0770536014c383407780da018437d801704921be4032825b041a168c5558ccd0042045a030c06100db1c4c2f4829b0e0e01b42d585ad09a225a2036c7130bd20a6c3838589190e25a433040658536083c3834061847e1be414d87070486014e106825c8037098c02980170e16035c388801b0dea119c2ee83e70d2a17f410e85c707f213ec0308565085e29dc37c4061802e1c2c06b871107ce1a542fe85dd043a171c27d83ff0582268c03687050bae0cdc0ed801b0dea1a5c444829b0e0e1d4c492889909720a640f285450e26127c60282d300ee197a029c0d70e221554029850f00c220b2029c0d70e22161c38985930bba268c036870500361bd400b870b07ce1a5c444829b0e0e30142728053093e074c04f806680a713941e786571215006e02985dd0a1e2934094801a80a7075c2ee82631346053c0c785c307b6175c38280650df60a7c5c284e503a6014c0a3818a80cb019411d86f90232090c389418f8bba0c9c14785870b26164438986fb0e0a090c032c2210bba0bf403286f9047e1c4a0a7c2bf07a61c4c37d823f04860bf437c401b83ae11fc29e87790e09005e0c780170e260c0c14d8707029e005c389802f111616bc27387050696104456484b9003605b438a84b301ae1c441f3869d0c0606d423688b30a62140c192868b0e022774340802119fd053e00d863d0df208ec0a786fa831f1bec326823b003715bc00b871309d20a6c383802f092625a4202861b0b5219fa00bc0170e1e196c312859b0bc617ac12d865f0a9a056c1c68516802f196c2cd85e3002e12e432d85990cea0a6c383818515da19fc00d879c802f088406b8711002e115432d832b0c4a0f9c34e86030d2a1ac435f81910b761c542bd818e8323035c388801708aa0cac31283e7108e064438a8503064106463128576802f064438a857b08060a6c383801704be210406b871107ce1a5c353829b0e0e07ac318867f02261f4a12fc6f91316092400b829b0e0e17c42af834b0ab613c45d040178c4a0a6c38380170df2262c2ca8597195a1c140e0c3af1629005e14d8707002e1ada0c8c62503221bec4c5864b0df106462dd81c10b26064412f432b81ae1c4402285630aca1be438a832b0c622aaa2f8c4031845178e37d8aed0be1061656d815d03e232b42f181cf03091ade38086d101ae0ddc38846758ade062a2adc29b0e0e156c1a581bd0cfe186c27584d70e09196e124864d8df218f6555864d0c630a6c64f8706842f312456e420f841e085a312c0d711b61c4220fc5631191097e2dd854d0ade25f20e0c25f0b7607020a6c6a7111223d42668b24807300e40a6430b880600bc2d18beb021d05ce0b98b5a8607037c37a429b8da2035c1b7871081af08542b880d70bca1c4a06bc0d70e1618f452a85df0536176438a429b81ae1c2c34c870f053602940b784c906061bd40da82150af6214c1e68a430e020b1c18e86910e0d035e34c870f06061bd414d80a502de0c2c45287150486035c37d430b8da208541858a5506061bd414d80a502de03ac34c870f08c606d451586250d12107c2ef429b8da21a6438783030dea196c385898d0c62118c3a982150d7e060408d89fd0bbe1f5c380803705362b4a32dc63d0c630c0c11f86fb0302096c0f6813311fd166608880fd0cfd10c631888890d4e07d459d87fd0b3d0c0e10f83030bbe15c2181c1970df60c0c06f8712860710c438083030d321c3c0cb86fb0e1613043fd825b03da34ac38a8bb10cea2c72218c2c9188d0c0e10f8b2a85e70bcc4c6824909a6092c27287050b2e1a6438886d10a2e0dd42a642f38492092c34c87110da20f3c14083750bd507ee1d782e912d20d3c1c882f303f60c0c37c843101d605bc1f3871088630f9c388869902de1c3c26681b50b3e1abc355821b0c4e19bc5158b5b06171f5c38043038d7e03b41f387110d321c3c26084631882167c35786ab0c1219bc0438c0f01ca154404683730bed07ee1748969075e0d3c17986bf0d3e1a5c30481fb06160c0c387430b81da196a181c3af0d320dd438841fb8d2e1a9c1c882e912d210c4184830b06061be42cf84c104ba1c3c0fd83cf031507ee2cc81fb06b110c634b86a708611ace0038005096d167610c859c8d37096c32f41bd81fa06f2271c24b0ed1009601287688397009440441778132126c334409b8d32201c1ba81771012026c271824d0e2905de0bb85e70395026e04d876902ee2aac2d1809901f619a2271c09b0ed205dc1d98cd282ef1f7c34c8c1a8137009440481770e2a17a4410824709c616aa00dc01b0135)) (q (ReplayFast.packedGroup 6 0x972174c3a505d10e2634c8a6c84171044105401f803e05621b0c16f0b990d3604c8cb8868f079c4804337814a18b2054c0a911190cae34c8b3e8423302c108401586ee0052193c6350f410c863d986990f610b061608010860b0f5c012410b870e042a181c6ef0d321bb217ec79b0d321e5a134c26900490be61dd86368247083409142e9862a2ad2100c2e904010bde3ed83710f5109a6134852085eb09a401242f385ea0bdc20c42d9869a040216bc5db00490b5624382ad067212241a48bf911de07341e342c187662c5215fc3750dd10abe1ab8ae70a110a9e16282d2818b0314008429f802215f450f8aaa85371ba423186ec852f177c375428f841a17ac3ba4279880e03fc44d426d971e004212fc159049607e6008898f1831036606c8baf03f2339a12ec4d70c35094611f8158843b09240ac421197ca1a643d984690fe1083e1ba86f0841726dc5e2880083f715bc11741e584961f720e5c36f0dbd06be2678c2681a30e9c06841ab875a00420c4c34b0b16043a037c06f002104060f68cae81970eac00840978aba0a5c0ff802103f900561ba837b01960ecc00880150746309c04b87b5035e025c3da837506f6032c1d980110496072c00940cb812e1ed41bd81010026334c008834906aa005433d80cb1a5e32b4122876c8203025c3da80cb06f60d2408087ad1a5e0d54656854a820300541bd84110cf5032e1bd83490046194a04bc01506f60d241ba83b10cf6008c0178d2f096d00561bd834906ea0ebc17482e7020200543da80cb0026327445d8097002207ac3da824d048a03ec3b681890609032e1d7824b047e0924008876d019601640d5853b0189076e1098726802b0dec1a48375039a121400a41cd875e23ca0e2c131088506be2048245035e16543b641af84960914009876d03d22102080c37706ea16ec1ec810106f6071416381af039a0e8c1d78c26839b16ec3f283ef115e153428c85ca835f163c28a86fe82030dd41ec81cd0b760dbc0d781010aae161c2c7836303a60f1c1d787dd125e070a0e9c3eb065a193c50241cd86ea10fa0e5c1f303a607cc1ba81cd039600920e6c59b0b662aac04c863505da0bac14982950c9e07341f4836283a7004c1068b8f0022093424d41cd83ce083406d86648397004c1b783750b76070c1a481c5058e06bc15781010b1e0a9c58a83af168e0a4a0d7c5bb0731067e158826c833b018445d419787b200920cac98f0021057e2f3815f074a162c0ce88d107690646105813100cd063e605871f08ca1ca20bbc9db08ca309a0b6c699007d057e2f385bd0d32057c59f82d7140505ae1d8849c82d328141b58c2682bf1acc16b84e10d650566052876480df02bc03741038206174a0a7cc650e31051e34c8670825b025c008412b842204ac01281470c5e1cc2095c86f035e1a6433886d3028e1cc443782bd01c617942b4812d0efa16140b7812b0e5219b4406837308f5051e0b78569025a050e121877c825b2f6c42780210cc60944427412b8d3219c425c84c9098a1cc4394802f0f7504860e28024823f0d2467e411986ee1b4a08ac2ad090e06f206ec2d105b2057c5a540d78a061142068c24d0021027e0da857b099211bc04f8852819f04b4063819e817705ac124856e813f116428185670d4a1ab42fe8603023e14ba04dc02f0925014e1d284de8097091c0258010804b014c01281690e6500e6109803880a7014c0e5876880c30ecc008405d82560564467402580ba00440308807004a202404d89150fbd026e603893315510096029802480c3014c3b48061039501ce0da84c914fd01862b4806080bb01740394077842a1f5a039c0530ed21d7440380618bca2954403405d80c201cc40480530ed20114236856b0d3e1a5c3048889047a091c3c0825b11721bcc29081d90cd2002c02e87f50c42241a02ec0530ed2022c23687a30d9e03b40fa85511206105425c805d06f21f441ba82d680e7138c029c0731012014c106807704861e043218885082501ce03986f301360dd418a409b8de601cc029802f0b5a1c0c06e890680a71fd403b80730a3a1ccc379809b00a6200a03fc0cb002101de039820d122a1f7c0bb8aaa80e71bcc03982bd100d01ce403816f00e60934495880880e700440398097068d01ce57a880680cb09340b740619006026c379405381d6119c26281b500a6304453d87df0d1214ac00b856b01a20114440876903ce0a841a488bf01b9014e0da84c501d6119c6088a7b0d1214ac00b856b06de0b544f24017898a03ac34f86970c4e222409c8195097e039413c81208023004400b86f4803715bc140401185361c1c008820f0df1005e029871500221be400d870f002e1c2c06b871107ce1a7c313829b0e0e0834503811b02720972029c29b0e0e004437c8053002e1c2c00d870f098a035c388829b00221be422f83e70d3a180c34b88890d3e189c03286f5027219e44528069034a294408d84fb064a0fdc22482c50e01004606b8711002e1c2c00d870f08be0f9c34b88890d3e182414d870700c21bd43a9801104762e4c12486fb0e26163405d816d096601cc380401180221c4c312829b0e0e12cc18a83f3190e13b42d840738692042c0e6837d1395004600b80610ea61bd406b87110e16006c387845f07ce1a5c444869f0c4e182414d86fd0d7e23642608be30a8e) (ReplayFast.packedGroup 6 0x3de039875f091203dc025836f0dd103de07b84d909da276c2c580730ebe16b4184838311f6064a244c7f10d3203dc039875f0912082432c8247118e16341e08a3313b5122607b80730ebe0c1c27689db0b1616b41848383047a127223fc04f00cd11e61dc85b081ef2bf407b4305832e10fa07bc0f713b611b4039875f17ce08f43bb40f78b1616aa04fc305087d01ce03980f70e5101ce374809f0fe6122418a820d00e61fc406d81e7026a0ddc3d686dd08fe09561dc807f00a107ae23c825503d51266555812d166907f61f9812281ef079c10c80f703f912260398488813f1ba4106809e892f019c0648280891f0ef402c80c4813f01cc3f8809f06de1f5204fc48f1556027c010867d049a03ea247c48f04da1f52247c073191911c602a867c88b7066c1a3444b86ea1fc2141c95f0505048e1318122888311e4064856f0edd09fe064806683d709f413f81bf0a99027e10281fd013207ac33e4073857a112c136821b0faa01cc1f4857080e724ac3f984410e521a640b789590fde086c3c886c90af6027c23786ad0c0601cc3eb87ac889724ac03287f2888303dc437440f864a12b21f5c3f113a2030207bc10701ee19f21d1c3eb0b550d161ec826b06890c262d585ad17ba13640d589da82f715642d6404d809a0c2417f8d150315044608884eb02f5005e6718c11002e1a24034438188120ffc218428384c61094141434582b608c219bc887194105a60278055116e05a216bc06100fe15fc0628ae7046e015435442af84561dfa150c3bf0b5907962d785890a0d06be1bb876c831f0a84302817c82ef04b403082ae82d30764354410f8aae2cf41d788e681a30ddc378402582be009406887dd06920ebc1d181770f9a12c42578169021e1d9a012c15f0d3220143da836b0fba009403041778bd6007c19c876082d3057c12380610fba03460af8699191d007e0af801f0de2007c0af816900c203443ee416983ca007c2dc815f004b0a3c1238766803f07940128497061212e41c8857b0b3e1aac42388df003e05a40bb84cf031d05de61384710e4505a6184849703ca009425c83910af6167c355884711be007c0b48015196e123c0bb4169881e116c0d7401f803e0b5419c8061004a125c25c83910af6167c355884711be07942f5828f0932092c19b401f804a125c25c83910af6167c355884711be112c0f285eb003e0ce4472895c803f0c2424b802503ca12e41c8857b0b3e1aac42388df0d320a3c0b484cf081e007c31c848f068907962f581e484170b7c18b41e5874e0e8c0af820b03ca070a105c49702be03443788639051e1b5a068c36f092d009616b838101a214e4299802506720b5c4ae40d185ae0342012c2d7004a03460cb8263085d0096012848d02be14941478409058e082c06884cf061212ac0908a0487030df41c0843e8417082c3b38247074d03461478025092e133c246830901a218e43ac402585ae0c2426984df004a1104269815f092e12fc18484a7051e309c268875489bf0f9c1ed8c2689a7125c2208015086d134612583a6897f1ed41b587dc88830e8c184844109a60f1c090444182be0c2422084f689570e041be85eb087d125e0af8699100a0a3c0ac849707020e0c11f849d91f61df224bc69902be2014147815904920e220e8c54d03a1124e03f828488fb09940334447892e0ce42f5887288830b5c25584a7004910fe131843e865f15541f383db078e1102190c143100903762f480dd11021024155c263086108263be82078476056206ec321058a17a406e8209040e2b3206ec2ab0b160c842f488fd092611f42d584470a6e0372155c2ab064211f419a82c506410aae24e832108fa1ebc1628005065e0aac16844b7848e056224ec49302be1a6434983670f19124e190815f0bd22c140be43218bd20c84582832102be0e6424e84e109a2124a24ec5e90642057c34c85ab0b6216241dd849c873317a41cc449f814e23ea24eca0309270dc4613447f83fe07f40108abe864311fc3d4815f0a4a0d9c190447f88fe1a643ed815f00330dd400c4489857e1fc223fc36502bd11b61e085b088d30d2c08044658d12211c4a0419d825a06721f7c19707dd116602780c088a3025414a423782ba0eb405382368817090c126812d081511261a484850cf500960cb8024878b24dc2b840bd882610c2057c0af0789016e057805a815702bc0554011817a0042060c0c10021030e0618010817f02fc00843b9877200421dbc3b700210e9e1d38010809f013c008405580aa004204ac0950021024e0498010816302c400840c9819200421dfc3bf0021016602c8010877b0ef400843c187820042053c0a7002102d605a8010816f02dc00840b3816600421efc5b307bd0f762d983dc888716cc28f40258b8a009221fc5c9004910c62e38024885f172c01244258b76009220cc515004909ae135802484cb0994012426384c60092209c5130049104628680248813143c01243ff8bba00921f9c5d500490fae2e7802487d3176401243e78b2200921edc58f00490f662c9802487af03b4218433d8e420cf20c2c0fd0309069623181a480d3118c034411d8ace04721e9c4c508490ed61e787a6876715ec2db42f18d320bc202ec0fd00b9036e10680da875b07c427843ab880614020a4c1ed02910e6634c8c32871b05bc631425d880a)))) (q (q (ReplayFast.packedGroup 6 0x1ffc1e780b08247085401f404d829a02d400b86d70496098c11f86d907b203dc0f683450246073c02780c905ca08bc02686e50f3203120a9c6a71112331a0a6c0b5002e056412586ef07d208a20a1c24b0dad03ae17a80eb04f5048e1198231014e05845b540eb85ea03240b140dd847e1e6205ac017003a02d40b781fd100a0dd405a81fd0de102f602c830e816b037405a80bd0de20dd400e40dd816a02f40ba8a55100902f600b83f311020c1c0e382f9160a0014003829505220c4c1ac40b5816a1f74542801c816b007459a801711020fcc05a87db074613b426c8541140a0df421f40b5803a0da4082406d8ade02f2019c1ab1409005e075801700e6007406e80b5003a005c036820e802f048c126801704da005c019814307d2098c665812f18ce2aaa0a1c0dd003a048c039859b01d6118c00b803300fa0e5c0a686870506054c0a14123824605d61f483f31009037600b80dd032e05d421e8207849a09b20cbc01702ea07f4400417587fe048a06ec01701ba1ffc09cc3e910c5037606e859b00661a641ff840902a60c82091c123002d037600b803302060fcc06e88630ffd040e4028699100103ae00e80eb05b600cc00b8263068d03ae00b8033050a04ac42b803e802f005c00940b588ce03ac60885470d120f9468b4017848e04e40228073016a00cc0818467049208ec3bf83d905ea0e0400b880082a70f64184410382720924398864902061dfa09cc247016a22041f9801d05422cd205ac15900da112c1f482070efa085413240498b360122036c03301ba22041f9819680932fdc2d64033803a01cc09c8033009203ac2e0820e809300cc09c801d009209341074049803a00cc05a83750da60d9c372812d16de1972019c139016a0074039827d063e03ac229841307d21e6c377880517e61ffc602824d036a19cc33786170c4e1aac3448243072601a421985310efa13f419182f500da0b8c0a9861102ea00cc0244413824602d218fc123050b0fa401f427d816a068e1ff8122817b09f405e8284827307f405a40bd819211f205ac073016a02f409c801282070bd410981028273104c124823b0efe091c40088e5016102f605a8019003902d60398159063e02d422580bd172619cc313823b02722fc43be40bd8d32205205ac159048e22041f98159016a1a640cb40b591020fcc05e852504761df415581ed034602d205ec88107e61ffc05e8263055610442a485b10a72125a18fc159063e10ac217c2490e6110ae18f872f07d21a644408197832e0aaa18fc159007e0fa410f880f04cb0f6417a831f061102c61ff82f50162125a05ec88107e6099405e432b8b560bc40d5832a825704ac3974413898a26b21d1c88107451036276842a87d70bd41f543ef8b5616b40d58a2687d7029c11943059642105a17fc0a714050a0e27d840900d2088a0f8c07307f21e3c20a41d387720faa00ec01d1102109418241978b562f7425384f2815315a4039845f01510076141801c827b274422c401d896207c400e8425032e10fc1f383db0f9a0dbc3ee83af03a6005200ec425027a007409182490e310076039813d096207c4212843104c6065c217843f07ce0f6c20684130a9a0fbc00a82ff00391036212843f07b21034218c0eb084a09245ea8689048601a427d826308620f64091875085ff0bfc19c87c4827b109413181230ade11c4122813d07b2145c25444b182ca12c4212824902461b5a258c165084a048c36b8263095f15bc256c24b08e301fc140441987b61064218413d83261d42036c3d918ad00de01b8a2b00da04f20f8c47103e2201424284ab884a048a254c54d05011216125815888e31094091801b02b207c4225c2491009006e03f842504c6006a056c0ad0c2a062a220c16f0ddd0d5e030812d06ad0d161a280668857136439143d785461d52135c88104d505960b286f082c7058c03343c58aa20f5a1e1c3b90b5909ae55486c481ef0f641c140b187b209ac05e407381ee1fcc039875f049602c2133c21304b60afc133854c8623177c585428384260a0c13184250426153409389b1060907c610a83c48207099c03380c903aa09ea058c0b100e61d7c07b82490fe502d617a8230816303dc3f980730ebe2eec081842b03e209cc064806702b608d405a80b1117507c621581f108e2032c1de89db046f16540b087bc83e310ac0f8815d046e155c2cb859513b601642b78485030d040e039875f01ee1fcc0818bba84530854220410384520324033856f085603dc03988b702b608d405380b30162061c08187bd062214842ab852d09dd040e08185290cf908a611486e90b06112a0b1c3d903b2056c1a28235016a02cc058878517be060a008c04f018a004405383c30a6a01340ae8162885708a43ea83690dd108a607b87f300e61d7c1148bba857f07243f4422984520afc3ea806100fe11c40ae81d902ce155c2cb89db085615bc02c8449030d11c623880950cf908a615f87d500c203dc3f9807f00e61d7c5dd88b7095208a422c42bf80fe0afc07b87f300e607ec3af447188e20312254c04f08b203140538095075a19f215fc7f10bbe1fc403f858281ef03dc2f287f1057e0c5224ec3bf069222ec0be80950b162f04175419b84a629140cd44898952129c3fc438383e208da060c0a708b2030445b817f82fe08d2184c2f50861) (q (ReplayFast.packedGroup 6 0x1cc41c583151536036c12a404180d6003c04b87b503ce059403c87dd069a0d241ab81db01e603340ea833b0082327404183af00b5025e03585e080f30dbc034406b80d2083c00c8068801f01a400782a3003a005c034856300e60dac0358c110c0e1a2419281a480d701cc00e806901e20dac05c400f802e0074034807300f2003c035867900d20dbc36b406b801e1c643b380790bc1003e03c801d002e01a429280a90ac601cc26280f1012e06d46088c2f0c0e1a2434f869706de0694313888905e625141e9806b001e183a04bc09700e603c400e80690173131453d823b00960abc398409780f205d40344079803a005c0398097114a02e43b3875500f21d6c24e80d5869205f41d48b1100460c4a05cc07300d2007400b81b50a4a02a42b184c5182230bc344869f0d2e10cc0d2862711120c8c4a282cd07a5025e03480970eaa1ed40e5804a812f01a404b83750dad025e00e806900e613140788a7b00f2012c0d1407986ce01a603480b9002e086c04b801d00e601e4452813504861df4427818117b6008409781168173087403cc069044e02e403c80d501af0dcc37840d5925601a203cc0690172086c03c86670ae102e600e809700e6056406a834f0172012c17786f081ab007404b807302b202e414e804b0fb902e6034807914d1025e0348017003a025c09580b90af603542ef885702e61ac451882530c8d035605c809700d2086c20580b9012e04ac034821b003a01cc06a8461064a0d94363807d03ce035c2418347025209c45a78a0e81af007400b857b00e61314281856702e62cc442886b1036206dc12183d104b228c206ac01d002e02e42bd8097025601a410d807900e613143d4846f0d4a17f435881e71762094c51888e28173025c03482bd012e04ac034821b11c6005c03c809700d2086c09580b901aa007403984c5163a1a142b883490bca26ec0758c1c81ab27b41a686528173025c095806900f2058c05c89ed10de041c32940b9803a025c0958069064a02e442b85e5178502e6039801d098a035c00b4097843a01a4113806902b201e400b801d00e6048c04b87310f6a0c945ce88e2812f01a403ac123173501a6034807504861df404b8159041a2aac2d18bad01aa32c204bc24900eb01a403c880500ea0c541d884490b6101d603c85110f6501a603c87b3003a149400b8073098a1f6c04b857b06ca09240ac803f026a229405c8243094619bc3be824d0d561a2403f859f00d20e4427d820d175a096c077813104f6319c03380750189025e03c87b3003a01cc3ed803f053a0db40b2407980f2093404b8017003a050403988a5028a091c03c416396c601f20a0c097044e025c0a08481024620340d14141812e048c0a081d302b1050600b856700e6007422683f90a060b245c981631739025e03c824d002e20140a081a70716071c1068097031205f20d3c0791536050625b8079802e00740398141034e01e418881d7114a0a5a0ebc12b043901e600b81a700fe050400e852500e6075c01f8135114a090c3be81fd175a096c097813104f6319c0ee8079040a0cec5ef82a683fb08340eb417380e6007422680170a0619ac342817283af08740a041a7834e007400b814100e6075c4528249028b05140ac41d7834e050410e821b03a7244c09541a7828229d4124826d02b105060a08227028201fc4028315077211e42d688d1182e0cb418681d283331fe42448445034e110a0a0c19904da005c00e807303ae050445280768283005c0eb8159008a0074164807303fa2e7428183f9089a26540a08b9283fb1f5c375821f0bca1cc20ebc0730332005c00e8805007e229424e4199802e00740398331185a075c5b181991441075e1b48330838f01cc00b801d114a00fa0d1c87f0e61058e4ca814186520c8c33581b10bfa1ac4425802b18ea05c416180258ca21954235843b0b020f44541401d828209340b1801d004a09b427c41978bd601fc03083f482db17ac10c81d709250506012814102c610f440083b1062a0cf20b1c025051e00720a0c025003a040c0af84b481d7086419b8bda804b0094075824d066103ae075802586ea0092075c01d01d60d9c012c141049a009400e87ff04362da42b84141803a00940a0859b04da088a0a0c7ff043607cc081814116d2070c150812d12690096012824d0d3200740b1826d0fb5058e0b6801d002e00942bd8073099a1a6423783650d561ecc3378c05053d009600e8103073217a454d82f10d320cac2c48548803b004c1238013049200740b1802510020c5423c843d0476000a012c16500fe057c01285eb07ea2b2a0bac36f02c9058e1b3804b041d03de28d873081c7095c031401d82b2091c0ac8249003901b63ff83990fb500765b081030ffe0074104404d88021f6a00ec5e90b1a0caa00bc06d003a0dd400b804d016b0d842d1406d802e013403980b5003a01b407b844103461bb459a81e70736151c12280e30db2080c1ec82f503b22e1a07bc0b500da005c02687870da631ac122844e81d709b4372406d802e0134220849900390136009804d049602d2026c04d003a0dd403640b3816608d2036c017009a02d400e80f700da0fa41b4823f0fb61df42b780ea829b025434940f7809a02d400b801d06d208fc3be821501ee0f643ed81ed04d20fac1a28a0301921a4c04a848e8163) (ReplayFast.packedGroup 6 0x237c34a86b1007601fc00785e1057e099c0b2877f03362b2a03cc079021501ee00781c918d60afc4b3804f015a116203cc07906d60dbc36986bd0dbe01ec22d4079801e00ec03c87310b7e086463040798772041a01dc031007601f43ad809100e601e401d803100fa1d6c00b824b0fba057c3ec89af0d2e222434f86090326003c076846703ea154412d84150a4212e40b583ca80fb00ec018807d062a1f742f587d9002e158c03982450ee607a4116807908ce30bc34e86030d2a17f406788190722003c106810f019901e601d803100f21f740078725048a099c3b94079806200ec2f08724807700c406380e902ea01cc03c8467007503362bc80cd0321043e12d8273001903a6147843c80f3043c0ba800f018e0dbc369878700f203a2087c03105bd042e147867081d319c407481d10352111a083c31505d20f2c0bd859d0819038e1258012818f0dbc0a1817480f301cc22f803a80eb13ec322403b802e1a8403940318062038c03c815900fe003c030803b018e08fc3be8075012a096c29081070706127c14a8c0081c700c400780f701c6056201dc031001e00ec0ac80f782de2aac106849b196100ee018800f01c6018403f803b01de08a43ff83cf0502096c4b3833f027a0fc2077c5df0f8500ee07180450076084400b80c70af600c40398525098208fc3be80ef11b200b6281866b0cde2e343588689005a1862077c00f04b6148403f8061007604d411384a301de123c17f80be81df003c12d8521002e05340ae80ef046a110c05b8449037e061a071c24b018f003c01882270117201418a80f68063022c018800f00262aac106828f0936326a05cc5950759022e04580310076031c05c40cf80e6119c00b850314f604dc2f640c780e6130400b8467001e20641c88013041a184c24d8504817300c4007801501471b5c555820d09362e1a045c031001e015c0674079801e05da02bc20d0b4607ac18a8a8c8063003c01880570496018403f808b032e009c03c809505c1022e018824b047e003c02b83b501161bb436c85eb04b611c2045c00f076a06bc12d84710bd60ddc3d84057807601cc233801711be1a5c444857b01da13041e28c0e806300c406f838b1002065c06f8031001e0e2c400819304b6015c087851680630594039803b01da119c0078017135e1a5434f86970c761ac430486271112021c1448a7901be00c41c5806100fe1b34045877f0b0a077c20f81f5011a02141ae80bf0532028c20b887907fa2a8431585fb027e038c112408b80c20e2c12d82d70a4203c4083838280630b24039803b002e26bc34f8609010e1a5c44486270d2a1ac407684670ac60d3c045823d071607d4366854f0aa207846078417098617dc0188ad90366149c2db85b5018e096203ac9f3070601e201dc03b001e053c05c803b001e01d4398823f04961c6c030807f04b61484083838300f2025433141078aae165c60040b9817200ec040c0150da501d618a83b1160a10342d8403b81020c4401f800f00ea03ac632803b002501e6062835d00aa0a4203ac07900e6005c00781c9010201d40678ce50d2a1ac41c580eb03261dfc109819b00fe09ea03ac38b00e9020604080b881ef0ec454040818102037a079cb3d02d103c604a86a881d7003c13340df802a0592067c767062a0ec45828ac50b61020604080b880e305bc03840b9844e00fa040c081001e08e204bcae717fa2c52040c013001e099c01d407b80e6005c2b18ce30d3a180c34a86b10bfa117c260857b001e0fe42818543019e2a0a01dc079002e158c0398ce30d2a130422f8819072208fc040824b001e01fc10982bf0252259c01d813d07da01ec285876a8103005c2bd835f00e501e633885eb001e0f3c03c808118ca1c64125823f12ca11c2040c51b0ce101e6338815f01ed01d62df8219066d01a659a803c80b725b4021c3dd06c500f644e803d0b36003c01f816f028e087c0ac804300b601a41158c1e80d301cc23080450982005c2cd8503163a1a1460f85fd0cee2eb202dc043176e1ea2021c36904ed00f601e872f00ea1cc201ec03f007a2a1a020c27f057d00ce1e08032807b003c0b7803d02b2037c21c403d801e00ae2f28228804b019c0ad8234803b01cc1fc80170a062d64320866b0cde17f43588689109631d4015818d02e2232c161832306520092007c069003a010c03980170ac6003c1a78607001e01e40398069003a005c02188a506e20dd436f817d0216063a007c0790086003c00e852500d2005c2b1807300b60104372836b012e005c00e852500e601a4007807900b601fc1218043114a1b7c36c82c5041a2eb412d812f026209ec3518067012600f4040820517be0b4a04bc24d001d010e0348043023201e405c82190086003c0348371049a025a05cc06900860ddc21b4043801e01e41038042812f04b45c18356808701e40348adf00861ea422d8219002e0074039800f0af62e540b940438432005c00e852500d2003c02d8097049a01fc121804304561db204bc219001e093403f845b0087005c007857b003a01a429280a900e6131428183f902e61ac4518825304f606b40218ab90d0e0d4c5d44079801e01ae124801280b7166c2b4836707be01f2007c00f00d201ac1bb8164801f007400b80690ac601cc035800f02ca01061b78606801f01ac00780410e3e))) (q (q (ReplayFast.packedGroup 6 0xac365803f08c62354018803516b203843358673036606e42fe86b10c120474538808d010e027201ac07307f2118c02281df002e000425c85af0aae00f45388034807b1aec35a8609111201340fa403580e612ec26180170a06118c2c2800111922a0c0b88bd7145a286c2978035179a1a3a018c07d001e000c015805101ee00fc00f807308c60efc54086cb02b2011401681df002e161401d8001001600f425c84dd0b420de41a58bc1029a23a414c8b3b0cd619cc33786b10c12189c3448a71119202340438031184a17e403183fd051900f6007807d000600ac02883bf0b5e305c02c803f026a00b4110801f0a4a000400b849d007901360428304807b128c2b785af0b12155431181c503c9007e0078051077e15b4005806d0bca007a016c3bf0efa28342c688c717ea0e0c26e814d0182029c139817f018500a609682ca800700ec0058001001e005c039807d00061f74402810301ee1a640528045005a1cc423180ed005200f40f8866f0d122c7400e403d80e600a41fc800f00fa002c00187dd01ee2014052803b020600b439880ed08c6005c10a84b9007a055c2c281df06922e54319866b03ea105c0428860807b096c03c852112d100b600082151226300a014c07d0006201401d800100ee300a001c07d007a01c4001807308a6005c2b3857b0016003c36387db009a05bc05284c111b208fc014400380e600f40388453002e159c2bd807d001e03dc0ac80030982236411f802c800701f400780f702b208fc3be83b504b601a434c82150006015413d4069801e03dc3ff825f0712096c29080550ffe01a41e7814d02ba08d405b818680e3000400b807d0076003c04780f702b20dcc11f877d00e2085403b857303022d3421a834905b2010a038c001002e01c43d9408f8016003c3ed816f014a085411f877d030204c413f80ba80e3097c0be403d8002005c2bd807300fa00fc0918147098200f42cf83e3011e000201ec07300fa00fc0a384c1001e000401e8071014a011400b857b0122113428183e0812301f401f80010246023e01d837308f615ca03ec03b00f70dd4000407980fa0154062856f01e205740c3406980a6123c0658a0280ab03242b788b700ce056c05981868077041402a86f1001e00ec09687b90f3100ee0078aab0dae08fc36c825b0a4200ec064856f00ce145c0ad85570b2e14b45b5405580161b92028c59b0016003c3ed8b630a820c1c019403b806e123c05f80a716d500de1de80cb16d500c630e841d006a06e4069401f860e0fbc2c58a2708da1f12005c00106d20414378800106d201cc005800f003e05bc05280ed0d3215a40008397002e15ec181829b06ca130462086df08de054c14c86ab0d0e19bc46c8c0f09020fdc45582c509f63314168401f80020d9c539800080170d3c03480018062002c00087db001e00ea005c00f003e014401b8001003e01fc00786ef007e01e412d800b00aa056446a808f00f603bc32f87fe80f7005c2bd80730982167c35786ab0c1219bc66f81f480ab01542ff400b802e00c4000807904b6088401f86cb0f3600dc2bd859b003e01fc007807307220e541ce8053010a0e340ac88d50ade0a042f580ef06a60d445f98463167619cc30481f50aa201ec00580a080f701cc2318017082a19bc344866b008a1ac42a981e103c6125427f861880f3000401b877d04a2000400780b480ab01fc0f4838d00a60edc1d38a030b2a0584118836104de0812029c0c5017e016402a80a7140602e43494037801e007c01b80518bbe08a201bc00f000201fc402831508f2014c26e401f806e000400f8485002e000412d81ed073e003c03985ff041a03bc5d6811b16a6033201bc001001e007c01b803b8bbe08540f54037900a0c542c6807904b61ef42a682810a4205e41e483ca803f00043be82450002003c0c9815902de201418a830707922a02000c07300f6119c01d8031003e01fc3c586c7002e003c37280a9015a1f7446f86950d3e1a5c34e85fd0c12189c444860300a21f641168819019e03941c8809101da021c59d8c0f05f6154404680010bee187c01b40918eb6031c25e8090818f070c3ad80fb02ba0e0c199864300b209d40c140ad862a0ee446840a980e601ec233803b0062007c03f80170ee602a43ee800d047e0e440e188190bd608b2054c07f0772003203dc01f00621c94075807a8123031402a878c80f700c400f87250bc21f743b986010062007c39280910bc21f7401d807f002e05b40548819072201ea048c01f006217843ee851b0459007e00f8091006210f4028c03b00fe003c2f5869a803f02440ba801700e6014423388df0d2a1ac401d807f001e158c018800d087a007c1e785eb08e2094c2d283b2812305d400b857b00e6014423388df0d2e1a9c265869d0c062224423803b00fe00c42608819190603941c88395015a0c040078091049d02b634b888908ce0d4c59d4091801e005c039862909160fec27f84a50742055203ec05901e501e62c6851680a3014401d807f001e01e403e8671054a146c38c407d802e014401d807f001e01e4039845f11be1a54358807d03f61c6203ec051002e00ec03f800f00f20afc13384290ea2066c1b5875480a300ec03f80510ce2057c2f585f50e61014601d807f001e00c403e873107720f2c20680c100a101f600b807308be) (ReplayFast.packedGroup 6 0x2b4002401180062b5c0718037002601dc124801a8003073c00080a1002100360478017001900de0248003006e12fc12583d6806f012403b80e30ece30e412d80e101d2091c01b852101a604c422187f8809301dc001807f00be012400984bf000602742168068813b000c60f404980060b7c007c7dd0eb609243ad819504b601fc0078521140a012402c856f018a02164e6818a80bf01dc03f887f00be0214009800302ea01a631c800d0e55017e04e817500fe017c12481fa80bf065412d81ed01c201a441e8759006a0cb402f409d80061f743ad8249011f065412d800f0a4228140248035065a02f2042c00300f901de0018b3480d3038407488c3066a1a3403b806880fb307c3ad4071805e01c40d0406f80a2091c18a8be711a20e940474051862a00bc1e1404b862a045a024c3a7076e01bc31c8a04801f01cc042800f140900de2f58339079e00f42a2400f874e003a012c37f015d007e0798548802f18e4497400f814e030406488b70049002e01780168007000c003c0c716cd000e1a7800b0006003c0f983f3024a09ac00384b70091003e005800304d6001c0078158802f01c403e8c96800f0064001c003002e2014124800b01d20144074810f1842001c2b083d91831005e00180170de2092400b86f1000603a409f800b01d2043c04e80070ac2092c1ed83e701ba00dc05a835a802f012c00181f30016098c00b8375003e109420c80b503820b7407d404b8006002c1318375003e109420c804b00e612bc3e6404b816a033400180e9021e1aa405a80cd021e0a5411f809d0ac20f643b5400786960a54054812f01fa0c6c003400b869e002c08280cf013e048c3d981590096022e2cd83730115033e00580cf0032002a007c02f069204f2005c00300162014124800b000620140748051001603a4087800f01fa1a4a007c00b100a003c0014051822611a460c400f983203a4028810f1842003a005c00301aa002c37882490496018406e88ba8017035400180e9001609241bb87b501ee038409581988017002c00a413f80e6021411f8b6b08d21b6206ac00301aa00aa036c06d012a252a04ec60b03da014411f809c81ab0dd43788249001501260178048813f00c407b80d5013e0d2c47480d901e904961f98116819f00bc259402b802a144436f4003800602940638a3c8007004c015880503ce083408580cf04c6332c09780030211033e067810901d203dc0708198819f033c084c0150de1033e067812502121aa2088c1e7041a0934085400383ce000c07b8109052a04f419383db09e900ae015801280030444000413d898e000209bcd1b000104ce0e68000825b0974000412b85aa0002094c19f0001049613c800082470c2c000411f842e000208ec11f0001045608a800080bb0174000411b8576000208cc4e90001045e1678000822727e4000410f8c36000207ec0fd000104360dd80008137026c000410b95d60002084c3ab0001041e3908000820734bc00040ff84c2000207dc385000103e607c800081eb03d400040f78fce0002079c703000100be017800081df121c00040ed8e7a0002075c709000103a6201800081cb1f8c00040e188ee000206ac6810001034e31f8000819f11cc00040cd837a0002063c4750001030e3a38000817f2b6c00040bb8836000205cca63000102de4138000816b0acc00040b393b20002056c2b7000102ae2d480008153169c00040a3910a000204fcb410001027658c80008123290c000408f94460002046caa70001021e4ef8000810b135c000407d89aa000203dc113000101e607f800080ef0ac4000407389d60002038c4e7000101b615c800080d31084000406388460002028c427000101362038000808b1014000403d891a000201dc4db000100e60848000806b0aa40004031855a0002016c491000100ae00081e7041a081c575401f884a0f9c04f401d84861d4200bc0390001003e00084030c3606146568b6c8017000420187e708ee18340cc40038002100c239840904020cbc4204001803e002c00087db042a000c5cd87dc8007003c005801f00021f6c0b7803101490006000801f002e00d400780f702b204d40018193042a000c12d8181068604cc2cb80ab0469000600f80010dde0dcc3d98017003e00ac402800b00da0b240008073006a114c00f800f01ee056407680450006007425c803b032500ae00f800f01ee00c40ac4017801e000400b8077005a17940158105160a0c1c1b98c26805b007c00b8077001e03dc0ac8003005a007c00780f702b2000c000824b1805005e00f86ef003e003c07b815900060004125880506e6005c3d9403b801e07b412d858d17ea14840ec82f90249005e007801f002e03dc00180d5000100d600f800f01ee0564001803f024600d45cd824b0002005c3988913058e0d2402d804305ce19ea01ac01f007e003c07b81590ff600c439885e500562c1418387228063092c001402b801e13b41dd8920803f007c0008019005500b612586f08057000c000824b041d007e005800f003e1d6c10685a30936043200fc00f00f6028a001c00b001e005c039800305161e2c03e879b05fa007c3cf84c1005611344258829190500ae36d800100ee0dcc3c1401f877e17942f98575050d000e0078001002e01cc01d800300fa014400f83bf01ee00b40ac81df008a)) (q (ReplayFast.packedGroup 6 0x1c00285e501ae199a001c0070ad2000400180db0d05000e003800300ca0002001c0030b3600040f3820d0216001413685ef10de2bd405184c900f612f418e8652800f00ac00d80018002001c1f48a54800f0004113800700120ad41b9800780020294002800704921ed43338247005e001400640078002001410a80a5000e1ed4125823f02ae096c0ca8579006601cc02a400d8b5a03cc5ee81ab184d00260018001000a0b1c10a8691069215cc021805b070e025c05d40078bca045a000c00902b200040038805001e012a003c00902b20004124800704960092003c24b000a15bc003400980120004002800c801f091c028400d80060b1c090820a8013000400280df0006002422e88df0d2a1ac42bd8001001a2a0c009824b04920f34292801100fe166c0fd800f183d0036009824900260024000800d0032000c22e88df0d2a1ac42bd85650bd60f3c256803d0bd6094c4b385b7067e01d2006c013000200143d885eb079e001411f876d04b612b2004c01300020024123800500a2082c2178051069201840118505049208ec487877e8013004c000804b001a002400680010096004c125823d04ce1dfa006c001002600140068080802301fc002834900c2001c09983ed039e0c62006c04b000a07240038109039201fc002822f062d001e00182c70692018409980230a0a02ac32783d50d21000601581590002001c09282470021001e001802b0dde001c00287b308ae05640008805007e003426481b501ce103a006c003000a00fc1258525026a128460c8263000a0f640f681950a2e14840ec8345002e09fc2b7804f008e0b941a08082800f000400f802f07e6001c3ff803b0b55001e00f800107e60034092802f003a00ec09b8be7020a0aac21f841106fa001c09b875907760dbc3ad401f805620140ac824b005605644028249005600040ac880501623062004c24b0e610006000800500120d943d9401986ee1bb2004c3670003001417b8001005e001401586ef0f66022c5da84b702060efc00f4007847a0082000c003000e1f743ad800504960b1c124807d04b606542908a0500e6015400085570085001e00180050032001c29284a1002600ac4028bb504960014124800903f2044a004c003058e00a402d801e800f004c00480070895007e0a6801e800f0014003824901a100260098005005a2004125802700060b1c1a4805b00da0022016c013005620141258031029a007c1de80cb005a280a019c0050eda08dc613402b800a00aa018c03d079e07bc07e805d08fe062a016c12d05d900a602680fd00c5007e03687388033001409a802b007d001e12487b4800b001c52b8004801b00bc2d685ab03560232002c007001a014418a80710032007c17480f3000a2afc5554021848e1d4200fc00d000e012c028806f006d00661c58006801b003400c801a801b001c0068011003212dc0924019966a001c00c8031005e0d24059811d114602dc06c808680330064003401d848e1d8a008c3f3005e0a8400f8bdd0b5a03cc0d5803306de2daa006c00d000e04146168b35001b001c018802f069202cc08e83a90776016c02283c70ac202dc0108b48800f00441138011000e12ac00686f1100a2b540018007001a201400880310256007440087310a06115402b811f036a02643548079017e12e4232852a800f0034378880515aa00343b38011000e03bc11e877f048e096c29087cd075e02ca00ec219003900460088028803b00e407c801d0aaa1574044402997da003600381110019007601c80ec801b038c003c011000e003400d819d041a168c55580a300f604ec25e400d800e003440281590492056400e80259832096c012400d800e0034378836f005a1f72006c007005201ac03f801303f6007403f800c8053001c0098249005100b601882c0805301fc016801d03f61c9200ec03100c204541ae845106a9001e003801d06ce006a00ec029003a1f02016c02d0392046c109814b02a2049c4b38040805300a400e821d100900a6003834f003a096c0ca85210226280c02a80350002155409480cd0d2500761b3800783ee09b4164801d0ece001c11d877f04b60474078816712d20432003c0310592001c06680cb02190076014801d0492012200ec049003a096c0ca81670eb20ef405940498062033406580b2805301241248028809300a411f811d012a0a5417282eb0ed60a4c02181ed04d20f6464b402980520472022c5550aba011464b400781e20472001c0070005004610a80908007000c008801b8172168a001c0030092004425b40038006014400d401f803e041a024c01b0096000e001801114e9006e008880502b209240088159100a0e3c0088159100a092c00888050006056400d8c19004b01fc0ca85210226280c1db80590ade0214029401b8022006c3d9800306ca1f6a000c5170002019a00dc011100a00440ac82490036155c0088c19002203a408081490226030c501401b8022056400d823f0efa096c074856101c21ef43fc80d30ba203fa00dc1ed1831004600d81230021006e00d801100060dec082401b8022006c0128247002500de12382410ea1009607580e1000603a408c804b0136039409480250c1603d200dc01100062cd4028401180360044001811115ad006e00881e7000608340ff80a301261a8c1b7878c802f) (ReplayFast.packedGroup 2 0xa000c0b280050006000415e8009000e000c00081e7005e16ac174800a8013000c00082bd000a0c54003c009100900160018001057a00040f3820d021609340008005003609b410540038006000409c80068013001400a40038002083400385710006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446697 : (runProg 6 (evenMask 217) (s2446697,get4 s2446697 0) p2446697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h64 h75 h91 h96 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446697 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4163,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1338 u122 122),(R u57 Z2503 57),Z3325⟩,⟨(R u71 Z370 71),(R u96 (R Z1656 u94 94) 96),Z2681,Z3823⟩,⟨Z901,(R u101 Z1934 101),Z2810,Z3968⟩,⟨Z1115,(R u101 Z2310 101),(R u57 Z3116 57),Z4064⟩⟩,⟨⟨(R u65 Z69 65),Z1447,(R Z2588 u122 122),Z3506⟩,⟨(R (R Z490 u73 73) u76 76),Z1729,Z2698,Z3866⟩,⟨(R Z943 u27 27),Z2011,Z2857,Z3988⟩,⟨(R u71 Z1169 71),Z2351,Z3186,Z4100⟩⟩,⟨⟨Z186,(R u30 Z1508 30),(R Z2641 u123 123),Z3603⟩,⟨(R Z702 u94 94),Z1765,Z2764,Z3901⟩,⟨(R Z996 u28 28),Z2058,Z2909,Z4008⟩,⟨Z1212,Z2375,Z3246,Z4121⟩⟩,⟨⟨(R u7 Z316 7),(R u96 (R u91 Z1584 91) 96),Z2659,Z3696⟩,⟨Z859,(R u37 Z1880 37),Z2793,(R Z3949 u76 76)⟩,⟨Z1058,(R u107 (R u75 Z2214 75) 107),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4029⟩,⟨(R u57 Z1244 57),(R u44 Z2436 44),Z3301,Z4147⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4167,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u91 (R u75 Z1384 75) 91),(R u121 Z2525 121),Z3339⟩,⟨Z450,(R u37 (R u1 Z1666 1) 37),Z2685,Z3828⟩,⟨Z905,(R u101 Z1939 101),Z2832,Z3973⟩,⟨(R Z1127 u94 94),(R u101 Z2317 101),(R u121 Z3136 121),Z4083⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1489,(R Z2593 u122 122),Z3522⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1750,(R u101 Z2732 101),Z3875⟩,⟨(R u91 Z952 91),Z2031,(R Z2880 u64 64),Z3993⟩,⟨(R u71 Z1175 71),Z2361,(R Z3205 u122 122),Z4105⟩⟩,⟨⟨(R Z269 u5 5),(R u30 Z1518 30),(R Z2646 u123 123),Z3632⟩,⟨(R u96 Z798 96),Z1818,Z2768,Z3927⟩,⟨Z1017,(R u121 (R u107 Z2093 107) 121),(R u57 Z2920 57),Z4013⟩,⟨(R u96 Z1219 96),Z2379,(R Z3260 u123 123),Z4127⟩⟩,⟨⟨Z334,(R u91 Z1592 91),Z2663,Z3756⟩,⟨Z876,(R u101 Z1892 101),Z2797,(R Z3954 u76 76)⟩,⟨(R Z1072 u69 69),(R u44 Z2236 44),Z3052,Z4033⟩,⟨(R u121 Z1268 121),Z2464,(R u96 Z3305 96),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1424 91),Z2541,Z3380⟩,⟨Z459,(R u101 (R u65 Z1692 65) 101),Z2689,Z3833⟩,⟨Z909,(R u37 (R u7 Z1962 7) 37),Z2839,Z3977⟩,⟨(R u7 Z1139 7),Z2329,(R u121 Z3143 121),Z4091⟩⟩,⟨⟨Z153,(R Z1495 u94 94),Z2618,Z3545⟩,⟨Z679,Z1754,(R u101 Z2740 101),Z3880⟩,⟨(R u91 Z961 91),Z2050,(R Z2885 u64 64),Z3997⟩,⟨Z1186,Z2367,(R (R Z3210 u94 94) u122 122),Z4110⟩⟩,⟨⟨Z288,(R (R u30 Z1524 30) u32 32),Z2650,Z3644⟩,⟨Z811,(R Z1865 u108 108),Z2781,(R Z3939 u76 76)⟩,⟨Z1022,(R u44 Z2118 44),(R u57 Z2927 57),Z4018⟩,⟨(R u96 Z1223 96),Z2392,Z3292,Z4131⟩⟩,⟨⟨(R u71 Z361 71),(R u96 Z1641 96),Z2667,Z3780⟩,⟨Z882,(R u101 (R Z1904 u69 69) 101),Z2801,(R Z3958 u76 76)⟩,⟨(R u30 Z1091 30),(R u44 Z2240 44),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4055⟩,⟨(R u121 Z1279 121),Z2485,(R u96 Z3309 96),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 Z1431 96),(R Z2567 u58 58),Z3386⟩,⟨Z486,Z1712,Z2693,Z3860⟩,⟨Z914,(R u101 (R u71 Z1988 71) 101),Z2850,Z3981⟩,⟨(R u71 Z1161 71),Z2343,Z3155,Z4096⟩⟩,⟨⟨Z163,Z1499,Z2630,Z3570⟩,⟨Z685,Z1758,Z2753,Z3884⟩,⟨(R Z992 u28 28),Z2054,Z2889,Z4004⟩,⟨Z1201,Z2371,(R Z3234 u64 64),Z4114⟩⟩,⟨⟨Z293,(R (R Z1574 u27 27) u32 32),Z2654,Z3665⟩,⟨(R u65 Z845 65),(R Z1869 u108 108),Z2788,(R Z3944 u76 76)⟩,⟨Z1050,(R (R Z2167 u108 108) u122 122),(R u121 Z2941 121),Z4024⟩,⟨Z1227,(R u107 Z2414 107),(R u96 Z3297 96),Z4136⟩⟩,⟨⟨(R u71 Z366 71),(R u96 Z1652 96),Z2677,Z3787⟩,⟨Z894,(R u37 Z1910 37),Z2805,Z3962⟩,⟨Z1106,Z2276,Z3105,Z4060⟩,⟨Z1322,(R u57 Z2490 57),Z3319,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4164,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1339 u94 94) u122 122),(R u121 Z2516 121),Z3327⟩,⟨Z386,(R u96 Z1657 96),Z2682,Z3825⟩,⟨Z902,(R u101 Z1936 101),Z2811,Z3969⟩,⟨(R Z1123 u94 94),(R u101 Z2311 101),(R u57 Z3117 57),Z4079⟩⟩,⟨⟨(R u65 Z70 65),(R u30 Z1449 30),(R Z2589 u122 122),Z3509⟩,⟨Z599,Z1732,Z2699,Z3868⟩,⟨(R u91 Z945 91),Z2025,Z2858,Z3989⟩,⟨(R u71 Z1171 71),Z2356,Z3187,Z4101⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u30 Z1509 30),(R Z2642 u123 123),Z3610⟩,⟨(R Z703 u94 94),(R Z1787 u43 43),Z2765,Z3903⟩,⟨Z1000,Z2060,Z2910,Z4010⟩,⟨(R u96 Z1213 96),Z2376,Z3251,Z4124⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 (R u91 Z1586 91) 96),Z2660,Z3701⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z2794,(R Z3950 u76 76)⟩,⟨Z1060,(R (R (R u107 Z2217 107) u108 108) u123 123),(R u57 Z3000 57),Z4030⟩,⟨(R u57 Z1245 57),(R u44 Z2440 44),Z3302,Z4148⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1389 91) u123 123),(R u121 Z2529 121),Z3352⟩,⟨Z452,(R u37 (R u1 Z1672 1) 37),Z2686,Z3829⟩,⟨Z906,(R u101 Z1940 101),Z2833,Z3974⟩,⟨(R Z1128 u94 94),(R u101 Z2320 101),(R u121 Z3137 121),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1490,Z2594,Z3524⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1751,(R u101 Z2734 101),Z3876⟩,⟨(R u91 Z954 91),Z2033,(R Z2881 u64 64),Z3994⟩,⟨Z1177,Z2362,(R (R Z3206 u94 94) u122 122),Z4107⟩⟩,⟨⟨Z284,(R u30 Z1519 30),Z2647,Z3633⟩,⟨(R u96 Z800 96),Z1831,Z2770,Z3933⟩,⟨Z1018,(R u121 Z2096 121),(R u57 Z2922 57),Z4014⟩,⟨Z1220,Z2381,(R Z3262 u123 123),Z4128⟩⟩,⟨⟨(R u7 Z340 7),Z1594,Z2664,Z3775⟩,⟨Z877,(R u101 Z1898 101),Z2798,(R Z3955 u76 76)⟩,⟨(R Z1075 u69 69),(R u44 Z2237 44),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4052⟩,⟨(R u121 Z1270 121),(R Z2482 u108 108),(R u96 Z3306 96),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u91 Z1425 91) 96),(R Z2562 u58 58),Z3382⟩,⟨Z483,(R u101 (R u65 Z1698 65) 101),Z2690,Z3854⟩,⟨Z910,(R u37 (R u7 Z1971 7) 37),Z2841,Z3978⟩,⟨(R u7 Z1146 7),Z2332,(R u121 Z3144 121),Z4092⟩⟩,⟨⟨Z155,(R Z1496 u94 94),Z2619,Z3563⟩,⟨Z680,Z1755,(R u101 Z2742 101),Z3881⟩,⟨(R Z966 u67 67),Z2051,Z2886,Z3998⟩,⟨Z1189,Z2368,Z3211,Z4111⟩⟩,⟨⟨Z289,Z1553,Z2651,Z3645⟩,⟨(R u1 Z814 1),(R Z1866 u108 108),Z2783,(R Z3940 u76 76)⟩,⟨Z1023,(R u44 Z2128 44),(R (R u57 Z2929 57) u58 58),Z4021⟩,⟨Z1224,(R Z2404 u43 43),Z3293,Z4133⟩⟩,⟨⟨(R u71 Z362 71),(R u96 Z1642 96),Z2674,Z3783⟩,⟨Z884,Z1905,Z2802,(R Z3959 u76 76)⟩,⟨(R u30 Z1094 30),(R u44 Z2241 44),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4056⟩,⟨Z1288,(R Z2486 u108 108),(R u96 Z3310 96),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1433 96),Z2570,Z3390⟩,⟨(R (R Z487 u73 73) u76 76),Z1724,Z2694,Z3861⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2853,Z3983⟩,⟨(R u71 Z1163 71),Z2345,Z3158,Z4097⟩⟩,⟨⟨Z179,(R u30 Z1505 30),Z2632,Z3589⟩,⟨Z691,Z1760,Z2754,Z3886⟩,⟨Z993,Z2055,Z2898,Z4005⟩,⟨(R Z1203 u32 32),Z2372,(R Z3235 u64 64),Z4115⟩⟩,⟨⟨(R Z298 u69 69),(R u96 (R u91 Z1580 91) 96),Z2655,Z3666⟩,⟨(R u65 Z847 65),(R Z1870 u108 108),Z2790,(R Z3946 u76 76)⟩,⟨Z1051,(R Z2168 u122 122),(R u121 Z2942 121),Z4025⟩,⟨(R u96 Z1228 96),(R u107 Z2420 107),Z3298,Z4137⟩⟩,⟨⟨(R u71 Z367 71),(R u96 (R Z1653 u94 94) 96),Z2678,Z3792⟩,⟨Z895,(R u37 Z1913 37),Z2806,Z3964⟩,⟨Z1108,(R u37 Z2278 37),(R u57 Z3106 57),Z4061⟩,⟨Z1328,(R u57 Z2493 57),Z3321,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4165,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1340 u94 94) u122 122),(R u121 Z2519 121),Z3328⟩,⟨Z440,(R u96 (R Z1658 u94 94) 96),Z2683,Z3826⟩,⟨Z903,(R u101 Z1937 101),Z2813,Z3970⟩,⟨(R Z1124 u94 94),(R u101 Z2313 101),(R u57 Z3118 57),Z4080⟩⟩,⟨⟨(R u65 Z71 65),Z1473,(R Z2591 u122 122),Z3510⟩,⟨Z611,Z1734,Z2722,Z3873⟩,⟨Z947,Z2028,Z2859,Z3990⟩,⟨(R u71 Z1172 71),Z2358,Z3192,Z4102⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u30 Z1510 30),(R Z2644 u123 123),Z3613⟩,⟨(R Z704 u94 94),(R u107 Z1799 107),Z2766,Z3917⟩,⟨Z1002,Z2061,Z2911,Z4011⟩,⟨Z1215,Z2377,(R Z3258 u123 123),Z4125⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1588 96),Z2661,Z3746⟩,⟨Z868,(R u101 Z1890 101),Z2795,(R Z3951 u76 76)⟩,⟨Z1064,(R u44 Z2234 44),(R u57 Z3001 57),Z4031⟩,⟨(R u57 Z1254 57),(R u44 Z2446 44),(R u96 Z3303 96),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 (R u91 Z1421 91) 96),(R u121 Z2532 121),Z3353⟩,⟨Z454,(R u37 (R u1 Z1677 1) 37),Z2687,Z3830⟩,⟨Z907,(R u101 Z1941 101),Z2834,Z3975⟩,⟨(R u7 Z1135 7),(R u101 Z2322 101),(R u121 Z3138 121),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1493,Z2615,Z3525⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1752,(R u101 Z2736 101),Z3877⟩,⟨Z956,Z2048,Z2882,Z3995⟩,⟨Z1182,Z2365,(R (R Z3207 u94 94) u122 122),Z4108⟩⟩,⟨⟨Z285,(R u30 Z1520 30),Z2648,Z3635⟩,⟨(R u96 Z804 96),(R u44 Z1833 44),Z2771,Z3935⟩,⟨Z1020,(R u121 (R u107 Z2102 107) 121),(R u57 Z2923 57),Z4015⟩,⟨Z1221,Z2382,(R Z3263 u123 123),Z4129⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1597 91),Z2665,Z3776⟩,⟨Z879,(R u101 Z1899 101),Z2799,(R Z3956 u76 76)⟩,⟨Z1076,(R u44 Z2238 44),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4053⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2483 u108 108),Z3307,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u91 Z1427 91) 96),(R Z2563 u58 58),Z3384⟩,⟨Z484,(R u101 (R u65 Z1703 65) 101),Z2691,Z3858⟩,⟨Z911,(R u37 (R u7 Z1973 7) 37),Z2843,Z3979⟩,⟨(R u7 Z1148 7),Z2335,(R u121 Z3149 121),Z4094⟩⟩,⟨⟨Z158,(R Z1497 u94 94),Z2624,Z3564⟩,⟨Z682,Z1756,(R u101 Z2745 101),Z3882⟩,⟨Z970,Z2052,Z2887,Z3999⟩,⟨Z1195,Z2369,(R Z3232 u64 64),Z4112⟩⟩,⟨⟨Z290,Z1568,Z2652,Z3651⟩,⟨(R u65 Z840 65),Z1867,Z2784,(R Z3941 u76 76)⟩,⟨(R Z1044 u5 5),(R (R Z2164 u108 108) u122 122),(R u121 Z2939 121),Z4022⟩,⟨(R u96 Z1225 96),(R u107 Z2409 107),(R u96 Z3294 96),Z4134⟩⟩,⟨⟨(R u71 Z363 71),(R u96 Z1650 96),Z2675,Z3784⟩,⟨Z891,(R u37 Z1906 37),Z2803,Z3960⟩,⟨Z1099,(R u44 Z2242 44),(R (R Z3103 u108 108) u123 123),Z4058⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2487 u108 108),Z3311,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1435,Z2580,Z3500⟩,⟨(R (R Z488 u73 73) u76 76),Z1726,Z2695,Z3862⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z2855,Z3986⟩,⟨(R u71 Z1165 71),Z2346,(R u30 Z3178 30),Z4098⟩⟩,⟨⟨Z180,(R u30 Z1506 30),Z2633,Z3596⟩,⟨(R Z699 u94 94),Z1761,Z2755,(R Z3895 u76 76)⟩,⟨(R Z994 u28 28),Z2056,Z2907,Z4006⟩,⟨Z1209,Z2373,(R Z3236 u64 64),Z4119⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1581 96),Z2656,Z3670⟩,⟨(R u65 Z849 65),(R u37 Z1873 37),Z2791,(R Z3947 u76 76)⟩,⟨Z1054,(R (R Z2169 u108 108) u122 122),(R u121 Z2943 121),Z4027⟩,⟨Z1231,(R Z2432 u79 79),(R u96 Z3299 96),Z4138⟩⟩,⟨⟨(R u71 Z368 71),(R u96 (R Z1654 u94 94) 96),Z2679,Z3803⟩,⟨Z897,(R u101 Z1932 101),Z2807,Z3966⟩,⟨Z1109,(R u101 Z2304 101),(R u57 Z3111 57),Z4062⟩,⟨(R (R Z1336 u94 94) u122 122),(R u57 Z2497 57),Z3322,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 (R u75 Z1375 75) 91),(R u121 Z2523 121),Z3331⟩,⟨Z443,Z1659,Z2684,Z3827⟩,⟨Z904,(R u101 Z1938 101),Z2815,Z3971⟩,⟨(R Z1126 u94 94),(R u101 Z2316 101),(R u121 Z3132 121),Z4081⟩⟩,⟨⟨Z87,Z1487,(R Z2592 u122 122),Z3515⟩,⟨Z635,Z1749,(R u101 Z2729 101),Z3874⟩,⟨(R u91 Z948 91),Z2030,Z2863,Z3992⟩,⟨(R u71 Z1174 71),Z2359,Z3198,Z4103⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u30 Z1517 30),(R Z2645 u123 123),Z3620⟩,⟨(R u7 Z725 7),(R Z1814 u67 67),Z2767,Z3921⟩,⟨Z1011,(R Z2086 u43 43),(R u57 Z2919 57),Z4012⟩,⟨(R u96 Z1217 96),Z2378,(R Z3259 u123 123),Z4126⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u91 Z1590 91),Z2662,Z3752⟩,⟨Z875,(R u101 Z1891 101),Z2796,(R Z3953 u76 76)⟩,⟨Z1067,(R u44 Z2235 44),(R u57 Z3010 57),Z4032⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2463,Z3304,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1422 91),Z2537,Z3359⟩,⟨Z456,(R u37 (R u1 Z1678 1) 37),Z2688,Z3832⟩,⟨Z908,Z1957,Z2837,Z3976⟩,⟨(R u7 Z1137 7),Z2325,(R u121 Z3142 121),Z4090⟩⟩,⟨⟨Z141,(R Z1494 u94 94),Z2616,Z3534⟩,⟨Z652,Z1753,(R u101 Z2738 101),Z3879⟩,⟨(R u91 Z958 91),Z2049,(R Z2884 u64 64),Z3996⟩,⟨Z1183,Z2366,(R (R Z3209 u94 94) u122 122),Z4109⟩⟩,⟨⟨Z287,(R (R u30 Z1521 30) u32 32),Z2649,Z3639⟩,⟨(R (R Z806 u76 76) u79 79),Z1845,Z2780,Z3937⟩,⟨Z1021,Z2117,(R u57 Z2925 57),Z4016⟩,⟨(R u96 Z1222 96),Z2385,Z3291,Z4130⟩⟩,⟨⟨(R u7 Z344 7),(R u96 Z1639 96),Z2666,Z3778⟩,⟨Z880,(R u101 Z1901 101),Z2800,(R Z3957 u76 76)⟩,⟨(R u30 Z1087 30),(R u44 Z2239 44),(R (R Z3100 u122 122) u123 123),Z4054⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2484 u108 108),(R u96 Z3308 96),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z1429 91),(R Z2565 u58 58),Z3385⟩,⟨Z485,(R u101 (R u65 Z1704 65) 101),Z2692,Z3859⟩,⟨Z913,(R u37 (R u7 Z1974 7) 37),Z2845,Z3980⟩,⟨(R u7 Z1149 7),Z2341,(R u121 Z3150 121),Z4095⟩⟩,⟨⟨Z161,(R Z1498 u94 94),Z2627,Z3568⟩,⟨Z683,Z1757,Z2748,Z3883⟩,⟨Z971,Z2053,Z2888,Z4001⟩,⟨Z1198,Z2370,(R Z3233 u64 64),Z4113⟩⟩,⟨⟨Z292,Z1569,Z2653,Z3663⟩,⟨(R u65 Z843 65),(R Z1868 u108 108),Z2786,(R Z3942 u76 76)⟩,⟨(R Z1046 u5 5),(R (R Z2166 u108 108) u122 122),(R u121 Z2940 121),Z4023⟩,⟨(R u96 Z1226 96),Z2411,Z3296,Z4135⟩⟩,⟨⟨(R u71 Z365 71),(R u96 Z1651 96),Z2676,Z3786⟩,⟨Z892,(R u37 Z1908 37),Z2804,Z3961⟩,⟨Z1103,(R u44 Z2243 44),(R (R Z3104 u108 108) u122 122),Z4059⟩,⟨Z1317,Z2488,Z3317,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1438 96),Z2586,Z3505⟩,⟨(R (R Z489 u73 73) u76 76),Z1728,Z2697,Z3864⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2856,Z3987⟩,⟨(R u71 Z1167 71),Z2348,(R (R Z3179 u58 58) u64 64),Z4099⟩⟩,⟨⟨Z183,(R u30 Z1507 30),Z2639,Z3602⟩,⟨(R Z701 u94 94),Z1763,Z2760,Z3897⟩,⟨(R Z995 u28 28),Z2057,Z2908,Z4007⟩,⟨(R u96 Z1210 96),Z2374,Z3240,Z4120⟩⟩,⟨⟨(R u7 Z315 7),(R u96 Z1583 96),Z2658,Z3691⟩,⟨(R u65 Z856 65),(R u37 Z1879 37),Z2792,(R Z3948 u76 76)⟩,⟨Z1056,(R u107 (R u75 Z2211 75) 107),(R u121 Z2944 121),Z4028⟩,⟨(R u57 Z1242 57),Z2435,(R u96 Z3300 96),Z4139⟩⟩,⟨⟨(R u71 Z369 71),(R u96 (R Z1655 u94 94) 96),Z2680,Z3805⟩,⟨Z899,(R u101 Z1933 101),Z2808,Z3967⟩,⟨Z1112,(R u101 Z2307 101),(R u57 Z3112 57),Z4063⟩,⟨(R (R Z1337 u94 94) u122 122),(R u57 Z2499 57),Z3324,Z4162⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446697 ok2446697)
