import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3162443) (lf 141839281831940) (lf 141839281831940)) (lf 6778298373) (lf 140200686117051) (lf 15369789603)) (node (node (lf 10805715085) (lf 85772107743256) (lf 10805715085) (lf 10805715085)) (lf 102816082665643) (lf 12101532535098593280008) (lf 68726792478765)) (node (node (lf 963857191877664914) (lf 123158187999296) (lf 963857191877664914) (lf 963857191877664914)) (lf 864788446912544936) (lf 1761367) (lf 8523833403)) (node (lf 14966579355) (lf 1531963) (lf 123709890978005) (lf 3490067))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 9371806279240076607646) (lf 130307497435301)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (lf 130304007577771) (lf 14832738501) (lf 1135037413527748780)) (node (node (lf 7969714099905612644488) (lf 1753174) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 837769598262853778) (lf 1777753) (lf 139105067180253)) (node (lf 53330676293657) (lf 9224227824150619963546) (lf 8265136760400524181660) (lf 3440927))) (node (node (node (lf 83572548509828) (lf 3424613) (lf 83572548509828) (lf 83572548509828)) (lf 1035923583082487970) (lf 869299194036617376) (lf 128108608413863)) (node (node (lf 5704425477) (lf 123156577386536) (lf 5704425477) (lf 5704425477)) (lf 7449485359) (lf 6107603027) (lf 1007715)) (node (node (lf 120409073901723) (lf 2080894) (lf 120409073901723) (lf 120409073901723)) (lf 101717107957911) (lf 15101272277) (lf 140204511707358)) (node (lf 123705863905425) (lf 68723570745373) (lf 140202699612375) (lf 3309867))) (node (node (node (lf 918828891648401540) (lf 3539315) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824393) (lf 125358554259588) (lf 1925227)) (node (node (lf 30238650343447) (lf 139649520484396) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 12544200349672429731908) (lf 8523800631)) (node (lf 8117414157133615939724) (lf 31339772715033) (lf 14698569883) (lf 3350935)) (node (lf 12013854883) (lf 35738356244511) (lf 123710025179297) (lf 3506487)))) (node (node (node (node (lf 10872832132) (lf 3293515) (lf 10872832132) (lf 10872832132)) (lf 95119098552453) (lf 140200686117039) (lf 1053968771944571042)) (node (node (lf 14026940553) (lf 102264782405656) (lf 14026940553) (lf 14026940553)) (lf 129205167022243) (lf 1925325) (lf 68726792233005)) (node (node (lf 84628054252200188107210772) (lf 138551351017536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1466419) (lf 103367511405016791359471638) (lf 16980599019)) (node (lf 8191210140627843104918) (lf 94905178115550791936065562) (lf 139103053766813) (lf 3277079))) (node (node (node (lf 7231862348606289805445) (lf 3490139) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10846928735012546469922) (lf 4362592289) (lf 1062975421309026468)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (lf 130304007577765) (lf 14832738445) (lf 1648378493627318318)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 1387139474911428628) (lf 6510288983) (lf 139105000063196)) (node (lf 106113677910173) (lf 4362575931) (lf 53332690034775) (lf 3359011))) (node (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (lf 57727112241189) (lf 6778626117) (lf 1044962122311188646)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 7449468967) (lf 6107586579) (lf 811059)) (node (lf 1286173) (lf 105015642742935) (lf 1008925627905638552) (lf 8523849825)) (node (lf 8265006124671624741008) (lf 103916399599773) (lf 1144037465621479582) (lf 3244337))) (node (node (node (lf 148437157003280) (lf 3219847) (lf 148437157003280) (lf 148437157003280)) (lf 128104447385737) (lf 1753287) (lf 16040960235)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 12544200349672429617172) (lf 15638143161)) (node (lf 4228128799) (lf 35737953443865) (lf 53332555816989) (lf 3514795)) (node (lf 1351717) (lf 69823350956087) (lf 1013431976714698912) (lf 3522875)))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (lf 774711505958748292) (lf 140200551866551) (lf 13134568226422340206628)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 5436448837) (lf 139104127590605)) (node (node (lf 101715094462613) (lf 125358553464916) (lf 101715094462613) (lf 101715094462613)) (lf 417811) (lf 122610110881991) (lf 17114816731)) (node (lf 35736342749209) (lf 105015911276699) (lf 139103322218701) (lf 3490073))) (node (node (node (lf 2751537157) (lf 3342687) (lf 2751537157) (lf 2751537157)) (lf 100616656707747) (lf 106115691421873) (lf 108203214782563847118798886)) (node (node (lf 5704425491) (lf 1277980) (lf 5704425491) (lf 5704425491)) (lf 8707655931444491223180) (lf 6510223437) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 53332287332377) (lf 139104060407996)) (node (lf 123708011454623) (lf 33539064438813) (lf 12913153249393756520478) (lf 3326247))) (node (node (node (lf 9887797121271134814221) (lf 3539303) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 89462576903014139050622984) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 702645114753925252) (lf 105564659515436) (lf 702645114753925252) (lf 702645114753925252)) (lf 16040468655) (lf 14698602707) (lf 2056403)) (node (lf 88521223397525) (lf 855785096552431766) (lf 6107586587) (lf 211114689265760)) (node (lf 3422855203) (lf 139101174472877) (lf 53332690051105) (lf 3424565))) (node (node (node (lf 11678236816) (lf 3539325) (lf 11678236816) (lf 11678236816)) (lf 8560081976655523119240) (lf 7047012361) (lf 16040943843)) (node (node (lf 100615582834835) (lf 1490998) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681342992) (lf 121510330785989) (lf 15571026104)) (node (lf 6375858207) (lf 101717107875993) (lf 53332555767885) (lf 3244301)) (node (lf 6778298403) (lf 69823216705583) (lf 6913040483) (lf 3408193)))) (node (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 140200551833759) (lf 130307766132963)) (node (node (lf 10134659219) (lf 138548666662936) (lf 10134659219) (lf 10134659219)) (lf 90673421238057828838834188) (lf 7315496973) (lf 1135037413930598604)) (node (node (lf 119307817394327) (lf 139652204838996) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 999917878962176150) (lf 2072701)) (node (lf 53328528777241) (lf 138001260044443) (lf 121510330736797) (lf 3277083))) (node (node (node (lf 2751668233) (lf 3514795) (lf 2751668233) (lf 2751668233)) (lf 127005338427555) (lf 7121298999747529801888) (lf 128108608643271)) (node (node (lf 46730922074117) (lf 100066832859176) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 15034097868) (lf 139654017630382)) (node (node (lf 102815008792731) (lf 1884262) (lf 102815008792731) (lf 102815008792731)) (lf 93696104730989123407855638) (lf 14564384981) (lf 115457101795695841518534718)) (node (lf 106113677893777) (lf 35738221912093) (lf 140202833862875) (lf 3506473))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (lf 89464347826477860678565896) (lf 125908377182341) (lf 128108608659625)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 48933972369429) (lf 1728691)) (node (lf 103914654638229) (lf 3825655849) (lf 16846135515) (lf 3227907)) (node (lf 11476967587) (lf 1135011022429847708) (lf 6510223393) (lf 3359031))) (node (node (node (lf 2214731785) (lf 3473791) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 12101460473105837752328) (lf 9224444023324234498218)) (node (node (lf 100615985488019) (lf 1523770) (lf 100615985488019) (lf 100615985488019)) (lf 106114751766697) (lf 990910679573217428) (lf 8523849851)) (node (lf 12819112095) (lf 12953526441) (lf 68725718556749) (lf 3260687)) (node (lf 6778331173) (lf 96114251522628260181950494) (lf 6913024035) (lf 3375433))))) (node (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 106115691372719) (lf 15772475619)) (node (node (lf 11879456909) (lf 92369177608216) (lf 11879456909) (lf 11879456909)) (lf 102815948431523) (lf 876635) (lf 68726792429645)) (node (node (lf 963870386419851410) (lf 125357211287616) (lf 963870386419851410) (lf 963870386419851410)) (lf 797232803100295312) (lf 48934106488855) (lf 8255266875)) (node (lf 12819095703) (lf 94902964506261946789871642) (lf 139103322218715) (lf 3522835))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 1581121) (lf 1062977070778040516)) (node (node (lf 12013756563) (lf 102265050841116) (lf 12013756563) (lf 12013756563)) (lf 103915460059301) (lf 15906480325) (lf 1957999)) (node (node (lf 7969822190145161576596) (lf 138552827412566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172407341076) (lf 53332287348821) (lf 139105067180221)) (node (lf 87046200935750735069642768) (lf 9224218816401005428890) (lf 9298167940976811278492) (lf 3178785))) (node (node (node (lf 92368641532036) (lf 3457381) (lf 92368641532036) (lf 92368641532036)) (lf 1035927981531652258) (lf 869298094524989600) (lf 131407143526567)) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 5704933395) (lf 1007699)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 123709622493337) (lf 140204511707326)) (node (lf 123708011454609) (lf 106115557187757) (lf 140202699612319) (lf 3457325))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 128104984289447) (lf 1630279) (lf 7449960491)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 26941189365801) (lf 12544200349672429731860) (lf 7986798679)) (node (lf 8117414155484147122316) (lf 4362543145) (lf 9224371956933029675162) (lf 3449251)) (node (lf 15235080355) (lf 69823350956091) (lf 1013431976714764496) (lf 3522871)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 140200686117023) (lf 1876069)) (node (node (lf 11879587985) (lf 105563317338136) (lf 11879587985) (lf 11879587985)) (lf 1053937981860438178) (lf 1925339) (lf 139104127639781)) (node (node (lf 84628054252196339615170568) (lf 139650862661696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 450611) (lf 103367511432038939215052822) (lf 16980599003)) (node (lf 1318945) (lf 105016045559987) (lf 123709890928845) (lf 3375385))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 10847144907794660253730) (lf 4362477601) (lf 1062977070777794724)) (node (node (lf 15944596496403) (lf 123155772080156) (lf 15944596496403) (lf 15944596496403)) (lf 130303739076749) (lf 15906480269) (lf 1648386740300103726)) (node (node (lf 32437673631771) (lf 1835104) (lf 32437673631771) (lf 32437673631771)) (lf 1387141673934684180) (lf 53332287348761) (lf 139105000063164)) (node (lf 123705863954589) (lf 4094124077) (lf 69825498701915) (lf 3211559))) (node (node (node (lf 24740957888517) (lf 3408231) (lf 24740957888517) (lf 24740957888517)) (lf 26940786663433) (lf 6778691653) (lf 1071983720075411622)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 11879702699) (lf 14430150867) (lf 679987)) (node (lf 51129505521677) (lf 855785096552530086) (lf 1794139) (lf 8523849793)) (node (lf 1335331) (lf 139100906021037) (lf 1144037465621446814) (lf 3309873))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 128105521225897) (lf 1884359) (lf 15906726115)) (node (node (lf 10256632915856673923090) (lf 123157516910646) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 26941055115281) (lf 121510599237843) (lf 1900760)) (node (lf 2080595991) (lf 106115288719529) (lf 68725718605909) (lf 3547567)) (node (lf 24741763391523) (lf 34638576148527) (lf 1013431976446263456) (lf 3277119)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1026915284316102818) (lf 140200551866543) (lf 13134550210374361710628)) (node (node (lf 1543675923) (lf 125354526933016) (lf 1543675923) (lf 1543675923)) (lf 26941055131685) (lf 6241755205) (lf 139104127590573)) (node (node (lf 119307280507029) (lf 126458065109076) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 122610110881943) (lf 17114816699)) (node (lf 53328528793625) (lf 105015911211163) (lf 123709890863261) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 106115691389105) (lf 108203214755541699262988326)) (node (node (lf 1946361877) (lf 138548935098396) (lf 1946361877) (lf 1946361877)) (lf 8707709976289488486540) (lf 6510223377) (lf 139654017663206)) (node (node (lf 50031738740763) (lf 1867876) (lf 50031738740763) (lf 50031738740763)) (lf 65425170161687) (lf 5973385241) (lf 2089087)) (node (lf 88521223381137) (lf 4362575917) (lf 12913288357932669026334) (lf 3375401))) (node (node (node (lf 86321394720901) (lf 3506539) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678582308) (lf 55531042021381) (lf 7047274537)) (node (node (lf 954848893111279762) (lf 116559775957036) (lf 954848893111279762) (lf 954848893111279762)) (lf 11745452199) (lf 14430134419) (lf 2056371)) (node (lf 121506840682651) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 211114689036352)) (node (lf 2886000675) (lf 139101174472861) (lf 53332555735073) (lf 3473717))) (node (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 5436383241) (lf 16846282987)) (node (node (lf 118207768879251) (lf 138550679928886) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 121510599237829) (lf 15571026104)) (node (lf 86441664369572614550798358) (lf 12416639145) (lf 68725987057749) (lf 3162383)) (node (lf 3020234789) (lf 69823216705567) (lf 7181475939) (lf 3440961)))) (node (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 7084410014100092207262) (lf 130307497681093)) (node (node (lf 10403094675) (lf 139648178307096) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307602444) (lf 14027432133) (lf 1135037413930598572)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 12282388627) (lf 972895731106496662) (lf 8389615725)) (node (lf 53330676293661) (lf 7010609527555859234970) (lf 139103053717661) (lf 3326235))) (node (node (node (lf 84122371432581) (lf 3195235) (lf 84122371432581) (lf 84122371432581)) (lf 127005875298467) (lf 869299194305118384) (lf 128108608643239)) (node (node (lf 5704458261) (lf 105564391079976) (lf 5704458261) (lf 5704458261)) (lf 3288719403) (lf 14027423888) (lf 974947)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 93696104703966975552176150) (lf 15101272279) (lf 140204578824415)) (node (lf 123705863938193) (lf 4094009373) (lf 140202833862871) (lf 3522857))) (node (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (lf 101716168335525) (lf 125358554316997) (lf 15638257833)) (node (node (lf 17044108140563) (lf 126455380754476) (lf 17044108140563) (lf 17044108140563)) (lf 16040452263) (lf 51132995624981) (lf 137454121795762)) (node (lf 6936696433977169445004) (lf 3825655833) (lf 14832853147) (lf 3252619)) (node (lf 12013838499) (lf 1564735) (lf 106389051217826615441096736) (lf 3408183))) (node (node (node (lf 3288473609) (lf 3211649) (lf 3288473609) (lf 3288473609)) (lf 58827831877675) (lf 12101532530699875680264) (lf 1941613)) (node (node (lf 118209782145171) (lf 138550948364346) (lf 118209782145171) (lf 118209782145171)) (lf 97318390276241) (lf 972894631594852500) (lf 8389615723)) (node (lf 14966595743) (lf 12953526425) (lf 68725718556701) (lf 3293455)) (node (lf 55528088969221) (lf 106115691405495) (lf 13060772241828668530722) (lf 3408201))))) (node (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 125905424130211) (lf 106115691372703) (lf 15504007331)) (node (node (lf 10805715081) (lf 94568200896536) (lf 10805715081) (lf 10805715081)) (lf 129204227498147) (lf 181426532859980) (lf 68726792429613)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 864788446912512144) (lf 103367511432038939215151174) (lf 8255135803)) (node (lf 14966579351) (lf 94905178124558541550665770) (lf 139103053766869) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 4362592317) (lf 1062977070778040484)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 130303739125925) (lf 13758931085) (lf 69826438324327)) (node (node (lf 7969822190145161576584) (lf 139652339056726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141674337452068) (lf 5973401685) (lf 139105067049149)) (node (lf 87046201075363972919820304) (lf 9224227823600260169882) (lf 9298154428528259072156) (lf 3244321))) (node (node (node (lf 92369178402948) (lf 3506533) (lf 92369178402948) (lf 92369178402948)) (lf 1384489) (lf 1613893) (lf 1071984270166999238)) (node (node (lf 117108257235091) (lf 126455112319016) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 6107619411) (lf 1007667)) (node (lf 981871590655615122) (lf 105015777091735) (lf 14564368537) (lf 140204511576254)) (node (lf 7084274890716363292816) (lf 106115557187741) (lf 140202699579551) (lf 3178801))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 128105521160359) (lf 6912925767) (lf 7181459499)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622125) (lf 12544182333624451366932) (lf 7986798647)) (node (lf 8117414157133615890572) (lf 4362543129) (lf 1810525) (lf 3457285)) (node (lf 12013887651) (lf 35738356211759) (lf 8302034753247350751392) (lf 3359035)))) (node (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (lf 125905424130181) (lf 105015911309487) (lf 59930162520101)) (node (node (lf 14027071633) (lf 116558433779736) (lf 14027071633) (lf 14027071633)) (lf 1053944579064430763) (lf 15705260236) (lf 130307900350637)) (node (node (lf 84628054252200188107210760) (lf 117661971955796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 483379) (lf 103367511432038389123694614) (lf 16980598971)) (node (lf 18144022470681) (lf 103916399648923) (lf 139103322218709) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3244383) (lf 22541666164741) (lf 22541666164741)) (lf 10847144912193109418018) (lf 96716463925156082222497824) (lf 1892455)) (node (node (lf 1677893651) (lf 125354795368476) (lf 1677893651) (lf 1677893651)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 140203773485287)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674337337364) (lf 5973401625) (lf 139104999932092)) (node (lf 106113677910169) (lf 4094124061) (lf 69825498701911) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (lf 57728185999399) (lf 5704818693) (lf 1908841)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 14698586323) (lf 13651140118577370775602)) (node (lf 85837127663781805736280084) (lf 855785096552530070) (lf 6376104027) (lf 8523620417)) (node (lf 2617548835) (lf 139100906021021) (lf 1144036915530088606) (lf 3375413))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 6789194545579406164104) (lf 4765294601) (lf 16846266603)) (node (node (lf 10256777031044749778962) (lf 125356540198966) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737416572945) (lf 119311307530437) (lf 1900728)) (node (lf 4228112407) (lf 106115288719513) (lf 51133398294557) (lf 3178765)) (node (lf 2751766563) (lf 34638576148511) (lf 1013430876934635680) (lf 3350935)))) (node (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (lf 1026913085091496068) (lf 140200551866527) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 59926672416811) (lf 7315497029) (lf 130307497500845)) (node (node (lf 88520954929289) (lf 1736788) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 119311441649815) (lf 16846250171)) (node (lf 18143888220177) (lf 138001528610971) (lf 139103322218653) (lf 3195163))) (node (node (node (lf 1677860873) (lf 3408225) (lf 1677860873) (lf 1677860873)) (lf 100617059377319) (lf 106115691389089) (lf 108203214782563847118569510)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 8707709974640019669132) (lf 1513262256791060496) (lf 131407344877742)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 65424633159703) (lf 6510288921) (lf 8523833439)) (node (lf 106113677893785) (lf 4362575901) (lf 12913288357382577635358) (lf 3408169))) (node (node (node (lf 95117487743109) (lf 3211631) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826474012186542088) (lf 125908377247941) (lf 7047258153)) (node (node (lf 954846693886673028) (lf 117659287601196) (lf 954846693886673028) (lf 954846693886673028)) (lf 12819226795) (lf 981902380739747986) (lf 1859795)) (node (lf 103914386186389) (lf 1515577) (lf 14967087323) (lf 3187075)) (node (lf 87650737709102135901454371) (lf 139100905906333) (lf 6510321697) (lf 3506485))) (node (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034107016) (lf 7046995977) (lf 16040943787)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 119311307415701) (lf 15571026104)) (node (lf 10805829787) (lf 12416639129) (lf 53332555767837) (lf 3211535)) (node (lf 55528357437477) (lf 69823216672815) (lf 6778806307) (lf 3547567)))) (node (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (lf 56627600613411) (lf 9371810785588751483038) (lf 130307766132933)) (node (node (lf 12013707411) (lf 92369446043676) (lf 12013707411) (lf 12013707411)) (lf 97318390292645) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 101715094446217) (lf 125358687682646) (lf 101715094446217) (lf 101715094446217)) (lf 12550824099) (lf 999917878962077846) (lf 8389501021)) (node (lf 35736342700049) (lf 9224227824150620029098) (lf 139103053652125) (lf 3490077))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 869299194305118368) (lf 131407277777095)) (node (node (lf 1946329093) (lf 116559507521576) (lf 1946329093) (lf 1946329093)) (lf 3288719399) (lf 1728595) (lf 974931)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 93696104730989123407757334) (lf 123709622509721) (lf 140204578824383)) (node (lf 123708011454621) (lf 8389107757) (lf 123710025162911) (lf 3195179))) (node (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (lf 92919941079177) (lf 116561924366468) (lf 15638241449)) (node (node (lf 30238247673875) (lf 1409068) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 46734814781461) (lf 8523800679)) (node (lf 8117288054694580748428) (lf 35737953558569) (lf 14967070931) (lf 3285391)) (node (lf 15235063971) (lf 35738356244535) (lf 123710025212121) (lf 3424567))) (node (node (node (lf 5435957257) (lf 3244417) (lf 5435957257) (lf 5435957257)) (lf 10994520702001000833058) (lf 12101532535097922191368) (lf 68726792478821)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766673) (lf 990909030104334484) (lf 8389615707)) (node (lf 10671579287) (lf 12416524441) (lf 68725718491165) (lf 3326223)) (node (lf 3020201989) (lf 106115691405487) (lf 15504023779) (lf 3457353))))) (node (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 140200686117047) (lf 15772442787)) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (lf 129205167038635) (lf 1794253) (lf 59930162339885)) (node (node (lf 18143619768341) (lf 1572928) (lf 18143619768341) (lf 18143619768341)) (lf 864788446778294416) (lf 103367511432038939215151126) (lf 17114833147)) (node (lf 14966841503) (lf 94905178124558541550665754) (lf 121510733455517) (lf 3227927))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 4362592305) (lf 1044961022799544484)) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125901) (lf 15906611405) (lf 69826438291503)) (node (node (lf 7969822190145161560200) (lf 125359358771296) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674337452052) (lf 48934106603545) (lf 139104127525053)) (node (lf 88521357631641) (lf 1548349) (lf 1826911) (lf 3293473))) (node (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 5704884293) (lf 1071984270166999206)) (node (node (lf 117108525670547) (lf 1376296) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 5839151123) (lf 811091)) (node (lf 981886983952621714) (lf 105015642841255) (lf 15101272217) (lf 140203706269886)) (node (lf 8264866511433774596240) (lf 139101174472891) (lf 1008928926708973726) (lf 3211569))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 128105521160357) (lf 179227241136199) (lf 109412288176133265261609002)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 12544200348022960848916) (lf 7986667575)) (node (lf 2214846487) (lf 3825541145) (lf 53332555817045) (lf 3482023)) (node (lf 8338730055520019054755) (lf 35738356211743) (lf 1013431976714764448) (lf 3391803)))) (node (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 105015911309471) (lf 13134568226422340206660)) (node (node (lf 14027202705) (lf 117657945423896) (lf 14027202705) (lf 14027202705)) (lf 1053944579064422562) (lf 1679437) (lf 139104127639725)) (node (node (lf 84628054252200188107194376) (lf 123159530176596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 417827) (lf 119311441748167) (lf 17114816747)) (node (lf 53328528793629) (lf 105015911276715) (lf 123709890928797) (lf 3473689))) (node (node (node (lf 1677795333) (lf 3318163) (lf 1677795333) (lf 1677795333)) (lf 96218610196643) (lf 106115691421881) (lf 108203214782563847118798918)) (node (node (lf 1946329107) (lf 126454307012636) (lf 1946329107) (lf 1946329107)) (lf 8707709976289488486564) (lf 1712209) (lf 140203773485231)) (node (node (lf 50029725442067) (lf 139653010145376) (lf 50029725442067) (lf 50029725442067)) (lf 1499191) (lf 6510288981) (lf 1139548160517701820)) (node (lf 123705863954585) (lf 8389107771) (lf 53332690001951) (lf 3309863))) (node (node (node (lf 9887797112474236461060) (lf 3506535) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727112241161) (lf 6778560517) (lf 7047274597)) (node (node (lf 117108525670533) (lf 102266124582956) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 14295916691) (lf 2056419)) (node (lf 85837127663781805736230924) (lf 828762948696850582) (lf 6241869851) (lf 8389402689)) (node (lf 2885984291) (lf 106115557073053) (lf 1843297) (lf 3391797))) (node (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 5973270537) (lf 15906726059)) (node (node (lf 10256777044239291965458) (lf 126456051843126) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11215841098488869093392) (lf 119311307530389) (lf 1769656)) (node (lf 6375596055) (lf 12953526455) (lf 68725718605853) (lf 3195149)) (node (lf 55528088969251) (lf 69823216705591) (lf 1859683) (lf 3375425)))) (node (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (lf 1026915284316102788) (lf 140200551833775) (lf 13134568226422339960868)) (node (node (lf 82814444134824463330082835) (lf 1245208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238059478307651620) (lf 5167947789) (lf 139104127393965)) (node (node (lf 101715631349911) (lf 138552693194836) (lf 101715631349911) (lf 101715631349911)) (lf 12550856883) (lf 999917878962176198) (lf 16846119099)) (node (lf 35736342732825) (lf 102816351084699) (lf 139103053717709) (lf 3244315))) (node (node (node (lf 2751602697) (lf 3490145) (lf 2751602697) (lf 2751602697)) (lf 127005875314855) (lf 106115557171361) (lf 131407277777123)) (node (node (lf 1677893637) (lf 94569274638376) (lf 1677893637) (lf 1677893637)) (lf 8707709976289488437388) (lf 123709085556881) (lf 139654017663150)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104730989123407855654) (lf 123709622509781) (lf 8523800639)) (node (lf 123705863938201) (lf 8389140541) (lf 123710025195735) (lf 3457321))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826477860678582280) (lf 117111747289221) (lf 15638257893)) (node (node (lf 954848893111279748) (lf 123156845821996) (lf 954848893111279748) (lf 954848893111279748)) (lf 16040452267) (lf 1744981) (lf 1859763)) (node (lf 121506572230805) (lf 4362543159) (lf 14832853203) (lf 3195139)) (node (lf 11208532131) (lf 864795044787617948) (lf 6510288929) (lf 3522869))) (node (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (lf 32438747504683) (lf 12101532535098593296452) (lf 15772442795)) (node (node (lf 118209782161559) (lf 105565599039546) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 990910679573217476) (lf 2056315)) (node (lf 10805829783) (lf 106115288604825) (lf 53332555702301) (lf 3244303)) (node (lf 2751766533) (lf 69823216672799) (lf 7181492323) (lf 3342663)))) (node (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 9371810785588483047582) (lf 130307766132901)) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (lf 97318390292621) (lf 15906513101) (lf 1135037413930401964)) (node (node (lf 6789122479188201341064) (lf 126458199326806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 999917328870719638) (lf 14020088513050138345532)) (node (lf 53328528744465) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 3522845))) (node (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (lf 819750800968704162) (lf 869299194305052832) (lf 131407277777063)) (node (node (lf 5704491029) (lf 117659019165736) (lf 5704491029) (lf 5704491029)) (lf 4228259887) (lf 5839167571) (lf 974899)) (node (node (lf 120409073885339) (lf 2064508) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957927) (lf 14564384921) (lf 140203773386943)) (node (lf 106113677861009) (lf 8389107741) (lf 140202833862815) (lf 3244331))) (node (node (node (lf 112711552966797) (lf 3506547) (lf 112711552966797) (lf 112711552966797)) (lf 128104447402149) (lf 125358017388676) (lf 128108541542568)) (node (node (lf 47830433718291) (lf 138550008840236) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 51132995510293) (lf 8523800663)) (node (lf 8117414157133615939732) (lf 35737953558553) (lf 14967070875) (lf 3293443)) (node (lf 11476983971) (lf 35738356244527) (lf 123710025212065) (lf 3473719))) (node (node (node (lf 3288604689) (lf 3309953) (lf 3288604689) (lf 3288604689)) (lf 10994736874783114616866) (lf 12101532535098593296392) (lf 59930565189677)) (node (node (lf 819742003801809042) (lf 117660629778496) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751733905) (lf 990910679573102740) (lf 8389615675)) (node (lf 12819095707) (lf 864792845495894168) (lf 105181121531399715726917660) (lf 3358995)) (node (lf 6778363941) (lf 106115691405471) (lf 15772459235) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bde2ab85550a2d2bd621e844303062732201c405080601c2579c1ff03e6230a578c30b12fd2bbe17f89cc8ce71d1c3a286d30ce60d2c11b86b495db105c20c80708b4b12242d24aeb85fe01c2574c4bf0a112b9e342893295cb1afc35e8ac495c7036428c4ae18cea0a2a56fc20305060ab256ec28303cd2b6e18683af06552b6626285a90a092b5e02b81b302c92b56072810a95a703642844ad18c0a1b6a567c4770a0a206c3fc4a398da21cb43958557147127561b589d4959b146c28e84d10b912b2e49286e711e92b2617c843a958f14ec28c4ac5864e261c2714ac3876e242a560c0b31575202e4058484957f14c405d8aba957b17c43288a4514fe184255dc10f15731f3c1934ab7861a0ea419346f586f21bd255ac30b06752ace259847e95631c5410b4aaf8d8a1b2438f88430c212ab625f852508961394555c9d70c1d2aa62fb85f912ad25ae2b984e286bf0d7c1ee8313085a25ac54a4aa78d86138a552c0e101ba259a551c1f915430c2c1944a9f875e25ca54ec219069d2a6e1b2832c94fb112c53e4a998652273e36584e28f6f273c3db48658e3e21942714a978a761bba54ac0e50dce0ce2549c4650c6521be17e82f500e11f163e28068908721bc4214a918a821bba532c53514c91e4e2a084f68ed71dac3c947758eea01a2191c30d03f20d9c1918a8f8f9e043a546c37b12dd2a2e1be896e95130f6c2204a878da217b424d84f6950b06040a3476780be0ad2165c7670f6d0a36165828c950702d45324a818aca13a2402c80509091076036841c94ff20fc3da4a7d8be2183a2e8c5d1021129ee29881a1021129e629f86f094ef02fc5394a758896184c36384e494e715d4537c52f14dd29c622589c694df112c2744a6d86f629ae29f86ee94cb06645324a698e0e2502533c53314cb00e40874a6386ea29862a386ee94bf0f443984a5d87aa1cc252dc371069929660f4832894af02ec2724115822a09b252ac6970e61294e3488624900f08c41a5475d890a1d7440347d1843e0fac19b479190721e423b1c7d10fa61d8c3b3886d10861c7c360861094a314fc4db4a4d87562932527c3cb050e0ad2526c30d12fd292e07b834e94931b941118336948f193430786170be207fc0fc88db0cb622da522c6510446094a521c39d07361c5c0be81449483088c3298254946316145184a3f8b1a150427f4a3d81760cb240dc8751035085e18b83fb073d084e1098005042d28ee1de83249473129c51bc66f09191fae0df82ff06ee11021fcc06907f21de442b87ea946b05ec04580709467083c10380089463133427e4a2f8b6e134428b4a2d81ea01c2515c4cd09ed200604582d100e11d563aa8801090928a618683a90649289e4348756944b19a435b82dd05ae0e72511c0bb0a660c9c36584e494431c041c24a1f8d821b1450ec6131437258c192486590da204e432881294331b841f78338942f1e740388139081e0e7a3cec2810f39285633d829a9007200c242479d881a0e723b4c7690f3927961d489e4882b104c20a8070942716ec3a24a1185060e8a507c70d0e26250a4ecc3fd13b12836179807094170f343964a0988220d32503c7070e592816384870b0919280e2cd8a0187a61cb24ffc3b30752233a4fec43d13f71024205807093f30fec1a649f7930e139246fc3b3076e237a4fac987065527ce1bd86ee93e317f431149ef8d2618920e2c5e30bda05ec0e249ed88320d324f5c4a309421ca24f4c5470de9279e383872893cb0f7421649e38e260e92437c85b10dd08be10182f3045e09c24f0c23106320d3a4efc4070e85277619489db92c6184a4ecc3ff00e1275e421885b1029275611a89d388060d424e8c2cf02f201c24e7c7670fa51e7e3b5879e8f87216c3e149cd85ee01c241fc86b107d272e200839e9393133427c49c7897e13924e2c3bf0af61c7a4e1c7850f2b21a43ca49c191ba0be448349bf8d261caa4dec9510fe11ef643487bc9377197437a484190ca21024dcc7070e8126de32b86ea936b0cec4d9c9690f6526c60c08144935f14e437749ad82121f663ec88750f1526ae03484850eea21a440145a38916168a4d4c34b069e060c08049a78daa13b431349a58b1e13e24d1c72d0d1e256a4d0c5411335267e2cd872c933b1c1c395499b8b1a13e24ccc6570dd920de41c8836932f132c28d499588b213f23f1c76b0fc521ce43a8872932705f404f80fe90ef166c39747dd90ee21943ee499190ee207e432881e931f133436d498d844618c23ebc76b0fad262e26585169313042c3e7c7cf10d61e324c3c8170fa926161bd86ec90bb2174366498383d218923fbc057056d1df63fb876180d21d843be498180ae01c24bfc1f3064925f60ff83248487077c121497b8362070c038497983f20c924bbc30d0e3e0c9c4bac95310d9205e3b4881692e70c34193497186ea25be2a286ee92db20f4424c875109125ae3f7896990ea1f624b3c00100d21d5c43487748eb700043acc75b0eb1259630889638fa6258642d884292bf134428f495d86160c9a4adc5850b2e1232408c86b10212566035806d0835255e00084850eb2218c40249558b1a1ca22d2c48b0b49254e3b187d092a321ac3e747c58ee6219c3e2494f87920e4c159494d837606ac038494b879e06f421f49498dce03942958508928f16244a2c59d0919) (q (ReplayFast.packedGroup 6 0x36a601c36f0ddd30061118a490c6a2ffe3c187de97fb13dc27c8bfb804a117a5fcc0a1020520a641484a1167928b61b68403047b0d2c1a6823d1459215633f885497ef0c6418d800897c71b943298bf70d921b1c5248be30a092fde372822306ba18cc428884f0fc61ea452486cb0a092fd6357874297e7088c12b4bf18d4618ba5f7c97f03e61f4c1658a4097db1a145c24beb8c92191416d823e97d314ec3754be78c1e1b1c2704be586d202d40cb8a669697195c5a54be38f521f825a5c5fd0c921914358823f000a075c5bb8b4b0c4d271e29389c697c3149c57c4bdf825606340a64bdd85fa110a5edc36f080e10f25ecc36f080610f25ebc53112d50fb61f683eb0ebd1fde17e87f690ab17cc5c246a990aa1aa23e8c3130fa12f1618980e117892f56363863297a720142fa875a963f1b2c2618b1e97a31ef43ba47cb86262922178c0690f960bc25e7c19301c204325e6c407069907be2fa81ee9797134436d4bc9866e2d4419c4bc7843e0cda0fdc19d0ebd00b601681fb04b12f161f6833897871c243858bc196c624ca5dfc2eb04b12ef61868b6097770f6c3a14bb987ee0fd43ba41ef83de18425dbc033033a043a5dac4930eb92ece34989328927138c24984e48ebb1d74415857e97631a4c3974baf832205bc084454d898215342714bad81762ada5d5c4bf09861e140774ba98f46069243cc8790f0618ba5d3c3d117312e961e9889c974706140804ba18f5a08b25cfc5f30c21159e260856709c50c16037806b06092e760f988dc81b7184c42388450fae205c19486cb14ad01360f98367147a1f4c3e187d500920a6c14b804d0096036a3aac29b052e013c13d87550ed92e6e1b78b99888610f4202886e81b702ec186827904ee09ec402880b0eb61d84261812d01b61dca5cbc36f0dd92e5651e8b938f9e299a5c8c2cb04b12c1e0f98b06971f0f544584b8d8f6e096207ec0fd0a352e2e3c187d2971317c43288610970f25843094b8583ea18425c1c6690d692e0604c810096ff06840cb88aa96fb12fc2988a7b16f7141c3c5c81b0f1503f607e85c90a2d2de629880b50aea138a5bbc5fd0cae18925bac57509d11ade322864905b61ada4c8c9910a092dce16886b496e317c45b7c44b0c252db62b3857110152dae37282230ca22da22e8c0e5097e14c43e687d510361e4440b85d096d317c431945d18fda17442714a758caa29d25b3c033033e043a0eac2790bf20752024c2eb00920a6a597c53b165d2d96384870b16c71a442464b6181760c9a3c7c7810f1d198e331800180022d7e3e0827e96bb09ec4ab4b5b87de1b84189836114322d4419b4b598e5a1cc45abc7090e162d5634b848c96a3087c5a84b5384ee259a5a8c21b15491df622684e888cf1df42334b4f8cf618425a6c6570bfa189c3128b4b894611725a4c06b06052d1e0fa8258968b1b8419b4b438d5a19125a0c17d013e040a59fc3c900ae0ab259ec6d109f12cee1e487f696731d844184b378d5a180c33c4b35862e080c118834f069603d42068071007e0bec1364b2d87f60f0c1b6843910de03d45994b1185061e5c2464a17863e2c4424649e38616202419389cb92a21f6a43ac7170ac521ae2ff86da90d30c5c20889e290cf0c7c18e8008861f0c3c188875a90c7218458b82b3094a13f2430c4a7094613f242fc139081e0e6a42dc3170822214e389839c909b1c4c4e5483b87860bd417e883993b201c409c839a8fff156c38b87ff105f0c741d148298da213ea413c6d909f9208e44e81f911592026185833890070c2c19b47ff8e2e00240a1831f0745050e0a180088ffb0f2450b47ed8dce2cb23d8c7ed0f611e6e3f6879a890b20bc2424069905e01a2000c82f00011e9e41787a68f5b218c3d6478790c61e1a2fdc8690bf51fd643488028eaf21a43ab476f90d21dba3b2c8670ec9025e3fa80968f771fd43dd477b90d61dea3f3c86b0fcd154e41c85528ee720e43b947a99072208a3d0c8390ffd004e42d80128f07216c426478190b61ff20eac87503a91dde43a87768d9b217c366477f90c21b32333c8530ccd17ee41d85fa8aa720a42a9477b904e154a242c809090907563d481d482e71e840b940978f06025a3bbc77f012d1dce3c0809680d31dec03447658ee601a23afc77700d1004e3b2801280031d7c0004a17862e285a541c52f15052cb62938b2c950f162c54349e586ae2792599c3170699293e3478a4e8f3b0c5c3ce4a1986262862121c2d304852b8616b8ae09663101c2204b2f8b76179a596c4bf01ca141a595c78907430e840344a2781da1e160008a270f091d5e3ab80009653088c12a4b2781b2146a592c11d01212c8e4b086168fd31fd43f447e590ea1f924e8c08b13a12c8607d834c90bb21d442e4b1f826a0e2258ec28307391e5e38a839c8eb304d400087590f2d2c6e07e834c96331b4c3a245598ab215543a249cf939e0c9a58bc4a709520aca58ac6690e812c4e18b8b118e2a0a1c1ce4b0f910607e44494b0d83f224ca585c7150cd21d0a584c1e10db5215e22584dd89ba13823d1c0690ee6219c3d1442180da01ac21047798d5a1d0a1d0c8570ef10e6e1d086d307352c1e0fc88d8960b0c2c5244b038ab2156c1cf4b018786100421f4aff86ee110a57ec9fb00e20bd421f4afb8f6e094a26ec6c709ba184a57cc4bf09c5) (ReplayFast.packedGroup 6 0xc5c1a546598cb2305a68fc3fb0e1a347a147c28f056131562fe86450d6e12243348c549637100c58d80709a3f0f1c18b821715620d3268ec3d30b3a1cc268dc3d313992b261e88ac881fb303c07e84870aaa346664f8bfb09ed345e21d843d05ee32a268ac35b06ce22e2689c0b514e534461728ce096d3193c5b44ced89a603ec28f4b718c9e2dc2549c64f0be22a4a675c89b11161d2c44c4ce399c633b20e3cceb112e0d540e38ce699d733ac44b4c778e2610443a146cd8a121ea43664c6b888610ec2048ca8987f1ea442242ff8d4630fa12fc6e508ca0394427862e838f101c3778c6b0ce61bb412f81c719520bfc2204c6b880e01bc4ea8cfd0da60c6c3a285130201097e3778a9704be01bc4ea8cfd15d70c6c080425f880e19cc2f085bf15d62cc20e3c40704be01b403782f7038d097e20386ed0ce6097c17fc2ff04c601c40c2835084bf101c33986ef0dda110458c80710102097c3698c6b18ed097e2038441163210ec3398c410dde1bb44ef86b50912122c33486750b8e14e428985a1069a0d44394831704be0ac41ec4be78e3e21b4409884117cd343e1de81ff0655343628887409a170f1447c4d0980a6056a683c3d1110933b667688869a0b1664681c5870919340627d84f90942117a67fcab110d133f611a8417069533ee137801904e533e633886da900f0c644034099899e026427e4cf397aa142266fc67507492ac604f8cde84630c5c1fd83c5069a0d2c11a823119e60be417f8071107205f4558828a99ef1bfc47c4cf58aca1cb2679c3c5195210e2678c43905be32a2677c3fb087533b61ab888a99d70d944834ce386ca338a674c07113f611040bd874499cf0d6c4784ce399c623920e3c1c70881339629885271235338e1ad888a99c30e843cc89ab026a1c0c1c34cc183420da46604cdf82fa040266ec0b7005e043a4cdc5371335336e2dc87110e89048e0218124802f048c00b812499b3335c45d83651105335e1b183671115335666988bb06ae22e2669c36306b22392668c57b17c1333e06d8926999b241c665c74f127d332600180070429331e05f80b3111908361df83b51211081610682050011331649b8a771231330e26585370b1a2ff2660c0390a6a043a16cc2d505b2079a4cec69313392f2e3888bca997f0ec41c34cbd880e10ea5e9c5f317a532ee1bb82ff05ee100c0388cb981ea0d4265bc6b108121d0a65ac1850b8d32ce27c84f7015211144ed832c8f5b1eb43af4cb18b76145a160c2c1057a18c2657c0af064d32b60f8875a995707e430b4ca9837206a403844a982be056c254806095ff06d457f4ca7880e10f421d8b191001035e2aa855901ae1d02652cbd50a09328e360871e994314e43784c9f899614e427c4c9d8dd6326e32d846a99330bfc17b837913f610f451a87450e8e1c3c62086b4992f06f422149898a4e039418580bb13122d8263dc0b7015a1d5a5bdc0e506162a544f187db016e254463d4193832616bc5bd810c992b11942854c9393122a8a648c21f0436259a647c18501fd2ffe37280e50a5a119464685090d961b1c19d8bff0c653236372882510421f8c3c1833b0d9218ca645c5bb0a2e147436884d301fe060c3a24c89899614e4607899718b2061427c85550b91321e37280e508ca2ba253cc37d14f132161be8c709907109c1294c818dca088c520846d0c6531fe3c1881497e3169c5f84c7d86ca02cc0cb8a8f153531ee3ba875f0eae0c3c056832693db277c3a386d3030a27b263cc9df0e8e1c442e34c778da61c3c388834b0b8e1d1c31f86b4963305dc0bd8b1898eb0dbc62ecb9b037206a42018c5c98e70dcc638c65d0dd931be1b98c4098db1d14635c513069931a625f80bb12d503ae4a883248127024c0754c6792a22a6a632c03906161b941118a41187207dc0f68aa496332c641a64c63863208ec1a94c618b1e13fa427c84f0a15317e1b78bdb080e06a462ec86f0875316e30086270c4a1a4422e49ad935a202262cc51b0a2e061404c80fe959b147428d8acd0db2061c58d4c578bfa12243458c5596ee311662286228edb1d943b6804e953b0c2454e4c53897e1412628c4cb09ed313e28286c70c5d313630186da98971b1c30a4b9581762e52624c0b314c92e260fc8b88988f19240eb8bea988b009c22e4c4395720422620c65b0dd930fe2d3874092f30c2c4bc4b598e16161439648cf96b2233a5ecc5490ddd035e20486b481a7034c00180d6939b0de461e8bd9080606a44e6843a987b06e417f8442987714e43754c3986761f640854c37897e138c2828c3590222072619c65717d130c62a086ea81b7195422580da962b2c542464c2f8176278a616c9d709c130ae0ff832c98531a5c613c68f09192c8e59187d281b714cc05d80da984b21743e64c2389ce1b1c309478b8a0e1e2c0844c2189961b6a60fc7070db530760cc810897c711945f1484f8f52213a60dc58d0e592fc65f8874098331a2c5b14c178bfa192260ac531061602ec1ad896b130e0c9a609c1a106ca2afa608c3af11ed303e29c898a981b0b6416d874298130b4c6044b1d863a2c72605c31f02760e7a604c1df0515301e18583e90671288e29d85bb0a2e147436884d3152e284c1b9818301fd27e64a88811144527de18b89f881b70d9c0fc80db0d921b1c4fb8328980b18b432f40db83f2))) (q (ReplayFast.packedGroup 6 0x2c4459b87669a9b1d2c4a04d4381b622625bdc36f182d28360028a11141a30a449f4b35894e058258ac6c90d760cda506ca0d127d2b5e27289871545292e06d8896941b0f24386872a90c70dd45254785948a26cc5824093818202c43c280928ffb0edc47242ab800a28441e4805f05562c42119c2331a850bee56f82fb1419179658688c6883f1c344cf436986b2221a117c749124505464a0874b120d010614183c9063a01042a083690daa1b441ce83a3055605fc0a8820315be0bec16c807082a30f240028a1105060c74020854106d21b441ce82ab0c3e1b542c7822f0bca107c0a8461f840e077415a45e58b1e150420984110dde25340b280cb08020dfa20fc31d05060e741d1817f0b9a107c4e882cf0bca023c038441f85060c7415982ad03ae1ff20a8c5410c3d0106117831d0506001450883c90082032c2a283690daa1b441ce83a3055605fc2e38151083e0acc15681dd03ae218c20a8ad70b322c52431c5450ffa187e32f86ea883f05fc4e882cf00e2021c0908127068a2d020a8c2ab05060f2456f8b3505f610543b3404187920014508804116222c74141839b0da204e420f886f10c6054421f404180820a0c41d841f9af635d219ecccb125508be265853906d107763468d7683930c2c54a404185560f6c6bd831d0506001450883c903960104117804505660ab430f81d703ba197c6bc848d0b32128c0e4849f00da01ac0488ca9083e0e8c36d87fd02a212f4265841109fe338c19e891b199623fa19ec521031601cc4638d4d1256225c478890701ca00e41db86e7067a064c10f8b7a883f0c74368871306d213f420f85390dd22e041a741c993b210543fe839502c205e40e447fd8db628943fe4d798e2a19a436d87fd8c96132c23442ab8506001450883c9063a017c02b848d13b21054303882f0e2a05fc3fe841f05b20b741558678845f0a0c0028a1107920c741018adf167e017c2468607105e0b646be40418506001450883c91af2080c56f8b3f00be0104246822f105e35f60bf80709af335ec6bc83fb1ae935e6002804505060f24376837f086a276402b82b31af202426bdc00514220f24386859b18521cba6bcc49f097135de34a848c9aeb33344954767859e1d9a6b9c8c7126635c6328893893031d2449547e386161f8c52447679076107a300c4f702ae13ea1b4c283000a28441e4831d06d21d9c103860105b235c422a848d0d1a20bc15a817f130135c6300820709ee18a42cc868d09191d9e1b48283000a28441e48d010ece13dc2cc8157105320bc246476785060f2418e800508be128c25084a50ece0acc0ee89d102c20e5436d43698506001450883c9163a2c441cd870d1052166402f81390152032c27b84a308aa1d9c15981e904060b844378907127e231c1b48d6f8caa24ca1b4c89706d20edc01c8b8d065908e60eb81df04722cfc41c4d6d8a7e11a26b5c7071ad31cac253872c9acf00dc5594c7b97ce042c63d87749acb0fbc5a24ba5918223242ba8ba48b4712242d1430f817a0c3a6b1c7cf065928461e4813f0e2e219c5084afd879e058402b8afc9ac302ec27148538802214a6afc3fd07350186010806085130a244174be7833e00cc086485980d2216256dc68508962f9a54cc811153125d61de868503fe25d2417c715105d25d637f8adb12ea1c7a6aec0db1171356e14082ac9ab31c5c09f839e8f2f19bc3cb4d578372014c0b2402988b600a26aac5890e59354e1d0878901dd35462a08c029a9f07dc0f6875a8f471e8c0d14d4d837206ec6a5c9091a93332c4964d478da61b643a0863d0a2d35161ed83dd0e8a1c4c47c4d43863a18141018adc9a0b341427c4b478caa2d1a19ec10d0fb20cf24c5c4cb131631640c28d01000603fa640c35903f217c418586e504460cec3ed87df107e0b2c3c18c810c252e2e3288b8a8fc71f8c4234c078dc2301a5c5c5f10dca088c5518b8b0c65350609f81629a7f15d405f84bf0a462b1269ec7150cde0e9269dc13f10e934e636a86229a6f29a4617c5850e512fbe1bb803f023d2f8e1ac8bee975b0d745f14b1f89822c7a259c0350965035e38880d693370d6c617497986b225e2350c36517591a6e265899a860f1a6c24486a086030c04036830698cb0d84632404d877601325e4c36117912f563738bd49903194c6404bef86162fba58fc6c3163d12ce29a84b284bf14b412f40d78916035a4d6c35b135930063728c009a530d5c694423186d608c25cac3671729316e0028c5a98fb0ed463e4c5f879e317a59ac371166920e61e2883896230c74588498986b62622643c525190d2c6620c8b1898d314c46344aa386b22a8a5dbc369176d075618a81d49a470d846914a7d8c9e29f2608c3b718211fde1e787f69a6b30a446e4bb39766237259bc70f166d2d0e3018b429a67077c120477f952a1f8c3bf4d318aca1382697c5550b9934b63db832498ff17c425f84650a4a112c3198c7f09c934ae42e883c896712cc0cf847f0f1f1e3c0864d2987520f744f146f58cba1bd2693c68f0e553236072852b18392f5619d8c8d0fbe14243c18bd49087210c38f4d238446348a4b3c0370062259a692c44f0402184a691c65317fd34862968c42854b17c432786108547185430b85ef0c9a191a14ec0550006009c00c82a3053a0a941cf8091095a054c0a24c1787f6) (q (ReplayFast.packedGroup 6 0x260e36e86e113052cb606d89329583243406d891c9387261c1944983927223c41b7899915e103be04a8135138603ba101c74b0405116e0cb8ac0840724fc4c186dd1272080c39986df0e9a116c4f78c5115bf26dc5784a7f8e1a23e24f7c6df1241116e22d84618a7624aa101c74d06ce1af435f844504061484230853b0a72243c05d8a5701b6206449387d70bfa195c5b08329076607a44f788d688c31b7c399845b9236045c2a0890d01b6247420ec65718a9080e36f89210e9a108c12286e1020a080c475837f152d080e3a6841d125602ec26b83670dbe04144db845b0936128c2f6873103160e9c5c98202883b1d34082841d125626dc23089148c8329fc30944618d36330c01284a313d62a1c06881590e6110763a684230e66041449584d301f6146c28c831b000616f45f489b70c8218e4230845f06a61b6c34d849b0e1a031c20e81c493071d3436f8adf164a14842b2874d06ce1b7c36e86bd0d7e2cb4494891b0a72243c05d8d61158a036c40c83b3124e1f5c46b85fd13052cb629085650d7a1afc2a0853b0b2a243445480bb076a2b12592c92d0a76248a56fca25127e15941b386dd0b1a16543758adf1623195c578c93301b6245256fc913115e02ec29983b515c92af635f8d2d04b128963a6892a9307195c19486931305080e35f8325064e07e41014a11976624fa101c0a90406327c48e4a0d8896295a378c3730de1282e1bc8c7093a30f1c395494d878e2dec1fd86ed04c610ea4a5c0e513351416232850490c701640b1485f99220cea187c30f06591eb63d6822c9073077c11f482f83322b02414c1f306591f8e11082568f0b0c4c6b2476783f20d6412a46b986b22c12359c35706160fa45a2461f85d207cc14b426f86e609ba287c35915e1137e1b78cee895b258c514440d83f2286c5c443958e1a282a182c5950e590bee1e6841e855712e404842a9878a30f44ec8d1685470c2c1ab83248467143c2344151994211a208bc53b08d10106119804081ab05b40844041941a0f24141804110b6045c24486b301aa0542101c9110176224a08ec74f125503561fd811c8083045c24480410792001414182ab063a001c101883b10a60acc58b849f0d6604744ec81b902ca2c9406a411d85060f24155883b055a075c08b82b3093e2c5c0208005000e33c416f8839195202440b2811d01a9080e08b83c905060aac15182a9060a27441ca820305f60ad409c8b34872b0a8c463430595be231a154c2a307920a0c155839b02720aa2151ca0d07920c141518b1d0e260542182c245141a01041e4800514220a0c155861f063a0acc156867b03d235cc499890719a60e52151c2450792001450882830556187c17082a3056a19ec4998907127223c41b185e515790a8e17083db0792001450882830556187c0f4840c822f0f240028a1105060aac30f848d1622181c38a83db05460ad4159867903d20b8441d82cf060a045c35c885b081b334c49c88f10f0a24ca08bc2a305060f240028a11091a20bc09c81170ecd0c1614183c9000a2844246882f02720aac154c2fb118d0a8e15180051422123433d83c905560a0c417813905f62c441ed861f1266241c463883b04720fec1568d73127223c40f485f10c220d643f142a3800a284424683c905560a0c417813905f6231c1b182a3141a187c499867b00820c741198d73072a216c6a642a3800a284424683c905560a0c417813905f6187c2f2423384660f240028a1105060aac30f85e50792001450882830556187c499831d07920a0c0028a110556187c0208a0d0472045c1198cd505460aa4182867b1ade0e561db871919961d2c495891511e225044bc87130f9a1f4c3b1839d12d225842b285790ad60f6c20984150c22185c58a894d00e61aec2f984df043e2cbc4d589e301d22482182c2ab05060f2418282b4855308e448342a38466231a08bc283022e0c74302823b03ce0aa418241178546062c14182ab07920014508831d0476010430f8239141a045c431891504660a0c18e86050476079c0f488c71496240c44983b71729045e15184ad063a0a0c30283c910be010415580051422001c26a86db022e10341ca807102c606cc06a41178476001c631834b022e0402256c283000a28441e48b1702a620a2151c2330792001450882830556187c15982a3162e1234334831d0c0a08ec02088c7126612b448a42a387920014141831d0c0a08ec15582b310b60104003816102ca03541518395144a192c1ba834f01ee11a2151c23b18c604441a5423980820aac141800514220f24003883b1af208e41fd8b2d1622035458b8164847335f46bd8d79079200145088283107608cc15582ad0082187c0f4823905660c744298933118e23c455187cd0fa625a44b0894b13b201cc1ed830b12821b8448a867b063a00140038c9706f6035444b815b17920e542298a25054535f614183c9008220ec6bd89150176225c1bd8c969af70a0c1e48a0d063a214c6ba4b25887e110c59289d89af30f24141831d10a628346bbc1bd1aeb26044a047cf8f9e0422182c3c905060aac50682b310760c14141885b02a112b6325846910c6292a182c20305060aac1e482b310760c14506871900820014508861f063a1d9c48381510e260e7420a808f199624ac2c9846109591d9e14182ab07920acc0028a11091a) (ReplayFast.packedGroup 6 0x2d3e46385e51ade361a19fc5391b3e182c29c84690dd21c1c5a185fd0c920cfc36d898f09da2f0469c48239ae6108c082837f127e1c1c375864d1b3636346b987071046258c5a74d9b9b3624fa6cfc9391b3b1b8c4904d9b884604141bf81a11b361bac3268d73042a0d5446385e50a6a361e01c8abd18fa0ba44588d8711b9366e1aa89b7118e208c49c846b0faa14d401c86e30f22248408680d9132d36662dd8a13068a2b1a6cbc8c50dc622fa6cac9290dc6246a6c9c91d0dc624c2411cd73042a0d5435f8327064a02a405988229b0b1b946c24d9191de1b9c48f4d8f8dd6196c3004b4f8d7624ac49985e5169e25526c6c9b7125624e42c689550dc6187462889209afb35f44914d8b91d623bc6458d858dc623a26bec6e31275208e0f48d7d160e361c4114d7d9afa1ba46c24d898dd6197432d846b123e262e265898b0a35361e38383d5133d2c1e5798b07116d36163838d8512b61a2c27885ff10d618a418c831b08b20022278c6d509e218a26c2c4ff1b0718743944d7d8dd6269c6be84f312b61a2c3154d7d8e0e1ca427e8d1188b2186c5fb8c1e8b6b20c42da4c8f991e145a686c65b17d10cce1e6833301c2037447c8d1108592c761018d751285236e4a1874f125d1ff601c8aba883f25941924215842a0dcc1bc841f18161ff46be8b1d18160e9c6b5872d11b6239446886e507762414452865b0b121bac24686ad1a1a2d0a46dc3a70e5a35ac1d983b5119a227c372858911b6123432d86ad168634343754b1d9a960ecc58e4d4b919a1b9c46a4c0b8e0e1c4c60847fd842a0de41b98c0b0ffa1b946c1865b1af62fa46a583b7120d360e49d83b712091ff63fe88f29af735fc1db8b1c98170e9c2078c0a984f239437289049143228437288ae981722c41da8906967f36041da8b1d91ca1b9c47f4b178b1230a220fc21506f20e9c101890b083e22ce1d983b50752238445a88f90fef1c34207c72d1ad21cac159c589184d08562078215127e0ef446e423991c20ef44a14215881e085447c83af127d085610a87131ae508560828d7b06fe103c1d38203042a0acc20084350866250c47a83bf13b21b9445a8057127a08e4459823f072605840ad84a700461fda459c009008a04ec048849d02c10ace10a81051af60dfc20783a706aa35cc15983bf116204141bf8c0b0e8a1d0c58e800911660a046548b0110de171457ec8f10dce2482459c83b047e32a4358860191e21b9449c42b38e8a1afc47988c91afe1b9450985c5127624b44378cb7087e01c46548081116602cc532878d12a20ca455181e9126a1a5415b423f80be0ab458b802302c908560828d7b06fe103c1d383550406285c20083ff07fa10d421988cb128623d41df80710dca1b9c45a8057127a249411c823f042a123409f84d102c215942c3891901b6270c49b81e90bfa2cfc1c786da842b232c3018287055a0acc334868d0c8e24dc10a86e901b6009c011891902b6132c3004a17874e35cc3a28a170abe17042ac85c307360a046bf83bf1b0232a457e4d8191421b9c4544d7f91e61b9c4914a178e860e9c6bf83bf142e228424686e50d5a22ba50bca17163a00242468059050e2c2c41d82b29aff23cc24686e50d5a24ea6bec8df12120ef44684c1191f230441d489089af7103c1b7890715870edc49f4457819e115c27f420d841a22cc1db88a4883f2b0c4a1440f874e0d541018a690e5a35a439585651af6103c47c83ab075a22dc44f899f0b12234c246868b160e270a207cd7b074e080c082840f06fe29a43958d690e5a0d5420f8401161635e220fc20314d20e9c3968565119623840f983bb116a107c4e189189af70e9c1018105081e0dfc534872b1ad21cb44df868f1ae635ec47c848d075a16142c4889d114e036c4564d7b880235e62ac848c9ae7080c4a04a0f96061232207c719074e080c1b78d3b07660ed41d4840f11f2283c182c72d1ad21cac1828583091a1a3c44f4d3b874e242c3838d6b0e5a1cac69d848d0d1e19bc468885b1a9b0eac47c4d3b8ab216242088a59914a293e1d688f8881f1c641d3820307660ea447c8a0f081e238451bc72d1ad21cac208885b0ab228da207c2030e320ea447c8a0f076a0e9c1aa879d1aca104420788b5125e01c402b8d3b123214c439680bb040622d435e86bf0aca35342c48d61091a206452787d714b134ee45a859b1a7535961d488f9062e1c6450783a7163a1c641d383b3076a0ea447c8a0f073a34ec5818d4d16262b843a188e096272c4c2464d4d9ad6167445a4d3b8e32283c3964cef8b36256c143889e930f14cc4c38b6094f702ec1b28a7a930f261c5064cd389ee009427c4bfb89ee13e44f58bfa840733bc37086dd11de080c45c8c410dc233bc66986df11d214ec475820311720de43a688e499df1b7449c8c6f0406231a669c6e119de1b74477820319a533be10186dd19de2314696c3730ddd2aae2998aaa99df080c67749c38d7e02ec4e18cf18d7a14cc6b04aab941a112c5554cef8de2231a669c8b9193f196c3754c638cb6195c46146f18cb61bc24eec10b021e059c03f82f093071aec35f84f713ba13e2101c9830406241c37088f10dbe318c4904c978a72132c35d86bf193e13dc4eec0a9088a2772631c36f135d315606d89349727036c4814b4589a234ea4c1c2031306241a59ac98716c1)))) (q (q (ReplayFast.packedGroup 6 0x4f449e42158e320e9c1db83bd1822302c47e88d1062e104442d879d16660e7c1a58d33156218ec610413d8dc62492008c6bd0d7e0d5410a801106e62c445b087d5102e0cd4008837316221af405d86bf042a0d545b087d5102e04f45eb86eb0a42295c22288c504b72fa4495413d8d7e08541aa8b1116c21f5440b801106e61af419a801106e604f435f821506aa2c445b087d5102e02ec19f8d730d7a1bac2908ac514ae159422288c50a022fa459288eb13ce1b945068929124e17f462b862704b6081432c84d30a22028a462c6bd08d236145068d91104617f432c825b0c4d04f635f821506aa2c445b087d5102e00441b986bd027a0cd632e865b034b28346d1413d820a0cfc00883730b9e0d5410a8d7306f21afc58886bd017614c45628565034a04f4235893b13ce309c35e86bf16c21f5440b879114f603645068da30d161a4424683338b82257a09ec105067e00441b985cf06aa08546b983790d7e2c445b086bd0faa205c5bc80bb0a622b142b281a514ae11141998909114a1c1c4f38a0d120617f462b86910c4e123410285c109a204f42b143338dd6041419f801106e6173c1aa82151ae61afc5888b610d7a1f5440b8b79017614c45628565034a295c222856709261e4453d81a118260cd41998a0d12690cce35f8b6112a61fcc3ea88170f9a1f9435e87070e5a2e3c506803511da236419988ac866b17f4313862304b6081432c864709a61444356893f01471c1c3488c1f091a028c2b141a58a923614375865b1b21004619f8d73042a0d5408286bd0d7e231429086e900220dfc21181a518c222f45f480bb158a23042b2857311922e9450341a5918a148410a83550d7a1afc19a80bb16c21f5440b81a512d631520d2c335034a0414008837f08462314374898701b6363262ac355066a02ec46285210d7e08545b087d5102e1af45628565034a0414008837f1ae62de462a87070e5a2d2e1e988b08f4f35fc6678d80866b069400888c50dd2148419f821506aa239c48886e703f225e448687d50fa62fa43c882cb121e00e432a8bcf04aa087c19a821b18f50696082801106fe108c46286e90a420cfc6b9821506aa1af435f81a51726368405d8ac517d215943d3893b0ae624a437288ea8f4f36242e08cf0834b0414008837f084623143748521067e35cc10a835504061af435f85fd162202ec5b08ac50faa1f4c3c888170596295c222862703d2362c2b9857b1696045c4758039172a042c0b3833504a201fc0d287530f4e21fa6c5c5fd118a1ba435e8b110a421afc10a835516c21f5440b8a57088a189c0f480bb158a1594082801106fe0cfc6b98b4b08d214442808d89164a17545ca4d898e0e1cb42178744999f1c1c500498797d2333a22dc67b13cd0046008833f042a0d5435e86bf08b622f44c388c29a731f54631c8171419116e6c58011918e0044462845b1b4d244e29d8d9e88b71afc10a835508b62d843ea879101761ba46cf8be9198224aa22dc6e90a420cfc6b9821506aa244c3b88be9121e00e4329845b18c61d3c6c44c6383e60ba455e477192261b8c4864011918e17f41b788c50dd2148410a83550d7a1afc5888b610faa205c52b84450c4e07a400889070d7e0d545b085210faa205c05d86bd12d61f4c16587910bfa1ba401c8a670856094410c8649009f045c495401186de0cbc48385fd0dd21af429086bf042a0d545b087d5102e295c22286230cf6189c0f480bb09261f4c3e182cb0f2218b43058bb714220ba414b829b002200e45f28251009e0b0c0e98ba10ee12c4619f8914918b0cfc10a83550d7a1afc3758b111a7222f445c8b610dca1f544628817141a318a69ccb11020a0dfc69c8d8b867e2bc269cc423067e35cc10a8355020a1af435f89b708d636846458039172602ec5b085330faa2b143c888170aca042c06c851b09a233c449d8bd71b161b94494493b92761b944794cf19832279a5c9c8e70dca244a588c33f06de2c4447e88bb17261afc10a8355067e0dbc47e8b610faa205c3c880bb065e35cc4db846b1b420d145338cf10baa34e2588cb11118d28362998a0c868b16ec28b851d0da20d145094b118dd62c4419f8d73042a0d5435e86bf122a367c05d8533158a00e455d85651826062c597892a9b13245c46988a70e0e361e1ea89be88b71afc22d4b1196220cfe082833f1b0e0dcc1bc88e50dca1b9c47f85391b11361e19f8d870a72369457e4d87867e361c6d3c939120e1b941b788f09b4b0dbc4834da392621b944764da19b320dbc6cdcd851b21366647f86e31209361e375864d067e35cc10a8355020a1aec35f8657120e24cc2f288c706de0c9401c8afd11e2262c3ea87d30996325c31e8791059625843b38613066a111427d80a9021614d449585bb0b1616046c387409b1f16345fd4d8d92060dbc4114d3992020dbc4754c61917622fc1b786e711710cfe6308541023a0cfa630cc6106e6363a457c8a90dc622ba630c33f0e9e108c082837f1a721bac3268d73042a0d5435d86bf1266231c2f2892b064a00e43e98abd12c210ac309844518c214b449084cb192e36642c585811b0f1c3c2464c618d7e2aec63e80a918c222c269cc33f1ae626dc2358d9f0996145c2dd811c867f0cfc1b98d8f0a722bf2411c8ed0dce247219fc4231ae608541aa810506fe24fc4118521067e) (q (ReplayFast.packedGroup 6 0x33ec5fb491398b213ea484c70f10d524064b1861491eb104418b835291c308d403848bb8e22115431348a5879a0e7a450c1bd0bd920be2c684cb0a6e260a2ccc5910b31115622a848c8ee3165c2ccc69113cd115e2cc84568cb30c5c50445e1847626a211cc713062e1b6a101c3d51761069629d8cb0827b283449940d7921a1b9c47340118406041400886ef0cb2035c11c813d12be069454b890112521b9447588f5074e242463881c71225069611c8203020a17841b381a48bc30044377820301ae08e409e8d950cb236646cd85e1074e257c3b880bb080e148435e86bf16c21f543c88817141a364c6388d970072042c06c834d06a21b4c452423980221bb432d899904721e722f0c40717b6178465387468473004406b8215952224aa06bc65900221bbc1018105042a035c1b381a51ae6071c45d89091a29069619a81c71b2d035e0d280d7042a196400886ef0a421af435f882f135e22844708239121231c448a80bb15ca2d842b987d518c624d2484c407115e1b4c387834d0696144c3a382db0d6908e649d823917252386484823911f92286101894304722462417c2151b3d08e605d857315c9069606b82150b9e00443778203020a1af45348d73047231c40e3882f1b3e26bc4c387d5102e22841e988e1034a2e4a470c40713be1d1428985c113aa1ad424486690b42279a450c20314d2148435e872d163215946b08b92905f35cc0828239038e004463880d7042a196435e8d99120626bc47e8d39130d08e66b9820314d2085400886ef047220bc1b38d15115e365a417c2391ae6080c53480d7042a173c00886ef0a42041441789dd0a920f4c4578b93114202ec2ba8ae4915f101c3a28513069a0d44452c319181a0902417c23901ae085400886ef0a42080c29c8d97007220bc45783d3133d20be35f882e8473035c10a865900221bbc29081050d7e336445d8d99135e23f405d803915ca175455f40d7842a173c32c80110406035c11c88a511c2173c45283a7120e23d449d83af077e23e415488a091c3080c008865904720e9c47088f5074e004432c82030472238449d83af11f2100421e843b01161c4c3a182d106061ad42448a1691eb101c5ed843b01162c64369834b059a2c6a470c3a7184e304460583170822216c1a5874305ae34ca452c3a71b3235f41d783bf11f222bc38984010e8a1d0c21d843d05a206a435a848b0b8d08e61d3890b128624f411c83bf0dca22d462e88f481af0e9c10a865904060414534872b1ad21cb433d88a51386035c1b388e1038e345420389df0ab2293e334848c91c3004410186bd119631c452740d78406196410a89c3114a29a41d3872b0cf61cb46b485cf00221bb432686bd0d7623844ee8a4f01ae168468d8b931556368a527c93d126e246453e89d71419277647080110cbe1bb2470c20314d21cb42b28d690e56004463889bf0d16238406b848c938734ec61348e18406232c48c88e103e6270a452c3a70cb200443778203020a14e44cf8d99115e0eb447c8d1f1b35085600886ed0cb626643ce80110dda196c10a8367118d085600886ed0dde148432c865b1332085429c88a50b9e19340828a4f1622231c35d86bf007207e41928abd0faa1f4c17087910596258412a82bd127e2fb44838afd11ba277420380b308760f3c4584b119206208c58884070da61c441a6834b0c7e32d43a348a5840604145348b1d06ce345466c88a511952c761018a690c9a04146b98b11163a22fc45d86e7114a22e258ec6bb0d7e07e419287d50fa61e444b086110cf6279c2cd8c4911612c464818823114b101c4ef87450c7e0d441a5818515d5085600886ed1332196c3ce80110dda193432c865b1332173c3778539114a135c1d38105149e2c441d783bf077a23e438982151af6352c6c08401087a285c3a281a9090e171a10ac3af11f21c4c1d386ed042a2c6665389de962324246bf840717b6329c58c8c78949f173c58e48a5874e080c0828a690e5635a4396899f0cf616145888a4f164a0d9c4524b25913a12341dd868f116d229635d86bf007207e430888470fae1eec194825901660b844528cbd1b01293e4818823115a347c5274b11916a12341dd868f11c1267e534899e92271af435f890f166a2c4232cc0110dde1964592891312552c9600886ed0cb6231c0088659133224ac5488af09623243c506892692bf14e45488d94827b24bc49e853b027923164878595114d196666588c50022257c32c8d7318e20d9435e89870faa205c4998a0d1229261e38386bf16c20c9c1928911016607fc45388d312d70f543958d6b05661cb232cc0110dde173c082895f0a9235cc32c8423076e0ea460588f912d624ec18b841118d925ae2118d7318160e9c4af8011118a31c432c86ef0a42080c35e872b0e5a19ec2b2896b1ac220544b0893914fa24ca4b5c3a911f20ecc5c988d3082235924afc0110cb21bbc29c8d9e918b196400886ed118a197a22dc56508b5231632c81a10b9e0d9400886bf1ae6367c4d788c7122a047401c893f157e1c1c1d383b3137e237232cc0110dda196c4cc879d118a00443778d73084614e432c83a7181635ec4cf8b3e918b0044376865b133235cc19f86590f3b2bc4463465980221bbc376865b133235cc1b28521169e332a19fc4230752302c47c831708220d2c31f8742866b) (ReplayFast.packedGroup 6 0x6142e484870b0a34623cdc79b16d9210643688411026312c2704abd854607fc4994863827e1624431422b839a08aa4eec0b113b922261e6888895570df44dd42f385e6356a53cc3b312fd2966294865308ca329250ec3cb0e1a1b6426684cf142e33bc1438b550e5d285e1ce83a302fe0512504c0c108a62b5a500c469067d27762618ac493af088c3c249cf86121b64571833890c7032443140f3818603ca4e1c2231525267e05f895c92e7115427e495f8042117a19fc65712bd03ce18f80f3067d25ae395872d0cf615946168caa911304fc444495f8bfa2fac324800503ae2d324a1c693112524be19b833901ce324248cc3e907c6238a19fc4d3067d2416680802709f5232e18688ca883f1b14360841e909f2a4c2948465109d15862b084d4912b04e444a430f861e0c4465748ff8be219445f648f791ee24ec4b947ab8e1a1b6a114c0c30011069e3ab87ab045100f601e80c911fe047c0d3807091ff00fc0d9811e8c03069c30048e191c20d42465cc251451224e3868892916b254440889ce91671514486489b862e0e741a5889985a634ca44ac1a702b5187e1d9861e911316240af482f8aea02fc57c482387aa267a3fbcbd104fd0c3e6a7830e8d7716b4629430f861e0c92275c5850b2e13ac35d848c8f4f167402d81648ef3250435fc92b0e9a241a35ec3b506591aee3848c4c8bc3001c2f0433f8276029a089c1130e8909ce1e889be847b032401d81b30241079611b8cba82371c3c3bc41138b8a01c2088c237197609ca06bc459041e18a2014c1bf035a01c2008c111120a004406b853f1b3d0046482837b14d6079448280110052035c57e854706f6101c08d8cb713be1d1431f8b7b06a2044c08c80f51632110403885c710de020c2aa855f02ba0f6208dc6d30e2208f41a5806b0c7e171c3a340d793e62412014c98512090046482837b03ca2a3400886bd0e321bb43778c410a42151c01488230fee035c22581f91112211440b84e509c202fc2b287a680531c1c65b840713be1d1431f8351069603c4089811b023203d418c8ba7088201c42e382130106121c0148008802300444cc837b112d0796008833f03ca14fc44b41e580220794377433f802207944cc86bb113622cc4b8882f067e22542a386bf18de1d2449b89191196112c2b981f90caa184c4eb88fe912b300c44d489193de2502417c0111166226c4b881e513321bb43778c410c9a151c35f89ef0d7624dc48c88cb14d2112c0fc8613108a205c66288ff116a159450046f181ee27da35fc92f0dbe246a19fc9430dbe248a0f2c37b06de20ba088c33f002204440f28d9b0d7e0df453546bf910e1b9444a41e58222196c19f81e514f224120f2c01103ca18de1be8c408c0306cc03841e5910e1b9c4474111867e180448386f1067e224446386bf15fa335452881e50a7e35bc2f289331256270c2dd844508962454265896f09f6044456341e599961afc57e853f19aa1aec38386eb14a2193431b88c711e21794499897913861f4c222844b12c2245430884cb192e165c33d84fb019a0314004848d15a2079459b46378dd61c1c2e084d11a8e1d0431b8c1e91270f2c39548918de20e9c60583b7076a0ecc49f888d8e56220e39688b1162e2372159c89d056622da3fbc8b90dce22fa35fccd50022222c443837f0dca1b9c44a888f0dde148429d8539112222344af801111061af438386ed1332193458788931112112c42289c3102e0e9c67a84e08c1f1c1c3a1445b8e22115219fc6f1067e183c46d860f06e626bc63980110d7e222c0e38893111a1bb43268a97089622443a7852f11321c1c3fb845b13860c9c0ff8cc7110a25ac440460f98de367a22dc6bd0d761f543e9881712c2138422d860e924f14ec377846b06890cfe19f8a6312090cfe19f892693070dd43774927924e367a19fc33f124f241446dc37514d50cfe483833d11b6195c32686f1120a0dd44b8833f13062304493890f06c607e422589c29307260c46349c38d761afc50e49838e0e1afc1b18983064a1f4c4b08915111224ca4c1c1f9160e24744888d3f115a103e1ea840e92bf1d3c44c490b8a5e14a4486423d95da08f2482c011112d236e00886ed06ea225a378c6f111b523fe35e844b0a5e138246dc9410dc223c244dcacb0dc21b7c474482f91361b8444346f1905e004446d888b12161b7436f890511fe14fc37848db91b6257c2a38d2c92bf236c008895f1a1a22ca46dc37311b6260c29f80f7159a261e64d86f293070044448874d1135236e1b98c410669222635d865516dd20be444882f11b629840088cea91b720bc008837519d520be4448011105e2a5c37785471167226c36f888e905f222400886bb0d7e0d541ba889b1116257c36f87f7111e2fa4326865711262c3c4178325111a1f4c2258b86911322cc444898314d6261c53588db0dbe1d2c49148b391121bbc4c1853f1166261e48586df11fd22ce45988890dda1bbc4c1853f066a26644b8864d0d761afc4e188cb126e24641b181f9130d270e36f874d123522ce44486ef130614fc1d389210dbe22cc485488980220dd44444987889628724c1c0111113226c445874d11211fde1d383b507660ea444088850fee222219ac3350dba1b7c48f495f91361b7444a493d8d5a180c325493b94b20ed41d488a281df05ac0774929846e))) (q (ReplayFast.packedGroup 6 0xe1412c82bb0fee10ac071810c8c3327bc59b45638166264a1f4c3e9144a10763868c1b07962c9446388b111ba065c05989bc87d300440fd886b11790f8e3a58b1707c623e41f488f1083a004459b870d062e28942a089550dd61a443458619131e123220ec3e9083a00440fd8915144a1504377837311e11076082841d06ca1ccc211874d0e6e109421380fd03f6244445e890f03f2195401c8b2504b2229c3da80b312a20cb207ec70d0a72132c6c789af0dd60dfc18b80fd0f5618e4235441d901a1cdc0fd84290e9a0d941f483e307b6243420e88a5007221ac2b186890a5a02cc586899290d724440fc886a921b203439b81fb084e10a41b28af310d60bec4638039121a14b44c98a1d816622c24c9ca8f0659243601c891d11522d1c0598c670f6921ae21188bd121a1afc01c852d164a31f4453480d87d20f6c1d988a5076a22c220ec8c1083a22da344c70d113e22ac50e85411b1d158e46a891b07961634467451f8a3e264c2b146818d121a0440547658e2a21aa25ac765101a12d25c8c74f11d52dbe5b784f8970f0dfc5484b6f99a6031c0044b6d8e9a23024c5c539131503f629c84cb01f92da629a852d12352aae10c8a5c88bf20e422f84a30561246601380088e971ccc2118897163a1d2c555874b112e24642118733163a2d564db89389233225c59f874b0e66108c3bc8b1d162e0c144b88cd5118e182c47883e90d721f6c4a88918961f115427b4a1f86c60edc00882e903e6094c3d987b51092254431986c906491d2e3a5893292330c2c2c68a7912ba2ecc0548b0e8e97225c3998423163a287c44b8b3f0e9625c4463842319aa1ccc3bc8b1d12320c1449f49198e66108c3bc8b5511f22464380830d03f228a43e687e5070a0e1c00889690fa60b2c49f88f10b1a200c40487d1043602540b58d6f119617cc4dd82590fef0ba417687f6937700c44dd4b558e66108c3bc81f9127e23c42c6870d05f60fa4185897912aa1cb45fd88b10f9a1f4c6b7867b0796132c4b487c312c223744908809009232ac074844f125d232e46584bd19652d3e4bc89cb0d712d160668008967f004459bc1fb12292c762a387789627132c34d8be919363162588c0c7019e0022587cb3d12a92c160b580951aa5158605285608aa713042a9429d890e0a720c9c52b032520be291882e8d77148c35d4ad38e0e280a497c6e7125d0a76035829c8eff1b9c3bf40a38d16028a4dec3b3137929663718a5891970044465411186d604420c9c0e3032522961e688a4930f14e44c3400d80ea0032427c6e3109d26b600889ac93c700444f148638792218a53cc36314f11aee36f86ba93871b9c4e145e186321782159c4a70565252e373894a953b00446944a938ca6320253fc6e3161d29c632b8c56933700444cd472f87aa1cba531c6e3162129763718a928de30db43784a11837e2fba4cec3d11339202600888089007004440149d18c1628424afc70d13a120e6252895e85a70b4c41c4a5581620c4419349e9828a337a3e2c197016a042231bc6c30f8907ee0fd86370cba289458b8be9060a27a444b8a550c6e07ec63988f093d30df44f4473583ba189231bc933162e1cd4512830503f62c4c4fc863714c614ec5f48c9b0cb629744774a6391e229561f4894b124118de0fd89390c6e225a4fccc6f12711cd63168a25162e0c14589844b08d629544fc881d0e6a23c464389210a76297622589f90fb602ec4ae8c070faa036440b851b097a283239ac44b1626289458b830514aa27e440e80bb0a6607ec1b98a9712422c4439a87a294ab28940fd88970a8e287e1be86ee94132c9445447a3897e29c4407846510362b4c54e478786162d82359c52514e107ee0fd88c6883b1c341e588930f0e1a3c3968583091907ee5128b170d662c4c01c8533060a02ec39984d7165a10743d188f9061a1c045de83e315761f343ea87d30fca1e4416583870216025449c8653163a10ac12b8d4f044207ea3d1cb25128622c401c8533173a31f23c3c59114a91ace5128b1716261ccc26b83050d66182c20e889714c623c449c83e906162c143ed895112ba29e405f8bb311ba22c42ca8a5c883b10744db46b38d660c161d48a7f06091ace44b8a631ade173c47889330bca0fa4185844b12f22b1c50f87cd0fa61b1c2fa85f312d21f944b08c070d6632ac10f867b0f46237444988f9070a0e1c13f816b012a1efc3c3875b01da149450447a3843e25e44a987f30fa60b2c3ea881708960ba43438b47085a00c401b816719221e8c4d580b10ada139a182c3a7076a0ecc1824b3598662802592c59507292c7601c8a3d172a1f4c2158b9083f706440fd441d822e107258dc03904ad2c4e1b28b12962f1d2c49f4b13944a0d545308896953b21242f88b69153a2172588c4bf0a4a1412587c64f18fd2c1e2f88651170904de2a884c3026d1176010845c8f8b2ed4553476d857a1f12006c00d0ed9233e396870d119d2be62c48b4495cb1e345324ae38f2a1dd254dc1f3172926f61b282e903e610b44de8a9a95af130426181348aff124c2a7857e914b23c446e870d0e5e0c5c452813f16251f163e282ee959b1144274426f8cb608dc1374acb8bfe1892397c59d0d2e1cba54cc9511531277618889dc92e71b4438b871512e52b1e4ed82a2937700dc6484987930e132c60789971376) (q (ReplayFast.packedGroup 6 0x199a083c4650ca600e429985cf01fa06444768811020e088412b87b30f72206c3d08642820f1b8c23284bf0a66232c3b087f91062206c53185090b66041c2a648ed8ca61ed43fd82570442232a1a2ca970a760d12465c47d08fe111c25a48a583762bb241bc837023a108c08287c58f8a2a5c29d8c9f06fd20de08e846b020a1dfc3e2c8f100fa1e7e4a5892088eb119425f853301761f343ea881b10921e4440b8a6315d2337408789c70926153406f803508ea2aa42d982c116711e3e18587cd157625a43c5c035005e1862321c18b097e1b8c2328a630a1211fc2d38107095e2f842b285e88ac31d3c48d43058f1e11f20d2c30d158904de05a876b021e02d40cb876b0f3e1f140a6814f00ea2c1203ec0fd12820f6c07e84d7020a00441b280bb034a29a43a285a700fa140425f8527026e06842b081e30609158603e836501fa0f6c0d28a690e8a169c00880bb026e2df407288f08853251c1ca4137885204da0f1c7450c1e078c4f78ab1030a0f2c4348101000e2b8209bc4d700fa149c07e83db034a29a43a285a7097e0d9405d80110a021e2c06c813703c60c1647c83a9130d078e3a2860f062e196447a89ef06e6078c1e584d515c2190c2b0413780fa0d9405d84bf0022149c07e83db034a29a43a285a70f1603944758cdb060a04dc2468599142a23b446681ff147a1f541fcc8170d6504de2d3860f023619a447788cb0e5101f621483f911f21a843e987c30faa20dc3c8830d07c20f7c1d48137065e03f41ed81a514d21d142d3836512aa14c46098a7b00fa15942ba872d13ce2e3c49083db0c1e19a447c85c118321a744528d3480fb27742ed807d1aa522961f083df0752108c14883d70b3a279c5e081ff084e22924aac0fd14d228244aa891a942b164434b89e6941303f453489eb942624aa452c149091e16740068a1513cd0fe607e83db034a29a44f783f9084b0f2c46e43f987b6069409b84250a6203f453489ef079a0e9c1fc80bb06ca22c42ba88b50f1a29ec06c865906e61eae54d88c6884b03f41ed81a514d2135c09b892b0c1e284c470860f14261d142df8cdb020a05a424685990fed04de2128137114a23e209bc1a501fa0f6c53483f9026e23c21fcc19703420fe45bf891b0f560f346b5872b13432c2c24643f99426282209bc1a50a6603f453483db12aa24841b281a501fa29a41f283e701760c2c55d87870faa20dc40b876907020f6c3a285a707f20f34495813711611a464f5869113e10fe66b589a0826f15d45bc83f90bb604dc03e8ae2834b069449f4a4f86e62f62465c565119513563a284d506a505a663781690d6927be3a1872d0ab227ba512c67505ae1ad24f7cd6911f51356606824103c7001c0f186db0aba13524d8c4c109c526863a287430e5617043348c1918521a7247dca4f0e5507ae0f581d5843a0752435c05505611eae2e08af887f315d40a642b98e0e1c4c47d41a581fa06944a042398302157c2e341a5823a1eac1ed8365017610a411c86d30e2623e435087d50f220694293810901b20d341b98a67118d069611c83db12421b440d242398f560f6c66d8429076e02ec1b2801109ae284c3a287430b4e255425f85270f1603641fc82b907be23e432c88f506e621ac44c824110d2078c11c486b8c7e190c4638039132607a42f2873583e61cd446e43f987b61eac1db895506ca1d142d38011017610a429384bf0f16036443585bf01fa0fe44c3c6a1061a1f343ea8abb1036205c629846d09c90fe619788f907f223d40398c0d00e125565098920834b16ec5f481a50e8e18f4235486b82e221aa470c6750ce2158643482398ac208e20b4c06d06e633f457588e081ab05a406a490d8d6630d453148cb88ca30da453c69516ed1eae3d588a587ba23c23d5c7ab023921ae0b4816d0f151eae47c83b70e261eaa406c0bb0f0e149c3e7c0e50f9d1fde56088be8f57108c0828ce307b623c450980bb1a8a24844ae85a70f9a206c3f6477f8a76322a3a6c55f1361154e37e856b0aa51cde3898a12862b2f4c3094279862a09e451046bf91ba231c0f98a3c82b31c540ac445d894a117235ecc450c491a6e05f86bc8c330cdc19c8227044a2a9220ec6c90c290fa603b814e87c7133c004428f86fe26ba0e2c4bf1a721a8207ecb170e96041439980fd167e071429c828f130e0dcc64e8c88851f14e454b83731625071651280fd038a19746188b3e838b071451241fb92a20a8a0e2cb3f01fa0f8c58b874b0a821bbc1aa8373193e071447c8701124224cc478893901ca0c1418585f113c61dfc05484bd134107162a086ef06e62c944788921116214b40728197016626b20acc66f074503f607e83e9162e2cfc512853917d2163462885f51b0503f61f4874b162e0f8c07e8b6d020a108c29d801103f622f420e815881fb28941f48b170e960414211853b01fa2bc40acc4cb0d36330c2c68bfb19a613dc2448a87094620e424d873102b203440e283d7000e3324036808b051d03f60828733084603f457843e9962e0fa421186bf0c3215042c685f512aa1a2c3058bc1099a13dc30e86ea8beb1b44384870b161d0fa61f18b170e960fa42fa88f88d1307e432a8b8d0c7307e451445f5944a231c1b28701007235bc30c85410b1a248429689330bca0ea418688cb145217cc2fa87cd0faa1f4c3f287910596) (ReplayFast.packedGroup 6 0x1ec463870707f223e41b98c7311ba3104383807d122a166c394867b126624e40ff84ad054901ee4638ccb00560dcc03e825e8057052403e81e30e0e00ac46988cd0b360bec4ff830b0e5223e433d83dd027a236405188d501ca072454e87db0fc202a405b80ad12a21f9c41f8791054607c43ad87c904e2235c0d0852b06be34d4086807b05de152c03382bb0eb20e0a138cc31147e1114523413d8e322742015c3b311e2078c13e859b05f623e401583dd0b361c1c051892103921f6c4a88abc814714e42658bfa80571c1c39487710d16123421588c7034200443b887070e521a2c24684cd06260f7432e86eb0a4214e449080e503920d7c09e87db0fc20b8405489510fce1e443d48a31021a186c310802b131e09c40f083210146169c28386c305260a8a215c4cd0e0e1ca420d865d0c3a1e4c460441b986224aa207c3cd072a35a4395858913410ede4ac84ba86a707fc15141e39996078a1a2c1db06410c4634282e583fe0a92149c2930709078e03e8423020a078c46f88dd11e224ac082827d0b1e15046188c9f0c9a197464d8a231b3624fc64f8ae7127224cc490830b0a5a11942f881ff01ca32cc20f84bd0d9909f603e891484bf085448a42578b4e1a8c12f41e3917a2e1c46041c58f9e25720cec201195904de20b835280fb04dc03e83b5116203f4534807d074e1cb42c483b31a6a1caa09ec0e5135904de49f83b700fb01f4077c0fd128101f61b280fd01de135c082813d033a01f408e8d4914d2078c47c892b061a02d669f892080fb067409e80ef00fa31bc05a892a80fb067407781c500fa02d62ba8531016a22d457288c680fb15d42988501065e02d41b981370dda31c4326807c826f22d43f8407d8aea14c405a819700fa10b449c8933002222d42f88a73109604da0e2c13d1255067603e8257027a03bc2808533125615d405a819700fa03f447887870616266c45a87d515762b1407087f10fb620d440b8035098210b440184e9057a11cc3b085b50bb504de1608137103104f629980fd01de135c082813d033a31bc0e2850104fa11a453481e311f20b9453885fd1332195c2cc86490686336c24641c5827a067463784d7118e2b7c29d8920833b07140ce8501027a03bc07e84d7020a09f453481e311f202d40cb88c7061a1ff213ec8c717ca24fc3c6881103a507160ce8501027a173c07e80ef09ae0414639827d127e29a40f188f9016a065c03e80fd00221a840e287cd0faa254c498881b0f221fcc531842d175e11d213ec27d02790b961728be50f1a254435042e5838a230a0e9c0b519a1067609e846b068a248209ec423020a1f1408280ef032e01f4235877f027a23c403e894a827b366c05a88e9123e1e3c4cf4107829e126438f40ef86ca22c408380fd14d206741fc81d30e32135c08288f901de293c20786a10faa205c67287cd12a61fcc3c887e5061a02ec03e813d034229ec6098567085a01ec18884bf01be038c2498ce105ca0b9c45b431191aa26f445f413d8d421f5440b87910f9a1f9405d807d11ae23045db89bd03220c42077c6a10faa205c3c887cd0fca0c3419780bb00fa1404299813d0aca2b1455384c1070e03bc53d892a87f30f3451b413d8a6603f4534872d072a0f5447c86a10faa205c3c887cd0fca0c34280832f017601f446e892b034229ec2b389bd01de231c1c38c730d8604f20e9c19d017603f40838a6909ae04140e983f90aca16442c1848d083622a40f184bf0a4e0694451441b820e16ec4dc86ad124d0fe605d80fd14d2135c21181050e5a279c20d88a903c6228c1eb86a10d261f541fc88ac83c710440f1441b942616ec29d8b2f15da02342f14311861a0c441c2838704ee0e843cc882b15ae15fc56241d3820e03f459285cf033a02ec0088a690e3201f40e987cd0faa1f9440b88f9061a10ac49084bf0a4e106c5f0442b8b2a284c4528b2e8837124c188885d070a0e1c332854f0eb90c4638187050c6d074e35088f8833b22c408381d30b121594211807d01fa29a40ce80bb002214cc45a87db0f1a23c4495830b0f0e304c660878b0faa231c49c88170cb613a4537844502d227c449942d78ae22b320e9c107072a094447c86a10f9a25a44a987f30faa205c3c887e501fa29a439683d5084601f40ce80bb0a6623c449588dd1336038406e88030342304c2b3842d19ba01ec1728aa519c20e840e984930f322c7a0cec595164a279c0ce82578f3e23c20ceca130b7606740bc89b905ba106a128c30b061a238a0ceca130b7625640ce85e883a313442e0851e833b127c25d4169983224ca08bc1790835041e49f811d106e041c63781170fe2254451e86a103d223e42088cdb0236123435f88a70bc9045e63784d70a66231c01c8af11332195c2fe89b717d2045c4908649097e08641a181d119b610ac0b48a3d0f6e09420b4c1e90e69041e41b84d7020a041c3f889510d4223e4389841114261d0c3a288e10b7e05a435a825705ae33fa083c83704fa231c49c853308d60d1449084bf03a20674215810684fb02ec008837318e62a5c37686ef0c9a148449c8933124217c43d1871b1559095e26b8b610d420c2447c871309a9074601c80bb00fa10b45ca8a67137a2aec17381d103ee1e343c886c50d920c34188875b102222d447c87bf092615ac38e8713082209f440287430d46))))) (q (q (q (ReplayFast.packedGroup 6 0x18163028938846f08dc49c463d8c7a24e232bc6571271196e32d8938848718b412142418c5a090235ac62d0d69192e32589388c8f191c49c46498c9224e2322c645127118ee31d89388c07180c49c45fd8bfa24e2235c62d08d51e2e4cc89388eff0de4377477d88021c4c3a2473788021cda3bcc361192515ae2b589b08edb00e45944759912e231c4908d2311e11cde38987428e6b1a143b18aaf12fd1c6e38987430e8a1c6c570839d07360c7c3a6471b800e0c743a6839e8e07112c61146c3877e15ec45a46bf87f60c5c1ce46af87a2349a355c3d510ed0466014811913a91a86221843d05fa2762344c1f313e907160cc81c48cbf197c39646778e1a0f1c396467187f60dbc5994667861a0ebc192411393f6044a1c4c30d0711158e29a80390ac510ae21587d4847b040c11e46658302171a32fcb650e61190e200873689a304ac1c3433b888610f42028aee82ab0014003815501a10bce1e482f302c10b1e0e3802a845718fc32f41098332158a06ac4d10a2e28bc2e0877880d3039405d830b0022203c40c896910361f5c3b581c906762ba4194810b02120354163807900d211943d7822a8c83190447f41bf888610ec0df89d88c33186439c86c71321048e3808387144204ac0968b52802f005c09146418d0a210a22fc35908bd18de54689148c431f7c3f087830f52296230dca5d12da0a9230cc8790e71182619d833702da03b22f4c70f19f21d0a2dac251064916663878bf48b0f258c5c4457f8c9a1baa24bc6870536125c30b457185d2158601c86888a9f1b443858709048f2184246422b848e08aa2a6c44508f1152e2328bd48a77335c47b451f819e116427f4509897a146a26ac5f1089619543208a40895b02cc64641738b5e04ac285881f02e512262fe89b709da1b6a23ac51108d111ce1898bc510bd02e605c877c87ef194c58d43f588ca194c111830b00220c943e687d312d221241658a49067618cc52083f707ea039c2fc896688bf2a8c3e98961059619540fc85f117162904236861288b7276c19542b183e60ac2215c81714ed0f2e389839d144a1d0a1d2c5ad0a150e4e0f9830b06b2088c57d8a3a8707195c4db8b970a822cd219ec30d03fe0eac192430593b21e5a179c3c919520a046af42ef90d2226447a42b18072264a149c53908d10a3e243848b0d3909f6386872c84d714e462842678e2a285a0a3c70d0e16051a132c3dd0f95083627e890908b61b6a0f1c2e9118d05de0bb810082df133c266814682c705bc404405d83f20962023c8590d5500ae463804700561ccc13e88230e0e0a44211806311f224ec0b1830d06e631cc6378a91135e24cc458892112722dfc5b480b3156e017455d8d210f9a254c1ed803501c621243f98a5d0eda10b20b1c73304fa208c211870700c624ec082829311e2078c45840638796268c4494047808e231a02ac82510a2313a023c27d008e0dcc54880551a9101761868ab71a421f3406c884915560d4202ac37315220472023c33d008e23e41c1827d00560a442a086eb0cba23c402a8a1d0b1e05242118c1100aa02a405b80ad134a13fc26784cd107201740c5893f00c6248202ec15d150a179a02aca9d01ca2482023c16304fa011c2a08521070601545c888f280ab28745bf8423041a07142b08922808f108c0b1820d070609f4015804700aa332c45580b305dd015647886eb0cba2a44135826704ca327c211820d05e6015450e828e80ab1c4c66d82b10e8a1d0c02a805d0b7e1234357807085e7340417986d90daa2b72179c3e31a01011e2118163041a0e0c054804719960bbe5bf88eb12362da40e2404782c60e0c13e802b020a0bbc0688007008d0bbe13e86eb152209ac1338c9f084602a40b1820d070600ac00e82b111e20a3e4ae89cb051d0ac6001871319b61d143a1874d05de1234143866905610bbe244858b0d6a334c14086d907490a3e185800b00220f6c20a81c900e6186448f40478dd61974548826b04ce041421180a9041a1c4c06884cf063e1b6c147866b0ce219dc3a1845f05620f6c27b80470aca23c44ae89e30faa03943b488a9032e053a0b1c27d02c6332c2a0811d12590b262c38d4082c709f4015833d05920f2402087131522163c3758c9f04ce09ac58884ff10720bcc15b8163055a2e0c1c987428593197437542bb8d1a2b2a147cc310a82327c32e8608839f0c6c590406387ba07243ed895105460c2c37f87e7070a073c3ad87bf0eae1f1c1c3835f057609fc177848300c61d6212bc14510d10826104886a814717c4051402f889e00bc182402b918e0a3c13e825700560dcc376864d15222da45bf8c7318de01f412f89211272367c45888dd12660ee42f88465016607fc19689930f9a1f543e98035103621243c8896115b229743178109054a0b24071867f0d0e26aa147c25704fa26bc1b988c684af00ac211810504ae22e444e88b7032e0ee414788bf06fe10ac377428f80fa22f42118105051d095e01588b111ba23c41dc838303c7078c49080b306162ae464641e384fa065c03e80b303c6095c20d41e3861619743758c3103c60394690442b861602cc072852118850e0e082827d052714e4375865d1936262a138c4a70d3d095e4788105193624544c5892101ca0c2c0598d2083c7243c29c891a81471d0c12b874480f71b3c45d402b8056) (q (ReplayFast.packedGroup 6 0xc1a012c8f9120e0764002801d0199008600481430136091a00ec86709ae122c336866b0cde1e5c1ed801d02d234d41e086bf19ce1afc478802107760bec4584021861625f43e6896903923084490401d90ce0564337866d0d7e23c4335848b09ae24fc1e080210012285c00e804106f2237418388c7077a00e46ba8be30705008605286da803b19bc33686bf09ae219c1e0848b020a0c140048a1700820c1c61e89af0eb21e2a002c67b120e001400e866d0d7e23c401283a307361b640a2893f028224fc48381511256150454884fb086611640138021055a0c1a0a8c7491281051600e866d000a00941d1890707360ffc1ed89410d7e23c4370848b09ae34d411c85cf0b920f0467382fb11620eec059895d13c61f340728969124214e44e74025920e001400e848b000605dc347802502a20514037806b02ea05fc0be42399256163413e417d920e10fc21e8379060505462cd80cf0471009624581771a6a05a4345866d0d7e23c4334866b000619ec222802500360bec24588b104ce0514184817502fa07fc1dd8151108e1f5c192835506b6047c44b41518c2e0a943268d6f0c8a231c1bc815082ef19b435f88f10cf624fc1858177088a1164013802112660c1c156883b05f222c446385e5077e0d646b78b23064905de33d866d0d7e23c449f8141000605dc11c858f1ae908e64138d57060905de24582670db2209c27d85410b45050624580031282033c01288b104ce0efc36c854912a621b42e0401d800a241c06682c9073608e400e802302ee121c0a0828b0d3d05de0028907019a0b241cd839d0472033c001874d091a051424f817d0ce224fc06788b1077e05dc33d8658873b129c1ce4239873605dc11c86d9104e21841cec55b091908e61ce86d104710b261ed89d907f610e445880cf00a6355c16484a7091910e64788177127e135c4a0867b077e0f0467380b312ba278c4a980e510da248426585c0878318dc44b428b90de0ab2002c9070cde0014066c95b0ced00163378907019a001414584a71a050a2e067866f02ee24fc6ab882713b2356424684ab1aee0592066c66f02ee0c5c1fd885b019905de22c84a30d31033600180cd09fe15140bb40cd800603340bbc3fb0cde0dbc5bd89f7181209ac0bb82a108710016458893f0cde0014001867b120e161c22c85c311ba09c434f828b078209ac243849f00de0b540a285cd0c861966066889704d6248447889410a921f544a98ce70f2221b425685c1125613bc2f1464392e6209c1cf45c388b223c44a0866f0cf61a5424684cd077e170443887d70a9213f42c08d748b831be438f8d750aca1e4a2c3c93f0cde0c1c34c8281094e127c6ba854112f617b22a4c0a9019a257412fc35b112d076647c825f03b108e6430848d0d322c0c4ca41d9920e100432c854908022c2c38987450e8621940ec86d70db20c7418f800919a614e42a0847504720e6c570882b054210ec1bc86e90f5d07662008b0b10ca1c4c3a1885f0e8a213442983cb0abe1234251826b03b21bf43324549920e100438987431616217c2a484a30b0e214c1e581d90d2a17020ecc30715c207644144587920e1004585885f0e261d0c3a289150cb20c742c3871b15c20e6c0c085c318d6200421e45c3927e23741de89070e2610043a285a70cb223c41aa837b112e02ec3c386fb0f9a15cc40d892b0fda190c4904587863e152438984010e8a2454478867b0d2a24cc2e1839b03021d34437843b087e0dec1bc8ca9112e231c3e380bb0b0e2a8a2e1c5490d2a10042e0c2a108760dec1bc879d112d15262008b0b10be1c4c3a187450d321a7c24685c10b72157c2e1839b10de20ac21d8b5506f61522432c4a71af1217e5038d6b1af1216e2538a0e8dfb0a84140886a84bf23e448384010cb223c438983a707860f1c1e2893f1162097c48a80bf0af61bee49f83070e6619ec3a186690d3e123c37d895d10b20d5463888c68df71f544a9881710da1c7c37d86fd154e121443f852f0ea5097e48388f9078e0f1445883c3074e100432c88f10e26135c5468743112e19a40598ce704e21a7c4ae849f09461f541358791124212b4495825f0a8210dc2f64659920e0c5c42d885f0cb234f242fc3c30cb2217c4344659878a1c4c32c874d0e89196604f836f0cb1216e483885b10ca0a8426f486b92f62c02432c85b062e1e5c42fcc0916f5048e1d8812290b30d644ae48298bfa195c3134399877620a214ec3d30b36280c5e1873082a70f2424e84a700b204e40a9886f047e0adc4a7828107320e5c14e807090a302cc60e484b8a7220da421c3bf12b920de647851a8d8b15ec05f83bf0d8a0cac3ea8953102e21b4553871e8d8b1b143658864906b290454c87b48c5b18b45b9482b8c5a28921c1c38312710bbe31682ee8913122449c43cb8c5a0f2a40fc62d17051a46348893884df09bc49c48118c5a226a275c4eb1271201662389388ffb280449c433f867e24e20f2c1e5127117862f089388fc324a449c43358c5a0cd208dc11b12711f3e31688ae8f9724f449c4111822224e23e4c62d1ae11f1e65b89388f8b2d3449c46b78d6e24e23dfc9f112711ee653889388f6f310449c47af97d624e23d4ca2d12711e8e5bb89388f3f2d0c49c479995a224e23c7ca51127108ee11d89388c7f18fc49c46b18d6224e2356c6ad1271) (ReplayFast.packedGroup 6 0x1e2c32b8b5506f60dbc31187fd094211843988b4b0b02225a2ddca4d0faa1e4418687cd12d20eac4eb80b5116223c444b858106de26a42d0c461180502d607e8a6d0b420aac05a88b08b7329a42dbc0fd120d168e1f7852f075a05dc05f85751a7e1f343ea89e313ba25a43f28791102e1e141c3858109d2086c095844d144d167e23286ba8b2b000c00382108a77070c20144e59366160a07cc70b0e12182c5e084e50e161c24367862901f21cc2272c58d122a165427288c6886f10dc22c44e58d9e1c8c31487a30e4a1c3447c8a6901fa1c1c385870909ca2d2c48344e5888a0e9c1868149017e167c2d184e510321f5c193832b0a760d9c0f98d0689cb148405f84e909ca15d425f84611241168e05f83a7061a1bbc1aa83270f9a1f544b4879113ae168c60188f08b4702fc246888b09361604533818b08b1167e05f83a7061a167c37785a106aa21644e589d68b3f02fc1d38b1d0b3e0f4434488dc8b43260c377837b11c9167e2908b75055507f618687d70fd20cac65f838504f207f4098812d16b9165638587090d9e123432e8a528b27148422c459180de2d222c6ca6901fa241c384870b08aa163432e858f118e164c38688f90c1616442ca829d1161165629a803906ce0eb45ce81088b270afc15385f48b231c24349895b14bd163e54688968b1b1c2c38486cf16c6188a046c4d5011a12da2c5c4610ddd11ce1a0874087eb0d641fa41238762048a0c7c36108e501a61ad806882e7063c0b941518dc605422c3c1f30e69158e1b385628ae30d8c2b84239877e08e22c1c6530ed915861b28560822b0ddc08a41438a6a050a2c0c367189112b61ad84ac874b1b7c1d2457786b620322b4c36f1661067e082819e86770dac19d41c986b607221a9c3b306a515261b186388a8f0d6c3c34543857e23122a0c5cf0b4114f62e7859e8973173c25c45378b9e1722282c5cf0b8d13be2f5892a89ab179c49544b78bc624aa22cc5ed125507060e0892a8387070c49541ab835624aa0d7c1af125506c60d8892a889316dc49544398b0624aa1ffc58112550ff629b892a87f714f449543f7896e24aa1f8c5df12550f662de892a873f16fc49543838b7224aa1a0c5bb12550c262c5892a860f164c49543058b2224aa179c58f125506de0db892a837706ec49542c98b2a24aa163c5dd12550b062a1892a857f163449542ab8a8e24aa153c541125506f60de892a85432984495411d8dde151c08e429f877625f2149c2930dd5051e184830d0db61c5c47c409d89960274680408b828e01c40458160803b0f0c00e428b8bfa195c5cb880484fb0f0c41d82ac84e30f0c35081a9195221bc1fe843a83b32abc0ec4115805208d408a89d484cf0c5c20883ca848f17c469582a4847302fc2bd8ac4841317f436d41df907621bc14f813905e507663b1832a839f04c40a641c58c0a263c0a0419f848a0b1a0bec36b1299048e13c812282ef0c341d6832482eb100c220416d877630aa0acc5fd16aa1e2c32b8d6d06ea0df44028c5b0f5d05161d6832a81f3128424640e386f21eda06fc4cb132e0d0448440d1935e0296122835506f20df4483889701fa00ac4a0409f884623744e083cf18d501561bc80d90efe027c29085450a82248444b84691256038c07280df014a23c4326865d0cb627dc4ea89331b3a119406888f9116203e449f81451282101c33981c70c1e2b242d386a311ba01543eb833c828b17c44fb88f908ca01140a881451036212456c85050c6618bc36582190d4a0d4420180730ebe26ac05983ad033a112422d414588ca054438081990f9a1fe441981430ebe0514352861907b60d3418480b3075a067419541518e020fc43538618828b05142ed84b11356131456c81310ef620720a2c5690aee26aa0a1c035156503e638c8d750cb627541bc89e113ee101c1a683510da60c6c1318b1913be002467483d91056207c10440d192660de404f89211a36273449f83cf11ba2b9c0ff861b04320d442038150814b0de406c809f124203945cb88f0813f14e46508c9b132d026640d884919e501162d385ad181e2482020c653044600e418583670022216455d87cd0fa6067c42482cb18ca0b041fb4025875e029447c4021918e036c463845f118e1f2430585e50162088c2f8835906160044549844b09aa184c01b883d108e25a442487bb0d72270c522816d057e2cac304401d8d4206fc0d6886e800b076447c8025120e001407c8021013224fc00e8941014a0dbc1bd837911e2010402285390dd211a43ac86050d6d0106003867b015203444ae804112a609c434f886d093e128c2e08d7509de2282022c045099a123425384a309fd011643084f9091a1a7c14187fe8043026449f801d10ce250400484cf0042050c246869f0e2e085c1d1839f11e20a8415383db13b210d426b837b06f20f0404f80450b020aaa0a1c4cf094e128c43084f70152031c06285211162225c1df836f04d615044788921038a24aa0a0c0070506010450b40f9927e03365488d74814b0efc1de88b10082237204fc87505e622c41df80b313c6039449085b71301026600e886706aa02941fd8b7b1aa2216c1a680cd099e073c04f809901f2172c2518875091903364338355069a0024403823b03be231c4088a4306ce1b4438b8897091a032c43040a589ae339c1e040278522))) (q (ReplayFast.packedGroup 6 0x2f412f428d918e0294376425f87621c0465f827907ad080e05382c90405084e2698908837706ac0dd41e7922a084c48383d3051a032c0f38d1b04be23c20f3c355135e11a437683d3051a031c067859b0cbe30140f38008859b0a9c27f421384260f4c4834213920e084c146c59b0e62153c5014213920e166c46e80c70cee23e432f8731140619ec384870b16221234251826b08d2079c10987d3067a24ca109c96105ca0a720f3c59b14061b4439887090e16123425184f709561b4c367865f0cee2b4c07186b704261ba416c828d0b22079c166808a85b3110c21d82d9195110161798458871f133c265810286e7157c0c0850486e30f9c19c43499112032443343479a6a1cc219dc1bd088508260538208866b02b464842db8a6201a4634426f844614da136c6570f7d09a64d7853909960dbc4894263874e1cb212ec49b08b108d61538c02845f19dc4af84a706e508a620387450e8e1b4c38786b505b60d2a102c6e71036212404c8ad90c66039c55440318ca6119411186e7097e138440788151036212404c878115b218cc073847708fa17e42fb84b10062255a0f2c585145505d60db82c105e613520a2c40713be1d1c3888504824b0ff44cb4123875607fc22d41198c0619e208ac4690c9504463d8880a81ef0aac4c140f5880a32e2078c705098a1b3201fc30d0289008e1b8802301ee275401f802904c5008e01180f1022a081401180f5024604640888aef0ad20cd42a2852101b204540f48125126624542328ae9187e2dc2092c1230232008c07a8aef0ad20aac08a81e9022222cc492891d089617c43278613108a205c53b88a91a3608ba091c3710ddd008e1b889d5005200fc092803f0a8a008c155403f822a0dc412e803f08060d42011c9d500520dc408f891506e227dc47c89e1022a008c11488b1022a07a4091411583ca24841b88235022a05d4131c53f0249079611a82690432044463981e508062844054863714fe24ca0f2c1e5046b09a411a826284d3045419d83710b762bbc2188cb884c703d41a487eb00e104561c7811483cb079452d42618aaa14120f2c37102ea07941368115068e11020f2ccbb04c62e5a0bac17504c232ea0bac37102e904460f2826f03ca0dc4088803f04d21f843d441118cb604422ddc37104da05d608a803f02e916e664a892082f30ff426581788b47119449041c187c62dba0d7c1c1035e01c22cfc0fd14d116360b489e6822f0fec4f58741011a045c26a45778e821d1408bcaed082a0b7408b4439860a10e424640c589f603145a241df916223740ef88f887d7131c0738506871f0bdc014436b806e0bb402e42ad85da2fca13ac36b06760fac0d88aef087506b61bd8029035a1ac43e384090e221d1c535850484870e9c21e8401075e23e211bc36b046e305a042c76312f102061e186a10e1a0be40be8ac913b2020404282ad04da09d451c838f048618ec36d453780222ad228bc2bf0e51139613289cb145107463888af703a1123e3c580d306fd0fd62308516837706ec03843eb8806070c19d43d7825a04c44ab43738d3a122c2a042af88320e7c3a241798682145a03ac2b7055e02040bc8074865310e439643258362070c038431987760b560cc856285370c2c00889b50ecd0a5e1a883190481082e1e78c7482670d9c27286b881f71bfc4bb407585aa01c2007c2ab0de500360fc8363083e152418687cd0fa61f9416587c312c2017414b829b1956125c0078277001a01d41f0875502660e1a07cc3c30d4210ec0e189d881c3316c190407980220c3419387cd12d22f142e88a950aee26241f580791751034e3c787fc816b12fc29284e2814f1c6436786f70e1a1c243858a690b1a03e40f48b6501fa23e4053820b1416197424688fd11a2188c376830d091e0eac22284a106aa0dcc1be86eb0e620c94472888b0a420f5c3e687d507de266c05d81490fca205c0708385070e295c274827b09822b5c3cd875c814f029c2c68914814f29a407e8907118e02d45b28a5f0b1a1b3c053862309421af2053c70d11f20c3405a8b6514be03e4107820703d2163453487070e161c2437b86d10da6193432b846b01f60fd41948a6d0012251c0698881014e221c1ac85a287eb0c14502434f86f60a82194c123128a22c2091c30d075a02fc19587d5102e20bc49040fb8e1a23e4186856501760d9c19487cd0faa1f4c4b48791102e0b2c4eb8122814f03ec67680a7030214da091c0390a66299c085825509c602e40b3821d175502d6384870b01f212342ca8b650d9e048c48c86230b72195c235864d0b1a29a438688f916ca03e40f486d10da63474463834f06f60dbc3748837016a2204443888f075a0fd21a7c30d016a22c41d680bf06561f34377881b112e29b4155859f124102d605d830d06ce0ca43e982cb0faa1e443e689690072095410c85bb0169048e463812311b902d644f80bf075a03f446880b5110a00e42998a65021603642de836f069d16f646689d703af2d5423087fc824703e4384870b091a165409185b8816b0c341bd878b13ae02d2091cb6514d2347438688f9075603e40eb830d03d21b4c2de835506ce0d643778521112e0aac47888b10aea0d2c05f83db08060cac03987cd0faa1f9440b84e9089a048a2decb650b1a29a468e80f903ae1c3447c86d30d9e29343ea87910b76) (q (ReplayFast.packedGroup 6 0x298c2d385ad03e308a44a040d5920e008c46381f90c160d3c1bd80bf09ae052453b88190fae00fc47c86f1003a248446e822f0a4624fc57386c4816b02d44838207016a241c0f88897141602d44638367040102d621180ed01aa15ec03e8897076a02fc26b84c5190a231c1b180b51242236c47888590f9a25a413286b911f20f6c389874f13d5035603e8897076a108c30580bf09ae24fc2cf8159190a231c1b1846b0422248429f80d511b6163447885650616216411187cd12d2060429b852f01b2142427142118ca602fc417846501ee23c442c822309861f32100c8c7120e0804103c93f009a225c1bd8a6d124220bc1504201817e15ec0f8889703a62484299803909c61b0c25e878d1506042c23080d916aa11ac28d41f1920e15ec05f80b514da24820c6c0a505f20f0c07c87491282100421d414b83fe237404088f90786137a040c81310da203c0f8820100221bfc18689c510ba19f434182d880eb20643eb807d120e02cc026893300ea0e9c1dd83ad119e237447c870d11261abc1ce821711e2339c5518aa1118e07a4052808080eb01f4483804d126620544b088190fae02cc2a388f106de052c0be80e311f200fc53e81e903fe19ec46e89c107a22b2403a8b9a8297231c2f283670659013605981fd11ba0eec02688190fae151c4788c73118e0d9c1cc404d83fa23741dd804d0332282c3d5404d83fa23741dd80a70166081c2308921138e2f8422385650e5219ec026867711f101360268a0b118d0136186856d0a660eec0598367007207cc4bf804d15761f4c17182eb031a052c3e189ab04f60a62103cc030dea2d5447888c700722f8a0fec0a704e500b639980ed03fe19ec33f86850d0e24fc4af88f9061a0624458802d0fae07f401f83ef017e02cc478891512e2225a0c4c3d31a3a2814395402d8cf61ccc0768685127e257c47c830d07561a1c33f81ff002205c4463818906aa0dec1b7833d112e23c43e687d307de25a43f282cb0f0a153c12f800b052a00b20c4c6ef0a42062448a8545054e0b5444b4189908e206405f8a7482e3211c4128245014a038c14686ef193614845b88915054e14e402280550b71058e14088dc808705c40b14025804a002200dc2c105e6032c22c84ff0242022400d80428303292413283db057227aa09ac39f071e13e2062c1dd0c52035c10383e30189048e1d383d112fe237208bc3d105c9044e201843a81c314942328bad05fe300206ec5f114fa130441e40b9861a048a028cbb111b9013e1a081168017002c07081350446013c5aa85210226002c070824f0492093455087d50f22205c087810b179e2d9c06e8c91122a11342ea84e8809f044c00580e1049e09241268223043e2a843ea87910f42205c0288911017214c40274051849a092455087d312c21f5440b879100160384127821f122a14c42b3810f02160b5c5e78b67033203744d58775192217cc3b784530c2a004c33f80508227002c0708249049a04d40898aa0826b02ec48a41138faa1e44122832f0446002c0eb80e1049e09343268655122202e412d891c81730394293810a809f2f3c5b3810f0216119c5a880b9089a174c23c400b8446002c32682190836013c32a8937052617f4324404f8c9a30ec26b804f084603841118249049a193410c84690c921b3c36b85fd0dd6044c32a8749126a0a7427582630301044e32a891c81db16dc4a040e18c9a038407e8897130a241a070c9410017002c211804f844608643268d6f0bfa192419782450526123a005c2230c9a08646b785fd0c8e1ac4324860b04920934197824501c2241c3768b5505260dec290804f0ffa11d428a877d11f21bfc33383af0f9a1f544b487e50f22002c39e8897061600443f28969049e092412682230436087c0848bc5116232a4076833101ba0e1c094818900e201cc3ba8795026a120c2a885fb10b903b6127824d02162f9c05b83348017088c10c864d0bfa19245aa84750efa23e4122832f05261ff428082330616004402785210c8e1ac41278249049a086c10f86db02261d1403983db06720e1c1c2809502d61dd41d08c910f2a1ef43c4800b01da1f1408481db026a0844241829104fd038648382230c9a08642fe86470d5a0cbc122893f0e0e1a4424685fd0e221bb4324829316aa26742ab851117961d14200842f0e5a038400185950f8903861a280e08aaf0a4c3fe43458e22155c2ac86db08020d122dfc6490bfa24ca0c0c4ad0166358a030c2a7037a0bcc26a845909fe272424d85cd00d606040af815d079e01822dec30d075a34fa2ddc0a7137d005e15580168a9f0c4c1f78a2089c31c041f789d70fba1ce2262cc850f160dd406944c38dca25a442486350c661a8c5dd8b1489831b8c232881b10922fc453144b197ba27f2109c4d30426028428d41d19806074426589971096262c13480a11212115214bcca902b906161b7840704521cec037850509161ad460689d306960284080406f880e01bc0c2829717990a2e505828b105112ae3a782a686870e0c1ff808d15da1d1208dc11b06861f2a1d8c3c311b90dde44988dc80530ddc1d8802908120bdc21d4421887a110c2108183059e01c223bc379193231aa218c3d111b90ec621e844308162bba172c72d0d5e256a14ec903122224d414e88ac85b3130c260895683fb0eac38087e903fa) (ReplayFast.packedGroup 6 0x133c0c9848d1922115c5f3802501d61e32086c7490e9e241c5468897128200f412d8539135e300c375835511e219340e885350072118c235863d0cae1cdc49985e511f2199c3ea87d30f221e841658d6708fe11f43b385d9089e2d4408641d18a72074212dc03d118d04b6303812d0cf1093e184848c81c3194c07042178e12085a126c4a3094e13da0fec1fd11b9092625888dc818b031446e41dd83ba237208bc11711b9091e148828e83cf0a440f342038406237207cc0f911b9035e06b88dc8417082c46e423f8522164211bc27111b9007600e88dc838b071446e414182822372118c6ab11b908be13e88dc844f2e6446e42258522165210bc6af11b9054e0a988dc80c7018c46e421185762372107c94311b9080639788dc83e3218c46e41cd904623720e3cd8711b9069e11f88dc833f0a44180418d98be23720c5c2911811061e5cd88dc82ff28cc46e417d90de23720b9cb3b11b905c61488ae082db0a44523415194be237202bc05711b9052e17a88dc82870a1c46e412d850a237208ec68f11b903c634688dc81db0a4434e405980b2237206ec28311b903461ea88dc819b0be446e40b985220c0a055c2b511b9017e02f88dc814b1a5c46e40a3856e237204fc20f11b9025e17e88dc81030f3c46e407987922372019c033177d01a616e86b480c30f4c02a8d35031101361fe834109a900f60178023120e03b40cf8897014a0472017c023120e03b40cf8897014a091449f828d0dde1c1c4b787b714d632143268521122a248449984bf01ba112c2f8867b0982279c4078d308047108c011802f112e00f401488b0805f008c017804d12660184034893f00ea344a034c04d12660184011802f017629cc01783bf009a24cc03080230176041421188190fae151c3a488f1128227e40e385f102da28f44e0814a809b008c01780b5009a31cc40c893f11e21f5c1df854680c3018447c8023005e14cc05d844b00d224fc2bd83bf09d2206440a87d712c2151c0c688f111ba0c4411b4069817601d4540867680c3008c01780a50a6602ec1d6806111ba282c499844b00d224fc03a83d11592038c3598a0d04ea0f6c2358921097a23c467389e308c22c9a034c6ff0af613a440c88130fae21b4040803e80c300bc1d6830d004614cc05d8061127e15ec0bf897508c224cc49080b518e601a44784061804600bc05d804d01c60184499402f804602ec21180a5116200bc15488f9012e23c4673809f075601e42c58920813f108c46e89c1079e0cea04bc0a5055223e40118c7313f2082c49988dd00c317c4225864f017100be082802f19ce071c68d8941008b1d2449f402f805e23e40088045127e0f4c0c48477128201540b48d35067a07fc3eb817080ab1c2c6aa4045805e23e401180bb014a15cc1d780fb0e9225045058ae7013d00be05282a88047029448a802312de225a011c91501c6008c478802f11f2034449080a5008a250450586ed08021c4c499864d0145011601788f9014a0aa445889150166008c67388f106160344490805508460114002895f127e0efc10883db087a062c6904045805e23e405282a911622454059802319ce038c47883a7078e0f0c49f88dd0e92257415387d30dea25841888932804700bc47c8915014a008c0be8231127e22c404b81c7019900be48a802f01a223c401180ab038e22444a0889712420294296846900aa09140718c73172e085423289330c9a018402285f1109e054440e8821107e1e043c181430c5e1a942f884650e0223c41868d250d9a03c426381a7039a0a94309802d092a23744d5820b07e605cc45840ab814a025c4588d1b030e24fc3a48214812f034449080a513f211946ce8023112e14b402a821500c220943b5885080c3142c1d285a703e100be48a80d112420154052832f0626018457e88b10402250450582150dda1bbc54580e3038e24cc3268521112e11945ff81990966089c112802f042e1d6c09680ab098e025c4128948842f0fb40b9875e84030184458891507de08041e0421181660d6c4f1420181a2248405281c90fb212b410a4061922a034402a8423007a0d6c0c38a190fb62544030893f03ce280c5ab818880c32a7c05487330e9201820c3c0a51282282c37680e315a6027c499864d0be224fc0ff868512ca0cf201ec8970c6e00f41e288f907a624fc37f83cf11ba0e9c44b802311e20c2c0bf8521055615cc505893315ce07fc22588410e3d05fe37f8011014a1bd4379893315ce193432d81ff089617c412380b909b2136c56d403d912e06d405283c1187a345c57f8af502fe0bdc01e417f88ee25040da8011014a30f457f82f915de05fc0c384a9015203542978749127e038c536892108ca16b461b890d0aca197c49940d5855613bc26a849d097500a648380d511e20d3c0148201040f02d453b893284030c2c05f880f1032206c3eb8749127e29b449085ad0402231c1ac8aa302460e6449985bb11b90806536892114c6038a014c201102621b40144201840224cc53b834e80530804499894106160dec05f88190fae2a8c4638029074e0cac0ff88dd07a2007449f88f90dfe0206040860d138908064a0830b069e0dec26b80b50f16282c53686ed101e231c490890b0c9a0d6411184bf08ca08e42de82b909850356483834f06f6035449980b5101e206c3c58a6d1242)))) (q (q (ReplayFast.packedGroup 6 0xc7c03580c90106005c044808100a600ec3a2806d02b605741e28261013729ac1be819f0122127425c4089882a0e2c0444099802e020c06486d3079a0d243d3848d0e562c2c20a808987223422036c09900da022408e83768133032404c809f0db21514482406d80f2016406488950106056c18b806d00e20c7c0b2855b07221b4c04d80810a7a054c48340818102005a04dc0fd128201c43698ccb01030aac4f5823c80db01e402c80c9010605940ad855b072e0e44369806d091a069c1688743002d01b603680808133032402c80790106056c1cb822f120e032402c80790106056c1cb80ab02ca156c253848d072203f4585894081131b4c0f882010919020e0448083085102260da8907199606da041c601036602060408941082a1662040c733002d01862328098802f250407e890714da005a00ec0fd120e0dec01488b100c224fc04186f30c9a06d404b8087011e00b43a483bd024e1164054856503b1005e4a080fd120e0dec101820d005222c4030893f036a00f43a4808901360074040820b002d026e4a08203041a03f4483837b005222c40da8061127e020c3798089013600f411f894101fa241c1018029116206d41068061127e020c3a482050112035425d84870b99026e07e890704b6110c22083a70102100c01688f10a1e1f4c4b0808b889605b2044c941040603f4483837b041a00a44588061127e1d244908083036a01ac1028089011e049c221844b0152020408586b281071d241554061836a0dec01e825b0c160f4c536818900c210f42218921059e08fc25f80b90106023c12185231ade112c4b5872102c2059404d808a84870aac1648458846f12143e040178842005a114c1b7116108361068b1d0556080c4a080fd005222c402a8211804a24fa02ac18907a601540b4420d928203f44f9890683072d041d1839b03062fe2101c2031281081622c8d2f09dd080e07e8915151a241a0f3c0cb11610796375861d03c9077e08e848c83a30204458400f86f6003a0dec3b30776079c45841af85e622c20d6c4bf0349014606880a70b3601420c9c2031161063e0de88b0831b23e40fc8176830b05f421f40d385ce1f8a03dc07b01a505ee16e81ae80f7195c2fe82930f5e20143cf8649105201ec0f0848882cf02cc07280390ef1051618588f0821b1a1422580bb03fe042c50686cb0d8e2404687410b83fe1a1440c88150fae258420e8d0e8213264c51e87d50fa61e4440b82cb021615ac12a803302ce08843b08ba90d021b1207dc1f3063103a634184510af2328c30a40db81d20dc205bc35d19062c52056c1f309c9011e3ef87830f021f6c3f382230e6614a4232854b015a359c31a863301d2011a056c7df0f06119431082ff0c69011e37b85f7070a0b14023406f9172036c44340318fa60b2c2c140258e921d3c483803d128202b448a802511e20dbc018878b0dde08a403781850a261f3c3698bcc80df241c1b7878b007a01bc01488db1162051428281b5091618b42b44031920e24542b9825b126600c405b8897005222c40c681b5077a19045ed86ff1a1502de06d825a8063245412d80b71266241c1b7857304b600a40d688b117b6090c6b7818d078a14bc67b8ada804b1d244a080ad0e9e241c48a803d04b6009449985e5004203ac1bd81ad0062090c4bc40eb84b602de5788896806315cc49980310dd901063e989610faa205c499825b1ade215c53740318fa625843ea88170c9a29bc225852f09b900963a78907015a24542b987491282096c0128897005229b41bd84c51162242c49086ed044606d432684650062090c223844d040a1f3428780810491009612d8749128202b41ac830b00221d3c48389150ae60b6c29880bb124200e405b846b044620d461c81e903e6036419981dd01d6009437480fb182a1b1c02040fb877e0ebc458823711f1009616d89210a62096c1ac830b0a36147425e84d30b8a305411c817d074e00944588059014503ae0ee825b0c4a084431585ef091a12842528041074e0efc1d781df014502de12d8749128202b43a78907122a0b6c4908039017614c41ac830b065e15cc01e8b55067e118c288877d11f20ebc07d8abf116a19ec2ec87fb0a9a09b2056c749128200f43a78907151a225c08680eb08d206140c988f115fa02dc37480ad0c160a2c2fe85bf09e613d427687af03c20832056c25b06c22484072803908d214ac6b7893305361de40568219016623e432488b1078a10043be86d7109a356409c8504816f096c5468897128206140c988f11242039457e80390a561e2c49980b70e6e23e4056c36103f202b205bc941151a06143c5893304b6225c0c988f106c224840728afd007214ac01e81090efa23e42f280ad8ef2199c05b80ad0f9a1f544b4879117ce063a084c941151a0614358878b04b6225c0c988f106c2248407280390a561cfc39d81090a0a09842ae855f1266096c01c8779015202cc27e88b110720a5a084c03d00d605ec674843d047e0e9c04085e5021222c20c9c40706de2e5c0a2863f06a20d2c369831b17461d120a2c40713da05120c2c03d0eb20dbc114818500de0512075c10d0e921d3c4838a8d12821bbc60186eb06aa225c49088f101ca0c2c3268afd0a5600f412d875908d200e432b89330bca0a6c3bc8219015202dc05680b30f9622c468284bd099a) (q (ReplayFast.packedGroup 6 0x71c47c81e303e629343e687d50fa6075440b82cb04b2094c11080111036194c490803714c6119425f84c10b5e16a457485f71356024c249403b800e1d2c4a0800d0e0e03bc01d81c711e204e44e5850e8077245407788b1017e23c44ae87d5102e054a006c0070e96250438380ef0022108c3b8800d0076014409e80df041e22c469b854512e2321403d88f904a2066c3758cd5091a11ac32685ff013e096c47883dd044609943ed87df12d225443f387830fde011c4f2808312420bb41098009025a1a8c318830f0d82034c3af403b84b603bc1b181f305d200ac2a289710dd62d5432688f10446094c0fd87b48057001c44b400d8e0e145c15381e50119001e211810500fa0d9448a80fd128200ac12280070e0e00ec28b800d0ee21a2c0c4848c809b04bc3b9400d81fa2504003807d122a1c1c01d85170cf6108c1b2802b033e0ba40f98719048a04140778933054e0854375837f0c9a0cbc00681030fa61d4416587c312c221f4129861f160e07bc0ad403b80fa2454003803b0b3606841b280fd128200ac0cf82e901de0bec4f388f9009a306426681e50a4214e4158892101520d7c5188d1111e1013601d807d122a001c17d88f90b3603f44a089e701fa2504003819f048e0d9407e89410056001c0cf857102d100ee1b280fd128200ac003819f01f622c2003c93f0e9e24fc01d836501fa2504015824500fa2454082801108460a9c10a86eb06fe062408788b105e6013422a848d180a115c24d8bf7038201b425b8007047606ec0d58341020204da026c2f3054e1bac3268215088a250438780810376116402684d5095e24842d384690a5a046c60284650bfe147c5678bf7097a1b6a087c423020a01f448a80fd12820d94015824503120a9c375864d02aa065c08788f883131c440c4410f86ca02cc55b87d305960c3401d844501fa2504015824500fa245407784551266179422d836b0be6043a0cbc155084604141b280fd128200ac122807d122a08541bf803b0e2610440c489eb08aa24842f280390a5a31f20aac149084604141b280fd128200ac122807d122a08541bf848b0cc21c3c04082af00e201cc08788f908220c5c63b85e90cea133c12b410f832e02cc1b280fd128200ac077830d0dfe2adc3e687d512a61f943b487f310da020c0698107135615bc0e741078afa041a069c3e109a1020e17383df085900ee1b280fd128200ac122807d122a041421180830e9e00ec08782f307fe0c24458848d0166055410a86eb09f60dfc32684cb08d2034c08d415580fa12ac48a410f8e9e020c03e82cd122900ee3a7803b01060d9403e8915153e02cc45882f3059900ee47c808306ca03f44a0802b048a01f448a81050e9e25043898423054e085427f84fb00760dfc17983090db2133c20882af18ee27a424640838e9e03f403e891506ca25040158245020a108c15382150dd60dfc04188f90e26104463b82af13d62e0447a8c0d0c7e0904133815505dd020e1b280a9156e1f4c16587d50f22108c08280fd128200ac122807d122a08541bf832f054e1bac326803901a62d5449985e50ac20dac12a82e70432020c087852d124209ac0c8c3ff049d043e054807d122a0d940878c7d032222c43d680cf05e6072c0e040d380721f4c16587d50f421e4403e891508d6034c0bc89210a5a11940878bb708fa11fc0c884910969069e1c18940833f01f448a81050e0e037e06f80fd1a6e03f44a080df0b0a067c47c8425140d067e44b836501fa250401580df084607344588bb30a921f543c88581048a0626153821506860dfa06fc0df091a02942cb872881bf062445880ef0846047407e89410a2e066c394889706ca00ac12280df0ac607a42f287a309e217fc04f890917ee1d6206fc245112e04744d7837f0a7209142b181e90bca1e8c23580de831308c410081de81df2b0c1d483b3074e23e438680ef023a1caa077c0ef076a22c4561894715860e9c50340838f96020c234414d87ca2f1a025c14d029e012c1eb415b85862e8209cc3b3027206243f8413982b60f7409c418992a20596287825a82b70ecc48a807d1996096c44b850f05d207cc35c842d02b2175c2ea8040827323e41d980fd12820f6c665825b0a1e1f5440b813902a7245410388b082731c4c207412787ba0cda090c07911610036458800d0a860e5447c411982860462085c3411281040e059839881e3133416083ff09f1035e0b288b080eb0eac05540558c1601544588075016902ae1ac897913961e1204fc0f101ad026e169867881331624458408d9832145a044c3bd0a1d020e38786ad08e5020620b859880db0a9c2024031816607cc018839880d70e141c3827f026208da02dc3af00b6199a01dc3ff07061c4401d405b8f9a1f942a740538da61ca201dc4d5011a15da00bc2f30aca245412d807d05d20d8c44b82ab002e2d5437589830c9a0e4c478401784b60ef4499857f0b0d005618f831d00120324041801701120264036831f063a0c5c369874302e200ec029839b078a333400b874501920aac4f58383073e040c03881210b320054246830702b9014e01d80170da6032404180890e8602641c68139027e01c42cc82d1091a10fc02d8165199a0c1a01dc6d3002e032404180890e8a01b418f831700d600ec0298081013e0e341b9816514da026a04fc6d3062e) (ReplayFast.packedGroup 6 0x4a00dc06111f1004e12d89070056241c1b1807d120e006c49982c103f225c437588f10c9a011c3e689691092004c490810b02d2062423180d916d6202431e80b6802707e402387cd12d20c2c04687d312c20b2c3ea87a1013a02c4173842710062024497824b089e02f40098cab093212d4240850308f502c640d830b03f2004402e8253043e26ec3b080af098e039c4188777025e16cc028846f0a1901f6483891500fa02c444b40b787b6043a058c90706c62454483801b016e02fc483801b126603043e9896103f20fec49f8a6901622dc40d08103087102fe48a857b126607e405f80c10faa1f4c40b8961126635bc38140b7816e2452060c1f90d3502de483801b126607e434d87d5102e02fc3598920816329a408581a109aa05ec08d401b8036336407b8cd48037006c021c02b120d006e00d8229008602c44648a6902aa0aac07b84590e5a1ca409e849f01da19a41db81188163241c00d80ef126635bc0588915035e079c1608173167a111449f8517034619ec47c830d02f102c649980ef016e24fc53480f708961ca4478867b016102de0aa893e8087006c49f8a6902aa0344396401b920e010c499868501de0aac032825b003624544b8817311e21114058c30b02f1024e07b88f080cb35bc12d4043920e010c48a801b81ee006c4784043855608a40d781e702e6135459e817f020a01940b7883902b5006e077893304b625e44a9886d00361f4c4b080e905961f5440b87cd12d235bc225809d1956024c38e86c7016e139c06080b1062a32441f38043101205ac2a940c9818a0ec406180c90299018618b80d5036a0d2c06c821900c105d60c780e1027610f2089c1d106de044a090c1d102820dec221843d020205f202bc1af00ae0fdc0b78bfc80cb0aac1148121035e079c0ba84f901ae019402c83e2829b038408d843f020a05f206ec31d01b9047e51a843a819303c419240c381c2046205cc0f5087d021e1bd8141037e10f416780b9010e047c06480c3029a0a2400441bb8e1630ba0a9c2270a7606ea089c22702a6050c0be8112837710ec21e814b064906e61238148836f049c16386ee836b03541a641b381b604620d5c10b0235026e08180cb0136192a0bac2a702e906a606d8440834704fc09e872c8343042c09340f5820203d4038418b81b6046a0b8c18b02e2191a0cfc6051611065e1f787010fca21cc2a782790e7209ec13b87570d51064e0ff80bf14e60eec4fa4139969604e4398418989960ff40858518830319dc483405780ae05720bfc2c103ce06bc27c417983f2286c655408583f202120bac3ff139105ce0f381af09fd04de01282a081bb048406e8065026e0e8a0b4c4cb02bd059e2968ad482c304fc3964069824e01a408d415f82160fd20a4c1490a8105760b088b082b70574458415782be22c2068c0d11161055616488b082a706a4458405780ae22c202cc059116105360ab88b08193032445840cf819e22c20a1c1b9116105060da88b0827f166c458413d879a22c209dc3c51161030e06188b0818f031c458405f80be22c209cc59d116104de09f88b0826b04ec45841278e82250208dc745128104663a18940821f1d1c4a04105873e2502081c6ad12810406205894081eb10244a040f388322502078c6b112810386200894081b7101c4a040d588222502069c7111281032e3878940818b1c4c4a040618dc6018205ac6dd09c102b62968166813f0c740e2409d86c60daa001c0030139024e0778ac6811f0c4c093408d8dce036a010c03d0041020e1b08582810300f43ac407b95e2096a03cc715023101b61b3810280cf0d641374065863a0502028c6e707d5013e1ae8264808f03bc151403786da03d200dc03d0bc9005e1be82a0801b08541538436800300346658000802b0d5c09c400180560034003874b12820a8415580f706aa0df43758b550c9a0004389825b127e23c41858223006e22c400d8015122a005c490846501c2287c1ed80790795005e0158037116206dc006893f000e1d2c4a080010e260aac5aa8423068203cc4f58473009e03542778413103e005c047817f02e500de003874b12820004389802b05562d54235800d0846052401b892102f227ac239804f0826169435a403784b6001c3a5894100560aac5aa80f711e2088c185800d127e000438986eb0c9a0a841aa80ef0022119450f84c30f661f344cf8327061e245405480f103ba00dc02387df0f0618cc31a85ef0d46031422a81430cf100de01b82ac808f053406d875e8003096c003874b128200ac15580f705420df4006835516aa1bac3268001003622c4235817904a223e4077893f11e2248437f80ad09ca0f74132846503ee07b460087db12a21f9c1938385015e00ea00dc1b702ea032c17981350035000648a893f04b623e437f8251000e03bc00888f1015a13941ee826503ee07b43ed87df12d225443f387830fde29544cf83851a9e1e9401d898d0bee000403280670346020a01dc2c50cc500360038897001a0d8c12d400d84b6001c3a5803b01ee250400681590ca62454383871901de23c418580470f9a267c53c8192808f088c4b484c30302168a01dc0070e96250400681590ca6245438380ef0076236c02388b1016a24844078d3f0d921302023c0070e96250400681590076236c485832f0ca6321448a870707f2))) (q (ReplayFast.packedGroup 6 0x225c1f789690da202c429c808c800f2454197800301fa241c49f8b4b04b609144998021005a001c386895f030202fc33780eb06f629ac0c18086800f0c2c1ac832f126607fc008800311f235342da870107de01d43e687d30016086c4b487e512c205e450c838710aa1144229809512ae16ac0cb4003807a001c49f8013000629a408b4007927e00a4003825b122a004c001843114d200ac0188003126607e41228cc7002610c4534800d002e19ec052872d0292155408d83db01c223e4128803f0f9a1f4c4b487e512c201bc1d681f900220d6440187d10016086c0bc8611083e11442f9806a805700340098003086229a400b80a5023a00ac396403181b6061c0c5805706de047a015c1490aaa01a2014c003000e245421180288043008448a40078026000c49980070056245c0908d428057004c00181d114d2220c00b40078006004c00381d100562322003ca6903a2001c015c0cd06f200aa009c00d00260842017ca8d004d004e0098031005e003400ac0fb112d004e5348003006200bc009800d12660dec5468a6d0dda00541e388f9061a01041ac819311ce036c0d9818b0c7e00dc1a5850504c2091c0294041861a048c3ea881714ee2452018c03104220032018c02f000600344998a691696005c39680310cf604fc0d980c3024e04646a6810104c229b4032804106ce0da2020c25102f2112c48a402f805e231a01ec025001900be00980e3000500ae21d8443028603d2009c00d0422096c0158003001a24cc5348013077619442f8889700da066405987cd0faa1f4c3b4896110aa2e1433d868712be1ca447c856503d6012a009ca690006096c122802b12662d2c00b80310cf606cc061811904a23534009840d1a2a221a015c25b048a000c602898480270f6c0708d4d169d000e00180130e3200ba00bca690e55000e001825a800f034439582b30e59000e0038002802b35a439581b90e59000e4838003002a00340cd83631266011c48a8897077207d4174854512e21bac478864d06160d4c3ea87d312a60b2c3e189610fe601741298855092e10b410f83e7066202744dd89ab015e13240264015920e24cc001801314d2225c00a813f03ce068c39488f90cf615243e989610a8a13fc375844502d9005648a80131266241c001889714d2005c394872d0cf604f447c85490fa6258400a837501161bb200ac933002a003200bc915002624cc00689070006225c0fa8a690aca005400b872b027a23e42a489830a42010200bca69001a1c9c01889830232049c29f802a802b23c400a89cb06a5000e009803d122a241c53480df00e20d8c009891514d224cc031818d0f9a25a4534807d0e52165c0dd806311f200441b1848d0a8a25c4478804f011e180c0818219002e026c36d812d08d2000c190407d823a34d44ad84cd0a8a2fea038ca6901a2058201ec907001a24cc1b1803d008f10ac0604021804223c201ec01314d200d6068888c805703cc1304007800e241a00bc6d509960452009cccd001b00f4009801714d200340c581050366011c0d5802b069e00d411586ec806b0d2c5758350801b00ac10a8013002e00d403e88971a2a24cc53480470862046c0068070808f004c06d83db006a0e9c0158933042a162c1a788970fee011c038cd5d11cd00d60158017002600d45348093023100d6015801301ea070c22180970056005c534872d006206da015c01306f2004c1b7802a806300c4395402b802e29a405b802b023500c66b480c48057069c064801714d202dc03e889706aa046406588f1001b004c00b83c704a224cc5a588f9067a1f344b487d312c21f543c8881b016629a408c81a7020a169c0d58031005603c42468071060a0fdc00687f7006a2a52018c03104b5032e396830511f5032600b801314d202dc218872d023604141f88184818b19a407640bf92be35a407640b9842e123205bc9330026005c05b80e100fa02e444b8a69085e0f6c1aa8251053e1cac3e68d6912d203b433481a1011902e62178a690652085c6b4848c816f29a421781550e5902c61268bfc812710f421d81b1100101460c7813b087d00d637380e50a5a059c02885070a1600d4238846d0d8e0fb40ce8612802f00f400b408d91e22a544904085831e074421f402b8196040c08c4017927e00ac00b825b0026023405983bf1266106c326821506aa08d421181f9065a1f4c4b080930d0a02144784093802608d447889330026108c10a83550836193404680b3077e07e419687d312c20214341867d06160b2c3e687e5180a02b401c80c912421d9c47c810b02d2086c10f86ff0c7a02dc035408583f20efc04286110ea615bc2be85f30fea21ea046c58f002501f61a780128057005c03d80130846225c013c0291229005e0158013046a23c4009802b002e009c49988c7061624fc0c781af054e13540d3810b020a106c326821506aa116411a83bd0d0a05e4206844509ee11a436a86d1013612341fb80f500e2015e07881188057005c499802b00ae232408688bc80af2454596802b8056024c44b402b802e24fc4998065122a096c34283bd06160d6402140178056004c0c781d1035e0a9c00b84d508b204140be8057017100ae03d802a80c3032c35a40478392252c3ed88bd12a225e2015c02b112d010e2258178805704840094017818a0532009c043002e) (q (ReplayFast.packedGroup 6 0x96c001800d180614845cb864d00160d3c11a8cc706de0d9c48a8007077e12fc2bd81d3034a006c407400f801a002c2d08920801b001c005834f0102001c005834f000611ac230810b02be147436884d30356040407f400b88460014007825b004a001449f80150085002644b8915008e24fa002c0070006096c329800d031e00140f9800b06de03dc11a81750352225c48a82e106ce00e45c68018800b001c006800308d60484004808102d20012006c0250021002e0038011077a096c329801311e2002c1c98be30f9a0b8401c8969112e1ae41bd81411511000e0018423001e0034008c013127d0036001837b026d000e00380030846096c44b865306ce00e400681f30022245429980bb008e24fc1de81088023001c44b825b08d608d404088f1024a020c06c87b312d2019a006c89704b60d9c0018043127e005c48a8533017600140898c03001a0efc2bd8461076224840d688f8800b001c44b8915017614cc021893f04b600e41b3801108d6020447884610616088c61c80d90a3a146c22483d90daa12f4020817d047202140e883db026607a40248004802f001c0018043127e225c12d83670ca611ac11a82a7010223c460784cb04d211240108c5909f200740d78027002e23e200cc8f91a9a2ef2001c019112e011400180128033010c0224017800e0efc37c830b13ae0fbc3ed89510fce210c18781770a9e0e1c05e80af105a07b401d812b026202d460084650b6100260048006801724fc1de800a802700dc5a5872d0e560264009400981b602140a5817d020a062c030810e800f0004003804d006a00dc015802f004600cc1aa836f0dd600fc021802d0a42005c01884b904661234025803d028e013c1dd8cc70aea0c9c3ea881709d21114014822503b600241908171003e006433b83c70ab60e6c4ec843508660242027c04d005600dc0168007002e12345a580990e590136026802b172e0002026c00700020844071803e8097001c48a404988ba028a010c51b014220da005c16511e1001e0008007006e00ac017802300161bac14988050f5e1924010819e800f0004003800b80562e5a003c001005600bc02486eb0526038c40286450f5e1924003800b004219a40f0801d01a61e62024c02b008a106a001c0fb04b5000648380010005011e02a8002808707f4001404183ba000a01fc1d7000500f61048002806f029c001403582b2000a019c78b000500c619f8002805f17f4001402d8d22000a015c657000500a64148002804f1d940014021934e000a00ec4550005005e3dc800280273064001400b8c4e000a003c6250005001631480038016245400380030b6e0014218801316b202e2009c0030b6e001c052859702a10016002893e8017001400184d701fa001c483893f0016085c01a870b1a6a04e4246400580061d2400980051229004e00180fd120e0d3c4998a4b04b5001600185b7151a0012006c36f02a5001600380050226096c44b803906ce00140c7800703a206bc49981f9002235bc00180170df2108c4788145001a23e41d7866707de016c05587cd0fa60b0c4b487e505962f141c3805d05e204a4039807f02ba055c02f80a90976164c191400d91e200140c7800703a206bc12d8933001a0a9c05480cf018e007422f80090da2027a006c18f03a206bc1538012800b24cc12d81f91ade000c00b86f90846001c1df889706ce02cc01c832d0f9a1f543e987e50ed20b2c4b0805d04aa086415e8005065e2dec47c800d0afa15bc01085f1054a0874692867d07ae12145af8388804315bc2be893303f21c7430881ef0be60444116400d97be0bc40ca83e8800b096c4998d6f002e0efc44b803906ce02cc0fc832d0fa60b2c02e8255057a0864170895310da25843ea87690f9a1f944b4801100061be4211800711e20c2c22f80ad0436001447c83ef178a0bc40ca8077020e053c035871d173d0016211800707020ec4153841b01f2248400284cb131618f400680790322007200bc007127e10c400b400d864a10d4006401d89ee09745fe4017857e2d641a34013967a037406b815700b204d4004400d82c60b7a003c003126603f4483801103fe001c1dd800d0d0a1be412d800f112e01b43e687d312a61d244b487c312c221b4024871f138a15bc2be8915083608d4326816d11e22154227830b17921fd45dc400f805e241a006c0071266000c07e8907127e003412d8915005a2a3444b806d0fa6258400a841b046a0afc0b688f1015a11141358920801b001c00180fd09ae002e01380ea800f24cc0ff8011000603f4483825b000e1a140058915151a225c1b38025054e300c478814501121f343e98969059625840328033195600e42278b4716b62f2417088f907b60142005c00704b6135c006800b00f603dc44b400b800603f4483800d09ae0ef4499868511e205141ac800b001e03aa006c7490005001e12d8245000603f4483893f1696001c478800d06de24544b88161172e26bc09f86d10e121cc40768c0510c2178406780c70011003626b800711e2000c07e8907127e2d2c49981ff01d60dbc0018933028210f4221801d0805002e3268042800f24fc12d8933000603f448383590616002c00381551ade00b448a86771a9a010a005c30b06b20cbc00180fd120e24fc5a584d7027e06f433b850f151a23e43e681610e62) (ReplayFast.packedGroup 0 0x800b069e003411a800900160d3c44b800f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h36 h56 h58 h64 h90 h100 h120 h122 h123 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3661,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z884 26),Z1583,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z362 71),Z3939,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1051,(R u36 Z1844 36),Z2762⟩,⟨⟨(R Z541 u67 67),Z4072,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1230 u120 120),Z2170,(R u57 Z3118 57)⟩,⟨(R u71 Z746 71),Z1447,Z2356,Z3408⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,Z1605,Z2586⟩,⟨⟨(R u65 Z427 65),Z3963,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1106,(R u101 Z1936 101),(R Z2805 u120 120)⟩,⟨⟨Z594,(R (R Z4143 u56 56) u120 120),Z594,Z594⟩,(R Z1282 u90 90),Z2223,Z3192⟩,⟨Z777,Z1497,Z2377,Z3463⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3778,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R Z966 u67 67),(R Z1657 u128 128),Z2630⟩,⟨⟨(R u26 Z460 26),Z3992,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1139 7),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z641,(R (R Z4164 u56 56) u120 120),Z641,Z641⟩,Z1370,(R u124 Z2261 124),(R (R Z3258 u123 123) u128 128)⟩,⟨Z802,Z1520,Z2420,Z3524⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3841,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1002,(R (R Z1762 u97 97) u100 100),Z2700⟩,⟨⟨Z499,Z4016,Z499,Z499⟩,Z1182,(R Z2138 u58 58),(R u57 Z3012 57)⟩,⟨Z702,Z1402,(R u101 Z2320 101),Z3328⟩,⟨(R u65 Z851 65),Z1556,Z2468,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3668,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z902,Z1588,(R Z2537 u97 97)⟩,⟨⟨(R u71 Z367 71),Z3944,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1067,(R u101 Z1892 101),Z2773⟩,⟨⟨Z569,Z4077,Z569,Z569⟩,Z1235,Z2194,(R u121 Z3136 121)⟩,⟨Z754,Z1472,Z2365,Z3427⟩⟩,⟨⟨⟨Z87,Z3739,Z87,Z87⟩,(R Z938 u3 3),(R u64 Z1616 64),(R Z2592 u122 122)⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,Z1115,(R u101 Z1940 101),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R (R u26 Z1312 26) u58 58),(R u36 Z2228 36),(R (R Z3205 u122 122) u128 128)⟩,⟨Z787,(R u26 Z1501 26),Z2383,Z3477⟩⟩,⟨⟨⟨Z261,Z3784,Z261,Z261⟩,Z974,(R u36 Z1724 36),(R Z2644 u123 123)⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,(R u7 Z1148 7),(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨Z652,Z1384,(R Z2271 u100 100),(R u64 Z3267 64)⟩,⟨Z809,Z1534,(R Z2432 u103 103),Z3547⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3868,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1012,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u101 Z2729 101)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1193,(R Z2143 u58 58),(R u124 Z3098 124)⟩,⟨(R u7 Z713 7),Z1411,Z2333,Z3337⟩,⟨Z864,Z1560,(R Z2485 u128 128),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z911 u90 90),Z1592,(R Z2563 u58 58)⟩,⟨⟨Z386,Z3953,Z386,Z386⟩,Z1076,(R u37 Z1906 37),Z2796⟩,⟨⟨Z575,Z4134,Z575,Z575⟩,(R u57 (R u26 Z1245 26) 57),Z2201,(R u121 Z3143 121)⟩,⟨Z764,Z1485,Z2369,Z3437⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3757,(R u36 Z157 36),(R u36 Z157 36)⟩,Z945,Z1634,Z2616⟩,⟨⟨(R u26 Z450 26),(R (R Z3976 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,Z1125,(R u36 Z2022 36),Z2850⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,Z1358,Z2236,(R (R Z3210 u122 122) u128 128)⟩,⟨Z794,Z1508,(R Z2404 u39 39),Z3506⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3792,(R Z271 u5 5),(R Z271 u5 5)⟩,Z991,Z1729,Z2651⟩,⟨⟨(R Z487 u90 90),Z4002,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1165 71),(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨Z679,(R Z1392 u123 123),(R u37 Z2294 37),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩,⟨(R u1 Z819 1),Z1541,Z2439,Z3566⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3879,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1019,(R u36 Z1828 36),(R u101 Z2738 101)⟩,⟨⟨Z522,(R (R Z4046 u56 56) u120 120),Z522,Z522⟩,(R Z1206 u56 56),Z2148,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u7 Z725 7),Z1428,Z2340,Z3375⟩,⟨(R u26 Z873 26),Z1568,(R u57 Z2490 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,Z1598,Z2568⟩,⟨⟨(R u65 Z415 65),Z3958,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1101,(R u37 Z1915 37),(R Z2800 u120 120)⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,(R u121 Z1276 121),(R Z2219 u123 123),Z3158⟩,⟨Z771,Z1493,Z2373,Z3446⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3763,(R u36 Z161 36),(R u36 Z161 36)⟩,Z956,Z1653,Z2623⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,Z1129,(R (R (R Z2058 u100 100) u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z628,(R (R Z4158 u56 56) u120 120),Z628,Z628⟩,Z1364,(R u124 Z2252 124),Z3237⟩,⟨Z798,Z1514,Z2411,Z3514⟩⟩,⟨⟨⟨Z290,Z3824,Z290,Z290⟩,Z996,Z1758,Z2677⟩,⟨⟨Z493,Z4011,Z493,Z493⟩,(R u71 Z1172 71),Z2121,(R u121 Z2944 121)⟩,⟨Z690,(R u26 Z1396 26),(R u101 Z2310 101),Z3321⟩,⟨(R u65 Z843 65),(R Z1551 u90 90),(R u64 Z2455 64),Z3572⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3884,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u36 Z1840 36),Z2748⟩,⟨⟨Z531,(R (R Z4061 u56 56) u120 120),Z531,Z531⟩,Z1219,(R Z2166 u122 122),(R u57 Z3106 57)⟩,⟨(R u71 Z739 71),(R u124 Z1438 124),Z2346,Z3386⟩,⟨(R u26 Z879 26),Z1579,(R u57 Z2503 57),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,Z1584,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z363 71),Z3940,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1054,(R u37 Z1885 37),Z2770⟩,⟨⟨(R Z545 u67 67),Z4073,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1231 u120 120),Z2179,(R u57 Z3123 57)⟩,⟨(R u71 Z748 71),Z1468,Z2358,Z3410⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,Z1606,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z430 65),Z3964,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1107,(R u101 Z1937 101),Z2806⟩,⟨⟨Z595,Z4145,Z595,Z595⟩,(R u26 Z1309 26),Z2224,Z3193⟩,⟨Z780,Z1498,Z2379,Z3469⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3780,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R Z969 u67 67),(R Z1658 u128 128),Z2633⟩,⟨⟨Z467,Z3993,Z467,Z467⟩,(R u7 Z1141 7),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z644,Z4167,Z644,Z644⟩,Z1372,Z2262,(R (R Z3259 u123 123) u128 128)⟩,⟨Z804,Z1528,Z2424,Z3531⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1003,Z1765,(R u37 Z2716 37)⟩,⟨⟨Z500,Z4034,Z500,Z500⟩,Z1183,(R Z2140 u58 58),(R u57 Z3013 57)⟩,⟨Z703,(R u26 Z1405 26),Z2325,Z3333⟩,⟨(R u65 Z853 65),Z1557,(R Z2482 u128 128),Z3579⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,Z903,Z1589,Z2541⟩,⟨⟨(R u71 Z368 71),Z3945,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1072 u69 69),(R u101 Z1901 101),Z2784⟩,⟨⟨Z570,Z4078,Z570,Z570⟩,(R u57 (R u26 Z1239 26) 57),Z2195,(R u121 Z3137 121)⟩,⟨Z758,Z1474,Z2366,Z3432⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,(R Z940 u3 3),(R u64 Z1626 64),(R Z2593 u122 122)⟩,⟨⟨Z441,Z3973,Z441,Z441⟩,Z1121,(R u101 Z1941 101),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z602,(R (R Z4149 u56 56) u120 120),Z602,Z602⟩,(R (R u26 Z1313 26) u58 58),Z2230,(R (R Z3206 u122 122) u128 128)⟩,⟨Z788,(R u26 Z1505 26),Z2385,Z3500⟩⟩,⟨⟨⟨Z264,Z3786,Z264,Z264⟩,Z976,(R u36 Z1726 36),(R Z2646 u123 123)⟩,⟨⟨Z479,Z3998,Z479,Z479⟩,(R u71 Z1158 71),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨Z667,(R Z1389 u123 123),Z2276,(R u64 Z3268 64)⟩,⟨Z811,Z1535,(R Z2433 u103 103),Z3550⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1014,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u101 Z2732 101)⟩,⟨⟨(R Z514 u3 3),Z4043,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1194,Z2144,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z716 7),Z1425,Z2335,Z3339⟩,⟨Z865,Z1564,(R Z2486 u128 128),Z3610⟩⟩⟩,⟨⟨⟨⟨Z61,Z3710,Z61,Z61⟩,(R Z912 u90 90),Z1594,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3954,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1077,(R u37 Z1910 37),Z2797⟩,⟨⟨Z576,Z4135,Z576,Z576⟩,(R u57 Z1248 57),Z2203,(R u121 Z3144 121)⟩,⟨Z765,Z1487,Z2370,Z3439⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,Z947,Z1637,Z2618⟩,⟨⟨(R u26 Z452 26),Z3978,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1126,(R u36 Z2029 36),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z615,(R (R Z4154 u56 56) u120 120),Z615,Z615⟩,Z1360,(R u36 Z2238 36),Z3211⟩,⟨Z795,(R u26 Z1511 26),(R Z2406 u39 39),Z3508⟩⟩,⟨⟨⟨Z284,Z3808,Z284,Z284⟩,Z992,Z1732,(R u36 Z2657 36)⟩,⟨⟨(R Z489 u90 90),Z4008,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1167 71),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨Z682,(R Z1393 u123 123),Z2299,(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩,⟨(R u1 Z823 1),Z1542,Z2450,Z3568⟩⟩,⟨⟨⟨Z334,Z3880,Z334,Z334⟩,Z1021,(R u36 Z1831 36),(R u101 Z2740 101)⟩,⟨⟨Z523,Z4048,Z523,Z523⟩,Z1209,Z2154,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z728,(R u124 Z1429 124),Z2341,Z3382⟩,⟨(R u26 Z875 26),Z1569,(R u57 Z2493 57),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,Z1600,Z2573⟩,⟨⟨(R u65 Z418 65),Z3959,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1102,(R u101 Z1932 101),(R Z2801 u120 120)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R u121 Z1277 121),(R Z2220 u123 123),(R u64 Z3160 64)⟩,⟨Z774,Z1494,Z2374,Z3449⟩⟩,⟨⟨⟨Z178,Z3767,Z178,Z178⟩,Z958,(R Z1654 u128 128),Z2624⟩,⟨⟨(R u26 Z456 26),Z3984,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u7 Z1132 7),(R (R (R Z2060 u100 100) u103 103) u120 120),(R u57 Z2920 57)⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,Z1365,(R u124 Z2255 124),Z3251⟩,⟨Z799,(R u26 Z1517 26),Z2414,Z3515⟩⟩,⟨⟨⟨Z291,Z3830,Z291,Z291⟩,Z998,(R (R Z1759 u97 97) u100 100),(R u124 Z2682 124)⟩,⟨⟨Z494,Z4012,Z494,Z494⟩,(R u71 Z1174 71),Z2124,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z699,(R u26 Z1397 26),(R u101 Z2311 101),Z3322⟩,⟨(R u65 Z845 65),Z1553,Z2457,Z3574⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3888,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1032,(R u36 Z1841 36),Z2753⟩,⟨⟨Z535,Z4063,Z535,Z535⟩,Z1220,(R Z2167 u122 122),(R u57 Z3110 57)⟩,⟨(R u71 Z740 71),(R u124 Z1439 124),Z2348,Z3388⟩,⟨Z880,Z1580,(R Z2511 u33 33),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,Z1585,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z365 71),Z3941,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1056,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2771⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,(R Z1233 u120 120),Z2191,(R u57 Z3124 57)⟩,⟨(R u71 Z749 71),Z1469,Z2361,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u64 Z1610 64),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z431 65),Z3965,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1109,(R u101 Z1938 101),Z2817⟩,⟨⟨Z597,Z4146,Z597,Z597⟩,(R (R u26 Z1310 26) u58 58),(R u36 Z2225 36),Z3194⟩,⟨Z782,Z1499,Z2380,Z3471⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3782,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z970,Z1712,(R Z2641 u123 123)⟩,⟨⟨Z470,Z3994,Z470,Z470⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨(R Z647 u69 69),Z1373,(R u124 Z2265 124),(R (R Z3260 u123 123) u128 128)⟩,⟨Z805,Z1529,Z2427,Z3545⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1005,(R u36 Z1773 36),(R u37 Z2719 37)⟩,⟨⟨Z503,Z4035,Z503,Z503⟩,Z1184,(R Z2141 u58 58),(R u57 Z3014 57)⟩,⟨Z704,(R u26 Z1406 26),Z2329,Z3334⟩,⟨(R u65 Z854 65),Z1558,Z2483,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,Z906,Z1590,Z2548⟩,⟨⟨(R u71 Z369 71),Z3951,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1073 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2786⟩,⟨⟨Z571,Z4132,Z571,Z571⟩,(R u57 (R u26 Z1242 26) 57),Z2196,(R u121 Z3138 121)⟩,⟨Z759,Z1479,Z2367,Z3433⟩⟩,⟨⟨⟨Z155,Z3753,Z155,Z155⟩,(R Z943 u3 3),Z1627,Z2594⟩,⟨⟨(R u26 Z443 26),Z3974,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1123,Z1957,Z2843⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,(R (R u26 Z1314 26) u58 58),(R u36 Z2232 36),(R (R Z3207 u122 122) u128 128)⟩,⟨Z790,(R u26 Z1506 26),Z2388,Z3501⟩⟩,⟨⟨⟨Z267,Z3789,Z267,Z267⟩,Z979,(R u36 Z1727 36),Z2647⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,(R u71 Z1161 71),(R u121 Z2096 121),(R (R u57 Z2929 57) u58 58)⟩,⟨Z675,(R Z1390 u123 123),(R u37 Z2278 37),(R u64 Z3274 64)⟩,⟨(R u1 Z814 1),Z1536,(R Z2434 u103 103),Z3563⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1017,(R u36 Z1822 36),(R u101 Z2734 101)⟩,⟨⟨(R Z515 u3 3),Z4044,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1199,Z2145,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z722 7),Z1426,Z2336,Z3372⟩,⟨(R u26 Z866 26),Z1565,(R Z2487 u128 128),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z914 u90 90),Z1595,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z398 1),Z3955,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1080,(R u37 Z1911 37),Z2798⟩,⟨⟨Z577,(R (R Z4136 u56 56) u120 120),Z577,Z577⟩,(R u57 Z1253 57),Z2205,(R u121 Z3149 121)⟩,⟨Z769,Z1489,Z2371,Z3443⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3759,(R u36 Z159 36),(R u36 Z159 36)⟩,Z948,Z1638,Z2619⟩,⟨⟨Z453,Z3979,Z453,Z453⟩,Z1127,(R (R Z2035 u39 39) u56 56),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z621 u5 5),Z4156,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1361,(R u36 Z2241 36),(R u64 Z3214 64)⟩,⟨Z796,(R u26 Z1512 26),(R Z2408 u39 39),Z3509⟩⟩,⟨⟨⟨Z285,Z3820,Z285,Z285⟩,Z994,Z1755,(R u36 Z2663 36)⟩,⟨⟨(R Z490 u90 90),Z4009,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1169 71),(R Z2112 u97 97),(R u121 Z2942 121)⟩,⟨Z684,Z1394,(R u101 Z2304 101),Z3318⟩,⟨Z833,Z1546,(R u64 Z2451 64),Z3569⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1022,(R u36 Z1834 36),(R u101 Z2742 101)⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,Z1210,Z2158,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u71 Z733 71),(R u124 Z1430 124),Z2342,Z3384⟩,⟨Z877,Z1571,(R u57 Z2497 57),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,Z1603,Z2579⟩,⟨⟨(R u65 Z421 65),Z3960,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1103,(R u101 Z1933 101),(R Z2802 u120 120)⟩,⟨⟨Z586,Z4141,Z586,Z586⟩,(R u121 Z1279 121),(R Z2221 u123 123),(R u64 Z3172 64)⟩,⟨Z775,Z1495,Z2375,Z3456⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,Z961,(R Z1655 u128 128),Z2626⟩,⟨⟨(R u26 Z457 26),Z3990,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u7 Z1135 7),Z2064,(R u57 Z2921 57)⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,Z1366,Z2256,Z3252⟩,⟨Z800,(R u26 Z1518 26),Z2415,Z3519⟩⟩,⟨⟨⟨Z292,Z3833,Z292,Z292⟩,Z999,(R (R Z1760 u97 97) u100 100),(R u124 Z2688 124)⟩,⟨⟨Z496,(R (R Z4013 u56 56) u120 120),Z496,Z496⟩,(R u71 Z1175 71),Z2126,(R u57 Z3010 57)⟩,⟨Z700,Z1399,(R u101 Z2313 101),Z3324⟩,⟨(R u65 Z847 65),Z1554,Z2462,Z3575⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3889,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1044 u5 5),(R u36 Z1842 36),Z2758⟩,⟨⟨Z538,Z4070,Z538,Z538⟩,Z1222,(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨(R u71 Z742 71),(R u124 Z1440 124),Z2349,Z3390⟩,⟨(R u26 Z881 26),Z1581,(R u121 Z2516 121),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1586,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z366 71),Z3943,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1058,(R u101 Z1891 101),Z2772⟩,⟨⟨Z547,(R (R Z4075 u56 56) u120 120),Z547,Z547⟩,(R Z1234 u120 120),Z2193,(R u121 Z3132 121)⟩,⟨(R u71 Z751 71),Z1470,Z2362,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,(R u64 Z1615 64),(R Z2591 u122 122)⟩,⟨⟨Z436,Z3971,Z436,Z436⟩,Z1112,(R u101 Z1939 101),Z2824⟩,⟨⟨Z598,Z4147,Z598,Z598⟩,(R (R u26 Z1311 26) u58 58),Z2227,Z3204⟩,⟨Z785,Z1500,Z2382,Z3473⟩⟩,⟨⟨⟨Z247,Z3783,Z247,Z247⟩,Z973,(R u36 Z1723 36),(R Z2642 u123 123)⟩,⟨⟨Z473,(R (R Z3995 u56 56) u120 120),Z473,Z473⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨(R Z651 u69 69),Z1378,(R u124 Z2268 124),(R (R Z3262 u123 123) u128 128)⟩,⟨Z806,Z1530,(R Z2430 u103 103),Z3546⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1011,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2722⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,Z1187,(R Z2142 u58 58),(R u57 Z3015 57)⟩,⟨(R u7 Z710 7),(R u26 Z1408 26),Z2330,Z3335⟩,⟨Z859,Z1559,(R Z2484 u128 128),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,Z1591,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3952,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1075 u69 69),Z1905,Z2788⟩,⟨⟨Z572,Z4133,Z572,Z572⟩,(R u57 (R u26 Z1244 26) 57),Z2198,(R u121 Z3142 121)⟩,⟨Z762,Z1484,Z2368,Z3436⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3756,(R u36 Z156 36),(R u36 Z156 36)⟩,Z944,Z1633,Z2615⟩,⟨⟨(R u26 Z446 26),Z3975,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1124,Z2011,Z2847⟩,⟨⟨Z606,Z4152,Z606,Z606⟩,Z1341,(R u36 Z2234 36),(R Z3209 u122 122)⟩,⟨Z791,(R u26 Z1507 26),Z2389,Z3505⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3791,(R Z269 u5 5),(R Z269 u5 5)⟩,Z980,(R u36 Z1728 36),(R u36 Z2650 36)⟩,⟨⟨Z484,Z4001,Z484,Z484⟩,(R u71 Z1163 71),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨Z678,(R Z1391 u123 123),(R u37 Z2285 37),(R u64 Z3280 64)⟩,⟨(R u1 Z817 1),Z1540,Z2435,Z3564⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3877,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,(R u36 Z1827 36),(R u101 Z2736 101)⟩,⟨⟨(R Z519 u3 3),Z4045,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1205 u56 56),Z2147,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u7 Z723 7),(R u124 Z1427 124),Z2339,Z3373⟩,⟨Z868,Z1566,Z2488,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z916 u90 90),Z1597,(R Z2567 u58 58)⟩,⟨⟨Z410,(R (R Z3956 u56 56) u120 120),Z410,Z410⟩,Z1098,(R u37 Z1912 37),Z2799⟩,⟨⟨Z578,Z4138,Z578,Z578⟩,(R u121 Z1274 121),(R Z2217 u123 123),(R u121 Z3150 121)⟩,⟨Z770,Z1490,Z2372,Z3445⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3762,(R u36 Z160 36),(R u36 Z160 36)⟩,Z952,Z1644,Z2621⟩,⟨⟨(R u26 Z454 26),Z3980,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1128,Z2052,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1363,Z2250,(R u64 Z3218 64)⟩,⟨Z797,(R u26 Z1513 26),Z2409,Z3512⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,Z995,Z1756,(R u124 Z2675 124)⟩,⟨⟨(R Z492 u90 90),Z4010,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1171 71),Z2117,(R u121 Z2943 121)⟩,⟨Z685,(R u26 Z1395 26),(R u101 Z2307 101),Z3319⟩,⟨(R u65 Z840 65),(R Z1547 u90 90),(R u64 Z2454 64),Z3570⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3883,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1025,(R u36 Z1839 36),(R u101 Z2745 101)⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,Z1213,(R Z2164 u122 122),Z3105⟩,⟨(R u71 Z736 71),Z1437,Z2344,Z3385⟩,⟨(R u26 Z878 26),Z1572,(R u57 Z2499 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,Z1604,Z2580⟩,⟨⟨(R u65 Z424 65),Z3961,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1105,(R u101 Z1934 101),(R Z2803 u120 120)⟩,⟨⟨Z593,Z4142,Z593,Z593⟩,(R u121 Z1280 121),(R Z2222 u123 123),(R Z3183 u58 58)⟩,⟨Z776,Z1496,Z2376,Z3458⟩⟩,⟨⟨⟨Z184,Z3776,Z184,Z184⟩,(R Z964 u67 67),(R Z1656 u128 128),Z2627⟩,⟨⟨(R u26 Z459 26),Z3991,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u7 Z1137 7),(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z635,(R (R Z4163 u56 56) u120 120),Z635,Z635⟩,Z1369,(R u124 Z2259 124),Z3257⟩,⟨Z801,(R u26 Z1519 26),Z2418,Z3521⟩⟩,⟨⟨⟨Z293,Z3840,Z293,Z293⟩,Z1000,(R (R Z1761 u97 97) u100 100),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z497,Z4015,Z497,Z497⟩,Z1177,Z2135,(R u57 Z3011 57)⟩,⟨Z701,Z1400,(R u101 Z2317 101),Z3325⟩,⟨(R u65 Z849 65),Z1555,Z2465,Z3577⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3891,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1046 u5 5),(R u36 Z1843 36),Z2760⟩,⟨⟨(R Z540 u67 67),Z4071,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1225,(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨(R u71 Z745 71),(R Z1441 u90 90),Z2353,Z3401⟩,⟨(R u26 Z882 26),Z1582,(R u121 Z2519 121),Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
