import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (lf 6644097059) (lf 55530236715013) (lf 15101272273)) (node (node (lf 1433759) (lf 3195229) (lf 1433759) (lf 1433759)) (lf 8560081976655523119240) (lf 6241755149) (lf 7584161833)) (node (node (lf 47832446984211) (lf 1638472) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 47834326425623) (lf 62129856897071)) (node (lf 414348759850500116) (lf 549473243359428634) (lf 53332555817045) (lf 7986798679))) (node (node (node (lf 2483200005) (lf 3211543) (lf 2483200005) (lf 2483200005)) (lf 10773348923200854310916) (lf 1026937276964839556) (lf 59930162274341)) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (lf 129205167022243) (lf 53331750363153) (lf 7449976939)) (node (node (lf 963870386419851410) (lf 123157785346106) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030833321) (lf 53332287348821) (lf 1144046262788374702)) (node (lf 6375596059) (lf 138550948757660) (lf 105180088500219139439820828) (lf 8255266875))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 3837319128084159971396) (lf 1892455)) (node (node (lf 5570256915) (lf 1277980) (lf 5570256915) (lf 5570256915)) (lf 11611234469) (lf 1728595) (lf 59930565189677)) (node (node (lf 119307817394327) (lf 126457259802696) (lf 119307817394327) (lf 119307817394327)) (lf 1499191) (lf 6510288969) (lf 974947)) (node (lf 53328528793629) (lf 69823216672815) (lf 69825498701915) (lf 572024230805094494))) (node (node (node (lf 900803498022609028) (lf 3227975) (lf 900803498022609028) (lf 900803498022609028)) (lf 1035923583082487970) (lf 745549) (lf 7047274597)) (node (node (lf 10182981046450943836164) (lf 126455112319016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16040468655) (lf 414379549934632980) (lf 139104396091627)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7010591510958326464662) (lf 1794139) (lf 2023603)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 1008928926708973726) (lf 16980517057)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 11953940561512800755716) (lf 7181475939)) (node (node (lf 2214731789) (lf 3244383) (lf 2214731789) (lf 2214731789)) (lf 1400875) (lf 15906513101) (lf 128108608659657)) (node (node (lf 10256777044239291965458) (lf 1867876) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 35737416572945) (lf 4353827965996922093590) (lf 69826438291503)) (node (lf 10537361557) (lf 12953542829) (lf 51133398294557) (lf 17114783959))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 179227241021511) (lf 486445941139210276)) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 12396716465226405969936) (lf 8255299691)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 1466419) (lf 53332287348809) (lf 62129856946225)) (node (lf 3468267126628559306774) (lf 35738356244511) (lf 139103053766869) (lf 68727664902236))) (node (node (node (lf 9740061028098951421956) (lf 3309867) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 3837319128084159954952) (lf 4353927054535982596134)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 6107619411) (lf 62129722662957)) (node (node (lf 6789122479188201341064) (lf 117661971955796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253416822489110) (lf 123709622509781) (lf 1007699)) (node (lf 18143888220177) (lf 106115691405495) (lf 69825498701855) (lf 572022031244836926))) (node (node (node (lf 9887797121270329483268) (lf 3195211) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786647049) (lf 1925325) (lf 62129454243913)) (node (node (lf 86321931657349) (lf 102266124582956) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 121510330785989) (lf 139104396091621)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 9076653869361651826838) (lf 6241869851) (lf 1108019663920054450)) (node (lf 106113677893785) (lf 4362584112) (lf 53332690051153) (lf 139654889996480)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 112713432342661) (lf 15504023779)) (node (node (lf 3288473609) (lf 3178861) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 15906611405) (lf 128108608430249)) (node (node (lf 100615985504407) (lf 2080894) (lf 100615985504407) (lf 100615985504407)) (lf 91880723694654925561987088) (lf 122609976533143) (lf 132507192090855)) (node (lf 8117288054694580748428) (lf 16980074669) (lf 53332555767837) (lf 16577650871))) (node (node (node (lf 13221601413) (lf 3211553) (lf 13221601413) (lf 13221601413)) (lf 774711505958748292) (lf 15436677319) (lf 134706081112293)) (node (node (lf 1204243) (lf 109961363914776) (lf 1204243) (lf 1204243)) (lf 59926403964965) (lf 132506252353737) (lf 15906726115)) (node (node (lf 396334361072549896) (lf 126456722931776) (lf 396334361072549896) (lf 396334361072549896)) (lf 3959840803) (lf 48934106505241) (lf 508967238281003056)) (node (lf 10671579287) (lf 69823350956087) (lf 123709890928797) (lf 8389492828))) (node (node (node (lf 92918464454789) (lf 3326257) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 128107132035271) (lf 9076870068535266394310)) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 14430150867) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 131955623329876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 531458844581478422) (lf 123709622509721) (lf 679987)) (node (lf 53328528777233) (lf 140200686117047) (lf 12913288357932669026334) (lf 1148553160883421374))) (node (node (node (lf 918828892453732493) (lf 3342667) (lf 918828892453732493) (lf 918828892453732493)) (lf 468400752277356552) (lf 5436448837) (lf 57731273269289)) (node (node (lf 702645114753925252) (lf 123156845821996) (lf 702645114753925252) (lf 702645114753925252)) (lf 26941189365801) (lf 121510330671253) (lf 139104396091565)) (node (node (lf 981886983952629915) (lf 138554572243056) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107875993) (lf 4501428942933745877018) (lf 2023543)) (node (lf 106113677861009) (lf 4362469408) (lf 436900847076180048) (lf 3187075)))) (node (node (node (node (lf 4630585349) (lf 3293455) (lf 4630585349) (lf 4630585349)) (lf 55528357437477) (lf 125908377247941) (lf 15504007331)) (node (node (lf 5436219409) (lf 3244399) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 62127843418185) (lf 132506789159081)) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783081) (lf 9076770979996205891734) (lf 140203773485287)) (node (lf 4228128799) (lf 16980123805) (lf 68725718556749) (lf 8389615675))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 40136939708425) (lf 8707908163813707907236)) (node (node (lf 5570207763) (lf 131951596797976) (lf 5570207763) (lf 5570207763)) (lf 486415151055323172) (lf 1080987069898653896) (lf 62129722712165)) (node (node (lf 101715094462613) (lf 116561655005256) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 53332287332377) (lf 16175177961)) (node (lf 14966579351) (lf 34638576148511) (lf 139103053717661) (lf 2089087))) (node (node (node (lf 92919001391241) (lf 3195205) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360931) (lf 8560226109437932765320) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 14430134419) (lf 110016824881924623630630988)) (node (node (lf 32437539397651) (lf 125358687682646) (lf 32437539397651) (lf 32437539397651)) (lf 100617327796375) (lf 119311307448473) (lf 2007251)) (node (lf 53330676293657) (lf 140200551866543) (lf 140202833862871) (lf 17114734817))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (lf 97318121808009) (lf 6241755205) (lf 7047258185)) (node (node (lf 47830433718291) (lf 139649520484396) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 9002984002601856041108) (lf 1957999)) (node (lf 51129505521691) (lf 105565532782744) (lf 14967070875) (lf 974903)) (node (lf 1335331) (lf 1613893) (lf 436899747296051232) (lf 3260675))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 286725) (lf 286725)) (lf 11208532131) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 11678236816) (lf 3277149) (lf 11678236816) (lf 11678236816)) (lf 8560118005452542083208) (lf 7315496973) (lf 62129453998121)) (node (node (lf 47832447049751) (lf 1736788) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605713) (lf 52232641372183) (lf 69826572574767)) (node (lf 414348759850500108) (lf 549471593488007194) (lf 68725987057755) (lf 7986798647))) (node (node (node (lf 4630683653) (lf 3227927) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 1630279) (lf 486445941139456068)) (node (node (lf 10805715081) (lf 3187075) (lf 10805715081) (lf 10805715081)) (lf 1053937981860438178) (lf 62127843385361) (lf 7315742819)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 106114751733905) (lf 48934106603593) (lf 1144046262788341934)) (node (lf 4228112407) (lf 1564735) (lf 105181121531399715726917660) (lf 8255135803))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 3246987285079943315464) (lf 61029808365639)) (node (node (lf 3025491222364862709779) (lf 100066027552796) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11611234445) (lf 5839167571) (lf 68726792478765)) (node (node (lf 119307280507017) (lf 131954818023496) (lf 119307280507017) (lf 119307280507017)) (lf 34638307680279) (lf 53332287234073) (lf 974931)) (node (lf 35736342749209) (lf 69823216672799) (lf 53332690034719) (lf 572024230805094462))) (node (node (node (lf 900812294115631236) (lf 3260743) (lf 900812294115631236) (lf 900812294115631236)) (lf 1035927981531660455) (lf 876635) (lf 57731273498697)) (node (node (lf 86321931657363) (lf 131952670539816) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 396363501956268052) (lf 132507057873069)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925158) (lf 6376104027) (lf 1859795)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 1144037465621479582) (lf 16980385985)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (lf 15235080355) (lf 11953940565911115702276) (lf 6778806307)) (node (node (lf 3288473613) (lf 3277151) (lf 3288473613) (lf 3288473613)) (lf 32438747504683) (lf 14832738501) (lf 128108608659625)) (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 4353854988144777674774) (lf 13503521126143666995246)) (node (lf 10805813397) (lf 12953542813) (lf 68725718605853) (lf 17114783927))) (node (node (node (lf 13221568645) (lf 3277083) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 179227241136199) (lf 130307766132963)) (node (node (lf 14027071633) (lf 1245208) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 12396716473473078755344) (lf 7449960491)) (node (node (lf 18143619751945) (lf 139650460008506) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 6510288983) (lf 62129856716849)) (node (lf 10805829783) (lf 69823350956091) (lf 121510733455517) (lf 8389607532))) (node (node (node (lf 9740205143287027277828) (lf 3178801) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 114912455614661) (lf 4353900032388126785574)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 5839151123) (lf 68727060930637)) (node (node (lf 7969714099905612644488) (lf 123159530176596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 531458844581576742) (lf 119311441764553) (lf 1007667)) (node (lf 35736342732825) (lf 140200686117051) (lf 69825364451415) (lf 17114718431))) (node (node (node (lf 86321394720901) (lf 3244363) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277372964) (lf 1925339) (lf 62129454243881)) (node (node (lf 117108525703317) (lf 109962706092076) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 117112149942421) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 9076653868811560468630) (lf 6376087635) (lf 16980549861)) (node (lf 123705863938201) (lf 4362584096) (lf 53332690051105) (lf 139654084690112)))) (node (node (node (node (lf 872488965) (lf 3211535) (lf 872488965) (lf 872488965)) (lf 55528088969251) (lf 125908377215173) (lf 15772459235)) (node (node (lf 5435957257) (lf 3195245) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318601250) (lf 14832738445) (lf 132506789388489)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 9076798002144061571270) (lf 140203907735787)) (node (lf 1302559) (lf 16980074653) (lf 68725987057741) (lf 8523849851))) (node (node (node (lf 11074183301) (lf 3277089) (lf 11074183301) (lf 11074183301)) (lf 1026915284316102818) (lf 15436792007) (lf 130307766132933)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 26941055082509) (lf 123709085524113) (lf 15906726059)) (node (node (lf 396334361072533512) (lf 131954281152576) (lf 396334361072533512) (lf 396334361072533512)) (lf 3959840787) (lf 5973401625) (lf 508967238280806448)) (node (lf 12819095707) (lf 69823350956079) (lf 139103322218653) (lf 2072821))) (node (node (node (lf 92919001325701) (lf 3277119) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 128107668971721) (lf 9076870068535266394278)) (node (node (lf 46730922074131) (lf 94569274638376) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 14698586323) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 138552693194836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107957927) (lf 119311441666201) (lf 549504032302579762)) (node (lf 53330676293661) (lf 105015911309487) (lf 12913288357382577635358) (lf 17114833137))) (node (node (node (lf 918828892453707908) (lf 3178833) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 6241787981) (lf 7584161893)) (node (node (lf 954848892909928580) (lf 125355869110316) (lf 954848892909928580) (lf 954848892909928580)) (lf 35737416622125) (lf 9003002018649834406084) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 139654083887216) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288604825) (lf 14967087323) (lf 1040503)) (node (lf 123705863905425) (lf 1581247) (lf 436900847076180000) (lf 3195139)))) (node (node (node (node (lf 1409392645) (lf 3326223) (lf 1409392645) (lf 1409392645)) (lf 55528088969221) (lf 125908377182341) (lf 15772442787)) (node (node (lf 2951695242168969035784) (lf 3285391) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129205167038635) (lf 62128917192781) (lf 1080992019110461640)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849705) (lf 9076798002144061472918) (lf 140203773452463)) (node (lf 6375612447) (lf 16979959965) (lf 51132995575837) (lf 8523833451))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 44535120453641) (lf 9003056068993060733092)) (node (node (lf 1812127763) (lf 138548666662936) (lf 1812127763) (lf 1812127763)) (lf 3984712917445207425036) (lf 1008921229187940496) (lf 68727060930667)) (node (node (lf 119307280507029) (lf 117661166649416) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 5973385289) (lf 16175145169)) (node (lf 14966841503) (lf 69823216705591) (lf 9298167940976811278492) (lf 69827243663455))) (node (node (node (lf 110511187435657) (lf 3227973) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 8560262138234951729288) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 109962437656616) (lf 46730922074117) (lf 46730922074117)) (lf 11879702699) (lf 14698569875) (lf 110016382146554406048989228)) (node (node (lf 50031738724379) (lf 131955757547606) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 123709622395033) (lf 2007219)) (node (lf 53330676293649) (lf 140200551866527) (lf 123710025162911) (lf 17114734785))) (node (node (node (lf 148437157003280) (lf 3227987) (lf 148437157003280) (lf 148437157003280)) (lf 128104447385737) (lf 7315497029) (lf 7047258153)) (node (node (lf 30238650343447) (lf 1490998) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446959) (lf 9003002017000365523092) (lf 62129856929895)) (node (lf 51129237069845) (lf 279255615845777434) (lf 14698569883) (lf 8523800679)) (node (lf 2617548835) (lf 55530505183301) (lf 123710025212065) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (lf 11476967587) (lf 55531042021381) (lf 1859683)) (node (node (lf 1187857) (lf 3162463) (lf 1187857) (lf 1187857)) (lf 8560118009301034123400) (lf 3984911095072614285324) (lf 7047028777)) (node (node (lf 10256632915856673923090) (lf 1753174) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62126769446957) (lf 4353854988144777773126) (lf 69826438324327)) (node (lf 414347110381682700) (lf 4501284809600976371738) (lf 53332555816989) (lf 7986667575))) (node (node (node (lf 4630814725) (lf 3277079) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 56630687899719) (lf 486445941139456036)) (node (node (lf 11879456905) (lf 3219847) (lf 11879456905) (lf 11879456905)) (lf 1053944579064430763) (lf 62128917192721) (lf 7315742763)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607913) (lf 5973401685) (lf 1974385)) (node (lf 6375596055) (lf 35738356244535) (lf 105181121517887267174711324) (lf 2072701))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 3837319124235667931144) (lf 61029808136231)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (lf 11611185293) (lf 6107603027) (lf 68727060930661)) (node (node (lf 101715094446217) (lf 138551887888456) (lf 101715094446217) (lf 101715094446217)) (lf 30239992635415) (lf 6510288921) (lf 974899)) (node (lf 53328528793625) (lf 96114251527134608856825886) (lf 69825498701911) (lf 572024230804963390))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 42334217805837) (lf 42334217805837)) (lf 1384489) (lf 181426532859980) (lf 57731273498665)) (node (node (lf 117108257235091) (lf 1409068) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 414379549934518292) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651925142) (lf 6241869907) (lf 1859763)) (node (lf 123705863954585) (lf 1581121) (lf 1144036915530088606) (lf 16175079617)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 117111747322053) (lf 7181492323)) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (lf 32438613270563) (lf 15906480325) (lf 132506789404873)) (node (node (lf 100615582834835) (lf 1966192) (lf 100615582834835) (lf 100615582834835)) (lf 62125695639569) (lf 122610110881991) (lf 13503584177088541573166)) (node (lf 14832378013) (lf 16980123835) (lf 53332555767885) (lf 16577781975))) (node (node (node (lf 10000375941) (lf 3326235) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 14027202705) (lf 100065759117336) (lf 14027202705) (lf 14027202705)) (lf 26941055131685) (lf 132506252353741) (lf 4501501009324950700074)) (node (node (lf 396334361072549908) (lf 109964048269376) (lf 396334361072549908) (lf 396334361072549908)) (lf 3691405347) (lf 53332287348761) (lf 62129722499121)) (node (lf 12819112095) (lf 35738356211759) (lf 123709890928845) (lf 8389607516))) (node (node (node (lf 9740205152083120300036) (lf 3260721) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 96218610196643) (lf 119310502125765) (lf 4353927054535982366758)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 6107586579) (lf 68727060930605)) (node (node (lf 7969822190145161576596) (lf 125358553464916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 531458844581576726) (lf 119311441764505) (lf 811091)) (node (lf 53328528777241) (lf 106115691372719) (lf 69825364418591) (lf 17114718399))) (node (node (node (lf 95117487743109) (lf 3260747) (lf 95117487743109) (lf 95117487743109)) (lf 468396903785332744) (lf 15705260236) (lf 7047274569)) (node (node (lf 117108257235077) (lf 116559775957036) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 121510599237829) (lf 132507057823917)) (node (node (lf 120407194820755) (lf 138553901154406) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719529) (lf 8255168603) (lf 16980549845)) (node (lf 123705863938193) (lf 35738289045536) (lf 53332689952801) (lf 138554573062336)))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (lf 55528357404707) (lf 117111478853765) (lf 15369789603)) (node (node (lf 3288604689) (lf 3309933) (lf 3288604689) (lf 3288604689)) (lf 96218878664867) (lf 1712209) (lf 132506789388457)) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (lf 91882494649641645491191824) (lf 8191327264458147414166) (lf 140203907735783)) (node (lf 2214846491) (lf 12953428125) (lf 53332555702301) (lf 8389615723))) (node (node (node (lf 13221666949) (lf 3326241) (lf 13221666949) (lf 13221666949)) (lf 1026915284114751620) (lf 1646665) (lf 9003074085041039229124)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 59926672416805) (lf 132505178546321) (lf 1071986469458690218)) (node (node (lf 88520954929301) (lf 138551351017536) (lf 88520954929301) (lf 88520954929301)) (lf 12550856883) (lf 53332287332425) (lf 508967238012370992)) (node (lf 14966579355) (lf 69823350956063) (lf 139103053717709) (lf 2072813))) (node (node (node (lf 110511187370117) (lf 3350935) (lf 110511187370117) (lf 110511187370117)) (lf 127005338443943) (lf 8560262142083443769540) (lf 8781695141208057757862)) (node (node (lf 46731190509587) (lf 1376296) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 14295916691) (lf 59930162339885)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 105015642841255) (lf 123709622493385) (lf 2023669)) (node (lf 35736342700049) (lf 105015911309471) (lf 123710025195735) (lf 17114833121))) (node (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (lf 128104984289447) (lf 7315529805) (lf 62129454227529)) (node (node (lf 1237015) (lf 126455380754476) (lf 1237015) (lf 1237015)) (lf 62125695688749) (lf 8117540287063797563540) (lf 139104127590573)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 105565532897448) (lf 14832853203) (lf 974951)) (node (lf 123708011454617) (lf 12953575601) (lf 436900847076114464) (lf 3227907)))) (node (node (node (node (lf 2483134469) (lf 3195157) (lf 2483134469) (lf 2483134469)) (lf 55528357404677) (lf 954875284611965060) (lf 1876069)) (node (node (lf 9731940489) (lf 3309935) (lf 9731940489) (lf 9731940489)) (lf 102816082649251) (lf 53331750395921) (lf 1080992019110232232)) (node (node (lf 819742003801809042) (lf 116560715481146) (lf 819742003801809042) (lf 819742003801809042)) (lf 106114751766697) (lf 9076798001593970114710) (lf 1144046262788374758)) (node (lf 2080595991) (lf 105565599924380) (lf 68725718556701) (lf 8523833435))) (node (node (node (lf 22541666164741) (lf 3309861) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 57729796874309) (lf 9003074083391570215076)) (node (node (lf 3422740499) (lf 139648178307096) (lf 3422740499) (lf 3422740499)) (lf 486415151055323148) (lf 1080978823225868432) (lf 62129722712109)) (node (node (lf 88520954929289) (lf 123158724870216) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 48933972287513) (lf 8892402629997261095088)) (node (lf 1318945) (lf 69823216705583) (lf 1826911) (lf 69827243663423))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 46731190509573) (lf 116559507521576) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 1744981) (lf 110016824868412175078228012)) (node (node (lf 10404224882845128286226) (lf 138552827412566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135802505322663) (lf 1008925627905638600) (lf 2023651)) (node (lf 87046200935750735069642768) (lf 140200551833775) (lf 140202833862815) (lf 17114603713))) (node (node (node (lf 1302673) (lf 3293523) (lf 1302673) (lf 1302673)) (lf 6789194545579406164104) (lf 5167947789) (lf 57731139051561)) (node (node (lf 47830836387863) (lf 1523770) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 9003002018649834291348) (lf 69826572574827)) (node (lf 51129505521685) (lf 549473243359494186) (lf 999920078253867162) (lf 8523800663)) (node (lf 2886000675) (lf 55531042054213) (lf 15101321425) (lf 3293443))))) (node (node (node (node (node (lf 141839281831940) (lf 3227913) (lf 141839281831940) (lf 141839281831940)) (lf 12013838499) (lf 11953868503918762827780) (lf 6913040483)) (node (node (lf 1140957193) (lf 3211615) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034107016) (lf 14832771277) (lf 132506789404901)) (node (node (lf 10256777031044749778962) (lf 1835104) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 62125695672337) (lf 4353854988144777773078) (lf 69826438324271)) (node (lf 414348759850450956) (lf 855786745484361882) (lf 68725718605909) (lf 17114783975))) (node (node (node (lf 10000343173) (lf 3326231) (lf 10000343173) (lf 10000343173)) (lf 125905692565667) (lf 179226167279687) (lf 468429893160960036)) (node (node (lf 14026940553) (lf 92369177608216) (lf 14026940553) (lf 14026940553)) (lf 1053944578930204834) (lf 12396644407632368042000) (lf 7449960547)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 132503030800529) (lf 48934106603545) (lf 62129856946257)) (node (lf 6375858207) (lf 35738356244527) (lf 123709890978005) (lf 68727732019293))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 40134926082057) (lf 40134926082057)) (lf 10846928735012546469922) (lf 3837319128084159971336) (lf 4353927054535982596166)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 8707655931444491223180) (lf 5704933395) (lf 62129722662989)) (node (node (lf 119307280490633) (lf 139651399532616) (lf 119307280490633) (lf 119307280490633)) (lf 34638307581975) (lf 5973286937) (lf 1007715)) (node (lf 53330676293663) (lf 96114251522628260181950494) (lf 53332690001951) (lf 572024230268092478))) (node (node (node (lf 9887797112474236461060) (lf 3162443) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786663461) (lf 1794253) (lf 7584161895)) (node (node (lf 117108525670547) (lf 100067101294636) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 119311307530437) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 131956697071716) (lf 120407060603027) (lf 120407060603027)) (lf 9076626847213796245654) (lf 8255152219) (lf 1728691)) (node (lf 88521223381137) (lf 35738356162593) (lf 1843297) (lf 139654890127584)))) (node (node (node (node (lf 10872832132) (lf 3326221) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 125907840344261) (lf 6913024035)) (node (node (lf 2214731785) (lf 3342687) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 13758931085) (lf 132506789404841)) (node (node (lf 118207768879251) (lf 2064508) (lf 118207768879251) (lf 118207768879251)) (lf 62126769446929) (lf 122609976631495) (lf 13503584176538450182190)) (node (lf 14832345237) (lf 12550774941) (lf 68725987057749) (lf 16577781943))) (node (node (node (lf 11074117765) (lf 3178785) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 14362935495) (lf 125909316706469)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926672416811) (lf 123709085556881) (lf 16040960235)) (node (node (lf 396330512580509704) (lf 117660629778496) (lf 396330512580509704) (lf 396330512580509704)) (lf 3691405331) (lf 5973401673) (lf 508967238281003088)) (node (lf 14966595743) (lf 35738356211743) (lf 139103322218709) (lf 68727664902236))) (node (node (node (lf 84122371432581) (lf 3309873) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 110514274869385) (lf 4353927053985891008550)) (node (node (lf 7748434236364146507923) (lf 138548935098396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 12470404365078758055954) (lf 62129722466349)) (node (node (lf 7969822186296669536392) (lf 126458065109076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 531454995955236886) (lf 123709622509769) (lf 811059)) (node (lf 35736342732817) (lf 106115691372703) (lf 12913153249393756520478) (lf 17114587327))) (node (node (node (lf 918820095555379332) (lf 3293515) (lf 918820095555379332) (lf 918820095555379332)) (lf 468400752277372936) (lf 1679437) (lf 7047274537)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 119311307415701) (lf 139104396091597)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 6376087579) (lf 16443547861)) (node (lf 123708011454621) (lf 35738289045536) (lf 53332555735073) (lf 3162371)))) (node (node (node (node (lf 2483101701) (lf 3260687) (lf 2483101701) (lf 2483101701)) (lf 24741763391493) (lf 125907571875973) (lf 15772475619)) (node (node (lf 5436088337) (lf 3211631) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 53331750395977) (lf 128108474212521)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 97318524526761) (lf 9076798002144061571222) (lf 132507192058031)) (node (lf 2214846487) (lf 16980123821) (lf 68725987057693) (lf 8389615707))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 44535120453701) (lf 9003074085041039229092)) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 216197523944275980) (lf 132506252353681) (lf 1941613)) (node (node (lf 84122774184073) (lf 139650862661696) (lf 84122774184073) (lf 84122774184073)) (lf 12282388643) (lf 6510288981) (lf 508966138500743216)) (node (lf 12819095703) (lf 34638576148527) (lf 121510330736797) (lf 2072797))) (node (node (node (lf 110512261111941) (lf 3178821) (lf 110512261111941) (lf 110512261111941)) (lf 127005875314855) (lf 7969930299079227113608) (lf 9076843046387410583718)) (node (node (lf 15944596496389) (lf 102265856147496) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 14698602707) (lf 68726792233005)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 105015642841239) (lf 123709622493337) (lf 2007267)) (node (lf 53328528744465) (lf 140200551866551) (lf 140202833862875) (lf 17114833089))) (node (node (node (lf 385041) (lf 3244369) (lf 385041) (lf 385041)) (lf 128104447402121) (lf 5436448781) (lf 62129454227497)) (node (node (lf 30238247673875) (lf 131952938975276) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 9003002018649834406036) (lf 130307497500845)) (node (lf 18143888236565) (lf 105565532897432) (lf 14967070931) (lf 974935)) (node (lf 8265006124671624773776) (lf 1581233) (lf 436900846807679008) (lf 3252619)))) (node (node (node (node (lf 4630618117) (lf 3227925) (lf 4630618117) (lf 4630618117)) (lf 10773096719422698307588) (lf 1026932878649892996) (lf 55531981545509)) (node (node (lf 10805715085) (lf 3342703) (lf 10805715085) (lf 10805715085)) (lf 129204361715875) (lf 62128917192777) (lf 1925227)) (node (node (lf 963857191877664914) (lf 117660227125306) (lf 963857191877664914) (lf 963857191877664914)) (lf 97318390276241) (lf 1777753) (lf 1080995317913796782)) (node (lf 4228112411) (lf 138551351525548) (lf 68725718491165) (lf 8523833403))) (node (node (node (lf 40134925950981) (lf 3211559) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 44535120437257) (lf 9003074085041038983332)) (node (node (lf 5570224147) (lf 92369446043676) (lf 5570224147) (lf 5570224147)) (lf 486415151055273996) (lf 1080987069898653840) (lf 68726792478821)) (node (node (lf 101715631349911) (lf 125357748158536) (lf 101715631349911) (lf 101715631349911)) (lf 837769598262853778) (lf 5973385241) (lf 1007735)) (node (lf 35736342749213) (lf 69823216705567) (lf 53332690034775) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (lf 819750800968704162) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 10182728842672787832836) (lf 117659019165736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819243183) (lf 414379549934633028) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135801968320663) (lf 1008925627905540248) (lf 2023635)) (node (lf 87046201075363972919820304) (lf 140200551833759) (lf 140202699612375) (lf 16980517089))) (node (node (node (lf 1433745) (lf 3178845) (lf 1433745) (lf 1433745)) (lf 8560118009301034123428) (lf 7315628109) (lf 7584161865)) (node (node (lf 47832447000599) (lf 1572928) (lf 47832447000599) (lf 47832447000599)) (lf 26941055115281) (lf 1761367) (lf 69826572574823)) (node (lf 144131132739452940) (lf 549473243359494170) (lf 1810525) (lf 8523800631)) (node (lf 3422871587) (lf 46734143692805) (lf 15101305041) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2479468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d0e29b853f116d24ae29b852512ad2486490892b0b8a247a5a0c4c30a4a137a31cc22b0c2218e259fc57f162d2cf607a8a4696770d941b1811114312ce61298362966f00cc0794b358cce19fc4a04b3387461be43e145758aea15cc289496f8ee625ba598c0f50a0d26b61e783cd010523864d686850cda23824d6c9ad11b527ce19189f2965f0f741ef8082965b04540a84b2b898610942844b2980b202ba593c7ad164b1d2426f463f8c7e1d5c31c4b238e861382590c4c30a112c7e24f8736963b1a4c31a4b1b80ae29ea58cc6cd0f612c5e3c987ac962b03d428b4aff8c222bfa589c0f50b7a145a588c76b045a18da587c29704191c5e3aa875704aa1c5c3294b0d864e2c2e02e8284961313242df8504960f1e4c3e247ef91461fbc003485b9142216a582c0ff025d2c0e12b8b0180be0a12403c8a1100d2bfe3c387150ca12bf63c386190ed127de1b689f695f7146428d84d70bc52be6249806e95ef1e6457ac5970f5921c6438846495e71adc3d84af184720daa577c75f09e52bb62dc84f695d713442a584f695d316a42be4ae78942111a4fcc36706ca0b9c4fc44fd8ece13e227ac4f50eb213f2572c0f502592b8e02f845a95c31834307899495bf1d242704add81f603dc3fb4ab787fa2ada56dc49f08912b6611c826e95af03fc3c2834c95ab10943254ad3839a17e2568c54315792b3e18283f09027204c03d4acd860a2b0a565c6070c8d2b2617e83f0958f12a403d887311462042562c25706c52b0e0e983f09583130c2704abf8d0e18da554c0d915512af624f85f8957704641b3486b90d6119255cc1cb07d52ade3038622956b045428c4ab387fa19d43144ab18a7207640964173819605ca557c6270e9a138a556c11506c92aae1d1836295530734553453d8a7a2a9e023813292df1dd44b74aa5822a0dc41b24aa38d1618da09ec13d04f92a861278362953f106431e4a9d842e09c2436c8830ff711943fd886c953708e43254a99847e0edc1a54a9785c608241544173836205ca54ac0470a8e04ba549c4170c752a463a3862494cb18443458a64951f29c411682830c6e18ec246802b08392a36341849f088d2a2e08a8366951318443c6842d0d12195a4d2c78313492a1e345827e950b13ac20e4a838c4a1d1c3d54a758cca090c135486789361294232806710ce228c40542378b5229d2119c233001608da540c07b078e29fe40b889b10a529f636287aa94f708b41414a79835e02a40414a77883213ca53ac4d309f529ce30884130d1218ea538c76f045a106c31d4a6f8e22185c3284a6d8baa135c2894a6b8222020a534c1bd07d5299e26984f294cb089431b4a6387621f1218dc31b010529863c987a894bf1b7c52ec6130c69296e07684f894b3015420a845a94af02a417080828fe31fc4433846494ab0454216851894a71bfc2e287c694a3181c3124a4f914a1fca526c4a50e6d292e2198691085d29263c987aa8af31a843538622836b06d42bc85e2948f130c28347c9888a024c22047c78f921cfc3e34a458f3e0df2521c7450e961f12520c2e905c20a1251fc77f07760d3251ec4130c6928ee37f872e947310b428e4a3782ca276a51ac86908c90f6e3c5836487b30f641ed8082946703ac2dc876d09a213da518c5c50f8928be18b8082945b1e444824a2b87ae0d92514c25307a60d82513c55901d6052a512c2b7057e1a941494a238ec613da510c9e11211287e1428203050d28762c785f894370f241b24a1984a6020a50bc32104560a1a50ac2250505284e308863494231bd431b4a0f8f160f7c1b24a0d84ae0a0a431c89b10c5282e216878d0a3128263c986d30f55281e3cc87ac940b1dbc209863a9407093c19b83669403093c13e49f784a627dc1e689ff8ec20da24fec24f066e0d824fdc2df13f306b404149f7879a0d824fac31904a60a124f9c319010527c6364873693df0a1c1428203046927b626984f693bb1dbc3b1861513ba13e24f5c42d0cad20a6452882893d31564072814e93cf164429b84e4908f229442349e586e623fa4f1c4b108b9278630386610c4d277e3b784130c6a1d8c27949dd81ca003a4ecc4c313b1276e26a80ce93b3149427149d792121a4c48649d591b624fc34a894293a7186c3b449d187761f124e7c7010df6273603d84651026272e452886893931d8c273863a938f0ec41f449c589a214624e1c5911383074c2f949bf8c221a2c32949bd8362032c08e49bb83960fc24dcc4d10a2d26de1218648936b14cc49d49b389a2144a4d8c0e509aa13da4d7c59d0f5926b63378940935701ec02688111146200a4d4c7830c921d3c1a7481b90ca200603d88011035269e2cb85f2934b090c1a549a387f2138a4c4c783131126863768636933f07641f5499d83a60faa26dc4db0ed1266e3038999843218923fbc00700f61fcc45288128feb001c3fb87f4932f16a42da846c932b001c23287f5114221aa4c9c2ef07d11ffe00388010ffd26463cc87aa931f02544c6c07b06262044451884a93171a3c12b82849313090c324874f0695261e12287010c91261608185c7075e260e28387510699260624d85950bf125fe2c285bf0be525f64be852b0a8224ea4bec9570a5e24f24bdc52b0a8a22d24bcc9490a56252a4b5c41309e525964b589650cce259a4b5c6730cc225aa4bbc30507d1) (ReplayFast.packedGroup 6 0x15c260ecc0b0b9d0b4e169861f12221f543e98907121a306e0ec8c1986160fc260bc1c3182b0ea41f54b979022205c42b88250812000401e8109025d2c8e17b83a707d124de59189370fa624ca591c7d70fc225ca30fc91107331f5c47f42d38c3e0b4c06c80db11f623041dd8b97181e0e6447f42d38a7e0b4c0208bb102660754558c8ff0fc71f8c4834385910e173a169c53f0ee62ff43cf8b2307562ae45588b990f8a1f0c1958a3f134a0d2c60580f7047e08ec1c288130dfa20a40af82d297fb1e7c6008be302592c8e29f87730f3e1ee447d88ff06560eec51f8b970fc61f843e287c3069603dc0018907121a302c37e823f16461a041c28bfd1025187e30f83ab15722e64609c8c118230e6c4724ab18a7e1dcc1d58c0f0f3e1f146068ab0981f0c240ea83ee981b070c0d2812c956314fc3b9879f07561f1460587c31562241c3ef890d077a1bf4409881710fa222c2e78b0d08f22762605c4c50ac61382558c3ab07ca1e7c3dc85e703b22f4455887eb0a7a04cc1f78725007a0bdc40b88250212001419984c70176300c3a9860705a5187e1a088ff0fc61f84486861f01b230261cc88c0980f13142c085c10ae1187e3b9853f077a1a044838bff0f3e0e644608aa9039a1644586861e980b17144824a4f949e04225f1c79f034a2f8a601c8111026215c3f984c709c2138c23c8408980306640cd87c497ef2d1c0ef4a899512242a30fc12d02662f945d8803d1026205c42c861f104a2fdc0844bff8f3e17245f14bfd86022f045fcc6bd0d9e21f25e0c7370e62126c5e043bd8f3e0ef4557c7030f85187e30f875106620ccc27184050fe5187e30f8be717f22aba30fc21304361fcc26387530c3e138a5fdcbe70c522fe6201887c97ef131c27084e30b1a10225fac6f90ca52fce363886a97e30eac3e24bef87562f225f6c84104952fae2de8be98dfe1dec3e04be78d7218243124be5898a16042704be3877e1f1258ec40f16392f8620786890c692f7e1d58ab897bb07140964bdb8fe2202a5ecc4230df219425ebc3b3076a1ff25eac4a90fe221ca5e9c6f30dca11b25e8c79f075628c25e7c6af0e3d2f3629c80d90b2213825e5c79f14612f263cf8b66978f0ff43134bc58b0216344384bc387560fa25e0c6fd10f92efe30887370e6a1adc37c86350ca20fe45dec423088128c63be8a3096cf1dec5b34bbb8ffa21842144bb98f062ede1218665176b181c325438580f6205c424882b0522057c1c24bb38b8217244e64bb18082075c09945ed8bda1cda5d7c0470d0609c25d6c6ef08d92c8e29c85e7039a2c8a5d5c4c709c12ea63648ab2974f20b444742d38f3e1f0c1c282d30d562e9603d889d0e152e8e24d89cc974316f45cfc4230a292e763b1851297371adc39b4b9985fa0fa25cbc3bb0efe0cac51f8b9506952c8e06c8133025a00f40208b970b222e54591834a972f258c5ca8b86951b011c2a18a8c972b08fc11d8adc97270c0439b4b91847608441364b8f903610aa5c6c3050e6d2e2e31d8637091a10725c4c21904e12e1e3bf834a970b165c0e98180828b0a040a2827e97070bec35d89cc97031e4c58383eb07d21eb40cd85630b9e0254400888e94471d5c5114a2f863e28ba5bfc0e5021a226c0a48a29136b016404148b792f6255c29988b6916b22d44da88b0916b14bc2a388b496fb15142a088b096f7145428b878d08612de63b78a858c261da2442c33d110925ae3b7896a946b124424684fa914b014405748a38c161d4a450c76f0c79226e19e84d5021605ac06748938f621eac2c5859f0f2a21aa446c75b0ece13ea32ac6550eba19620b7c16f001d221619d800e9103150455e4855806a2a12428c85510a1211642a8844906b215441a482d90aa20b2413c855104d203e42a880e9013215440444cf911a133a232c88d08c901ee446807a800f2234003485d911a21723fcc89b0ff12056450881490832284420483b914220ea411c8a11045207e450881e90c32284430487d914a28d23f9c8a50fe521ee452889290df22944404859914a216240ec8a510392036452880c9023228c408481991462212267c87d099d205643d84ce88cb21bc232407b903201ea408c81100f51ff640a807a800f1ff400347f98ff2001a59dc371167526163c28984955314d45544b0d8a4a2b024cdc6651335261e3c1898695d31a6458646398d1618e2539c4d315d129662ac8a5894a319845284a29866a28a251fc32b147d285e34a8a1693eb0db44fa47178d1e1c5a4bcc76f14e508de3b68236925724ac4bc4b778dfe2dd6303864896e72b7c3d64b718f1a10b43284ae3885a2b8a5b7c825102f205c03d4a4f800e293c4104b6d8df21f425b5c75d0eaa18f24e5c4651396221a3f9c7f3000d2da6028827c96cf1bfc3e14b65848609b25b1c5bd0fa12d862c787a896bf0ff42204b5d87fa18a24fdc0a913f52d6e30a820c96b304641b24b5782be0e0a5aac29904192d4e2de87c490d311943858869114a225a426c55b0962180a419c84d113620ca249c0591652054c249802d00e5046e3c8811b06c92d4608a8514969f1d8c35a4b4d8dda18fa5a5c5cd0b9627325a3cb4700f52d2607a8a94968f2044451882e8a371bb4115863e8a2b14543af851a9073229441c4b458f1a10b428d4a7f8fe2215a1e2c3c514fe01ea40bc89b102d)) (q (ReplayFast.packedGroup 6 0x96c1b54d05893e17da227c0d109f1047628c85130372031408e414b889e052a681cb670e8e191a57dc5150a322bec3b381bb02353406212864c99ff2044405806699e71e6c6794cfd8986141267dca43069533e61d982fb07dd2fce35c8bf299ef13442794cf58dfe2d9c3e3879b176533ce3ce89cc99e303d428a4cef8e9a191a676c6170ed133ae07684f90056053a674c5a909ed339e3ce87c099cb105452d4ba3894a2e8a671c0ff0a5a2b5c3a8850699c310943234cdf893e1a0c39a4cdd8d921cc25d7c301175d336e20d80330c7d33661858bae99af089c117800e99ab184432b4cd381ea16f45bd4cd18ece13da667c55909f133361d78ccb838e0faa664c34f06961fe40d18825020d331e3f98cc590be109a18dc3270635286e19a8a1a955708e45554cc3884e3306430886a997f19243238241197d2c4e0968b130be532fe40d8426997b12c422f4cbb89e632e627b8035083d32de01e80d7026532d63a587c299670dbc4d6836306ca097453542b18d820ac2658c4c909962652657c791022a2712656c2a1041932ae19b8ca98672003a07cc0fd01f21fda53ac219060229d2653c32d065e1fca652c40710b22012651c0ff06a132863b784130c76327e3ab876309f13276121826e98fb1df42e287c097b31df42828bd90f81317e17f8adc98b31b4c4cc4c3785d2097a416c6230e9a137a352c37f0176057e1be837f0d4a057c41688708a7b03640e5853c972b161c3d64b578d9a1eaa4e7c11909b2282a4b1c30b1375149e2938ac08d4f1a9c3a946098e6e1cc4252849b139d103e19583bb13490ede1dc83b70ff9077e0ef88fc873f1bac36f846c83bf077c169890311561a0448688a30fca19ec33786810cba1a1448688a31212326429f87990f4a0e7c20782ab0f561eb447f847f0b0e31fc5918c170c12320a3f2c7e5120d182640088130d421a94432888f105231f45ab84290ba224442828608881f19743b98b95081e258a5cac7770cba1822536c7590c69103e3b887730eee25bc4a3895f0c2212c42a7842d0ca229b422a8711081e11b24b0c59d162d24f637c87c091471e643a1c58f0f5918263ec8957127a25842168afe83bf077c47e42b18c1226620efc8ab12060b4c3a183e51932230445187990f5a16642c3858f0f56326436986c303be034c06d82b091470e54472482b8066003a3a1c9030f3230dc64c87ad0f5623fc2c785870b3231fc5918c171026273441486a30d4a1afc3a180d301b6057c41587f28907065c0d285f2832b0ea40ca83ea87070cc445142b190d60ac402082ff18bd0ac61c1848283bf14fc4358b9503be02540208c5d04e204bc158821718b21fd264dc2d7059e09aa64cc799135d20c6110826c83bf14fc43e8b95193220c427181df0ea206640cac19506fd326629f887d10622e5464c803d03be065c0974c9990fa1fc45ca883110ae077c41a8408992f0b3c4344a998c12188a41bc32b153120d654a81970a791ffe3a6864a8fdf1fbc41b438390d61ffc06980db0fea0cc41468383033e0df23ffc8710a7e2e540cb8199032a04bc1c0837f007a0a3419987fe890721c441a880f10d620040ef82f1172a034c06d84830fe92e5629f8133025a14f45ca4c278c161fd2415c33107051d0e29f87430ffa205c4158b5709c61d4c19883330fea057c01e8c2707020f9c0994b578ea2131c5ab4c958b1e2c5a1a3c34704dd2abe43e8c47155e2732649c2f707660fa2648c78f0c32096c3294c8f8d422732646c8e5072a230261bcc3711fd322e19589a499130eac5834c8787761f0a642c84f0629320e36d8465112931661998c589903025409947078e0e1f0a63fc309172f07541f847438a7e310c3a287430eee1de43ba837d09c60ea44088b97171e21cc02384ab088d31f63b983ab0f8531ee0e280fb026131e62a3893898ef21b42d043db87a20f6a5cac03d0a7e21c43f8882710ae102427189d90ea21d0c2638b950212068c63ac19d06fd2e56020803d172a0ee41db89cc98e7011c2234c718b3231be36587a898db14f409984e5007a1022109c60b042531ae30886890c6d30de1858799186e0fc40ea8b230f561eb436586bb18d3161c4e64c6781a2268a169c2d311a928e63c68a38953b00f454e4b9586962e541a64837906e0882632c4270c95318e30a863c8907084414682b9056e120c0334c6183860faa62fc7f518bb09c40fd826e98b7092c13742d385a6243a5fdc3b906991b1e5f38bfb0d8e21f262cc0bb07052bc6578826e85a70b4c4814bad98b22eb20e4c041039204ca62cc6f308d92eb65d6896698af1c544854c558ed62422629c90d0dd22422628c777148d313e61f88e4989b1bd44724c4b83b20fc2624c77911f50b4e16988fc988f0f0c1e088128427084c3124c45834604b2621c04103aa04ca169c2d3115531060e885f897831cdc5e084a51025168e61185a2802f09ac00b826e987f0eac5cc4c3d808e09b261dc60f0c9530e644f870e986f0ea40e18c2e986b11cc23884e4986722743874c3190b61022617c30b07dd30b617c82d505b209ac3108730985721c43f887ff10ae30a619888a30811309e01e802504e1309624d858d0be1308e270847909c5168e3fd88830b4521fe6058811102e21fc44585cf0986276427084790b45308623885f8983f13140ad85891816) (ReplayFast.packedGroup 6 0x24123a0c74f0e820d2a71dc2e10e412fb65f68bd6961f09445874e39921a38de18588d4953f089c37b8a9e9c6b1e4c5184e338dce1bdc2364e31921a2d9c4854e2f8d8a18a2573c04515cd2e1e1dd8b869757034c5d54e2d8f3a17043e08e2b8e4e17c2433c4c109c10aee43382ba9c53106c4464e278b7a0e8c5834e258d6e2922711c67907fa14ec2714e218f8a0b643e04e1f80f622723d7c6d30f5d387636f86369c371b842364e19902e20940844c598cca316270bc6d11c2b164c3d84e13836e0d8c10682e507c13846404886497130dbc1b24b47968e0772587c33b0c32088c587467d8cfa2e225fac23917e91b8e14d86e30e221ad2536c76314d9383e3b78c9f0c69383651e84130ab2327a705c37300b20522557c77f155d37b60208d5c9bb3010c6ec4d338eae34ca52ac79114a932b630d8cac9a5b0c3c6964c2d8cee30b26ecc54315cd338e3be8dd893071e144c14ca38f0a338a612c5351849307e3c28ca28f471e8c60f4b7f86e22dfa677c78119dd1226116848886330db418c4d338ec637b258dc79d1a652a3e58d8a8e94ab154c52a406186da01825cac79717290c8e18f832294bb1dbc52e4df78ec237da55bc663156d015e34b80569b7b1a5c6de4dcb8f16372a55ac79115692afe3088abe995b0cec6564c078f3a301a5f0c61117c12c763758b1c98a314946284abb8f222aea6f2c7911bc935ae3468d6a9ae31ba46b8489b81ca226a704c3e907e20e9c65ec1db0ff909862ad8cbc841308241304bc78c0e198c5e34e078eaa1d745c54e0583560482701c0a300c5380620984f89bff0e941f54dfd911e17426f4c9011bd224126fdc669084a33ba6fac097012a1cca677ccef0a1137063ae87550c6d122634b841700ae122431f4b6984ae1e3c66a49eb87920cd41b1432384522da218cc6910f1e095c21689eb0cae0c8c18c8df493d7095c3488dc113d5330e2e285c119852c6e34b8b1a9b831d943ae82570d2237026fcc6c905ea1cc252ec4130d2e2972073c0e7001d33563458cd4934718143a689a30c7537de3b383590a3937d63b28df280c327d4129831900c200a413f406180fe01844fa4df3935a046c0414df1814a01841414def866a094c1e983629bdb13cc27b8035018a003a6f5c39711c936ae3648daa80a30c8c02882869bd319a437f8d909bcf18641288652976b198c5da4de589b2046428e4de38942076c2fc4de1894217da56ac6630c0e2b526efcd8d1a81377625084489bb70fec20089949bb3171451887490a0906de1b381b706c5375e3c987c09bab03d45904dd38df60a3c3564dd191960e544774dcf8b6e16ac236448b89f213dc245841e9b9b07342cb85f89b97094c1ee83629b931e043a3864a9b8f09fc014828495430cdc5504dc58ec613ea3ffc7ff0a11370e25a845880af015c20b8458823f1b3452440cb8196047a6e0c363050a01744d64d1b84ae194c1b18367036e346a6dfc77b07661c243e14dbd80ae36ee11682868913122425f4db98f262d9a6dbc6c5149136d606c859d09c136ce43984a8926324c418288f49b630eec5e44daf8efe311c4098dad8b921f126d5c6070cbe18926d4c72b0c91369e3bd8b769b4b181c32f86489b47017c14341b180ba0a1a08fc1b1023d3686075855909e9367e19b825b06cd36760a6802702a1366e2ce85269b330cdc00740a584fe02941414d978f262bd255dc339157536561168d93844a003a4ffc30b07d10d864ff83609b2310943be85c50c8e1d1c3e04a638ee6298a32cc78d0d2210b432c4d8f95be1ea26c6c7950d7e1eaa271c4e30e9a188a6c5c5850b8217ca6c4c49f0be10da61b98323063226b4041811106d1361e08689e89b0b04543c8854d1389360e36287b09a87162c6a14d818b0a17042f84cb38f1e32ca6bfc6c911d128361b88a0c9afb03b40074d7b86e204440a841ab82a606ac0a74d79859a17e42f98099034e1ff26bbc8410ff935d616782cb0c9135ce12b878f06e20d8a6b8c6871adf18446b6c76b0c6935ae388861716e135a638886170ca5359e04880930e6d2bfe3438afe9a6f34dc3d54caf885a32ba51ec76f14793596049808f0bed2e0e3ff850490970eb41d788011022212c5c185830b2634b443883131ac71e5436187aa9707204442587ad0f621e543cb8b83139a1b5c1894d6191d21b4c4914b838d962e0a6afc4250a1535760eb81308fef08fc11d87f69ab70d3c32580f5084614626acc74f0c95355e29c858f0be535563a885089aa703440994d5181fe04c26a7c0d301b61fca1a3c3470261353623889cc9a9703ac27a4d498dfe249a6a3c75f09f135162c18d438f2e1eb26a0c7ad0f5611fc69fc58310d534f61f483f1199a0eb469dc1db139934e618481db07e116fe2e385bf139934de3a386228c9f08e43274d3584de31fc1f883e905aa070c5404d338b961df437f87c09a630ecc697c3b5139934ae35d8d2a9a5b0bec5c189cd1a571e543d54d2989aa003a693c7030dfa2732692c02700660a0a691c02b006e0a0a689c49f1a25348624f86691475347e07380ef001d34760e689a69a371f3417583e09a3308e43264d17808a128c6894d1581660412689c669084a111a688c115156a14543b387cf06c9343e41181049a1b197c3bd86ff15952dde32f8b769a171d1c3d44d0987f2188a683c3370f1e))) (q (q (ReplayFast.packedGroup 6 0x13742ae811508623d5419c8337001e0dc40298149037a079c0f0808304a63af41b04925924a2fc63cf8bf09eaf17cc0de8f529eab04543c8837106ce3c340da824f1ea70524029800e9e5317ac1f5420985c60822627c8ff189e241a687c3e907d60c245a34c4f989e2cc428f83410246244448588d5121e19bc7a989050b8a38d41da8f291206156448084250a0a2b9c28584cb1a1e2f5a794c58f1e513d4e487854d192a240a7a8c2d90c9934ee6b18d3b1591313e62788fe9e9f20940824c4f989e241a799cc931e653d360478b46989f313c4884f4b920a3d265e888fc918f10944634f4786060fc27a2cf0b02913d0e38489cc9e530ed42e28b0d18a217cc68a81db10462f5a627c8d5189e3ca237ac6f518c53d06793899c9e3f0bac76c4f1d8b8a314278ccf1f1e3a28244ac8bd112453c5e3e187c70f2617144ae4b3191fe241c78b8b31122223040e98f4111fa3c640e9837104ae1e3c28f81150a9a154c55d8d9f1206240400785911a4a1a3c55e890c9e830dc412b878f0a3e0cd474881b7022a050c7798905121a171479f85591e753cfe68289009c230c8c0074b319e2e0dc412b878f0a3e24447088b309e7b3ce44864e1186e2095c132878f0c82147c09184ff022a15342a98abb1e060d9c6cf89031202003c1d18a8f00223494074805312121974347814907fa24340de849f08920fb40488e10966324142e28bd11e6a23f43a48b311d213cee79b89029e7319cc4844f378b8a31445e880f51d2223f279ac5c504ae1e3c51887c107461be41b187651db13c5e78b88fe9bc307446f04f179e2e241a799cf3107e20fac1848bd69e6306fc0e787fc99970ed46654f2b8b8a33f2660c5c51462338c5a085f10f361e74214847119813c5e78b8f2b12223cbe4878d9711813cb664a88ce9e573c5c48888d51e5323040e98ac305fa23941f583911e4f0eac47e4f2591fa3c8c46048c591962f444624f2387562672790c2fd15853c6e3fe8bd705ee0fba78bcf17189e3c6c1c7891111aa243c4728793162e1eac56485830b2617ac36181c703b638844e64f1b9e36244278fc95d17a224a278ec8ef17a223a278dc8fd1206153478ccbd112093c5e6278f111221313e1cd83931222235462788fc9b3f1e3c6cf4f1597662734789c1c70be53c4664a890e883b35c4374841d006e2afa71dc6570caa185c71d4f0f9c4221a43e04f0d828231d2785c0e31ddd28de19a810d146d31d60f389f8836b136408c80cf036a3792352cc750d493bb630c8eec9c7b38f4488416582ca033a675c1150a9a33ac0074a8f8eb61d9412b8a8f195538462208449085638440244f0988561112783c3f90e7a12542204a5b8ede296a782c37104ae349465583669e070dc412b836094b7106c52d4f0184ae0da277fc25706d20a1277ec41b045e228277dc1f103c6020a508c76b045628424dac54d1465044e0a68153022626d277cc3ad05f60fa277bc1e701053bd639f87429de70c6c4c5471b8e363b62778c5b91a953bbe074800e96db2db43994eed84b6195a775cb2f167528561278a149dd308b4035803883ef01fc0fb4ee796f23b2a772cee50a4214d449d4ee5929214a449c404f809e054a771c05b1dbd3b8602d80829dbf079c0a94edd8616337a692c05306e2095c1b083671b8e34944fd8148951f1a2c5474edb80a636740a789fb006609f264bc6a1192d31e629f8c789db3196c5258652973b1a3c38a86548a9f153c348842d173a195a5d0c0f517413b5e372863c9b8f095c6e38caa889b13dc22684fa9dab1a2c3088a7119561da2768ced112ce19e44a14ed388f21102768c67f0ce624fa749c4dd132e3a4a767cecb0c753b3625485f09d9710642364ec9839a04ca763c6150ed11bde20c86f70c7d28ae19a8a2a9d8b03140784ec3882a13d2760c3350ed1252e3428681128516ce4a585b311913afe0d181309d7b0e8c1f54ebb8c2208ac31d4eb981ea3ade11c8eb587460d8212fc20304bd3ace39f8a7c9d631c543294eaf83b204c2756c76309d218f2755c88f0ba53aa62fc85630ba52686115861113413a762688e9c9d4f18443768a3c95fb0cec57e4ea58d8a1892751cd95150d009e11482810056009c27a4df18d1637c2750c4f3006a13da6f8c6111b2a2a3c6f84e9f814e02b41424e9d8a9625aa74dc6770c493a6634684b108a91b8e30b86e29d2f104c27a4e958be611cc2fb4e9392a6373c4674e91866a0d9a747c3051d1b0e941f44e8b83b22b3a744c1d311013a1e1878b96954b1e4419a8aa49d0b0c3c1f74e8381261cd2740c1db061e0fc2620c4a5188139fe11c80f506c1001e003883d043d39f621285049c2b1b2c70a4e7b8d961ec273cc4030c4539de1fc86289ceb1b2c739c59f0f6139c60e685f29aef35dc1254e6f8e922fa2736c5c5138539ae07a850a9cd304341b34e678e8e1922732c24104dd2ab63c88aac9cc70e944ce4e61900e1ff272fc3a3133d39765ce865a9cb70bf46254e5983b6200272bc58f07fa2c9a72ac2430691394e3698a509ca315344d94e4f81ea1472726c7911365392e059834e9c930c0c4e64e4790fa0bcc722c30310250f8e3dc83e281ef0cbc07b834e970f0cac5c34e438b1e1ec2720c9091c7f19ec46a474585ba098a1a8c12904dd0d261a88745069104e63c7825b1a0e04e41b14e3d8efa) (ReplayFast.packedGroup 6 0x6d410589091b86045457d8367084608e44be420b81921db43aa8c89036a028c49589050b8a10cc3b6875506e22f44105805f08b603d40888c510a0e24743a48def0106253c5f489ef12a1116e3aa875b18ea0542105cbd118aa171410583931249082e1b88661166210941c9891a81470dc405180e31ddd032610580c90f2210cc64481b508b6171429588c11242074c02f85f7092a117434c87ea88b728b406442e580be104c34b845a841703243c88f8683ef03ac57640c999120dc40da80c90416017c17281f70866242c48288c10b8a14ac0e98f4b0bee0cd424a8aab08ba29e634c890c93df1a647c141f799120dc41728115036a082c02f815103ee08e40648afb084625f67ae890a83ef3a440fb836085cb3224105805f019218741b881b51f1e3bbc4be80eb0b723bc41cd8ee30356054c27b8a23082a1034041876709a6003c1298def167611b470989fb05ca0bac10789ef0d6a197435b8e771de125f61b8805f1f1e241448185c51e6e3144127825301ea18be1ae800e841703246448371036a10c457d890b120224144be8661084a171459840c9991206d47c48f8d019210cc48480f380be0dc434b8a1508ba116c20b800f195604340a880ab13f103261b881b5014624241b8805f022a054407981f713f603246de89e9041503ce1b8805f022a05441b283610ece32ac129851714f236f2064c69706e2017c08a8151066a2a944fc89fb015636f4143845f01e618bc06487689f1b32241b881b508622bec48289218b8a242c4be89209f1332240da8f8909122422777c371022a028c5018eee89130dc402f8f8f0d2e28540078f8d01d210cc0d584889f1f0434071814e9f1b3c2c0514f8b8cda10945984f89836a32241b8843115f63e1e1c98f4a9cd704340074b319cd62cc27c2c5910be12aae37f8da51556294a7c1c4b508b93e061858bc295f7045457d4c89920e322447f4289851208327bfc1a30a0d3df607588c09ecf3c444814dc3920624ac6e14f259386230269dc6191215322646a8d3b1e9634ec0da8791022a3c94788890309a2145c2de88fd1912243a792cd3b1e4a23f461f8c109a7734ec0e98f791ecd3dee2a089009a7723041c9890f1996324c5248b170b0611fc69d8f6d871e2392051c791022a2bec051814f1eda10c27bccac91eef0e44472420b866a1e4408a84d11d22003c1058f6498b3181c62c4f7588261a4c22a4f739b2e232a7b8c52b12093dbe1c988c09edb015465540a38f2204540a7814d014627e27b5c5c50a0d38363498e0c9ed326744604f679b2e243a7b2c76d0ed13d8e04c85f69c031dbc7004f618726243a7afc8fd07560faa7aec6070cc2192a7adc76b0c7506d60da89109eb3225c3864f57899602cc2844f5383f6192a786c223145e09f2774cde9121907de0d681f707c13ade129827c9abf1e7c3e141b5836a241a697c3eb07d202541798b468913105c7748489063636f2627c7f3107e091a0dac1b511fd2cc628287490e9a1f1475b864a86bb014c07482e70292078404141b5836a2cc428f8f0d06ba03d408a8c05980a242c4808d5f12090d760da8c4f1662147c1ae855d1a5e28de7a58f5706e203ac1738a29146e3d4c1ea80829ea70dc417389fd1eaa07847a94f579242242a78bcc05124a3c5c3e283ab1236357c48f4f178e921e7c283891e9e1b15644814d498a9a2412697c5c506ba2412490c90111822414212866d03a63644382870919c62c246f08e951a5d0d762a6890285cf01640f38148836b2cc448582e7036a154c7ab89050b8a0d7407a8c5086bb3524627805f0aa60dc47868f171eb205240f081e71eaa0e8c1ae89fb12420a127acc05f06e23c2c12789fd074624841418a1504463c6278bc05f06e228a478b8f0b02923bde0f08ef69e2f28a412789fd07460f540418ae91e2e2c1c37f89709e1b0dc45018f0c9eaf23044878591162d0b9e17380f5036a154c7a2cf1d12090b9e0da85530a3e0b9c6e1cdc31e87074c4604dc3920a17147a142e785ce0eac4c9c39311f90b9e598890b189e06d402f855306e20b9c0a480e301d20e4c490800f1326287a173c2e7189e06d402f855306e2079c0f08f5506ba23144908dc2918b28a404142e7836a154c6278b310a3e0b9c19a8d49120a17144e188c49a930cdc19c8c4f00be0dc46a48eef0291352619a8c4f00be154c1b88b3103ce07847aa8f4512160e8c490c6991a9217144908bef12b53d5650c83609e8b0cd41aa8dc387c20b7c1424d498d321f143e3879f1a910b9e2a9843300be0dc428f836506ce0e8c12782e71e1a241448585c51e8a052406889c3118a0f540418a5313b223341fc86991b853d162e281bd1e873d642f94f0d9e1a3d120dac4dd0aba04543c88b31189e147c7aa81b501a23d5c19a8f271e853d5e26e8b31189e3d541b881b501a2157408a87910a3e0d941d18f4388623d0c7ac84e09e8713043a48b530a3906d65988c4f1eaa13742ae81150f2210c41b8851f036a1d9c19c83370a3a16f47ac8f568f771d1c3dd8648836b313c1b884dd0aba04543c88367049e08e45988431036a3d5428f800f00a605240de89f9010a242c480866d1e863d662c888c09e8717cc2fc85bd0b82172424b851d0982137c21b864b0c9a18347a14f5589ba157408a83711eaa038c0748d990f220d9c127800e9eab)) (q (ReplayFast.packedGroup 6 0x1a041f485e7076a0ecc1d8879318e226bc18583f1162e34ac2c38f4d04de31741258f2f90fa20fa795cf2b121e243446a86ff0f2619ac1858b6707660ed463887310d7631fc6348b169e57243c48688d50dfe1e4c00f85e70cd60c2c5b38dbf135e1cd41da8a2d07e13ca62cc86d10f512a2e3c88a8a89b7003c44284da97eb070c5fa4f1f83362d1a62dcc5d18b53c6e39483e89e330df40fe82489e2f011c1374d0f911e173a615cc9307d6066c68741638d9a23aa08bc11702c6033a0d8c699063606c404144e38f3e130c29287c30f8a05ec37e85cb08061014615833302b20dfa0bdc62309c61d3c3a6817b06fd278e21989e29e2701640a94ef1860a337276fc17909c1278e34c89e28a47130c2918e7c9637109437f866916361cd4398864708ea128c30689cc9daf3e2c33684250f7e33ba736cf8b0cda10943df864c98db08646d54ac58f1e2b1200fc01f120d2fd60ea8812976f2e1c5fa87c2803f1ee41f2801e8b47136408c8516803f007c788453d808e1a1413844a98b462b7a221c443089219b421543938dd21a5439e401f8a7a3b5c48381d907d60fc41d588fd07260e4446088e501b216444f38187060a007c254494f93ce04cc00c84a88a7b3b5c48381d90a7a23045648c108a7b076429c80d90b222f3429e81c91cda270c09684e51756253c2fc84c112023c6c48285bd01ea11c442d8861104628e4636842702122edc4854ed7814622aa766c801176621e47664e9185aa192268dc6f90e7930d63088a8f1a3512a629c84e50bf204cc0498c35087e12a40268e59901221e2723cd631c91340e11c803b050133ee42d840699d3184c31b4b438a8a2d0c4594cb9999a391c69e40a381462442612cccd1ac6392469e4bc381da27723fbc0450fed028e0518906974b1bfc6814b6f844609441404afb860a2f0a519c6131dad028e05188fe89131db42698ce881671a2c7ad40a381463a4405188fb07623da405188fb01662bec51989050726171424488fc95f72bec059854d014623ec48281d31dbd2bee4608afb01652cc665c8cf68167240c0598f109597258448746758cea1b2424f8b8c8167240c05988fe81bf198456540b396620ec4091853707d6037c0e381db03a623041c988fd0f3e0cac53185eb0165037e1d885c501be33ea059c34b01660d324a7c5c91e2524ae18182f316de041a06fc3b10a6e171476f80df130a3cac3e381db084a0b5c612892a903b02642fc40df876217144a78f2b0f8e290c322834a816702cc27087491cb21f0c41282d7102d02ce05981071042209440e881701be0b5c0118ba49ddf08ac6e04b8381ca35f2294c5290ce210945c14ee38b8a14a46c44cd399a61f1230cc61906763d9276fc52b0b8a0ec4531874b0e921e6c3ce834b130a14143e385f705ae191424ecba30e1621a444f849d10013a4647d890f0f260ec458b8f2914c539de20b863e83171bfc0c54b5f8cea2d7a737cd2719e61f0a72ec7c70f8a1e746934c258f8e1f143818c2519e5396626184c7020d370e19e84da99e3090c337864d1352108c6784cc184862dd258accb506951bd63b08b148437086c37a4b1586521d9c58a834c9913005c0254c75885a2d1407a878d06920d3411c874b14861f0c2de86f91cb90596071816482f705ec26f4c378612073c1f74c158d9e349a602c1c71cb12e9659287c29663028c47d4afb87263d246a440318062107a0b2c33d02c92bb61d888fa82cb043c0b24aab8f2631c46934a378cae19441018c36945b025c5a349e9812a3d8a4bec6f9047219524a7cf2b146210a43cd879d1982217c2c6887c9257298c3e3879b17491bd6202862689131e7c531445b87620eac489416589b20592105c48b006e13e2051c0a31221079e5e3896883c3191439a41b58ed61bd20c6c1c71829062e324874717d1028e0518906819339bc28340a391fe032464481b50146082c797818b0f1e0dc422d80f51ee2253c482418b86e224ac482818b01ea253a0c5c2570f1e0dc47818d9f06ce3b6c65440a381923cbc06480a31ee203240518c89036a079c3aa875f031603ac27b84f90afe16ac0c6805300be122c76581e101ea04341af8f17001e089465641e1946e171458b895c831b1d7c3aa80eb09ee0dc40c68152831703240518c8906e206d40c5805900be3d2c60280f51452020c0f083d5029a27f4785418b8192028c48285c5031603d46288902831732241b881b5029e062c0a841e78192028c6448371036a3d9c22d80f50222079c02c805f010637bc78b41e788b6044408680f501d60dc40a981e70106094c6f78f1709123c64786831704fa08a4007445b81d60dc40a7814d05ce014c65589f8814732240da879101463cba0fbc9e91af9032647f81f708b603224a7c5c50a0e1d2479a49258d163654506445b836a322410589050b8a23040e9845b066a24865f888fc88b7095c3c7837106ce06dc1b1810d08b6014c02c800f0106186478f445b86e21e3c12b8363074606dc2958ef3121a3cfc348828505de0fb20fbc1b51912032410581f706e21e3c10582570eae1d6c76c81b706c60bac1c983e083ef095c3c7837108b603ac2dc81f714461d9c76c81b706c60bac04180591dbd116e12b878f06e23cec482420b84ae1e3c1b8811515763c0c5018edb001d0326064876b0eda1d543ad8c8906e2) (ReplayFast.packedGroup 6 0x111a775cf651dbf0cf40074c9794922c5c23f8563192d3b5e2b08eca9dab160c7424ec394922c5c6b1847f18ed3a1636b86c310e112ae4088873095539e637586349cdf1a8472ec60d0c8d355607f8d54976f1dfc5db40e781ce13da669c79f19a628fa6aacd5515ad039e75080e69c6f1b446984e1d8ac61324282497d81fe0e6c4be83489c37184c70e448d8062107c24682c69787104c34b8a051786328265ac0ed1d8530d620d8c3498eb0c2423e4c3581da13d25f6c6ff0cd2191a5c0c6110d0e2afc31a848f16bf00dc00749e38ab60dc402f8aa5158a278a130c69300aa105c130464f87461094590852301ea1efc32783608ff31fe47a74b45884a148c3df8646966b0ecc5f647f789a63b2c27a80ed001e2a7c236478f807e1fda377c6ef1c35013e076804e8917017c029848a82bf11fc0af454f8cda198449f421b8cde181c10d821905fa2b245e38271039e012a254c845113d0e4636886228707257408a88ba85a72cd42a783910f4a05ec09184dd11fa1e7c3b9801f16ce179c48583bd0f861f147428bdf0df212a41698b45038604945fa8801147e353c44788fb0f1e095c4df89090706130c5c04b4587d62cd62a78f2696371e3c12b836a8a9f153c7b78390962b067405d8e188a9f05ec0e584c7072112a60bd87730a7e3a1400f85e707221e94254439b8efe32d456b43918e4a06163b9800682f71dcc39281850722001c00f85e702f623044bb839b07d20bec2a743918e4a0e42508ca2d0e6d263e0cb8c010e960d32498c32b0f3e3c645c345cf8e0608fc58a41a183420674521834c8b37272c2e7417b82f61c940c283e907d606fc2cd88aa90ff21fc472459b8e4a001c18282fb061e007c71b88fb11ca21fc2f38801111e24c448588231212166c3e287c71cba1d1c3948e788b37179c2cd898f0f3a1cac3e1498f8b7a179c400888f1262242c2cd85cb120a2e3c2a88c75120214ec5af459b9002223c73785cf0b36100c5a049318dfe263c5b348238d16208a2a7c54f11d121fe32e86670ce621fa0bdc93102f6007c2f38725030a0fa417d854f11f924c6392800702f63dba2a7ced10f3e1f12271c9051216240408a8b4482f722ac58d83710e4a0e440c283e507d20bbc182817b0cba199c33f8a11126208ac1438c3500be2cd20bdc725003e23f43cf87c30f8a38c437c87290b7a1e3c12b89bf1212138c29d83fd02f5138e48084e30a9e241258dc72516353b461f583e9012a3c7a723c2f31c8d33c63c18cf0986b1e3c61a4ead8f1e3ab272bc76f1cad34963c78d249bf71e3c6fd47a18d7a1e82332c7830cc93aee3c58eea95c71a4457141b5844e06d254fc76f153d31d63bf8c749c270cdc70945298f0214a261ac68b18693ab61b68efe83171dec0c54ba58ef62e9272bc78f1da933ae2688cea9bf71a2c7824dd38a6a395a688c7811bf51e863d08dd299831e4468841df84ca077a3ddc73f0f7519963328cc0883b1dac20e4ea78f1e3c022a7c78d0a9d2b8e2a98ae2822f0ce408b40b38c2202ca291c7810a4533962ac8ce493df01744f74e7f8f022b52657c54b195d27263b789c89c171d6475649a18d0e268268ac68b1d7504e619b8138985f1a1c7534c0d83e2382a54fc615153d168e3c885a29687179c5a14a338ed628ca515c78b1455123e3c78eec8063123c0184b1b830a2c0e71b83e894230dc432e896516063b42498c2ef06e224c458188ea90ff242448588238c2228421c8c1850721162602c827c8723001c1c8897711c906161d588fd030a3dbc00341858762061447d45718d0209ba0c2c3ab000e061447e83a3066a22ac1b88aa5158a24144858aab0cce0ed41d9801f0bce15c41f384c68ae3204443986ff16361396398873508ea129a263c3f1060a3dda0c2c3ab11fa001c71c847d074622ac1da83b307622f5c46a8335003e179c1f88f771046201c34081850a4a131c06e80d502fa34543fa8b411642317421c804a898f14942618b0d1846162469389cd0d7a1cc20c2c8070d02241408a879106d608e4137826b002e084402587f50a7603542638edf102e222c43f8c1d0f8215c4693859b030a13922b8c4c50b1215c2555c30f08fb073c1f8418588fa061243fc749155512a625487c5181a21fa5c0c4c50b9d2ace653834c9557308c6794007800e243a4c7c7c7174a1d2c3ce834d0a06173a003c007121922a676b8e7f1cd90cb63c987c3003e179c19683e9059e2e02196cb170b0e16643c98b070f860fa41f585cd059e391c4c740db91522a9447740078f262aac6178f35023e14fc58387c318e21be437e87031d0a3cdc06980db1c622d2c48280070472095c47d834906960cb456e40078f1a099432c89bf1da2240448483fd0d8a2acc311860b000d3cde6068c0b13993a160ea8e849e6b0eac47e811f1e57258478dcf6d118130be61787930f863c6c3d54c2f95560e8c1d583b107660ed44b088fb162e161c47e879318e234b419a801f0bce30bc1f88b47010a22ac59d8c698f1e242a254c79b0f3a12a243fc7c30f8a1c0c43f44a98e9212a2617c793003e179c37f866707e226bc51687349557243c555890c985730ac3e24aab91aa3cac3c9853f0d0231a461787c30f8a1c0c0ea81c306162fd45558c0b025631746a74c69876a0ecc3c98c71162e34ac63f8c689e572354795801f0616)))) (q (q (q (ReplayFast.packedGroup 6 0x312c740884a92db170c43e42099c6618f200fc01f0412244248bc9a30c95244e62a890e91eb03646cd485388be292c22b420990a608243ea88e7933e241a46bc97712191b865e98bad0dc2259a469c7851aa9214e429890e80bb017422c48a9972a1d1c303860d0f5a3c7c3d5485391521f6410483eb0386214a454c8a9120d214e10483e910a62432461c1a50ba122fe1eb8362915308244cf485384022e546964209803e082448847a786f20d9232bc65712151cfe25285f8861f1be45b14209861e130c104873f120e2f3446087d3121a3a2c608473f8faa0822263c6731de10c3e29f8209098e0e941d387d5120e1c54745830f18251c563e9890c8d471314270430f81b20764561812d061e2c5435146398cee086413542098412243a263c209121e1f5448381d90c72131c47e46a38b22060231cc639121919567b7890e8c730824146c7d3121d082600f8911051a241c4518208887b1c543e84209851a241c351834104110cc60cc8c44851b179c00f87d9121a0a345ca8d2b040221f443a8887087a195469685d1074e26ec1f88c5111fa2304092852713b20cc43d388a8887b068c0d38c50851b1f6448685e70d461e2c1d189050bb21f4437c828d07e22e54695820110fa2fd429f8b95040234ac43e887507e2072c4608341003e01dc16a83a711fa18e421e88d48c7322a431c86670ce619fc429890a8c731d1c39f87310c921adc3d386c50d9a242c593890911ca0fe431c48a98f561b347b64853921224044a08b68851b243429f82cd060a0a3432a83a9109b3c6c47e46a3909a23ec1d683af0d46241a426c8fb075a0ebc32a87d912190f1e33289088413076462582cd0412069c6ab42098b1e14fc00f83c70412214a351c1d90b1e14fc2fc8c4b172a1eb459380990f2a353232acb951a5608044e68d2d172d182e3bb8cfc887b1a0469a804709c90e3e2cc8312803b0af415c801d00cd0cc603b82d90e661cc421e84a6865b272c2e843138dae1ec2146c9af0e9236d2130c6d10f6108265ca87ad0f622c9c3ca847b0ff508062cc8e7a803f1dcc00f83e907d602540e182610411007e793801f121e1dcc10083eb03860fa404a82618f262c5c52487c30b0e16641678c8e840308244b082010413007c487420187660ed458b85870b323c6c6b1820103aa2732100cb170b32161c72383f083130cc41468a44803f1dcc305801e82cb2f7c47e40db8caa242a003c2d31e6e001c3ef890c800f243c4b080db0312001c0a5cf1b1e4d036e00380db1e6e179c45f88d306260eac1c788d6800f258479b85e704023cdc45580db000e235417e85e707460ec41da83b31e4e052c48288fb15923d3419a81150f2224041b5868515b1052e79b85e7000e036c46a83b3076a0ec417e8525162e0fc42c38f4d149228b448086851d0a111c1378c5d108a109412540079e6e1dcc4558007029605920c4c7930ee63cdc2f38c2a82cb1dcc58b857f160e0fac2de81bd1099052e4b08f271e363cdc2f38201075623f4351852512c20ec447d83a311563cdc10d8773000e0984349855b0f26036c19a88c1120a0cb40f58165022a1e44007836b0f56185410186b7066a1e4408a836b041218dc31f8759070e2ad40c4814a8d470ec44558f3701b623ec3b98d630f262c5c2cc85870afe25841d983b50746001c16985e7066a235435182fd15923c044828f4d0cde04543c88af08d471dcc1d983b505a6179c46a88c105fa2b240f58f4d109a16f467e87c11e1e1914337826e81b7243c35180db04ca3cdc2f383138f260b4c4b083128d47243c06d8f370bce08063c9877312c20fa41f5830305e630045a340db8ee6001c10d88ab1e6e0e8c1d583b11152080406d891311d20dc43768a170d46193e0298caa81b73cdc4558773000e0eac1d888a90402086c16980db11ce25841c788c281b70e8c5528f3501b6149429d893a81b70cd41d18371158a18743b98b170b0e166452486b70d46193c06d46a386e21a541158a171b82016459d464f91d623d464186a30c9d22a61d18773122e24a419a8371154a3cd4562895d128a25b429288a884030eac47e83b111563cdc47d83a304ca1dcc003833506e22a9479a8ac504021494482420187660ec458b858714921dcc482890112163a143278e6d108a080412343138ee60c4a10dc21b12052506485842d120920ce19088e48437086c79b860b8fbe3cfa208cab7056a2f1a196cd6b14aa273c21684d71d32123c007841108d90c4e3e183e907d60b3c04a8c01062620cc0ee421b9596086c79b85e7121e1e4c3b982d318560cb210dc903076223ec1d588fd12123cdc79588ab0c163dbc21a833507460b4c48689e311aa39047bb8f33100e31d410d821905fa101402582708c173dbc3b983a3128224041fe860b11aa086c7bb460b866a0e8c1b88aa5158a241448586071689086e63a8f33100e0ec410c82fd0436189c135860b16693cfe169890c9e7715fc58b890e9e6f1dcc3dc83e50146007c4594f35866a278a795c909120635cc1d588fd1e56243a780c87d070a3c3a4a0c335128135ce504890e9283198433d8679128235cc46d465f8cbe3c0278fc5991905328e2e28ca29e3313cc782c40d08d936ce74a8db30bed3c0637f8ef09dff0c1447141578f3e055c2e48a4306fd3bae30c8eea8deb16f437a4eed8086) (ReplayFast.packedGroup 6 0x26fe4df890a951f2a3c4854dc79b8e242a4d0c9a112153bce779890a92df19044b74ed99e06242a509ca131215395e72b890a9a2b3454485448f891e242a571cae312153496692890a9d5b3ab44854dfb9bf6242a751ced912151d163208744827304e44854e319d46242a57ecafd121530be617890a9be337c448543198632242a371c6e3121528e651c890a9ae319047184b0f961e242a52aca551215196632c890a99ab33544854b7196e2242a6b7cd6f1215341e683890a9ad735ac4854d699ad2242a55fcabf121532ce6b8890a941b28344854aff95fe242a5eccbd912153246659890a939f273c4854be197c2242a635cc6b12152efe648890a950f2efc48547178e2e242a470c64111c12996532890a92f325e44854a0b950e242a4c5ca0b1215097612e890a84ab0954485425184a2242a12dc25b121510b6216890a8e331c6448547118e22242a12bc25712151e1e3c3890a8f1b1e34485468f8d1e242a345c68b12151a46348890a8d131a24485468d8d1a242a131c64104c51c7e320871e8cb7196c48546538ca6242a328c65112151c76320871c92cb19044b247238c821c8a30bc61712151846308890a88671904219469b8c821a6a218c64108611a8e4c5890a8d0f1a1c485469d8c821a722c3c5870d453d8e0be813096cb011c5b24f5d94a200943114bdd81f62f72003c01f000d12a6254870e9e3f3c7c1f84b578f322d5a7adc05f022a2cb44fb8efa89e314ac7b544ed89da13c40a94f4f811e111a7a6c4a5061a1cda7a5cb8f1519070624f8d811dc617142ca85f71bc207046938c610e692cd60e98b349403089450041419df605044fb42e58ab20b927a3c05f06e60a1a5e6c59117993cfe6938c610e612cb62a98b2c9e6f0b1401782349b77014c6dd4aa5849e2a9279ac4d10a9a13da799c809113d3cae3498a3c9e4f1e5c2c187a897271b345c94a9d86022a722e7c3c10b9d27463cf89d09e031adc53049bd937a14526fcc57f16312b7e6b18f009033349c6fc47078b2214fc3bc80d9026604b44f38be515be17cc569843f012603ec00c84710812215c40c88110fe2174c1e087069e2f02142534bcd838217ca569c59115a5278e2ce8b0c8b131b4c69b420989a613ac1044195979a26720bcc67b1e2d055e1df815682bf0dc419b824f0b123aea05dc799074a0cac3bc834d06fe06541f587ab0f5a02ec2b4817902bd17be3668d2b0f561ec439b87970bde278a631ce3318c508263b7876304113b563d68ed50f553c7e1f4826b04e2066416a8f4c9e2f1b4c10c8a829e1f1bb41d04da180461022294c5b7081a368201fc6850eee090c212852911ce2c2432685c70e9e183c3068741069e0b64080803e9e1b38cc450460b8a4a182a551c611154507de02f854d06e21e4408a8a0303ee053a77fcd63071e2e544354e778d2e39da028c22d00a13afe3478dc715893ac617c830d102d146626c810f0a3132c62cb8b18807f2b9c4e68813092e1fcc01f84468723132c2648cb11bb60e42083c34f0696068c0834d2d9df239d423e83af1a9911f66958d431cea2734696847c95df1d545774d9397861a5c5388d929d331ddc48242338466080c76c40c98efa032273dc7010482193273cc30d04dd39be1dd8cd2990f1e7c6434d5d8086357272ec6711e2d390618682f9139938de3ca86bf0f5121de42d88769c3f0eac64bc7930ee62c1c3e183e914921ca464b4e058b8a142a45fc78b117d37160cc8f4c9b6b1eac3d6847f1cde320a144c32b06960df411c82889b371cc439b8701145935863d8859310d5355e37d8e5c9a9b350c1f483eb037e34b26a0cdc5114134d63c5836315d22cba674c68f191f1e1c7584c8b8a0e14140818bba8c730c0431c4c618f821f1c1668cf285870b0c1c34c55849e3c32622c1d90a8a17cc0d385f90f621eb4615c4750f2a27325e6c1d90a8a165c62582cd1a861ec43d68d1d0bf211d43ca81a7013227325d6c79318ea350c71b87aa96db38140a7471b84aa1c6a5acc3a51915268e17e8efe91e736346b188f291ef1eb43d887991ac123c608b800e855f1e643d5837d032a0fa416482af131923be101820706c5028e0f98efb0145239e3bb84250cda192a45bc1991d7d070e0e188fa8a1b120415e41c38a1a070c3bc88ef0a6603fc3dc88b71822179c3ec88f71d0e3be4695881711162eb43d587ad0d962f344e641c38a1a1de43dc88e70bce1f640e1450d8a1a2392425c4790c4514365cb88f1109510f63c4850d087a10c24abce1f0e1923c63ec85490bb21e2447881bd121a1b343d8857f0c0612544bb83a307ce2db2478cacf121922de47388b711e2268c4cf48b7824622dc47388ef11e203fc0ec8c2a91cf1de409188b718222e744738b5912ad30461d78c6092af255c07f8c1091cf07547a3484b91ce212c0ec890690970fc4181884b120d070e62281c303aa241407f8533173a3042622cb9d07e20fac1828303075e256c07f8533182130ae09883f107d602441d683af1319304640b880111162eb43d687ab1d0a2f3626485630a0d2eb63a487970ba2141a5cec3ad05e60fa25cbc01f12052d660ec83f10606212c4cf4b4789a611b25a2c6e719d12cd62cb8abc962b0ce45ac4af18d3208ac2098b4c95b33b2c73c4acb84ae2e72552c22504fd291643587971a81278e2398c769347)) (q (ReplayFast.packedGroup 6 0x117a7fbc0a301053fd634782571ad13fce16b89569eb321f47ac4ff1821a038c173811701053ae637f8cef174a3ae43264fef84d608e432949259bf604344924ce18cda33827f6c5ef07d13fae1d389cc9fd3164c2c18c24938316f42ec854113813f9e29785c51e313c1610e84010c4d29d6211865a90bb29d418082190ce61b246b387370e6209c464d82b10c52127c24d80190e1e101c42e889c93330c0410c86730d92359c2e7873704e22664314849f0936129400c8747080e21646d748778c0e1dd404286730d9229443118737041e087443b8437086a2ed434d82390149359e33986c904320c0413886290e6e359c00c843f10ed3a362ec85128aeb1e34216857498bf1dcc583486d90da1692544c4b108b90bc612180470ce239745c8821705e2317a25dc07f09750abe74683eb012a0aba3e6c7cd0e7926fe63489be8dbf36345d645158c221c4470d8a5f0dbe1ad4371800d040a2d7a12ec55b022a2a24216851504ba3c127f2ca5f08d93f7608a836f03ea05447b5805b135a2ab2767c76f1c363b3a75fc4d30b4e25aa6b5c4131d3a297c7ee468d89a21e342168ebf0d1a35aa7f1c86311153e2e3c684d11f153f8653f8406994b32940264fdf960e0fa41f5856303360c244e645ef87e2066436687310bde0b6423e4fdd8b5a169c2364013802611dc0344fdb8d9a29827ecc6f90ca13f5e0038902801b002400682309fab2da412b8abb085d26fe12b89be9fa716f46f288fa9fa319fc46d47f9935a2e220cec19d0ff103c60ba80f0868b1d3c1a2864a9f9f12cc22b45778aee1da22bdc57b0ed13f3638082f50e693f2e29b858f16e53f262a88b509e0b154c2ed80831dc212cc22e4d6b896215542ea842d1ad63c1422a4fbf83ea0532598c4d116613e86344861114793e2e2168ebe8e0f07343834e6d8ef639b267dc6c519f5334e3bf8cd292630eec4984f198ef63e2a68cc77b1a31322e3c28c8a9cfb1e641bf41c384ca070a4c7c199131d2d963c08d788ce319c45b245cf8efe173a56cc46715b106863bf81a0827b0dcc09e46a386e61a8a5e1c559178539ee2aa8f189c0b1e0473e4d5d8cd639ea3bec77d1c09150e2a18d5c97db1dec5f64f5b8d323efa789c3731e2532d62a98fa0990f1dfc64349d18efe2742483c36f1eb5028e03f80a28a371a5428d47e78ab232d22d9c5af0b65179e2f387e68fd3179c3f4455d8bce15722ddc5e70b75157e2f3855e8fd7179c3f547ed8bce1fb225dc5e7097512fe2f384be8973179c25c45e38bce178a2f0c5e70bc1180e301890683e707cc48341e583ca241a2eac5d5120d169e2d3890683eb07d448345498a92241a2a8c551120d156e2ad89068bff17fc48344af895e241a25bc4b7120d18063008906896712cc48344b18962241a2fdc5fb120d176e2ed89068bfb17f448345dd8bba241a2ebc5d7120d17662ec8906895b12b448345ad8b5a241a3ecc7d9120d16c62d8890683d707ac48341ed83da241a2abc557120d16be2d789068fbf1f7c48347d58faa241a3eec7dd120d07be0f789068aab15544834fc78dca28f27e2c76b0de62f827e1c78d085a195a7e0c76f04562a8a639c68518e53efe1928b009f7b1a4c7da8a3c98e7151c6394d798a5e39f269fcd790b2634fa6b0cd8d1ac13eee24b85930bf136b61988dac9f731efc2f94fb7962e160c2c98ccb1c8d0a261dd8288976f0eec5db4fb5882615644ee4d478eaa351a674c4230cad04f677d8253027a27da351cce90d453ece3c6842d02393ec61b8810d1455368e34c8da2952f2a5c1634e69867239a24f5cc6913d53ebe369859d1b1d323e69d8251191d21de238840710ee129a7d6c6f90cb533ee33987ab0e8e188c31287b11cea224c012859d19f52a4e34b8a929e2707c478942dd85ba097a7d5c79306560eec4b08a3f14922e541c786a49f531a4402f8eac95970dc45658ef300be10ba6e4c669084a37227d3c76f0d2a1b7c3098b791c3618d426a822516bd3e9616c870c9787104c3b78bc305ca08941168433001e134407284f8994318540074b0186e62c024e4c76f082632844e484fa9f4718443b44fa1885a14627cfc6e9157d355618283ec873703fc3bc83b11aaa0e6c1a484230df208e43228f9d8d1e036a4c5c54b13153c663b689971e313e6e3728a5c9b2701640a840a78ab2364a04ec373049e2a841b483cd135a287c77d809d014e2ca27cccefb02a13e5e69d8c69066e1da27cac1f7086236127c9c3a91f2306fc1f54ce999d201644d64f8f86e60fd61fa89f31d6b04441b04d198dfe199c2128d191d693e361b88ac49f1303fc51f4b3396660d8a7c3cc6906d53e0e268878d0ed13db62cb87b09ed732ac08a836f1b3930ee2138c3a9ecb094406d4f038b9230042f94ebf8a96144a25ac3010e61017634c84b500b93ad6212866d0dfe344407a8eb51749242e3478c6904ae195a38dc71b121508ce119890a95472a8c4854ce99d7e242a647cce912152f3e647890a8c8319045e74acb9596242a775ceeb12152ede5db890a94df29bc485497d92fa242a58dcb1b12152e065c0890a9bcf379c4854ac5958a242a5b4cb691215208e411890a816702cc4854b6f96de242a30cc619121538ee71d890a924b24944854a37946e242a20ec41d121532be657890a9b3f367c4854ced99da242a753cea71215) (ReplayFast.packedGroup 6 0x23aa0e8ce7f1fce25a20b6cf7312bd051e09d813d06e20fcc556802f028e05b42ae87e50fc609d20b6c37107e627f45c1855707e60dc41b08239027a0d943af875507b627f44fb8aad07ee00bc0a0851f0292303401d8053001e05b43db87e109f625941fc81d1128624fc6d3894683a31124222849f200105b6041889b06e23fc41d0816d09f6107c2468469055105b61b88ff1010605b457c8469152d051e1f9813d06e20d943af875513fa27dc09d8aad07ee00bc3da82750fca1ce42ae828700a601640a38083146a107c27d800f02db0dc47f880cf02da16ea09dc3f307ee04f40178371027609fc55282871b76094c02c8143028e020c59d875f1c0e37043da800f11e209d444d8f0e827704f41b883f3155a0504017869506b204ec1b2836104ea2dac13b87e3029213bc2ae413b86b21a5409e837107e62ab41fb81410a3e00bc0868111028604ec13e8a010472094c1af84af127225442ae89490fba37240e88954895f155c3b784af09da18f42b987b70c26179c38f87d08ae715cc2f044af9a82003a1c1c0f50eea0e0c4a2842511ce1d3428443598d2a04f41b883f3155a0fdc01786b70f6a18c431582750222050c13e823904a60d7c32083590aae179c3b487d109a617821acc953127225444a48dc90f5509d6556851f07b60d842f382390aae25544a9893912a225243c981d19cda2d9a09ec02f06e21d943ad876106720cd419b864f04ea09f4143813d0472094c1ac835502a2052447481d10d2e1a5431e86b70c821ed4257891b0f561e646be891c895f1ed435b851f095e15443ee80d1097229243008f0b11a112e625c89708c0316745b944b992ea251468c895c895f1ed4068851f0bce1f442de8fcb12e22514785849f1f0a233a0e8c02f0d460cd419b860101a207447e584af0fc2243a257c02f097224420e8c02f066a0cdc300896f0672074448d87e10d3624442ac8951095e253248dcd7d12a51a8e3f2855b0d350746785800f01da07444aa4601805e1f6c3ee87d70d3615641b4891d1e16232457b895286d303447e5890e84eb193c19b87610eb61d941b889f306d2078c08882751af6052430088e90c761a8a474c03519551a8e7858b8301a2147c18e890911ca240c4608faf0fae243a300c9f303c6193c1b8811102921d841b482750eb61d9465580350c7624443b0836904720c9401784b9921a369c48444af96ee00be1b882571d4e00bc13e805300b208ce6558c90805f3a9c1b8802f00b209ec6e38c90805f2494107825718d20dc448d8f8d15160e8c1e8802f044634ec11986f91c7a3ab432e89251ffa3b94484891103831f0c548879f1afd00be12b837112362a2c7c683d11c7a31a41b3810d074607040f8807f1d5a1974492820f1d4e1a8c7fe8fa916be003c019802f045222940a98495095e1be439084690972155c486872f0c0225a46af89228c0338f430086c90f861e7c4744601928e25545d488f8895f07c41b881531d4e1a8c12b8c691f523a8c25784b90c01352e752890e895f1d8c3ab8487095e13ec2ae491b838207c41b88339066e246c08a8d4a92370cdc19c81c103e20dc448d83571a9720ac0a4491b86720cdc5af81c103e2249475386a31f520dc476c8f371652246c4158152923704ec300855d0972121c44641c19d5a19744928ea70d463ff46348fa906e232444d687650eb61d9c19c83371db22d7c088811501061c6c0e08ee516be083c4158153001e08a47a285e7074224246a588eb12362d5c4a24d4ba006352c7178974a00736dc4874f458fc61edc446855c9dcb3a9c351890c8383045407a8ead0cba3a9c3518fa903ea07a409a814109f2243471e89111dca3d14464893903822522746c54909a21e2474649c98d2e2722800c42512b535063b7822d08363502172c1f303ca020a0fbc05f03ee0b9421989249ecb0aac1ce4ca39a7609447e14c8b970613e25c8c5570b5e26c2549c3b1192d190e27b8a230eaa196a03ac643121e01d41d888ff077623f4521cd9711c70e2c46048918c221a2c5388f65001d21a62ac896a8f1f0e3447e470b845a2a4a18ac70b0be509a67bb88fc842f09a418a821717221fca3a8c5a50be51b76345868711c50d0e3a883430a0d0ffe2e2874d07fe1412321c075077612761d8828b851623f21ffc7470c8631f2145c38d11fd092648188ab11aa2404172890883fb017c2ac815283a3365c4644089851e0a2c4e64075994617142958779130628c43e38a43020604043a4879d0f361be41a5850504720b5c211864501b6127432e85f100ea204403d8c8b19e6200c421847908921e3c0248003049101d62e287790a5628c43ce87c70f36260c0818a4306960b5c3a485050c8a12742f885f704721be421180db0cba040471a80751ffe35940e88089089211e443487fb0fe221ac39b8883112216941fe83ff0dba1fd40fd81fd056d0236044808d0bed1c2e04b85f080eb01d42e2852b14621f1c7ff87490f3a1e6c282849d085217c442f886110fa226423f87370e153ffe2e289e8993b0c2464e4d4b87f20ff44aa85570b62352a7fec36d04ae27aa61dc0ff01f61ff456e8861187539e60208e789ff7017c4a34ff98d2e281259cc791135a2ce46f94ab78da61ec22bcc4250c0e0ff42918b211cfe191c55b87c90882069416b85790e4e255a22fc6990962))) (q (q (ReplayFast.packedGroup 6 0x4ec08684ed13ee020c004814113e60a141af84dd005a157434b8453046a0b1459446a380d60d7c26e8f5b0aba1f92318c06b06e213b44f9828506be1374016802f044a18c47ad855d0d4518c6016822500d60dc427689f3050a0d7c017869b0ab618ac1d183d10792058c4888bcb14a6249a315c361154203d43c589050bff3c7448845e7896e1a6a09dc00f0a3e01ac1af802f0eea00b41078371045a00cc1148905121209dc47280f502222cac4f98901050a1a646d5890c80d70d7c26e802d041e00bc129824f00d60434088811516be020c21985e70276003c1168229121a24246d588e48bcf00b4129806b049e043441583a082771f9402e855c80d70fcc13b837102760f6c035413b805a00cc1278ca880d7094c77d837102a2147c11c835f005e2ab4482806b01e61f943f1813b120101ae4888c9500d612be48783f58fc224321b4cf2d11a10d7e1b4890307ea00b401783711f2a12bc1af803304ee03d408889f3050a08e4482806d12010fd6016837104060fd450f44ed879e3ad21afc35f001d12be0178f9508660d7c4fa8efb06e2156452c8d7b001e27cc50f4369805e00b41b8865d095e241c34c869708660da448185591b0e13b422b84950bfe18c4007802d041e00bc11185e707460f24315864f121a1b2447c81c18eea1bfc0e0464f92d2259c5e489228c5729444b48a3b12cd179e1b88aa10bce1edc57745ff805e241c219855908ae0dc46c384b3135a17fc577862a84ff0dc413f463186e20f443c5862b9542003a276c69707f213b22f0c79f18f913b6017802d041e2882243c5e50c050da621980370066240c2ac87e706d23c4c22b8487097d12be481835f095e13b4007802f005a089434d85bb8fb62442276c4af005e10c46c28901120a0d7c276800f005a00bc11284ef8fca1a6a276c02f06e23f9a257c02f08623614480802d06e208b4019869b0fb60da44828fe712210e0e3ff8ff319dd0da60fa855702a50d7e08680e504ed0d665e5855684ff27dc7cc427786e227dc77d814883a300b41b8827300b226b41b04147921a1a54484413d884a1e043ff8e0511ce19340d287470e020dfc400815b1bf903ce02f855b02a101ae33389110b8a062a016c02f027a01ac1ac82531df6074421983a1049e00b4079814712bd07461b881151b262ce20a3c0d106e20f6c3ee87d7198204344ae800f1f9603b44a440f3805a01ac1ac82530742034477d824f027a09dc13f810d01e6003c4a380ed0fba1f5c49c8fcb128903ce035835904a60e8409e8efb005a09dc13f813706e204444f982870cba020c1af810d005e13fc219824f047203cc6d181470fba1f5c5c1800f01d20da40e8414789fe10cc0a3800e84ff0dc41ed8ffb02a109de016802f0eea01ac1ac825307423bec1278239027a0dc421a866d0a5e01b407a83db02a2367402c8277001e26b459d80e512aa381c2bc896880db14bc212866d0eea1ffa016c02f0eea01ac1ac8253074208e41b8802d04fe03d4088813713e60a1c32e806d084a14bc3ff406d86b2094c13f806b07420434127800f01da01ac1ac8253074209fc09b8371022227cc143865d1df6020c1af810d005e00b427f84330f72093c11c806d1272003c0798da3028f00d40a3406d821a03d43ba80d1024614943ff8a471e3a2c342de87e30afe180c259800f070603a4036427f80d60d641298efb06e2054402f890106b2094c77d837100d6054402c89ad00be00b43dc802f0742093c09e852f04fe3f9c3f2813b1a322e0c4a8402d8f7200b4035835904a60e8477d824f047204f4017837107ee05446bd810d022a0d7c4f98083086624ec0078f4713de03cc01a865d028f115c0a384b287ef0dc402f8059167224ea016c06b06b2094c77d813d06e200b40a8805916722412016c02f0cda10d43ba806b06b2094c1d080d11df6093c11c8371024604340888115026e27cc041800f1e160a1c0768035005a232c4a488a50a761cec34d895b0c021bfc1c186490f661ed4302863c87433bec1b88f1314d605321acc13d06e22a2c482802f027a0dc45458f8f04fa017c02c8ebb135a2cec1b081370eaa01ac01d835912221d7c48087930f4a00bc1b8852f1fce1eb43f2857f0276346427b895086b30f941ac895f128e25d429787e31a2624da1acc0f5120a0aa615489450fc21f8c4a1852b0b8a0322154c52f04fe3f9c3f284b884ff3f9c3f1427593c601b44688ba51199058e4ad895f1792247a036c9e3118d01ae0178141027a0dc41fb83f3155a01b402f85590ab63d1c2298da30d2e09f432e8239049e051c75d83db0fae2ca4086816300d6003a0b1c16303a325444a688c912a605b63628f6c82c723042c8890d1212360c487414787ca179c30f814712b6369c4ac41478b8a062c486406d827a0dc41f98aad005e1dd428f806d09ba15743ee87e50fc604ec4a18947128a24ec33387930f5a3ae42ce88c714920e540b1413b86e22ab40178775097204ec5248b170b3a051c4ad86cd1ba1051e017877506e2109468c8b21119a03d44fb836513fa0d743af8ff1001d04ee5ca895f12e6148c21282011a5621f45908887118501b609e837107e62ab41fb802f0282147c091813b028e0434088814304fa0a1c11c8253049e1a8c34d80830fb61f8439d8b29001e01ac036838302da074449f89471412) (ReplayFast.packedGroup 6 0x53c2ae870b121219845ba40dd86e204ec27f80dc813f04ec06a8ed90f020dc44fe809f001e0ce407283650f16244405180cf1e91028e02c80a30291027e0e9813b01aa3b643c0837106c208e402980ed0292053c28f8559120219b408b81591eaa027c01c8ad5121100e620d822d007105663c5866d027610943c081af0fa21be43264117827625fc76c878106e2244405185c51b223d5474a8de10e121c140c989cc820b0dc4460816b06ba347c041800f09aa045a06ec14d0292017c2ae40d5835a095c127813b06e206cc597816b020a240c26185210b22056426f85910a42074c61081d30b22148426184e112fe037406a8ae082b30dc40d6824f03662cbc0b58105120616440e98257047204ec481852109862cbc02c878109fe10cc1d188e712020fb426f85f907f2125402e8459121a19746d4410586e206b412781b3165e05ac02c8a2b11fa095c11c83a30276048c1a08105001e0044076814f0ab2240403681bb02b2067430788e68377239c0dbc74f0e8e0dfa082c371035a093c0d98b2f02d6074c02c8085145623f409d825706aa08e41d18123068202c407289db1b0e053c0aa89010a3e01b40db85c7020a209440b83ed05920dec3a58380836f361c48081b7134e0a320dbcd05121906ce09d81ad04ae1e041aa8253005208d40d9813b035a095c3c0824f04a60dc400781bb00a603b41ea8ff7029106b609d81ad07a60f740db41ad835a00a41b881c1001e0ce473487710f1608d40d9c0e513b606cc04183e101462dfa0e0c13b06e2280c6cf87710f1608d448881bb07aa020c02c80a302a215647f38900837704ec0dbcf49122106b61b8813b035a1e2c5158b2f06ce1d6c3b3800b02d6074c19188e51db60e8c27f81b70aba2ba46aa890c836f002c0b581d3064623940298009074603b40a489fb04fa08b45af84fb1aaa15fc48688f7051906b61b88edb00a60e8c09d84ff1c7a08d448880ed029206b4051808307a60d6447e413b8246241408a81b70376154c2a6813b086237ec10d8911120a04543c881bb0aa604ec218825706e2280c55d800f1a4a1a3c0db81c103a2147c2a6890d1202240c1ee835d1182074c2c88abc846b240c0038910827709cc482813b037615344818235118109ce48281150f220dc4501800f120a04540e881b706e209d41ae8f4304e509d64828053037615340e081b706e2048c12983dd05be09f4116821b122109ce0db8ebd038108d648281bb0aa624040e88591036e24140dd854d000e04543c882350a3a27044884235920a1d9c26c879106e20454501800f1516094c1ae81d103820e8c7b481b6837706ec0e081bd07460fac0db41bb8382241408a837102a2367402f805919562a2c12982570376020a0e8c1c1120a1e4408a83710aa207446558a8b04a6095c0f389f9010603cc0ddc1bb08622d420f3c05903e605420e8c9050aa207043c8811506e2367476d81f306aa27e20e0c9050f2204541b88aad0ece07042a88cab0a2e36742ed81f31ea9070648281151db20dc41b0825304722ab43b38791162a06dc50181d10c0e1dd4330864b08462ad46fb851f0b7a070448281151db23e5448141d183ce24042a081d083cf24141b88aad0eb61d94655870b121107460db8905022a3b647ca837106c2094c5568791162a280c2188df70b7a240c0e0c62f1e4906de01488fe82d7230478582e682c7124423640ad8646315400740579b7a02b402b4143849e0cdc1b88def053a1d743aa875f041a0894245413b86720dc454584d904a63fc2067c339145204ec04180cf07aa1d7c1b2413b82d6231204ec3171d6d01ae42a84e702a500be3368900805b0dc419b824f044a2d6c55282db06360c8408881b706c21d541ea8e1b054900a6017802d00d6017c01482250a9e0dc4017806b00be074407a8115026e00b413c8059135a00a41038223044a09cc27680831b9609ec04e875f02861d54105813b040a0bb437c820f02c60fdc5e3895882c714946778141884a240209dc949129a25544768a09055100a6016806b03a20434014800e80d700b41b8806b027604543c88abb04ee280c415413b805a04ec13f810d038220ac0e0813b04fe04340168141045a003a0a0c13b06e20d7c0a0827f01ea01ac017802d041e079c7ad87db02c5079e09d8f1306e2054c0f481bd074200b413f810d03822d7c1af81410a6e00bc219806b09da27cc142869b08ae125425f8469001e08a40f387d70bf216442c788ce83cf0f3429b871d05da0a9c2fc838d0b220da20e0c141027600bc219806b06e213b44f9828506be1374016800b040a081c11281e70d3207041d08f13079a372c176871d08d2108425f8456838301ac1b884ed13e60a140f38699005a0894111835f028204ec13f810d01ea197426e802f041e2cdc315838b07460f44327891103823c744ad41e780d60dc427689f3050a00b4112802f0d361f6c1af8141027609fc07a820f02c724140b18fe703cd058e78e8946828301ac1b884ed13e60a14016802f02820894277814100d60dc427689f3050a1a6401682250cba00bc10787e31212181c6a5890c828300b409d837103ea054c0198e6b04fd04ee035837109da27cc142865d06be00bc28f863102760ce4086827706c20f6c06880e307460f2435181410ab61f8c25c827502c5050603583710c62)) (q (ReplayFast.packedGroup 6 0xc6c4fd8a570072015c2d785fb121e0354504891080af1f9c34d864280731d9c3af8b3a805b01741b8802d00a608b402b89030aae03b452d8c3502a600e42698e0b0b5a16c40f9846d0dce01c202bc057027614940824057813e04ec0168053124a1e0402e837100ae197434b8901084a14bc05189030142130c169819303ca052406885231aae01aa051c55701da053a050c09f00ae1a5c480813b0a5e00b40298925084a19743c0805d06e2240c26182d301ba24442918d57034a01ac068814903e62cbc7aa406b9846302c1964057813e04ec0168053124a1e0427f8433045a002430e805d06e2045c141823904a60284517808311ca07cc0f3805700d6052428f85571202244406889030cd2109451588fd16ae244c48b40a1805a014c11683710506094c04f8725124a017403e81e5029203b401a89030c7e0b4c32089110bba035204fc02d0012187402e8371121a051c056811103ca36742ab802f8fb208d2016c61d005a0434088802f121a051c056402f805e04ec27f8371024605ec48181f7085e24040428b68805b00bc30e813b09fe0dc409182651bf610cc016817b049202162978d18805b00bc035861d00ba0dc44868147005a003c19c8fd70aae1dbc07284d513b6053427b80cf03d607942d3817080db017c2ad8a8880d701741b881e70aae3f5a017c05d02760dc4488878b00d608e41278257001e0ce40868fb1141e3aec1b288fd010a01640f981e702d60e8c079851f0aae05d4480802f1206130c04f890d096e0c6c50b806d00e602ba04fc4250eee356409e406d8c3a24340a3831b0dd61f32035c05d06e224443c5813b1cd2003c19b8a03044a18540ce8dcb1d7622fc5ad869700b207cc05182a50d662404234852f020a240c2ab8b7902b2228202ec13b09fe0dc404f80f5021a044402e80ab03ee1dbc217890116d201b411c81ad0d2a3ba4488878b0142003c19b82250c2a372c75d88bf02be2d6c02c80a301520a943598469150a01ac31e415990aa054a050c13b09fe0dc402980ed083608b401c827d0142020c75d82e102b222320d6c13b09fe10bc5b48371015a3ba4488819d001e014c53d419d86e20cdc11280a51d75045e1b88dbb154a003a056c371063600b46dd800e815704ec295809f022203d41b880ab1222045c0418059033a02b463482571de60a1471d84230ef9067609d80ab122217142958777013e03d41b8850717a21d2447e8c7d0f8a0cd41d1819c822f04ec05589110b8a24242958777013e044408680f506e2045c2838bd10e9223f463e833507a606767c68fe70dfe29e44804117827613fc1b8811700be014c2178901001e3f9c247411784a604ec27f837114820a0c142820f063628bc16f890d11ca36ac6348ea30eca3e32055c05d013e0444086813b09fe0dc43c580ab022e020c5978ebb04a62a843ad8767001e014c0768d23148213ec0acc57301a9045e055878b121204ec04f811109fe0164056825715962834051890d041e239433986c90c4a3bc430286f90ca502b602c89090276017404f810d09fe0dc421980ad120239fc11c80a3050a23941938675121902b602c83710ab2296422e800f049e3a7a055c78b121204ec02e809f0222043427f8371149602b402f85590d321a444868117015607f402780eb001e23045508c5503a60e8c6aa88e4822f1e2c1b88b2f1d762a843ad876719ca003a055c55900be02a4055845707f210544f0800f041e057a056c13b0a561ddc32e87b91212027c08880f509fe0dc448080ad121a2b2c18d8e7f084a08e4677850b0df216f42e380d5010a01641c1827d0d42083c52840d58f162cbc3e840ad920204ec3c58909013e044427f87250cea1a6c47282570146020c75d87650e35028e088810d06e20164056405d8276240c290809f021a0dc409181050436028c02e835b022e0564708405d8146048c04f890302761484082821b122224243bb80f501aa04341b88aa1001e01744868673148e16f43e886f91de2239419182391b4a095a02ec0a300fe048c04f890302761484082821b122224243bb811109fe0dc456584330cc215e4480805d006e06c208bc8e51222027c09d8521020a24243bb811101ea13fc1b883a306ae045c4868d3515962404331857882b3028c02c8123013e240c09d8521020a086c48889090eee03d406a811106e20cdc5508c550746239408b890d1a6a323c5958900822f1ddc29086730d920c146aa85ed148d028e091809f120604ec29081050436244407a80d5022204341b88083165e094c55080a3001d0416088810d01ea04ec27f837101ba017c34b8925142a10cc007822d00ae286414140dd8eee13fc217890116562da206ac9030f1617fa051c13b0eee014c48185210986027c07a84ff06e2048c10d890912221e2c6e58def0eca0ca447e871b0cc2181c3a98a470f3216f448787d10fa61be4170890d1de209f411488e4813f0dc406a89fd06c2094c04f88c1020a3bdc78580dc813f04ec06a8ed90f0213fc1b88361047227f404f89030a42045c02c815901ba028c0a780a90f160d9419c800f120615746de89090cc2181c32486f90fa216f44e14117822e0566068809f1206164409d8b0d1205045e1b880d51eaa027c09d8ed90f020d8411c89fd09fe03740d782350f163aec3b2875b06721f4400786f900a6) (ReplayFast.packedGroup 6 0xc0c38685a51e290d6e155861d0da6282479388f31eb10af617683fb0c0e19e43ba8541084a39fc3238b0905ae0af462c86d3184a29446b082151082039a15ec7750cf2150473f8607084a191c16b8b0905da0fec1fe867506b60ac415e435b90fa1fec43888971106301438685a51f72338a15ec7750cf2150473f8607084a191c16b8b0905da10041fd83fd057a0c0c1ac81fb14a21b043fd88710b7e220c602875086b31dd42a084250c8e0b5c5848355130a32e440987f3194e132c0f943558eea109432382d701ce313c42184cb00f614240d28d78857b1dd433c85411cfe181c212864705ae2c24176840107f60ff433a831f0d821aac52882bd042a0d5462784cb03e60d5e05e850886ab26141f881db19fd0c7e43e87fb10e2225c4418c050e1a16941f68de31a610bb630386790eea15043138623043a085415a86d30d821b5417681d303b20c7c43e87f3099a0c9c1918343884a2c22193c58109bd0c8e45588c11206243c4da8904863f076c0e3877510260c6e1f4831785b23a42187c2d5048d0bb633c82e78c0e189c31182b507e10b7e3038bb50c8e0b5c5d9870d12ae25b444b42db8a9239ba164c14d1c06053a162c99910b90aa61838a4c854f089406742a58dfe178214ec90913362352144c6ff084e2194430828914761cc404c849b10020f0c67a42898d7a1b3c6618ce710d50a1618089f0850723ec13fc075120909f61078bae84cf13ec13384f484f7095413e42798f22041213bc79f051109d63cf8bb684e7128c39b426789a2157a0d6c6810dfe06b2129c6670dfe1de45b3874b174a0d345d087c6835b090c0d641c584aa2c020d9c1c5078606ca124c6a5147d09160e688808243135426881208453307c1a1834e84471d341c8421b8d8a19cc69b41fd837e27320fcc4d10a9213da0fbc5551d7d07ce35486a683cf261c12283ad0e8107960ed873e838332242b841bb8e0a27320d9c0fb034217240d441b1880e008c00c8132835f007c10d41ad831616f4678419d8bd627343828dd6832738dc3d486d110e105ee30a833b0ed105ce3ad8cd082e31adc319862d1fb21cba0b5c6231532181c387415f98ae1f420acca7f081105463ca879710d5008600a802104d905261978e4a828716f4301410390420c341338813020e040c1a7413d8ef219bc4db413990f6204a09bc6851879045e7708b2c805b130c2ad807f00b600b4633815280db095c348806c820b0cdc76340f38a9233da073c6470c960b5c12340dd8e1209041d98dbf0f761f1a06ac6911945033e30a8ff8815b16e407340ab8ed63e8a054c535093e337c18785f0814716a453340a1898614842e28bd8813f155c7df409d823201ce2a489c480e33a8476284f680db0db41e789ad13e62c2a035c6170d6901762bd857c80a71a640364039885e196a016c0831dc207cc7e7815108463752005c02d0246002c10d89111206242402e87d90faa243448786730d8a00e40298ebb066a015e4c888fc80a71b1409d84ff06e2016418f80531c5e188c107860704ae09f2029c05907f20ff4480855b0966214a01cc02d0016048c10d891100ba24243ec890d0ce6240c3ea890f0d8a2394479830516ae1eac5ca838f0e6e23f43a3887d066a188c43a8ebb07fa3c5a005c02d1212017409d84ff06e2155c00580ed01ca03ac007803900a6044409a8c5511ca015c03586070cc201c40398aa10f162444504890f0b5e2bbc3ef83f9121a1b243114073813a24243308607086623942ab8073064e243434d86c91a12115a039c0af092601cc30184670f9e179204ec4b30bcd01c6016806b00ae00e41b8800b01da0394007805302223154472824f09ba242402e828505de0c9c43b890c80d700e41b8800b01da0394007805302223154472824f005a242409d84ff18d23bcc69d8ea3121a1be4263405780a6044400580ed01ca003c127813b09fe020c02b8c691a7604e41758ea280af00e41b8800b01da039400780530222315407580830052015c6f7839c80af0174016890900720dc400580ed01ca003c029811118aa239419b8ebb1222020c504890f0b5e093c2ab875d15de0fe402b827d05b6083202bc20f13c1014e01c800b01da039400780eb00ba155c014837103ce05440f2808318aa28a41ce4039801603b4072800f066e07e40168909027613fc1b8834104ca00ec02f8059026e240475d8d9f1c7a24443038663084a14bc78c85cb176a191c22287090e0a0fec7978246801701742ab83710016016401c8083022207940a640398016014c02f805d0aae00b41b8825300ae00e4035800f09aa39a43aa848a80d702045178253066e088c14a820d091a327a02bc05300be155c1b881eb0b62053427a810d0062003c20f81910286119c0b9403991ca002c0298057122200b4484805d007235ca02bc25306e21e2c6e58e691b3100e6029855700521db45c8800f02860e72005c05d0aae00b4484813b09fe00a41b8814f0356054c08681f30106094c005800f066e315475d88e512222824487876d0b5e13d427b8a2307f21d7c01c8def1c260bac10789e11d45002e1b8805d0aae06ac0a981f30106053c086802d1212002c02b8b5f0452351c27a88e51bde15fc2d788fd121e1e643d7405786e201742ab81ab02a607cc0418253005a242409d84ff013a0a0c13e88e51496))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24441d083d9860a1b345ce83e907e2358c1008b9507460ebc3e889cd0df237d21eac9090cf224021c8c90d11fe0e441ec876f07aa24221ecc391005e24321eaca0907a71f644884391879e240c3b789090da62e7479383910f610f3e72186d70d86351465c43cd9a8a2e741e4cc250627164c18943a18f7216f43668305073a007c72185d9120a34b41f88c51032e2e746b1838f172a28b443e8b8d0e66225c333870e873b0c144818fed0ede3ce21c8c59318490d663d6890e8643160c7168f2681fb164c637408f893e21f44e6885f08561f2422380910032023c1ac8a1d01f902b62c389cb183901c6091851f0a8a14cc29f8547120a240c48083210b5e3a7448487d512221f8c3ef88ff121a02b403884231a1a2502056c7910f1a23ec1d8825280e31db42d78cf715d6134428989c5023a175403888e91cf6274c05643218a8a052c47f8321070b1f744884321921e14fc4818533120a13442a389010a3e0c844848b3f12d50c86487814b11fe15146db81ed8fca24320a5c90f03da24443b985450a66241429f89030a8e24041c288c10b623a744848793029628244728a490d6e1afc36886c5121a1eb425883210d3231dc39e85631279052e29f89030a8e240429989050a8a0e1446085b11d3a242448781ed12221e4c3b988d51412292435f86d119261eb40a58fde870b07b4488890f0a8e240429f89030a6624140e583911d3a24241c288d50dbe0faa1c8c1ed1e7624420f6c90f0a7e240c299890509a2151c48085450a3e1e242ec89b3128207b446081cb0722169c2d6846d0fb2243467d8d2d12120fc447d8b790ede184c71c870b19550e4648081ed1182243c74e890919f60af20f6c7750f1217644d98423121e16c474e89090cc2181c32386f903da0e4447e879914fa0af21c8c3d90fa107b60f684b30c050e1648787930ee6151c48085330a8a072c67d890d09621a643d583f107d61adc35f86d105de0ed439e8d430df221f41c287c08707388418a88128213042452788250c1e08f44318c6486f72d3447243699faa095c6f8436789a22bf476f8f8286bf090c3c189b71352183c56e435b8f0210946ab8d750b7e02f21acc6c5163d0d56481801f11550c8e1c488e482d705ac398431f9a3e230218dcbdb00d10bb618a8e211d990b6e26882da83a30e241cb892881fb29fc20540bd884a381428584c901fa273205bc0bd159219e42978607016e39fc04682ed03a224341f8830306aa085472980c085db02341f58acf01cf039c15ec7d91219074630380b71cfe14bc33c83050d92294439b821509460d5205ec0bd08220fc205ec08d086a2b241f883eb060a02f40e88904855b1b4c4c841d1811a10d421881d10f1217645cb81ff8a9226ca0e8c30512220234504817f921a03063ef890e817b10c405e80c102fe24142a887890bb226cc3ec895082ff23ec073c3b11221030645688b907621f6445e40bd817a074445540bd91be229c6c288dc81731b0436a887c816f19e4782408d811a26740ff82f3011a074c3ba86790a822b24176840107f619d430380bd0182332c66681a7033e17dc21b8bb50c8e02dc52886c110fa225c7d240b7842a0acc1238c4f02fe20fc05b80b903e621f205ec7750cf21504303835d01ce02f2060c6070cf21dd42a082ed080207fc17983030ffa2104409808d03a62b24156835f1002223c1fd89cd0d82294410a82b3048e1fd41ac83b10ba617dc21b864703e602e4060817e855b181c33c87750a8207fc18182f31002223c04681d315920bb45da8e7f0c9210dc18f85f70f7e174a0ffcac3011902fe00588aa817b10dc323408d8eea19e404682f30c0e0c6a046c2ed07f60ff430386790eea150404686470c9210dc21c8367017a20fc04d85f906ba02fc2d288830ff61b045288215048e026c1f88ccd1c8902fe3698a83184a085412340bd8eea19e42a082ed0c0e02343238439086e192415e840107f60ff41ad82ad1086210442280bf0ea607fc3f980bd064621c41ae81c719790d761ae85f8817f0d84267887d017e0c8e6b18eaf06450ab62a087750cf2181c17683fd07f60af40468647086e0d6c21c83670c9210041af875306c221f436086ad14a20ab46b18c4b06450d6e437835b10fa1e543cd85a50bf217c40e38c051d550d9e17e867c86c315ac2b285f086bf07fc653824686b715b42b385f085bf1704673408d85da10041fd86790eea150433a808d04320ac417e826b0cfa191411e8045087e0b7c2fb81c70136255c67f8847187e2892046c67505da0fec1ad82bd07fa023418f81d906450c7e176867507d6039e2a087750cf20d7c231860706c2210418f89570f7e1ef41d885f30bee159421b8753176a07fc073431f8eea19e42a086070b860c7c2f985f70ace159421b875303fe2ed21b0c89917ae1c321afcde309420d762b185f6863f069c1d785f7086e039a04dc1c703b6204a046c6750a820bb41fd835b07fa0c7c36086750a821dd433c860705da0ff41fd835b063e1aac38282bd0802294410a808d101a21bc2d28de3003a026c0e3835d0be5026e6f187f30e0a20043fe888f1082174c2f985f107ce10dc0738ca7156602fc0f9408d8a8220fc443835f0ba6204c046830303b612846b2809a86bf1dd42a081c7199a039c21b85f706bb069c1f5431f90fa1fec18f88971106) (ReplayFast.packedGroup 6 0xeb41d8824303b60f9c04d826b002e20e411041db8486076c40b807b1002222c412883d10ca079c0838427000210ec41841db862232720e8c2fd1586005c13781d105e2076c188c093008a079c7f1842685e3205c03d88111116212444a880310160a4c025843b05e211842e985f108fe1432178c6d90039079e75485f683a3337c39a8427094a219440481c0824b0f1c09e87470c0a090c33789a901ea00f40e8874315ea1eac47f8c8d0d6e1b3409288c10716244420788fc824b2304481890d01d63cac09241d1921e23fc1c688fd024f103c30f41259202025401f890481f71eac6a287ad1a7211fc4e640958a9a13443c489c51c0210c201ec2430cde26a4455877903a204942a2864d01ee03ec09e860f1312049c1668311084e0bc43388047078e187401e809515b600941af41d1848619bc07f89a8824b22ac0e881e7078e1874121866f0ef203dc4d4813d0c9a26243078071007b19bc1218127059a03ec092842710be21943f98801007a00846404125859a03ec121866f0ce20bc404a812508420f9c5534095812a2a9c01087ee884301ec64241e7848619bc0f389a9027a262473c842101f61d1c307860d0a8e011c72e8671024a04cc17c8bf706be009422484990e5a27342c587a883a322ac0e884370a8e108221bc1d10cde22ac1218e790e4a0f1c30e8265084204f44d48435008e397433886050c1a03ec178869d05f2083c3fe88e506be218400880250886244c24c8b8b0c762d1476b89cc884319bc1218e790ef203dc09e864d1352183c093842701f60be440d41d1878e18744558265068210dc3b78421086a19c4218820f03a216bc3ef895b0d3a13442a481f9023a370437085d5137a29ca0e8c3c7086e10844ae843508623a344ba88ab048619bc207898913520ec4178893503a2239221bc8ab086e254c4b8801f0fca24d221bc8ab0fbe254400f87e31265108621b85af0fbe108221bc76f128a25744b886931ad510864ad8e9d12850c4642f88650fe620040108bb083cf0c2c12181e71cf2005c1af41279cba005c6634125824e04940108347059a2b72144c6070dfe1dfc686898705be109c144886510c221445f9872f0e621294188441f970e1f0c11c8fac88230c0466e440b9a520ce43b443f79d02063470482fb0ff90fb6636870f1de1066e036819a84e70c1c13940a38eda028a1f0c403164a3ca21edc3d90f263edc76a8c0507e10f663c98dbf0766325a1e7c55512d50f363b9849909462d2c69887c48793158c63b41818f2207fa067c4d109aa34a42178d95019d021e37688e4802707340998187030217cc2fc8087002611dc2b78bda859f1cdc167872e87872bdc48743af8a5203ac6e789ed08d905665ca87ad0f622c9c5b9879508f6008c0ac40df8eea037a1d0c00b11f504d659881f9095a04d430142af8d2a3bba124c32b074a0aba115c69704563d1a0c5c66b0dfe127c252849b05be09240c587c70f8209043a387490f3633cc323887d01ce3312124c66b0dfe127c252849b0b8a172465f860d1766330c6ae41a98352164c58b41a987760cac3cc89911a8a09220d0c5c90786120c0d0898f03510cfe2e4854115ce2002063c0c7067d0e766b487110f1a10bc06d4227844e23920b1ce011d2e134c0b1439b9b42137a1c8cd3b001d0e263c18d5a86cf08ac47243598d9a1cc21a4cba30e5d0cbe30687a083871dd4733419b951e2b120cbc9bf18d2095c5478b32830b19fc58f415f91ca0e2447e40e78b8e3dfa017c341055623fc01783cd02be24042978b9d030a24340738b9907d623540cb82bd03860e6c48841978336065c4c142bd87d20c0c6b18d2f1002350c7428e7310e1039e47f83cd02be24040c280e6812f025c7a74185973a1b34182867f1a5a2b3c1f48fed0e6e0ebc00f8a2c828706f40a1415f91fe0f340af8b170f62244436682bc82bf23fc1e680f3030a057c23985990b3e1b5c23c848112063b0c19783050e6e086c15f86671212083c4bc432f922223fc1e682bc830b15fc5ca856712061eac35b86d30d9a24244eb89de82bf23fc6b18435005e0f3443e87fb110e220c0c2832f1c8e271c48885d102be0af2197c19b032e06fc62885a0830b0fac1f883af1c8d057e6b187fb110621f442f8b9d079a1de436683051a5a1eac1f483f10b421d241d78bf50a4a141451684290cce2e32079c55b0aaa0d52017c8ff120a2e74079815f1fd2057c2bf802f149224443c485d90fb2243418283d91fda240c3398e9d121100be36986cd1212243474e802e82bf2e743d28b170f620d6448886cd0dae1e5c4868c250fb103ce47f8b9d01e635141e440f391fe03cc0af8911120a1e2421885d91d1a240c1ec82bc82bf1de41d887931492317c4e38b1707d6300436b85631c8d03ce48080f31212241447f834105561e345498911065e22ac00f81c311aa1a145cc82fd1cb60e8c2f785d902be2432079c8ff1ac624140c286d30cf21eac3d887470f2e15fc31183f907f60ff465c80f312050cbe09188ff017623f45498911120a240419783a3075e0d9c1a4890c86cf2e7436683050cfe34b41f88b1f14210d26308878d030a23fc57f815f0fb210f428783cf1206296c1b3432f8c2218743bc8b9907d20fac46a8305028e24345e7823906920d2c0cb832f1255061647f87a50eaa0e44392839d030a)) (q (ReplayFast.packedGroup 6 0x10f61b988d482e30fe45de8170887711e463b4437893e150422444218cce0c147f641a5834a14221e6ce1d18ee11cc76940778dfe2e946ab8bed07661cd43a383cc808b01dc0228c5a881f021c55f43e78b6607e21f0c77307790f1e5cc82fd0d0217ba1dcc4d1131508ae0f9822a81ab035465a800e809719ec00f853700950ede03d8c32875f0bdc732402d80fa00b20d2c1a506590e6625d873c872f005c47e41db844e076a1cac55509621dbc34984131eea07dc1ca8a5f08da10cc3758be0872b1dbc6b5438b9bbe385c0a8437b810e0dec31a8e0f006627721c4cfa5061e19221c1c61b0443088435a435f8d2a386a084c48302110d76195848317f50d4614b8636869f0d7c47242af855e2392115c22b11c90aae77e88e4801b0aac00643479f8223921a2cd1511c9082610488e4864f2dbc472431d961e239218ac6e311c90bfe61788e485870b0c472410382062392163cb4511c90b0628d88e4856b2bc447242a38fee239214fc82311c906d60da88e485371bdc472429993422392013c02711c90a5e71988e4852b2a7c472426d99ae2392126ca1711c908c614a88e4845f0a6c47242218532239210bc6e711c9083614b88e483e70c7447241e3855608c20e8c2ab0545070616388e4835b1bc44724177845e23920aec2c111c905064d28e5501ea2e7c1a2404b8b1e38dc1f08dd30f622c9c69c8b95148a2f54310840510fa201c2fc809b00960bdc138413d808e04dc13782b50f55049e469842312f904962098b17149215fc35b8a6d079d040e30d8b5482033b440d3832c81f7186c126829f041903de1b9808103c6044a075c54d09a226c4750800e812b1e3465a842d0d22035452c800e812713142e0879d08c21dcc3e08703180e3c0c1c18be5064e024c18a85f30ffa2164414802302ee02d43fa8c2902b9024e2a08d88807f1bfc000403d80e222aa00bc09301ee040c60480171146243a00bc093002e00f407b810301d61de433780011182240c07d8901007e352404a40fb81f6156404a40fb84860cac1a789a503d220dc1dc80f5170e289c01d826f121e03ec3cc876f1212181c0808bb881f715641d7869f01f63232075c7790cde147c29b852b1182025648289030f12090c195834f01ea03ac26880950712181c484410396b223fa07bc09307862d64093401784862e1c48888ab01261de4121832b069e03fc4d283b907462e1c41b8b5900021be400b85bd01ee1e243e840f78a8a19bc49787db0fae256c4ae86fb1cf21e64409881701fa21f44458f270e4e1ca41a881e6802f024c2a28779048603dc081866f065626941dc834f106e2d64000839911fe1f6c09285f3002e04f42c78970827b19bc19589a5012615140a08e950be61de4121834f01fe03dc41b8001002e25c42c1813c828301044f48346827b0ee419583b7139a20540f9412591fe151400082430cde075c094807b102609bc136884f042e1bec180872b0e5223942f88395119e3c9c2c989cc802f090c73c85f71a0a1cac00b8c3a8207024c19589a507721de4121834f170e20dc5ac80010cde2bdc09288af126a15140e68cb7020624da092c7790cde024c57b832b134a0ee4121834f106e000401e8125117615140e68cb702061f6c4b841258fae00f2081c1cd04861bec73c89811876273424f835c81f70c0407d41018a021d4a07dc2ff12ad024e5ac803d0fba23fa01ec243170e2442000c09311fe00f407d80010aa21f943ee890d035a2442049c03d01f600042a88125076224442ec8cf0800303ec000866503a219bc121814104de0c0418582210126239417c826d041e00f40918779027a26a4302874f0c1e040408187f3004200944ec88ff12120e5c1af89448283074407d803d0246090c3378779071619340a087350876070472c84e48717074418588ff03a20c044728001072e243a110c8e512ba0e5c4974093848619bc3bc8d0080030744121866f0ef219340498001044210944824221824a090c33787791352068c0a0864d007a048c07d822105f2200443c8301027a18341c5872f0d9639046a18c8c87171cb425384731a1508860a087310e6a1b2c21d84a71cb207020a0c30d1d05000601e866f0486048c0e881250ef226a40d1813d0c1e1d3c332826d04de0c041868eb105f21ff4412883b0282041c000822082831de4337824303a209bc17c81251352068c18687fd06022394136820f027a183c302866501f604043fa8021004a2764484814106bf0d7c48140938cde090c01e812303a204943bc864d1352068c04988fe86bf104c0fb8f0c81270eb4185873504de024c21d8e61038107461e3890d06be074421980fb007a090c3378779028200bc2ad84b11eea240c454813c86bf03ec0f643118ede1d8c6728fb485e334a464541d181f607444b887e5126a03ec3ec8125076225d20e8c1d1121905060a0890483a303ec3ef41418282193207dc13d0e8e1de407d851f03a233c42de87c1048619bc4d4864d01ea108c29b8903138a09ae3c4891083b7318c47241d19ee203ea092c66f131103ee121866f0ef226a409e864d1312068c3078125075a03ec01f81010a060744185830907ce20446d941d1802e09bc3fa8d650ff903ee3378989024a0eb41d283b1027a183430787470e9e090c4d481a30ef21934332803d0246076c07d81d083b7) (ReplayFast.packedGroup 6 0x74c74a82f3060606ec63042798dfe0c145f48aab0f8e1cd4398879b08ea34c20b4cf7706ce0a6c3b782c708da134c4878169063a1844067840f12f229c447d890d09b60ec43c68905085e34b403a897d0b0e22aa0b4c90f06ce0a6c3b782c708da134c1f28169121a0b0404382af10660ad420d863702f62404218800f02de181413c86f90e7a14d42d385fd0af909e63b9890f0f2613bc26787c1120a0ec47e941698f26134c3b986ff16ce0ed41d987c108fa16f425c8168849f1084275865480ef007c48182a7120219b4112824f195a1dbc30a861d0ee618ec31b83f91d961adc2b084d304f224142b9842500760a04177807718a62924487450189a2152413584c90a022dea2ccc77317fe19ec3648301077a024c5e0458b8b7a03d451c416982d215f22c3c5571efa096427b45819efa3cd22bcc0ef1a5115ce2128531088915be35b86cd06ce18da2b6c5a713d915ae25c89ec8acf3df412c84f48acb14c4582453387ae148a0dcc4d107723e2c7d981b9091214ca2aec1b90a6503a602a80e902a5038e071800e82eb05d47b2406f82ea01ba0c8c191118103a607488c081df03bc460418f831e23020f4c1e91181153e2dc88c081c7038c46045478b6e23020b4c1691181059e0b388c08a731ee43f545358f721fa2299c7b90bc514b63dc87228a531ee439045238fa22442290c71912210f761ee891087bf0f7c488451b8bbe24421e5c3cb12210f461e889108a2b1c4c488451398ae2442287c7cb12210f5e1eb89108a1b1f4c488450b8fae2442283c7871221140e3c589108a03152c4dc41418f06050209ac557026906863bf81a083171dec0c542778efe09da27ec6071eb913c62978f1884531e1411442d18ee61f02004c00905a112de3b184b689031e04240437b8ede0dea25ac68109690da61a5836887ff1dec1ff44ef8f023382276c6870a2913ae0e58ace89cf15145ee44378efe263a151c4d505450dc633f843684630dc411843e78eda0f9a142c6770509104633b841086a3089c1a844e18eee13c226fc52b1ffd006600c8ca484bb1a2412e44cf8f261f0a262c547154d12fe29c8ad288bb1dbc22e4121844e04820cdc36d033511ee2ad8fdc88e7184c7e340618052018215cc613057111a630e84be855f021c15744638eda2e4222ccc691fe90fde3b58f9e87db08b473b43c98f222c52114c53301fe08a21cdc7df1219029e18880a6869704ec5b484ff085d0b460728472856f007c481829705550a3e37c8b6312210a362eb8910846b1d8c27588a083871f5448841598ede11a456c401d8d0e184c3888652800f012c481801f1156243c0ac88fd000e007400588fb1cc6304a054c77317e10076003804b121e08d43e98e391586304a003c15911fa240c00f88ab000e08d40e18e8f060a23ec1f4878b00160e8c46a8681051a02a400e86cf09361cda00ec28d031a3a0418283e9074e200444f868107ee216c29b801d08c613145f283ed0735007618283e9074e2b0c740818d003a2732146c18d1d020c141f483a710022b0c2c0858d178a007635e801c838708d4025828d121906c647d800b11a905660ac88c103a6012c4878f77046a0fc4182871482b3012c7b0406792821162025c9031dea240c29b858f0f5a1e546a28e43164e11ec43881b1009623ec66683ad1a7a301440e88008097240c00f88ab000e24440d883a30a6e163c3d6879516e6390c6a2878b00162354147804b0d8a02a4261404b920606c429b858f1a8a1eb43ca8e43164e11ec43e828f07e2026c16c82d105aa34e4438880f16e6008c0e9806707f21adc486804b121205646418685056e070c10786870c7d0a3e29b858f164e11ec18582fd0096320a0d8c58f0a6e1eb46a28e43164e1d2c3ca847b07d60fa443e81b1003e026c17b88d5017f02fc47d41b186960b2c04d401d87e2071c69c8b2301362734406828f003901ee408807b10ae22740d8816a8637350c6c68e17063508be2f583c880d708bc03544cd89ae3b02265c335094d13262ec89108987163c5938d2b1c2a29140118c308127160404944878dfa0d621ccc7d5090d0b7626985570b4e13da15fc5c50a5a2f6215cc2170555097e16e839904bd022615f82b900ca022225fc6e1073e25c225dcec111f912e62d588c0896f104c3ac8b1d09a63f92259cc69085a32d452a875909ae0e7c5c0441f8066078a027c75f0ec61e7c20f402b81da0dbc0278153192200ac3ad84fc85b71de416d44ad86da2ce222bc76f0b5a29da1c0c3bb19a50dfe3078f5286fb243c199c8fd0f3229f2148c37d06fe0a440ad8456836f036448141898f3e15840c487c50b7a29cc0aa837f036e0e041998623051e376a254c9931181129e6348b1b0f4d06be0d789028943240c0d788fe892722ac481801f11fd1246487879316c2240a247cb1f1201123647d802f121d120e486890305a623fa240c4250ffd11de7f0862288e70434164446189a2152c700445d882607dc0ed445788ca21220f5c1eb1181114e2bf85971efa13d2221c9ab025d105e20b8ae2814f1dbc20980a701ca135466740d58f1a0352067cb690d16184472b8a71019d09662d888c084630b940a9814d00b229aa090c25904622d6a03ec3010d9a110a031c06300fa04820f7c1ef1181110e3418b1e84971b2410c863919360ac410984a90495))) (q (q (ReplayFast.packedGroup 6 0x7dc1a78227052e0aac1784223829224243038a310cde1dd45b3890d0fbe243c26787c50e0a1c242de85cb03260b9c48084251cfe1f2411e84011bb6088c1ab875285cf1f7c48784b105ce0bb63f288fe85cf03cc59f8c37181e180c0f588aa832717342e58b4b10021b444258192829328c43ba851f0a5e24046b884b10fbe243c3e285bd0fca23fc59f8a690c05041e27f843311aa28c40298d70804319bc12181490042041c213864b0e9e183c664410790be21946538827020d0b8e78182ec84db13a420d8cab1dcd071630982270556102c13641af82ae0f846208bc100cb2fe44094031892e0192008c1c505ce24341a682e311fa00c4038801f12060dc40e58ab917be258c5558f93035e0e9c0e183f111aa204c47d898110fe203419c800f002201a41d6857f0b6a16a42fc818308da1cb4395815b0d3e0d221d6c1c505c60b9c48688fd00e20dc455c81af11f60ce40078011074e2aac7c98801111e00c45ef81c312c6072c00f89030ece1d6c0918ea1075a10d420a89ab1aa622321d6c9010abe127c27f81e686e30d346098030838b0b8c19b88fb035e0712173c34d05c623f401882e70a190d3617188fd00620d3448687df03b20fac1d5850c869b0b8c47e8031060a3a2c1f483ab03850b8e0188371069a0b8c486434d866a23ec018834d07230ec428643719eee00c206fc42701bd00c648780310323221447e80bb195623ea018c3e503220cd42468f1b0322243c018833511f60ec41b8837d9a5a05521b8c90f0062064419a88fb075a0ec40388c1107ca123400f89030eca07640ca8d45189603bc1b88909056e12e471443719b1a385c43e89cd110e27a40488d510ba50646487803100e2007c48188fd074e305c4c887990f5a15fc23f819115ee35140778e29111a24241fc84151b1a24041ea89cd008637720c8c01f121e23f401883ab182e0e9c0c8847d02a90646481890f11fa1e643d6857f01de38a4484837d02ab0f4c4864031803e240c3b3875b06522ae41f5899f01de06f412c8e291d42223448480f307f200c41ea81910b123c6c0aa8e7d11f90d360e2833d001e0ca456b8905003e240c1f581d9039603bc1f341c5803e240c1a083290676312447e8ad7120a267c194834d01ea14042a4879f0dea1f120d7c3a511f906b602383708313092c20840e3829a3674071413b93923fe43098e92817f105c06a40b9838a3bea046c90f0ee606bc09d83d51212240405f808d0d6e06b4377803711fa0eac0c4408d8fbe240405c89050b8a2f4447e8f6f0fbe15043b981d31bc217dc74a8f77092a2b240468ac3199623541778c610d1e346a05cc7df099602e47bb8f40817324043ef854103a6362c268876d07ca2b24046899d1e4623541d183b111fa23ec01b8335001611642538f8308da046430283910b6a02e475044cb8eda153c2c088ab133e0eac25440bf921a02fc26588fd15f6304a265cf6f017f24344808909035e137405f8f77037510761f283a30762132c47d41bb921a1dcc47e83ab077a2fbc5ef83eb07d23cc44558e3906162104005893111f502fe18286751ace0fc44e388d5039602fa09dc13b03761f7c48681af0b5e24247bb855509ba359c32f84c711aa1be4348830512ee271c1d188fb066a31a45df8257163619646998ea283771f7c48681bb15f623f20ddc1af0fbe243447e83ab17de06ec45582e797be304a159cf97001d06ee2d787df08c61f9c00783e905de38e402f8691064d04ee0d7813b115607644848f5f086a06ec7bb81d90a8a1db4173857f0b6a16a42a785f9018a11b46c58ac3133a0acc34f80990daa34c2173c54b15d633dc06883f9025a03d41dc866105cd06ee0ec8545120a17142fb8e951eee3dbc56784da827710747b781d30276241403a88fb0016137a09dcf6f03a613fc0dd813b09bf3de446a41bb91f60ec40dd441d835e23f41d585590eda10744ce84d10a9e3df427b4077933a01da0dcc0f51a0d02562a580950371136e561899d09be0bcc1da8ac6876715d406242b394a20fac1f88215043a0ecc1da830305661ff40c18187016a1fd20d2c1a516c9128e264826b03fd121663c853b1161119e2a581b8883b23f45e5890484f322ac0db89030b2224142958ac083a322ac0db8ec8818b0ee42ae8f8a80cb1b542ca806507f6121201bc5a909a61db42b08467120200dc48481d107aa32ec47d8335083a02340628605017209e220ec7df0aae243445582e389d63dba13cc55f0016235417e8ac31edd02e628f83e50a92153445581d9133e0e8c1da83b3094e03d4096854301a2204c27d80b91a1107461d88077037726747b740778fbe235a01bc0770c221dac2338435037624343ef83f71966107401b84d3110a03147c18282837701dc308876b05a6240c26980c511f60c144e340c598d23b0203bc561018a240433680770dfe0c1439a8731094611d435e8d3107d101de06289010c3a24343ef80071ede26740e98ac90762235447d8147001622ac03b81bb045a09e2062c61d08d6136c4868c5313ae1f7c00384d30b5221a42098a3d1d3a22ac11b875d0eca18544828cdb00ea267c007816f11f60e8c062838706d60b8c0e844db85a6240c0fb8acd1edd09e630e841b0c7e08dc62980ef01da13ac45541bb8cda15843b9816f14e63dbc2de8279121a1f7c56185411996) (ReplayFast.packedGroup 6 0xa447e88ab007a1e7c5ff83bd05521ff442080b9042a08741238da706322eec48280f90ef902e60018187005222ac3928f3d12121b2452886250d220c6463486050e9a0afc482409585521d3428280e717750096480800300ea0d0413d808d030e1c9479e8909004a240c46a890f120a0a2404a4025800601d40c387251e7a24243648537003e0aa446a89050512024c03c8215043a00d445581b31032009201ac9e515c6154c06a8035017101e648481870d921c9479e80030a6e024c154801f15222f9c3638aaf00f236ba13dc0030417023447f400596e200147e182e90a5107962a589cf056506ae06c81cd0b2214dc4a7404f885a0eec4e88a3f009e162a0c3c00312122824001808d095e23fa0b6cd851209030648486d31492000a00fc58d0daa007a00dc87d188d00660c38c8c800705b400c800302be006c57b80c0830f0c8c57b88fc8037006c487416d8006006464641538a9a082c24580f702a627cc13d8efa8173017c34880b902a505ae07a80ff077224120adc90d01b72d5c05b40d791c6015a012c537004902e60d589f30171006600180c11212006c4878019055a02de47188fc80f716ec486401b8a16000a00cc6d31ed9000e47f80190006006c0608909159a24341a78333016d006600c88fe804b2b740128d4f100a204c0268c7a804b151427384428033030406b8909004a000c00d8265000e1374286890d1e7a1b2418288ab007a07645c6849f094a126c1f784c705b201ec45b8331003200540b58f330099035e47f80250006006c06b890d07423a3c25440d78a1a0096001801b0182242406b890d11fe009405bc90f0da6001c26e802f016e10d447d80db0c0e198472987ab0f6208743cb87950b2611da06dc0db115502de45581d9091a240405b80da81af000c060802511fe02d674588aa804b000c00d8013866623fa001c003069e23fc001801b018224240b680b5074219cc0e9800709ba22ac47d803d0a0626047bb83f115560fac47e82fb07460ea43fe88131002216c40680130d722a645f38025080e127c682828f0e5d004e438858502b6004c0c180d700d105b647f80c1000602d4099c1d31eee37fc47e40b59826000a045c55f1975010e02189cc803f100c4164003921e23fc045801f0182076400d8265121205b448681950a8a02d447d80db0c0e19843ba8f1b11fa312c1f58d8d1a8a0e2c60b8d75103e210470b887d139a225c0488389000604ca06dc503032a007c481868f0a26116412b86531bce036c3ab8763063e061c480831b0899061e211854503b2004409184350cf23eec6ec842f030e23f41f58d8d1a8a305c7f541878a060f5c2998511094d02d613280b482db23fc060890901161b140ca83d48117022c48741618be207942df408b91fe006c060816d011502d6124884c811722ac13283630742074c1f8899d059a165c57b8ccd1a8a263404c808b0bf217d40c381830a5602d40b08ba70ba50dfe0d3898c82db23fc060801b121222ac0b6836386ae0e8218dc547097211b200dc01b11a9062672d88fe8037242418d88ff003603041a7800709ba19ec10c86c910ba29440c4431b803623fc609831b069f1434486431b818205e61858ac280d71484035401b91aa006c487411b8ec6134401c401b91fe0304484817900363c6c47e8d391b1a385c6a28b23031a273200dc59703a626746a18e3707e234e470b82f7139a067c5c2818300360c6a08bc1151b3a32ac556811b07ba045a057c0831dc202ba17ec00711fd03061c280c0853b0c8c4818c9911f9086e07f85650a623d8a060c1c3121e23fc14e890901820bf410d821f93760c140aa421b84ca05540e58123007a0fc455c82cd1a86363436286731cea086c759847d11262a0c232802519f622dc41d889d087e10e410f872f06fe1c3a17ec36312120bf426e834f0ce605521b8ca0711f90d3e36987ab0f2e2adc6b1843b0b110d361be8356853b22ac47f80c10742243c47f837d05fa155c48483d305390bf60e188ff1206007c45582fd11fe0304199c00b09190bf6484890307a6243448783330b3a360a08dc3df02350a762b383711219030646a80c104c3070c48741fd8b3e0982060c8ff018224240aa8d8d1a8631d410d89ff183239d461681fc84971dd41a68c4881832354484834f02f2030447f82fd069e22ac00f89090cf624343648ef1058a0a7412543e7921a3364480434f87a6304c1a7890e87ab264442642fd83860bf448743ad9826243a17ec123121223fc1b18e3f11aa086417e8f1e86e30fe410d436387a60d3a1abc0bb10990d3e486890906673c6c199434d8eee3a6426484e285e310a467e42238a060cd41eb822306c603d411c848085db13245a842e789a215341c042b38a9e1db42688aeb01de0aca036c3a3179201b2002c6b10d5e2dc2001c003000a038215ec6670dfe0d62111c50307ae0d920c9c1d9133e26446a283f1059a0ea436186d71c9105262bf8a06820f1dbc14c88d4812f088c46a814905ce2d9c486890f0eea041c480866d084a38d426787c50df21c1438485cd057a24243038193012e0fac17642bd82461a543f288ff057a0b0441980871e0d088e111861d05ce243c5b3890d1c6a1f9447f82f112020e547eb42f18eea19bc5cc87c50b962d9c2128db485cf28c43ef8d70847b240c20983110ede)) (q (ReplayFast.packedGroup 6 0x2a402940d5800618444bc8689041e3fba054c8fb01aa046448680a9070a037c4808047024e24140838df90249049e10d8b16824b000c3b7854909a20b6c3c6810708ae23f42d3846d19da0ae444240df80061a2409240a991f601c42cb8d1d048a16f448080a900ea037a08cc00311f616ec6cb83951202011c58b857f0436041c48240d584ca0354069c0d31219041e001876f0a92134416d8ea111fa221406540f988562e3c43081d71112079a074c23f05f215c206fc0030a0e312447d807104ca18447d089790d1205ac35b8a370846250428487490f55035647d85bb0fca000c308868702b21dbc03a890509a21e3413a88fd09da11b425c8f8302f6221418f8e2880a7014c06a80df070a000c2cb876f11aa0914480841319620d1206fc0030c221dbc46a868b0ade292206ac05301a7036c64640cb800618443b78f82818b000c0fb82971f410236001876f11aa24041a383450cfe127c0b84053921a014c2dd890d1b2e1f92029c90d11f616ec48687e50006184436e80750352235448288fd09a21e34001876f14e222143b44027820e000a00fc61d0007007c013800300a6365c046400980520dbc2a68caf022a00246cf8cea803f23fc00f8deb121e009c0018d9700a7014c00180c50f4a082a062c053000614d401340c195ca286a054c9051f162402020c83f102601041868c5a812307c44fc403184760a42016c36f03de156c23d80e9120a14940168232804f00c400184a10062137400f8003121202440138f1b14922c5c6c686d1018602e41178c5e804f024401380310006242447f8a4903fa1afc6498c751a86242400189cd175a3e4204fc1c917fa2732048c27b006300c40f6406f81ca043404f404980fe01ba018c909012200c2013c027000624240248db7011901260548048815f1d6c0b988e919ed02a60138909012336dc0014027804e2352029c01f1919010e3b98b1713760f32013c027012224342ab805f08be105400f88330d3224240bf800303da1dcc029842307f2010c47f80a9064e003c072840d09620e8412488fd062a221444d846d0b4e27b40b7871705ca0f8c16180ae8153181c33089e1041e2a6c14040918086009c486817f0182024405480030f260e8448283b1012d024604880a980062a4c1d0409180061dcc2188b3f012216f45768b06812313442ab8e5116f61d5409a4043804e0d040f683a111fd009e0bf800303da007c48688330fbe009c21a84b10d32010c05488ff012222ac48288fb02960ec4093409189ba0242054c699096210d400f883309ba1a3447f80918006242433086070ee61e4c47d8a630762133c37c87050e7a1adc3d4862309fa158c23c8fe08087243401386990aaa12c400181ed1156007c419817f0682010c06089050152387c47e8f1b007a000c70f88fd003e072c55c89bb07b210741da898d01ea024409840c183da23fa054c0030ee61e4c48486070cc210cc22a83f913c2188c35b86bf0da21cf437c84cf0c921f040fd85cb1e5e0c3a021c68d09fe1a642aa84b1086a000c00f883311fe2cfc0218f1b000624245248d431b1a07f435b886b0e7a218437c80de808723f405c81430151009e0f6817f004e000c455801f008623fc47d83b115723c6a012c915004a2462021c8fd11f602ec47f4027800607b4455807102fe1dcc00f890d1066010c3478257004e10bc4858f9d0eca1be426783a3018a3e1c07a80cb070e3c6c0ae8b17050200ec7b1812e804f007c34788330a92095c00187730f26007c47f8e1f11fa0c7401340439156137402189051212198400187730c0e01c43c988ff12021094277870501820f343d6404380061dcc21887930a921e444e28e4d01ea16f41688b071c421c140628003115601c400f890911fe24041da8f1b039607f40988d430085031600180c391fa0eac47f4027967e009c00781190b4610745a940c18396000c484866107d607f46a183f11a62026477640b99ebe23fa045c3c91c4e3792024c8ff0063243c6f5801f8182007a012cf8905b624ba00fc025121e000c04688ff0fc610d40c380030e4a3cf43b989090d92150424f8d2105520a14167872f11aa1be437e801f12061db402488fb0052095c6348ffd023623f45ff809508de00c41fd854f0882022c27f8b8e812b27346c08c088093061c00187251e7a127c48486c90ee61cbc37e82cf055234842a08075120a012445581b3171e204c3fe8441088e0fec2008bb319e6273465385f70be20d842b4812b02521d4c0618c268093007c48184d11212061c36480031a421e343b6849f050a23543928f3d0e5e0aa42a08435087a054c7be8b831b0200c430c8d2702ae23f200fc18700061c9479e849f12121b2439786fd050a0aa42a08b5d0126007c1fe8e23042a087443589950892201c0698048804b000c046802511fe01e63f1890e804b061c0018909004a31b4487890100f223ec05c89030eda025448281e5195e13441dc80c50a9604642d484891d4203c204ac909030e000c63682190e4a3cf43b986c90b8a14ac54882d10e0628c404a8e9a8173061c18089090432000c3928f3d0d9214dc049801f0b32084c158862908ca12d41548285080a21243818d2717660a4c5e682ba80f3242410c818700f20b12012c901004a09ec0c380030e4a3cf43b989090d92235448788fb071a) (ReplayFast.packedGroup 6 0xa0a4c8a10005050e5888002826b29c4001412f849a000a095c01f13a904a600f89d6824f1b9400141198c76000a086c2250005042e116800281bf1a4c00140d5803e1022065c01f0db5031637980028153106400140a78836000a04dc6370005023631e8002810f18fc00140838c2a000a037c613000501ae043800280a71ba400140418ed6000a01cc413000500c634b800280571dbc001400b80621374487802b11fe00e400588d50082014c03583c7121901ae0018c690c221dbc3438513177e19443298b8300ba10bc26881150a9a296c16483531f05017600186870ede104c7d0855914be058a029c00311fe002c46a8c690c221dbc26e83c7121a1a1c0ac8e1f11fa0494276846c8083000c018802b11fe243c01c800b11aa18443b7804100ba24343f6855700d623f402989910292161c35b89b1186a0a8c0078521044101ae0018c690c221dbc19a81250ed20a5c26a82ab00d5017600186110ede021c04182ab19563e0a020c00311fe00e400588d518d218443b78041121a38e47c088fd024a0a5c7d082ab120201742ab8b3f1362003c113825b052a32b4236405d8ee61e4c07e81850a823b7435d83210e0621f404d8c188083000c3b7840f0106089c59f80ea8073000c47f84dd1156004401c804100ba24341e380cf11a901760018c690c221dbc34385130ca23e0c085842e8083000c01c88ff1156004430883db023e243406580a9072a10bc4854039800623fc01e88ab002231a4308876f0072009c4868041018a017448082970cfe0d1c46a8e3907ce011c107826f0c7a08e41fc8ecb088a148453a404191fe00f4013890d115606540208c1b0119009e0538026807323fc4558e1f11fa037c46a80a9121a258c78d402b921e00c401c80d500de0f442dd890d070a000c366876f00b22354180836f18d2061448089790ab232c400688ef03d200ac007406f86de04342ab81f500de00ac007825b13d623f43f28b5712190436001876f0012016446a8c69021a104c7d0855908a63c02086c003120a17143c98611120210bc16886f90ca201f4343890c81ab243c19188fd021a03541c2410d80061dbc0048083064623f41b7890f18d2184406a855703ea0314037802b085e003c113833704b6048408185290cb503563cc8af51919020e0018c690c221dbc343815905fe021c21782ab170232ac53780e5021a276c2bd846c80730464486803901062d5c47e83851962238a041c00300720f443b780590232243446a832311fa0e1400188ab18d2184457b8041120206b41fc8083013e034418f81b91529027e001876f04cd020e001876f0972151c14b846d038a2282020c0030ede104c7d08979052e089c26984b9063e13ea01cc00311561dbc02c8119121a23543408c690c221e4c020830116ae0d6447e86f9066a0354480813d0472032c01c404180061dcc455876f00b200f408c890d11aa1a041a08083018a2404023832311fa32341de8a071322350c2cf86bb013e21f40be804117c604c2092c0030ede134c760408380061dcc3c988ab0ede016401e8119121a235419080fd0106240424f8dcd1919020e00187730d0231a4308876f1f42020c35b8297120a3d342698ec10b8a38d447e83bf1e7d0466001876f00b216ec054c0030d0e18440ac8725007a22ac46a8c690ede1e4c3b980a7021624040238685027a08e41ce86570ca611b4211842f0df215842698ec118e6111427f87c311fa0efc23880a915bd042e00186870c220564634876f08263e8452f86b708da264426984ba814f000c343803d115618443b782ff010e103c4808a13041e011c34283f9026e111411c8ce880b3000c0cd836d06d100c6018890e80a70c2c1f881bf164611f2018c053115623ec01888ff091a029c1a6848d00b2240428388ff11f6150405d88fd0216044c4868b351e35044e00185070c221dbc34380870a26103c0ac825f0ca5042e00189010a821dbc1328299011a2432053ca9311fd00c6018810b070a000c2838611014e23542dd890d0d9a0c043408185120225e43448359041e1be47f740a7814e165c087c5bb01ef2c6448640a78006029c34585070c2203dc21786510a26056a085c03111f6042c52486cd03d9042e6cb800300ea24143b78b3f0b0103de001854d06e63df40f480f7029a044c4f9810f04aa38c2018c03100320e1202cc0031f4225e42ac8217044e2e0c0b14031800623ec3c9805911aa041c2ab87e5121a173c646811902160ca43b38a5b110a23f452483bb170e1b2c35d80308233000c2ab876f044e05dc5c18d29167e13da085c00311f601643f28c8d121a155c308876f021615b45c1827702bd042e00188fb11aa173c3c986110ede0a5c31e8ecb0d3e0c8c47e8a4906560eec5c386cb0061041e00186110ede01d448284d10a9a296c041838111fa22147c14083800618447d0868905fe001202cc0030c221dbc3458a7106ce0d1c0f98373052e282c143825504a2016477d80831706003c085814d05ba153413f405380a6243a02ec0030ede0a342d384d300b9014e02980030c221dbc47f88fb091a004405d88fd020e141c3b484d509a60adc14b806b801e01ac14a846c820f23fc54988fa81bf000c308876f0d1629c40b48347063a003c2838dc3052d02a600187ab1ac61adc36b8a45142621841fc8f0880a7)))) (q (q (q (ReplayFast.packedGroup 6 0x3a447f89a30642243474083f107d2071c480849f163e1cd435e82d9076d033607682fe818b023400580a301de10bc283826704fe194429080cd038a097c062846c819b0234283800b04ce09fc09a80ef014610bc12482511a5202ac328800f019a143c53940ef804a002c07582670a9a13440eb802b1f0603a402e888502e903ae015854f0b010236005808d03ee1f7c07480eb085e03bc486810711fd018e0fa802b09ee2db403182c8820f23ec46a83b113fd03be01285af0aae07d43ef84630056099c13f80ef02ae09dc12a8b5f044903be13f80250aae00ac235856d001e0ac4128810d01dd03ae012800b0b5e017401582671f061604075833b02e90236141800b011a00942a68327020d03a600580e90a15028e00580250072156411f8285052e028c23640e980161f8c14180250a9a0c9c07480250a9a041e26880f991f60e0447e40ef8a520b840a240e9871a002a046c0250a9a13440eb808c80bb002c074800b01de017428680f9053e243447f88fb11aa23f41d289fe80bb002c14f80ef01f201743ef890d11fe116c581410391f623f403a82e7120903e67bb800a81df37ac005408d84ce1e34775405d804a041c47d401d819e141c01282670a2608bc5df8651003a10bc11d841f00b90076012854d045e099c0ac80cf18d20094015811509a2145c0eb8cab0aee0ab423681e304b60072006c221001a086a012c0ef0016070c01280ef001622ac634850b011a03140938102811b0094077800b1156142c067802b04ce0acc2868901035a235447f890d07f2023466c40ef804a002c45580ef01f1040e23684d30156004447f40f98fbe033c07487e311aa23fc48684eb13fe3dbc06140ef804a002c63480e904ce03bc07c86b70ee6054c0ab83010d02158409288fd077a2ffc5e040f9819e2352077c025115603a4067802b056603bc0c488d481df22ac13387e111aa24040d6890d07f22ebc046c20f011903a601580e9030a0cdc12d822702062d1c7cb40e984ce0afc1558c691a52003c19c80aa818f029c077809e804b009400581c31156141c063834f0e4a03a4194802b04ce240424f867f01f2044e46a827d036503e6283802b04fe0534182861e818f08ec159803902ae134c11b80ab0066081c44280c681d30afc159829f0226099c194890d055600ac47d890111aa06b424f8047151a0fe463d80e901f206d427f85651a52157c227411984fe099c08c4025801604dc0128245115623ec0fb828104fe05c20fbc2b303ee0a14093846c85031f7c48689051f1223541458301138d0916455802b04ce3e0c0088ab082e310bc482897d1f12127209bc00b026e0a040b8802511f622ac03a802b04ce09147c18904848b003410381e316be00cc0b5888d0afe153c486824512010a0609b823b00160a04012802b04ce06ce19081ad1202243446a83f90602127c5cd808c826f04dc47d8075021a099c13f81350056003c482878d1f060cf413a88fc82e3119c1414137801602cc015827f04ce026c140890d04760ca4013c8fb120201d433f849f120a1e340b84025857e0acc14f802711561f7c3f18f77004a23ec71c89c6804f0d1410788ab057e0acc14f88fb11aa240403a89050f1a06cc01381370a7a2434165830d1e950d1615f82b3068a22ac60987e31eee009422d8ab8868b099c15f802b011a0a0414f82bf05660fe40d6c8d5115624040d6890c86571a14023844482cf34a401584b90ad6003c2af81670a3615f2194c51f12f62df42688fb3059d0c9e1d981b8864309b4486411984ee05c408c426d92963f420a4ce250291000e1368002863b3284001413b8276000a05fc0bf000508f611e800282d305a4001415982b2000a18cc45700050c561ca8002862312dc0014235846a000a187c46900050bfe7148002803b007400142fb8966000a00fc01f09850be61a5800282e305c400142e986be000a067c0cf00050b6e1bd8002859f118400142c788ba000a090c12100050b161b380028337066c00142c39f36000a115c22b00050b061888002857f3134001429f853e000a157c2af00050aae155800285370a6c00142bb86a2000a113c2270005058e0b1800285730f3c00142b79c02000a15ac01f0fdd065e0cb8002820b0414001417b82f6000a153c2a7000502ae055800285673e8400141f783ee000a12ec25d00050ac64488002855b3b3c00142a39392000a0a3c01f028d0a664928002852f11cc00142959786000a149ca5f00050a467d38002851b3f5400142899f7a000a143cf2b00050a167e2800285030fdc001427f8d16000a13dcb69000509de551800284cf1844001425f9ade000a12aca65000508261048002849b31ac001424999aa000a123c01f0e0d08fe3448002847725e400142399d2e000a119caa5000508be3438002845b2d6c00141db83b6000a059c0b3000508966b6800284432afc001421d873e000a10dcb81000508661f68002842f007c6da405180a2000a10acee70005084e163800284170b0400141fd856a000a0fdce1b000507d661a800283e70e4c00141ef9c1a000a0f2ca33000506d60da800283af296c00141c59d96000a0dcce9d0005061e52e8002830b0a54001417d94da000a0bbca05000505be6ca800282d732cc001415d803e300a0abcbd30005054e00f8c52829b2a1c001414b96f2) (ReplayFast.packedGroup 6 0x1adc333814b0a060ffc2e286ff14a60c5c06482df03460d2200ec2a7063e00342a384b908da061c35b80d6801b0a9c01c802b00190016002890e801325ec18f82ce800b22ac0028003054e00e401583e511f600f418f82cf050624142dd890d0d9a199c5ab82a900121ea42bf800d854613ec0858d288013000c33387750e961d1c3a48ad7130e039c1e24005854e00c401582c50536084c23684b9063e0a8a001c009000a000c47f80071fae070a002c005001a002400e87e31bd60e343f080250006240c46a890d11fa0c04340850b0b2214dc04981ae801b000c1aa88ff000a002445580410682016400e8027005a142c3f08321000631e40db8903001a0e3446a81c90736240447e8301008e20d41f0857118ba35da016cdeb0011009e004850b000a002400e8deb086a000c455804100b2009c481838d11aa14fc3b981b703920e6c47e83010d022a741f087a317fa0574408821110e6022460a84e4804f007411f8003115606dc5a181d10076240c4f384bf0b22149c1fc849500cd00766048009800a002400e8027005a009400189030682243c47f88d50b3a012c1e9890d1c721a0402289010a760fc44ff8b270f5a073c0df879915020b6416a8735087e15c2022c43504ba24143d88b41161a1b2c3d6802301aa216c0a8402d804e0014004801d0006240c48788ff00960f4c48680250006012c1e98e3911aa048c1a0802d12021a041f48c191a562e5410081990fe211944178843008a0772016c0250006012c1e98e39086a03cc12e824b120a14941f883e91a562e54100819910d60cb443082f0804f007402e402585f2017c14c401d803a00944878003120616742dd80ab12190096047801d803a16ec013401d8ee6009400481e9000a0dbc014800318d2240c48788d512021e4c342853b003a1f944868c71005a2414646830106b22d5c3668273090e1c0c47e8b4b167a286a016c1150aa2367c071402580120014012890f06de07a403e8e990b76000c4818c8d00c200b203ec553022d018648686cd1c8500964878773001200140018903005a0024002800312061e4c0128b61006b1b3464640258006240c3c9823f18d2099c48682fb01422412004c0030926243c0518009070a000c481859d000a018445581cd000606dc01e8903161a39c409689050b7a03d44338a38801300140518009006a240446a8385191a01f403d4009800a028c0468385033616ec21a88ab11aa243464686810b1e1b3454e8b930f52126c0a880250011028e047800306aa23fc00288e30ee6000c48787930146077c46a4061801a00d612b827f04f60164030836d085e1d6c6f9828d0069028e1b68196806b05bc0524005800a00d40e18003000a00d43ef8483000a1f8c01ac035000a23ec48780a301660df447f40b382aa000c481859d0157326447e8b190645028e01a808f921e000c4b08902806b00d447d890f011e23fc2468356811f001464680db02a900d601a805d8006013e7eb88fe806b238c001890311f6243c47e8fab1919009e069890e800b000c00282fc801314dc2c78b2516c10016002850b0011009642d80d48013001404680250a6e243c004858f1dfe0e3c5938b73086a216c01180d4804b323419183c311f9002629b8507121e24042c788a311fa0f2c2dd890d0d9a19fc24f872f051e17c2002c00305fa0094004802711f602343f08035057e1adc141815311aa00141368301091d00d629b87e1121a09fc1f2804104ce0a0c0ab803512021e3426b867f093e09d4055811911fa042c442402791f60a0c01280090fc2099c0028027057e01040a988ab02262402013c0250fc20024002878d011a14dc133827f121a09d43c680250082099c0ab802711fa135c0598dc302f6042c0074009804a002447d8283011e0234020804f0fc20c8403a8537121a240446a8093093e173c6f5830100b9002614180250006023c0208009001a3022047c27f008209541338143001e23ec14182670f1a136413a80ab067a23f2046c00312050096012800305f9017639a87370dfa1b3c435887110fa21842158ae7067e204c21b8d04809f02fc00440258506013c47d88fd004a17044e8404f9486243a012c8fd121e1e4c00189030b1e14dc47d878d09fe1dcc1338b87092209d4027835d190e1974117890105ae1a8448680fd011d0016133823f000900760018f66801b240c455890115522352005c32301f100263c68267047e10b451b824c8007017400580250056023463480cf019a002405180030b5e155c23187df03ea0c843f1890d11fe268c007833704b63e5c08d86f907e206f41f48735074612541b5811107310026012802b04ce15342688f8303ae32aa001c08d00ba000c00e8009121a028c067832111fe240446a80af093e27fc60c82d9171a301435e8c388013142c00540038146002c04680cd18d200342bf854f000605ac004890d11fe3a2448040af91fe240476e88d48013028c046800b019a31a4006800302d615fc012802b001224344828ee3120100360468025001a0cdc062400d8016023463480cd0056017406780a3015e10bc00680ab07e613040128c69171203d42708904801b055c0068538815f009401582670a9a02bc7c140cd98d2009401584d30b523e5c05580c586720334007408d801602340e1808d0016028c286805d018a)) (q (ReplayFast.packedGroup 6 0x15c02588d50052000c48788fb071a23f43cf83bb012d012e002805703da047c6f581ed00062354025890e80af016c02b803480b7243400287e480af000c37f800109fe22d448088d51156344407f88fb06da0212028c0030f261bfc3ba84cf17d2350c6958e7500a101560388485116501460d3859a806b00140f68035000a1f8c010c021121d00d60018005006a24140f688d51bd6243c005804b9b7200a447d83bb02bd002e00180051bd6243c3c98001086222ac5f480550b7a240c2a484d11c9a002a01ac1ed1812243c646802180061b343c982bd16ce2fa453082f5060e069c2b188011a1d006e08682ac803316142ca89cc800b0014285801b121e00645ab8cb1016d006e03d80058042001401a80030a6e199c0008901009622ac6f580610036235401488fa80970004480849f097e302201ac3f500433c44002c9030042001401a8003000210c46c28003000237a41fa403580022df4002802100060e343bd80010862240445588fd0f3e0fd424f8de909a21e441de8bff17d216f428e8c0901ea07342a189811bd60cbc04a402192060014010800300020dbc2188d85000624047f389048043008401a8004808303445a44035800600044878901115600f446a88e10f26011c01a813d04822c5c2bf804107f2012c068809e8097000c2c985830f261dec5d884c51b5a0672020c003008e0cac22486450bd20b4201ac90f115600f46468003000210c457b8d1d039a01742de813109a21e44727402d8106089c04d4021805a0084481402d800200140148b7d0006000448789011156127c6908dcd006900860028003028e0db4486832504661dec0008431121e24047f389050116003c02881350eca12b200dc0030ef61bfc16f849f1a421cd47e686cf0d7a0c1c00d8cf4800b001447d83f500ae1e3a002c90f0f262bd447d81a9016d000601680010a16008400280410006017c01480011206235402d8537009606f40f48591031617e202fc0010066016e00189050a5600a446a866700c237aa020c00500b60004285804100be008400187750dfe0b7c33384350506240c47d84ff0aa614dc2c88253188206841e087fd10c2109c6ab83490d9e2732030c0030dfe018202fc021045600fa010c0211219016e001800500020a541c68024800b0014016c7e300010016000850b000a00b413c8040805b13fc01680051686016c02f80030dfe199c033806111a9019e001877b0dfe0b7c333879100020db41c688fd00da2ffc1f0832f07922a841a4800f0d6e0862030c18b06021cd202fcdeb0001016e0028b4309fe00b44558341086a010400181cd036e1dec0968903035616443378cb700c101066048000805b001400088ab120623ec1238c08800b00040028021005a00cc486897b000622ac48288d5031617142fb81cd181100ce01c804109a206e416787910b5216d400e846d0ed207940198caa805b0084002803f121900863f08000800b00043f0890d000a0e340018905054a23f2002c2c3132e06e2000c90f005a0084002805b0002047c14e403f8006235401f88fa8003137402d80010ab6047c11e405b800207b202ac0030b3a1e4c5b38be914c2069c35d86cb01b214fc47a80ac804300041c28b17004200142ce890280430084016c001070900860008005167e155401c82b904721d8c26a80f100660522000c001121d007e2ac803900410006000805b000a10d40168597162e2414481852b1f96007c03d402d8582165c57a87b10f3200b40af40018002243a010c0df05b5000602d800500be154c091800500ce00041b7804b0f2204540f889f9195601540a780d1120614dc300400180061dd42cb84ff086a23546cb826b0b7623ec0128903121a00041e585370df200842918d8f0b7a38aa033c0050b2e08ac6cb810e80bf154c26881d700be0dbc0258791022a32ac048405f80060b3c26882951b2e09ac0158b8302f6009202dc90f00b600144bd8af71156017668e890511fa17142dd890d19620c8a02dc90f09fe001421a805d0682016c02f80030b2e22ac01e890311aa1dd406c81cd0cde32dc09680619756042202fc05b00ba00144818b4306da1e4445581cd01b22bdc06088fc80bb001427f805b1156240c12388fa80b70b3c068854b09a200142cb88ab007a365c0e6826b1625016618082bc80af36c40014005800a243a022c8e303bd002601580390aaa096416384f50af213ca002c005191a1f940ad4005800a0114004890e80970dbc3c88115165a154c02d8f6b0ff101164878c8d120600e42ac802708a603da013c0df005600e42ac8f7d03de0a4c0b1400991c60022002c8e3000a243c004c7430f3223f2002c903000a243c0048083004e035c016c6b70d9a0a1c48640278006020c01c802b044e076c0bb84d311c612e409488fd0372241415280178a060412004cc8d001200e40158435063e0b3c482802709f615fc2a384b908da01bc34f802d0a06052c19a8057002e1b34486402d80061dd43c985c51fb6298436b82e2804f1d8c269815b002f08741434005807a00141f280170372063c1674025800623ec1cb88d4802f0a0c00188fb1156235448280170486000407f82291bda39542e382d907890076037846c800b000c15380050eea002400e831f059e04ec006895d02163a4c25c8d29001e1a7c0c3830f0672) (ReplayFast.packedGroup 6 0xfac7b685f9134e34e43d68d4505ee069c6154013800a00347be87a5002600660008005004223fa009c001006223fa006c00d0a3e24347bd82b701be0c42006c0010026243400680191e4223fa00cc0050002000c3ba866f0f4a009c47f843115922e641898d391a8a358c0e389010032273421282411ea10066000800502da1232006c0030eea004c337800b005200340e98af507d631d47b689a71f761d1c3ca8317034e04e4065400d8026006400187750cde00a42128b0915ce007400184250cde1dd410b800d0e92171c5b2401d80061dd43378b090f26085a00cc90d0006001400f8431120a361400e8f1b0205004e00980190f4a150401a8001000a000c46c82951259006628f890d00d600640018005121a007c218806b0a3e00ac2958541025624ec46d802d055e1464007403580020014010c33311a9004e01088d5000200143d280128043002c01080318b2e074c4ce83f10bf20264166837f134d0086010890d003a00ac482802911aa000c212866d00d6051c419820b058a0fe404d84410c0a125468d84ee80530014486801f120100760018005003e10c4035802b04d613442a681d70a3215ac27c800f038a14541c1401b8246001200cc0a7193e0aaa00ac003060a199c6668e8100ca1822008c1991b35003600184250cda1dd410b87470f2a13bc473824112ad002600187470f320c5c54040058002124c4558011001a002c00280090036087a008c00900360982006c0030016001400484dd0eea006c01e8421121a0c546b184311202128c3368905084a0f343d687b10e921e5c36b81a480130024487800b000a006c28680b512190026005801d1156000c000800500161e9401584dd0eea006c008854503b2267c745848d005e35144868ac907e2064c28188d505e60c0c47e8291150231146b188b70662069c2bf85931a7e0054068800d100e207c070804d013e031c05880bd038a0c742668904800b006c00482611156000c0058005001200ac3ba81cb007a0fc455c8d43059a00644b18e871a5639d423e886b0fe222dc19881a7033e201c405801501a201a40268183017a15fc0fc89048033002400d8154801300140058029121e0afc455803100322404004896311a9002616280088033000c005803d03a62604333801b15a2127c7bb88fd15560fac1f8818d074e006440b860d11160d6c0f3400980720022018c01b069d00a60058005003b065445540098062021a002c8ab00061dd4609890f003a006c00480050862128c26e8901120a19b421280291aae0f34019cf1b06e100a60008003003a0024480801b0862128c48284250cda002c002890d006623541bc8029008e31cc1958223075e11c447e8c7f182e12aa019c003000219b401f837700690076000801d1826008e39287ec803b22ac000890d0016006c008854503b2007446a837900462404023813101ea00a42818e5f06c900a678d8024804701ac01580df007200b40be8293063e0c6c27d401d80d600ac00d8147058a082c0fe81fb005a029c0e2831f02cd006e00d88ab003a008c48684eb0015008e00d890d00060074455800b03962fbc67c88fd1eee243c23e83b51b71007600084930006006c486801d115613740058bef049e23f200ec0030002304c4878793003624345b38f1b0185006e00084931156006c48787df0016076400e88d51592304c5ef8268803b000c455801b121e1f7c2a2800b03b2014c01487250ef6051c011801d120a17142fb8e95092a332c1f882ef0606318437c81f2803b22ac2a2802300220764015834109fe00cc3c884d1099604143b48bdf137601dc47e82f306060ed401b8215003a021c2da810b013e003c06880b11c3204b2011cc1302d2059200dc001000600a439288ab0ef61e4c01d8315086201c4480866d00360de40058b3f1b7e23540238041120a1094278857318e6173423884ab18860c240ea8f57004609c462e8ac905690106015879100e601040fc401b800622ac01d831500e21dec480866d0f261374014803f00162cfc6df8d630f561b5c00d8905084a010c1818b4b0179006e0018725028e0c54218802b0f2213440c08549013a3a842ea800f063a006a01fc0030e4a051c18a89010cda10c4015806b04160abc1628833005a0fe4053809b001e181404e89050ae6340c473403b800222ac01d800b03b2065478d80b880770f6c00540298002124c014890f0fbe22ac00588fb0762267a014c0031156008418a8071120219b4014803b120a109400588fb0762234a01dc0030f26152400588fb14c623541d885bd028100a600180011156008418a89010cda1e941bb8029120a123401ac003041604bc1fc803b0ae500a600080210f4a123400184d10a920c643928147062a10c4015806b055e0b1404d811d0ada0072010c0010f4a14d2005c00111fd00160018431116a128c02a4001800a0e14002802900160084001817f04ca00042188901121e00fc1c6836f11fa1e7c001808517d224142de8fc88043000c0058029000a07b402c81ed04ca0004480803f06de3234001808500a1002e0028079000600a400087930016016c5f485cb0b9a000c27f88b50cde1dd448088ab084a345c6398d571aba204c24c887c8017000c01482650f26016c5f485bd00021e940028431120a008401f8791001607fc0224029806a))) (q (q (ReplayFast.packedGroup 5 0x2faa007c0050006005407280ed001e00640058013061619bc7be84dd121e00841f88d2d044e06fc47d820908fa037401580168027001400180151efa002c006890d062a10c400c866f01ca03b43ba817f001e240463a8d43002623ec6c28905084a008c5cc8d6307a62c5c2cf8d30804700140018f7d1a8600ac0358227042e08d43c98016802700140008003002a03b400580190322039400782651efa0d04017802500d6089c1068185045a098c3a280128033002c00c8029000a00343ef890d002a3df4005801f060a003400589c70385007e00687df1eee06ec0e14019800a00547be800b003200764878d2d00510066002801500160394076802b121a235401a8147001e01ac016401580060014006855700560b7400a826500321f7c23185af004e07d40fc84f509ee05cc511801f03861a7400780a9038a1d7c0ab809b040a080c35a852d05d601fc04088ef06d612f409f83988033005400e80190006002c1858775001a09641f4866f07e20664555857f121e34b459f80090f5900660058015003a1c9413284dd003200861e3890e803b0074006890d02fe2cfc1e9401f80020dd400f401d80060004002802b001a155c27b84c109ea0fe44d881f5001e05cc0fc890d062a0054337826500161dd4480890516ca14bc21285bd0a12110407a84950592180c1ba81bd05ca2b240904015802a23540018005001a16bc01582dd0aae13d40e287df121a070c27b817302ae118c0fa800f0016043407d82310a5a2d3c1c182a1060a116c1f44019800a000c006802b05ba155c01389b103ea288c34e82bb001d005600a8029001500560058015121e00d400e401591aa0014006890d00560b740a380190029007e002800d0aae00ac4d881f900c50056002800d0aae00ac16d82c505d20712006c00d003e00540bc800a801b0014000800300163df400f80150cde09943ba800d09ba243c60980eb0a9e2414013852b120202bc24f84250e021bec5c686cf161221b40b0401f802a002c00f8f2100060014486800b0eea003448780eb120a14342e28f6f1241007e000800b001a00840e9890f069e3ddc06183ea802b005400f800b03a62b3c0118015001604cc014401f921a008c00a800b00520e444ce4015800a3df4005801f0042008c075854f004e0054014c1b10009009e0028559047100560018ef90eea240448280150a820d0a011c00d121d008600683ac803f0034486890f000a002c075850d11aa241403a83a0801b000400687a50045007605d8d2d1099004e02481c0801b001400680ed1efa165c48680131ef62bcc1444013800a00040068f7d002623fc2cb81d31586) (ReplayFast.packedGroup 3 0xc00580130cce0b4c00388fd04022e544ff8d2b18322c8c08083a91b8a182c51681e104dd0026001800f00022354487800b0026199c3ba82d31a5a26bc73a8d4d155630640df8008800b00142bf8032800b003c00680050006002c00381eb00260b4c13584c90aa23c6c301802511fa045400a89910a2e10c4228844b0d6e05f2000c001000a243c005801304ca0ccc1d0801d06ad0056002855105d9004e000800d121a004c02783d28027000400682fc801f240c006c003000a003400785af0016004c00c866f002a3df400f8ac9037a06fc0e781c3000a000c185800d0aae1bfc06e87350e62125423a860319e6)) (q (ReplayFast.packedGroup 1 0x3a000c00d0006006c00580130cce001c392890f0002235471c8009000a1b3456480111731001600580130e4a38e446a8005120a3c6c006800f0036) (ReplayFast.packedGroup 0 0x9800b000600140e18000800b0034003400385a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479468 : (runProg 6 (evenMask 217) (s2479468,get4 s2479468 0) p2479468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h90 h94 h125 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z827 1),Z1728,(R u128 Z2478 128)⟩,⟨⟨(R u71 Z330 71),Z3743,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1019,(R u37 Z1914 37),(R u60 Z2665 60)⟩,⟨⟨Z509,(R (R Z4022 u26 26) u90 90),Z509,Z509⟩,Z1195,Z2185,Z2813⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1471 u30 30) u157 157),Z2330,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3424,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z889 u26 26),(R Z1763 u97 97),Z2560⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1067,Z2029,(R u37 Z2703 37)⟩,⟨⟨(R Z545 u67 67),Z4058,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1221,Z2224,(R Z2856 u103 103)⟩,⟨(R u7 Z720 7),(R u94 (R Z1551 u90 90) 94),Z2351,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z158,Z3501,Z158,Z158⟩,Z924,(R Z1839 u164 164),Z2594⟩,⟨⟨(R u1 Z405 1),(R (R Z3962 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u94 Z1107 94),Z2064,Z2760⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,Z1341,(R u60 Z2240 60),(R u57 Z2920 57)⟩,⟨Z762,Z1571,Z2385,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3645,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z966 u67 67),(R u37 Z1875 37),(R u60 Z2649 60)⟩,⟨⟨(R Z465 u26 26),Z3994,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u71 Z1165 71),(R (R Z2140 u58 58) u170 170),Z2781⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1388,Z2276,(R u121 Z2938 121)⟩,⟨Z785,Z1603,(R Z2430 u103 103),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R Z1735 u33 33),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z336 7),Z3753,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1023,(R u101 Z1934 101),Z2676⟩,⟨⟨(R Z519 u3 3),(R (R Z4028 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1199,(R Z2194 u171 171),Z2824⟩,⟨(R u94 Z684 94),(R u94 Z1528 94),Z2336,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z368 71),Z3941,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),(R Z2034 u39 39),(R u37 Z2714 37)⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,Z1235,Z2228,Z2863⟩,⟨(R Z728 u143 143),Z1556,Z2361,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3524,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),(R Z1844 u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u65 Z422 65),Z3971,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1132 7),(R u57 Z2076 57),Z2766⟩,⟨⟨Z593,Z4132,Z593,Z593⟩,(R (R Z1362 u28 28) u155 155),Z2250,(R u57 Z2924 57)⟩,⟨Z769,Z1580,Z2392,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3663,(R Z270 u5 5),(R Z270 u5 5)⟩,Z982,(R u101 Z1892 101),Z2653⟩,⟨⟨Z477,Z4001,Z477,Z477⟩,(R u71 Z1174 71),Z2148,Z2790⟩,⟨⟨Z635,Z4157,Z635,Z635⟩,Z1392,(R u37 Z2285 37),(R (R u121 Z2945 121) u125 125)⟩,⟨Z796,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2437,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,Z865,Z1751,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z340 7),Z3810,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u101 Z1939 101),Z2683⟩,⟨⟨Z525,(R (R Z4033 u26 26) u90 90),Z525,Z525⟩,Z1203,Z2214,Z2833⟩,⟨Z700,(R u94 Z1535 94),Z2342,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3470,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z911 u90 90),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2578⟩,⟨⟨Z387,Z3948,Z387,Z387⟩,Z1083,Z2054,(R u101 Z2732 101)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4074,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u57 Z1253 57),Z2232,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u71 Z742 71),Z1560,Z2368,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z179,Z3551,Z179,Z179⟩,Z947,Z1850,Z2641⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,(R u7 Z1143 7),(R u121 Z2093 121),Z2770⟩,⟨⟨Z597,Z4136,Z597,Z597⟩,(R (R Z1366 u28 28) u155 155),Z2256,(R u57 Z2928 57)⟩,⟨Z773,Z1586,(R Z2406 u39 39),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3670,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1906 37),Z2657⟩,⟨⟨(R Z487 u90 90),Z4010,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1183,Z2161,Z2794⟩,⟨⟨(R Z649 u69 69),Z4163,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1428,(R Z2299 u173 173),Z2999⟩,⟨Z801,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3388,(R u1 Z39 1),(R u1 Z39 1)⟩,Z877,Z1755,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z344 7),Z3821,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,Z2023,Z2692⟩,⟨⟨Z535,Z4050,Z535,Z535⟩,Z1213,Z2220,Z2843⟩,⟨(R u7 Z713 7),(R u94 Z1542 94),Z2346,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z87,Z3489,Z87,Z87⟩,Z917,Z1822,Z2590⟩,⟨⟨(R u1 Z396 1),Z3956,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1098 u30 30) u150 150),(R Z2058 u103 103),Z2754⟩,⟨⟨Z575,Z4105,Z575,Z575⟩,(R u121 Z1277 121),Z2236,(R u128 Z2896 128)⟩,⟨(R u71 Z749 71),Z1565,Z2374,Z3211⟩⟩,⟨⟨⟨Z184,Z3633,Z184,Z184⟩,Z954,Z1867,Z2645⟩,⟨⟨Z453,Z3984,Z453,Z453⟩,(R u7 Z1149 7),(R u121 Z2106 121),Z2774⟩,⟨⟨Z605,Z4141,Z605,Z605⟩,Z1381,Z2264,(R u121 Z2933 121)⟩,⟨Z777,Z1594,Z2414,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3696,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1008,(R u37 Z1910 37),(R u60 Z2661 60)⟩,⟨⟨Z497,Z4016,Z497,Z497⟩,Z1189,Z2167,Z2806⟩,⟨Z656,(R (R Z1446 u90 90) u124 124),(R u101 Z2317 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z811,Z1712,(R (R Z2461 u64 64) u176 176),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),Z1729,Z2483⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3746,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1020,(R u37 Z1915 37),Z2666⟩,⟨⟨Z512,(R (R Z4025 u26 26) u90 90),Z512,Z512⟩,Z1196,Z2188,Z2815⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1472 u30 30) u157 157),Z2332,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3425,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1765,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z365 71),Z3866,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1072 u69 69),Z2030,(R u37 Z2706 37)⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,Z1225,Z2225,(R Z2857 u103 103)⟩,⟨(R u7 Z722 7),Z1553,Z2353,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z159,Z3505,Z159,Z159⟩,Z926,(R Z1840 u164 164),Z2606⟩,⟨⟨(R Z410 u137 137),Z3963,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u94 Z1110 94),(R u57 Z2067 57),Z2762⟩,⟨⟨Z581,Z4110,Z581,Z581⟩,Z1353,Z2241,(R u57 Z2921 57)⟩,⟨Z764,Z1572,Z2386,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3647,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z968 u67 67),(R u37 Z1885 37),Z2650⟩,⟨⟨Z467,Z3995,Z467,Z467⟩,(R u71 Z1167 71),(R (R Z2141 u58 58) u170 170),Z2783⟩,⟨⟨Z626,Z4152,Z626,Z626⟩,Z1389,(R u37 Z2278 37),(R u121 Z2942 121)⟩,⟨Z790,Z1604,(R Z2432 u103 103),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z853 65),(R Z1737 u33 33),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z337 7),Z3754,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1025,(R u101 Z1936 101),Z2677⟩,⟨⟨Z520,(R (R Z4029 u26 26) u90 90),Z520,Z520⟩,Z1200,(R Z2195 u171 171),(R Z2829 u39 39)⟩,⟨(R u94 Z690 94),(R u94 Z1529 94),Z2339,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3446,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2568⟩,⟨⟨(R u71 Z369 71),(R (R Z3942 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,(R Z2035 u39 39),(R u37 Z2716 37)⟩,⟨⟨Z557,Z4064,Z557,Z557⟩,(R u57 Z1248 57),(R u60 Z2229 60),Z2869⟩,⟨(R u71 Z736 71),Z1557,Z2362,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3545,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),Z1845,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z424 65),Z3972,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1135 7),(R u57 Z2080 57),Z2767⟩,⟨⟨Z594,Z4133,Z594,Z594⟩,(R (R Z1363 u28 28) u155 155),Z2251,(R u57 Z2925 57)⟩,⟨Z770,Z1583,Z2394,(R u128 Z3245 128)⟩⟩,⟨⟨⟨Z284,Z3665,Z284,Z284⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1901 101),Z2654⟩,⟨⟨Z479,Z4005,Z479,Z479⟩,(R u71 Z1175 71),Z2152,Z2791⟩,⟨⟨Z637,Z4158,Z637,Z637⟩,Z1393,(R u37 Z2287 37),(R u121 Z2977 121)⟩,⟨Z797,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2439,(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3384,(R u1 Z36 1),(R u1 Z36 1)⟩,Z868,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z341 7),Z3811,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1049 u5 5),(R u101 Z1940 101),Z2685⟩,⟨⟨Z526,Z4034,Z526,Z526⟩,Z1205,Z2217,Z2834⟩,⟨Z705,(R u94 Z1536 94),Z2343,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3472,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z912 u90 90),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2579⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1088,Z2055,(R u101 Z2736 101)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4075,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u57 Z1254 57),(R u60 Z2233 60),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u71 Z745 71),Z1562,Z2371,(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨⟨Z181,Z3610,Z181,Z181⟩,Z948,Z1861,Z2642⟩,⟨⟨Z444,Z3980,Z444,Z444⟩,(R u7 Z1145 7),(R u121 Z2096 121),Z2771⟩,⟨⟨Z598,Z4138,Z598,Z598⟩,Z1369,Z2258,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z774,Z1590,(R Z2408 u39 39),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3689,(R Z298 u69 69),(R Z298 u69 69)⟩,Z999,(R u37 Z1907 37),(R u60 Z2658 60)⟩,⟨⟨(R Z491 u90 90),Z4011,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1184,Z2164,Z2796⟩,⟨⟨(R Z651 u69 69),Z4164,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1437,(R u101 Z2304 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z802,(R u128 (R u94 Z1636 94) 128),(R (R Z2458 u64 64) u176 176),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3390,(R u1 Z40 1),(R u1 Z40 1)⟩,Z880,Z1758,(R u121 Z2532 121)⟩,⟨⟨(R Z360 u136 136),Z3823,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1058,Z2025,(R Z2694 u124 124)⟩,⟨⟨Z538,Z4053,Z538,Z538⟩,Z1215,Z2221,Z2850⟩,⟨(R u7 Z714 7),(R u94 Z1546 94),Z2347,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,Z919,Z1825,Z2591⟩,⟨⟨(R u1 Z398 1),Z3958,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1099 u150 150),(R Z2059 u103 103),Z2755⟩,⟨⟨Z576,Z4106,Z576,Z576⟩,(R u121 Z1279 121),(R u60 Z2237 60),(R u128 Z2902 128)⟩,⟨(R u71 Z751 71),Z1566,Z2379,Z3225⟩⟩,⟨⟨⟨Z185,Z3635,Z185,Z185⟩,Z958,Z1868,Z2646⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,(R u71 Z1158 71),(R u121 Z2109 121),Z2776⟩,⟨⟨Z609,Z4143,Z609,Z609⟩,Z1384,Z2267,(R u121 Z2934 121)⟩,⟨Z778,Z1595,Z2415,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3701,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1012,(R u37 Z1911 37),(R u60 Z2662 60)⟩,⟨⟨Z499,(R (R Z4017 u26 26) u90 90),Z499,Z499⟩,Z1191,Z2168,Z2807⟩,⟨Z659,(R (R Z1468 u30 30) u157 157),(R u101 Z2320 101),(R u57 Z3010 57)⟩,⟨(R u1 Z814 1),Z1724,Z2465,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z843 65),Z1732,Z2488⟩,⟨⟨Z334,Z3750,Z334,Z334⟩,Z1021,(R Z1931 u166 166),(R u60 Z2667 60)⟩,⟨⟨(R Z514 u3 3),(R (R Z4026 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1197,(R Z2191 u171 171),Z2817⟩,⟨(R (R Z677 u30 30) u142 142),(R Z1473 u157 157),Z2333,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1773,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u71 Z366 71),Z3868,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1073 u69 69),Z2031,(R u37 Z2710 37)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1226,(R u60 Z2226 60),Z2859⟩,⟨(R u7 Z723 7),Z1554,Z2354,Z3158⟩⟩,⟨⟨⟨Z160,Z3506,Z160,Z160⟩,Z935,(R Z1842 u164 164),Z2613⟩,⟨⟨(R u65 Z415 65),Z3964,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u94 Z1119 94),(R u57 Z2070 57),Z2764⟩,⟨⟨Z586,Z4112,Z586,Z586⟩,Z1355,(R u60 Z2242 60),(R u57 Z2922 57)⟩,⟨Z765,Z1577,Z2388,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z267,Z3651,Z267,Z267⟩,Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2651⟩,⟨⟨Z470,(R (R Z3999 u26 26) u90 90),Z470,Z470⟩,(R u71 Z1169 71),(R (R Z2143 u58 58) u170 170),Z2784⟩,⟨⟨Z631,Z4153,Z631,Z631⟩,Z1390,(R u37 Z2281 37),(R u121 Z2943 121)⟩,⟨Z791,Z1606,(R Z2434 u103 103),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1749,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z338 7),Z3756,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1028,(R u101 Z1937 101),Z2679⟩,⟨⟨Z522,(R (R Z4030 u26 26) u90 90),Z522,Z522⟩,Z1201,Z2201,(R Z2830 u39 39)⟩,⟨(R u94 Z694 94),(R u94 Z1530 94),Z2340,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3449,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1799,Z2573⟩,⟨⟨(R u71 Z370 71),Z3943,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1077,Z2051,(R Z2722 u181 181)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4067,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u57 Z1250 57),Z2230,Z2875⟩,⟨(R u71 Z739 71),Z1558,Z2366,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3548,(R Z164 u3 3),(R Z164 u3 3)⟩,Z944,Z1846,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z430 65),Z3976,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1137 7),(R u57 Z2083 57),Z2768⟩,⟨⟨Z595,Z4134,Z595,Z595⟩,(R (R Z1364 u28 28) u155 155),Z2253,(R u57 Z2926 57)⟩,⟨Z771,Z1584,Z2401,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z285,Z3666,Z285,Z285⟩,(R (R Z994 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2655 60)⟩,⟨⟨Z481,Z4008,Z481,Z481⟩,Z1177,Z2154,Z2792⟩,⟨⟨Z638,Z4160,Z638,Z638⟩,Z1425,(R u37 Z2290 37),(R u121 Z2978 121)⟩,⟨Z799,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2444,(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,Z871,Z1753,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z342 7),Z3816,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1050,Z2011,Z2686⟩,⟨⟨Z529,Z4035,Z529,Z529⟩,Z1206,Z2218,Z2837⟩,⟨(R u7 Z707 7),(R u94 Z1540 94),Z2344,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3475,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z915 u90 90),Z1818,Z2588⟩,⟨⟨(R u1 Z392 1),Z3952,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1089,Z2056,(R Z2748 u125 125)⟩,⟨⟨Z573,Z4077,Z573,Z573⟩,(R u121 Z1274 121),Z2234,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u71 Z746 71),Z1563,Z2372,(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨⟨Z182,Z3613,Z182,Z182⟩,Z950,Z1865,Z2643⟩,⟨⟨Z447,(R (R Z3981 u26 26) u90 90),Z447,Z447⟩,(R u7 Z1146 7),(R u121 Z2100 121),Z2772⟩,⟨⟨Z599,Z4139,Z599,Z599⟩,Z1378,Z2260,(R u121 Z2930 121)⟩,⟨Z775,Z1591,Z2409,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3690,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1003,(R u37 Z1908 37),Z2659⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,Z1186,Z2165,Z2797⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,(R (R Z1442 u90 90) u124 124),(R u101 Z2307 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z803,(R u128 Z1641 128),(R (R Z2459 u64 64) u176 176),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3413,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,(R Z1760 u97 97),Z2541⟩,⟨⟨(R u71 Z361 71),Z3824,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1060,Z2026,(R Z2698 u124 124)⟩,⟨⟨(R Z540 u67 67),Z4056,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1219,Z2222,(R Z2853 u103 103)⟩,⟨(R u7 Z716 7),(R u94 (R Z1547 u90 90) 94),Z2348,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z155,Z3495,Z155,Z155⟩,Z921,Z1830,Z2592⟩,⟨⟨(R u1 Z401 1),Z3959,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1100 u30 30) u150 150),(R Z2060 u103 103),Z2757⟩,⟨⟨Z577,Z4107,Z577,Z577⟩,(R u121 Z1280 121),Z2238,Z2908⟩,⟨Z758,Z1568,Z2382,Z3226⟩⟩,⟨⟨⟨Z186,Z3639,Z186,Z186⟩,Z961,Z1869,Z2647⟩,⟨⟨Z458,Z3990,Z458,Z458⟩,(R u71 Z1161 71),Z2117,Z2778⟩,⟨⟨(R Z620 u5 5),Z4145,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1385,(R Z2270 u124 124),(R u121 Z2936 121)⟩,⟨Z780,Z1597,Z2418,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3704,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1017,(R u37 Z1912 37),Z2663⟩,⟨⟨Z500,(R (R Z4018 u26 26) u90 90),Z500,Z500⟩,Z1193,Z2169,Z2808⟩,⟨Z665,(R (R Z1469 u30 30) u157 157),(R Z2325 u125 125),(R u57 Z3011 57)⟩,⟨(R u1 Z823 1),Z1726,(R u128 Z2469 128),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3353,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z845 65),(R Z1734 u33 33),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z335 7),Z3752,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1022,(R u101 Z1933 101),Z2674⟩,⟨⟨(R Z515 u3 3),(R (R Z4027 u26 26) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1198,(R Z2193 u171 171),Z2821⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1499 u125 125),Z2335,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3430,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z367 71),Z3940,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1074 u69 69),(R Z2033 u39 39),(R u37 Z2712 37)⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,Z1227,Z2227,Z2862⟩,⟨(R u7 Z725 7),Z1555,Z2356,Z3166⟩⟩,⟨⟨⟨Z161,Z3519,Z161,Z161⟩,(R Z938 u3 3),(R Z1843 u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u65 Z421 65),Z3968,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1125,(R u57 Z2074 57),Z2765⟩,⟨⟨Z587,Z4113,Z587,Z587⟩,Z1358,(R u60 Z2243 60),(R u57 Z2923 57)⟩,⟨Z768,Z1579,Z2389,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3661,(R Z269 u5 5),(R Z269 u5 5)⟩,Z971,(R u101 Z1891 101),(R u60 Z2652 60)⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,(R u71 Z1172 71),Z2145,Z2786⟩,⟨⟨Z632,Z4154,Z632,Z632⟩,Z1391,(R u37 Z2284 37),(R u121 Z2944 121)⟩,⟨Z795,Z1614,Z2435,(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3380,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,Z1750,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z339 7),Z3757,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,(R u101 Z1938 101),Z2680⟩,⟨⟨Z523,(R (R Z4032 u26 26) u90 90),Z523,Z523⟩,Z1202,Z2207,(R Z2832 u39 39)⟩,⟨(R u94 Z697 94),(R u94 Z1534 94),Z2341,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3469,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2577⟩,⟨⟨Z386,Z3945,Z386,Z386⟩,Z1080,Z2052,(R u101 Z2729 101)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4071,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u57 Z1251 57),(R u60 Z2231 60),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u71 Z740 71),Z1559,Z2367,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨Z178,Z3550,Z178,Z178⟩,Z945,Z1848,(R Z2620 u179 179)⟩,⟨⟨Z436,Z3978,Z436,Z436⟩,(R u7 Z1139 7),(R Z2086 u33 33),Z2769⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,(R (R Z1365 u28 28) u155 155),Z2254,(R u57 Z2927 57)⟩,⟨Z772,Z1585,(R Z2404 u39 39),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3668,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z995 u28 28) u148 148),Z1905,(R u60 Z2656 60)⟩,⟨⟨Z484,Z4009,Z484,Z484⟩,Z1182,Z2158,Z2793⟩,⟨⟨Z644,Z4161,Z644,Z644⟩,Z1426,(R u37 Z2291 37),(R u121 Z2980 121)⟩,⟨Z800,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2450,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3386,(R u1 Z38 1),(R u1 Z38 1)⟩,Z876,Z1754,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z343 7),Z3820,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,Z2022,Z2689⟩,⟨⟨Z531,Z4048,Z531,Z531⟩,Z1209,Z2219,Z2839⟩,⟨(R u7 Z710 7),(R u94 Z1541 94),Z2345,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z916 u90 90),Z1819,Z2589⟩,⟨⟨(R u1 Z395 1),Z3953,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1097 u30 30) u150 150),Z2057,Z2753⟩,⟨⟨Z574,Z4078,Z574,Z574⟩,(R u121 Z1276 121),(R u60 Z2235 60),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u71 Z748 71),Z1564,Z2373,(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨⟨Z183,Z3632,Z183,Z183⟩,Z952,Z1866,Z2644⟩,⟨⟨Z451,Z3983,Z451,Z451⟩,(R u7 Z1148 7),(R u121 Z2102 121),Z2773⟩,⟨⟨Z602,Z4140,Z602,Z602⟩,Z1379,Z2262,(R u121 Z2932 121)⟩,⟨Z776,Z1592,Z2411,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3691,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1006,(R u37 Z1909 37),Z2660⟩,⟨⟨Z496,Z4013,Z496,Z496⟩,Z1187,Z2166,Z2798⟩,⟨Z653,(R (R Z1443 u90 90) u124 124),(R u101 Z2313 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z808,(R u128 (R u94 Z1647 94) 128),(R (R Z2460 u64 64) u176 176),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3415,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z885 u26 26),(R Z1761 u97 97),Z2551⟩,⟨⟨(R u71 Z362 71),Z3825,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1062,Z2028,Z2700⟩,⟨⟨(R Z541 u67 67),Z4057,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1220,Z2223,(R Z2855 u103 103)⟩,⟨(R u7 Z719 7),(R u94 (R Z1548 u90 90) 94),Z2349,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z157,Z3500,Z157,Z157⟩,Z922,Z1831,Z2593⟩,⟨⟨(R u1 Z402 1),Z3960,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1102 u30 30) u150 150),(R Z2061 u103 103),Z2758⟩,⟨⟨Z578,Z4108,Z578,Z578⟩,(R Z1282 u90 90),(R u60 Z2239 60),(R u57 Z2919 57)⟩,⟨Z761,Z1569,Z2383,Z3231⟩⟩,⟨⟨⟨Z187,Z3644,Z187,Z187⟩,(R Z964 u67 67),Z1870,Z2648⟩,⟨⟨(R Z461 u26 26),Z3991,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1163 71),(R (R Z2138 u58 58) u170 170),Z2780⟩,⟨⟨(R Z621 u5 5),Z4146,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1387,(R Z2274 u124 124),(R u121 Z2937 121)⟩,⟨Z782,Z1598,Z2420,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3742,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1018,(R u37 Z1913 37),(R u60 Z2664 60)⟩,⟨⟨Z503,(R (R Z4019 u26 26) u90 90),Z503,Z503⟩,Z1194,Z2170,Z2811⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1470 u30 30) u157 157),Z2329,(R u57 Z3012 57)⟩,⟨(R u1 Z825 1),Z1727,(R u128 Z2475 128),Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479468 ok2479468)
