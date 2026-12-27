import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12886007872) (lf 286739) (lf 286739)) (lf 10846928735012479320070) (lf 1925325) (lf 132507192090855)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 6376054807) (lf 7986667575)) (node (node (lf 84023517438318590189256710) (lf 138551351017536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124557991190806554) (lf 1843297) (lf 1157564759124345024)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 9371810785588483047582) (lf 7584161893) (lf 3195211))) (node (node (node (lf 10000343173) (lf 16912449543) (lf 10000343173) (lf 10000343173)) (lf 1044931881714614408) (lf 15906480269) (lf 62129856716849)) (node (node (lf 14027202705) (lf 13893009460) (lf 14027202705) (lf 14027202705)) (lf 16174817457) (lf 712777) (lf 17114833147)) (node (node (lf 10805780629) (lf 16913031292) (lf 10805780629) (lf 10805780629)) (lf 8389140539) (lf 15369789603) (lf 3211529)) (node (lf 106113677893785) (lf 1728707) (lf 109412288176133265261609002) (lf 3375461))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 123709085556937) (lf 9445818463007429755056)) (node (node (lf 46731190509587) (lf 117659958689846) (lf 46731190509587) (lf 46731190509587)) (lf 12550824099) (lf 16846119067) (lf 17181942010)) (node (node (lf 6241361947) (lf 15033172047) (lf 6241361947) (lf 6241361947)) (lf 11658630516849915559964) (lf 1062977070778040484) (lf 3277089)) (node (lf 11476983971) (lf 117111747289221) (lf 68727060930605) (lf 3375481))) (node (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 14698586323) (lf 2056403)) (node (node (lf 117108257235077) (lf 125356808634426) (lf 117108257235077) (lf 117108257235077)) (lf 11437512784544503480342) (lf 69825364451359) (lf 9445881521099734106302)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 131407143526567) (lf 3522871)) (node (lf 125906229436579) (lf 110514274869385) (lf 139104127590573) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 1105999) (lf 1335429) (lf 1335429)) (lf 15503581351) (lf 1925315) (lf 132507192058031)) (node (node (lf 927837191354318982) (lf 125355869110316) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 135804116066455) (lf 16577781975)) (node (node (lf 118208171548823) (lf 1695939) (lf 118208171548823) (lf 118208171548823)) (lf 138001528610971) (lf 140752589668560) (lf 3162371)) (node (node (lf 35736342732825) (lf 139653412798566) (lf 35736342732825) (lf 35736342732825)) (lf 4362477601) (lf 132506789404901) (lf 3244369))) (node (node (node (lf 11074183301) (lf 94568200896536) (lf 11074183301) (lf 11074183301)) (lf 129204227498147) (lf 647239) (lf 13577312605488242360368)) (node (node (lf 5570224147) (lf 125356405981236) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 696393) (lf 17114816747)) (node (node (lf 102815008792731) (lf 116561655005256) (lf 102815008792731) (lf 102815008792731)) (lf 8389091373) (lf 8634112179769926238370) (lf 3260687)) (node (lf 123708011454621) (lf 55531042054213) (lf 15906726059) (lf 3359079))) (node (node (node (lf 110511187370117) (lf 138548666662936) (lf 110511187370117) (lf 110511187370117)) (lf 130303739125925) (lf 132505178579089) (lf 1007715)) (node (node (lf 46732801155093) (lf 131953610063926) (lf 46732801155093) (lf 46732801155093)) (lf 3557072917) (lf 51133398294557) (lf 69826438225983)) (node (node (lf 88521223397517) (lf 15435874383) (lf 88521223397517) (lf 88521223397517)) (lf 35738356211759) (lf 1062977070777794724) (lf 3309861)) (node (lf 1351717) (lf 8412634141899923931268) (lf 139104396091627) (lf 3473785))) (node (node (node (lf 385041) (lf 126454307012636) (lf 385041) (lf 385041)) (lf 7449600047) (lf 14698569875) (lf 1728691)) (node (node (lf 117110136348821) (lf 139650460008506) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 140202833862875) (lf 9408965512754617893054)) (node (node (lf 86441664369572614550798358) (lf 125358687682646) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117039) (lf 9076870068535266394310) (lf 3350935)) (node (lf 12148056197) (lf 8560226109437932765320) (lf 9298240007368016167084) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 14362001415) (lf 1335443) (lf 1335443)) (lf 11208532105) (lf 5436448837) (lf 140203773485231)) (node (node (lf 9731940489) (lf 139649520484396) (lf 9731940489) (lf 9731940489)) (lf 16174686383) (lf 1108003719927611542) (lf 25233899624)) (node (node (lf 6715326495144419672198) (lf 14362894422) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1126004372998078634) (lf 1153045214564843680) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 17248559295) (lf 16175145191) (lf 3391829))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 1695943) (lf 141303419347177)) (node (node (lf 12013707411) (lf 139650057355316) (lf 12013707411) (lf 12013707411)) (lf 3959840803) (lf 598041) (lf 16846119099)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 8389140533) (lf 59930162274341) (lf 3178773)) (node (lf 123708011454609) (lf 97926090784102505085681668) (lf 9224444023324234498218) (lf 3285391))) (node (node (node (lf 13490069641) (lf 100066027552796) (lf 13490069641) (lf 13490069641)) (lf 792728653582860428) (lf 132506252353681) (lf 811059)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 12148056213) (lf 68725718556749) (lf 14093884496544365527102)) (node (node (lf 87971467575436) (lf 16912449615) (lf 87971467575436) (lf 87971467575436)) (lf 69823350956063) (lf 108203214782563847118798886) (lf 3244331)) (node (lf 55528357404677) (lf 98530627489893313900199942) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 647199) (lf 98967589650476) (lf 647199) (lf 647199)) (lf 12819226795) (lf 14295908548) (lf 974951)) (node (node (lf 7822230218758660702340) (lf 12885549120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1581239) (lf 140202833862815) (lf 141304358904033)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 140200551866551) (lf 9076870068535266164902) (lf 3547567)) (node (lf 125906229502117) (lf 647245) (lf 9298240007367613317292) (lf 11543830572)))) (node (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (lf 1908903) (lf 14027432133) (lf 9372026984762097385646)) (node (node (lf 10805715081) (lf 12080144436) (lf 10805715081) (lf 10805715081)) (lf 106114751766673) (lf 712789) (lf 8389615707)) (node (node (lf 1253401) (lf 15302418532) (lf 1253401) (lf 1253401)) (lf 9224227823600260169882) (lf 7181475939) (lf 3350935)) (node (lf 106113677910169) (lf 680003) (lf 15638241481) (lf 3244383))) (node (node (node (lf 1122439) (lf 10201194520) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 62128917192781) (lf 9445818464107210014896)) (node (node (lf 14161240211) (lf 109963377180726) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 837756402579759250) (lf 14227767375) (lf 837756402579759250) (lf 837756402579759250)) (lf 3557138461) (lf 13134568226422339960868) (lf 3359007)) (node (lf 2617548835) (lf 125908377215173) (lf 68726792478821) (lf 3482023))) (node (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (lf 1062944631225090188) (lf 6107603027) (lf 2023651)) (node (node (lf 117110136283283) (lf 13893058618) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579116744491030) (lf 69825498701915) (lf 141304358756543)) (node (node (lf 2214846487) (lf 117661971955796) (lf 2214846487) (lf 2214846487)) (lf 69823216705567) (lf 128108608643271) (lf 3391797)) (node (lf 12148056227) (lf 8486466157489704943750) (lf 139104396091597) (lf 3359103))) (node (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 14295793812) (lf 8523800663)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 1482905) (lf 8265145767599913156766) (lf 141304224686273)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 7047274597) (lf 3227975)) (node (lf 1368103) (lf 12175328519692063703106) (lf 62129856897071) (lf 12214919222))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597575) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 1794255) (lf 140203907735787)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 62125695672337) (lf 52232641372183) (lf 17114783975)) (node (node (lf 87421443301523) (lf 139650862661696) (lf 87421443301523) (lf 87421443301523)) (lf 105015911276715) (lf 6510338141) (lf 1157564759124213952)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 9371806279240076607646) (lf 62129454227529) (lf 3244363))) (node (node (node (lf 13221568645) (lf 16912539772) (lf 13221568645) (lf 13221568645)) (lf 10994520702001000833058) (lf 1062963875027648652) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 116560312827956) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16174686353) (lf 712729) (lf 16980599019)) (node (node (lf 10268876937) (lf 17047249022) (lf 10268876937) (lf 10268876937)) (lf 3959857197) (lf 15772475619) (lf 3162383)) (node (lf 123705863938201) (lf 1859779) (lf 16040960235) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 125354526933016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318390292621) (lf 132505178579145) (lf 1007735)) (node (node (lf 46732801122323) (lf 123157516910646) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 1126021967331868826) (lf 16980590828)) (node (node (lf 2214830101) (lf 15034081376) (lf 2214830101) (lf 2214830101)) (lf 1564735) (lf 8707908163813707907236) (lf 3326241)) (node (lf 12013887651) (lf 125908377182341) (lf 62129722466349) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 14295916691) (lf 2056371)) (node (node (lf 117110136316053) (lf 126456320278586) (lf 117110136316053) (lf 117110136316053)) (lf 12819292311) (lf 69825364418591) (lf 9445881521099733975230)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 127008828350631) (lf 3359035)) (node (lf 12148121765) (lf 114912455614601) (lf 130307497500845) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1695879) (lf 1597573) (lf 1597573)) (lf 15503646887) (lf 1925339) (lf 140203907735727)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 1108007568553951430) (lf 16577781943)) (node (node (lf 118209782161559) (lf 14227767363) (lf 118209782161559) (lf 118209782161559)) (lf 102816351084699) (lf 123709957996704) (lf 3187075)) (node (node (lf 35736342732817) (lf 138554572243056) (lf 35736342732817) (lf 35736342732817)) (lf 1441187619047604256) (lf 128108608659657) (lf 3260753))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 778319) (lf 13577312604388730732592)) (node (node (lf 82814444134824463330082835) (lf 126455917625396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 696345) (lf 17114816731)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 8389091357) (lf 1876069) (lf 3293455)) (node (lf 106113677861009) (lf 55530236715013) (lf 16846282987) (lf 3359083))) (node (node (node (lf 13490004101) (lf 139648178307096) (lf 13490004101) (lf 13490004101)) (lf 130303739125901) (lf 132506252353737) (lf 1007699)) (node (node (lf 46731190509573) (lf 138550679928886) (lf 46731190509573) (lf 46731190509573)) (lf 1387137825643986964) (lf 68725987057749) (lf 14093884496544902529118)) (node (node (lf 86322065875085) (lf 15436734566) (lf 86322065875085) (lf 86322065875085)) (lf 35738356211743) (lf 1892455) (lf 3211559)) (node (lf 55528357404707) (lf 8412670172895966150788) (lf 132507057873069) (lf 3539321))) (node (node (node (lf 647185) (lf 131951865233436) (lf 647185) (lf 647185)) (lf 12819243183) (lf 1744981) (lf 1126035161941164210)) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (lf 12953510069) (lf 123710025195679) (lf 141304359002353)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (lf 140200686117023) (lf 9076870068535266394278) (lf 3375425)) (node (lf 15369412773) (lf 1044945627757707400) (lf 8855504637150434525356) (lf 10469212167)))) (node (node (node (node (lf 1597587) (lf 14362402902) (lf 1597587) (lf 1597587)) (lf 1450151) (lf 7315529805) (lf 140203773452463)) (node (node (lf 10805715085) (lf 100067638165556) (lf 10805715085) (lf 10805715085)) (lf 12953460909) (lf 1108007568553853078) (lf 2056315)) (node (node (lf 7895918115861830975622) (lf 15033172035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1126004372998078618) (lf 140752589553824) (lf 3260675)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 15638257865) (lf 3490135))) (node (node (node (lf 188423) (lf 10201096216) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 1827023) (lf 141303419314385)) (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 1794139) (lf 2072701)) (node (node (lf 102815008776339) (lf 131954818023496) (lf 102815008776339) (lf 102815008776339)) (lf 4362444829) (lf 13134568226422340206660) (lf 3277079)) (node (lf 7084274890716363292816) (lf 117111747322053) (lf 1941613) (lf 3375473))) (node (node (node (lf 13490135177) (lf 102265050841116) (lf 13490135177) (lf 13490135177)) (lf 1062946280693907620) (lf 8855378520966094717072) (lf 679987)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 99517749035156) (lf 51132995575837) (lf 14093884494345342271550)) (node (node (lf 86321998758028) (lf 16913129596) (lf 86321998758028) (lf 86321998758028)) (lf 34638576148511) (lf 108203214755541699262988326) (lf 3178801)) (node (lf 55528894275589) (lf 127008023060679) (lf 139104396091621) (lf 3391869))) (node (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (lf 16040452267) (lf 14295908500) (lf 974935)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 1499289) (lf 140202699612375) (lf 141304358904001)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 9076870067985174806694) (lf 3178821)) (node (lf 125905692565637) (lf 745551) (lf 1957999) (lf 12080021511)))) (node (node (node (node (lf 4630683653) (lf 15301927012) (lf 4630683653) (lf 4630683653)) (lf 1450149) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 14026940553) (lf 13087703092) (lf 14026940553) (lf 14026940553)) (lf 132504104607917) (lf 6510272585) (lf 8523833451)) (node (node (lf 10330320810210796666888) (lf 15436636262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362559541) (lf 6778806307) (lf 3416479)) (node (lf 123705863954585) (lf 811075) (lf 16175145161) (lf 3318163))) (node (node (node (lf 1237127) (lf 13892780056) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 62128917192777) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 12214460470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 16846151899) (lf 141304224768237)) (node (node (lf 981871590655615122) (lf 14228774996) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389042221) (lf 130307766132901) (lf 3522847)) (node (lf 2885984291) (lf 117111478853765) (lf 68727060930661) (lf 3359091))) (node (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693858444) (lf 5704933395) (lf 2023635)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 11437512784544503578662) (lf 69825498701911) (lf 140204578824415)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 69823216672815) (lf 131407277777095) (lf 3522869)) (node (lf 15369281699) (lf 1646665) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 1761367) (lf 8523800631)) (node (node (lf 30238650327059) (lf 125357211287616) (lf 30238650327059) (lf 30238650327059)) (lf 1581209) (lf 9371954918371161129118) (lf 141304224555201)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (lf 7084410014100092207262) (lf 57731273498697) (lf 3293511)) (node (lf 30239724199971) (lf 1695949) (lf 69826572574767) (lf 12482723847))))) (node (node (node (node (node (lf 1106053) (lf 13422878792) (lf 1106053) (lf 1106053)) (lf 11745419427) (lf 1925327) (lf 132507192090799)) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 62126769446929) (lf 103367511432038389123694614) (lf 17114783959)) (node (node (lf 100615582834835) (lf 13423370312) (lf 100615582834835) (lf 100615582834835)) (lf 105015911276699) (lf 141302345490641) (lf 1157564758318907584)) (node (node (lf 53328528793625) (lf 131956831289446) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 7047258185) (lf 3260747))) (node (node (node (lf 10000375941) (lf 17046757502) (lf 10000375941) (lf 10000375941)) (lf 102816082665643) (lf 1695823) (lf 13577312605488510992464)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 6510256201) (lf 16980599003)) (node (node (lf 720660063086346376) (lf 13422420040) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959857181) (lf 15504007331) (lf 3211535)) (node (lf 106113677893777) (lf 1613893) (lf 15906726115) (lf 3424613))) (node (node (node (lf 9731907717) (lf 126454038577176) (lf 9731907717) (lf 9731907717)) (lf 130304007577771) (lf 132506252353741) (lf 974947)) (node (node (lf 29139004497941) (lf 125356540198966) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 68725987057755) (lf 17181941996)) (node (node (lf 6241394717) (lf 15301640271) (lf 6241394717) (lf 6241394717)) (lf 35738356244535) (lf 1044961022799544484) (lf 3178789)) (node (lf 15235113123) (lf 8412670172896167502018) (lf 68726792429645) (lf 3424633))) (node (node (node (lf 918820095555379332) (lf 123155772080156) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243495) (lf 14698602707) (lf 1859795)) (node (node (lf 99516339626117) (lf 131953878499386) (lf 99516339626117) (lf 99516339626117)) (lf 16577454263) (lf 105784551419033653416149022) (lf 9445881521099197104318)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 135805726941383) (lf 3244349)) (node (lf 11611185285) (lf 1044949476249747652) (lf 139104127393965) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 14227767303) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 5436088337) (lf 131952938975276) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 999917328870719638) (lf 16577650871)) (node (node (lf 118209782145171) (lf 14228676692) (lf 118209782145171) (lf 118209782145171)) (lf 138001260044443) (lf 140752589668512) (lf 3195139)) (node (node (lf 35736342700049) (lf 139654083887216) (lf 35736342700049) (lf 35736342700049)) (lf 12953575601) (lf 15638257893) (lf 3342673))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 909391) (lf 141303419363565)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 794697) (lf 17114816699)) (node (node (lf 102814874558611) (lf 123158724870216) (lf 102814874558611) (lf 102814874558611)) (lf 4362510381) (lf 59930162520133) (lf 3326223)) (node (lf 123705863905425) (lf 55531042086981) (lf 16040943787) (lf 3391851))) (node (node (node (lf 10268844169) (lf 94568469331996) (lf 10268844169) (lf 10268844169)) (lf 130304007577741) (lf 123709085524113) (lf 1007667)) (node (node (lf 46732801187861) (lf 139650191573046) (lf 46732801187861) (lf 46732801187861)) (lf 12148170917) (lf 68725987057741) (lf 14093884496544902529086)) (node (node (lf 720662262378037388) (lf 16107044943) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956087) (lf 61029808365607) (lf 3227943)) (node (lf 55528894275619) (lf 1630279) (lf 139104127639781) (lf 3187075))) (node (node (node (lf 253959) (lf 138548935098396) (lf 253959) (lf 253959)) (lf 16040468655) (lf 12544200348022960848916) (lf 2023543)) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499317) (lf 140202833862871) (lf 141304359002337)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 8781695141208057757862) (lf 3440961)) (node (lf 15369281669) (lf 1044949476249747592) (lf 9298240007368015970476) (lf 10470088732)))) (node (node (node (node (lf 1597603) (lf 15033171975) (lf 1597603) (lf 1597603)) (lf 11879637129) (lf 6241755205) (lf 8855513644349823500462)) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (lf 11879686289) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1126004372998013082) (lf 1859683) (lf 3285391)) (node (lf 106113677910173) (lf 565315) (lf 132506789388489) (lf 3277149))) (node (node (node (lf 319495) (lf 13087473688) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 1958095) (lf 141303419314353)) (node (node (lf 12013723795) (lf 105565330604086) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 6376104027) (lf 8389615725)) (node (node (lf 120409073901723) (lf 138551887888456) (lf 120409073901723) (lf 120409073901723)) (lf 8389140525) (lf 13134568226422340206628) (lf 3522841)) (node (lf 8265006124671624741008) (lf 125907840344261) (lf 62129722712165) (lf 3441009))) (node (node (node (lf 7379382255801213173892) (lf 105563585773596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 13651140118577370775602)) (node (node (lf 99516339626131) (lf 109963645616186) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 105180088500219139439820828) (lf 141304358953151)) (node (node (lf 87971467526284) (lf 17046683727) (lf 87971467526284) (lf 87971467526284)) (lf 69823216705591) (lf 108203214782563297027211302) (lf 3326257)) (node (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 132507057823949) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 102266124582956) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 117112082825364) (lf 974903)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 1581237) (lf 140202699612319) (lf 141304358772929)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 1908841) (lf 3195205)) (node (lf 125906229436549) (lf 876623) (lf 69826572574827) (lf 12080701492)))) (node (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (lf 1908901) (lf 15906480325) (lf 1974385)) (node (node (lf 11879587985) (lf 109963242962996) (lf 11879587985) (lf 11879587985)) (lf 132503030833297) (lf 794711) (lf 8523833435)) (node (node (lf 88520954929301) (lf 16107724912) (lf 88520954929301) (lf 88520954929301)) (lf 4362559533) (lf 15504023779) (lf 3449251)) (node (lf 123708011454623) (lf 1614019) (lf 7449960547) (lf 3342687))) (node (node (node (lf 1368199) (lf 116558433779736) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 62128917192721) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 13893025846) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 14967070875) (lf 140754468946156)) (node (node (lf 981886983952621714) (lf 14362001487) (lf 981886983952621714) (lf 981886983952621714)) (lf 8389042205) (lf 130307497435301) (lf 3178785)) (node (lf 11208532131) (lf 125907571875973) (lf 62129722662989) (lf 3391859))) (node (node (node (lf 112711552868493) (lf 10469629980) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 11437512784544503578646) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (lf 69823216672799) (lf 131407277777063) (lf 3359031)) (node (lf 99517413499043) (lf 114912455614661) (lf 132507057627309) (lf 3408255))) (node (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 6376054867) (lf 7986798679)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 105565331554456) (lf 9371954918370892693662) (lf 141303419248833)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 9371810785588751548590) (lf 7584161895) (lf 3342663)) (node (lf 56628540137507) (lf 1679555) (lf 69826438324327) (lf 12483354682))))) (node (node (node (node (node (lf 1204357) (lf 1695751) (lf 1204357) (lf 1204357)) (lf 15503515811) (lf 1794243) (lf 140203907735783)) (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 11215908654132681342992) (lf 122609976533143) (lf 17114783927)) (node (node (lf 118207768879251) (lf 1597519) (lf 118207768879251) (lf 118207768879251)) (lf 105015911211163) (lf 141302345490593) (lf 1157563658807279808)) (node (node (lf 18143888220177) (lf 138553901154406) (lf 18143888220177) (lf 18143888220177)) (lf 4362592305) (lf 7584161865) (lf 3342667))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 663631) (lf 13577312605488510992432)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 794709) (lf 16980598971)) (node (node (lf 10404368998033204142098) (lf 13893173320) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389091381) (lf 15772442787) (lf 3244303)) (node (lf 123705863938193) (lf 55530505183301) (lf 16846266603) (lf 3457381))) (node (node (node (lf 10268778629) (lf 131951596797976) (lf 10268778629) (lf 10268778629)) (lf 95119232770189) (lf 123709085556881) (lf 974899)) (node (node (lf 29138736029701) (lf 126456051843126) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 68725718605909) (lf 2089087)) (node (node (lf 88521223397525) (lf 15302516836) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956091) (lf 1062975421309026468) (lf 3227941)) (node (lf 8338730055520019054755) (lf 7822338331541218279556) (lf 132507057873125) (lf 3449251))) (node (node (node (lf 918828891648401540) (lf 125354795368476) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 14430134419) (lf 1859763)) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (lf 105015642742935) (lf 123710025195735) (lf 9445881518900173848766)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 140200686117047) (lf 131407143297191) (lf 3277117)) (node (lf 15369347237) (lf 936859236700815496) (lf 9298240007368016167116) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 1679437) (lf 131407411994799)) (node (node (lf 5436219409) (lf 138550008840236) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 1108007568553951382) (lf 974953)) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (lf 855786745484361882) (lf 1153045214564843680) (lf 3227907)) (node (node (lf 53330676293657) (lf 139654889193596) (lf 53330676293657) (lf 53330676293657)) (lf 12953575585) (lf 132506789404873) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 102264782405656) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 129204361715875) (lf 1712335) (lf 132507192107217)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 794649) (lf 16846250171)) (node (node (lf 120407060603027) (lf 125357748158536) (lf 120407060603027) (lf 120407060603027)) (lf 4362510365) (lf 55531981545509) (lf 3391763)) (node (lf 123708011454617) (lf 55531042021381) (lf 15772442795) (lf 3162479))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 132505178546321) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 105565599039546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170901) (lf 68725987057693) (lf 14093884496544902398014)) (node (node (lf 87971467575444) (lf 16107823216) (lf 87971467575444) (lf 87971467575444)) (lf 69823350956079) (lf 108203214782563847118798918) (lf 3309863)) (node (lf 55528894341157) (lf 56630687899719) (lf 130307900350637) (lf 3219847))) (node (node (node (lf 385055) (lf 139648446742556) (lf 385055) (lf 385055)) (lf 11745452199) (lf 117112149942421) (lf 1040503)) (node (node (lf 7822122132367603810436) (lf 109964048269376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405017) (lf 123710025162911) (lf 141304359002305)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 9076843046387410583718) (lf 3522881)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 9298226494919463764140) (lf 11543085063)))) (node (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368201) (lf 7315628109) (lf 9372026984762365821102)) (node (node (lf 14026940557) (lf 105565196386356) (lf 14026940557) (lf 14026940557)) (lf 16174686381) (lf 6510272597) (lf 8389615723)) (node (node (lf 7896026205551422750854) (lf 15301640259) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126002723126591642) (lf 6913040483) (lf 3293443)) (node (lf 123705863954589) (lf 581699) (lf 16175145189) (lf 3211615))) (node (node (node (lf 581639) (lf 109961363914776) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 1712209) (lf 9445818464107210014928)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 6376087635) (lf 8389501021)) (node (node (lf 120409073868947) (lf 139651399532616) (lf 120409073868947) (lf 120409073868947)) (lf 8389140509) (lf 13134550210374361710628) (lf 3195163)) (node (lf 1335331) (lf 112713432342661) (lf 62129722712109) (lf 3457393))) (node (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 1062946280693907596) (lf 5839167571) (lf 2056439)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 1826911) (lf 141304358887647)) (node (node (lf 1302559) (lf 17047347326) (lf 1302559) (lf 1302559)) (lf 69823216705583) (lf 131407277777123) (lf 3375413)) (node (lf 11611185315) (lf 8486430125394151096454) (lf 132507057823917) (lf 3441021))) (node (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 16040452263) (lf 117112082825364) (lf 8523800679)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 12953493657) (lf 140202699579551) (lf 141304224686305)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 140200551833775) (lf 62129454243941) (lf 3227973)) (node (lf 8412526040113556504708) (lf 745539) (lf 69826572574823) (lf 12214255623)))) (node (node (node (node (lf 9463472261) (lf 16107233392) (lf 9463472261) (lf 9463472261)) (lf 1908913) (lf 13758931085) (lf 62129856946225)) (node (node (lf 14027071633) (lf 12080242740) (lf 14027071633) (lf 14027071633)) (lf 12953460881) (lf 6510272537) (lf 8523833403)) (node (node (lf 10805780631) (lf 16912449603) (lf 10805780631) (lf 10805780631)) (lf 4362559517) (lf 15772459235) (lf 3547567)) (node (lf 88521223381137) (lf 1630403) (lf 7449960491) (lf 3514795))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 101553310987325458780586000) (lf 9445818464106941382832)) (node (node (lf 29138736029715) (lf 116560447045686) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 14698569883) (lf 140754468946156)) (node (node (lf 1286173) (lf 14362992726) (lf 1286173) (lf 1286173)) (lf 8388976669) (lf 1062977070778040516) (lf 3211553)) (node (lf 11476967587) (lf 125908377247941) (lf 62129722662957) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 3288719399) (lf 14430150867) (lf 2056419)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 11437512780695877238806) (lf 69825364451415) (lf 9445881521099734106334)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 106115691405495) (lf 131407143526599) (lf 3424567)) (node (lf 125905692565667) (lf 128106595147973) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 6376054855) (lf 7986798647)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 9371950412022486253726) (lf 1157564759124345056)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 9371810785588751548574) (lf 7047274569) (lf 3162443)) (node (lf 56628540203047) (lf 1794253) (lf 110621361574202983892762670) (lf 12885426183))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb74153847301c6213a580c8590fda081c57fcafd002d269e4d38afd81a611ca4d3c60110b21fb400b82070ad619744d386370c761bdc37e829710da215419a884c934f21643f685a90b92172c0e3886d109a269c5764afb8cb619942318461002e103410386010ad52be628e83b90a7e17542e3840d15ef11842384aeb90ca15d442f88590fda21a42be857910d6219c2258aeb10c60f6424c83e507722182575c8650afa21ac225857910ce15d442f88590fda2ba443084ab104e014c1f783b5077a2bac332846508ce103400b85c715e7076c2a04aeb8aea2194225805307de0ef41da885910be1fb45798aea95eb0cc442a4af38cb2148428f8017081a041c273848e95d715d45754af185220222577c2f90662213a575caeb0ba6175c436884d05f22bb619d884e95d715040f581e7109e2134575833b10d92bae432844b0dee086c3204ae988be2652573c5c715cb147c29f4ae195a221643f684ad10b6129c257849d10c2209c431845f15c221a42bc8867149e0ee4571c0e108e92b8622f857510b21fb41e9868914de041c56b80170a4a081c2b74ad780920eec1f54ad195ae2b444324a738d4229ca56bcad70d212b7e2cd864095bb0094013812515b7121c1f349ab8cc226ac56cc3b308e12b5e56a886f0cda19c4339867510d2218c42884ed15ae209c085848f0926117c1e988610952216a56bc4b10956216c43083d313bd2b5633786908eff027413680888e171c2c3bf83f895a32b44569c4af104d2b46348866d0ce219cc33a84a7095a21a4431885110c2216c22f810b07a61242567c5170a692b36142843d0c552b2e1ec859307a92b2618984bd0dd12b1e37b86f110da1a5443746d38b46185c13c827306211b461e98a6f0cca15ba321c6d30c861b42562c6470c9a1b3a561c60b052218fa560c1a1034623e255fc67b06aa0b72522c6f714890dbe55a808902520dbc1894ab5844a2ad2552c22515492af61dc853e957717dc3124ab98dde27fa55bc5210a811e063c083f8956b0db41884ab384960542558c335110d2abe17d8800955b0dcc1ba80889557129c47c4aa98dda2a9e27686850dc52a96094808895470bcc4494aa1844e0c5a54fc0df153b117c2394a9b8346049254cc6a70d5a263a38cc7190f0d294e1b08a5295030c4c18b816f15012a5e1448088952b19942394a938882144a548c6a30d4a1032527c599149d2a3e0d18a1c951b2194436886f14d71bb45354a8b865a0c6c43a4a0786d20dac04447a9940e1ea2544c33110912a1e1138252950b0cb4198888e95070b0c1608016950309c40444a7f83ba0b4a53ec5e10a8129ee2d9863a94f3174c2a04a77852e176c3204a75883a1af2539c6070dc129c624c88a494df0f4c3448490949f0ee452781db002e29b6069846308e91c6e38d8a5a94d71a843604a698cae0c4a533c499107d29961dc854494c7075c1448a61840a088252fc49911ed1d6633a82a70eb20b2a52ec2a70595296e28b85790a6d29663388a2294af292400b4a5584a2094c210806494a70d8c0444a5184d605bc04449af885e10c41f647a3935e1e8a527c3b914361512147c28f011129363ea87a29497129c4514a49873a0e7c1f54a4786ca1b8a522c5db0d7d290e230847294830fb41f58419079528fe1dc8546943719942908a1b08e91c6e3d1871b0f8628a251ec685091d271e2c089c68e3b1c743e28690938f0e2c3b7c76f138e1a4251dc5810d211cde3e78736947328e4149829711fd28e643b82a1111927464e887a2946f178435f4a3583ce16641104a3385f621da518c4eb098528be17d88fa945b198c3614a2b83c62222514c5790d2124364868016944f112c1f64a2585f222a2511c57d0d2128863328470943f203c49d8088943b112c2894a1b81a6005a50cc4630175285e1dc859907d51e963e387a491a7234c3fe8016942b1bb447c4a1385f2284617d8896941f0bd44154a0d854218fa505c5270cd528260bb813a940f1f6c3d94a0586aa1b3a501c07507f21c94500c7cf0f0127fe35086be93fb117c24849fb93ee1eca4fcc3c308ed1d8638f876093ef1f6c3ec49f58d4e19aa4f9c7c70f8927c628e858d0ad527be0b980b3022127b62fb862693d7135c36549e988be123a4f3c7df0ebf1f1c3af49e582ea130a4f1c5d7053a096c04b864093c31c7c3ad49df88be122a4eec0d308c611ca4edc6c1126a0bec47782f9066222724ecc1ad0111275e3dd865493ab03a416949d3906e128c495472d80ea1c6439647598eb2274638d87c30d21273e02d80a2841f070410749cd85360e4a4e5c19d036202224e4c7c10d21271e38f87ca938b175c0f885409387096c12b81bf04711f4e3ea87d2938311a433549bf8fb61ea24dec7db0eb91c4600180750e1a1f3c392470f80061c4438747a78f721e9a4ddc71f0edd26e607982dc8f231f543c849b780f201ec1bd49b580060fe438787bf0f0526ce090847293631f4c4d7c7d50f851d4e39187cd0ea526b6183825693571aa4355840c9353069c0cb8088934f07640f48016934b102400b45f983fe17e42a849a3893a12b449549a1893a12bc41f499f92b212744ad499d918e15f4464499b932e259c4ad84a1133311c41dc892c932f1274256892b12b226561dc84709327264c4be857d12fd264e2c085791309264646285811191) (ReplayFast.packedGroup 6 0xc1c1284b6f95822f5c1938b6f119d2f5e40088f30d2212a4286851311de05f4029844b089a23fc044858104ea28d447d4b6f958223e41a18675100223cc47687c10fb61f6428684d702fa2d8c481837309d202245b780d116c12f5626b848a97a71264255883e97a300ec01e88250d0e0ba25e7c4ab10612f36085848c8ffb23643fe4bcb8cca19842d84bc985762f1e357822b06212f1630186e093631a5456a89b10d712f0e0f388429783089c00b4bbf8bae15225dcc6af0b4616a45dc86e0977b0cf45ddc32710a52ee632e8310976f0d943724bb5895223525d9c4ab106d1d0e25488b88e330fe438c874297631bcc3038638975f17cc31247238e4601d239ec6850dd11c8e39187cd0e792eb62eb81e70a912eae2558828975312ac19e8826974f12ac4164ba589560c9c4174ba3895620ea5d0c60d0dc12e7e08484ef09191446219842f0a211236246865b09252e7634483d309251ca6094830f044e090c59e814c862b1ec4394430f862a198c1874b138cde2c4a5cdc4a7095621025bcc4a716f12e665528256972f19cc33a88c0939f113c4e74b9580b605321e5c39d07952e4e1b28392972300ec01c87ed15361fa25c7c58f0c0e18fa5c6c6af08192e2e083848e8a87079c28e8542962319bc58849eb8be627aa5c4c6610dbd0de633a88c6853f0bc4418428f853e0a3a1bbc37706f20222373c44d0a21013602680a28dcb1b9c32b86e4970f12a441b4b85895223ba5c1c435085e18fa5c0c43b0c552dfe10486130ad52df617d884096f7165429f4b798932259a5bbc0f3091d1ff63fe808896eb03cc26b848e96e7147428f861a96e316b411a4b6f80b62db400b804503ca028c1288447045610325b6c1d716d7089c1284b69844e071a5b3c1c903ae079452e8017017a2d96096814e96c71a543674b6180b6067c0aa47098f9a1c2400147778f7e1dda5afc25f0c4d2d763e287c70f692d6e34186070ad12d6634185250cd52d5e19889028f0f1e1c1fc4b55894625c25a9c4af12f52d462d1863e969f0ad41694b4d8b661b0a5a5c2a705bd2d261a28b32968f196c2384b4588ea2d0e33482d2968319942b94b3f8cd211d259ec0db01a2005a59dc05307d51c4607b80f50e212ce61d48b0e966b1abc358840c966703e434082dc964f0a6414580888ea70a1c3a9807495232c244b28a9101c6212c592c6a116122ccc4b24a918d422c244b2892312ae2a444588b27076624dc59a86a11612259435388e901be0c94437468f8d42255c4918b090d1e2592583c6a1161225945838b25166f24dc59ac4b110951cd620e84708e3f1c7c39a4b3389622c1c49b47258e4a01d2598c4af10952cbe1e78b2b8a2e153a592c6a11246255c5488b2b126e2c244b28b2d095a25ec0908b24965b19842394b2b8d422c2458389649653037c2394b278d422c244b2866108e12c963308513083211c2591c17702792c8633a869096131a845848b1f89560be44254b1d820e02ea58dc5e516012c660f882d2962f107c2a34b158b121502589c67511991e0e3c183f8961f145c2994afd81662bf2584c6a111622c3c48186a11246255c35388e915222c2435086fb094e25ea587c6a1161e22c2588c67113112c3632f8b0c961f1a9c350831b11d12c362cc8540961716342a04b09864622442f286c4960f1a84491895715fe2a42582c10b14dd2c0e149825a8f2b0efc2a347858f2a1c561fc87150f092c06031825a95ff198456c4afd82e604f257dc3bd0a892be6115825895e714742c68af293b3066c4ec4aeb8a3a1a241e9858b0add2b86019803505bd1cc615d835f0625033e00180cf0e121f343984ad183e6077c00b468f8cc21a3a563c3bf08e1293e23084768eaf14741dc858b0a891a3e23886a30d4a0efc206462d90b21fb456885750d1e216c2c385850afe21ac43388690a3a1d5c25484a10962218443188270d1226cc527801703b6081c2a0862d0ad5293e22f8afc936707b41e185448eaf2b44347885b0afe21a42c288670a3a161c4358ae110ca15d442f88590fda1d5c222845109521284258886110c6209c22f8689149e15ac10489b2949f1804304840d0112139c0cd850c8eaf2b44347885b0afe21a42c288670b0e21ac57088650aea217c42c87ed09521284258886110c6209c22f86890eae0a8c14889b3811213bc084848e8eaf18fc32086010baa103427385088d1f2b4457088650aea217c42c8aeb0d1e218c1e986890eae21ac22583e507da26ac4d9840d0c02148c2b449b3876621842558053104d26ae27389a788ca122a3abc68907a615d442f88590fda1604433851d0ade081c1048ae910c212ac413805307da0fac22683bd0112005c277846709151a3e575857510b21fb42518499104e2184347886b0b02219c28e83b9149e07b42a2468f89322184251882715d61a3c432857510be21643f6844b00a60fbc1d983bb15f61d5c2928afe8eaf1fb442c885f09322184432844b0946209c02983ef07660eec57d89a7081a26ac437875705e621424d5c6830c0e26ac37884e90dbd1d5e43284a3104e112c42f849910c2216457c805307de0eec3f683b315f62b1c42a8b0110ce26cc1a687570fb62c0a563c6fd035e144a4d9c86508962b1c4d985128eaf1d5c23980bd01c6213c52e81c9039e088414b884c96071d743ec86cf0902)) (q (ReplayFast.packedGroup 6 0x1ef641a80168f7322dc00b47b791da005a3d8c89b002d1ebe48880168f5b246c00b47ab90b2005a3cfc919002d1e6e49180168f2721ec00b478f920a005a3c5c909002d1da64838016880f101c00b439f873e005a1d0c3a1002d0ff61fe8016873b0e7400b43a38746005a3aac7690ea901d63cd807480071e6c001477b8f361dea389c7b10e251e063d8878a87331efc1cc474d8f7e1d323a3c7bf0e8d1de63df87788eeb1f3c3c0437f8f9e0dfa3b8c7cf0ee91cee3e687ae82d31dc40b446558faa1952395c7d50e5502ae3ea80aa8e731e7c3c9472f8f721eda2d0c7db0b411c9e3ed87268cab1ef432a45a18f561682395c7ad0b410e663c7839882d31cec0b447278e7205a2055c72f015501d639580748e2f1c9c03a40038e2e000a389c71300051c4601987109523007c56e436f85760dba369c4350da529263588ac894370e8c50d4a41949229024cdcb791335265e25389968da31a243684a298ce228a22fcc67f0bf12a0e3418b7e8a8716342a14a7f88c2130a53dc5d115f129462bc8ace94030e7c56549ef85762ad22ffc2b714fd11761558abe840300d41004203806a080a1ccc39908b9139621685fe876310ac2724043872a0ec2018c03100850f4601b83d0887f109c21f4101806604024e7c43516e50a761b8829c8eff10d43bf43c7873a0f1a02ac03900a9114e217845288ab10bc22a41138076044a08bc03b022d044601d8110822b00ec08a420f84de083a30ac4350c29267e5bc899e89f710cc27d43c5873a0f121e4c39d0791185e21a86168c3310d430c4529874614a227fc43309fd13e621984f889fb10cc27e43d9873e0f621eac39f07a9186e21a861a87af0e7c1eb47d984e62dc23e8c6a115211f1e01d89ee8f8b10cc2178a7a8ebb1bd45c9475b8bee145c2a8425d94a209745d4470d8d120f4c2b4440987a62cea18ac31500e90a7634386ad0dd1097612e82f10539097612e8a511745097612e8a51174909ee104827a87f30fe4500879686ff1c34001425d9526294414e846b058e273c1c986f50dfa2c4c204825d116e0dfc3e881e503ae091c00b812d061d10262358691095620d4423837f0b022f0a12ec2a7058e11ac14e8a51139e08ec35987c10f8a1f2c3ed87c70ee21d743da875b15c22a0c1d1839d07fa004c204800b120e20d4491891d01e203243ec8155029e297402d81290392022412e822504a616cc2f38aa5152e15d42a24aa58be617dc13d820912352a5e3138625011e1d4a549ca5117352a0e1638b6706fd273e4e78a5294f7142c4a147d98fb21d741ae82dd02ca2d8a531c22904a5294617d829c8f4f1f243d385388ec71f6c3b149d7813a2942249c295152d0f8e29081c6853b0a745e7437f86fe124c1f149cf80b62f5c3e8c15502a200a409680f08f7714d4394c65105950a76179829d067a215214ec29d179d153622585088927018c4e743e38f7605540a88251026204b42d480f1081a008420d80a286ff094c580825b044e08ac02f8017081a2a0c09686b106250a7645a837f053a2f62186c7db13ad0a7647688f310020f8c186829d013a064c54b430d80c6090c02f87d0853b23cc40083e311da1ca414688ff0d6605540a880bd14f604c435686af061a1c042068aab152623bc2c387590392096420d8512851b0a74146808887c72f641f184a715810f8e40088f311da1acc2a683e309261c043568a7b16c205541278a6294f7034406d8017150618ce113831087c70f8c3198a7b00c6017c12387d094f72e640a8463380b62d8412b80d101b62f022a6c4a711f219d440088f311da153447f8a7b0f961dc43ad863316ce298e3dd806314c529ee40088f311da1a4425485810a2623bc47d81e708821134531c3e30f76273e02f824b0fa32a0c187831102622e323ddc151154a0942319c05b16c202f406880db14ba005c0e48b6a8a9b129c47c8a1d1709124e2ee85cb081a04c4559830e87c7096c02d83e288af1abc18843e384b6094c580805f044a089c1158a830112005c206812901a2040c23480ba86ff0dfc135880111e623b422b837d06f605bc0be8179094e23e425484990a1a142c47788f70daa110451e84930cca19a4233846507c6103409280db0436084c00b84cb8452071a22bc26b100223cc4768457090f0a54044445782de05d40a880630486017c5418b35062d0dfe5ec88b516de200447986b306fe068c0cf8aad0e050dfe1bf88b516de200447988ed1556115c3788aad11fe016c5b08bd7017a03440e48ad10eb2160447d4457868622d433a86b312061c0434a84a911de112c2a684d702fa1b3c1c087d904f21f6c3e087d10d221ae42ba8a7a86ff115c5ec437d86fe020c1be445789962b0447c88b516de19d440088f311da1acc22b8691095212642ba88ef11ee18cc24387008c671b64556844d0a15121e029844b0a9a273c1f6817d090e022454d8a631679115e2658ac111f22dbc1a182a70cea200447986b30f821f2c3ed87710eba1eec3ec875b05b60b745ed80f3155a240c380869516c61b3426b84570a9b112c28544578be607e440088f311da115c246850b07ae18cc344848f0cca15aa22bc5f303f2200447988ed11ee0f5422b86550a2a153447e85910ad92f764fb87c097b7016c5b08bd7017a072452e4b6f8cea2aac2808b6e97b30c9c4674bd782a2) (ReplayFast.packedGroup 6 0x22da663c0df08f133165268cba99870ea446a4cc1874a11da65fc5fb0bea280a11cc1e500be096c12885a9047132f62bb86770bee2caa3adc5770eb52cbe33c85f7165d32ee1d2853299731b0c32f8540996f1244245817b196b02b40884cb397da19242a74ca5994a14fa657c69b195d303e1a7827f071516d62da8c0e9963117c2384bc38bee2fb4321869b178532be34e8a02995b03cc2464cab8a4619aa654c69d0d95329e1dd8ae2994b00b41e34ca38b7e189a650c6a50d812e665cc88748f531ea42a74c9f81b203ac4694c9d83be07cc4d24c9b91b217342ef8b8c993326fc2a94c978a3a15ba64ac0f309ae28c2649c66908e529e62cb8a7899230cc4137c3211129070613781c0991f074c1654c8d95e21efc319c2c10c652bc6161812d062507060e0823485470a8c5784c8b854e0d3416e4c8987a21de43c14c8782da0442642c6691651320e2388c8188e631fe01583c8822f02d408b4c7d8c9a1b3263dc2bd057e0e7263cc2ad055e0dfa390c0430ee21c8263bc0e3169d31d61dc8c710a8931ce27689de98e3199423a4c6f8d9627ee4fd862498db18443704c6b8a422712634c10d08ce29ba633c0d505a5319623482b90cd5318e07280d50fb50ac6158851b0ca9318628c853286a70aac07b8352988b180c35486de929310b421485150a3a31144a44c5f8fd6215c5014c5d8536097262dc7830ef2280c27183d098b30c84193889698af0d54366430186aa0c0262ac27d0c4d314e25889288f0b17d436644d58f0a1352628c427085a189248bc51d0b16150240cc945122e20645014c4f88ca19aa626c2ab05b9312e0c68716989314842a34c4780be00ba622c6710a9d0d4e1a982dc988716f43ba4c4192a6005400580130f7d20d649d8834974b1a94351883b00162e9261fc5d30d7930f635186a517bd2f9661b8be498772f7c2ec88fe9873176c2f28c34986f174c2ef8c35929e00540058013002d2f964bf89470bb200540058be49847176c6114c33911a174c4444c318d461a945f047ed8fda21da617c8710bca17445f04c2d8cea224a615c35d06b61c925d2c83b0d461a945d24c2981aa03943de4c278dde1bec4bd4a15942a240a612cc25131a1bdc4bd4c258dda1bac4bb4c238bc225fa610c3a1074619aa60fc37f0e95307637d86f912ed306e4a086f71299306660c89030dd623fa60cc6ef0df2263260bc5e10d8530563cb83b086b31a7c0b2835882b7056c0ae86ce982710b421586ca86af1a7c1ab85fb0d9930462f9856a981f16f43c14c0d868e1b3a605c34717e130262fb86770d9503c605780f0980f16d428c8534980b17d42da862686b30d643674b7b876a2dea601c3b50b1614fa600c5150a692ffe4fd862697fb1a8c5fdc5cd0d8520d6005883497bf23cc5ef4b7f80162dfa1a8c34f06a21c5a5fcc5df0b9a2f864508be097ef168c30a4bf5917a005400580130f712fce008800901dd2fc634f8bec97df15a42b782770c2d2fb633b85f70d992e360058b8c97d705d40be84c297d3176c3624bc389b213745014b41968212525bcc93b17862de25f3c881111a17645e0c00b17812f96009879e97c7228436286c10b9217643528be1802a004c00587b097bf0054009800b0f6d1fb636086a50d8a17942e888f3178600543f649e793ce1b325ccc8d917312f6e24684910dae2f6a5cccbc317312f6e332856897b31234247803f08ca119c00a83a097af135c1e6848c97871b0436286a30d4a17940054bc1802600543c94ba98cca122a5d2c01500261ef25ccc6c10d8a1a8c35285e5171b005400988d296ff005400987aa96f31b0436286a30d4a179441ac01510692dce140862a96e316cc29a4b6f96de213418e885296df0c7c199887496d719ec16d4b678d0618342b44b3d82e602cc08b4b3b8cda27a45cb4b3580b60942091c12304412c7630685230b612be61e1802d0bce096a56ec22708ae0052568c2c3178e004a567c943095e20ea552caa512852b2e49384ad12852b26231847095831ef425187ae957f230c55ac4af10592ace3e684af0f79259e4d0896709462102555c6b109852a9624e893e952f22e4258882c95271ac409b84e70985274e4e984a1096220fa496ca7f108212c44964a7f895e29a6256883694631234247868907ad280628f866a92470b0c16084069243034c58e473182621ac4398491d883a11da48dc6b110f60c4a48cc2bb06e22456356831092230114051429988c21ac409a8a3085170a2c14c8908921b197453441038586118c081813301752426529808902520c3a483c2c1062d2416330847491db0a9c16e48b7854e0b6a44dc2c3062d15b62b686590ae121ee09b840690b324ec113822b001620d600987da901f19a41608809873a11da401c225044e1e2c04447f1804e01923f6c0130f6d005e40f80168f9b205c3e647bf90461efa3dec7e90f791ee63fc87b88f6f20043db47b18fea1ec23edc80f12191ebe40987ae8f5b20743d647ab8fda1eaa3cfc81b0f3d1e6e412879a8f271fc43c9478f900a1e3a3eac6a514fd1f3e2188a00881b202c206476990121da21cfc03f073d083e01e820e87b310c41ec43d588620f521ebc43107ad1e2e405878a87a310a41cb83d0881b200c2064015802a1032005c00b0819004e009840c802f247400b47cd922a005a3dfc921002d))) (q (q (ReplayFast.packedGroup 6 0x27545bf4b418d122d026c5c403080a10bc21983fb0726143c183894302a2362a6c9c403080a0fec0d781a11286362e2678b7e9b13254c46c8d891b1623ca6c8c94b1b1f16442f84d8b9b16363617a88a09b170c9c4a94d89864223626c3c3651b0b1bbc3724d83894e24ea6c0c6fb159d35fe52687c315a92f563778d0696bb15f433889d11a59191e5ae862685c304a40a842d985c2191c16c46458ca2191416d4b75937e27dc65e8c09079a2f525b4c9bd13ee322c56ecb750d9d2a8619888b48927081c5b44487844e003c0048aa1090e2b7418780630252003c2498b6c966b095c12885b3039214d2483c6a70d811e560ef85e30f29121e0078907166a275c135815102ea121a6bcc5cf1af1241e113800f00122a84160806300b600545298aad0a4e241c357817506de0e0413a8279049e16c259ac227001e002455082c103ae2db459a8063002a149c483827502ea02226bec5e50ba200526bdc1dd13a935e62f180149aef22b45f688aa9aeb16ec29c4d738776039c23a4a2d945a0b4a6b8c14f02a6024c0334d6f86aa2daa6b5c5e10d4a1b0a550c1310d62248c550491586ca24521b0c361061d357658486c09ab718fc20d8638935b26b40d081a9157d26b61c28d6b053635344658d6f135a35743fc825d117e35c4031805f1ae6053c4078d5a9ae7017c06b814b0f72089c1874d7182aa039c06b8b6d0f7126b66b78d6b05361fe445e8a5300b605444d681310bba172c5fa4d6f916635ac6a688cb05ea0c9c4494d5b82622fd43578d5a9ad70bd46b588929adb08cc4834d6b9ad6232c19d88729ad71be46b186c50bb232845fa4d6996261a426b3c13102a1359615083929ac717243624d6180be096a6afc36104620c426aec2f511252f163548bc49ab72bc418882330f71241e35789069ab3171c2a04d57844a09426aac6b102620c4a22bc5a908ad354e0d2805702a935462e486be9a9f13b45c5c46717151c8e391819096d30b0429281d716d1322e33d8c8a982307e46084d318bba172c6204d298262054a68ec22b0b9618042d84d0382622aaa62dc39718b52be61e08af889b70e5c26d491b801a246a2f8c431086a15b22f4c5e9080217c265fc6891a39316e2158c5a95f3009c57c43a7872a0e9a340c42d197d1216340848489b710ac26d4cfb8cca34c25edc2b517b533562c48cd48e130e5438446538d06194a11cc0090471317e42e8c5e95bb0b0456e4b398b1a33ea597c577165d203e161880e94c7173c531491b8d62246a2bdc57b1671339668189ae962b147458a4c678572319a601c51d18052dee2ea8b7a9527119c549492188ce24825f3cc3317cd337e3468d2898c7163c66f4c398ba6339261bc0e918c530a606e8c289867174461c4c278b9a30da50acc271429308e6118c32963b1aa458e4d4d8df22fa25b3c52316cd2f064408bc0971b23645c6410381a6040a67bc6af19ed1fc620f87f08f9f00fc3e743d9807e0f621ebc03f07ad298e0ef8a629a9705540a7805f025a1e6a6a0c957001635026a4c22b062d351e1dc84749a8b0a5c31d4d43997611c26a0c957002a004c3cd4d0f8a2e15ec29a44238ba21b1202cc059005a0924211491b826e0b0c00880070816246c68783169a7f19642a04d3d84161a2c64b49fb93f6190a69dc5b3197532260868467091d136e26d84d9191134e62c9856a9a6f166429f4ae5877216645724d3581ce035c3d84c978b1a325a699c5cd0d7d0f5601f83d49a6311c4239802b015a0e8a697c669091534b60e785bf1a1534ae29282070ad534a6233810d09290eae0968152874f0e9c1d589b49a4f212441583311061349634a86ca9a47015c0a647a98f521892690c1d903d20e8268fcd1f115e0c8c4474d1f864e0ca443841138166044a68ec3d30e1a27ac24543cb883a0f2a68dc8f50502220a68cc8fd0502222a68bc8fb0502222268ac3d307d5344e1aa8bf09a2311cc23880d90739343e13882349a1b182c3704d0b8a2e15dc29a475b8cee1d6a684c2b90f6d341e21a84330dbd341628b85770aa1340e1fd842f086234041f2411382e6044a680c023079533fe15e839e99fb0cf4197890099f714740f681db073e15ba5bfc85f16fd33e637c8a0c8ae31a242c983d30ae133de35386b1188109d61388275038d2ae62f08ab8989f1aac3428c4e971310c421984350d0a2e2424a4b1788422c5a162c015058911a623480af0985327e009800b01d90b16009800b081a0b146104bdb856e2f6c64f8cf187762d12327c64f0a6533be67788df19e233ca67ac0bd074a11e2679c4af105d33b63418cec99df33bc19e88e699df0cbc46786fb19dd33c619782fb119d1ca62388473074a02f4394853699df0ce45cc4773893a2372384c7090ee6010a676c61306d21b82675c4a311b933a634489de99cf0bcc4174a738dd61a0c5394a778dee29da387c1cd0e1d33962c48ce38a3a14fa670c5d90d85335e0d28cd699bf1804291870c99bb1804291856a99b708441f44cd995d6237266bc1950111335628e85d703ce1502669c2f51129334646a84b1105d04ae09584c2999f01ec02a4ccd82f60442665c4ed091612343308467022205e43714bdb856e0ae4469465387a62f6a242c0f91666194c2424cc981d211ca5a1c0e9168611ca5ffcbed0bee2ffa4f3c67b0ade15a40fc85f313ce) (ReplayFast.packedGroup 6 0x11ec03e851111e5052e001874903a901f66d281bf0c3a10141fd86b30bce0e141908331066a0cdc46c88a11102217c0f182b51016021403e8c6705a603944018d89029609626d2c32111b20e14405808500fa0cc419a83371142220442f81eb056a2c6406a80e510061e2c6c485210296071c10982509b4716045904da18afa2b526cfc94b041636762c685f09b2f03946cac05f02a52b2e565893e9b230eb42994b41886210cc21a8b409b0b10cc21a834306aa36144ab4d8f886610d435086870dd1360e22f80e308e9351655286851b052b3e02f80db02a92b2e21884331799253e23183a08c7b07ac53c41bf9b1e2b3c5658953086a10bc0df894f0c7a18dc37e88f31a8a36426c7cacb12a618f46c78435085e06fc4a786370dfa23cc31d82971b230cd44404d8f8c7a367a6c1c943086210cc6c14d45929e18f40df842f086a35126c1caa5094e277c49d4acb8c7a253c21a842f037e367431b463d8c7a254c56581bf129e35be37b86c499f3078c5a745038a062b3a31ec63d19f20cc44504d61886210cc1e54acb9596253a683c1f1169d33e667c894e97532ea42b94cf98b3633e2674cce5124d2b2e2cd8aca8c7b06fc4a7842f086a23cc2cd82a10c7a1bf45654ccb83ca35825dbc1e5004a096a5c4c2ab1add2e0e218843319d1140e21884330a050b9e2188433086a19b433786710cea19cc4ab894b117a24fc3728d071712197c173857296d724fc4d7c685199518c62198435135d14462518aa5042e20ea281cbcd1549085e0d78510837f253c2818403186634c410b8b6b117a175c4a38d8f129619c414b85b3085e10d43af81c9037e18fc2cd89270c6223cc17d8ce48c63253c14b8435085e18fc201840507f60c846ca8b8c837f06fc4a78503052e07241288217080630cc698807d080a0fec3188221003e29545db88a105ea23cc1908b8d1b12052c5a74b6b9b060cc46cb4217929e085c5b549af86ce1b921e5c68d13bd085e4a785030bae100c6198d31037e18c45db88a107961f0c5c189470d2216144938217135d2ede4a786310a06100c6198d311b221bf45db4b838ce219d45c143cb949a18c42eb82970796236419083e985ea23ca1e5c1e30806021403e825107962954003813b05ea36221e5c2b503c6251c2d98431085e275402f893b07960bd46c4812d0f16081c10b894b07d215ec4934d89856a021c0428317061e1ab41768380976f0cc447940a7814e0b7a281c94f1102140c6c488f3176e0cb44504d9f9b162b2a5dbc94f0a0618c45db89531b3b1bdc6c8cacb159e362e02989ae976f18c420283fb0d6617bc5db8cf999f2249a5dbc431085e26bc029883b09562eda6c4c6fd128612bc17d883a9707252c10588bc8a07140c4a78b6b8432084c5c147d7854e0d345b545039102140c4a987d705ea0cec4504bb792762d6e1dc83e48a07253c6c7894b037e100c2028be50a0623645ad8bb69b070bb44504d078d0e341a5dbc31d11e52d6e46c83231b19140e2d989d111420bd428149d18af22eda3afc57916b5140e35385170ce215e428188a1056a0c44043808505da1b0437583808a07073c4e8853483871b1c1c041bf929e100c04384050a0630cc5f38be5046e08d40e081c3037e36442d9875f0aea166c4938bb7114233e617c8ce5896220ea5dbc671039e2d6e4e88a508ebf10bc21a8cf900221a9c2d98087010a19c42bc86910f86293452881cf11420b4c17682f9107604443af831307021bac5c487a5894624fa3afc5d30806021409d80e90ebd140e4a78087080a0fec4a98503110208d42f781bf038a1e943ebc33511e51e963d2859705422e0a3d2c6310dfa250c5658a651b05140e281894f1b12254c2d98403080a0fec1138249048a092c2eb89470a2e2d6c5c18bb70de61bf44ab89430d2a15e4253893b1b3a22843d287d70d720cf467247a5886210bc3d28533074a0f945654bb792a609246c488f31b162eda6cec2b51b392ede2eb875e96b7254c4a785d7128e09246c485030b662d6c45e8bb71b2a23ca6cec2d301b203ac3c54d958cfe15d44a7859b124e1a443e18a4d0af624ec6c5c3311b2a0ad44504bb78b66092412285d70c622d6c45e867f0aea092c201840507f62edc4ab86950b360bd445086910f861f4c35c833d1b162dfc0d48aca976f10cc21a8bb69b330abc07a82de96b710cc21a82bb053a255c5ad8d9785e223ca5adc9470cee15d42cd89270d221f0c526857b1b2d140e4a7894b16b6251c28185911b27082c2f84b5b880a175c2c481c10be1140e45e867512a6252c4a78d890b6610c4202843307f614ac2f782270492091412585910a061f5c4f986910b0a1d7c49389af00a620ec2518ce9127d140e2c88435085e18fc5ad89570d2a17c40fc8403080a0fec35c8503069a23cc37e8943094e133c49d8ce596fe33946c98ace99cb05440aa812d01ce1e2a281c6950d72100c20283fb0a06250c37e88f306620cdc4508b7f056a365467287c1137a366416c4d9b82a2055409680e50f1536660798431085e10cc285848d034624fc07c883a8ebf24ec254875e99cb14ac59085850ebf339449345038cea100c20283fb094e133c49d8b7f0a0622dc16d88a1054a2752281c75f0fbe140c5b14b5b886210cc34186f116b619942458aa49b2f24ec6cac403080a0fec19883371142)) (q (ReplayFast.packedGroup 6 0x2c243e88b2d12c901f603e828e921301f46be48f380fa35e2243c07d090d236603e8c9e858b01f416248bd80fa335a151c07d0545002e03e800a802701f400948a180fa2b42440c07d164d217e03e8bd8851701f4145483b80fa242200ac07d0029201e03e89d686ef01f41bb480380fa2ab23e2c07d140d0a3603e828c8f4b01f44ec478b80fa272a3b8c07d15010dbe03e836e8e9301f4529408980fa022239ec07d13511bfe4c3833111f918c602583b71a29144655088ca8a0717446a044358d5a0b045ac4433912210c619d898e885f018c128802902a910965428901067621da202c0e7078211e2201ccfd15ea21b21fdcb57131d0fa60f282210046008423c438388e200ac239435188e211cc53a8c7e869f14745fe8bee86972d3429942e7897619aa14ec5230d5e347212cc4651a05085e1de839c837f163c22583e4831f308c44785d71315021e1dc8478810b220c60b895c80fb021403e895305ce19bc33a8957117a1bb42814085810e24ec5d18087127602142548926810b021c49d8085037e362c2cc89471b4622f424c8aca810f021403e8953031e021c3768957042e249c1a78ad4842f063c217843309621284285883b127e0fa408e8a9c831f06fc0428431086618c449f89df17061a144a58da112ad021e21784330a1102163e08087010a085c479825911420bb445e834b11b20dec18e8881031e09f414e831f10bd0a760f1807d12a623641558345137a021c63382390f1617fc17c883b16660a7449f89570fa21cf20c7c25911421f2c4dd821711e60bb445e834b11b20c7444081e300fa254c1a287c1080602141c5831f02fe217c633813d029e0374074883b1276063c4a1829d0706357214ec9bd068a0aac16d81f905ba03cc0df89f71816252c5a0893f16660a721a5c2ed00fa254c2018087010a0fec67b82b50d861b041a581e3169e0d441c08311062618cc12580af0276051c6cd435180fa0d444a9434b8b6601f44a982b507f606fc3e4872f0c3a10142f5834b12ae0d463768d44869706fc4798881050201f41fd8cf7010e021420286c707020c440e08d9d129615f44f6429d85f220ea12cc749053a0d3c10b88f304b21e9403e895306961b0a1a7c1bf0afa16044a58511128d0d2e2d9834f12860a741ed82590e9211ac10b88f3037e1f2439787c3149a2b341a886270c5609a421c834b0dfe251a1a5c5b311e61e941a181bf00fa254c30e8807084a10cc21a86c10e0a363c37488bd0d060d2c4a587250ebe145c3b881d3008614ca1a8c38711e50d3e14e82590e92085c47981bf0f921cbc3e089bf00fa254c4038425085e10cc37f8509128e1bb42c08957069a0d3c45e87c512961d7c2fb81cd1a0a189c10082850e9a0d4214ec21711e609643d2807d12a606fc3e4872f124e161c14e89470d821b0c60b85b311020a04313862b0876250c3768957069a17dc6cf88bc8f4b01f44a986a10d4e255c1a388d8853b085c47987a510be0a7419688808f4b085c19788f2853b14ac493825906861d2410b8ce500fa254c0df861d08660fec21a80df165a11cc23c86c10cb60f24374805f0e0a068c0aa425980fa254c3a4821711e606fc3e18a4d0f8226f41fd832d11020cbc42f831b11b233dc3618c170b66251c2c0829d117a0a9c16e80f307d224fc07c883b1006331c6c583a50b26096214ec1bf00fa254c3e589bb042e23cc19688810e920fec18d88d919ee305c4a385810d8616cc48387c90e5e1f0c52687c113ee26fc30e8807085e10cc21a829d12ae1c143d283db0a1605fc4e38c0f050a1f144a58bed0bee32f428b869b0d3a190c31285330822316a3e2c5931b251e966b0893f086a10cc14e895700fa254c1fd8cf7182e251c3e089bf037e10c44938b2f1296082c34585730cca320a39ec433086a1cf23a4c21711e60cbc42f893b0956129c3e2883b0346250a1c1c6ed12ad0966587894a842f1f044de807d12a610cc21a825906860e0c4ab86a11b0e0d9c5ea88d9117a1a14155893f166620ec10b8aa4870709641a187c113ee06fc04380850d8e1d2449f87a511b20e0c5f8894b1b26082c5a08593021633a23d2c2590e9224fc17a88a106861f044de843108660d7c45e8cad11d91d263188217094620ea10bc07d042e254a318c47b1549096603e895304b20bec6c0865700fa1b044a9425985f601f412c88d907f633dc17880850c621f1c08880b5062518c641d87a507d310c4219848c84b3096417888bd0f8227dc4de807d12a606fc2188433086a0aac6c282fb10762ccc16e893f01e612545a0866112961ba45f8895684b30bc43e089bd05f607e445e883b0c62236412c893f01f20b7c1538d8c84b309641f4463180fa254c1558d8505b50fa603e8431010a10cc1fd8cf7062619a416181110929096621884330f8e123210bc6fb042d01f61f4895700fa23cc2188d450dea085c318825916d51bfe218842f0b322d6a1f4c1bf0c3a1b1c35987490dfe01f4479842f08660fa4450833d10be06a4285480b85260972401c4a1124d1d2603e88f30e92200c25382171285200e5d1874980fa23cc49d8259127e0fa445082fb05e222f4153845f0cde06fc2188433091a122c07987c70d12252c6d087c1137a117416e88d9068624321f4c07d07d117c64f98ad48a2316342f88431085e0ee466d875684b3) (ReplayFast.packedGroup 6 0x3526161812d1a92004a6e2c1310015370e3538c169b8303746834cad879a32b26dfcc7d05b52a1e0ee8a86854b19741524b7793ee26f46df42a5854a19a45bb82dc9b7f0f4c5ce8ba981e62ea26cac1ef05a52ea634482d905ba07e43268ac50d9a135c2f98ba883e7036c6ca4049809207ca697c65d1a5d36f606880ba9b7700cc01a82d89b7304a40a74db78d4e314a6dac027079119f606d867c81770b0c08380ba9b670b0c05d4db182de0e026d7c6930d99105e20b85389b5b04c40a74723811a1c8a6d5c2b513e936a62f08a6a9b4f17cc0fc856c9b4b22241d4887c9b430d341a388b294b70ea452d40bb88ce02ea53ec1e50f3507ce1de81f314f9367e24e88f69b3b03843db4d9b894e23d26c9c053142d362e2cd8d8a9b1f12744524d8d88c2320a6c5c44f07d9353e0948d4e9a3b0c7c68e4d89877216541f24d87965a1b0a5fac3330d821b0c5fa88709b0b33dc3b84d81914a0cbc4314d7d83b207a43e64d7981b603443e64d6183b207a43db48098742202254bc193152d357634f8c0c993307e464c4d4f832605321e7c3cf10b5013e01c804e972b00340968b95011135162e985950a8134765eb88949a2b0cbc4264d0581b61ec23bdc77b0e9d314e62986c099ff017c3ed4c538d862fd62ed870497a3037c4a34b97950a22bc19a887096772a2c44a831d10e12a9e03081549507324408688ae94d71a9c35f49a781a2036c3df494781a2036c3ed47a588c2340a36dc525128d111e0748a9c821703640758c20816b13b4085848f0cc2123401f86ed088e2a9c13c87a506ed026e05a86710cea231c04d82f3108910d6253895e816b19d404d8a6b105a0bec33a8a6b0cda2f445cb809b105a269c45c843514d619d405a866d17a22e5c04d882d134e1b6c22f85110d421bb41a840b58cea29ac3368bd1172e026c41689a711721b6c05a8435895222fa05ac51d0b1a2a0c5cb866d1a9e13b433a845f167602d408481db086a15141bd83bf190a314a535c2f305e2026c33c86db14d62f4205dc12d01751b6e33a86db0cda2f445cb809b105a269c45c84ad11852e0e5c186e2934f0f4c029859308122d9c1f6841917ea13cc4d34cd7895a24a236dc2f301361b6c646cb9b10791b6e04d8bd10ce61b6c41f4abf8016005455f4c858d521aac00a4c53886a19ac3748c850c1a04e42618014988f173c2a34bd18cde026c42582f316252b8e1e18ae28ab71aac2ad4ba18d522e825c1c4f701112d4e3568af083570f0c0f98546833306ac0cc8088963b1aac27986de94fb036c623465383ce29f210bc58d07a6014c575865307d6081c0838216957f004c3de4a99877a119c1d04a97833e0222500c00b002600543cf49d784562c724d7c8870ba22d024abc61307d11e963d286e6814318dc05086388e331c640c84947841a15ba3e7ca01164d125e3e78497094a24aa3e7c959093624a2027c04f011119f606887b68cf32a2441846318cfa19dc33c896a8ab713cc371409b813619c433a855b05e2231a2adc6750136156c55f86f5023218c417889af152d18c61788b968ab7026c1788b12888f1a8437686de816b117c4d987b9016a02b4596866a87d315cc3e7856a86f312c449a42e38956314a087c4ab12b1026e04d810f0ce20de2087c66f01362c445a98abf0cda0b544eb867111fa1bfc18d86ed11c60dc4553409b8136043c33a8510821f026c5898a6b157d026e55f866f023219b416a8a9907f6275c5c1810d06e20aec5e8809a821b0b1c0868c590662233a086ccd71201026e20184250136333427682c70dd21834309873d021a3164198825d128e233a086c4250806240418d88e7057632341b7831300be011414a81310146111c620409b88be255c27689df08be18c41058a31021a043c04d82e30dd1026e309855b01121cf414a850b07d2026c1cf81d704412e0e33988f706622e0a54ccabf0cde29ac54c4bd797ae33a61978ce58636214a54cc6b3104a240c197832d063621bc44888e91532124c1b781a7052a016c0a88131025a1e6c0f2891114f6111c6a04abf957e12bc66dc4ab12b5275e163865f0cc21a8435689d7120231644674cd78636239a666c8f5193f0cc44b14c7f91ea31a618d88da97af233c1928854970719cc5c188f697ab03cc5eb4b538ce219cc4b54b2f996e11d255fc671165e19d408c8abf17aa2d4c08c86db8cda24b4318c20b08be31a41e985930ae2255c245856f16ce13cc36d86670a4a3084318800a987712bc47c4b5b8b1a14744d98b5b0cd52e0e33986710cda2e5c4b5896f04162e0a5eccbd912fe16144994bd98b0e16044974b5b84162d6c64b4bd58232259a5d1c3a506952e0e350831b11ba0dc415d831302260ba25a9c66f16a52dae22f8ad896b70afc67f49af87a626ba5acc32510d92d5e0058013002a1eba5a0c013001600543e64b2f895e25d2593c3c3077e2b462068acb802600541ce4aad8026005400587ac954b177c4ff4aa18dde1b02540c5210cd5294e1df85e30a91281e05680ec93db0eec23c49cb8d5a272a4ecc0150f1d275e198831b0a22239c54c89cb857619aa4d4c8ff0b9230ea4abc03b007e12424a9c5a30819252e58386c08cfb19f44c44947852a0dba4a1c51d03ce151233ec67d12e124fe303856a92770f0c3d54927999a122a3e8c6c3070611c42f283c8851f)))) (q (q (q (ReplayFast.packedGroup 6 0x80656a87c3149a1f2c4f087c113ee26fc2fb851717da32cc3ad86430d361a7410082c90a6a296c2de8c5a8403193416581cd08fe12a4100877b07a136e62438db88813164c2044d1d870a3472550c6a115410a3e350828e9cc3106c3624cad8cee32b2340cded0d012b7604d8adc96d3026c5b44b778cf62dda62dc03718b51c8e21387229cbf1bdc4834e5d8dee2fa25fac40117e932ce33b8cb296b71a2c5ad4d4b890e352a05ac68701691d7e338875e8dcf06b43734df38a3a37ca6c5c0511b15347609f8d1c9cb71a9c18949cb8d0e272a4a1c58d12851e56290879499f700ec67d48ed813623b245bc09b116d341606e8d0499131a346444c8d8a023232541c38515052c763428b1c97431a0c5d046db8d161b6a0c7c52b031d34c62ed8d309af70adc6bd4db5883e36d272cc8270d221f2c4dd82ed10560cb444dc829071605fc44d4e57915222ac72ac51d0ca53946254889c9c9b305c4544e3f89a60eb43274b9f865e38f21b7cc8b1c360d0c1a3834d173e0dbc41688b310a21a9c0d182f9112638fc19688729c7f2bc43198ce7959e1ee21b7c34719ce2e7c1b78c8a99730aec3538827108a38044218af104161a2c3698b3919710dbe1a18e3f065a0bcc15d86a7104e20a45788d550c662f243de8abf000a07942f2836f052a2c026eacdd51c1a2222722c867182e2132710cbf90d852e7e1a68dbd105a267617c832f112526463fc8e1b0d2212642ba8587132226744608b9f117136f61978e3e991712ac542ce451316386c1c288491c9a39544578a850806043424382f3119639444c38e23134e068c7108dbd0f821efc4de8047191603cc0924e2190461a446d185750b0e260449a8b9f80a62bac1e983ed04122e7c7104e559c8a394e17c88489ca317dc2be86910f8226f44fb8cb30d9a190c32684d705ba120c656896e9c9f190c659864d0d3a0b7424183b09c9b21241a682f31195392e25489329c8b0cc47224e01908a38044214e4989320ec2722c4ab1c8906360c68285071539166ff8e451c8f0e1417c8a829c8b386c19b833505f2390e42788710346121c6828e289bff37fc720c321105d37fe19b882710560cd441489c583c6121c4e24db99b7237fa71fc2f31c7b0bb44154e3b9bca20b2715c4871c5538e624c896c93831ac43fa87b11246270271bc5e30b9e2f8271ac5db14d532b64de8cb3195a0b7270cc7750e96080a0c1c1831c3138ce2ef8bc09c63004c00589d89c5f1a8c3528b7e9c5b07bc5a74c4b8306312a297c52f08d938ae0a78155025a017c00b439b872a0e6c2994e29890e05540a7805f025a1ec26a4cd490d5e004a327c64f08d9328e1408ca29a0b03446824e2783b21efa513c59b144d38960f081f5002d0e5e1cb839b0a9d388e24c896e9c4311340444e1f83c607640f487929c3b0ccc4324e1b8d8e0e1405d8b9a9c3306343924c11937a27dc5c48c110d992ade0f08ab69c2f0bb44654c29804e0f1a4e2cc29169d03562438d07138a039406a83a29c2b175c3204e1385721e4a708c6c10d4e2e622a8c5d90d89099613285509c1f17945ef4e0d8bbe1b0a705c45b061938263538487102e2d046a48a7b00be2692703c5d10456094a702c51f0a81380e2f286c291371a9c24386c30bca174455f813102a2017c125889b0f791eee52687ba9c031a2c10589f09bff2e540aa805f0f79105e34e84d90d9d105620a8416991b12bc6464dfd81c2286a6fcc053076e00ba05dc0bb1bf223e44bc83311bed37e605d8df91bed32ce2fb89bf13ee32ca6fdc1d7040e08826fcc0bb11f2377405d86a711f20cb462988869bef0be44534ddd8636237a6edc1f915d5251e196888681770be405d8947112e377424e88f708be2dcc65384250806376c0864ddd817637746cf4df38b1a15126eec0bb128e2a7c6ee4bf58ba208ac53d8253052a01925b9c4ad11dd02ee17c8b730176363c198849d12dd02ee4a38b7317ea22bc19b884f01be32445cb80bb090e1ec402381e500be00bc1dd8dc7895a22725fac94716e60cc42018425021a037c24380bb0f7e011c0f2805f005e0eec256893496e7251c5b982f91b8e213c68e86a717e9371e5948df30cc2118438286c319c2371a6f9c0df0d821b1433086a50d46247417c8be08937230424d88b8990332046584b73928e0cbc196831b1be62a7c24e8b729be721346db8bd696e722146db88dc928f251c25388f512c60cc44cfc2f91145160e2c185bf08762dca4a3c2f9094e23d4451832f094e228c4308c7f094e228c2568929133e23d46de8df300a6121c3ed894703ca017c0178a7b076e20d46fac13103e537ce1968882965715e45954df180a604926f7c4871b621ec26f6c42d0856190a6f5c0471bd307941104de183da37826f3c1e71a7d379617c88929bc70a246ab4de183b61ee26cec0d31b392b764de89f715ba23b26efc5271ba1325664a86ce9bbb215419c8bd71b6e21da6edcdbd090e1eda6ecc4870cd21984230846307420c44202822b0015375e353866908c2118c6e6822b0d8617945bf4dcd8622373418b4dd597822ff44444b69869a2da26e9c5251ba30b044fa4ba994de0f4c5d44caf877a1522340c681195e1b326e7c6430d9e1a743404dcd82ea04ea6e5c2c3138137262e488349b8f17245f04db18d4e0344161812d15e20c5c1128db1029d) (ReplayFast.packedGroup 6 0x37b41d68159050a09fc0ad88ed0fae03cc0fc84131b62121c60b852d0f3e00040b280ff0d9e190c3d786490be617dc30f85330f5a0ea42b8878e882707e456a87c1137a23b43e18a4d13ee104c0b280ff0d9e190c44286490be617dc30f888b0d1215c44f88da50a66345a209cad50f8226f447689f71bda36ec000415b83460be40ad41598c3a0dbc70d850100da060456a87c113ee1f2439789bd0716056427080690bf6064431386290e82104c3c084a9087d138630e836f1c3614040368c8b15aa1f044fb8181137a36ec270452d808e036c54d43ad95aa1f044de8dbb0f921cbc4fb828107162d340c585fb0c4d0576156861d191601b41fb884d02ba15f42c088690e32219a0aec1811c361874645836f00da18b43e089bd055a0fdc17c884f0fae23b4353850102ba0a1413f8e4503f218b43e18a4d0f8227dc3f5885d0002059407f86cf0c86218c32485f30bee187c43485330ae20ea442d400193ee00020aec1811c361874645836f00da18b43e089bd055a0fdc42687c90e5e27dc4df885710ba14041c5815902ba21a438c8867180a0eb4280862d0f8227dc3f584e18d4e0fe65a6818a87ef0cb41d7c2f9109d0ab60c086c70c3a322c156876d13e61a446d184a917a615d42be8843106e21145fe83d30a3a1a245f742ad80da209c0c08e1b0c3a322c1b78501055a20a46e188431b4616043e087c3137a27dc52689c5105623b43eb81f9075e0a1413f831502ca03fc3678643107e19242f985f70c3e21142998571075220da18ac9f70b0220e43f3800180ea1cb418a874f0f3a1ccc39e82030002126408043af8c3a322c1b7806d104e0ab444d43ad80d217ec0c886cd0c4e1cfc1cac69d18850e263f387230c5217cc2b58593170d0ab630e8c8b00da386c3f381810d8e0dbc353850105020cb41c5882b056a1b0c2d986d3055a2b543e087c90e5e189c4fb85fb03150ab62ba857d0b02161c4228843106e14743868a6683172b543e087c9137a1cbc0ac87230c5506063638e1b0c3a322c100806d070a214441681a31bca0cb44398db1090e339a0b0cbd7109d057e6d88487182e2b3c3cf415b909e21c46f780db1c5105660ac815b0c9a0b72036c06d02af0c7c68e814585f220ba036c61d06de322c363806d0ed61db44de89f713e6126434884a90afa16040608111065e050e41587f51152229444e88ab15d62ea42048207153104462c0857d0aea12a4353861d056a0be45e98837108a210c0f5851d122e1b4c38640c18402187406040cb93ee26f40b0815f158a0b72036c32f00d903064c8882c80db1874645833300da1f7c4f986910afa16044f7884510861c64414406d840218741b7811100da0e2c0c5814280db0ccc30e8c8b04fe1dec4f7806d15aa1f043e189bd149a0ab40ab80c101960be44498899028a2b14367864305b6192430f85350372052a0a2c165028a0b742de83ad0ca214ca0abc61d19160ccc15689ef15aa1f044de877b071209fc09f818109a6050417c88931132051456286430e4e0b6c2f985f701fe07e445584a902ae3602156c6a705f2393443841818c3a322c4f7849915aa1f0c52687910f8226f413f864f05f2224c44c8d81028a2b1432182db0be617dc0fc84a91156055e2b8889c828b37b4270816505ba0b6432682ad0d9a2fb42fa8e188287044419982011c36140430e836f19160e2c0a18145030227bc56a849902ae1f0c3e485fb0f221cbc1ca415795aa12643e187c90f221cbc1ca85f702ae0be443888ab0e3222a20abcad50f921cbc3e18a4d0f221f044de84991bda193c6f282f91b762264392872d1b9e1e743c68156872b37b432186cd0c4e18a4325869b0d3a104c23683b1072a0fe20abca4d0f22193c1d883f708b21a74254846d087e0ebc3158c790a5a1952088c3330c3a322c3538201105a20a4088827f0bf6305c36188430b66368c2c0864682231874645882b066620a4100882d0d4e0dbc70d8b9104fa0a1434081e302ae381c60b86c3108617946d18581157e1f04254883714ce2a4c2738465022229bc2468845079a32ca5c8c61d191620ac15a833310521a9c09f820106de1b1c1c2838b0302062c34081e305122d3c5bb86c30bca091455f8317062204d41c04b7794f600945fa464f875a16f432749ef85f20e5e1cb88708ef71874645828104fe0a1470d8de505f221c41cb88991bda140456a87c10f8626f45268dbb0e5a1e7439e88ab0e3222a43bd86cf0c86373c324861f1b211dee26b850115aa1f046f689bd1b761cb43ce873d11561dec26f88a516ee39423bdcded0e5a1e74724473d937a17dc7278bec8d03187464586a704020dbc41687e7106620ac41482b503c60b4c70380bd182e1b0c42185b30bca368c2c08abf0f821f0c25989f70f22293471f86808e33163472a447f8aea15f42c088e31caa23821cbc5750afa160472b415d9bda17dc5f686290c4e0e5c321869b0d3a104c046815d0e3108061798201105e0b2618d8e3c8403187464586c71b7a08042ba857d0b0232e4700884306da2ff430b42018c3a322c6de88271c361a9c16a836f0d8e2b541768e590f821f2c415827d050a09fc14089f713c220a44f78c1710860804422820b059211fc32682cb17a612a40e488371c0e185c2b842c98d9a17cc164447f817a36e45c8873c859312a441b857117a5)) (q (ReplayFast.packedGroup 6 0x2fd6206801300d12ea62798258958b1a8435688e6953735540054811927a2042504c4bd14112a660f18c6681cb03946ca490f83c60b4a408c90f1022280a0e0c5ad03812a4e609869512a12a1610281c694ef09d41c04a6783b20b4a39ec6af0e79296e0a9814f00c6016c6c243ab8756018c6a4499d866e267220fc41f1851289665285409323121c3d6491785f2227a2bdc2f311750dbe52a838506de20f42bd886103460be4451832d18fe220c2438bd102aa2d9467f457b86de20f4197899e86df2954000836f108625fc2bd8867122e2b144c0491790860cc4512457b80020dbc4bf884314aa0ccc444857b1cba26022bdc33d14490dbe533800114aa1b1c5c8857b06de245c4c886f705f2296c18d8e1094b71bdc5f488709323245c1c2886b111a068c17c88ad063623946d884871525245e11d832d0e861bdc17c890716750dbe2bd8b910002295419783330e860be443884a9113a112c1b747d791560f4c452474385f222b22bdc743122e2e443378a55150a29dc4c8886d1532068c3e087c3137a29345d4888f052e296c49a857b130e164417c88af15061f5c24381f9134e2d946f587be94b7223c43682f900a622bc54188ed090e03cc4d38a9a8af7068c2bd8a5b0b66072412d805f05f22a0c24389a716ca1efa5d4c23b05f22e5a4c8c33105f2264254cc6910af216144c389350932014c54c896e94ef0cdc17c899d865e22ba3a1ca671722000452a88c9133a214453b8a8f0e852e460008a55108e2b3c37b815d8d8205743624ad1865e20aa567c849066237fa562ca8f095224ba533c2f314ce000452a88470dee0bb44158be9065a20a2533c2f310920cc471e49c5801a00143de4917938a0d3448b88be938b27141a68a550002299c6d08e5f11912a661e98a2694cf0bcc5334a8f8dee2a3a549ce2b01b6005a533c001138a0d1c52a882f1cbe211a4e2c9c5069a299c53bc8cb05f20cc44494a6785e627161c289c51a4d295636383850176386c41e49ef85e622fa4e2c34d05da20b24c8cb9704762a0c45783371c85245e179883c83ff0b6c16e81ff03fa1c42484c38100f60a2452a48d18aee1cfa44dcdd3072d1e362d98d3682170ee42cc81eb0a8a31d432c865f0a42042a3c0c38308e20ecc568477b9116121c6a487ac8e83199429283ac8e7f17dc65142a589ae0a9239ec5a9062d062e33086a30d4a062a393c2ab16651c8e4de845c8d030ad44ea464b8a2e32ea323c5d50a7d187e07580d90f9916be358866a8aa71ac4593452d8cf63042294c487186e341a270c0e702a9120e1d28cb088ff035c07387cc882727dc4de869f192a11721fccdb508f10eb61c18d10875303ac3d5439788e611c41c180d707390e5607580d9002d01b607c89bd00da369c16c4389890e30da1b7c59b14ed0d6628f8d58862b0ee42cc82e994ca37f463a42ad8d4e1b0a142c0e113d908061e180e108f1072e016839c83231184593847901c20e843ca801483172c9c23841818d6200520afc0d701ce1ef20aec5d91749056e48486c2828b1b0436286610e6a2e920a1c0eb01b21ef207fc1e91c4d00de01b80350aa503060e5851b0a690256345820b05d10006255800080df16bc0e2852880db19ec4de89f718fa2cca034c00b002a3082000c66f0c3a0dbc04a80010ed61db44de89f713e6126434880c11b4612a42be806905f2050c3eb81f90636238c4708cd911a901a6254882f17a6210c41b88451bb62e22000c0950c3a322c0a2815b05f200041cb831b08fe21d2000c61d19160dbc70d850100da02540ad82f902ba2b543e087c913ee1cbc6f68b3b0302057c60b800100d201bc13f8357181e17ec0c888d111c21b34313873f180a0e52000ce1b0c3a0dbc04a815b02ba322c2808ad50f82060415389bd11da062c17c8b3b02be305c3eb81f913ee37b46dd87c3149a0c6c47188e104020a14000816501fe1b3c32188dd0c9217cc30f8571198614ca100ce1b0c3a0dbc04a815d191614040368ad50f8206044de815f13ee36ec1fc838a831727dc2fb8bf11966190c24184d7195a23720afc7c1137a1f5c0fc88ed01e627dc3498bed0d9e1b3426b85f30636057c47141818c3a0dbc04a8c8b1c361404036815d02b60be456a87c113ee37b44de8dbb112a1a7c5c4845d06ae1b3c3668d7703f203cc1ac84d70be60004142838b031616cc361815f8cbe198432b848f07d10576100809502b622cc18d8de482b718746458095028a20a40ad857d0b02211438c884282b702544178201105a1874645836f1c361404036814510521f9c56a87c10f9226f44fb872f171211741ab8c0b03f20d64422871910860c54142838b031616cc361865f0cae0e220a2c23b063a051459d4159870a209c088c2f902c1025603682010c3a0dbc6458e1b0d8e0e143538181055a05643b5876d137a27dc4f9862d09321a446d181a3095204442ba857d028623b4079832d012a36c42438c170a5a1e7a0acc2ad0d8e386c30e8c8b04021a9c1c2815d034605642ba857d0b02161c0ad815f012b1a9c445888910fa375470680531b5a359c48d80db012a1e4a0adc1a30d4e08ec19682f9115622a444e8e211c1a014c6d68d671a0a036c04ac1db040e019c04a822082b31874645815d1c360ab40c086c706de080403686a70a020e1456a87c10f8626f44fb8a4d1b76) (ReplayFast.packedGroup 6 0x207425184b11b7625ac498897d08be32c41d683b31a3235b447183550a9a264c6ff8ad501e61c8c3e0454d8dee15342738d63159537fe34f845f0cde264c56a87c113ee1b3c18f84d711fa123424786fb1bfd35b615b8cf7055a0c5c3608d6d044e1bdc2f54d19953a036440e845f075a32c416a866f0f8e2824247848d1bfe0f7437d86f70a1623f44c2817f02d60d344e38139036609f468c809316d937fe28483dd168d37f6251896a9bdf0d840a84deb8772331a6f2c8fd093a25ac54f8ddb865e21a22eacbfd0786293c00545c78b8e17540054dbd91e6312263ec66508c631f41d04dbb894612c44b58ae91261341615b81d913a933261d98cc6995f0b0c0968d048cfb043421284870cfa121c0aa814f00be04b43db4b0b8a3a2c2a4d5c465091626ac27980ba990f16646574b23897a2c8a16fc467020e12420b1c13102a6296c02f892282030b7c16d8163020105160a28844823b04740568c8695970eec1d98aca98db1aa46364c5b90021fd4198882296b30c542cc8d931366076c1cf4a778f4e2ef45ac47a7915e0cac4274299851e29dc14c466d83f222da318c09b0ce6229214cc28f0d860a6454e8a9508e619a423c83a507720a3c1d98dbb1b7a26341dd84630f3616cc2d4898312e219b431889890a2e15dc3d1c7a30d2119b6339866d0392316a336c5810f4e1a4214cc28f05321bec36042998cda0a3c14c8a771162240c18d88e9065a224415685e5199135d62518968999317446e74b119aea21da336c28f0cda29de37686c08f471e8c299466d81b203ac14c828f0f3619b40ad88908cdb03a443782f50666240a14ccdbd051e14042308471132a0e944a586fb142a30943768825130616046ed88b119920eb44378299063e23a214cc9830b02118420583ff055a0a642d985eb0c6629dc348866d1ba62c4253bc1dd056e1f0c52685330a2a0bb453b4ddb904a11c41d2809b0d221f2c3e189e1149a0c6c39488e9039e224415685b30a66145c4c4832f09260e5c4374dcf881a00540058013073a0e842384dbd851e1bdc3604dbb948611cc6dcc65b17e936c633086a50d4611dc48e800b0791104e1aa841298af1a7c62b4d758ba2383a693c46107052da605783128aa71abc2a947898cd20eb234bc6970b721ae23bbc7770f112d0e35683110b5a1b82227c44f0c7d2b46357866a9137121c414414597222da40a2868b0fd22d0c4e9845f15a2111c44d882b063620ba568cb911686274c22f8383028a2a744138ad100220bb40764ad19722117c3f48d1115a130a61d28af696d30e1469382ed028b2e4441681450f822d0c4e9868908be30a4424869516d220ac2238337104d30a63f4866f105a0d345a189d3172205143e0845f082620bc3448a9d1ba6226c0a18ad1104d2d0e5c88b4310560cb4197831b1052209c417849302be19e25a1cb911686050c33c4b4397220adc0ec8c2910522d0c2498157104d30a65c8833313aa209a31ec68908be19ac15b83ac828b20b43378b910d220514415863d10922a2619a83371052209c0f18b428cf311cc23c845f08c60eec560463d972215d43f487410cf2210c31e894f108e161c41b46798cf2368c4238e5d1cbe20a418e882e828b19bc3488575105a19e45c887e91aea274c5448145129f14743ab89951366076c4a74a1d88961bdc50e850902e230a20a2c8431b46211c37b81449aeb19e43448db107a620dc2c38585108e210c19888490dee35d461f4db19722117c65b8a9c8cf336c441586c7063619e44174db1925a2e4436387e912ce1a2422f83d314de277c0bd84fb09760eb43a082b70cd5369e24e883e97232e4441e4679870a0cb433c8db7105135d6254818b107935863a4845686c322f411283609a731a0c69c4c3b8b0235d20dac0e500be365c15a81b502a92f5e1198310935312bc418493f894223da0fbcbd7127e20c46b0889703ee10944d48c3a927f358444b802901a6037c3db885503ae0ce443b47bb8b221a0c49f41f783ee076c5eb88771ac2225c01487b701ae0ce442a41f79ac200a43dd8bd703ed1eee0e48d61112e23ec0eb88770b7e02f42c08da50f961f0c4f087ba9b4b026c51d4bd79ac2225c01481d70f6e02bc05880d708062f5c353831704921b0a6cac3ff081617aa6c8ca150d8136163578dcc8bdf0ffc20585ee935323fc37b86c50d821a944d44d6181b235826c0c4a311ed35de07380d70f6d356606c8b4e9a2f165c70a49578412255a687c7ad0af21e7a686c4af108932ae3548caa82cb05944764d0598861dc267fc4a312dd339e251896c96930aac5a44ce38946218a66cc4a312b1330e02f802f15f208ac12842398b9e38120dac16b036a01ec14a8238977f166c0f383b9177d191e593864680d31a8434382bb06e238345fe8d5515e201a2387c1cf1a1d13d60e9870e825713d40954c11912a22cc46e8c11166532e618d88e4995b329468a8870994b0ccc64ac32d109d2ade10f8ab698fb23cc2a34c5b840e071a621c1530126053a5f3cc3317ce17244464c29897213fa613c08910063432608c2a7055222ca607cc2717ca17244bf416f82de0dea53aca750bbe338a600c6eb17d12c06005844983ca29ea146c31302520c4411280891aaa34c4146844900b22c02127c24f025e054a30ac5bf180219aa0e8c1d10a6916b62d682730c29))) (q (q (ReplayFast.packedGroup 6 0x772304c60903b915762ae81dc8c0f184c0ee46018c1a07722c9c60103b9157e2af81dc8b23183c0ee45258a4a0772105c20b03b9163e34181dc8b1b1a240ee458b8b2207722c4c58d03b915ce2c981dc8adf1a2c0ee456d8b1607722b5c58f03b9083e2a5820e8ad315cc0ee45658ada07722b1c56b03b915862b781dc8ab315a40ee45578a96264a291c60703b914762b281dc8903152c30c447d8ab20772206c56303b90f9e2ab81dc87b315840ee43d78a4607720dfc51d03b9031e2a583d88103152c30d407f8a960f5a03bc58903b900fe1498392807b0e44188403b8d4e1a143778a46807307c428f8c46801f1d7c00e8532801b031c6474005801e0014006803d104601dc23580390f9a2acc24e8813153a2f4407187ab067a1fd201cc077007a208c37f8675007e00e400780050076003403f89c5158212c422f89fd091a2014537868509ae077441286950ff21a443e089f71812289c40f407f85f200f417d8c5a80ef00f441186ff0cea00fc0078005007600343ed8499094e12ac3918813102e1fa4348848d0f82135c27689f7104a2d8c1a68aae807b1bfc33a808100fe01dc01f800f000a00ec00686d10f8227dc01e87db0932129c2558813102e1fa424684d709da209450287fd0f122aba01ec6d1007e003c002803b001a21a401e8805094212c440987e913fa2a7454f80e30cae1eac3fa832f0d821bec400403d8da221a40df881b0ff200f20dfc03f00720ee44ca83e708c211045fe840c807b1b4443482990f921cbc3e18a4d0f8227dc4de86ff0cea003c002800d108a204c560847d103a00f415688d3140a120422e403d801e001400685b3037e0e941d985330a2a00f42398b2901c61eac3fa832f155d00f601f803d0cb611844a98572837f00fc01e8039168e11c40df83e70cca207c21b8baf0ae511f63e18a4d108a204c14c86c70f921cbc37f808100fe01dc01f80390a2e11f43fe82ad0b6614cc1d2847107ce287421b8abb103d11f63e089f70f860aac34f8a0508fa1952422c03f0076117c4fe8cb114de195c1d2884503b921a63e18a4d007e003c002803b001a1f3424e84ad1026201422f89fd14de195c0ee8cb115d20e9440d8d0f108b145c1a546d18dfe19d4040807f00ee00fc01e8039001e001401d800d0d2215d43918a1f108a1f3424e84ad1026201436883eb0772343a422c077010201fc37f86750d221c8c50f803f007a1fe4402857f0b0a128440e881b10261a2464b47f98aea00fc01c83eb0772289c40d8581103d1c8e2ba803f007a00e401d8499094e12a44098817100a0fb4368844b03ba15f440f46ff8ff21c8c37f803b001e020403f8077007e0bcc4e284ab13fa287a3c4c00f000a00343ed80011cbe207a391c7f90d1a1bfe40984a305e61fa2166cc11105d01160228de883bb1bfc0ee82cc886b1ab437086e3086a1f64188830f0586282221ac0110582282418941dd83ba22ac3c488691bb6222c37f843512ea068c4228155029e018c02f872290d3077419688aa8f130774455831b11c51bfe4c888691212261c37f88fd12fa257c0ee88ab065a0c6c445878911c526460ee86ff132223f2484c1dd0dfe23f419888aa8dff25f44af81dd115610d44ba89090dfd291603e8392921310d44ba86fb12111e2615685e50ba22ab4359881d0f12058a4c8c32f115525ae1af82bb062110d621a849d094e25ac54e895e931307946f147ad8baa04c46b844358f5a10d24c2c14706c124260ee88ab0d82241c3628c7d11c61794191888a908b034406d89908f5b077445587ad11c612bc42280df064a21a23d6cd0d0f5a222c0ee88ab01be0ce443447ad930a24243d681dd0f1203b4434823b05fe22ac4c489870d4e384431983911bc926260ee833d115526160708d0c9213034c686478981ce035c4c8477b8252396a2a6c6850f8a2e0a174c8bd06c208940a48256859b0bec47e424f87720ba20eec2cd0a9a358c4c3881d055a07744348d190ef60b440f4824e85a324742318d20849f15346b18987059a077443482ad0d4e093c68c877b1ae204b46dd41dd8a9a0b340ee897505ea23f415a8333111637fc48741dd8a9a358c4c386a705ea23f43c488690666222c522898503ba257c00089890dda241a0eec2d10a9a31dc4ee81dc85a31e242a68d63130e1a9c15a82f505da211448784ab12be03ac06c82d1120e0ab46e187ad0dda17946b68633044e05d448447898a9a358c4c382f511fa241c72f86ed130a2624000878912bd358e17c8d6310d22114255895f088e37f26b1c2f5066e23f23c4c4470f1124c61a182dc918f1bac4ff46998b2a2af22a6c8e30d3225d42a682cd859a257a2a6c2f511fa0c846b18d1901c621144c382ed118e12c4498854d0531358e54e878992d60be425188448d330bd447e88e3095e1274253884512d6257c54f831f10d10b362558788849f261c434877b0ba2380c166824f1559131634c84c50d71281634f8a04849f03a44ea824f1ac538062258d8898fb1a943518aac88df11842378c7c9bff038c6864dbb83b21eb26b1c1dd05a5346607480dd12be25f625588448ef71dec3c4c2f910891dee40e84ab12be2754682878883bb07bc0ee87ac8e4704c43bd46ff930e0cec19e83270dfe222c43488e30352121c27087ad01ae2d92270c05f09c115364c388690232) (ReplayFast.packedGroup 6 0x380c2438d79080a1f3409682c314b5101602f8df516010e564a3895b03ce386c584832f10ca37747018d6b1c110e3e07c845c85d308240444199890e0ba400b80d71c5505de160822d150900ee472803b11fe05dc4eb898b0b4e262c2028395002e118c0cc89f9186a17b43588317062608941248363071e3564456833d10d6035c5ca45e98022089c2438dcc8b4f0cf419d886b090e223201ec23b0bd100ee47288ff02ee101401d8665120e2b243538395007a005c0cc849d12da24844d64199802e21ec0578198807b071401e403b8076263447288ff02ee169c607846112fe2b24280899b12fe2b245748ac08b4f19bc56486a7072a16cc556845f0cd614ac2c68b470aae145c1d287a2880b0e542d9840b0b4e16942028c0f17ce2b24565884715d60bdc4564aeb839e1d7c3c58aad893a25b23c5c45f0b1a19aa202c98b072a1cf42d485a708161014096886b05ea051a202c98b072a005c6e68487111a17a419d88ad03c227521cac2c10586005a0bbc8ff080a05dc2058007072a1e2c5568d85167e03844238acb895e2b2660e8906955b039c4f3478b872a0eec4998907095a30721cac395078600b401385e9052609421cac98b072a22b456480070f16279e59f8d5315591e2e2058b3f1b0905de20288ff13ce05dc1ca88ad0f16262c564c0e7067a21aa3c5cac9167e0c44330878a82ef0e54456874902ee21ac0738d52872b002400382b5072a0b4c71281ef0bd1279e48383910d4e2bac188440593ce16a43538009000e2b2c1ff85e5046a020c138840502760c4c575c66907052b2e2d48d271869279e4f380e70b5211e4564c3c3083a179a4f3c86b0012001c0bb88ad056a0e541698e25049217a20bbc33d1315051e19e88ac807723fc47286ad06ca00ec0a386ef0dea25dc0bb89e7062619a416082c3002e12bc4238ca7158312b44994005800a31724c2c00513091536002854c85d30014174424f800a093a168c00505a111be002846e956700146f74aaf800a32ba0eec00503b92ab60028d6082c700140b14361800a0d8231ec0050c792a5e0028aca94eb001454b4413800a104a0e5c005039529ce0028b5890170014405428d800a0a32034c00500d129be0028c2694b7001452d410b800a042a1cbc005072d1d060028740862b001418a4191800a06421d6c0050759035600280d494af00146ec4809800a202210bc005042d291e0028d20948b001468848bd800a22f2518c00518f5289e0028c9c854700141514a1f800a308243dc00510f5248e002892291030014440480f800a203a1cec00507390e8e00283a2880f00142034a1d800a295a4d2c00513490e8600283a08517001414543fd800a0ff241dc0051075286e0028a3084bb001412e4807800a201a1bbc00506ed200e00288028f8b00143e2477f800a1dfa3b8c0050ee11d26002874893e3001450d4089800a02224f3c9770b5227c44f38005002e21ec00989f9883a2b224f8c5a9044e17b420e849d196225b24f3c9e701c226b24f3c5a90f16118461a87d9883a11e23c5c91d13f2179a0bbc6ef0dea25dc1b286ad122a197433482c10586005c0bb86e90b4612bc4238ae301c224742f34177922a0b0c16080170cd20d941878177141211c400280e7078600b401185e91102330a03ec00500f9051e01d88ff06ca1ab45dc8147122a0c3c32e866905820b0c3718017141212f40738199923a30d20a3c8ff06ca1ab40a386e50dc616b42c74147800a23fc1b2803b03322ee425e8177186a107456484791412051c5224199800a0d94356890d06261b8416082730fb21e2c1228977072606644d6403b91fe00ec4ebc2f511591e2e12282250f1500ee002896111fe0d94356803b10d62d4c4e289d70c66005c02f8def025222043ae84a712ed1d760d4875c93af00141b284a712ee1bd40d48bb9072617b4210841b02a2143c0bb807c938b1bbc483403b91fe04fc19e898b1c721bbc1b28685007610d42798c328f1700143c5875c935b12bc4234993800a13b455486e70f8926461038564919322d442889ad1191261e4a782f50f6d25f6002846b0f562f44404494f800a0e1449387bd0d8e02ec1fe8407134a373c3ed836f000214ac00b8c0f1add249e08c860a8923249c248460b800a1ef41ce83a1095611c43ed454b8c160da4372406f8a9601ba2d6c54b0b5907764a781dc92af255c0ee49759616077231ec63d03b9257e2a58b4292a734e40ee47bb8f7607724a1ccab03b924262a58bf691fb29d40ee452d8a5a07723a0c74103b901b603681dc812b02540ee48e39a560772469cd3d03b91c6638c81dc915737cc0ee488b9bf60772434cdd303b9085e10b81dc908b27c40ee482593ae0772411cba103b9207e5ad81dc903b250c0ee46db8db60772204c40903b90fa61f481dc90372e740ee434f869e077214ec29d03b9124e24981dc902f32fc0ee4813960a07722b8c57103b9201664b81dc90032ce40ee47fd99da07723fcccd503b91fd64f381dc8e1b1c340ee47e997de07723c4cc6303b91d5e66e81dc8e472c540ee46ff94e60772368cc3903b91a2e60181dc8d132ec40ee468396ce077213dc27b03b9150e2a181dc8c372e3c0ee461995e60772309c75703b9183e57581dc8c1b29bc0ee4209841207722b3c56703b9081e10381dc841b08340ee43d387a6)) (q (ReplayFast.packedGroup 6 0x21743ae88d6910f16643ddc4a11249155604d821b0c92304c3ef89f30a2e251451187bb1299086e04d821b128a15e441289bf1391086e04d821b129a15f441289bf0f82288a10dc42d0852026c3dd87c1137e20942aa857f03f2249410d8841910e210441c421b814a086c127c4af1071086e2cb82fb11e2230c10d824f11bf129c49c48c380a628d4453c32d10fd1eee2cb809b0f7620e445380a50d22129c2bf8939062a2492453c7bb1072026c44389250afe1a42443c88705f623c2443c331065e2544547885c90cb0d346f647bb8f7612c44928841908212ac49c48419c022ba40634825885210b42a748179a36258240ac5d11049140e3618e030a051f362438a57072d14b61aa852c8f5b0b043db40bb8f5a029425780ba8783039c3308cf7078211da05dc0bb1096295405289a1125a1f344248b6b174a0cb462988288f9b0cc43d647bb895e02923d6c0bb135202923bbc3b913e1187e008800901d910fe1e18b3e869303ac716428b85160942144c195117a22046ab41d3852a0a2404440a5887e23e40e980a506920cf4432447f8b1a0f4c65b4349887e23e430f88df06920bd423f88a686930d2424388bd06c204b40a489890f9911fe0528349090e23e4149825d12b611fc5b284e10f991cc60f385d70b2e094c13986388c3f10fc47c81d3064e029227ecc430ee2053a21fc43f108213f46fb443f869210fc0f188a709fb0cc4052443f887e0294255895b0662229c05286810642237a21fc0a5066e21921a4c0a506922ac447c44058a4a081c3dd40438822010c3bb843e86930d240e943e78b322bea1ecc573102d0c561dc8053062a364c0ed81ed018e287422f80d308e90e5629083a28693029419d888685bf163c29186e084870a2c440824302522aca168c35517d906d61e982de814b029445382f9072a029445388410956256c168888703c60d240748d7b18ce06d43e6434990820e5447c8865014a229c168888703c625e417684ab12b624b44b3845f063e237c5ed86a7169e187c11385e9062e12f46db87c714790b461ca88f91c3a08ec1ca88f9108212ac4ad8979014a229c074831d11be1a0415681e91afa0b440968d7084ff09fc1a4838a872b02940e9c2f5114d02964bc839507b202940e986a50d8623e444383e70c3a1184352840b07fe026c2f5840506720c8c360869110ca237c50a86ef0f961f2439887a513c21cbc46182a70f5a02f423f82cb0a420b046e882411aaa17dc1b1858d09f91eb61ff87ac880b11842c3899887cf1a9460e86c083a7029444383d9072a25e42028947118623e44bd8c1d07ce2d0440a8973077e074c23c847f12ed20560e78581128233d43ac43e7925a0f9c5ae881487cf259c22f892d07a616341f38b2e92f70c8c4fc4977867221924a3c2f111f110161ec840487cf23e41f389770d460e944a08bfb12e525060e785810b7e14e452687c315aa244e50a894a902b25cc2e68ae487cf162c37c82a10b92164c31c41d38bbe076c62440a587b210141ca897907b226bc47c884107ce1b0450a80a510ca074c56043e792f21a84353897b11be0294192886483a7210406288f91a9a25dc11d809b102a244c4a082a707ce15f451185f70f461d643e087c911be26f43978dc3055a25cc2d981d306f6189c312808f13350f9e19288df055a17945a0892d0ae60f9a1bdc35b0bf62d7c45b40a592f20e541ec88f91a9a25dc05289af05262c6c5a086a508c235ac36189730b6616046d287c3149a0dec6a145378a4a251a1bdc979072a0f644d788f91a9a0a4c0528b1b168235ac4b986a50d8616cc4bb85811b4a1f2c4f087c3149a14dc0e681d30f8227dc4de84610136205448985150a2e0dec46f8357150a230c4a38396950b2e2422e820301ea307a4a3c56f057a19aa29bc535128e14e2052c39512f20f6447c8d4d12ee026c40a89130392079c0f281d712e61f342c080a508c61a443e087cb0f862a144de89f713c229344328aa108fe25ec23b83a50e3614dc1bd86510a36237c006835706fe1d2c1018b8915830bc44614a85818a1f2c3e189e1149a0c9416588df0ca22dc415649af8ba21a8c3614947874a194452780bd05950f664bc83d9128e176c18d82ad11bd0f9e23089670706290c306858d07a602b465b86db0f990f661ca8979135e0cbc4328ddd128e0dee4bc86a70d86124c70185d108fe0dea122c3e70b1e19ac524831306220f643038135048a011404449af950a26bc1c287050d421b0a4d7c9470b66026c4bb8a230f8629342be823b0bc217944b989af0a2e2ab6614853280df246403789ca950b0c6c4fcc90711bd0e564bc839513f21b144ad88f909562104197831b065a219446f8887090e35e454240a18a46162c0504a8592f217442f2837b82c62d02050c6e10dbe18e4050817d100609ac1bb837a93f3336c5be49ad8e920c4a1cac95b072a2e6a4cdc1ff06ba1d4a120c241047a189a1cac39508091e8e2fb809b18ae169e5ee8a22880b0bec47c439592b60e544bc8e1b161225ec2558841065e0cb443288871c0610146ee8887090e0b0c3e68df5001626bc412440592f2386c1968887065e21944bd8b09095621046ee84871af22d8452d880302520c441128088872b25e44ad809b1c36309451187c3149a0e544b98d2d110e37744bc8e1b161212ac420832f10ca) (q (ReplayFast.packedGroup 6 0x10ac492898915d224f406384a31b2620e2215c1dd085526be11689af1083210449249af8772165457389af0dce28845bd49af897211c248ac0b50be11ce61fa83f307e201cc038806b0cde19cc39c895490831e34215c89f06b30be42588838845b2724492878d113e2724492842b135e221c1ac8955045a1b9c6228685108108b635584610a1a0eb423989410986004415b80e301d205ac09c81b3011208b448a4359816a19bc54987df13e62b542ba81eb05f20d6441c86e7096211844ca89249393272421549af885626bc4e4c44b0a1126be492842b110e0fd41f983f100e601c403584a11022266e22f8c80910f111428445c188a21f12215c0b512a22534215899b127a19cc4cc81dd113e10b421386910f821f244df872f129218942d985c110fe07c444385409337251405a8951129a16ec4cc842b127a10b42138673118526664c985811289264e2be81dd113e26242c38924931307ac30941dd87ea0fcc1f8807300e201ac3c6821b124a262446f858103ba20624c4c78d124a086c05a895107ea0fcc1f8807300e201ac2d985bb103225de2b681bf1579230e38e86248be32a4c2aac5f10fbd10a605a8951085a10a421385548857253405a895108be10ac21688c312aa1a5433786cb0fbe27cc56a8a2312ee1634245497387a6122a461c68513be230c44f878d043625ca461c8c30da220e24bbc57d0b0e25ce1e989249187117c51e868511861b8c36f817904f202244a0c50d013e1422461c6a90d561b9c2588aff124902d64a080b5183625344b988f117d221fc18e88c28db71e041db8d50816b02d44a086db0c3a25dc4aa86a10d0a1bb427686e30dbe09e448489fe92ef02d42be897311e21b6c10d889f07ea0fcc1f8807300e201ac215842d084e000449c844718be0bb445d834d13f616cc18f82ad11ad25ce05a821b05ea227a4a0c0b50436227c432c4af12ed1f9624e893c8db71b6c49e43518a12112c2e9862f06a2196c36f47e3893224e236dc0b504361b6c44f47618896190239cc4ed102112162558838816b02d449287390f1a227c15b84848e7302d449287390f1a227c16984b1095220e407189388e7302d4492878d113e0764242c78d113e0fd41f983f100e601c403584a9094224e4408845f075907862f887b4816b078405a889e83c312142b981e0890b2504478842b0852196c2c6858f0ade24f44aa88bb10ca0d3424c87e50fc624e43b08739090a20e4071847283c3078449e86db894625da0f0c97303c224e41e9845f0da220e423980eb01b211fc36d89268da3038c54e41e1928223c41fa83f307e201cc038806b08d60004255836f129a126441c81bf1a8a1b4440881e1036a072a4bdc525040e0a624b9c97312f324e4255897785f220e24b9c2f912aa1a8441c87410c7a128c49e4947952e11d24a0c947016a227c4ad8939095625024b3c4ed0dbd256e1db86c0928f02d444f857b095e250617b88388cff06bc28941ff8cfe07fa002c3850009202e1c2880a8c8f0ffc32340cb8cf6032a496c67b18ad23e633d8a04914f1acc723454b8de6152a383c2ff14ed1c162cb8bac8e0719bc64540bb8df202ea280c5010e051bf628087048a17140438344558a02115227dc50109f513e628084f8814b142c052450f8a1e0292286c50d0149142628480a48a27144c05241ad835a02920d8c1b10149065e0cb80a48337066c052419d833a0292273c4e7014906be0d780a488a31144052444d889a0292225c44b014913be27780a48a0f141c05245058a0a0292278c4f1014913ae27580a489d313a405244ed89da0292222c4450149110622080a48de31bc405241a3834602920d3c1a701491bee37e80a48def1bdc05246ed8dda029237ac6f5014906a60d480a48af71bec05240bb8dd61bdc05d40b5816a086c3c689250ae60bec2bd468b8bbe1a2a05ac0b511e107762b981dc816b086c05a8719114d1b9e00a801300161da205ac0b5014a1b9c47888f911ae0c7c42e84af10721274253893d153e24e247cc78d124a02d405286e711e212bc41c821b0176163c196887f102a1274253893d12720f4c20489ab152d1b9e05a80a5095e1a0e17d8838816b086c3c689250ae615ec17d80b48af720e425584a3127224f42c683d308be2a744fe838308fe02b436d8768816b23c405a894502320dbc3c689250a020edc47886c11836160456a87c113ee21942bd43b78cc21a8c3528780853316341e98560816b1e34492895505321a8437689390956126441c893d13261e344928299127212ac41c805312aa1bb4350821b0b1e15cc16383d3081213b455480b513561a0c52083b70dce200c16248df8136314438ec71d0f692106250893c8f53079c4ba478d896212842548839127a24e417d88f108be2ca4197885c8ebb10ac21684270d2a31ba2aac5bb0a2e1ea210dc555014a086c34cc4ad1249086e2aa80a511be086c28b89450a2a10b421383b90d3225342be8a590f921cbc3c686248d331a642e985d712a20cec43f45558436145c4a2875d129a21042aa895500fe2494250893d0d0a31cc25489388ebb15544aa821b0a2e25142168427013615f43ae88f114461f243978629050221fc198831b12a22b143768a368ebb15544aa86f50436145c3ae887f06760c8c4a888c3920e235a3aec94505262ae44a8833d064e) (ReplayFast.packedGroup 6 0x26d20ffc04f03fd060e02781828a77013c625451d809e1d4a1d3c04f074d13560278bc28983013c61544bf809e280a25dc04f09a912e6027870a894b013c38a4485809e1dd2216c04f0f0d10ae027872c8853013c3924075809e01d2213c04f0f050fd6027871687e7013c388435983ce2cea10ec21d06b10fc61da8d3687cb082c422435983160a4409086a50d46197c41a8013002a002c0e58d3709521e3a10ec12105220bbc0c5865f06b2087429f83b519ad0d6614884a705dd0d3e26b8cdf11250bbe2bd86c485230484352829103d62fe2148c1210a761a8432b85d30d4a1a8c2ef8013001600541cf834f0d1e14ac5f2818b106a00043db86a719360bc43d18de08243048414886a50d462f8432f8bf90a8e0ed444e818b0952228a148c29103161a9c32f83590bbe2c5c2a383b50d8a15ec58182ef0646220c252887c86b31a9435186a70cbe004c00a800b171a0e7419185470bc22f02177cbb511b50b463e08ad485230a440c586a50d462f7c2ef8b0d05a10a4632f8a7903160484347866f0d4a1a8c3538291106a236c4b085df12ea169c6054291800232e445641218522177c0908a2c85a32e1447a412185ea1a3c337865f0522177c2a085750a8e1b1417786910f8227dc20c8b1703161a8435386930242233c53c897505da23fc16888b485df0a442ef865f0a8e0ed40c582f905cf24a4167c4b11079048633784ab17220bbc06e81211b422dbc367825b09ae18d437e80a485231a3c35286a300260054005898684ef2f7c00980150016253a127c13f01d9086e25c82e6842f12fc260866a83bb130409e40d58b2e31aa05ac68509da122a039c1eb145501ae0ce8088809f013c49c84ab107201ac10d891680e311340d8850e80d703544a681dd128a0a443da89f3009e24e41fa83f307e201cc038806b093212ac2548811107224941e980b5179a368c45d40b587ea01ac039807107e20fcc02789390932204425381dd128a03544a68581016a25442dd873909da1d744aa40d583ba0354027893907ea0fcc1f8807300e201ac24c84a70952204449283d30ad6112c10b83ed1a02107428485130c6e1904277877e842f15ac027893907ea0fcc1f8807300e201ac24c84a7042e2042116c3d307c9085e1e9821588960f920eec841009e24e4242822d127a013c3f140d5809e24e41fa83f307e201cc038806b093212ac25488111072249406a81dd1032085c10a41dd809e24e425380d50de225341fa806b00e601c41f883f30932204427684a9124a07742558839052216043da842913e60f4c5908bcd1175085e10b88f1009e24e42558839016a254419a8321066e21fc46b8dc110b9035610b88f1009e24e42548925095602d44a889550e020dbc198833506420cdc2ca889f10fe235c06a885c842f013c49c84a7095224940ee84ab10720fd4035807300e20fc41f98499102202d437a86fb12aa253454987e10e5e0a4440c8217113e086c116c58d0c1e06d41038409077a1da210bc04f12f1085644f821b042d077633883f500d601cc03883f107e619cc40883d30cea22ec02789390e722f34242404f83ba0fd41f983f100e601c4035804f0ce219cc33a88111176117c25689251026093a027c1dd0d3207743f2804f0cca085444f821b0a4a33ec306421590ca0772027c22d128a02d44a881dd07ea0fcc1f8807300e201ac0278277129a16ec2c084ad11be1d74214849d124a227c4aa8811077608542c78c4f08be250c54b4277809e07741fa83f307e201cc038806b095a12742578925102220e41dd859b05f2227c10d858d053206d41038768809f077413b894d009e1a6213bc22d128a02d44a885bb0b02237c167404f84ee20e40ee83f507e60fc4039807100d61274408845f009e086c167c2cf113d09de25781dc809f15ac14c870d07a6183413b83eb0212013a116c22d113e1e3449283b9043607741fa83f307e201cc038806b093a12bc4088409107108b611682cf83ba0fd41f983f100e601c4035849d095e20446c18838845b07741dc8698842b0ae415b876883bb08540ee86f50df625544a6866f133224520eec215045a2554378894d03ba227c167867505da22ea167c215045a2554378894d13321a4410a822d12aa1bc44a681dd113e0fd41f983f100e601c4035842d084e1f043e489bf0e5e0a4440c89930c4a25242d9835903d628fc4924291816a254421684270b761604312422d91e202d44a8822d0662227a116c22d07ea0fcc1f8807300e201ac17c88390962128c492881108be11cc176845f059e11fc0858579128908b605a866f0be1085605a8951045a085444f878d04360774492894d0ad61e2449e833111e2128c34142158856251405a89510c3615d44cc85850af22534492844b042a164c31f82a1052e23c419a887e842b112c11682150c7e0a8c14884eb0aca2a5c1f74215842a112c116851d0c12157c2b283ef152e12ec25c8a43059e19aa2b2c22d00a202240b88512842b112c1168d8b07ca0fb41d982150c12164c04484eb0dcd085631f82150ac91e2622584e707a61e2454b83e48c3708b439c861b09da24544aa461b927a1eec461894d045a1ce4215894508961a4448a87c112aa26fc27888250546186a412c5171049230e1168739016a25442158945085a109c2dd88c2885726bc4a681dd113e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29a4e4c62713921892510c44b0a1d28661578e0a80e701cc4ba4a1782421b02503ce1f10e1281637d86089287117c4a14a038df627ee0d4887e93f316d42fb8c0902ce27c6313862504c22726047851c936b0af454049af8af61b024aac2f112a9264e379854b0e42143a4c2c0bb120d25561798bab110620a44c28955058e12bc251888508be1a344c984e71a0624e42474999866e223a4c9c99305e620a425188850d1a2eac441845f130a21dc4aa8331111e377c1cb8d1493270bcc5d588831052128c442845f09621e0443e498783da1e4a4c2c87510ee0c6c4aa498392921a024a3c6610d461a944a343ad875a22ee45d847892f7275442649798ae625ea4b9c5210fc92556176887092a312bc414494387a618344a189de929b0f5c568494981d211cc4a2c463148d250e0bd84fa927b035c07383fc8733173471940a9815203e41cc42118422285a46cc59914a608e42b588d918e924e61c18a0708e505ce0b984c2924b085c261463d8b3618f248bc5df0b9a004a48ac3a50e3518f6029863c91e3034c50c48df89422292015c02b146109161eb85a30f160fa2037c06f0489235e1968016816b117c05a41ad835a066c044489f88c60e8244dc4ab08d62c24090836e86ef1a142f886df128214341bb880304f205ba224c44d0a2501264ca84530a11005e65c889b12c20cbc43584ab108e112444684871b861c0c4c688c3002e0124725489b911a0c6c197833111ca21ac44d898a8893227c18d88e5111a1a9c197886b090e226c4b084ab108e0dbc4c688c3002e37d402f84491c06002a44dc4870d4e1acc361889b02c6037c06b815f01ce249a466c4a3108d230e35680d115e2200c1b98375033e2e5245dc46307760e8240dc299103607e40798812913f0cc44c5489b865a2f9a43fc44b0a2505860b088658946209a1d7c6fb1ac905861d781610cab0bec20141618caa0bec16381610d4e21ac05d86c08cab18b43e18a4d058e126443089dd05f62154196884d02c2370c1568dd710ce16cc1c184710b0225f41d28b0f0925167634d859d0ca921762bd8b2d0d81210605e8a5c82bf20bc413889b02bd20e60df8589136626442034825829e00940a8481981622da21f3c1ed07cd1e6e0df8540888b2844415443385ea0be4418442f8ba61b0a20dc0d901d60ff21b0c0bb1c690a2e2558826851311141e340218d660c9c19e843311d221bc24380210802102c1158d490f36017c0f2828a8043090c14489850042350435881311566016c02f8029924626b2010c48700c6054409681290f3600a4217802104b6089420d80a301110a262438d4b06c205240968a7d0511204e04d8b4a900f02ec37e45678ace18ea3f2c59914c91f8e00883ac8f770bb43dd87e5163e259417c884b01d21f8a3f2c80705f2212c5aa82f9163e25943f28ae9166d1f9658f8965131e0be442587e5119a260c40987c3149a20646128581051e062c65885171745206617c8b309027368c2578c248fcb0bd43f2481183d60ee40df85448fcb2c7c4b282f91096240c3f288e9120e263c3f180e9100f0cdc43747e58642252c4c747e3894611cc22f89708f770bd4481478d8b36112c1f7478981b603443cd43eb87da10641f54529866e0cd41908861110614a446d42158b3608523c3c6e718d2228a3c1c4d7086e1422194c32911b51dfe0d380888eeb1d241884769866a258a035c44b09da01c42a5806b0a1d1d8653588da8e23022c0ff46e78e22220c3b088db05ea23d419a86e68ec30bd43888883063a23d238bc29715bd1c4638888db0ec21c5c4b147618d8a1d844b185e50ba2328441a471786421c5a3b0c7170e22186a2f3c3ff0816179a3aec4af0d311d4e07288608e7311042894715869a1c52388c6e705ea23d407287108e5b12bc1b7472585f23232390c19d0362022238bc2f511e91b9e4b186a70dcd1c5617688be8e230cdc43046e78d82258a1bec121187d0c0e2ec8dc8812704c46aa86b101260c0c3b88d668607024c0f98883066a0cb40a888a312c601e403d8a750605024e0f98883063a236c19688a3056a0cd44b186a706fa024c3b8437d83e6220c18e88db066a258c353832d11460ad41be873d0d850df60f98883063a236c19a89630d4e0cb445182b5062e09c411a8009029e0ab406e842100ce01e4181c2ed0d4e0e1438a838083e70e141be84870e22228c1988ccd0d4e07cc181831714b60894373815100be016c03187db011221640be84688dcf1a9c18186e70ee10c0e353848705860c0c70187db00be079453d8251106a201c6b341f3890e2f4452d82c303e61f6a388c37d090e0ad461b890e86fb0e1446d8c7f0642228c4b1871101ba0bb41c2837d0d421c56646868e8e2317fc54c8d970fb51c2e63f88a28dcf32340d3469985f220f2347c6ed0d811a0e24e89588c83166c31c463d88960fb231ac4510a1d186e19088da8c13166c3b045f18d0a13b437143e58ade0f92072c487056a30dc27e83ab01ca1f6a2dac6950b4f169c5f644fd8d6204c427e45938d5e1ac441a456b88c226522b2c45f0b1a0f4c245856b0f110fc60908bfd1c1a004a1acc4d70523163422f897280631c84018421d84521744129418b8e8218f2090c21d0242062c47a86a30d4a1a3c13b82910cbe0fc45c2412182421a9c0f58358809f013c2da455f809e) (ReplayFast.packedGroup 6 0x139634689b487e317545fe8a4f08ee0fc400a83a0891b285c3628db10d810b2e25682ca8913073c29c44219c1a2ff45ef43ed8d3e14b2165c3db00460fb421086c30d1e1b0448186f711fe19bc2c3848908022ff447d86910f961f0c4f08a4d0596225c0748457079207a464989d488af03a423b8b3f08c6291c4ea42cb8b66073c191870f0a6a14e44678651074a0b2c05e8477167e196c22b873d048a05d410582090701122621086c307b6122420e87d91962037c4e9448997be11845948449896220c2210c6a7119e106c44b80e91659106e191802287db15ec0d489af120e198435186a51b9e0b463628e61123a108428780d7045b2c8c0a841c18d5e06a4073814f02aa354c094802701122cfc6af40318d5e0b045eb4023804621f401884a9110500c652a80238046221401888770946106a011c023038102e656e82d08047008c05c86c10d461a945b58bc0817308b427282c71a3e21d405c822d006221dc17d882909ca0b1c68f887500461d240d284af089108b6426822d10ea0c943f1422d909a1f8c011833d120e223a05cc45f017235546b98b6b17821abc578831104661e4a05cc2c1058635cc3c94023804602e44a840b38afa27dc4de85f70cea169c3268cb305ba2f543214023806221dc2bd86f50df6223c448888d004615cc2fb85750062255443986750fde166444485bb15aa16d43e4835d06b601ce39789c8804700c443b86fb111a1bd4448895510e619d401185f70afa01cc059822d079a14542a789bf05a101ce011803110ee15ec44786fb111a1bd444883ed00e6123432b865d006221dc4aa88730cea16d41a1835510ea0c4c17d87c687db195c32e857d0bee00c443b895510e619d43f783cd09122b542da87c10f920d0c1aa835d06b626fc3978875139232f418985b3111234fc17a898710e202bc6d98a22845b008c01888770af6223c37d888d0dea224405983cd12aa21cc2be85f7006219d43f78ad50b6a1f043e4835d06b626fc39789c9197a16cc4448abd0383220c2558829017300c451940b3804600c443b86fb111a1bd4448895510e601cc24589df091a34bc3308465110612ac4148109016611042268bc10112357c43a87a3142502ce0188877110612ac41481af014901ce01888770df622342be86f5112215ec447869509ae15546044023806221dc2bd888f0df61bd42c683d300e621c44a4884d065621d415a802305321c343f481c10b56102c18b8dcd017202cc306402380e621c41e9858d0cbe1994292848b0a0a062c1f6822d1106008c3c984ab036a20a2039c03110ee15ec37a86fb00e60f4c2c68891111e1a54446895510e619d456a87c10f8626f44fb8a4d0c1e145433281bf0916222428285bb197608b2307c70d13d6206a039c3d30b1a2234447803110ee160444481bf0c1e1c343f482090382168c03988711a3e0cf443a884d1076113402883ec830b13b42f880710f8901260c2835d00911f8e3f1887089cb21c4272846b140e27523f1c03105ea21da26ec45f08fe290c26e46d18af6256a272c66909ca1a061dd80eb08e9190630e8a390c8113762c6894288370bec41443f399f60f620b4c45f0b1a2b72018c031070a10945cb8a3f02d228f44c1887482d321344cc80318062129c51e8875006205a400088910dda241a13fc5f318a905a6018846b095605a41b78891147a21d4353868f094e00c20b4ca3d10ea1acc0c782ac8063220c52b8031111a1bdc05d8871093a22143688a57006222344a886f6809303dc06584dd02d100c644180310a5628f443a86a71baa0124230899510f900c630e888314ca1a042f58049083a21f40188871065e21345b58cc7110a128c414403191062994340861d0bd6107451e8875056a00c4426897b01d2251423b4031947a21d415a888314ca1a04024861d0bd6107420785b312aa21cc4448da30f8629343e5871f13761f044de85810d4e21e43f1827f05f220a453d818d14fa14d429981c9003a00c416980bd0836046c0db83f294fb255443985150ca2145c599878b110929ee4aa887314ae0d344488a79895e1bb23f1c1891052038c23c468194ca28f443a868110e20cbc42687e314ef19a416083968fc7255443988891b461f2c51e887514ca1a04438832f109a0a9c2d285b30f8629344f087c1137a160435384570e7a0d0c0ba88b703f21f8c4fa824508be145c442853316660e9466388288fc7295c51e887512aa0e1432d86d507021ca41cb81c902ed1a0620582b508ae1cf40ba8a770fc604ec70f868094ef118c52389d50275299651e82ad10e9295e51e890710e92956024887c948312ac1b74a3d85fe2cec5458b6f147e11ac51e4a3f91060be45d54a3d81d2012443e8a07147a0b4a4c3c1db130d281e4418a070022118c1cb4983930621c251ecb45056e0ae41dd8792929321c451e888301d2324c4a482d2947b21c425582f710511ae66d680db12451a5e30086e8885b1a5c35c85c5085928d63768aa4945b1484160866a94571f1c50d44e5856e384a1ccc53318c2145c272404987b612842568885145a28ac4478cb10092266c20e86c4809332c422f837d02420efc35e839909ce25040244a2d8942221422f84b1105212b4515888f165215ec54e887701c632b2515c4a1110a117c258882908e6038c06f887114470cf442640a7855e)) (q (ReplayFast.packedGroup 6 0x1a5434f8849105e2b543e4872f0f6a210c6e1802305021f5e5a686268f6b05142be8ad50f921cbc3e18a4d0d2a212432486930bee2e441c28ca30f67008c3d3c6c31c0616cc2e88aad04ed1e96337834d0b4d1e8622f8463113e0f5440089728f07048450b842f0df9175e2eb80228eff278c0114773847611ac1c280a71b1e0ce41f1c49d10c50866113821907c5098e31582630c491c5e3388b2a86ef13b41bb470f8b2e379a383c1a30cf919fe225867e80531ac40d4813102a2209402d80288dff02c407641df83be008a36dc0150016004c1cf45d58956210a2c8c5250745043e087883e89df048451b41e783ce008a220c44b0de214221f9c335112d01ce4548585113900ae08c84af094612ac25888a5114622740398ae91152175410688b107e615ec37b8897115a2b543e089bf088200ac1e68cbd0fad1106346858d11260d3405943f3895e128c45284ab114612c444e8073041a22c457488a90baa32c41d283b702321af42d983f30056163428b8d7f0a650fce1db86bd0b66229410688b115d222a42ea8cb1074a117c1e687d707ba145c284853309ce1e8436d89bf197a22b2015ccb1153a0edc22f848b13fa32dc273893900561e045058396841b32c434284ed0dda277c0c2c3dd0a1101ce258889d0956228c25188a5095e170c44b807311621bd40c286a90d562bfc5f04073915e1a542e188970956228c25188a508be12c444e84af023201cc44a87a71a3e280c0d48ae9115a22a42dd83f30b1a18341e9848b09de139c57e8151029e016c0318d3508fe02245f08525041a16442b443f39146117c2fb83f313ee2dd4496868d11250fce28b85810f421ecc38340738956228c25188a508be12c444e8073132a22a2039c8af0d2a170c44b84ab1146128c452845f0962227425781190baa1bfc45685bb00e60cfc42781a907e61834178847f0f8e053a1f9c1a90cde17dc1f986cb17da135c1a187a5014a11045f086af0062070457887b087e71f743f08a4d0e5e08f43134073915e22b42dd84af0946229425588a3096222742ea85c3112e008c1f985170bee01cc3ee87e1149a1cbc383ca510a66189c312801d011e010a039c8ad0bee225c45785bb0d2a19bc3658bed02ce0bc436387f3112635a41ad80730f910fce34a866f0d8e117c30682f1092635a43e089f707e51bfe2ea866f0df6112c2b28a03109e0cfc01186910f86293428b8717090716cc24185328b87170c54145d58af21752344c6ad10061ba22e1c99d109e170c5cb45d58aca160445645c38962227425588a3090e34d47148b2d155e11e41dd892685370a6c01145b78d2a1ed43ef86250f061b2a0ddc1bb03a913661b983108893112424fc2f50e0d123617a884e889318b43e089f708922a84437445789562182224c2f110a205844318355055619d45f8892d0be60bec413862d0f8226f416d81f90ae21086258885a87e3117c20942d1895a216a165c32519dd0af617c88a4851320f44158457104d08fe26c8ca8847b08fc11e8a5084cb09a413240a18dd6163c35086ff01420e3434442838242305a13fc1970efd09162258288819f112447740a784fe0b2c01180a711de0a0c122812117fa383406783f0850715ec0d489af120e123433086a30d4a039c06b82d113b10916497824505ea2272122caa1126e091437c8933019e16fc3378a3b0f8629343c983a508ee117c24e892a848b1234067c0df095e20da053c27f0506029c36086a30d4a373a053c28304fe008c05386d1076e364437b86c311fe033c47d85eb048a03a468283ac848b16042d98897039e091423c83a51afe14e2122c1cf0b0216cc05e8d770eb222d43af82bd0ade083412240cf876e1b442b58420814f09fc2db85c3112e02ec403870f11fe09fc1418c3d0d8616cc04d88eb0ffe04fc01188fb0bd616040e785a50b4616a42ea8b5d0eb228ec05e87c10f86254c54e89bd149a07e447b87930a6a029c00d851b093e033a2eac8b512321f8c06f87728b8716dc141827f0baa170c3f1ca9d093a26843ecc2f311811e4e2c084888b871c3c06f8ab50b8612bc5d245c380461be406f86c30bd616a44b585c30ee70c8c679474b83b625ca2eac27f0baa1c3e6f58ae91341175633a82d50df209fc55085b7004612742ea88ad12fe25b40e78a9f1962245426e45d5804609fc2db8aa10506127433a86f90baa363c4b481cf0b0216fc5ae86910eb215cc3e180bd149a0c8c2448773074a1a9c3618477167e17ac32d84630da6279c4718a1e8bab0b5454f84dd0baa183e25788428bab2d742e1c4af105516de17a827f01d2135654e8d9e850709fc5b58cc9050610466c08830850733245b589a10da109fe47a82cb125209fc4b086f9084e27ea13fc8f505962034485802309aa0bd450b88a312ba073c2df85b705e222fc2c0827f15aa1f043e187c90eb226f4526872f06f614e429a801b0a360bec41e80bf06fe1c243a58411040618ac45b8283098109fe50b895d0b02008c2df82f51146026c4b28b070b1e1ff445e8a3b0f921cbc19188db06ca1b8413f83928b6f23d417a88a3142e2d744ae44d591ea15ec213c2fb19190b3e2fb83d10efa1de41678abb0c4e023c21c842b06ba1352167c5b70b86136c654842685970b2c16788f48a9f1a8c69942cf85f60b3a296c53711250fc61f88a43164d) (ReplayFast.packedGroup 6 0x13f41d542199372217a011c21900451c3e387802292cf273401140298052008a4adce37004508ee11d8d94814f08ec05342838506008a46cc8d90045255667c802281cb039401148c39186008a1c4c3890045087610e8022835706ac01141f383e6008a1d5c3ab00450d861b08022902b205401142438486008a1a4c3490045035606a80228bd317a401145038a06008a40bc23b102d074e0e980228e631cc401147a98f52008a40ec81d0045150e2a18022808b01140114953978e008a237c46f0045222e44580228927124c011429d853a008a002c005004500fe01f802289c3138401149519636008a21ac23b086917be11d85ee82c7058c011415b82b6008a0ccc1990045252668b8022921f243c011428d851a008a4a2ccc30045250e6f18022847308e401147058e0a008a49ccc01004524de5df8022925f296c011491b9996008a48ccb77004506460c88022922b36a401147198e32008a479ce030045235e7038022919b37d401148bd9bae008a450c23b1675224611d8b96911f370c011488d9a92008a212c23b0849222652980228ca7194c01147f98ff2008a3e8c7d10045121e2438022910b341c01148839632008a440cbb7004521f6698802290f323cc01148779af6008a43aca630045108e211802290e72cd401148719a96008a319c6330045016602c80228f2b1e5401148598476246a426ca27004520ee42c802290532284011481b9102008a405cd4d00451fbe5bc80228fc72be401147e184762dba12ec25d00451f765b680228e872d8401145ff8bfe008a02dc05b0045092e1258022848f091c011424d849a008a115c22b004508a611480228bdb08ec2f645d18ba2008a2e7c5cf0045092612480228bd708ec2f5405f80be008a113c22700450a4e149802280cf08ec0334235847608d211bc23b046d17964e1802284ab0954011425784ae008a031c0630045017602e80228bc7178c01145e18bca008a129c2530045096e12d80228b97172c01145dd8bba008a2edc5db0045132e2f0802283cb079401141d783ae008a0f7c1ef00450a5614a8022852f0a5c01141e383c6008a0c7c68512cd051e35383108077063c4c5803b10d6051c3f787e1031f1f7442384af0996063c56488fe831f132c35387dd108e063c46b84ab115a25840c58ce6831f063c4238743031e211c46b82fb11fd063e3f1818f131600ec0a3886a8fc71f8c3f7c2f511fd1f8e0c787e1931600ec19b886a8f4f2a1c011418f831e2634388c4af0381155e1a187110e91063e36384cb0d4e1acc01d886b0fc20e1446b84ab115a258417686c30666008c0c78c230aae145c6b487c3149a1e9a3f0c8ff095e132c3efc57b120d132e26589d711ca00ec192886a899723fc01d886b063e23920e0c6a10d1d066629384ca80771f74423803b0956258201dc7e10fbe0e1417f803b055a262c17a88ad0fba211c0e0833b004628e40cc41c1895e06a40e088251b8a039c55347e188d61f7c1c287dd108e1f84053823b0fc612bc2bd47e399422f9c36247e191ca1f7c17a88ad064e262a3efc8ff11ae22b43ee8847095625840748a9d12da23343eec2f905f61f3645688d711fd1e16405802289df235c456422f89de008a102c527040a08bc0e34225844a008a134c45f196227741c1839c84cf099c13488b682cb059c0b24511895e20b43c282fb0a210c562cc83148f0b1e1425388bf093a230425688b9095e20b454f885101362ba465888c5074a15e428b86910f86293429985b3055a0c944594785894e22fc24e88c1095a22e4257877d1059094612880228efb16340da83d300a615cc4bc8ad714391de617988b487f71a6c3c240218d6600841fd47538ea6008a3bbc7cd00451d56015882a899b12bc4d08c8d088e20aa262c86d098a133462f456d88be1a14276848e887b209c07c886287a319946538776859f1b9c45142c99b7a008a14fcb250d810a1e1e987e8847f0f4c2c685610e1a07e42f98dbe80df145c2fb867b0f821f244df89f70e5e32f42fc823f07a20b3c3be87790eaa013c3128627087a0a1a034c1450ada1b0437c8847069601a44168da708be0d5434f858105ea01ba0a2c29f107a0d2c0a28a68853f129c1a5406f817220aa034c29f018e212c35082ed10560b244178371057601a4196802306262f24319856d055a380c55f8461149221ec03782168adb15b41a54069859220bc063884b173e01a4413456d894e20f21a5c56d1296031c2b68433069515b6376857b10961556063883086970d2c415441b89ce14321a5c6c50d82241c5d2882f0bca106a10ac5c913fd07c60f8802283eb07d42b68afa83c317242ec827682bb1bdc61f414595fe2e92063c1e1108e05145c8815d074a32c4063415d842a05145c8866f02ba26842568cb1106e0ee41d98843174a145c2bc86910f8629341a5415d842a078442386f702b900e601c8022842b21242aa8b90818f274c06389a1042907865c881e1109215561988a89105507860a2857d03c220bc1a3855517e11ed660b802283c305143da88430a2e1a9c2be8b91070a078414080231afe1e9a0f0c6a70d8616cc2be85f703c11ed61c28b911b86008c14087b5028a1e943ee882c83c3078431347dd85761a9c2be86c317fa16cc2ef8bff04ee0d0c2b5831313a601fc25e83ca8f6b05142be85f70d26))) (q (q (ReplayFast.packedGroup 6 0x1f24397873f10d61bdc26b850c8427215431687cb1376084c1c5821d838221bc42a834d10a203541768ca48427008c43380d50c5a1f0c526823d01410836569885507ee03520e0c0d510aa070425783f7104d070606a8855066a070443640ed816a083403f40d581aa21b40118867042616ec43585b301da044443088550642214c0f18297169e1e9c0a14213822221840118867014218b43e185170af2293429983a5026732c40ac40d58266215431687c113ee02843598a8d0426176c43580d51816214a109c6b302662a3442a862d0f8227dc05082ad0d8a214c37b8c0b10d5057610e8213033104de330896a826712bc41382f901d90356353868f01a903b642788550c5a1f0c526802310ce028428b85790222218418d885315ea21b445e87e081ab044443087c3149a008c43380a10a2e15e43d9886e8047057401184cb01aa100c42740d582ba008c265886d022221842f185cf16fe1184099885503e2050c31682b70a421f044de832110a61ac41138a2d0c660c5c0e3834305ca09d40ba81f910a20e0407682d8804704cc0ae811110c2008c42980d5109e050c55b87a681ab008c429815d06e1008e011885501aa214431687c1137a04cc0ae80a10ce20aac1a282dd03ce03b418d884e81db044443080e301d6050c21e846f056e14843ca8c850d0a19aa011c0d510a218b43e0813302ba044443080a10ce221bc09b840502c2213c43181f10286117c2a38541056e008c1dc841310a50356099815d10aa044443080a101da21bc09b8405109e07c40a182b30a8218b43e089f70046214c60580d510d5008e0f88022880b057442a831b10a60dc64478402826f04cc42a811110c214840a1884f0636214c156840281db04cc0ae885502222184076865f0cca14840a1884f0636214c4118371103103b60888861035604dc427831b10a6272c231846f109a118c0c880ec826f1a1c0f88143056611bc3ca8c850cd504ce42a8405109e0c6c429815d0662149a02ec2c306220c4c11281370266022441481d300ba096a293c88f10d910160ae811110c221544428853064221b42ff8883099627343d5866703550576408884f13aa12bc42a889b10aa0284090815d10d615f4140840510de17dc31687c90e5e1f5a202c0a1024204444308405146a17345bf856b10b601fc05a852690230cb442a44058dda1af2050c8550142329420288550142213c18d8853066221b444783ed10ce160443544058142213c4088669080a215408888610636214c161882387061eaa408c28b10aa0284427862d0f8629340888861080633a438c88bd10ce27d428a87e1855a1c8e2d98d428c2b175c391440590aa0284427840519c91496250885a880b124c42a8c950143215408888610c5a1f044fb86150142149415b82ed0b1610144288b1310de0a2c1a6816111c6218c2f98daf0f15028617680a087db176c15640a190a20a2c30a87e11022176c0888861028618b43e089ab0b16243c42980a10cce0fb443748118fc22154088886110da26ac41147e190aa204415a87e090230444430814305a607a444f881091370cd44364811822211cc43046158c5a1f0c526811110c22154435889b063a214c19a886d0d4e273c15a814305a6072440881e903d6227c433828b0c29273e42a889b066a0adc533886d10aa226c088886101c6209c67182b70a4a0444430858d08be27d43f0489b90aa18b43e089bd0222218417c82ed104e214433a89ab10a60d141558b4905ba218c079889a935725542498142924f19bc1ab414381c6036407589270285242622f860c9137117c306842090470c844294811822221842ba85810b0e219c408885a88af0d9435686f50e421b8c22b8b92886b0d9437a8434902b15cc0298979036a287222bc4f11035044608884ab104e275c32a884e87d70bec41342df85be208c3558b7e851716340acc16110c50446088828b0956209c17c884f02b2219c196871882b30a2c2558159104e0be44278385022211ac295832d148221bc2c78815093212a443183eb10b5011609a887b03a6011404443eb8ae6014c1e989ab07d62dfa145c28b10a905660ac885508ae21ac429880b0646123222bc85302b2112442a418f85e221420acc4ab02b1044614584ab104e04441458855139e21b444d84ab104e0be44278ca506c221ac000886f08ae01ec4ec89090932129c43186ed031d276644d86bf094e1bb222bc28b10aa12ac41389cf10da0be4652884f06c221ac000886f1136200c25384990dda115a4ebc4ab13ab0be441349cf851621542558aef104d115e2f8886285170bec145427984f206b2003cbbd06760cf42e585dd16fe1ac4319800710f6248c1894007800e0cf44e78bbd0676172c2ee8b7f0d620bec41382c703ca2754390822512860c444e180270cd211dc22b49d5867a0bec56949cf867a0cec14d839305f6209c25786fa80431eec01088b08593077c16449cd8572036444149c3804a03b2464c385054e23224dcc9cf0c7526d642489998956258a4c6c837095624a24c3c1c904b525c64b7869512e122ee00a88ba8a4f128443142298a4e08a42d84983877611c24bdcba7117d17562ea895c92e711bc4ca496b88c2056a0f7c0eb03de33c227ec5ff09fa0b4a45dc0130016182a42fc8bb08e513f60f7889e84d709c413582508757) (ReplayFast.packedGroup 6 0x22c4403894a82230bec48140b591a6162410581bf0ade207c4d987a0815300844c7408b8312001a03bc1a9000d01ae424896f0e4e239a024ccef19a5008e40d8392800f02d401183eb004601dc433862d0f962784003800d054e063a003c00710d6008c03b844910a6219c2c0862d0f8226f4088886110ae01ac1a1836506be0124437885102c20a9c2ab88630516117c05c86930d2a26bc436406b8232056405481328093001c435811902b2008c03b844910a6026c43385810c5a1f2439787c113ee26f43e583850222218442b87eb06860d941af874910de2144045816100920fec20b82a70aae22dc476886301e603d422f860d10b610ec03585bd097e07ec2af4159800e21ac01180770892214c16388670c5a1f0c526811110c234b419d82f110da271435389af02ca1dca099c00710d6008c224885302222184149830f0456089c0ac866305861eac25789af0fc604ca0acc023000e21ac2248853061e08ac088886106261ac45bf8aff084102a601182f10232001c43580230892214c163811110c202a4331866905860b0418587ab02b226bc436833b0526079412889c3004e11d20acc00710d6008c03b844910a60b1c433811110c205645ae833b10da1dcc4e2816589ba0b420acc00710d6008c224885305820b0c3d5830b0222218414981e504a2270c0138b3e81532144003886b004601dc22488530136219c31687c3149a02a432b828b1a5a0c4411284af000e21ac01180770892214c14988670b0218b43e089bf0a2e17e43e4872f070a1fac4d7872110da05642dd886f0b6a17dc06cc35d139102a608c87c7000e21ac011844910a612bc054833b0fbe21b2054c00710d6008c03b844910a6219c31687c3149a1f044df811110c20a4c054886f02c2218c22f848f13fa12f450483cd105202bc65e885d0c1a11e443683a51b6a10744c38c3a8153001c01186f512be0872050c2670c4e097c13088b680d70dec28e862a800f008c0c7800715a60bec0114007822221840b0886308be0b64427806b0046036414d81c10356214c31687cb13c20ebc3908007044a094c0e4884108e501ae035886f038206ac429866f00461d2405084d701521bec0d88634815306ac42980230e92022c31687c1137a0d7c428806b10de070433780a102ca1fac34a89f706861b3413383f5085623b430e88c90d6601dc43387c30fa6044442b8417085a195435b8827098a02a42ce40d981b207020d5c1ab0383008c43686f90d82008c43686f90aa238ba0d5c327016b0b64427406b80d60f8c34280230de6044443080b5038219c40d5821310b62f1413a8b7f041a020c03c8aff0a9909d6342855a838302d401182a10d0a1bcc291858b163a07046ad820b05be214433a82138c5a1f044de802306860d941b38853189a21420d5c4ad00d502d6342811110c2117c079848f00461bcc34280f3016a2f14150811110c213cc27b8b7f041a06ac291858b1ab508362cd8a9708862b0c1f78051011106ae34280f30222083443040b580460a8434286f30c5a1f044de811110c20d0c1b287c506ce214c42882ab0cea0b6c0fc80b509e61b740d581c1041b01fc4fe41c180460a842c58d5b0eae2dfa0d5c59b089d02d634289e880d718b43e089bd0046044443080b510a219d4035834306ca214c15582dd01e60bec2b6843c80d7008c17d882700d613b4671406b80461bcc03b88670c5a1f044df811110c2152c37287210be6148c38b806b10c628841e740b585e2008a035c0b500d601fa03bc07710da04444308121004626bc0b0886315d20b4204bc57b0d7901de01181c101b201dc43586fb0536175c0f38731012d056637a8b9280ef1acc0118077093e214a03bc0d900ee084c0e0802302b216cc35a81ab03ce0a4c12982250e422e4c01f886f068616d20d5c07701b2084c0e0862d0f8227dc01186f510de16d4604834309ae063c011811110c20b540b0886303ce0bd422f82fb11b201fc50d89df0f8e24320acc0770afa036410981c10c5a1f2439787c113ee008c1c287eb02b21bd40d5415980ee15f406c82130c5a1f2439787c113ee008c1c287eb02b206ae437869513f1056606c81c100461ab41b285f110c61494431811110c20ee40d58475041a219206cc0d90045028631687c113ee008c1a1836516c621ba03bc1bf0222218403b827501421e2c0ac40a18222218415b82b9014210fc3d54275909e2eec19d80770222218413a866908c2118c0d585e9127509d60df828b02222184516866b05861eac0b083c31962218a03bc275037e0a2c08888610cc6198416c884f17761abc358855300ee32c44ca83d50b121fa216cc2f5004509d614581c1004608745dd848c843b1bd421a86ad0ffa115a109c023013619d442782eb10a1025e149825b0e0a165c3f8877f0a82025c37989b883830b440e0821315a506ae08888610cca118423182c90f5606ac2f185cf16fd084e0888861077211e4106c11110c2038406987ab03be25ca0e0c023095e209c17b8aec81b30cec24640778222218414581bf00ee25343238b7e81ab0adc54040a18222218406c83a8804721540118867038221bc06a862d066a21b410680a10af21f24397873f10d61bdc10e87c113ee19c410986cf0d261b02109c0a1038221bc106821302fe2154011886701aa18b419a886d0af2)) (q (ReplayFast.packedGroup 6 0x3a6171811913a6117c257873505dd004e257811913a613b4010866f09ae0b8c22f8ac707fe03a449a801317b21cd434887c113ee357415688d481d304644e982e306621d5454e80e904850bae198875485bf0cf412f42d9867a1d52168c18b08be2a741c186ff0f150aae19388da85170c9c46e427b844a1c8401f426b858e046412fc2f50ea9096605e8a9c84870cdc00342318266228a10fc4eb13c908561b78a410f0e0464451832f0946001c08784e704b1068e2558cd882db1bdc650801281070b1c50940138106008437b801303c21b1208ec207038d04560b6811d153a04520c9c8e3132216341ea4097865a228a009c0130b921a8c04b411785f61d52009c2ef0bb2005400580130c16176400a800b00260e7c6e78303095218f471840838dee020c0c988c70bb2045c27684e916ae128c1a5867f0345045e0c986f71326170408b4193918e17640418193088213b427480150016004c5ab83a109321e0441a41938bb2020c0c984ed09d22d5c0d1c4a11c61064e35086f706a20b8c1a589db094212a41bb8958822f1b9431789fe81071bdc10a40578f0e23d201ec8f7093223d200fc2b505820b0c00f87b1007a020c01080a700ae0cc43db405785860b0400f8083004200f405382b50f6219a41cb87db03460cec1c28056814f0ff44d284070f7e1f7c13b40838582007c161803d0cd20e5c3ed839f09321ebc2768d2e80af090c12e403d85860b0400f839d0cd2129c3ed8bd108e9007e135801f00ae029c25382b504d6007c02b80a708d600f435c80db154e002c33181190d1e241c3618155004215ec1458027095223bc24c840911ed015e02b826b003e0ad419d8a1080af097c00fc2b5070a09ac02b86690582007c1cb803d01b6198c08c86b9154e1a3c0058bfd06de008200fc03d01b6007c59f802702a9007e01e80830d72036c553800b070a0ad408c801f00420dbc2a788071495007e15a803d01061ae406d8aa70016007c13582bb0cc6197433382ab05a21a5c37486eb0be609ec27782810afa1a443e4872f194618a421d832d11520f9c44e4083870a09ac15a8056803f007c15a8117070a09ac02bc275070a109200fc03d01b6198c35c8aa70016007c2e486c2803f045c06d803d0d722a9c00586690232007c0108bfd043d007e06d803d0106055401e8057003e0222041c0db007a0aac35c8aa700160b4436b86630d1e045c13582bb056a00ec140866700f6020c118845509f216c42d985cd02aa2a4413d8bd90d221f243978b81065a227208bc2fb022d007e06d817b1a9e007c092411784d60ad444b8425008e0aec135803d01b6198c35c8aa7014e002c0c989070d86055428285a9004e0494254811715b623ba168c66305a1064e0c9826a85a32ee435f42ab90060c14691426b80be036c01e814d0616353c128c1d303ca094201eca7505a20ad40d0803d00c3109413a403d807a068c16c80610327129c0534061807a198c36182d914ea036c15a86690cba199c0c98e0d19c22474030826a832700f40d181a101b6199c005813102a6009c527819307ce1e0c5d484968327198c01e86c305b2067c0c982aa80c3011c06d85b30bd6018420e802f03920cb445488a309521d7c44e840912ad0aae13582ab0bd50b6633188cd11e6002a155c6630cba1bac537427587e622ba135c0db0cd20464010821f88e60dba01eca7504d609d410f803c84f7026c616421f8cba199c104858b0ac500f610f827514ea08c4331866704d616c432e8209108a00f210fca750462198c333826b0b62173413a819f0346068432e811904120fa42b18a9f0ae2087c010836f16e5087e401821f04f509d653a82310cc6199c13585b10816067c0d181930342036c15a865d04ea0084401868918da13e454e82ab0dd617342e8803b05b20cb452542d9912e2d7447d42ab94ea08c40cf82750042200c0d1865d04d631b433186670b62068415a82aa807b00f4168c05f059307944a142ab8b66102c28585cb0b8e0a6c4c089d1115d0a6e19d83f284eb29d411886630cce09ac2d8840b0346068415a811904ea0a6c2e3836f1b350a6e1458d9b0e060dbc4b183350b9d0a2e2e685d10b920dbc47d889716ba23fa13ac40b0326068c36384fb14ea08c4331866704d616c40d082b5057619a432e8ca700fe277c13a89070b921bf213ac2750b9622446cf42758d8e126c24e88f712e21e944b6426b94ea068c0d086050b4609b430880210dfa241c53b82b504d600ec4518001112d09ae01d826b12020cec48d426b8002327a133c0e9000d049e15583b10f2e1cdc24281270b3e0c02132c45f1a8d09861dc856b0591097e17d890082f3068c0034117967a0c5c1878179022d08761328167139100b6086802d0805084e267820d88f207ee06f80068383001c44f839683570cbc003402d890e1ddc1cb889f01ce017c270847904fe00b4135416181ce2512054c5d111750086010884b095602a40d587bb116225940e0894b142a0cbc18d8161000e23a4353850308c20e5a0e0c7bb116210c43dd8133116106ae0108b3082670cb4099418f82b20ef42044165877229b4539411183b62982010c0210f7622c4088831b02c223a4197832d000e068c3c4887082c31eec458831b11d20cbc1968487000d05662c6881482670ce40538006804300844c782fb0f76) (ReplayFast.packedGroup 6 0x1dea017c4a7004b0e1401780250e1500be01780258e4a0092017c02f1146327c099888e80af083c12a4025804a327c03a402580ea00940108057005e1bb4196891480eb00bc012802100ea0b3a02bc02f004a00841c2805700eb1bb403a8962805f00bc3b4802f065a228c34c802f004a00841968a79059d021611284d8805f2574042883d011615e428b8093012e00ec14b82f3117e2c843e18a4d05f2228c18d88db0356121c3ed8bd1008e079402f891b1a7600ba04bc95d010a20f404589ef0126145c2bc8da30f86293417c88a306360cbc46d8007090e1f6c5e8804703ca017c6a7802f1a760bba049c093133d022e042883d05f2228c0498085107a0be4451808b0636236c1978493000e1f6c5e8805f008e07946a7802f05de10741e24093804a008418d832f0486236a045c99f004a008418d832f11b6001c2498bd111861f6c02f81e50592353c6fc8a7504a20534098883a810b02144b180250042022c25786ed059e024c401832f000e085421181a700b6359c41a4093804a008437686a10be2068a045c963004a00841c28a7900ad021630d833106be228a012c3850d8e00943598331059e1404380861d010a0d1430d4085866a009203ac3310a52228a012c025012e258c077816d00761c5417c80c7010a257417688bf00ea1dac3b689bd13ee27cc337869114b215d417181a3037e08fa03ac96300ea236c042895d070a03bc5fe82ad0bbe09dc17c80c70e2a0ad40b68025102e0e2c049808a810b258c17c80c70e2a03bc0b68385004a205c01d866f121620342c085bf138e1a443e087c30f9226f4526872f0c4e1cfc17685fb117e060c29d874d010a0304101408585b619140e88c78804b258c077816d0076009403a88db0cde20340428007014e0394451871505f20bb40f18955018e22fc44789190312257441a89c70b02368c259808f0c42188c3e087c3137a27dc52686cd07f6193432482db05ba14d429980f5037200741d3804281cb02140d540a780ea236c4b186a711e5021603a88db12c603bc07288a3048e021403189511286074c13f82e0810b01d446d8963070a039445180850126121c41d82770ba20d42049c0750126236a042c0ef12c619bc0b6803b00ea236c35380850b021a443e589bb01ca228c0f9848705760b0c47986c3117e029c2e8834d00be20d41c5817f1acd08562f086c481df258c07688a3070a1b1c4038a170e5903b617c8045895e031a012c963070a03b410b836f043e03b410b836f095e03b410b836f00ea236c10a88a312aa0e2408c8bf312c60bb445f827d03c6235c4ae86a702da00ec47985811b4620d415687c90b661cbc31285f7094625642c684e708ca36ac23484c301de1f1c0128495059211f42068044842b085407689630d8e0e1440381ab03e7258c03a88db048e09f418c8951106a04c40f98093061e248c112827f1049091e35381d703ca253c161832f000e04b418b8225048e09fc0a843198d4e0ac62e886c2842b0c64076821712c60ac437386c50ba2178410a8834863303b410b872c8563085c1b78963070a087e40b84af02d9085e4b1807511b6085c140888e842f1a9c217803a81db258c15880ed12ba0dbc2c08119007632340b640ed856215d44b1807511b61a9c363838506ce132c2e985df0b9a00ec41a857d0b0e06fc49483e701da248c4ac8217093a0c6445181eb05f2216436982d301de1f6c6aa817711c60e0432d821e8633258c1b381330995085e0df83e50ade185c10b827306da0c621b3c96300ea0ab446d42b192c61b1c1c282b106ce25741b88377100e1d74451437792c601d43b043718cde16cc2e9803b0e3a18aa1b3c2b10a561cb21a8c6a7028e0c5c0ba832f03a6001c48d812d129d0ac64b1816d007601d446d86a70cde1a443e4872f169a18aa03ac38505fe31fc4518351063a0c7c003838505fe31fc4518057068e1a7c4b1866f0d8e203417688bf050625741b3803b0dfa169c6d187c10f961f0c4de89f713760d4c5a48b89181a0d5c0c6842b00ea1e743a783b1040612dc1584367823213340b6435f866e1d4a1a8c2f9018d0d1601d88a301ca001c0b6833712c50c163788020860715ac1dc844b0b2a362457386db0c8e1994563430189da0082177c1d312350bae09980bb130a0c6c5cc42d1894e05b2143c473192613f2135cb3d0249090e461800682ab055400341a984363222076c58d050d03a615d85ae815b1af42ef85cd1b9d004e05689350232274c17180130eaa111c00380e9066e23ba074c119002609ac3aa402989ce28ac2614013815a24d400982e3095e0cc4477833d064e0cec00388d5035200a424384e1111a1e3a056c0130232274c171845f095e266c54e838308e2048405688b90d1a28c427287cf0c16139c23440ad895e0b8c08c89d30026266c074845f07062a74076860b015a286c2738bfd1c6103b60908a9d02da24cc08c85210c3e0b44076857d00420bd4477834d01661f0459040e985c604644e984ab088e0a0c0998754802704644e982e308be12bc07488ef0026286c1218935153a0e0c23880ad0832182c05281150d1a277c03f886911aa0c6c18f831d0eaa21dc003424381d223bc171811913a6090c22382ea848703a412188ee81d30b8c08c84af01d224d412f833d064e0cec00388d50352018c243893d02a9)))) (q (q (q (ReplayFast.packedGroup 6 0x33fc42443a786760be41f9439785f20dda1c4c2e305cd0096255802480430c040eb802087030c040eb89de85c70b8c5c34377895615521a7c28d04fe0222172c59b08961bec506417b83e6197c0f681dd0db615620b9c17b02e50b2648482c9052109c635382ca81d315bc0744103895a05b2036c88f03ce222411c8be108c21ac43378385115e040c24981bf016a185430989b311261f3444e89c1069a161c2c68691114a0f543e0833700da0dd44154103915e079c444823917c21184358838504e200ec38285d702060a5c49b83c3145a227403f839d10f60b942f9863b0c720d942828aaa85cb19bc2bf86910f8227dc45786950942065c36588a5069a0d3a138c69508c21ac433785f70afa2b543e089f70d960cdc26b83768493005c015423b8b02328a11ac1d7060227a20e2c3010a1905f602d8006820b0eec0588317062609c41dc88fb074a1cf454b8461155605f4082823b0bde08d448381c5041e27d417281c2820b02c41898461155605f418b82710712092411387b71ab2225c1c08831124223c447b81050386127400f4381870233f2058c80f01621eb21c4c31706da092c3db80d702a50e0636189070b6602ec47f85811b4a1f0c52684890a662c4428a851712461e2c6c0437b80b605521bbc13109850dd60fd847286e71264286830111ed0666114855d03310dc60fd8a9c86df035c07387b686db089c0b18131062d0dae22f873513350da60ad889e86a3117c484829108fe05ec5218350859305ec1a842a3825a1eda051c131029d0146028844d00b6028a025c129025a04c40e981630f6e012c02f82c90112069c22680a283670f4c23f848b0a0e053a0b8c0db01a21eda0a8c44b10fe166c2848171003e0a8c5a88a96827f04fc0d94065827e019209dc13f027504e609f8138800f0544003415382a6001a0a7c14f000d069e0d38006832b0654003405b80b6001a02fc05f000d036e06d800681cf039c00341a5834a001a0cfc19f000d06860d0800681a3034400340d781ae001a06ec0dd000d018e0318006826304c400341298252001a0a4c149000d04be0978006825b04b400343678d8e1bf21b2c6c70a010d7e363870086a31b1c27d43458d8e1202040c6c701010cbe363861686331b1c27f40218dbe0082185c6e300410c1e370802085df1b9401042eb89e20082170c6f500410b363008020857f0dcc01042b186ea0082146c36b004109fe1b4802084a313cc01042478c0e0082121c365004108fe36a8020845b1b64010421f8c06008210bc523004108563798020841f1bac01041f58dde00820f9c58f004107b6355802083bb1aa401041d78d0a00820e8c6ad004106e633d83f0801f145c00741a9857e06a20dbc707080505760eb815c805b109401641b58cfa100a0c8c463032102b609080ac835716fc3c941978d2a1b320c1c6710e35032e1ae80ca82cb1ac46e54163858217a20b0c1bf03e905361508a0482970a5c4a4412b913e2912081c5d70e1d03be2c681b481cb07b464340138962004a06fca410049030601288f48153027c48040a791260cb445a409f82da00ea04dc3d102c9016613f8006803f13a40104017865a0cc4197800700b2007c03a80170d4e0ab404f88f30151005e0538021070a01641978007003e01d4196831b1c22201c06384ab05d6005c141809911c216046d287cb0f862784526809b0d4a1aec45d80630cc2361c394847101ae072420c825b03a6065c11680a481370cb40538021058e016400f8075065e001c06384ab05d6005c1c28283063623846d287c3149a1f044fb89bd0b02026404d88f31176118452180d701ce182c3e887b30a2a192428b853707b2368416640a780b20cb4197801f06360cc456286c30ba2178445d80750e22027204fc48702c6035c0738406813b001c417815f02c501d601284ab005e0d2a00fc059065e001c196801f00f2016c04f8075045617440e9825680eb0cbc003801f033e0cb402d8059013e359c3538385013a0164196832f000e007c04f86a7014e037c03a40a7865a0cbc0038059003e027c353802f0d1d027e0cf805b00f204643a1815101a2037c0ee8b23005e1ed41b780210dda143200fc11900b20cbc003831b065a007c04c809f00420a0c1b780df1486361c2f08b8c813f016418d832f000e007c19680990662026c56289390f6a239447085810d221f0c526868f005e2a7c06f86c311e616cc5c68461149e04ac1d280890a66145428b858f12ad026635182b0810b1bb4010401f80b20cb418c832f000e007c02c86a7065a0e1404c813102520224042809d804223cc13b4099865e001c00f80590d4e0cb424381191cb60c5c3b88803044a0084141808906de040c270897c80b30cbc0038331065a0e14086848700b2269c00f8099125e121c09681290f7e022402f822504a1026624389a70e850166196832f000e0e140868487066226d406080e50f7e017c270815302d603bc04c809f013a094424380c101ca1efc1e0805f1a5208ac18583071882029c02c816081df121c4da80c101ca1efc02f815309c205ac164808881cb0b0c1d540c181ce035c3df40a7851a254c54d403599220cdc00f8006806700cc01a88130fed01d600f8074812f0c1c1284075810a1d0c03a40938cde3572045c581036e124c28b8d0b001e052a03ac0891006) (ReplayFast.packedGroup 6 0x8c517860e804703744548017004623ec17086fb068e257403188e1145e0c241aa80b880c706cc1a3895d11f601dc0ab82270c6600c418786b10252280440d80630fb9055e0ab80d701ce1e7a0d9c023072223ea05cc84312fe0aec4c0869501ba22a416a87a3094625a422f858d01722f6430687c703650d1e47d8077068d008e143802282af053c0aa812d02ad0c2617888c4813307ec04c402380460c2447043478576260406e878511510c2615d898101ba0c9c454402391f601dc011830912ba0d1c3a4803e868f016c0be8155026204b407381630f3d0c2647d82bb13020374454803f071a0972011c0770d621abc5008063000e0c24094802285770aec47d828781ba0a1a16dc01f0a190aee16d82bb0af50c1e2d285a30e190bbe160836c849704c40be80070e92092c18742eb87a616342b985610ab208242d1832e85b70b6c06e88a905f6210c255813285b71b142e885e11942280215fc3d307010aee17d860e81bb037417a88fa84df07441778311061616b40f94263856a040a0dec06302a9055e02f879e81c7085c31f8d5b08a2055a06ec0dd0666038a06ec2f90baa210c06e84a30379038e0f180e301ba0be416981e11085038e19b80e284770d0c1a680ea84370744158821a8207074415f810281c708ec131898100860a3c07188f30286210c15b815d14023284257808484c70be442181e1121d08ee17c85d481bb037413385d4843704a4189417b80b602220abc1f3042e0d3c0bd815681d70744075421585d601f2108c301061507863348119070a12ac060824905720adc30586810025075633186c30b66174401d85330a7231841cd88bb0a36075425987450e7612e421c8263073218920e3c26f031b0b0c16087b082ff06fc0f9879b0bda0b340ee855900420f520abc217042a0c1a06dc05f01b60552081c2250621025649a89810b3206fc04a829912de05fc0df89350b32040a04ac981126a055c4b7809502ff026c24c896282af26040c7817f1091044e2c0857d0b0e260449a81571092044c251896f02ff0f4c0bf89988313119c1f383a082ff084430941578b0e24d42c089810136258c2be818f1c45044e2be8581130206fc2ba8587126a040e14c83a881df12bc424409589462122049c05b00be1d2431987bf058604b44d6409180ee0fe40aa40438122010c039c017115d010e0488043002e01cc081889c80e7037c04a80730d8619841ba8249018d01ce337801700e61a443e089f701de225404984d7012a0e143e6831d1816037c4de85d10bc230c413b8461098611cc1ba812f06d6039c06388a50f622d2429640ef81be02541c280170d4e1b041b3875501d307ec0bc80998312083204ac38501be0ccc68e86a7013223cc6c68276811b056c330837480870244077801702ae0e140b687cd01be0edc33788a90b021a443e087c3137a293402182ad013223cc2d9827708c22bdc4c183a5124614cc29c85150ca2145c0e480e90f16224c452834d05b62ccc0fc855513ba1ec411381c6808719bc2c086910f921cbc3e18a4d0f8227dc1ed846b050216fc468823b0c5617cc21b8095138e05fc04680a509ae1b3c32485330a6a0074021409586860d3444982bb05e6082c04a83130ae2044a0abc8a101be0a1c1c2816d0f9a0edc33785810d221f043e589bd13ee26ec0ab801711321fcc44a88a5068e024c605835707f6135c26f84e303c2031c0c68b49097e224c207809904ee11845218469130614dc3d841e1876e277414287b11a3a056e0fd8a4302b5055e1c2816d0f9a055c00b889482af024c605835881df011404881570716005c6c780df01de0bcc0f040ef88be329c164829101de163449185910435078606f801711260d341c281e114521f0419980b307da1f320f0c6a703f6290c0f086c28717024414341578122055a143c0171151055e06f849d02ae07ec54e88dd063622920abc11902ad078636081e106cd02460488385002604da11ec6a711e629ac65085d104ed076600980c6837b2a744b440eb847a2552048c09101d503b62578e3a812303b404841778efa0d4209bc2f90aa904d615b8a668123037c1358091076e06f40718143018e07641768333026e056c6ba80df070a139c26187c7063e27a447086590c6605dc09a81c284d7099c0dec3ad1926299a048c16d007619bc2c086910f921cbc0de8267054a290c2398c9311a2196c04841bd866619bc0b6803b0b021a443e18a4d0f8227dc1db82870d86038c0a181370b66031c238831f074a14cc28a86490a2e0f644d58cea81231d0423c8a97075a0edc36182d30b4606f42b483df0ac5019e1c5817f066605540a78067012209aa1c3c26715390a96133828684fb198456c8cf6847b18cc0a141899b6a0552075c0eb05f203fe009884881d719bc1e086910f8629343e589bb0f8227dc4de898101be0be470b834d01fe0e2c13e80eb00760a04152814304ce0c7c47389ab0f4e1e942f3869302c503ae13e83db01d60eaa07fc18904ce03fc23940eb870a08f41c382f905da0a94075814304ce0c7c47387a70fba21f42ee80650d6201ec03c81c30c650a9617688cb0cde255448788e700d60a9404940ff84ce19a423180ff05a50f064c080df0b0215e42c2803b07570eac49a41898312394a1d5c3ab093a12bc4b7877d10910eae17c85650753)) (q (ReplayFast.packedGroup 6 0x8ec07583491ab22d3c15a8517006e003c5f5823f045a287c65a808b13d20abc0ff82dd01fa20fa0a9c1e302a620bc0f082d302ba050a0a9c40b069235640b189a4828f005c3aa4071802e368c18f87c3149a1604147802f11e60be444a80710a2e051c5f086c308c21c8a0a3c2f9051e102c2e8822b02c61afc256889d093a0af40eb845f194e06344d28147045a2e2a038c2f9002e0c7c44a849304d2127415e401983ba006400b84ab03c20834060401980e6077414780230032145c2bb80711b461f0c526807508d6005c3618d3b051101c601185770a2e01cc16a828f042207ec36185b31b461f0c52680710a66196c660401980e60b540ee80210c3a0a3c01181f3042211ac47985811b461f0c3e48a4d0e5e01c40c28017019e0a2415c82b7074a0e7400c81d480e30a3c36185d111e60be40fd807114860b12038c1fb02a601c4005880e84230774017802082a704c4038815300be248a0eec07303ba306401d85db051e1af20eec021095e008424e883103620be444b88f70ef207740f4c325119d0776011836d14761f044de811f0182117c0398383051e23cc17c8897054e117c0eb836d153a36740b186331bbe09441a1821883a323dc3be8b728363047c06080dd0041047e253802080e7008425780e3023e01ca0cfc1e318ed01ce0398848827f0bcc288411f81c6008408f802f002e09e208fc017005e0cdc17c8321112a07ec649807081c700840718115895e0082081c1351a120b4a071c83105f2129c060890100c620c406ec1fb09a901c606e819f020500fe17080e3042a04fa010c03f00e20082078c17d01e20552038c2e105f60a7c1a54049823e008a01fc04900420bd417d88af109201c408a83390042012417a82fb109201c408a88af007e0b2a08ac2e100ee128c08a896f03ba075c108413b852604fa038c021069e012417d884905c2128c4b7830100e101f639a8c82809301f401081b100920bd40d882fb027a00fe0e882e104f600fc188819d0cba0afc09d41b185c204fc0d8829280fb01f40108243009101f6010807d03630bd40b9c2fb027b0cec3aa407d80420b84121828d069e09fc0d8817300b601f40be8155015e04f420585e70bc905ce228851280930cac024415183da118452184690272130a071c2e103a2038c185865d04dd04ee17081d104f60c4418782c3027501c60388012827f01dc1c941158a1a0c0400f896f094224d439c8c4081330c0411a81150a1900861848020806b2a8c3aa40218042005c01a82951c2e22ba01ac021027e0ccc09f80350042026400b8295115e0784011826703d200ec18282a1126a05cc2cd844b08f2087c0a88636854312c404c41e984ce16fc2c08da30f86293409a82d3039207a429c889f198104fe0108099002e0a5445781e1006a004c1508305027d0a8606781e3063e243c473814301d6074411381630562179c0e98252852b008404c8035066a0cdc0f08017041b04640678754813302644248021066a008404c8849006a083413cc82b04370cdc152409985f200844488099115e083600b80208133008419b8035004205e40fd8c93114e013404c40cf84ce243a01ac035018212ac1a580cf034f075c13c40cf8042030401a84ab019e0d2a01ac021018200d40d384ab066a0aea0d3c035004205ee19682f904e900d601a817b0041061600b882a82f7030425582bb002e0cdc190882b05c605ec4174035804200d4039c2f900e500d606084a9066e0be400b8321113a225401a804c82f705ec0d3829500a104fe14b844b027e1822067c2f9019d040e10d81030111033e00b8a70809b05e410d810303a6022402d844d0099018e19e8896804300841508063010a0e42031c20d00c6033c20883010702061465840cf80c6033a1c8c33f12010a861c8808505410e464a582a180422404106806310620cec44b8267153a3602106c0631062049625580c080c70bcc031411f8b0200ea031ca1300420a8408f806308f60ce4029817903f6049459e814e80c7047c150802111ee0c041c0806305f20e32031c17900c6083208fc8ef0942047c47b438d8672225a08fc02114260ce41508235023e02621acc35912010a860608021071a2404150833914250e36010835985f20cec44b40218042240404287ec857f007c185402187220e341ac802305f220c415f88ff060a00846c042bf8b020e643488a590ce6004c15f88f6873316ec0f182c711d61ffc3e087c3137a293419588cf03a20d246ac82ed0f6e22d404586330cea0abc07a893087230e341528358871b0d6444b838b8d6600b21b9c17903690db633a877886d70be444b435986b20dac44b4359867a030425488ef06b203021b5c36b018105ee15a817a86b30d641b5c2f9179d0d660608897064e233c0e882ef00962f3c0bc8171029d0d5e0f681dd117505ce5218a9708f104fe43e801f0a110086180823508be221c01088bb03da05cc2868941027d00860ee821f00410d1e19588ce84f3021414783010042143413c830a86130a3c14342bb86962122150c179010a0dca143c0850d81098e0e882ee83670744177812d0f6105ee131821b0111037610d810302f60552011c0dd11520aec4c0833d0045055e43f801281730a842c580b881c701dc12183ae81730b84071406387ba0292011c0dd11520aec4c0833b050e) (ReplayFast.packedGroup 6 0x15ec6508c2f0d89046608c800f0cde034c0118a3b0f820bb417a85550ffe04d409b41198eaa04641c5415d82aa053c02f82a28233003c069866f00460cf451d87c1137a000c03b811905e200cc09a849302ba06160aa814f00be04b4404415d864e0cf4001801302bd04f606b80e70f7104d6011800f0cde28ec3e4872f0f8227dc4df85810b761a5400185170bee16d410e8c0882330c9c66840d38076046409e8185002e04f40ae803b00a61e341dd8003052e166c0118135001e0464337863d079a0e940c282f90316222c1ce80d307660c8444a829d14862f820c5c5170af2060c34881c90f823264110418585f205b40db889682bb04f409a815d01d30cdc0744177912e0cf4074415d823204f409a803b02da0be444b833d06e504f609a800f0232000c01d816d0aaa04f40ae8d810436054e0a9855482bb003c2aa800302da057410d815282bb003c01185650af22b543e18a4d0a2e117c001829702da00b444b81e30d020a9419588cf1ab21edc24187a682a7005c2e1413d801e04640098554826f000c0f1800f0186124c1a48d590f6d030e45a80c3119d046617d803b026a04dc16f8118826f04dc17a8013105504de09a803b0df6004c001833d064e04ec03b882f02be0dec3a441358076003c02180a905f605b4424837902da000c37d844b029a21f428484e719fd03762538427018102460448225061d00d613980808007000c17a80348007000c09e82fb006b003c0018091006a155406e8335094623dc19f838681bb003c053c1250aa9024614d8002806b0e9c001c0a7000600d417c8090819310a41fa837f0e9a080c6cc40c3937a0e3c0dc88f6814f029c001800f00862404477803501ba1874024866f004616fc06182bb0d221f0c52680c901820edc6c081019962192c0c540c9818600d400d40c385f2000a01ac035014f0bd40014035801e054c001c003006a22bc0078043112e12b404884ad0952228c2bd83db035e144c05388de806b12b401a809189620aea01ac2f3095a00d4254809113de06bc1ed88cb0af6144c05384a10fb1029e65884191335024600780430ef100d6256802301ba003c0e784a907b6010c30e80490eb202f419c8133120202444b140038006003c0218a130ea9000e0018035014e0bc4007804302662402053c133119500d601a800309560aec17980a700e30bec00dc4ab0575000e01181cf01ba003c30e80490cde1d6405e86910f8629340d583a5000604cc23c89628007008c06e861d0092073c2df800f0cde1a443e18a4d0a6a146c3ac81ab00361f044de87c90e5e02841cd82a715c22d7406480c30932000c389874f0e66080c080403580e200d444e893511720bcc5d98132806b01c409b803501ba003c01185bf039e1d7c253849d05e222fc0bb88c080e304d444e8071126904d6007849d05aa04dc02180dd0c3a012401184a702ba04d43f98899114a05dc0378ad4826b003c24e82d501ba008c2df81cf0ebe0c8c099896f11ce0bec09a415d8462258a09bc00f0086225c007804300e2240208fc5f30d9219b42b841198df601dc43f40dd823204dc009811f067e0574060826b01b905762558137823204da08fc03b023e003c02180a901ba06340ae819d002606120cec11f0df605b4007844b05ca05342f785a310fe142454b819d19620c620c6c4ab030b047c00780430152037417b82ba82f70bec41e415d8dce1be44b1411f81ba0bd406e82f9023d054e17c8114826f003c09b80dc82330bd406ec0dd0232054c3aa411981ba1d5406e800f0232010c222413f85e2045206ec33901ba04fc3aa41578bfa1caa09fc0dd027e054e17d83f2827f03740078043112e22b445786f917c5037619d80dc80430b240108290826b117c2c683d30592216424840dd81ba00ec0078043026a05b415d89010df601dc0ab413581ba129c09980ee823f003c08ac4af0aa9037601d82fb001e010c480816d05a203740604021897a053a007c00f05ea008201bc155029e017c0d94021804212bc01b40eb82920c3a070c0d301c21ec201bc0eb006e003c17d8073867a20aa01bc02101d601cc08f8037107a20ac07c8a9d134103e6193815e81d703ac01b8115109102fe05f870881db07cc1eb82cd0ac503ae00781f51295038e07980f9121225ba045c0f301f224244524073801e0bd401b802100e61d5419d80ee80e700dc010875500e3129c099403785f6003a00cc2b70739003e01b802113520be401b8019071a003a01bc0190666003a00cc021003226a400c802300e2003c0108073058e00dc01d8c8d04ce0bb409a80ed1b461f2439785830116004c41b408b84ce19e2039c019001e0cb43aa401983620be4010800f004600bc0fd83710c62006401d832d050228ec17987cb0f9226ec397831d0b06225444e828508f2217c1d9807300ce0d0c018401980e2008401781fb051e083c35e85d90b92006403983c91486002a039c1fb14862a5a038c00f004201c4071833501dd01c6007817b06b1003e039800f007600de107894a801f0774010800f006e01c41768ab480e3051c01bc2f9027e2a8a00cca4f167e36e423b400f83ba008400c8073051e008c18f801700e200bc479814702a622ec65086c30b6633cc01185811b461f243978021159a1f0c526839b08c2078c3e089bf137a19d416a828f1356))) (q (q (ReplayFast.packedGroup 6 0x272039c003034207ec0aa80db00e636d452784770cc20da2039c1fb128e056c42f4071803605ea010c00300360bd417d883d109220ac07c8005093a20fc00d883d004229a2027c1bd009e053a010c005001e00842b98195034a2a54174829880d70374002406581ce035c3de404f82622afa00dc4a70009003602d817d012e03c2002c00d000a030417d8005001a20f4027807300e2228c00180c105e222fc0078963003601dc40680df00ca258409a806b092617cc03d8013034615cc23f86650e1901ee0aa814f00be04b43ed4065852601dc37d806508a2016c48880f080e70034002804f12c6236c0388327114501c6006800505ea0302027c00d000a0304001857b0fdd0076229850e800b01cc007800d01be001444b804f0d66007425581b50aa9013e002804f0956022c15d404f801e003406f80050152008c2c08ad50f8227dc4de801b120201cc44b8003003a12ac15d804f119e1e8c47c892d09521264477811f11ed013e35382ef02e2057200ec00f000a006c0bc8376800b0bc4038801b00ee000c039801d0076001408b401d803a01c400d807700e6000c3c282fb1055007601180710b76160400789b109a2131c00d807700e6000c3c280230b7616040078ad50f8629341cd87c113ee1d8c4de86950036003406f800311260074027834080e7003c17a8396809f19bc1c7835308ba23e449680f5024d0076011839b0006003c3b287670e8e129428c8c0718c217d42d0801d0375006e00d800d00e6258c027833d1145013e17a804e80e7013c006801b0af60b3c13886c08037006c007800d01be12ac219401b895601ec039801b00f70bec027c07d001e003406f87ff11d6030433780230106225c066833d0152160456a87c10f961f0c3e489bf13ee27843c88a4d0e5e022c1538a5d064a323c04784990c9e23dc050804f08b6024c236808d0a62032c03d40a1801e19bc011869d08b214bc186409388b611b425483a5081223ba047c00f001a037c01180c100fa020c44b833d0152160456a87cb13c203340458325119e0a9c6478a5d0f921cbc3e187c113ee26f448087ff11d619bc00184c909a60504046804f08b602ac07980fb01fa23dc2c6808f0952028447789c90ae618341e985f30cca1562047c5b30559013e01181cd001e13d41bf855f009e17d41fd8c050c4a023c260408d854e27dc4df80230b02003c00680df0ffe23ac060866f0a2e17dc3ad85f9011a116c50c80ab0d3603ec16b80fd090a3054321408d8046145c0e68003001e13d42af8751009e1a6c11181568117003c00680df0ef101f6007800d014d01ee001800f0046145c2fb85f9139101963a4896680971abc0b14041965a0bbc0c2400d81a6000c03e800d05f601040258093001e1a54001819f112e2a8c19b87a503f605e4249818480970bec1c58041801e0bec001804306d624044ee83b7050a1edc04681e90006003c15680b1044e18cc17985e1062e05d40e981c30fba01ec032400d808201f40698003001a012c045809381260a9462c889481270cdc1a3408b801e1874359835f004616ec2c0866f00062b544f985b70bee124c04581ef0255022e3598153112d012e00686b3008200b2006c0d30046160400780410aaa01f4001804312020edc006889705da07bc36188b5025616cc5888ad515ee1f043e183a5137a293429981010a2e23dc249838f119d003603e8041001e010c48083b70ffe23ac06980230b02155400182c71b4a1f043e587c3137a27dc4f08a4d0096233c16582a9124e003436185b3162211845218af70e520dbc1d281cd0a66145c54285371169012e1db82ad162211845218af71306041402580af049d010617880bf008201f406980930046003c337838514761f0417a89bd105622543f9889308ba04d40454093817e034c020800305260e1403e846b064e0cf441787fb116604d403585730be60314049885e818b15cc4c8888b11c60f845a340bf84be000c17882ff01a6008c020800f0cde0e1403e846b14761f0419e89bd00ee00cc09a8573092606140af80930be604f4035c023001e19bc51d87c90e5e1f044de85bb0b02000c05080d900d5024e06b80e707460e741cf8b470ab101ae15380230b761604007866f14761f0c526839b0f8227dc4de833d13620b745b183fb094603d407b84b5076212ec3cc84f508290106069800300fa0bd409b804105e201aa020c2f1008101ae00780231b4a1f044de86d11196239c1aa87a30d3e05a403540418576034c0118581001e0e1403e83db08d6000c36882f51042247c46588af15aa0a9c3e087cb0f9226f44df89e10e5e003402085170bee1d6c2fc855703fa024c1ae89c90b6616f406281c9030602fc3ac40c58da20a4c1298227018a2cb402e89ed0f7d031644087bf04fa2062049c4a3016625ba020c0d3001e008c2c08ad50f961c7c4f087c1137a01f436882f5115e247c41080030cde0a4c2b980e3092623b41ae835b008201dc0c580928083204c0fc82a7001a031452e81c9039a08840648041030e046a03ec0d30232063417c817700fa03a444b417780fa0b1c198817680fb003c30e8bd90086240403e82ad119e0bcc0078ad50f8223bc45a81b9127d01f60018b1108c201f20c6c2fb0233003c0ec811900260aea049c155037a33dc049418b81ae039c3df4137915e) (ReplayFast.packedGroup 6 0x8e011884906f2008c1ed800480ab04bc089804f00260d2a027c12b023604040478dce80471acc00c833b0045010e027803a8047058400c82c705fa010c089800905c203a407e80b90045010e089801900120b1c17e805505c207cc07a80fd012e038c0f684610086007c491830b09860a3405b813880ab0b8407481f301ea02641ea80fd012e051402a8561040e0e72089c9a114fe117c23f8168801300640048113026f005c480411380320024089802c819b03d40fd8375148619a4330889f019a038c0a98198822704bc00c8009084a0584074813703f6044a09bc33716e5044e07a8a43022504be00c8009084a15540b080d6822703f4071c08d01be02fa004c2fb0032002446580e31316044c424812f03921d6412c8cfe825f035c42440e38012038a077c1750025038e077817501fd035e07480128013002419d80188013003c06b816100322124004812f064a239c07a80fd012e05143df80e305861e2c67f400981d20022097c0e901ea03f404b80550f7d022635881368013002407e829301be022206bc1610032003c0bf80f501fa025c149814501be02241ce833d00a9022607e81931116333c197405581ae051407e80df017e0a4c07a8097025e053c0ca81a500aa0224104822082ff00ac0a2409d817e22ec03e809c80070df4001417d872a000a0bdc189000502560c78002800b001404a4177958e000a056c0ad000505d61818002816b02d4001409b8136000a0b4c2650005058e130800281ab035400141118222000a0b0c1e70005057e265800282bb1c64001415b845e000a0abc54300050556444800282a721e400140398072000a0a5c88f000505261418002828b2074001414182c2000a09fc95b000504f648b8002826f28b400141358e96000a095c9770005049e2a7800282430484001411f87ca000a08dc56b000504663f28002821720e4001410587ce000a081c31500050406345800281fb162400140fb908a000a07cc8d3000503de4ba800281eb06fc00140f38c32000a078c8fd000503ae402800281d3184c0014087810e000a073c8ab00050396072800281c7154c00140e18296000a06fc23900050376382800281b3042c00140d3944a000a067c201000503360c880028197351400140c995c6000a062c653000502fe593800281632ba400140af90ea000a055c795000502a6400800281432ff4001409d8a8e000a04bc9b30005024e2e78002811f1734001408d8a8a000a045c1db0005020e1de800280fb178c001407b8bbe000a039c3bf000501c629e800280df14fc001406d8a82000a035c549000501a628f800280bf265c001405b8bae000a027c597000501262e98002808b07ac001403f876a000a015c3b9000500862cc80028033008400c8e53115d0066010804500920be42aa803f000606fc2c489b303d600ac2a282b9003100fe2aa803e80930bd4022c02110560bec13a8049008a000c0f98897037e16244d987a912b6071c021404584ea01146e340498006225c2c4806d15050116001861303be0384043402b800606fc2c481eb0056151430983d5077e0d5c3c5404383da007c23089248047000c0df8022807f000c0f881f3037e16244d9881d111208e445d81ed08c2319406a839c8057000c0f981bf0b1207ac4ba85450ab20efc10b82cd0bd9008e2a283bf02fd0086001802b1312004a00dc243007d003e3fc8002800b14ac001c0050006016c4754005801e010c19b801a80070084022804f1202000c02488ce800700140018023001d013e19e801a80930c9400d402180420dac022c2fb004300146468005001e04fc010402386c20d9c11e402180420014007866f004601140278145105a1f9c360849d017620fc4238049147612b441b806f06a1011600d804f067a2122010c005001e045400284af141d006e035805f00360b54034401b801e001402f8045003600840608003112e078c13382b305a501ae00b805f0042001416a800f0ef20452034c2ed1545017e00d802101820014001800f00be1acc02187ed06ce02ec2ed88970d86198c067405f80be008c03585790a2e00840348005001e19bc00d80c1009e1a444d88555042633143e1405f804201a401185bb00d615e4007800506ca19bc01d805f0d221f044df89f7002e12b401185c50b7216cc007866f000a000c47786410be61c5c26d8d2480bf003c010804f0aaa01a401185bb007616cc035800506ca19bc001805f05f20a5c51488930f820d344fb81970be618e42cd8dc680bf008403480230b7616cc00d80c10006225c51c826703c6040c02f825a80d70084002800f00360304027855500d6005c24e81d080d70084002801b01820be424e88a50efa371a034c00f0086240202dc04f05f620ca010c021009f12bc002400d8e920d8c006404b832a069440d874901120894075825680430bc401080030036003c02586b3009e20f40a2882d11e6202c36188470ba22afc17a809d0f4620aa027c04b000a01cc06e404b801e008433b80230a2e000c1c2806b05f61f9c424857905ea20ac1498691026a0c9c3e18847105e057c526804b009e06540d280890e920894187814910e5012e149840b0b961abc115804b04a6095c0f2805b0f7a0b0c3ba402180060014007802300421acc0388073028a23cc361849d0ba220fc55f858d00d2)) (q (ReplayFast.packedGroup 6 0xfe13382d2806f0014022826705da2d3c0614029800a155409280050aaa03bc00281148047001409b88ae800b0bd40024007800601fc4e983810711001617d800513a6045c01b80070046001419d80fe800f00a401b8007022e001419e80fe805300dc08b8007000a0a4c01480ff052601dc002838504ba0b9a014c00300fe117c0bb8383038202bc6e784e713be0f2c32b8028806f0bec53f800585f60bd40028037069600fc00384ab046100fe3688004806f00646464033800615f41208758803302c44d0400585f60bd400c884913320064002802b023622bc010833900f20584035401985f60bd400c401d808a046200cc2d9000b0bec17a8004801b344c0014005800a21244cc8087026a062a002c0050eaa0bc419d800300ee006401d8a590f821f244de89f70e5e1e14001803300ee006401d857d0ce20e1402886950bee16d43658167001a16cc4f8400d82c20084035802b001a0aaa00cc05b0299001617d80051919003600f8593003a1964333800d0031007e0b0802100fa0222006c13100aa0c4c025800c803b058401080df011a01b401f80551069006632f866700d22fd2002c135095e26840328168800700141798002801f22bc19b8896800700640078019003a017c00180c101262f4a00ec003014e006617880048017020c0f2806a800b01c4002803705ea05b409080f502ba011403780e700f6023c02681f3010a00644838237009e01641ce81410016007c18589b702de007202cc12118ca04f2027c04501ea0adc08e404d800a00dc001807105ea030404f8001170a00140018071006e0bd4060809f000205b4037804f14bd00de038800500b200dc042801901fa000c04a80f5012e034c04780c1012a12a44c68e31093206b402640978126000c06080970932005c47b4097800629c40604095824201ec35e409392f2025a02cc071000a00dc02c4091814602a202cc00302da030401d8001170a000c0b680c10076000435980f5020a12ac15d849902b223da01bc2fb006d013620d892a806f01c4002834b02ba12ac0018230804715ec09086c0800f15ec0ad4005800a0be40018071000a001c17a80c100de03f407a8045011a107424c810f004622ec18382e28047000c06081f303da119406a809705c5001e00282f500060e5c060400580060014011833d000d008e00188a31ca2000c04888a28037098c01b80db01a21ec2003c0710036001c026802301261094049810d0006124c060801900b212a400180c103e6126449583011716036c3c7409380063944060400f80060b8c060400592c612a400240078036000c038804d0182024c0bc800704ea005c5c24007800603040038a831709001e00180c1001e1c0c4808007112d024e001804d014d001e001825d03a604a4003841f049a055a026c2fb0047006c00182e300060b9a00dc07107b6008c00d8093009a026404a80050006030424c828a8133000c4da8003018212ac7208830809b024c07e80f5013210940298263009a0b0c0828a1c8133024c21280030182098c5e9809783e603d418083d302f6122a049c00301820246255882b012a29c200dc0710046006402c83db05c20bec002801b00a202440e28bd28123000c194405185c20a4c09d8051069d008e00180710046024400b8093012a00f2049c003014d024600180c101fa225c13a84ab018e1c0c0b0805b00a6112c31e82970ace0882011c00300e201dc17d8023022e25ec07e809107b6001419d87848123000c07a896311b620f434a8355094625642c683d30fe9008e03883db004605cc002402380ee0e140018023052601f4049800500aa04fc12e8834811300fc0354071894e01c200cc1f3048e0062038c0030d06000c02f809519ad01be02280f680bf000c64640558262092c0d281950e920242027c0f505d5008e0b080f68013048403840038012008c07a800303e6013c04280ad05b6007c044819b02a205e2027c00303e603d407e8097009e01541ea80eb040e227c02f404f8046002407a800303e6013c65880a1017d013e22f825101120dc44ee80b50fa9000e04c80090006013c05b83d50046033c0b689dd01ea03f405280a901ee03cc0e5806e814b03f4011840b1486101c08582070116029205bc0230012277409080f50b1a117c3c5837104d20b0436180a909ce130c05ac48f021204e2054c07b011e09da001c0030046026c4d140038012008c058809902420be407e8dc700060d9c0788ca1024e09da052c32f04da048a001c0bb0005006610480fa8013002404c8425003101e603e80931881002600c80790012239c18d80991201002600480b480f3002405b8078811311840b280890192101a03cc02303e603d404d80fd012e058400780a902aa038c066846103da007c0a884c300f205ac22980a4816f002402a80b5004612b424e88d512560cac1b840b583e602a607a80fd012e05840a2849301c605941ce409985f6008a004c02305e6002202ac09b0047008c04c805480e301ec0478bf480ab006403880550676212202ac055004603d410580fd016a058407681ed0139015601180550133048405a405580460154038c0190046005c2b782f10416047c07e80d701f202d405485ab03ee02640388904813315bc07a812b00de0f540d480be80ab0bc42aa402380aa008c0908113050d) (q (ReplayFast.packedGroup 5 0x1600180170009001e004802e8003000400940058012004c0028007115e000c0078001005e09d44ce8c5902f2006c44a4003800a00640058011112e003c0018005112e0ce4005400380261264002800702f223dc3bc81a700060014090857d0bee2b543d187c9119e1cbc01986c3017a0242005c011001e00640af81210016021435e400b8026001c001800502c2057c090857d15aa1f044fb8499095223dc3bc88ef01660034010800b0686233c062805d02f9004600288970032008a007c00f003e00ea007c009002200bc00a8005000e005c541800f025a05e4068814e802300144808019002a00240098005000e225c008833d007a2e140bc8171020e37c2011c005036e001a00ac009007600540b6802f000a004c5c28005009203940be87b70116032a00fc2d1002500560028061002a0bcc0034015801200ec02d804302c20a5c06e801900460e7412280e10c760c140128027003e02bc00a40278012000c20f83c704aa100401a40258012000c00383ff08160f1c04080530221008e003800302c2011c0138057044100662538013801200140604009803a004c003800903f6008c199814b1a39004e003800903f6267401140098026001400180070032290c23c80bf02da1f34056808508e6196c649800900e6277406788090afa2a7409080230ce2022c10282f3068a2f2c1148233050236843b780668027008c00b8007003222bc0098321066e22540bc80408047001444b846b004604cc0a44023800a006401688968033006400ec2f9000d0066256801d0032005c44e401d8136001a00cc005000e000c08188ee8027001413a4007802600940118013003a006401482bb000e0cd401540298026078401880228033006453f402580ea00945674023828e004e00280130052008c01f8390802700144188013024900ae0f1802b0236058c01c814318e20272009c005006e20c40098005003e00ac08d803917bd00de0028029112e0ce401b403f803a244a01bc0050046007401f8037120100fe0908a1502be1af201bc00500c600a6002883100960492011c005135100760028555024a00142aa8037004600a40098045026a00740a1866705a500a612480050719008e0028555004607840128029006303640094029828e008e00280290aaa008c092800511fe000c0028149120215f456a87c113ee19dc2da834305da22d400688cf12aa050c055863300620602011c03f0292008a01fc005112e0cf401bc0050aaa01340228037004a078401f4037800a000c0268029007615f42aa812515aa09ac01b87c0809b00142aa8125000a15540a3804b8026001409a836f010d) (ReplayFast.packedGroup 1 0x1d0006003c0048007000200140428907114100260028003000e003c000808502b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h30 h44 h58 h60 h64 h84 h92 h110 h122
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z938 u20 20),(R u101 Z1892 101),Z2833⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1197,(R u44 Z2177 44),(R u57 Z3015 57)⟩,⟨⟨Z515,Z4077,Z515,Z515⟩,Z1473,Z2435,(R Z3312 u124 124)⟩,⟨⟨Z761,Z4156,Z761,Z761⟩,Z1604,(R u60 Z2658 60),Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1019 84),(R u101 Z1941 101),Z2869⟩,⟨⟨(R u71 Z370 71),Z4024,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1226 84),(R u60 (R u44 Z2231 44) 60),(R u121 Z3132 121)⟩,⟨⟨(R u92 Z584 92),Z4100,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u30 Z1504 30),(R u121 Z2523 121),Z3352⟩,⟨Z796,(R u101 (R u65 Z1703 65) 101),Z2722,Z3775⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u30 Z1094 30),Z2048,Z2911⟩,⟨⟨Z447,Z4042,Z447,Z447⟩,(R u121 Z1279 121),(R u101 Z2322 101),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨⟨(R u30 Z662 30),Z4118,(R u30 Z662 30),(R u30 Z662 30)⟩,(R u30 Z1521 30),(R Z2589 u122 122),Z3472⟩,⟨(R u65 Z849 65),Z1756,Z2768,Z3858⟩⟩,⟨⟨⟨Z291,Z3971,Z291,Z291⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z481,Z4059,Z481,Z481⟩,(R Z1366 u28 28),Z2398,Z3259⟩,⟨⟨(R u7 Z720 7),Z4136,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1581,Z2633,Z3579⟩,⟨Z899,Z1848,Z2797,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3919,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z950 84),(R u101 Z1899 101),Z2839⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4011,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1209 84),Z2216,(R u121 Z3039 121)⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,Z1489,(R (R Z2482 u108 108) u110 110),Z3317⟩,⟨⟨Z770,Z4161,Z770,Z770⟩,(R u30 Z1620 30),Z2674,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1056,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z402 1),Z4028,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1242 57),(R u60 (R u44 Z2237 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R u30 Z1509 30),Z2537,Z3386⟩,⟨Z800,Z1726,(R u101 Z2736 101),Z3784⟩⟩,⟨⟨⟨Z182,Z3958,Z182,Z182⟩,Z1109,Z2053,(R u57 Z2923 57)⟩,⟨⟨Z456,Z4046,Z456,Z456⟩,(R u30 Z1305 30),Z2336,Z3231⟩,⟨⟨Z680,Z4122,Z680,Z680⟩,Z1558,(R Z2593 u122 122),Z3495⟩,⟨Z864,Z1761,Z2781,Z3862⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3975,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z485,Z4064,Z485,Z485⟩,Z1393,Z2411,Z3263⟩,⟨⟨Z728,Z4141,Z728,Z728⟩,Z1588,Z2641,Z3613⟩,⟨(R u84 Z904 84),Z1867,Z2801,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z999 84),(R u37 Z1906 37),Z2847⟩,⟨⟨(R u71 Z361 71),Z4016,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1215 84),(R Z2220 u108 108),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z540,Z4088,Z540,Z540⟩,(R Z1495 u94 94),(R Z2486 u108 108),Z3322⟩,⟨Z780,(R u92 Z1639 92),(R u84 Z2680 84),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3945,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1064,(R u101 (R u71 Z1997 71) 101),Z2896⟩,⟨⟨(R u65 Z421 65),Z4033,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1253 57),(R u60 (R u44 Z2243 44) 60),(R u121 Z3150 121)⟩,⟨⟨Z635,Z4109,Z635,Z635⟩,(R u30 Z1513 30),Z2560,Z3412⟩,⟨Z804,Z1734,Z2748,Z3823⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3963,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1123 u94 94),Z2057,(R u57 Z2927 57)⟩,⟨⟨Z467,Z4051,Z467,Z467⟩,(R u92 Z1328 92),Z2346,(R Z3235 u64 64)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4128,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1563,Z2616,Z3521⟩,⟨Z883,Z1787,Z2788,Z3873⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3999,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1169 71),(R (R (R Z2164 u108 108) u110 110) u122 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z490,Z4068,Z490,Z490⟩,(R u92 (R u84 Z1425 84) 92),Z2418,Z3298⟩,⟨⟨(R u71 Z740 71),Z4146,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1592,Z2645,Z3620⟩,⟨Z908,(R u37 Z1873 37),Z2805,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1932 101),Z2857⟩,⟨⟨(R u71 Z365 71),Z4020,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1222,(R u60 (R u44 Z2226 44) 60),(R u57 Z3111 57)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,Z1499,(R u57 Z2493 57),Z3328⟩,⟨Z790,(R u37 (R u1 Z1677 1) 37),(R u84 Z2689 84),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3949,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),Z2025,Z2907⟩,⟨⟨(R u65 Z431 65),Z4038,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z646 u69 69),Z4114,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u30 Z1517 30),(R Z2567 u58 58),Z3460⟩,⟨(R u1 Z814 1),Z1752,Z2758,Z3830⟩⟩,⟨⟨⟨Z285,Z3967,Z285,Z285⟩,(R Z1127 u94 94),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R Z1362 u28 28),Z2385,Z3247⟩,⟨⟨(R u7 Z710 7),Z4132,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1569,Z2623,Z3564⟩,⟨(R u84 Z892 84),Z1817,Z2793,Z3880⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1175 71),(R (R (R Z2169 u108 108) u110 110) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R u92 (R u84 Z1434 84) 92),Z2430,Z3305⟩,⟨⟨(R u71 Z748 71),Z4151,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1598,(R u60 Z2649 60),Z3645⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),Z2813,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3914,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z940 u20 20),(R u101 Z1895 101),Z2834⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1198,Z2188,(R u121 Z3036 121)⟩,⟨⟨Z520,Z4078,Z520,Z520⟩,Z1484,(R u44 Z2436 44),(R Z3313 u124 124)⟩,⟨⟨Z764,Z4157,Z764,Z764⟩,Z1605,Z2659,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1044 u5 5),(R Z1957 u110 110),Z2875⟩,⟨⟨Z386,Z4025,Z386,Z386⟩,(R u84 Z1227 84),(R u60 (R u44 Z2233 44) 60),(R u121 Z3136 121)⟩,⟨⟨(R u92 Z586 92),Z4102,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u30 Z1505 30),(R u121 Z2525 121),Z3382⟩,⟨Z797,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3776⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3954,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1105,Z2049,(R u57 Z2919 57)⟩,⟨⟨Z450,Z4043,Z450,Z450⟩,(R u121 Z1280 121),(R Z2325 u110 110),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨⟨(R u30 Z664 30),Z4119,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1553,Z2590,Z3475⟩,⟨(R u65 Z854 65),Z1758,Z2769,Z3859⟩⟩,⟨⟨⟨Z293,Z3972,Z293,Z293⟩,(R u7 Z1139 7),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z482,Z4060,Z482,Z482⟩,(R u92 Z1373 92),Z2401,Z3260⟩,⟨⟨(R u7 Z722 7),Z4138,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1582,Z2636,Z3589⟩,⟨(R u84 Z901 84),Z1851,Z2798,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3920,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z952 84),(R u101 Z1901 101),Z2841⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1210,(R Z2217 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1490,(R (R Z2483 u108 108) u110 110),Z3318⟩,⟨⟨Z772,Z4163,Z772,Z772⟩,(R (R Z1631 u28 28) u64 64),Z2676,Z3692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3942,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64)⟩,⟨⟨Z410,Z4029,Z410,Z410⟩,(R u57 Z1248 57),(R u60 (R u44 Z2239 44) 60),(R u121 Z3143 121)⟩,⟨⟨Z629,Z4106,Z629,Z629⟩,(R u30 Z1510 30),Z2541,Z3388⟩,⟨Z801,Z1728,(R u101 Z2740 101),Z3801⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3959,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1112,Z2054,(R u57 Z2924 57)⟩,⟨⟨Z458,Z4048,Z458,Z458⟩,(R (R Z1312 u28 28) u58 58),Z2341,(R Z3232 u64 64)⟩,⟨⟨Z683,Z4123,Z683,Z683⟩,Z1559,Z2594,Z3500⟩,⟨Z871,Z1763,Z2783,Z3864⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3976,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,(R u92 Z1421 92),Z2412,Z3292⟩,⟨⟨(R u71 Z733 71),Z4142,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1589,Z2642,Z3614⟩,⟨(R u84 Z905 84),(R Z1868 u108 108),Z2802,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1001 84) 92),(R u37 Z1908 37),Z2850⟩,⟨⟨(R u71 Z362 71),Z4017,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1219 84),(R Z2221 u108 108),Z3105⟩,⟨⟨Z541,Z4089,Z541,Z541⟩,(R Z1496 u94 94),(R (R Z2487 u108 108) u110 110),Z3323⟩,⟨Z785,(R Z1656 u94 94),(R u84 Z2683 84),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),Z2902⟩,⟨⟨(R u65 Z424 65),Z4034,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1265 121),Z2276,Z3158⟩,⟨⟨Z637,Z4110,Z637,Z637⟩,(R u30 Z1514 30),(R Z2562 u58 58),Z3427⟩,⟨Z805,Z1749,Z2753,Z3826⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3964,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1124 u94 94),Z2060,(R u57 Z2928 57)⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R (R Z1339 u94 94) u122 122),Z2347,(R Z3236 u64 64)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4129,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1565,Z2618,Z3545⟩,⟨Z884,Z1799,Z2790,Z3874⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4000,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1171 71),(R (R (R Z2166 u108 108) u110 110) u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,(R u92 (R u84 Z1428 84) 92),Z2420,Z3299⟩,⟨⟨(R u71 Z742 71),Z4147,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1594,Z2646,Z3632⟩,⟨Z909,(R u37 Z1879 37),Z2806,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3928,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u84 Z1007 84) 92),(R u101 Z1934 101),Z2858⟩,⟨⟨(R u71 Z367 71),Z4021,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1223,(R u44 Z2228 44),(R u57 Z3116 57)⟩,⟨⟨(R Z567 u28 28),Z4094,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1501 30),(R u57 Z2497 57),Z3331⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),(R u84 Z2692 84),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3950,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,Z2028,Z2908⟩,⟨⟨Z436,Z4039,Z436,Z436⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3186⟩,⟨⟨(R Z647 u69 69),Z4115,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1518 30),Z2580,Z3467⟩,⟨(R u1 Z817 1),Z1753,Z2764,Z3833⟩⟩,⟨⟨⟨Z287,Z3968,Z287,Z287⟩,(R Z1128 u94 94),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R Z1363 u28 28),Z2388,Z3251⟩,⟨⟨(R u7 Z713 7),Z4133,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1571,Z2626,Z3570⟩,⟨(R u84 Z894 84),Z1818,Z2794,Z3881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1177,Z2170,(R u57 Z3012 57)⟩,⟨⟨Z505,Z4073,Z505,Z505⟩,(R u92 (R u84 Z1437 84) 92),Z2432,Z3306⟩,⟨⟨(R u71 Z749 71),Z4152,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1600,Z2650,Z3649⟩,⟨Z928,(R u101 Z1889 101),Z2815,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z944 84),(R u101 Z1896 101),Z2836⟩,⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1202,Z2196,(R u121 Z3037 121)⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,Z1485,Z2469,(R Z3315 u124 124)⟩,⟨⟨Z765,Z4158,Z765,Z765⟩,Z1606,(R u60 Z2661 60),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3938,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1051,Z1958,(R Z2880 u64 64)⟩,⟨⟨Z387,Z4026,Z387,Z387⟩,Z1235,(R u44 Z2234 44),(R u121 Z3137 121)⟩,⟨⟨(R Z594 u108 108),Z4103,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u30 Z1506 30),(R u121 Z2529 121),Z3384⟩,⟨Z798,Z1712,(R u101 Z2732 101),Z3778⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3955,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1106,Z2051,(R u57 Z2920 57)⟩,⟨⟨Z452,Z4044,Z452,Z452⟩,Z1282,Z2332,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨(R u30 Z668 30),Z4120,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1554,(R Z2591 u122 122),Z3488⟩,⟨(R u65 Z856 65),Z1759,Z2770,Z3860⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3973,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1146 7),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z483,Z4061,Z483,Z483⟩,(R u92 Z1374 92),Z2404,Z3261⟩,⟨⟨(R u7 Z723 7),Z4139,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1583,Z2637,Z3601⟩,⟨(R u84 Z902 84),(R Z1865 u108 108),Z2799,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨(R u7 Z343 7),Z4013,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,(R Z2218 u108 108),(R u121 Z3041 121)⟩,⟨⟨Z535,Z4086,Z535,Z535⟩,Z1493,(R (R Z2484 u108 108) u110 110),Z3319⟩,⟨⟨Z775,Z4164,Z775,Z775⟩,(R u92 Z1637 92),(R u84 Z2677 84),Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,(R u37 (R u7 Z1974 7) 37),Z2887⟩,⟨⟨(R u65 Z415 65),Z4030,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),(R u60 (R u44 Z2240 44) 60),(R u121 Z3144 121)⟩,⟨⟨Z631,Z4107,Z631,Z631⟩,(R u30 Z1511 30),Z2547,Z3390⟩,⟨Z802,Z1729,(R u101 Z2742 101),Z3803⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3961,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1118,Z2055,(R u57 Z2925 57)⟩,⟨⟨Z459,Z4049,Z459,Z459⟩,(R u92 Z1316 92),Z2343,(R Z3233 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4124,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1560,Z2607,Z3501⟩,⟨Z873,Z1765,Z2784,Z3866⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3978,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1165 71),(R Z2142 u58 58),Z2999⟩,⟨⟨Z487,Z4066,Z487,Z487⟩,(R u92 (R u84 Z1422 84) 92),Z2414,Z3293⟩,⟨⟨(R u71 Z736 71),Z4143,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1590,Z2643,Z3616⟩,⟨(R u84 Z906 84),(R Z1869 u108 108),Z2803,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3925,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1002 84),(R u37 Z1910 37),Z2855⟩,⟨⟨(R u71 Z363 71),Z4018,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1220 84),Z2222,(R u57 Z3106 57)⟩,⟨⟨Z544,Z4090,Z544,Z544⟩,(R Z1497 u94 94),Z2488,Z3324⟩,⟨Z787,(R u37 (R u1 Z1666 1) 37),Z2685,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),Z2903⟩,⟨⟨(R u65 Z427 65),Z4035,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R u30 Z3167 30)⟩,⟨⟨Z641,Z4112,Z641,Z641⟩,(R u30 Z1515 30),(R Z2563 u58 58),Z3439⟩,⟨Z809,Z1750,Z2754,Z3828⟩⟩,⟨⟨⟨Z189,Z3965,Z189,Z189⟩,Z1125,Z2061,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,Z1341,Z2351,Z3244⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4130,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1566,Z2620,Z3551⟩,⟨(R Z885 u20 20),Z1813,Z2791,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4001,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1172 71),(R (R Z2167 u108 108) u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u92 (R u84 Z1431 84) 92),Z2424,Z3300⟩,⟨⟨(R u71 Z745 71),Z4148,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1595,Z2647,Z3633⟩,⟨Z910,(R u37 Z1880 37),Z2808,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 Z1937 101),Z2859⟩,⟨⟨(R u71 Z368 71),Z4022,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1224,(R u60 (R u44 Z2229 44) 60),(R u57 Z3117 57)⟩,⟨⟨Z573,Z4096,Z573,Z573⟩,(R u30 Z1502 30),(R u121 Z2516 121),Z3333⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3951,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1087 30),Z2031,Z2909⟩,⟨⟨Z440,Z4040,Z440,Z440⟩,(R u121 Z1276 121),(R u101 Z2317 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z651 u69 69),Z4116,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1519 30),Z2586,Z3469⟩,⟨(R u65 Z840 65),Z1754,Z2765,Z3835⟩⟩,⟨⟨⟨Z289,Z3969,Z289,Z289⟩,Z1129,Z2086,(R u121 Z2938 121)⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,(R Z1364 u28 28),Z2392,Z3257⟩,⟨⟨(R u7 Z714 7),Z4134,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1572,Z2627,Z3572⟩,⟨Z895,Z1845,Z2795,Z3882⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4005,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1182,(R u44 Z2171 44),(R u57 Z3013 57)⟩,⟨⟨Z509,Z4074,Z509,Z509⟩,(R (R u92 Z1443 92) u124 124),Z2433,Z3310⟩,⟨⟨(R u71 Z751 71),Z4153,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1601,(R u60 Z2652 60),Z3651⟩,⟨Z932,(R u101 Z1890 101),Z2817,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z947 84),(R u101 Z1898 101),Z2837⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1203 u20 20),Z2214,(R u121 Z3038 121)⟩,⟨⟨Z523,Z4083,Z523,Z523⟩,Z1487,Z2471,(R Z3316 u124 124)⟩,⟨⟨Z769,Z4160,Z769,Z769⟩,(R u30 Z1608 30),(R u60 Z2664 60),Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4027,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2235 44) 60),(R u121 Z3138 121)⟩,⟨⟨(R Z621 u5 5),Z4104,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1507 30),(R u121 Z2532 121),Z3385⟩,⟨Z799,Z1724,(R u101 Z2734 101),Z3780⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3956,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1108,Z2052,(R u57 Z2922 57)⟩,⟨⟨Z454,Z4045,Z454,Z454⟩,Z1288,Z2335,Z3211⟩,⟨⟨Z679,Z4121,Z679,Z679⟩,Z1557,(R Z2592 u122 122),Z3491⟩,⟨Z859,Z1760,Z2780,Z3861⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3974,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,Z1384,Z2409,Z3262⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1586,Z2639,Z3602⟩,⟨(R u84 Z903 84),(R Z1866 u108 108),Z2800,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3922,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1905,Z2845⟩,⟨⟨(R u7 Z344 7),Z4015,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),(R Z2219 u108 108),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z538,Z4087,Z538,Z538⟩,(R Z1494 u94 94),(R Z2485 u110 110),Z3321⟩,⟨⟨Z777,Z4167,Z777,Z777⟩,(R u92 Z1638 92),Z2679,Z3701⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,Z1062,(R u101 (R u71 Z1988 71) 101),Z2888⟩,⟨⟨(R u65 Z418 65),Z4032,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R u60 (R u44 Z2242 44) 60),(R u121 Z3149 121)⟩,⟨⟨Z632,Z4108,Z632,Z632⟩,(R u30 Z1512 30),Z2551,Z3403⟩,⟨Z803,Z1732,(R u101 Z2745 101),Z3818⟩⟩,⟨⟨⟨Z185,Z3962,Z185,Z185⟩,Z1121,Z2056,(R u57 Z2926 57)⟩,⟨⟨Z462,Z4050,Z462,Z462⟩,(R u92 Z1317 92),Z2345,(R Z3234 u64 64)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4125,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1562,Z2615,Z3505⟩,⟨Z882,Z1773,Z2786,Z3868⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3979,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2152,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z488,Z4067,Z488,Z488⟩,(R u92 Z1423 92),Z2415,Z3294⟩,⟨⟨(R u71 Z739 71),Z4145,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1591,Z2644,Z3619⟩,⟨Z907,(R Z1870 u108 108),Z2804,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 (R u84 Z1004 84) 92),(R u37 Z1913 37),Z2856⟩,⟨⟨(R u71 Z364 71),Z4019,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1221 84),(R u44 Z2224 44),(R u57 Z3110 57)⟩,⟨⟨Z545,Z4091,Z545,Z545⟩,(R Z1498 u94 94),(R u57 Z2490 57),Z3325⟩,⟨Z788,(R u37 (R u1 Z1672 1) 37),(R u84 Z2686 84),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1073 u69 69),Z2011,Z2906⟩,⟨⟨(R u65 Z430 65),Z4037,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 Z1270 121),(R u37 Z2287 37),(R u30 Z3178 30)⟩,⟨⟨Z644,Z4113,Z644,Z644⟩,(R u30 Z1516 30),(R Z2565 u58 58),Z3443⟩,⟨Z811,Z1751,Z2757,Z3829⟩⟩,⟨⟨⟨Z284,Z3966,Z284,Z284⟩,(R Z1126 u94 94),(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,Z1358,Z2382,Z3245⟩,⟨⟨Z705,Z4131,Z705,Z705⟩,Z1568,Z2621,Z3563⟩,⟨(R u84 Z891 84),Z1814,Z2792,Z3876⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1174 71),(R (R Z2168 u110 110) u122 122),(R u57 Z3010 57)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,(R u92 Z1432 92),Z2427,Z3304⟩,⟨⟨(R u71 Z746 71),Z4149,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1597,Z2648,Z3635⟩,⟨Z915,(R u37 Z1882 37),Z2811,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3932,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 (R u84 Z1014 84) 92),(R u101 Z1938 101),Z2863⟩,⟨⟨(R u71 Z369 71),Z4023,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1225 84),(R u44 Z2230 44),(R u57 Z3118 57)⟩,⟨⟨(R u92 Z578 92),Z4099,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u30 Z1503 30),(R u121 Z2519 121),Z3339⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u30 Z1091 30),Z2033,Z2910⟩,⟨⟨Z443,Z4041,Z443,Z443⟩,(R u121 Z1277 121),(R u101 Z2320 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z652,Z4117,Z652,Z652⟩,(R u30 Z1520 30),(R Z2588 u122 122),Z3470⟩,⟨(R u65 Z843 65),Z1755,Z2766,Z3854⟩⟩,⟨⟨⟨Z290,Z3970,Z290,Z290⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,(R Z1365 u28 28),Z2394,Z3258⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1580,Z2632,Z3575⟩,⟨Z897,Z1847,Z2796,Z3883⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1191,(R u44 Z2175 44),(R u57 Z3014 57)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,Z1447,Z2434,(R Z3311 u124 124)⟩,⟨⟨Z758,Z4154,Z758,Z758⟩,Z1602,(R u60 Z2655 60),Z3661⟩,⟨Z935,(R u101 Z1891 101),Z2832,Z3909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
