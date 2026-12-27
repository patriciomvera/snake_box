import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709974640019669132) (lf 48933972369477) (lf 3162371)) (node (node (lf 14027071633) (lf 139653010145376) (lf 14027071633) (lf 14027071633)) (lf 1396180759832051734) (lf 123709890928845) (lf 3506485)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 13208400238713586106406) (lf 3457383)) (node (lf 99517145063587) (lf 44535120437257) (lf 61030076833839) (lf 647192))) (node (node (node (lf 1368199) (lf 12885549120) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 14899789974) (lf 3178761)) (node (lf 46731190542357) (lf 105016045559963) (lf 1826911) (lf 3408193)) (node (lf 14966841503) (lf 106115691405471) (lf 16712016101) (lf 3219847)) (node (lf 783718705347707014) (lf 8560262138234951729288) (lf 16040960177) (lf 10469629980))) (node (node (node (lf 24740957888517) (lf 13893173320) (lf 24740957888517) (lf 24740957888517)) (lf 11879686313) (lf 1794139) (lf 3490073)) (node (lf 10330320810210796666888) (lf 68723570860061) (lf 123710025113761) (lf 3162443)) (node (lf 123705863954589) (lf 12953559217) (lf 1941739) (lf 11274616839)) (node (lf 32438747504683) (lf 14027432133) (lf 974951) (lf 13892911144))) (node (node (node (lf 1433759) (lf 2031695) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 68725987057749) (lf 3227943)) (node (lf 119859250970779) (lf 103916399665325) (lf 59930430971973) (lf 3277149)) (node (lf 1351717) (lf 97926681079912863791333380) (lf 15906726061) (lf 15301927012)) (node (lf 26941055131685) (lf 1712209) (lf 16980345020) (lf 125355869110316)))) (node (node (node (node (lf 2483101701) (lf 109963645616186) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 12544200349672429731860) (lf 3252619)) (node (node (lf 1812127763) (lf 139653278580836) (lf 1812127763) (lf 1812127763)) (lf 16711688373) (lf 123709890863261) (lf 3424567)) (node (lf 4228128799) (lf 4362592303) (lf 1908841) (lf 3342701)) (node (lf 125906229502117) (lf 99135754527523827993837576) (lf 16040943847) (lf 15301640216))) (node (node (node (lf 22541129293829) (lf 125357211287616) (lf 22541129293829) (lf 22541129293829)) (lf 35737416622121) (lf 48933972287513) (lf 3162383)) (node (lf 46731190509573) (lf 103366643761306) (lf 17114603743) (lf 3178821)) (node (lf 35736342749209) (lf 140200551866543) (lf 136904835899561) (lf 3441021)) (node (lf 26940786663433) (lf 1695949) (lf 130857723101360) (lf 125354795368476))) (node (node (node (lf 95118293082253) (lf 126457259802696) (lf 95118293082253) (lf 95118293082253)) (lf 12953460905) (lf 6107586587) (lf 3277083)) (node (lf 10330573015638421438472) (lf 35738221912093) (lf 1013431976714764448) (lf 3293515)) (node (lf 123708011454621) (lf 581699) (lf 1941613) (lf 12080701492)) (node (lf 10994736874783114616866) (lf 15906480325) (lf 8389615723) (lf 126455112319016))) (node (node (node (lf 1187857) (lf 17046683727) (lf 1187857) (lf 1187857)) (lf 1387137825643986964) (lf 68725987057693) (lf 3424553)) (node (lf 51129505521677) (lf 139100906021037) (lf 1603338648727093284) (lf 3318163)) (node (lf 29140078338083) (lf 116561924391109) (lf 15906676941) (lf 16912449543)) (node (lf 33538393350181) (lf 14027432137) (lf 8523735103) (lf 139649520484396)))) (node (node (node (node (lf 4630814725) (lf 123157785346106) (lf 4630814725) (lf 4630814725)) (lf 7449468971) (lf 120960776315076) (lf 3350935)) (node (node (lf 1220629) (lf 16913465468) (lf 1220629) (lf 1220629)) (lf 16644571316) (lf 139103053717661) (lf 3359035)) (node (lf 10805829783) (lf 69823350956063) (lf 57731139051561) (lf 3309935)) (node (lf 56627600613411) (lf 128107132035271) (lf 16040911023) (lf 17046683672))) (node (node (node (lf 22541666230281) (lf 139650862661696) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 16711885013) (lf 3293455)) (node (lf 14228357269) (lf 35738222026797) (lf 17114587295) (lf 3211591)) (node (lf 53328528777241) (lf 1581121) (lf 136904835670185) (lf 3408255)) (node (lf 10920940892388331929608) (lf 1925327) (lf 974931) (lf 139648446742556))) (node (node (node (lf 112161730035853) (lf 14227767375) (lf 112161730035853) (lf 112161730035853)) (lf 434227) (lf 14967070875) (lf 3440925)) (node (lf 50031738724379) (lf 68723570810925) (lf 1892581) (lf 3277139)) (node (lf 1008911880453062800) (lf 55530505183301) (lf 68726792429645) (lf 12886007872)) (node (lf 102815948431523) (lf 663631) (lf 8255266875) (lf 98967589650476))) (node (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (lf 12685058197) (lf 68725718491165) (lf 3309867)) (node (lf 88521223397517) (lf 139101174472885) (lf 15638241477) (lf 3391845)) (node (lf 55528357437477) (lf 12027628456416746422278) (lf 15906480301) (lf 10469212184)) (node (lf 59927477723173) (lf 123709085524113) (lf 17114710206) (lf 109963242962996)))) (node (node (node (node (lf 319495) (lf 138550948364346) (lf 319495) (lf 319495)) (lf 16040468655) (lf 14899937478) (lf 3482023)) (node (lf 46731190509587) (lf 1531963) (lf 9298167940976811344028) (lf 3309885)) (node (lf 12819095707) (lf 8523341871) (lf 15638257865) (lf 3539315)) (node (lf 6912532515) (lf 128107668906181) (lf 140203773452463) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 2031683) (lf 110512261177481) (lf 110512261177481)) (lf 11879702701) (lf 123709622493385) (lf 3375385)) (node (lf 2080579607) (lf 33539064504349) (lf 6510321697) (lf 3408201)) (node (lf 53328528744465) (lf 11806208975238779502624) (lf 7315742763) (lf 196615)) (node (lf 15637749925) (lf 7315529805) (lf 679987) (lf 105564391079976))) (node (node (node (lf 1433745) (lf 15301640271) (lf 1433745) (lf 1433745)) (lf 483379) (lf 68725718605909) (lf 3359011)) (node (lf 120407194837147) (lf 106115557187765) (lf 1892515) (lf 3473749)) (node (lf 10699336765825203077155) (lf 55531042086981) (lf 13429720636300764741676) (lf 14227767303)) (node (lf 1053937981860438178) (lf 1712335) (lf 14020088513050138345532) (lf 109962706092076))) (node (node (node (lf 10805715081) (lf 125359358771296) (lf 10805715081) (lf 10805715081)) (lf 7986470935) (lf 123709890977949) (lf 3375413)) (node (lf 121506572181645) (lf 103915996946589) (lf 1892455) (lf 3539301)) (node (lf 29140078338053) (lf 1646665) (lf 139104127393965) (lf 12482723864)) (node (lf 90673421238059478307602444) (lf 6107603027) (lf 8523849793) (lf 123157382692916))))) (node (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 8707709976289488437388) (lf 51132995625029) (lf 3187075)) (node (node (lf 14027202705) (lf 126459138850916) (lf 14027202705) (lf 14027202705)) (lf 1396180759026647062) (lf 139103322218709) (lf 3522869)) (node (lf 8117414157133615890572) (lf 1564735) (lf 108203214782563847118569510) (lf 3539303)) (node (lf 99517413499043) (lf 57730333745221) (lf 69826438291503) (lf 1695768))) (node (node (node (lf 1630343) (lf 13893107776) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 1777753) (lf 3211529)) (node (lf 29138736029701) (lf 104466222637226) (lf 12913153249393756454942) (lf 3440961)) (node (lf 1318945) (lf 140200686117051) (lf 15638241481) (lf 3375485)) (node (lf 1035923583015338118) (lf 8560262142083443769480) (lf 15906709713) (lf 13892812828))) (node (node (node (lf 42334217805837) (lf 116561655005256) (lf 42334217805837) (lf 42334217805837)) (lf 106114751766673) (lf 6376104027) (lf 3522841)) (node (lf 10330573015638421454868) (lf 35738221977645) (lf 123709890961617) (lf 3195211)) (node (lf 123708011454623) (lf 12953559201) (lf 15906726059) (lf 11275395112)) (node (lf 58827026571307) (lf 14832771277) (lf 16712016089) (lf 116559507521576))) (node (node (node (lf 1695903) (lf 2031823) (lf 1695903) (lf 1695903)) (lf 11363464594523139899412) (lf 53332555767837) (lf 3309863)) (node (lf 1286173) (lf 103916399665309) (lf 1603340847951945796) (lf 3211615)) (node (lf 24741763391523) (lf 117111747322053) (lf 139104127639781) (lf 15436144742)) (node (lf 59926672416811) (lf 53331750363153) (lf 139104060407996) (lf 126455380754476)))) (node (node (node (node (lf 4630585349) (lf 12482895930) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 12544182333624451366932) (lf 3285391)) (node (node (lf 5570224147) (lf 16644882534) (lf 5570224147) (lf 5570224147)) (lf 16711590057) (lf 139103322218653) (lf 3473719)) (node (lf 2080595991) (lf 4362592287) (lf 57731273498697) (lf 3162479)) (node (lf 1026919682362613922) (lf 99135754527527676485877768) (lf 17114718443) (lf 15435874328))) (node (node (node (lf 40133315338245) (lf 126456722931776) (lf 40133315338245) (lf 40133315338245)) (lf 35737416605737) (lf 53332287234073) (lf 3211535)) (node (lf 46732801187861) (lf 104466155389082) (lf 15101321375) (lf 3227973)) (node (lf 53328528793625) (lf 140200551866527) (lf 16712016073) (lf 3473789)) (node (lf 10920688686960707141640) (lf 1794253) (lf 130857454665904) (lf 126454307012636))) (node (node (node (lf 112711552966797) (lf 16644636744) (lf 112711552966797) (lf 112711552966797)) (lf 11879653521) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 1269787) (lf 68723839311917) (lf 1013431976714698912) (lf 3342667)) (node (lf 123708011454609) (lf 680003) (lf 68726792478821) (lf 12482723847)) (node (lf 96218878664867) (lf 13758931085) (lf 8389615707) (lf 16644374568))) (node (node (node (lf 1140957193) (lf 17047347326) (lf 1140957193) (lf 1140957193)) (lf 11363464594523139899412) (lf 68725718556749) (lf 3457321)) (node (lf 85835946946058649289785356) (lf 139100906021021) (lf 1603340847750348836) (lf 3490145)) (node (lf 55528894275619) (lf 125358017413317) (lf 15906676909) (lf 16912539772)) (node (lf 26941055082509) (lf 15101206733) (lf 115457101795695841518534718) (lf 102266661453876)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125356808634426) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243495) (lf 120960776315028) (lf 3424517)) (node (node (lf 15944596496403) (lf 17047683198) (lf 15944596496403) (lf 15944596496403)) (lf 16644473000) (lf 139103053652125) (lf 3391803)) (node (lf 12819112095) (lf 4228341807) (lf 15638257893) (lf 3482023)) (node (lf 3154452519) (lf 128107668906183) (lf 17114718383) (lf 92369446043676))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 11215841098488869093392) (lf 15101272265) (lf 3326223)) (node (lf 14228553877) (lf 35738222026781) (lf 1843297) (lf 3227975)) (node (lf 35736342732817) (lf 4362592317) (lf 9150634525732254580904) (lf 3441023)) (node (lf 10920940892388331913224) (lf 1925339) (lf 974899) (lf 94569274638376))) (node (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 122060556427418) (lf 3490077)) (node (lf 10404368998033204142098) (lf 68723570810909) (lf 1925349) (lf 3375445)) (node (lf 1335331) (lf 55531042054213) (lf 68726792429613) (lf 13422362631)) (node (lf 129204227498147) (lf 647239) (lf 8255135803) (lf 102266124582956))) (node (node (node (lf 5436219409) (lf 16644735060) (lf 5436219409) (lf 5436219409)) (lf 12148056213) (lf 105181121531399715726917660) (lf 3457325)) (node (lf 86322065875085) (lf 106115557073053) (lf 15906676933) (lf 3424613)) (node (lf 29139809902597) (lf 12027736546106338197510) (lf 139104127590605) (lf 11274616856)) (node (lf 59926403915789) (lf 14027399313) (lf 17114579134) (lf 12080242740)))) (node (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 12819226795) (lf 122060287819926) (lf 3514795)) (node (lf 46732801122323) (lf 94905178124558541550665770) (lf 9298167940976811278492) (lf 3326271)) (node (lf 14966579355) (lf 8523341855) (lf 15638257833) (lf 3252619)) (node (lf 6912598055) (lf 128107668971721) (lf 9372022478413690945710) (lf 105563585773596))) (node (node (node (lf 92368641532038) (lf 16912449603) (lf 92368641532038) (lf 92368641532038)) (lf 11879702697) (lf 136904298930389) (lf 3408153)) (node (lf 10256524826167014998022) (lf 68723570860085) (lf 106389051217826615441096736) (lf 3457353)) (node (lf 53330676293657) (lf 12953575613) (lf 7449960491) (lf 1105944)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 1666398940255895602) (lf 11274838056))) (node (node (node (lf 1695889) (lf 15302516836) (lf 1695889) (lf 1695889)) (lf 417827) (lf 51133398294557) (lf 3391779)) (node (lf 120409073885339) (lf 106115557187757) (lf 1925283) (lf 3490133)) (node (lf 11476967587) (lf 46734412128261) (lf 13429788191944845393964) (lf 14228185172)) (node (lf 1053944578930204834) (lf 1695943) (lf 139104127525053) (lf 13892943916))) (node (node (node (lf 11879456905) (lf 126458870415456) (lf 11879456905) (lf 11879456905)) (lf 7986274327) (lf 139103053766869) (lf 3391797)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 57731273252903) (lf 3359079)) (node (lf 55528894341157) (lf 40136939708425) (lf 9298226494919463764140) (lf 12885426200)) (node (lf 6936768500368374268044) (lf 5704933395) (lf 8523620417) (lf 125356405981236))))) (node (node (node (node (node (lf 1327238) (lf 105565599039546) (lf 1327238) (lf 1327238)) (lf 1433647) (lf 46734814781461) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 16644866148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396180759831953430) (lf 123709890928797) (lf 3359031)) (node (lf 2214846491) (lf 4362592315) (lf 13208400242012120989734) (lf 3359083)) (node (lf 125906229436579) (lf 57729259970569) (lf 13503516619794991923246) (lf 14227767320))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 26941189365801) (lf 53332287332425) (lf 3178765)) (node (lf 46730922074117) (lf 104466222637210) (lf 15101321435) (lf 3522881)) (node (lf 18144022470681) (lf 140200686117039) (lf 15638241449) (lf 3391869)) (node (lf 1384489) (lf 8560262142083443753096) (lf 130857723298000) (lf 116558702215196))) (node (node (node (lf 9887797112474236461060) (lf 123158724870216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953460909) (lf 6241869907) (lf 3195163)) (node (lf 10330573011789929414664) (lf 35738221977629) (lf 123709890896033) (lf 3244363)) (node (lf 106113677893777) (lf 869299194305052832) (lf 16040943787) (lf 11543830572)) (node (lf 32438613270563) (lf 15906513101) (lf 16712007896) (lf 123156577386536))) (node (node (node (lf 1695919) (lf 16912449615) (lf 1695919) (lf 1695919)) (lf 1387141674136125476) (lf 68725987057741) (lf 3375401)) (node (lf 18143888236557) (lf 139100906021045) (lf 1603340847951945764) (lf 3244383)) (node (lf 29139809902627) (lf 125908377215173) (lf 139104127639725) (lf 2031623)) (node (lf 59926403964965) (lf 12396644407632502292496) (lf 139104060407996) (lf 16644407340)))) (node (node (node (node (lf 4630618117) (lf 13893058618) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 12544200349672429617172) (lf 3293443)) (node (node (lf 5570256915) (lf 138553901154406) (lf 5570256915) (lf 5570256915)) (lf 16711688361) (lf 139103053717709) (lf 3506487)) (node (lf 4228112407) (lf 8523358271) (lf 57731273498665) (lf 3211631)) (node (lf 1368103) (lf 99135754527527676485861384) (lf 16040943791) (lf 2031640))) (node (node (node (lf 22541666164741) (lf 16644571200) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 15101272277) (lf 3244303)) (node (lf 46732801122309) (lf 1548349) (lf 140202833862815) (lf 3260741)) (node (lf 18143888220177) (lf 864796144299262110) (lf 16712016041) (lf 3359103)) (node (lf 10920940892388331929636) (lf 1925325) (lf 129757943038128) (lf 16644276252))) (node (node (node (lf 112160656195725) (lf 138551887888456) (lf 112160656195725) (lf 112160656195725)) (lf 12953460881) (lf 14967087323) (lf 3375389)) (node (lf 32437673631771) (lf 68723839311901) (lf 1013431976446263456) (lf 3178833)) (node (lf 1008894837821505680) (lf 1613893) (lf 59930565189677) (lf 12483354682)) (node (lf 102816082665643) (lf 15906611405) (lf 8389615675) (lf 138549740404776))) (node (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 1387141674136010772) (lf 51132995575837) (lf 3506473)) (node (lf 85837127663781805736280084) (lf 106115557138605) (lf 13134568226422339960868) (lf 3514795)) (node (lf 29140078370853) (lf 125358554316997) (lf 16980484301) (lf 17046683655)) (node (lf 59926672416805) (lf 14027432081) (lf 140203773386943) (lf 105565196386356)))) (node (node (node (node (lf 73735) (lf 126456320278586) (lf 73735) (lf 73735)) (lf 7449600047) (lf 120960574849172) (lf 3449251)) (node (node (lf 29138736029715) (lf 139654889193596) (lf 29138736029715) (lf 29138736029715)) (lf 16644571304) (lf 9298167940976811344076) (lf 3440955)) (node (lf 14966595743) (lf 4228341791) (lf 136904835916005) (lf 3359091)) (node (lf 56628003282983) (lf 128106595147913) (lf 140203773485287) (lf 94568469331996))) (node (node (node (lf 40134926082057) (lf 14227767363) (lf 40134926082057) (lf 40134926082057)) (lf 11215908654132681342992) (lf 16711950553) (lf 3358995)) (node (lf 1237015) (lf 68723839311931) (lf 6510338141) (lf 3342663)) (node (lf 53330676293661) (lf 4362592289) (lf 1925227) (lf 3539327)) (node (lf 11879653543) (lf 128657491869900) (lf 1007699) (lf 98967321215016))) (node (node (node (lf 1187975) (lf 15033172047) (lf 1187975) (lf 1187975)) (lf 3557187619) (lf 1810525) (lf 3522845)) (node (lf 10404369013426501148690) (lf 68723570745373) (lf 1876131) (lf 3391829)) (node (lf 2885984291) (lf 46734143692805) (lf 59930162339885) (lf 13422878792)) (node (lf 129205167038635) (lf 778319) (lf 2072701) (lf 105564659515436))) (node (node (node (lf 10805715085) (lf 138552693194836) (lf 10805715085) (lf 10805715085)) (lf 103366241058964) (lf 123709890978005) (lf 3178801)) (node (lf 121506572230805) (lf 139101174472877) (lf 128108474179749) (lf 3457381)) (node (lf 55528894308389) (lf 15503794375) (lf 139104127590573) (lf 11543085080)) (node (lf 90673421238059478307651620) (lf 15101206673) (lf 140203706269886) (lf 13893009460)))) (node (node (node (node (lf 1122439) (lf 12885450816) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 14899937430) (lf 3522821)) (node (lf 15944596496389) (lf 94905178124558541550665754) (lf 9298154428528259072156) (lf 3350935)) (node (lf 12819095703) (lf 96114251527134608856825886) (lf 136904835915977) (lf 3449251)) (node (lf 88859811084653856798556166) (lf 8560262142083443769540) (lf 16040960233) (lf 10469531676))) (node (node (node (lf 1155085) (lf 17046683715) (lf 1155085) (lf 1155085)) (lf 12953460911) (lf 136903762026697) (lf 3424537)) (node (lf 10604437638) (lf 33539064438813) (lf 123710025212121) (lf 3490121)) (node (lf 87046201075363972919820304) (lf 12953575601) (lf 13355992209000642732074) (lf 10469212167)) (node (lf 1400875) (lf 7315497029) (lf 8523800679) (lf 109962437656616))) (node (node (node (lf 1302663) (lf 15435874383) (lf 1302663) (lf 1302663)) (lf 417811) (lf 68725718605853) (lf 3457315)) (node (lf 102265185861787) (lf 106115557187741) (lf 128658297356450) (lf 3539285)) (node (lf 1351843) (lf 55531042021381) (lf 15906726117) (lf 15033171975)) (node (lf 1053944579064422562) (lf 1827023) (lf 16980476124) (lf 116559775957036))) (node (node (node (lf 14026940553) (lf 16644833376) (lf 14026940553) (lf 14026940553)) (lf 1396149972701069334) (lf 121510733455517) (lf 3424565)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 13208400242012188368966) (lf 3408231)) (node (lf 55528357404677) (lf 44535120453641) (lf 1957999) (lf 548888)) (node (lf 8707709976289488486564) (lf 12470404363979179180050) (lf 8389402689) (lf 126455917625396))))) (node (node (node (node (node (lf 872488965) (lf 12482797626) (lf 872488965) (lf 872488965)) (lf 3288719403) (lf 12544200349672429731908) (lf 3227907)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 12953493673) (lf 139103322218701) (lf 3408183)) (node (lf 2214846487) (lf 69823350956091) (lf 1071984270166769830) (lf 3309933)) (node (lf 125905692598437) (lf 99135164195684672269221896) (lf 13503584176538449985582) (lf 15033171992))) (node (node (node (lf 13745036271621) (lf 123158187999296) (lf 13745036271621) (lf 13745036271621)) (lf 35737416622125) (lf 53332287332377) (lf 3244301)) (node (lf 46732801155093) (lf 855787295844155546) (lf 140202833862875) (lf 3547567)) (node (lf 35736342749213) (lf 140200686117023) (lf 136904835899593) (lf 3416479)) (node (lf 26940786663461) (lf 12175328519692063703106) (lf 130857723297968) (lf 123155772080156))) (node (node (node (lf 9887797121270329483268) (lf 125357748158536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 6241869851) (lf 3244315)) (node (lf 10330573015638421454856) (lf 68723839311925) (lf 1013431976714764496) (lf 3260747)) (node (lf 123705863938193) (lf 565315) (lf 1925291) (lf 12080021511)) (node (lf 58827831877675) (lf 14832738501) (lf 8523849851) (lf 125355600674856))) (node (node (node (lf 927837191354318982) (lf 16913129596) (lf 927837191354318982) (lf 927837191354318982)) (lf 1387141674136125460) (lf 53332555702301) (lf 3408169)) (node (lf 51129237069845) (lf 103916399599773) (lf 13134568226422339960868) (lf 3277151)) (node (lf 55528088969251) (lf 125908377247941) (lf 16980484325) (lf 2031751)) (node (lf 59926403964941) (lf 123709085556937) (lf 2089087) (lf 138550008840236)))) (node (node (node (node (lf 4630683653) (lf 116560715481146) (lf 4630683653) (lf 4630683653)) (lf 3154468903) (lf 121510599237829) (lf 3326211)) (node (node (lf 82814444134824463330082835) (lf 139653412798566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12886376616) (lf 121510330736797) (lf 3522871)) (node (lf 6375596055) (lf 69823350956079) (lf 57731273269289) (lf 3285391)) (node (lf 2751782947) (lf 119311039013063) (lf 17114718439) (lf 16912449560))) (node (node (node (lf 40133852209157) (lf 138551351017536) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605713) (lf 14564368585) (lf 3260687)) (node (lf 117110136348821) (lf 35738222026805) (lf 17114587355) (lf 3162439)) (node (lf 35736342732825) (lf 1144019321196232862) (lf 15638012073) (lf 3383707)) (node (lf 10920940888539839889416) (lf 1794255) (lf 1007735) (lf 138548935098396))) (node (node (node (lf 112161729937549) (lf 139651399532616) (lf 112161729937549) (lf 112161729937549)) (lf 7084346957107568115856) (lf 14832853147) (lf 3391773)) (node (lf 32437539397651) (lf 33538661785629) (lf 1013430876934635680) (lf 3227987)) (node (lf 1008911880453079196) (lf 46734412161093) (lf 68726792478765) (lf 12885426183)) (node (lf 129204361732267) (lf 14832738445) (lf 8523833403) (lf 139649252048936))) (node (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (lf 12685058213) (lf 68725718556701) (lf 3522857)) (node (lf 85837127663781805736230924) (lf 106115557138589) (lf 15906709733) (lf 3375461)) (node (lf 24741763391493) (lf 1630279) (lf 16980484269) (lf 17046757502)) (node (lf 59926672416781) (lf 15101206729) (lf 17114710238) (lf 12080144436)))) (node (node (node (node (lf 188423) (lf 16644522042) (lf 188423) (lf 188423)) (lf 12819243183) (lf 14967054535) (lf 3457285)) (node (lf 46730922074131) (lf 136352328220840) (lf 8265136760400524181660) (lf 3506491)) (node (lf 10671579287) (lf 8523341883) (lf 16712016103) (lf 3391859)) (node (lf 6912548903) (lf 119311039013061) (lf 140203773485231) (lf 98966515908636))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783085) (lf 16711885001) (lf 3211543)) (node (lf 1677910035) (lf 33539064504365) (lf 6510321753) (lf 3375433)) (node (lf 35736342700049) (lf 4362477601) (lf 7449976939) (lf 3211649)) (node (lf 11879653541) (lf 1679437) (lf 1007667) (lf 102265856147496))) (node (node (node (lf 1302673) (lf 15034081376) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 53332555817045) (lf 3178785)) (node (lf 102815008792731) (lf 95509714830349899919622172) (lf 1925351) (lf 3424597)) (node (lf 2886000675) (lf 55530236715013) (lf 68726792233005) (lf 1695879)) (node (lf 129205167055019) (lf 909391) (lf 8389500989) (lf 11543273516))) (node (node (node (lf 14026940557) (lf 139652204838996) (lf 14026940557) (lf 14026940557)) (lf 4228177943) (lf 139103322218715) (lf 3309873)) (node (lf 103914654638229) (lf 139101174472861) (lf 1062977070777794724) (lf 3506533)) (node (lf 55528088969221) (lf 1035941177416278150) (lf 130307497500845) (lf 12080021528)) (node (lf 90673421238057828838834188) (lf 8265082710607389065360) (lf 8523849825) (lf 116560312827956)))) (node (node (node (node (lf 1237127) (lf 109964048269376) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 14497136790) (lf 3547567)) (node (lf 29139004497941) (lf 94905178115550791936065562) (lf 9298167940976408625308) (lf 3375425)) (node (lf 14966579351) (lf 106115691405487) (lf 136904835915945) (lf 3187075)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 16040960209) (lf 109961632350236))) (node (node (node (lf 24740957921293) (lf 13422420040) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 136904298930377) (lf 3473689)) (node (lf 18143619768341) (lf 68723570860077) (lf 123710025212113) (lf 3539273)) (node (lf 106113677910173) (lf 12953575585) (lf 16040960235) (lf 10470088732)) (node (lf 25841543503907) (lf 7315496973) (lf 1040503) (lf 11274936360))) (node (node (node (lf 1433735) (lf 15436734566) (lf 1433735) (lf 1433735)) (lf 3959840803) (lf 53332555767885) (lf 3211559)) (node (lf 119857371906203) (lf 139101174472891) (lf 1876069) (lf 3359067)) (node (lf 1400995) (lf 97926090784102505085681668) (lf 16980484331) (lf 15033491552)) (node (lf 1417261) (lf 1958095) (lf 16980476092) (lf 123156845821996))) (node (node (node (lf 11879587985) (lf 138553498501216) (lf 11879587985) (lf 11879587985)) (lf 1396180759832051750) (lf 139103053766813) (lf 3473717)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 13208400242012188368934) (lf 3424615)) (node (lf 55528894275589) (lf 57729259986953) (lf 69826438324327) (lf 13422362648)) (node (lf 8707709976289488486540) (lf 1744981) (lf 211114689036352) (lf 16644472884))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88c2d44a45869a13da202c40509d1290e2be85aa94830f7c1ed8506947f1d8c0024a3d843a0aaa51dc5ab0b5a0f3429f83b4947313444144a37878e0f0c1ce4a358606274245cca05117128ce0bd816d0f8d28c601080230a0d28be19182dd054a0d1406b89b6945b094446f4a2b89521062514c3df07b216aa24fc01f0009126624f83ab0931289e43d84d110f12896268882a94471344269859a944315140ec4a1f84a60aec13546018e3e180400046ab8e361aaa50ec0b70189286e2e0888e943323243324a1784ce23a420446cb8d960e9a50ac2670cf60302509c427014e2832508c2e104e9255e2958956941f14344e589ed09c92836064867b04cd282e12982af04cd28261288282940f11ec2294a058b6e176437a84e4940725042714a0188c210224ffc5b5081127f612889c493f702e405b862693f305d44b748cf8576233a4fbc35309c52776134893b8b721022335c93b0cd5269e2ec89a7081108de121823700cd1cae27186f58e561bd2321c42b13b918f638e863c8c3f187c321462b8c56014a131c25302ea098c4fac67b019127ce28e85c48c33186433546698e3a19a24f8c18904e927be05089dc91d70964182819713a2242c0d848bd917a19a2362c6c5074d1b5647586d493db1bc433349eb804a06ca4f4c4270276030a4f3c0ab13cb118c4f1c42506a610324eec13113b927861a6840c8a4f149c2e249df8852277601a80c893b7029c20546c78a5e16b2305c3a70c161b1a4ecc04b0405275e0c9831304fd1906376864093ab0ce445e863c93a70adc12988de93a317040cb827e939f142427149cd802e006414149cb8a1a065c0d649c9832e143c0d749c7814e09b24e2c2d104c9037e22780de93870d9c20849c1894a131a4dfc55f0b4926f646287229377136400249b98952163c2f749b7849a08f403349b5864a17c24d9c55f0d8315b41da46038c061b041d349b184a60abc13241518e42181206ec11901b9053e0a7805702a126be053842904ce16e420549ad8b9e0a6a4d5c8b504c926a63ff8175110908ee2c9823b0b55269e39486d78e3a1b5a4d2c5bf062e0a024d1c7b313430ab449a48a98abe22a24cfc1d10545267636183a693370b8415246538a92177230dc61b0ca526662fe878e932f21fc16587de929f0abc4a7499586520cac03349938ace20a24c8c4a90be5263e0e882a8931b14bc4ae4943863e250a4c5c49100570bac2f0402986520a8a013c029004e00ac3b949898a5617124c3c48b0bc12616145878c9307122c4c0c2fd0bc125fe2fe889092fb12444bdc2f70bc125e616182af0fa525d6192832700cd00ae015802712ea1dfa4bbc8e9081525d6013878d12e714c44b8c4370b8925be128826892db07440fe496b85860b1c3f349698922104a4b3c4db07692596474826a92c70bd42f04961830609d2327c7270c9d257e2a484550bb92576120856f0b59256e2ee84d3115125661e483c70bb9255e21f85c492ab159c2ee49538b1e17c24a8c4e90dea186433f825104d5253e1828338929b0dd420f494b8476019a4a4c56b09ed1cae389872a928f09a44a2c8b509d1250e190806692831bd438986d8927f085c0898066927b1d44461493b8c3219fa32ac61f0ca919ce38986728de31c9c378493985ea24d249bc2d308d203ba499c575126524d62b785de92670bd42ef493185a611bc2ec492f830e06ea322c7210c8924b63b3800487430e8c1d083e906d924ae146878c92531d24002492788aa1042492c5750bbd247e162891f04c6248e33a86a092431d14002491f858a0ce248ec73b1185246e3ad885300cd24663a880048de71c7437949178e9a001248ac2f10bc1244e25485ee922309242d548f18ac623c2487c5150b89243618288c692172314332411b8236037a484c0c30d0b1a143978638920f014c1d3862b120b1c843614903890a104a480c5210b8923fe21d88f891fb12442f048fb8ace177a47cc48308251bae37686ea8dff1c7437f468f8c3e1a3a396c72f0e5923de37d84fe822f045c05e48f581b6114a479c7330d131c7434448ad867222b420648f18ae60ed2460c091118209d2477c56b048e080c03b85ac8d07187c34148ed8b3e132a33dc67b11d71c9c31d48e98db61a0238ac7150b75188602980370c521c7c31048e781ae0a92472c2e304e9238e2e084fe91c3012410146338d6a184602986110c65237e0b6826491bb0b4446dc17b04c9236614687bc91af1bec44c48d582ea0992469c2530bb2099c468c6150e511b6e30d86da919f094c133415b840607fc0ad81dc8e4b1c9c39248cd87ea132a465c5c102e2065c27284ff0dde232639786fa918f17041158197067209fc34f88c58e5e1a12461c4d5000923060c28004917f057426e48bd8e3a1a8a45dc0ef01da010406780cd0c4f000402986050e4218aa023c0ef01da011c06786270c130004303c6090c0d22e613288b789ca22d633f88b38e261bd2458c25104cd1a9630f86a4915f11ec24683b4915b1a84455c7270da922a623b84870769229e02b8059065922960488274914700041d386070e361b12450c4830bb919f617885de8c2b185433e489f87ea092c2d5460f8002184430746758e4e19ea119c053046618a438f8674913b051c0a080669137164c2f84899832e13fa44bc47f09260ed21b2c3650821) (q (ReplayFast.packedGroup 6 0xbcc3d2463587f218d2083c10701891616106858494a3088c52849d784b2275a58cc25901722c6259bc58b0bdd2cd605a836f08412cce3788b3186ba05dc2744677856a0aec3f642358cee08d22acc5590e0f0e9c3834b2f8c8a034a596c3f9080d24f649e882896571db441e890696531354387412b825602e40634b2785de0bb43ca4b2582160a72591c0171416241a590c27f152a0a0256ac3e107de213401a8ad4963f00b40bb81b2963b16d42e885d307761b2a58dc3590ab52c6618a8280962f025c205486790ce0ed2429c85307691b062b386c0962b08b40d94b138ada2ba2588c3eb09952c3e018812d01911b0642d86c0961b159c3fd4b0b8ace1f82584c5670f512c1e1118344960b094c5514b03860617c2580c31b063218aa57fc2ad05ea271c0b687d28dc30bc417e879a8d330bec17e87948003000434c4473877a10321ddc4090776102a22dc60b0dc211ca225c3f901a2116c221844a94170d2c1a3840a821f04a408780c288870fe422184088caf029c50543618c3a18ac354860507f6102420583bb06c104f632b813c95fb0d2c38a4afb8f820ed257cc35315ef25141354af585ee1e4a579c1830e152bc63788abe95df10fc2934aed87f2115c2044aeb89b224b2312c4d51259180e17b87a483eb13a437c86f70d061b6c13485b913b501160fc81f5008a071c301862495d3208c1da4ae78a562022572c9c70cf6277a571c619036529660b68a58802f005c00a80c48cd719ac0d9471f85fe1782359c6b30e3e0dc413484fd15c3196c33f4adf861e0c4430b4add8a1a1392567cacf0ccd2b66050846315b2243256dc6f909d12b6631d88ab13c52b5e3fa83b495ab0d4c1c64ad3827604bc3d34185830a2462568c4270142118c2044acf8de213a2566c45708be1b2a277c4ef0bb92b2e2958970959317040cb850d0a012b1e10689a4958b2134561c4370a4d2b060ba8abf8a222af61a984e8957714842d34ab9884610a42e2851d10112ade3908268956b00c409c80c8956707140ac4ab1805a06ba557c57d1195023e1fd80b7011d2aa63d88aa90f552ab63ed86c095570fec2044aa98b1e0cec2f84aa7838a0a6a552c4350b892a8e0538266954310d44ce4a9f8a3a25c254ec4d90e092a362888a8c8d7b136435e48a582c2229254dc3170b7e0964317827f152b064c54a4a99860617ca2d7c3130b5d2a5e0e08626952b063c4d24a9382e21392548c171141d2a3e06286850c5d28ee1aa840c9447063c0b181ae8c670f4c3198372944328843ca82b10f31288615982c90fa527ee0e28628933b145c2e2490582e206ca3adc5bf04fd16be12c8193038209fc2d7829a8eaf1efc3dd86268e7f20dc42a875d0c4d1cbe1fa85ac8e4f094438d82670e4319d4343471f84aa095c304471d879a0f2420a471b84a20a0238cc25104fd1c5e0e887008e270964482470f8ebe0012385c76b00091c1639d80048e031d6c00246ed8e7e0012374c76100091b7e3b780048da31d0c00246cf8eaa0012364c75707691af6011800486ef0f6c1bb469d8eae00121b9c3d306e50dc61e9837086e70d241b9437186920dc234dc69d0d35192e34e864a874f1ba41d340538dd2014a000c6e900011ab638786ac87fb1c6c1fe46618e361982359c71b0d651aee390899c8c0b1c84302461d8e3e1872357c71f0e151a9e38f86ae80271a9c009466f8d4e19ba309c71d0c2518d639386348c531c9c31446938e4e1a4a32ec6ed0d7918b6389862c8c1b1c4c306465b8e261c0232cc7130d7514f6397853c88971cbc22541598e5e0562047c72f011d16ee38c85ba8c6b1c5c2dd453d8e0a14f2225c6df08950ff636783fc8c631b441fe43a78d920e9a0acc65902b118b632e81588c53196c0ac408f8c6a023a029c63100a5187631480528c2f18b402940138c3a004a309c6130025183630b80128003183400048bb857a22ea4f7ca291475269600b89fa8b0b0f5c2c2490d884a27ba482c2b11219232e28688ca8c4300543104637886e2532317c2591349067600c819c87fb0d2c1fe458787ae161a1b0c34706c1128e1ea84a286bf0d1c1af4037802a00da1b9c01b06e50dc600d837087cb0f441f243f787be288a01dc01d007506861ec83f6817b007c05e4021804206820d1c0210345166e1ef859a81eb087451040df81ea037a08bc01f022d05463178052817702ec00081510c6d235e39788d68dc7128c1d389050dc518163028000951b0d4c1c44a8b832e06ba544c0b5083d2a1e0e981fc950b065c2be84fe950722cc2764a81853a24fe33c86918e5e1a4203fc07f127d29fe39485d894fb129c2f94a7b89520fbc21984c694f302cc0814239848e08e40334a778cf21c5639787148d87034c303c0010c0e191a2c2c3a70b0a1b0c390870c94eb11342f9493b9276099a539c3cd079e07fa37dc72f0df613f2538c58b0be129be3b981750f1129b61e183cd0b5129ae29f85f094d30b4c15d879894cf02d42104a6586460a8a202c405080d298e2c785a68caf195c0294a6193b20da427b46578c521c7c32b4a5f8afa169a52ec05900ae0cba317c70f0c5d296e268881294b305d43f04a5784a2274252ac44f0549294e2b885a894a30c0c1a24a4f85b60c8c1a248f78e5e23da24ec0e3093929362c585610b51292e134866b035929263358268948f) (ReplayFast.packedGroup 6 0x65c4e48b9302e605944d24aff89b2245a573c50d11312426484871a823f107c08f841895cb15e42f2411f823e02f22d1c43706ed106e05a841a878f11ec20943818ade0b5e17d85de81ef0f1c14587eb04a2168c29682d7100a03dc408877902761d344b885c51012108c218880f014e2a8c5bd86810cfe190436d86eb116627a405a8ae50bba11544f1840d10260e0425d84d109420ddc2104ae58a9215bc2b387d310262b760bd835309d51bee37d86ee92f3029c57242198b5a169410c859a9283027c32148af8b5a169410c83f6915b05d456e43c78f6e0b5c14783c710260b5c40280f710221de4457852b0a2e202440a842b12f222b42a4856f128122be4578979855a0b5c402880d0bbe17842af856d0ade0ed423f8a20915f0f1c40982d7100a03dc40688af0a92157c2b6856f076a1f4c1158171141e20544bc881b0b1e286625785ee92f317ec40848af8b8a108c1e38813115b1de416b88050bba177c17d82fd0fa61e641158171115a0c0c186881b0be215f42c788150b82065c28689cb143213fa456c2d7100a03dc408813b100e202c19c869f0d421a8c46288ab0c7a19a45b489cb102a135c457880f01422b4458785b90b622c821e3c2d7100a03dc4088779027614842b388fb055a0bec17e826f0fa61e6427b822b09a60d342e2895508461154457880f078e028445645a385ae201415682c512f21e642ef85650b45235612888d495831bc45494ab9887a27ca2d1c80d0bc215e42d14a5b879a1782528c26d0cf6190a492c8b515250b5e3bc82d7124a2e2a4b4c8e913c5249656089250122027c0538799101e10c44b4492585ae2b9c07b881105ae145c40a82510a12201c40589cf04d2099c4fc816d055a204c49287d2939f094421581970b8200d45c986790d0219fc46286410c32274455a89c9036205940b9820b13490b5e14487eb05ae20542e2828d0ef21edc21b84311012203c55c8a5a85af25c416b880f0e9710c42e242d790121de414687b7006a065c07b88110856170414487eb04a2273c19885d50e96201c0538b93016e2bfc320890d01921e6409182f705ae19e433f88c50c32274452881b085af029c551826902da00060b2817300020b5a57fc0a70d022bfc4fc88fb10252e4e14186850189273e4b889ce95830a243f549cf939e2054404850f11e1273e52d89cf102a0a343db8511153e20224e7c50d11e30a343db45a388fe0ed207bc5a3101e03dc14682890ef21edc3f58251172619fc45988f1055a0bd43e98957101200d45608b611026205428a8aa491e303dc2d1880f0ef20a343db82890fd62e4c33f88b3101a177c47885e10a92204c2438477076a15944e78aa49727029c57f89f911e2204a2d1c43b0b8a03dc24185dd0bc20d0c2d14ab98a220d4c55c40f781ee2a924a0c9410fa52e1e0538726928308ac54848a99282101a07bcb870ace204c07b880f11522e5417d8b930fd52e5645482ad01ee203c4098b870a9220143e989cf0df21a0c5cc87eb05161edc0b8822b141e2e525ccc17b1719273e3e98509139e0d4c404853115261eda454c5e1170e20344544b9782f609b207bc5c3170e03dc2988b9707920daa5cbc483082103de07b8778950715941da40f78906178407b88ff84e223fa07bc7b710261fac0ba84830b8614245c38549055a03dc17f8799013e1044136834d150619fa07bc4830b862e1c18080f70b47168c26740f781ee23fa5c3cb871142203a5c3c5df170e204c4028aa5172e1fac14582fb0f6e1f4c0b8822b0a2e20544e586670a561bc455f8808972f2e4c2ef4b958a2e205255ccab903eb029c0fa4b939716142415681750a5620245c8c353171f13a437c8683171b09441324b8b8a5a1eda5c4c12f08121b540614b87901a256a581c8c511922c0a457c80d115d0f1e2b38303061a206c4aa85df14ea0bf41378497078e13da5c2c6a3067123c62f085df08ee23c25c1c95906d523c640688f0917b22f40d84b7f884e2dfa5c0c2c7056a1faa5bfc251014e28045bec8e904cd2dee09d8a1296f3231413f40118b620fec28086050d620dc2004c0a30012032431d8675115609a400889da92ef05fc13440098012002c4bb4b77933e1c2a4a5c24b12952dd62e285170a560dda5b9c429014204bc16280c3135e18ea56ac435145526be33a88ab135d25de4bb8268948f2dcc05085090a2e14b42958521111a1f344268887085200d41a985c1032e07d44008a4716960a244174a478c7218ec31f88c90de2186432c84ff09c606c456a857d0a92291a0fac17503e92dce5b98521110d2dce43f852d0f9a2b64295884c96e32b644434b6f822202f25b6c65b0d152dae1b5841096d300b404e80c896cf15345494b6584b609743024a53848e0fb452945978b2e17c2581c5c1032e13fc2be8b0304fd2d8e0c1870096c3237c0b68b5f8cfe18644e44b5d848a2d6e179834496b300d428785c1032e27245118283036205bc11689a496af154c5494b558daa03125a9c18912912d461a9851109c52d3e1f7843f099d2d3614e808905360a7429c80d30c961b2a5a5c0a1025e277a5a4c79705e61f425a3c6590db12d16066812501d92d0e0c18918862b109c5004313862a0c4c30b4b418e521b5c2064b3f860617d259ec4d111c3135451f42438486238259dc3fb081516362c685a89673))) (q (ReplayFast.packedGroup 6 0x217c0e883af07621b04031880d01be208c0ee885f0a9230ec3fa828b10c530ee1588c3a81bf0f641ef8c3e80c7152461e80df0fea0aa403181810d39037e1ec83df01be208c61fc9110a5a218a06fc17b01be139437c868305862e3206fc5090a16037c4314c3d8a920ab417287f5187705ec5c6867f116613945f688630a12037e4b8884080c7018c13a80df0bc11e0e0b886f90cde272401a878283bb146c52041d180ca0ec40e8815f03b107460e881dc84bb097405b828283a3074434e41dd80ca0ec40af81dc987305d445688b5136130de0ba89ab115930ce23f88f498370f7c1ee85ef10d52ea643780a70f110a1648589ca84fb0a142d9827c95bf2ea4333498f8cf6030a4b3c96703a2263c1738c3318351ace2de81b3163e00c43598ade986b029c3c64c3394b6300a541c2e71506267a60dc15d04012a0e54180031836046411c4bc3909e1f3c5e187909837074417382a89507259c0e882e702ba07ea4b3c98f12cd296e2bc8a8292cf012c4b3480794b6177a080cc1b018a201c31540fd81fa040403a804e8eb70c5c3ad4c318bc217742ba830095eb1f143e6846315e9294604f8a50931f0b9c06d898e985f029c2044c2d812e2aaa18fc31f054d30ae29084f70b5a17141e08397034130a62d583c50b4d309e1818b5c95030afc0bd8a80984b118460c4c2388c21032610c521115d307e2af85e2983b08741534c1b827200c4063471180a61c420ebc31f03ad1cae2a9872a980b10c45d68b951809075e0eb82a293bb22ac4ee4c1985a2154c0bd8a1f8b9a287c46885d8837306e42d34c1781b60a922a1c5430545305623f85e09827141c26c89b5004130462b4855d10cd1a163428280970b19a45c24a47948e1eba607c2f904e924162888904981b031c3428284980f1714295851706ee047a5d0c1970b8200d45d08c0696c305d412885c1032e0a0c343868b0de2186432d8b6109d127ae28681750c3222cc45684e90a920d342d683a5044627aa280c50d0a01302e11789a48a0317040cb89f915c21402604cc05083d301e0cb85c1006a1a3c33789d1050a27240d8825b02ee08c411489a4914b1b7437c840b114a13a2602c99d06ed300e2b8856110cd3006296828e973f11ec2ee4b9d8a9215bc272817b0fd100461a58010971302845c4408f812e023a1b0ca0b06c12d862878b9e8c4f09445b0407b802a01ea1a8c34706a1006600c86268ba7170444c444b8ba6112a300c3470c012dde1628b9c96eb0b9c5bb4b2b90d22caa3abc7410ead00ee295803a9693008c5ba4ab384be2aca047c25d011d27de28589f684870bcc1214633803618ca556c56f15592c9e5938b48961715bc5854bff8fb60ed25fec8630769168e01185a286ef008c1bb4bfb85e223ea03dc031005a01ea55bc251014e2adc1414bf98d1e16ea5c4c46f17112fde33781ac97eb0abc182872697e701642cd4bf18aca177a37ac6f50bb12fbe43583b497db142c2724beb95d6222a5f4c35308150e4e210839308392f9e00f8023083d179617585e4968f2d1c2034be585ee2f8e24985e297c302844f24bdf844e2f125eec50b0a0114f60e3853c97b70f8c1c6435186a20d5c4514bc78b5a2f1c2d5472b86a61caa5e7c3ad179d1cae39585d897b30b440bd826a97af105c2f74bd588f2114a5e9c2bb057e1f425e8c1350ee12f3e1d98496979b0b941524bcb8de613aa5e4c3c906d9226e192889a978f14fc2cd4bc582a2192448380d30ba20a7240bc2e505e2205c183882c978704ec5db4bc1814600bc06448f9885a23e2188c4290a220c425dfc0ab013e1e125dec2d3058a20ba5ddc6750e4a09942db85d88f471e8c1da4bb9885a120c5b54a8184a6173454089c49367218c4d94bb7806a10ac0644bb5857a0a72364c6c900092a1e2b08a869767152422a85e28c031804354835e936b16644da495188261044048834d12a10836106820909fd2ec60b5860889db05d42764b9b892615b42f24aff828a2bfa5a7c6a70d992bfe09f8066939f10bc20c48138abe177a404c58f0bde04842f847d381ee205a3dbc12301911d36218841281ef1f4c3db80f710321d344048805102617e440d88f1886a2b542e2851f0a620dda409c0f7103220245cd880490131f4c47848078146025430247eb8a5a1712313c193031e189a3e9caff1596065c2e084f9169e20143bc874d10120ddc01a87d30b8a0a2429087eb102609440ba89c90cca231454482828fa7201c3f582510fa5201e5a7828910091f4e3bc88090a1e10d44088431101e108c5a7880501ee2064403880b0622029c40989cf0a422a8c13482ad05a229a40b087d3048a15ac47789d9034216b25a7c0f7103217f44088435169d2ebe28b821e969f03dc40c85f9103617f4408874d0b8a14ac28b8377145501ee5b2862a807710fc1f783a3007601e403d8b4f099a11344f7421f8b1e254c28384d9043e00825d6c431023d2eae2a5816711452bfe57f881497531bc42714ba78362242c1424ba5818a2e8e04b80a50c09240e21d828f015e240a5d0c30b06121a3c33781af036205dc0b38231134a18ac5b28282973f17040cb89c906f614025cec09f025e27d64fa826c973717f44084b95887a2622188c35303e90c3e1878311120d2e2e2a381dc96d3147c2834b47968e0e32493c34d124d2c3e01a82510b82) (q (ReplayFast.packedGroup 6 0x29643d940458b7e0114440874b0f9e13c42f2474b8b82223c28f8aa489e316fc022888109e21fa42bb85b311be1a0433f86db11661d2c43b874d10ae22223a6c5bf0e99215e577884f10be11544aa474b914210ec24185490b8a14245498955111101162f285bf09e21fa4434883d0eda15dc2d885b3008a0a3441885c10276223c28f8a9f0b8a213c211843110ee029c5518a1716f619e4340861508aa117c231845700661a4432086a30bc21ec44a3849f85d609e405c80b70fa62f7c19c40458b7e13c43f48869107a15dc2d885b30f9e05b446f86810cfe190436d86730e9621dc0538427142e0eec5768ad1156a11543d885e10bba0bdc175854910621f4c115813b093e01123a5c5b30aee16fc27887e90f9e237c33f88b302da1d2c4448b95109e14445ce85dd092229443d8474b8b7e17043a5888e89e315dc2df85b10b6613c42e0888f0a3e2a7c2e2884f084610c443b8aa30d02134436d83db111113c627889390bcb16fc2e0888f154216fc44a85c1111e15dc2d8888116fe179443b44f18b7e20c43e785770b66215c44a84f10f62027c09785fd110210d44ab8b49109e00d45448a1489e316fc4188b8b154a13c443b852111121d361888957109d13c62848435090a1044278888902ea1d325c5c5bf0bfa220257fc4d317dd225e54186de8043008444b4a5b8042296a4b3c02112cd2a0e0108a82945f008457f494b8042252a11bc021046d0ed601083b480ff008403f4995804226524bac02112e926de0108a2e8473008411c49b5804226da4adc02112b5250e010894280cf0084033489d804222724d0c0211506001242bc5bf10621f3c2bb85b310ae223c49a82e905fe1ec404f82670d02190436d89a1136a22045c58889186e15244508877169614ac4274b8b8b7e09842ba8aef18622284427845510be21da4dac09f0b7e14ac5e149a1954a25c45e1888090af15dc2df893505fe1ec4097899d0b66027c13386810db616fc2d88423141a00d44278ab9087e21dc56888808aef15dc14689a114820ab440385e1136a1f542e082cf10561e6c23f8856936b0ab42f0880705860b143ca85c108fe1f8c26b8bfe934315dc1468261134226d433bc7d3055e19dc4174b8380422a0c48c43d987b20dca532c88d058e20aa4dac0210aee0a344d08a29150626d451fc02115061c2a4dac2c71231219e2e0882a901b17043d5459988fe15945f74595911e136436f4577855a16fc130880d051e15dc43389b505760b443e983230b8217c43f185950b3213640ec8a64936b16fc43387e70b820adc44687d30646254a433c7e905a222522bbc80d055a28fc3e982bb05721ebc01085c1111a098414785bf112a1dac2bb833d12ea26d413084d910cd038607d8103089e0382433c049171607ec0ff856b031515de2df88950aee17c42f984af10cd28fe130828f0b7e28fc191876f0b8226ec4474a3f855a2e0c2f8899f0b82163c51f4577804217cc2d987cd0ed617044c884b1111a21fc11b89b5153e0d14033884d15fe01d43d7809f0c8618ec33a826913f2058444385770405219e43385c10b2a22325c1c2ad133e16fc36f4a4192d620bc16887d494532ef43d782c70f35203601082ad0bc2201c2ef8455134228a43e982b7057217043f187b30f2a23f423f8a9f0fba0ed43ec856314b22032514c9a1055a098414785df100e17845148323004229ac53a83b4945316fc15685e108aa1f3c3f4816d059e17043d8888f11fa2a7c43b880d109d27a62f088070bbe261c23b87a30aca1e524a3c0a713d123d623d848d17f921ae5c1841090c7109c2148844901b16cc053880d10bf16c42148c2e90b7147c2e245158a3e14543e3451d8a3e14743de485789ae2ba23a6c4310b661d342088091069a251a3a5c5150e95208e4118886908311e447a482382ea16c42d980a7062209a442688450d021b6c18a480d91d209a23fac7d30fb71eb43f28021150624b23e0c52115491d6e3ad8c068f071364387475b912210d443f469d8852212a33dc88b09ae2ff2307cb0b0ad61f9a2f2c431133913d649a87dc893f16cc01680a3019219ec13443df90e61eb4248889087bb1364217849f12990f6e1a989da87b3183c35a43b185fa23f2010c02107b20f7c2d288630b860f6c1ee8418875f05b413643a9891617921ccc42d0831093e0b08c0e83a302bc47240df882a104c27a839906d501960cb827c80c709643ad405b85be177a010c86300c606941ed83af07620f641ef802110b61b042b58c110a4213443ed885f032e016c43580df0fea05b416882510b560994111867f0c3206b428785f7108200ec42b405b80ca016c1ec83dd07be17d42d5833d049d037e2fc83a88043018c2a480df03a200821d4c2891045074628b852b1082217c3ed83a903a20a24115882287531f6c3fa87831159074654887da80431f6c0b881a50a920f641ef85ab04460084507885e8043019452084d90041037e03183af0ade300c06f854903a107760ba81ae83a3306c0ee81d105121fd20e8cc1b075e0ec41ec83a907be17e441182450b56074416987a30d3a0f641ee81490b86133234ec5f710ad07762fc882283a322b437c868311a9018e3e080630482218c2968a2881bf217c26c869c80c71f0443180630a5a06d451440638fb6018c1d883a90af6135434e406383ba) (ReplayFast.packedGroup 6 0x5ec41b88550a5a2e1c4b888450aee0d4c1fc84eb0aaa2c9265bc311196b2b2c4224c97992e1e9a659ca55092d32761ac840c9903178464085de93bb19d44ee43db8bf621b212ac5b904aa095c1ed86050c4600da5bec25719392cee1a58347106a276c3be4897912e1fa204dc09b16fa2cea4b3c5d5058a0b0c15789670f610a1614289d092cf1fa440d89670dbd32be2b68cae98db31b43d341939026201c0c94cb181a6192c566497788fe134c42940ad815a0d744bb88e90819327604d8c9c92ef02b44bb4b3b81362cea657c55f076932b648088788ab7136441543b98772156a655c47f059e1e6a654c2eb0bc2177c23f8a009557026c5554ca78bc2201c2ef847f0abe214a651cca3126a1f42652c99d0ff9328e17e82ff0fa132865cd85e10bbe11fc2af8ad6993f2a0c3744c9d87f6285a4b6c19700c51c1e0c1896c8ab71c1c2ad4c2f88f630ba64dc0ab11613266287884a992f14543ef4b43968609d264ac35d09d106160c2827499271ae41c44c91912e206a53bc25314ed323623d848d1919323e2868b56991b134c1da4c8b85660abc3cb4c898bf620b2454c353115213a253bca771361321e1758c858bbe320e2f088071903157c0c94c7f855a0b0c63ec9350fbd312e2af8c4a927719d4455893a98f7173c129871498f30ddc2104c7789262fba63ac56d15ad31ce164879698e3173438a4127824e04cc30b4c6f98d62042636c7df18d72a0c3874c6995061c024b5c96b10020b2c3e84b8186a61bc4455840513c519de5c086771001319e2ef889098cb17e443f4c6393421f7a630c5f7105d2d3651f87e6830306044964b25964a2d325f3cbe71185316662c85f298bf201c1da4c5d89ae0ed262dc4b10be931662588066953b1f942b8856117f9005e00b8a9d0b821e2a54ec0171539315e2b18bfe98ab0ba42ef41018f2604043d94c538bba2e7c6174c5193da2afa041c5a50106169a627c48117f9257e4af84e2989b10d45a48a2a943716fc50d4c4b88fe2fba28fc51f0a620dda624c5f91121311e2fd887c988b136448c4c438bfa22522ccc5e1100e177c3d885990fd131062fd878697c715e45f14c3f88ee255261ec56517f919de130867695d72904514882f055e2baa5bac8750576203a3c1c78310f52bae5ba881894b32094157880e802f005c5758a58987712bc1da48e191c2220a618c8b509d530be24683b498370e74601c3630769300645984ea95d7005c5754b9d88661332589c2b90f5d15ce243857286cf0d9c20a848f07690d9e1b383b495eb1234554c58b076915ce2b985dc94b317044454a5186ea163c28c8c12873312a41cc4a278b1e14642d2495b8ace256a505c97f10f928062af8b12901b2b2c3e68653109916c62d8884e8ca7221c18888748b67213c29887ce8b631f3c444831110ed15de4368b8b10f1127e2f0856508fe214a18ac84d04f324d43ec410188fe159457d4045821a031a00bc5b10b6615dc080865315461a0436d897304f2040432985b1014e16cc2bb8aa30d021b6c00b831512e6011200bc5b30aee194c55186810db604042d88973002e09e6294851f14b22e2c52840178202005c4b985b30aee194c55186810db616c4022caa5108a17045c58a26802f04041468261180204042bb8045051a16cc32985b1014e109c50b845512e6171424f85a3178617742f088670b6216cc55186810db62b4440682ff014e109c57683bb1416190400b86150d4619e43488947027602d413c8b8b14b2158c2b983b5121f12bc210449f820215dc14685b30ca62a8c2d886810db625cc24f881f171628e224fc1010aee16cc3298aa30b621a0436d8ad1014e109c50b845512e62bb41dd8a0b0c82005c4a3813b16f6134424f88871716213224fc5b31546185435186810db619e434885b10bba17842b78279171600cc42c87e1093e1ea213cc5b3107e1e7c3ec80b904f202dc17583390fa6089c1178bc4904717f443a4653980a04045ce851f008a163c4048a310bde252c2578c2909ae214a28ac2ff100e177c2f08565032711fc1da4101980a15dc13085b10b66145421185c3051e04043e18aa5014e285c3e2845508c21f3457a85e08203145421185770b6216cc08080a715461a0436d8653140217040c946538202243c28a85c3086e2a9432941938202029c28a84230b6615dc55186810db616c450b8455121e098414785c30b7e12cc56889711046178417b8aa88203243c28a85c3084630142bb88510eb220d4437817511aa1a0433f8aa512e2190430c886d108600d4288812b035e064c13d818f0201243e130828f0a2a170c2118c05008a15dc2d885b309a22e740538a17154a11544878bc308c22ef62e0887a921f243c2578bbc921f178419d85f28ca721e418888448a3b194c61b4515980a15dc2d885b30b8a243c3e18aa30b821a043e486db0a3a2e2c28a490f8b8a3014487899d173a2964188852b14a1243e60285770b66149c487837714a200d45ce80a7154610a4340864117bf2a240624bc38b8222325dec5dd0ac615cc1da4b9d8b8221c25c5c42907b52bbe4c8887e94b317044414a518b822122364c261051d103e20787bd0a161f22207c5110a1a21220aec9550ace123423d840f09ee057426986c890bf0644316485788f621aa3a6c48310d51d2e21887ea8bcb0bfc47e44f19466)))) (q (q (ReplayFast.packedGroup 6 0xd4214833101c602845a583010c7218ec31f81df0d2222ac37886590816112c271838d0b720ee429c829a92bf0d4c2888429198e1e5c0508b4b0c7622ac378895f0819069e66880f7034e0acc15689871989069e66880f7060e27541a981a719aa261c66989350f29334e2888cd299ab144417e869919a72b3c55087aa93ab333c17e82fb0f521f840978b4b04562752666c9870f3d33161568a2115ca178466685de95cb121c57241a7861a04bc5a586390c7618f446286f10d46018c55f81a7067131ce1568cc718e63312664ca570e4223524a2c5151986334c4ad877f0a2a330c1ff878914de14441a9894513d209b44d88bbf199203da142c22b02e22a44142854904b2177c17280f699a71454661895b0a2a330c3bb83810eea1dfc3c4851106a62b3c550878a99a30b94667c5df0bc2201c2af847707692b3e1158171159e272a4f4c2ad058a0b0c4f44ccd8aca332e23b87a29993331c3b84cc58fa2331462a4cc7891600aa662c5790aca178423b8ad695c700d44e389790cfe0cdc5714cc38a2a17e43adc4b30eb5330621f8b49007529860c482f914c132fe31d80c4833b0a6c0ab819c997b00d40d84adb8b5616b42af859a802701040be802f00262b6a65dc2b519730b343fa4cb386a61a4c3788cb3053532de4d98bfd196b121c2ee4cb393ee07942744cb192b62212655c5cf0fa60b94632c5e10bbe11dc4d94a938a1a2a4a31bc44907f6035228ac5e707fe0cc41cb85fb0ff214543e2828b10f914562fd887d0bf60cc42f3878707fe0e5c3fc830d0a2a31943ef822b055a17e443f82e505fa03dc3d38ad306721a7c35188c50c7a2d2c422862f0e2602d431b4ca9826e18aa632c2fb18c914562fd8515195205c443c85f911f621fa654c5fb0fbe17e449a887e8a2b179c19883ff0bf614546324a5b933e24a20e9c0f908fe008452d81d3040129862b5852114c1327e3d48c9f0fc11b9605286e4992f15ac2d64a3f8a4a22124edca3f0f5d145662085150bf6311c64b830d05161f14050812f07021f7c164822b06721a8c31e89da994f29cc1e78a6d043a056a64bcc470a2a0c3414585fb0f8a14543d382fd188e310464b822b190e23ec408887905620964142887b0a2e267465481370252329c01a89711089329e3ae883710aa10dc4228511120a199465388c513ae18aa654c42306721a8c31e8669086e32a401a88448c6f18dc43d4ca78cca199c4628b33194d32a606381b3035602d40cb887b0c6e211428888fb10f1100e20184ea994f2d945904c8989a622125c0c51117013086115890497e708742cd4515872e17ec3fc44b595961dfa22bc2fd19090e5e28a839718c2209a1cbc515104e20943bd8457096a329c1cb845508c61e6c0158ca88427084c27f44b588ae1454413877b104a109c05384b50f7220b45d989c70d020c5c36d880515962fcc22a846300561e6a5f9c81f0a5a209c20689e3069a20a44c9895509a213dc61083c309a606dc0d08bf30b4d12d628a8457104e20943bd8c890f3612d4654c3171009322621380a708c6277431d8643103e2b2c64444b58a2a32a222bc515104e1dec41284270e9e207441084b5194e2ecc1cb845508c6117c22b879b005620142e78253160a19e434088c50d2219044d6829d02aa2e1c13f80b71632083c0698acb178a191c40f8139178218221cbcbb302c2109c053893b0c760e5c3dc852d11621a0456586db103e10341a9834d1052264c27b439782c205d40b6882913261f5447d852105fe13dc2e2879b115e190c1cb881e994f14544164c0b892611fc57444b58a2a20943bd8827084e029c40e882119122ecc4e386790d021a4439686410db62bb460584550972118c25a80c30f3600ac40285cf04a626b414e85eb0a76042c0448cb098171dec5d989c70d021b6c33c88c5104e109c053881d1042102420685b91596207c1aa83531052264c2688c2110562e1c13f819b033225544d283c300d206825d9c2ad0bc224d42ef87d519562802592c6450c55145628a85fb18c91b9601680c88a2b14541ed457785d6329a28acc470bf61e1c41b875d17660ab42bb851505d215bc3d38ad31022195c2e7830704a619e43408615118a1a4439686410d4626b414e8339019a03440678223164a1f1429685a70afa09fc2f58157094625c437285c5108a18242118bc0964b1e1c32b86810c82029c4edc9df196915de3c382ad04c21f7c4ed87a715a60c0414c830d014e248c3e2852d04a22e1c45886790c2a25c446286a30b8a09fc19c82270846211405388b10cfe22cc34086db0c36190405c80b704a21d7441b8855141a2f0401989a502a205a40cc864910f6134443c857706a60fe427580d503de03aa491c22b02da0ce4491826c93b70ab43c3875d106e215407182eb164a204429086570b9e0c1c12986790d02185446286910c821b6c35189ad053a07140e08b87163225c448088450846302c09b89a502a20d543248c7d13b5302e4a78bc1181531f61fc83fb01a52ece2fd8c4718fa23ec3c38b2515a62ecc181830701ee31fe2f0880719652ece63f80a710f205ec13686150d4619fc45986810db60ce411587c50a5a25c42e2884508460d4c2068bb309d52c960718c8710220c1c2e7878718fe029c43c817b04da19fc45986810db619e43488b25196e1f12592c25310f2) (q (ReplayFast.packedGroup 6 0x1534187891f044e161408785ea81d7023401387ff015221cc053884b08520ab400b88610eca049c01a80eb0fa60c1c2e782530cae283433c812f02521a443d6829b053a0bfc3f281c104f2191463e871481d70ba417587e50f5a05b45bb4027811a311c046802718ca049a013c12712b6049c013842d11f1009e04680a91096049c40b82e50fa60bec3f282fd0f5a04bc44285cf055a21843b2883910e610a41a980a1004e089c11780eb08aa103436986dd0d22195445d825f154d009e0508353085204bc09985cf06721a7c35086911156102c2dc8ae3004d03ae442887306a60b943e985cf05fa1eb417d87e5102e0ab42ee85491366129422980cb04b20a7434a86970de6186c07581eb09d504ce01a813283a310b43a64181830207420a8c4150e3a0daa046c6bd011a0cc41a885bf02a20c545f343db825e027c3934351851602360468b49011a179c3e084d1143605441ed408d811a049c47f843506a21ed400b81510e9a1f0a1a8c43511f20d443e1444990f221b418887f8811b1af404685fb10da0d462df815082670ac45c2408d824e10d4552899d0a122ee44af81510e9a02a418681270662304401a84f50fa6173c43787f70eb221444388175136229641298c39026619e433f86910c3222cc4d6829d035e13a429c808d0892055c1a8495f802e16f465244f5806a175466389e912be005c0a8886f0f4a04bc5c287dd05d213d24afc7fb12be1fda608c7f11086005c0a84bb9824e2a942848435133a02a42f3866311f205441c0884319a221c43ee80350fa608ac47548f991f22ee4241841104e20f242f149e993d231ca5fccc8d0bb92fd617288fa97cf179c1cb87f68cd705d4288866b136305d44d84b8584562e144824be3813e27d235ec431023e1af41bb4ba18a9a13aa08bc421022e114a5c3c2cb19712dce2ab854f0d95049e0938c4896c30d3427546cd8796105230ec61d0d9a0f925a4c43117cd2c6e21d890095cf005c1cb498d813e095a4a8c5710b59049e602812692130a2c3e648ff8bf61f12093c5bf024d198e5508a1a824f054409345f9931a1f92277c475189d02a6054878c87530abc16182c50fa61f943d6856f075104ce2e78908824f17e443a40a98152049c09987eb0ee504ce3bb81270bf21e3c620801702a21e1424185c50a1213bc00b81510f0a120c4f48789034a29bc4a841278eee005c0a881270f0902a605481330f1919865fc89d082671e140998c408c271784246847b03f3204c1da41338bf21e3c24188ff0bc1049e21d8c4081cb120c1e389b30bb902a62df8ae6804f09644d6829d038207140e380cf019a034401383390266049c07289070cc218242aa819d02fa07e4339868a804f09644d681c503821a7c35188c5033a197c331860500a602a4020817d06ba009c3094ae782a21e320f6c9f703da13a2342c55109c50d6e3428442833b09642e7819d00c502761ad840c8027027400948a98a1622a2572c5c115cd2b8e2858cb284ab005412a4a778a222e82009c3570025242600b8a7689eb13d443a43b987a20ee2393c0171211095e00b872683a70bfc0e9409b84ae026a2bbc98b0aed04061e68100956f05d45074a1f802e2fd24eac50f16c1271e00b8ab6930f0aec50f4945802e2e1a491c2ff17c51c1e17087068eaf10d4603403b851a00ea38dc0170e351c6600b87188cef0cc433b460f89be183a3a9c56718211c2621a8b4887970f2c1b546b396ca0a02221c12f0142030a087c10f08862c8a324c2cb197506de0db85ac8acb15bc62a41518a2a054418ac52d154909e60948ca8834f094455141518a2a330c4ad81510a2a330c3e38279062a1ed405381a70d0219fc36d88b319821ef42148353081a115421a8aa51692142420f84e309d202d42a484f116e6178c17f8792834f27a432b89c701ee069c278431584f205443e385151986330466887bd01ee260c3c98315133a1f24207838105661ecc12c80a1025e0c1c2e78353002632cc350868706722c64031862f045e089c0cc80b70ead0c5621a851484f305443b941a785d2315457285650bc211dc57d41518a2a330428a8cc312b6261c66181a7128a0c5407b86b30f3e05443ec82ff04f1054628a89e9108e05d44e386790d22173c183825305360a743a9883f014e248c0e08129026e05443248c7d14ed1ace28a8cc3034e27a44a28987108e05d44e386790d220c5407b85cf060e094c14d829d0cfe22cc3a9883f014e175409780cd0d66247c11482310c221c2455081751092103c61c84e90a722c6a18ac9870a2a330c4a285d5198e1e7c09786b3062a0ba43ec46b3930e14546618945034e211c0ba89e9138e19fc30c80a70456248c2f48aa102ea1d4c419883f014e212420786b2930f145466181a713d225140538429062200d44ad898701ee094c506812f0f52122c38f89450a2a330c0d389e912b613c457185091549261e6638ccf0f520ba42788b76834f1454661895b128a145466181a70fe2334407b8307130e0ab41588278930f334407b89d5199a09e466880f7025e1c4c4c349d585fa0bec3cf87d9025e08ac19c869f118a09644e88987954221220d3c5151986069c3fd895f01ee261c64582ad1941261e28a895f01ee0c1c2e787f30fde17544ea8ca30fa21e5c4c3893493ab00d4115817118a224124c3c3530a22) (ReplayFast.packedGroup 6 0x21f2183c30706150cce2448b10860f0ca444887670f5a26542fe887d0952244c44e88cd08f20c1c554430b9322282a184c253142d0aae05a8442811b0ab415882b30b3101be013806f060a206c046889506060ffc19982ab1006259c013806f07fe0c0c0468895060a206c19982ab100609440538881084e04ec1858309034e2dec340867f0c3622cc25d854911262b2c2b78567109e1fa456e88888977206c434876d0bbe177417584550f62285c07680ef0c6e01ac59242ab979a0b9447f80db100e0aac2ef4333804e01bc182881b06160c24198808d112a0c0c66387b1025e0284199880304a20b1455186810cfe186c459851f154a10d4147885b034a14a444785b3111210a44fb8a0d0a9212ea28fc06f004e224a25dccc70f62177462a8455090e11dc3f48a1701de2fbc1fc804300d614d4595433385ca178440385df08ee0aae2a18bee80df0c0c4a3806f055a149a037c2ab128e0c0c037899115a61c74175895080df17e41858309066209844a383330a3e0c0c47c83030be60c0c2f88953034e1a0432080a7018609dc1288a0d002e19e446289cd0dd61b6c30d88c9053212842be84af15962544175862512b6118c56886e3097618dc1e8806f1649256e00b879f0f42257c3d54625814e0944506887b108a00cc3124951900e177c53583b48a3f108c21384290b8a0a3c298851f15aa211219ac56d07690cce1818951066a0cca4a8c42712a123e62f8858b11f10cce19983030bf2029c00b8309061609440d38a0d0cf21a0400a88c90c82030c13b8a990be21d9c43084b10afa163c2c9888b00ce01a44ad4951932221f24a3c08d0bf20c0c1988aeb0bf2069c3408641060602344a88aef128e09dc1288b7b0cf22324185830910ca1da400b8c070be210dc2be858f109a22344afc03312b7184435a837e92a30234448491f860a204248bc56d0926177247fc2e518fd17e618285f891f329f41da88f78ada32d240bc3f908111cc65768b228e4f058c0c88ab28e3b12bc61946e388c603b22fcc303011a264419886e301ee17cc2f884af0962164c2c585f90bf6024405087270be2162c2c987af05c60a8c13a815f15e607622fcc8010e922b5c033856d07da17e22fdc5f10b16163c2be85f3095e17ec145813b0e3a1c9e1728c5e8e3b2b2c4268bc3111a1f345db81970a1e23dc31c46e38fa6023418186978ffe19de2f8858b0be612bc4488bfd05ca201a2fdc87f05ca149e2f985f1100e12bc554408d804e149c44980270a4e02342fe8881066217ec32bc1a5051d17ee18a87ce848f0fb412389508a4f0c1404685d506061f4c2fd808d0a4e0c2c1848207060617f419a85f30be21fe43af857d0b26163c43d84b100ce01a431284230852262442246258eba215430886b5034e1a043208679119209440538017141a030c13b837f8a0a13fc1bf83708bf70ab41638a5b12d517e61478585929614b42d645278606264228ac50d191e05c45fb86f8860f227424488cc811b0234155c3050fa500e64a5803881eb088c1158307010902362fe8303004e03d44408893011a213c14584290f9e0aac3d880a108de2d2c31d88ab081a0d4c28a42ab85c617e415140f58bfa0c0c293845105c217cc2f8811b01ea0aaa228c2a50be6046e228811a8a4f0c0c17185850a4d17e60af86de8b0b267c4c8870e8a4f0b8c2f882a301eb057c07a45158f82222204ec0a5013913d6065808e88db15441ac84ea88b71ec43d389b90f55097e12f81c5135900e601c808484ab09542748bab09c509e61668278875325ac4ed8676872f135438582b5122d0dae26d83b486a315a42ae83b484f30b14400425588b22cb2093c52f0b55039613f8281033606644d240a9819603b2013c129004e02a40728255188d03960948c470252221409380a9004e120c21c80e507de319404888a1055a1524208834d04e21ffc13c830d986209b2183c0390f9502a60948625025221cc0938027061a16fc28a83ef01521eb4245871f0fca0c1c3ff827907522e3430a84330d46133c2638123094a0ce44d9830e860f0bf463240a982520cc414880a9025e04a401385bf0a2a0fbc093830d1956319415682e505f61f4c3f28433060e0d4418783390d3e1cb42f5857d0b4a14bc28c87cb0e26222a1a8c9b30bb62702183c2ad07de04bc2508307098e1a842ed8339061f088c11585ad0a5e1f2a183c64f0966028443088390942131c22a848708ee2d1407680ef17fa034402185350dc509e63ff8885135205ec2fc87ca84ab10e426984ef06c9081e2fe887c83d730bc2f041d1850a1f7a094cacb004d043e21e852681d71fe42fe8800811b0a2c6604027811a311c046812718ca0234312808d024e009c0e88c46804f0ab4054808d004e1ffc00b884b10c21d9409385e7066221cc1cb8429014e03ac08787d3060e173c12986570cf21a0433f86150d221b6c45986a3053a0a6c09487e505fe1eb409780cd141a0ce40198207046504a63e984b30ffe21cc4258861107217540ef81c70602038c65880a7085205ec1a98b8b081a0fe4275855508b5043e04680eb024e009c3ff80170bce0cc41cb8873055a212c4308765107202a417482eb0fca1eb4658812f014e10a400b817b06a62ddc13689af005e00cc340867f0c761cc436d88b31716103412a84e90b6a0fe4236850b09d6))) (q (q (ReplayFast.packedGroup 6 0x17bc2c985f30662038c0a784bb044616b4004832d023a08ea004c88b0b821d9c097806f001226541728387010a0e54183400d866204640718079141603743b384bb025e01bc1ff84af096226cc24b85df07860f3c00685ed0b52252c10b82390f960cb43f280090b72231a006c5c11416175443e8463107221843b384bb014204bc03785f10b26019c034800d0d3e1a8435188c50c9e19d431e80ef06660324003867706fd003603485c11416175443e84631072218419880e3029e12ec050812f00de0ce41118085004a032431c863b118a193c455893b01de103434b800d06ff1f4c12c80e481bb17842ee89b3095e114c2f982a101b90d6e2a08bfc861703bc1df85d8847710841c98376826f264425485ef044226e40898563065a04dc08e8c78822723dc2548b3713220ed423b84530542178203cc079095226e459b8cb708ee29ec1bb81168013170441c88610ece0b944ca87ff066601a412880090cf22314072407986620a544488119066201e4089842910960fbc09b852f0476158c185407f87d6163c28d8c290bea169403f851e82271f4c12c846f10722184050812f00de0cc44c889131372164c445835b065a170420481130da61b7409b88c50c3e212c11480c880f31d9c08c83ff06fe108c214884b13220fbc09b852f132a01fc03c85ad074a13cc5e4437f834a11bc41c88610ece1d94050812f00de264448989b9065626542be888b129601a42e0835b1712102405c86d30dba231446486a50c3e195419c80c901de0e441198007033603941bf8b650d610e4623780a108121b4c46285c100d220e44308391134e16dc02080e486b7222c2e084a900de16e41c3835b06ee02d41dd43918a92154c51f872e870f01bc2dc8421016a0d6a103c879108a0c443e241f9840e05560118ad482330e1c00b8261023201bc013833103f20e443ce87a104a2069c33c867f118a22cc2fc87190f3e06340aa84fb0f4e1eac1148b7a872307e41c3811907220cc42b982610bf211fc2498193076a162c2af8b370be212c4453832d0342085c2d4419385d6064a1cdc45f19390e46316811883f30e1c053811906621eb42b989170c5a11fc0fc82eb0bb60cc41da858b166e17c425888a7065a085c2d485a703420e441cd87d3083e02d450f462d8662036601585dd122e157c1da8a19095e114c2c985f301b20cb22b9c48b0bba331c48b855f0ae60ed40a084a714fa17bc110832c8ae7122c2ee89170abe0ed425388ed0bdd0e1e1c385730ffd17e64b9828e8ae704641c38797122e15cc1988ca105d617e423f85db076a162c59b85f10242229c1968217159618760d085a88bf317742af8ad71432163c2ce85c50b46045e25781168ae70e1c08c8797091617743a489170abe2b5c25385ef0b26167c44e84ca870f0e1c2b987ad15a6046403783ff05161e4c2fc82e50d321e6438986370f5517e614587930bbe178440389351612125c3ca844d050a17bc2c787aa83f3201c0fc45998abe1b022b9c4570231158e089832c88b7260423f82fd100e177c2b183b4870f04644c18c4d0f590556259845b09522cdc0aa87a913ee15242ee8487199505562b98c3f0f4504660aa811910020e1c298458189fe14ec316453190fe005c41d886500de09440d38b7b0cf2231438c88911596063442684fb045222321c3c76b0662081c448413787de12a45ce411982aa046409b838700de17f43fc81a70cf2231438c818d09f7267428b858f17ae141a1c3c331033d081e478828e833f1c245d7852d0b1e28c44a98b69113e067c4ca8809065904de0378331026e081c2fe87f910f6069c33c88c514ae25cc3e24207887e1714298828e826f01bc1c388630bfa21143fc8bbd10f620dc42a875d014e09444a281a7017202dc33c8681118a197436d82290e3228340cc819b026e1cfc1aa8206870f0ddc56a4207881a11ac30e838d09f60e1a08cc207023201bc3ff8945016a12a41ddc43308390cce0d387fe82331eb44dc833109520eec0918333023212a44208aa912250eee1bb8a2b084601bc183c7ff10c220e4425888b002e029c118c1a704a219e450688c5045300cc01780e482ab0eec0aa83070f5e1d6c2c08acb1032069443f8427027618dc426803504b220ec432876900de0ffc4468bc3032e143c38989d1181a23ac3f3868b0d1a02e405b8223046208a453086190c8218ac44389c90dca059c3024581860e2b2c0aa8307077606943ad887f027601bc4268637006a1ebc44681970a1e102c1158b4c881722f419c43bb82aa24241834155860e055462683378bfa1e9a0aac599060e17e40d2806f1596218c1dd87d30b9a17f441b88550eba211412c80350c6e2ef443d8197017e27441188229066e1a1c345868d181a1a4c30c864105362724372815513490eee5658863034a18dc2fe883710aa1d743af8845177a21ec05f822b18c502fe2878197006a01bc0d88ba70cca199c33480b7118a232445586a313a2174c19c85b904b604dc05f840908160eec22c8355134a16044514637933a189628b858f17ae087a2fccc4d060d16ce4e88b6d1591166618385fd051631343e245438a8621f208cc30b09521d9c08c4307912217f443e83070532150e18583310ece1eb425481199226162c110832d113a04641998bd517f90c1e18387d28a3f0f3426544bb884e) (ReplayFast.packedGroup 6 0x177c23f8a6b10a507be00383310ae621b20f6c98109220a2c3e141bb829e001c07185d507be18b20a7c14f0376001c2fe88750e961f320e8c74b10e906ee4bf814e8353154c0c0c17b17d9053e0038331030206a40a741b583c20a6a0d4c007062a06263a5886c83031f2c0c080e30a850606003887306620604148414f8f86240c3e2408d88461712004c17f1761001e0048027011a200c00382c50f620b0c3f482af192102360048007004e053c40d82b5011a22520a7c009004e053c3d8800705921fa416683811129053e0138009000e0ab40a78b9b1302312c2ef414f8012009c00388950596225a08cc2c905861e5a089c8e700cd0026089814f0012001c15681188227001c15680090a4e053c1ff83290bc2201c08984970766113c154815f126a07620bec55f1559053e0048007055a321208cc935144101e65b68ae480df14a44974009801201e40038279075101b661483b4801301bc03c8891000e0024036887f084e1da43e6883b10ca001c1568acb0c6e2134446840f006a0d4c53b8acf0d7e1be438188a5071a27dc57283f90a6e0ee207ac57d15c9021604085ac80f3001c15a87d300de01e400382cd066e17f46354079800e17f44cb406f80de001c626864880db001c03680790846109c65684ba80f3001c03680791122221c56588910a4221fc09d876b000e0024156884d010a0acc05082c90fa617ec3f38995031223ba042c7cd006a1dac00382ad0f5e0e5c4d087e70c6e08ac446850f032e06c433686411182032203cc00700da001c15a87d3000e0b3416585fd18d901b6036806f8eb62242036c2cd05960ad43e98c9f0f822e1a004c28b0c922242003c027000e224c0138007107a21a43b6806f0012200c00b80a7034e09444a286790d0219fc30a80b9118a1b6c45986a30e32063403c888102762dec19c802500da088c0d482091596184411987cf109e14b411481bb111e0584268888913c60d4c5d08acc80f3001c013800910060ffc3e08acb154a14b42d84009804e001c0378009110204ec2fe889505160e043e787e904560ce4351863d0cd22b2c427890d006a24143d8845b1111002601380070cc60a2c3e7802712ae213c01a84290e1220f43b788690eda01bc21a8aa50f8226742848889111e0d4c53b8197159e1afc37c87030fd20e344fb8ae507c215242be85a9044608e45d384ab0835001e0048007001b145c27d858f0c6e06d450c8c2918b900261988085051e02140038acb06ee01e408c806f001200341c080f51092211c3de82850fb103d607a87c911062b6443d40f5825e01bc07a814f014204bc0378ad913ca103c1a987b30dba1b6435288b303da0ce20a7c7c70fc200d428781970456102a07ac87903a21f12006cacb10c6028407183ff0a4223ec4aa856704de003427b86dd12b2187c24b8443095e299a004c08500f2001c5658863023203d40a7800902fa17f45b887cc82fb028441b88550eba21fc43c87c508de0d4c53b86dd0819053e42285fd109903d643d80bf8bfa2232004c0070a420214565837700f2218c08c80bf000e148403c8acb10c60464050812f00de17042fe80090f9a1d4c32180350a1e065c31c840b1192088c52f85d2817f028441b88550eba21fc5de87c508de02fc5a5822b0c761f7c45589e116a502160038acb06ee01e44318119014204bc037828b010a03d400b814f02fa2114419883f1092211c23182511276283405686a10d0e0ce403680e482fb02840be888310f627940dbc8e9034d05f6050812f00de05f4231893b0c76110c0648bc100660284231893b0d0e069c12887190d02285c0cc819b0db60d2c4d28be110b105f600b883710aa08c20a7c0070a5a01e456588630232028407183ff12aa03ac22a84af1276108431d82aa81eb001c565828b010a14b40d2837700f2218c08c80a1025e038c03783ff0e8e1fcc3f887fd0ff21704231800901d61fec4f2850b0da61b7436c88c90d4a187c32a88b30672110c06480ef13ee083405c803303de08ca075c955092e159c4ac83c3036e13da004c4af070e108456880b50011021603c8863023203ac07a85fd010a211207ac0790a61021600b80a1025e01bc23785fd127620dc42a887b04a21a1c1148a0c80f33134003405187e61b1a006c9550ace13dc22a89e080131b542214007823201e4505887d0ece038c1ff80dd000e163c40484d1143222144d98497078629b4513894b10962b643e54007823201e443e84631072218425d80a1025e01bc44585c100120ce434f86a10d46231432788ab0c7a03bc064800700d603942dc8ad08013046403c8a0b111600342f785930afa17cc2e0887d08c620e44308765014204bc0378331044600243e9832d023a108411d841d06de0ddc1c785ad0a9215bc2b387e5110a089c11780510d0e1a2c327865b11760664282405184b21704050827f01ca06640be835d11762f2c3284009823201e4505888b001a00242f785f30662038c3b3814f132a0cac042856f0b3e1f9405e842106ee014407a40858ece046403c8a0b111600342f98995097604bc03785df18aa0b943f2830707e60c3a004c88b001a170408c80e300f2282c06e887d08c620e443084bb014204bc03788070ada0f0c1e7800906721a7c35086a3118a193c33a863d01de0ccc064800700d60b941bf40099416)) (q (ReplayFast.packedGroup 6 0x24ec5be85b507f219e434086150d0e1b6c394840d067217641a683bd0a9e2dcc16584d111461a6c0b0882b033205640df89c715661c6405c831c84eb14b42e28435104e10c4412882f08c20a2c3f6877b014e278c36e8683119e069c174880482bb14840ae8900849f0a441278163063e1fb2127c291061e148428b882910560c4456c87ed0f36093c137c035037731444e441638ef6058c0d2830f030a20a456c879b15e20584607819e830b045c5124163834a1714343863b0cce1ae40c288310d921fb421b881f006a243408b882b0b8a0c3c0dd858902c631820ddc437103e06940dd84d10a0e20a40c6851100c60a140d741bb88460dbc5468a38830b045c41581a50c4a171208bc5c508460c3c18f87ed0ef6065c1558971103e143c01a8431104a10d441381170b72096440281850c76199c48681af0f360584472418591562b443cd816305c620bc13a846102c222a40c241178b8a0c7c3f68971086a209c21881170ef6207c41280350a1e065c1878821103a1a1c31d866713a2243417e81af04161e6c0b08b59181e1f5208bc5c5063e1fb43bd8971103e10d44138431104a0aac0dd84f90b46108c18788ab022e058c23180a115b21034414834d11f609bc16641638f361b8460585e0822f1c9445588270ef6209427c8867105e118461683370bb217dc41881170c6a058a08bc82f076e155c2a88ae90faa20a408b89f105f212620b1c8ab08c20ce401a850f032e1d3c410881d02c6152c29b854f105213fc3ea89f10e060be430f890d0f35058e2878163114615640b38b808673029451d4163832e1aec451870d1446058c3328629119206fc2c384fe866f11842da85cd15a2101c402879b06a60b8c0c2c18510510cce1f4821885fb143c65e42ab863e1fb42e282ab0abe177c2ee82fd086210d45e742ab83760c7c3f685c5105e0ccc2e28435159610c4413881f104a118428784d310520aac3cd82f905c61f5440285cd0e550cce3bd8423061e09d40b08435159610c4413881f104a118401a89c90cce134c5c0882883770c7c3f6830f055a2d0c27c831f0fda0ccc156830f04ea06ec2ef855f117d06ee18f87ed06661f544148197105e154c28a88cb044615f461481bb0b4d0cce156830f03090c7e0d286c8862b005c28686fb11590c3e187881f0a5617141878437103d0c3e49e830f0fda0de435e882504e20c3c3f6828b0f721dec3ab88270122246418a89e308aa11842f0882e862b054c01a85110856208440e855b032e1b4c36e86d91192187c33788b315ca2ad406281b116622b1a187c37904c231141bb8bad01650c1e4fc867f1166186428881750a0227241bd84e885d328a45c18bb314810b3641489930a4213da165c46109ee15243bd88b116fe0b2630a85b514fd0b165738830856714844a442ab8ef60a2c3dc8ad905232b2c40f41d983b20aa2142c80504f30584508819e847711341da423387e616aa118c05907ed08be129817b056e0992114c2e7145e073418f422780fa1e3210dc02703f321dc0edc0070f21076626981db03b2086c15241d187560ecc2bd41a38a222d5a0cfc8290faa05c43dc414f8bfa20b2084c17503650116084804481bb0f5c388858680ff0fb42b485ac80fb001c03f80dd00fa003403f814f0ade14b412085dd173e2bd42d3414f800e053c19889350ade14b43f582e90bba25741e184c31596125c0d08187914e29d20a7c2ff1246127c2ef407d829e301403f406f848214b40c3856b09a213542d68c2b00fa01640d1806e831317343e9414f800e21d403f80070f86053c2fe8261066207e4436414f800e0a2c3fb41378af230f2075c98f116101fe3e5800d01d601fa097c57517f103ae0038873066215bc12085dd18aa228424688f5149a162c2d3852f0342229c2f8407f912201fc3e5400d801a1f2c00380dd980a1f0a006c18901ba053c003819f001a1d2c3ee400d85161d2c1988007026e12cc4b982c9025e214441a88430fee14b43f5800d0856005c128809f10e2168c075886f173205ec285822681d725540758a75089a108418180b507b504de3a5813710d9067e003874b0f4903760c4814f0fca1eb40038873033e07443ff80dd013e094400b812f059220e443085090a4a146c29788851116212c5cc817b0856089e33c8681002628345c788c511921904019837b01ca030c0f6c27717b907460038873033e074406ec76701ba11ec47a89b30b162cdc2d384b112950746259800710e60cc4297876701ba123423d88f51366162c59b85df0be212c417288a7129618720cfc331026e21f20c4c1ed000e07440f685fd000e0cc4113819f0311089e1138b9512ae21b2113c37715aa2eb443641ef886221b20f6c89100ff17f403f41bb8a8215ea03fc87d0376222c2c787670952286459b807f17f906ee43e800710e606ec42584a914f62cdc27741bb89f2001c43e837906ee0e64439414f800e053c0dd81ed0fba1ecc24885dd0412175430741ed800e053c0dd81ed03de0ab416188fd0fed07be003814f037607b419881ef092225541478491041310c44b9886a83df001c0a781bb03da214441a87c30fee005c12881ef02760824113886f173219e43408615118a19043518339045e2b2c00687eb108621c42118bc101c9089e0038955122e25da104c303060a1f4c175802b100e) (ReplayFast.packedGroup 6 0x24a40aa86e906221b3c21b852b07410556001876700aa017c02e891b000e246414489290da22cf4001876715861b3c01a805500be017448d80a7000e24640aa870f084e07d438588fb055a0bd4313892083eb000c3b38ac30d9e015402f805d123605543878461056605840b681f512410ace4e489dd0ccd07d60fa876715860da4159415587321d9c02f805d00aa008c00186d102aa1c1401d86cf09ba1ba45d6891b05120c4449444dd8f821d9a0aac0031232009c0aa86de863b13e418e44d989f22fca015cc5d00550f761ee802a85230a4401544d789f600aa268c4f915b512ee4f9802a893f26ec015440f89f2103a24cca510055086627c8218843f087c0154493957200aa22dc9530055110e404802a8837298c015440b933a00aa1efca9f00550f6e4a6802a86eb0dd401543cf8b2200aa1e3c58900550f1626c802a877f146c01543bd89f214ca1ddc51900550ee62c7802a875313e426e43a389ae00aa1cfc4f90b350dde27c8376872f144c01543958a2e00aa199c3c9079a10420fac1f5078a0f243b38023003a0ccc3aa852b073d0cce02a805f00ba0ccc39d81f50ece001c3a883990ad21d0c3b0831107290dae19185f083eb1d9c0fa83990e860dac1cb87548733000c1d183991232009c3b7436b8a1e14441b541f580be017402a81f50667007c48d41f587521dbc013875107461d0c3b380030046007419987630a2e13444ce876108460a243828749062207d43aa834d07d20e7a199c76707521dbc0138751075a017c27c859b06661d541dc87490776029c39d43bb87461d0c0cb8767060e0ef455d876087731d9c1d4876f004e0a243a84333875a14ac19943a98006055438783a907721d541cc874300461d9c5d7802b032e01543828c050e020eec3b082890e92094405383bd18560584524837e877b094411182450e8a05b452543bb80062b64188826f0dda1d240b0817105de248412289d887731d9c1cbc3e9086e0e5a1d4c00312321d9c02f805d00aa1c140038c0512350e6600181a507320e8e14687668733246403e873a872f1d9c011801d0a560e8a1cac2890e9105560aa87668727157c2ee4391868a08fc149438f88b2205a1c3c2b919350dfe01a8a8a86d71d8c2688760803f008c00f841f08621d9a18fc553116e281446f431d8442166a14fc2d308de24ea015c88b0f1600ac3e4831d053d00ae0d2878b005621ec1b58871063e3304424431f805621ec18f87fd06221f04441436b834a00ac43d8cc10d790d8e217841c86bb0bd45f842c380121b120ebc2df0bc1044e12982bb04c900ae445802b15962122015c31f0ffa238416187c902ea044c40a825300561eac15c82650d0219044a0878a8057222c015882b03ae2234151c2f706c632020ebcc0510e20c7c3fe8113102a094c47082c30f9205d400b885d0576173423082650cf21a0430a88c50c821b6c39485d90aa2152c4eb878b084e029c58c8ab50e61044e16187c9022621241bb831f0ffa23843c5831110e22eb44454113805620ac3b182c305460d744a182dd022608f4445852b03ad0d8e2b68be4822700ac415876305860a8c1ae894305ba044a1aec31f0ec60164126814507e626dc149852b178d0cde2af805a85471eac151831f05862b2c14942a390921e2c098831f0ffa238416187c902ea0c3c16982cf111a15943f1417d88f605f20ebcc170546075c10e806c8587222c015829f851a20aa0c9c97518b103c65178229039a03c40ff413585ee177a05fc253053d00ae445833710e202fc18f87fd0586222c013888f066e21c40c987c902ea00ac3d58135172a21243c5830f885600d45f1402b86ba222c013888f03261f2418787e304560c7c3fe8b95109200ac40a878b02c602fe441815d017d0c3e2f280be83270694187402b832600ac05f4193832602fa161c331063e1ff41568a65058624d43f140fd81b603f218fc88b180a0c7c415835d90e20cde003878a863f0a24445408f918a275c30b8609019e023a092c0b9024a030a18ec02700fa223a187c07d0f150c36167892511a90ba60988be285c7065c31942cd80de20b2165c01718f509e613c8c8e858b173c14e89ad019a033c54b42ab8bee21d2148c5170b1e304a142c1a304f3154c37a424f849e29a4589424f90020b043cb41bf88220d8c1b5419f8872228447b855f076a0f1c0488439090617841f788a1055a15bc2a484c712aa129c20888890fd20d340cf880302f60c320cfc48304e217820cac00700fa21dc449874b0f9d06161158163000e08bc33f88b30c3219e446482b702f6094c00b850d186e13a45b38b1f035a0ef40ca835f0d521a9c357858706e213f20b1c0350cd5045e36d840c80df2b2c03786bd104901be0c28829037e1fb43bd806f0f722b2c40f8035022e209c1278163033e145c0dd882a822f061441481bf0fda01bc3dc877b1596207c2148035061e1c24550882b10ce045c0cb85c30376058413c819f181e20143cd8259014209d65448b92830b01bc3dc8521030906fe130828f00df01bc14840d9806604e4063406f8a5a17143bd828b0fda10c421a8825104e0b14053806f1766069c34086db127a278c5f0845501b21e6a037c52d0b8a10c414587ed086a0b142f3877b104a029c413825108461d3c410881d105e118413a882900de1f545208b7f034e))))) (q (q (q (ReplayFast.packedGroup 6 0x236046819f10c207bc5ca883e83df005c0f48780833f218443487bf0f0201f40b4c28d10410236432816910c2005c2f3808d033e10f43c0883f022e07a61e983d1035700d428781058716041435b419f90c20a343df819f120221620cfc25107ae0f4c18a85b30a920c5c0c2c05b0fa505a643083d507ae005c2418169004e20840eb880b0b9e0c5c2f587350d1e295c08b41698876067c58d874c822f0a343df410f859e236a082c8c907a60f5c27e408d859a02340138594811b0b34013821b001a02344448c43004e2554246847b15fd023616680270f22023407ec027032902361668027001a086c3c8808d109e10ac0ba803516ee1ec46218087804e021a046c027172a224a043c5e513161fa40c287d280db136c002402385861562006c783165203f43e28879004621141bb887d09fe1fe44ea80b5001a0ffc0f7841e804721f45ca800d90fa003407e87c509fe05a43fc400d810e008c4368787000e209c3d3887d09fe1fe40538105042e13fc3fc80fd0f8a065c0438245001a233c33c88c514ae018c181888116ba01b42774023821e21b43c3887d020a0234011410581fa14ac290820680470414011886d0156003414f86fd0f0e21f40438007104e091400b80fd0f8a045c2b58a850b4d045e43680fd12e2081a082c86d0f0e21f407e8b3d0209008e43680ab001a11bc169887d01fa1f140d58b3d10f205d413680230d02138408b41ab81fa1f14286850f10f22b0c42240fd81fa21f20bcc89b0005039e44d80e708a104f612c8c70810f021c087c7f909fe21f2073c4ef0741021e3ef808710fa1e1c0bc80e70f0e003416887c502da28b433f8619021e21b456180a7000e00341688a2d0cfe186434086db0c8205b442a88370eba21144318979006a01141c780c504ee06ac11682250c2204f45b98022821f1f143c3810f108a078601a89c9167905e63c38251001a21e446e867f1166039c3e28c8f02f2124c0d1884482f321e41288787001a237433f88b301ce1f14647886d020b0f7c10340e7876207a2036c5931432165c2c9806c810f021c128887d020a039c3e289d102d32cf40b4410590fa209c146810482d309843c383df108a1af422441058fbe021c0b4887904a2041433f88b3001a1f14647887d072a1e1c1ef820703de17120b4c2510a261f144e88b3c820b21f400682d111be1f1407ec0e703d1021e128800d0fbe0b44343867511be1f14043882701cf0ec43c34087810e2044128800d0fbe0b44343867511b621e413380910f0e027c3d382dd01ce029c43640e789a60d9c1d5847d01f9021e00687df05a20944343867504ce237c3e289c502d205e4462869f0e4a1a4c41b875d0b9a0a6c14e81e503c2021c2ec844701ce1b0c082894f104e144e146887c89ff1e1c27f886d000e0a2441344ff8f062e541bb8bac8763009c28c8880801b21fc43e8517104e00343c3800702ba21b2006c7870a2e209c43f800d0ff20e043ef8879000e21b428982e510fa03dc28b8827004e00343fc878710fe0ec456988810a321f1448f8713026613fa28cc1a500f9145e43e800d05121fe2217c3b90bdd0f6e21783da8a27184c43f400d801a21f2283c3bf0492157c1e385a6865b094c15c8264842f31bc3d341118be217bc2d380830242128410b832c817b02f408e8111068913ee16282a484c70b3c5cb41eb860602d438d400d801a21b40f580070f0d07ae43f800d10da1e1c0f581e9159623ec10341eb90da029c41382ad05be0bd445880f70fbe19e433f88c50d22186414687c50b5e2b2c3e2825110da20dc42a8845040e2d6459e412f857209aa084c2df11f5003643f800d021230bc4aa8879004e209c09784fa83d30a34413412f804e209c0848c2f03ae03dc4b187df056e094c28e83ff03de102a084c109004e209c1ae87df12fa1e9c167849309a621e427d8027104e332418b881305be1f4a084c845004e209c1ae87df12fa1e9c3c383a3004e027c413828d0f8a05b4060803516bd003643f88810f0e042407b800d172a07a4413812f00f907a617a835d03d504be2f287a70572027c56981e9025e21e20f4c845006a094c1318a15084602d4604400d910221fc08480f70f0e1f7c0f48827001a141c249810f030a21e2283c22b108a058c0ae887889ff124c42241e9856e184c19d825302ba21e446d8679119207a427dc28d0f8907a62f8857d15ca116a084c8811316042419182df08a1042641388810f0e01f44c587a7013e15945ca815d0fbe211443c822b018200d4288867f0c32042209cc50f032e00d412880171162283433c867f0272232430c8b0f041a0bf20d7c19704a2005c05389c712de140452580b90cf219fc1b888c90c321ad410681dd00621842059c2890165064e0d781e90361000e001819281e3000c0784229800608a227cc0030b0900e60018038893f000c24f44ef800628ba26ec003129508de00182368943000c4ca43af800625d21d0c003136d08e600182388733000c4da42c58006250a0fac0031185019e001806682ab0af416240c1859e0eba012c0250181017e04f82d31161017625085ea800b000c00240558b260c942fa402388de02ac169801d04d61a0430a86db0e52007e4ff85d8803b16dc2dc89a680070e6400f80030e0a000c02a805f00ba246c00389190da21d9c011801d0512) (q (ReplayFast.packedGroup 6 0xb742bb8875138a1f7412285848557074c2a1828d0f862404437898910860ddc2ad422f840e074c14687c30f0a150c0428877120221bc46a89f9055a027c3d28149045e0c0c18b834516ba203c11187dd156e0b442a4805b10e908be0ba8a5705f21a2c421852b07d627aa0e9c573010a21dc15581d312721f720e9c40b084613c42c48543056e0a343e1816d010a21dc18b82510f0a20d401a81d310de08bc28886790cfe23143488619116626b4482822d03c613041ab84e689e30a343e187850a86203c2b9858710ea0b7c49c857711f61f7427887a5059e04c4187858987be210a2c3c573010a17dc43b458596ba03c411480db095515ce1ca8557840e171213bc0b504ee017420e41a9916a06a217cc2f914ad12660cb825906fe242c13f40858a8615cc2ab828d0f86161419183af101e09342c3857d07720234437833b010a23ec421849907e6325c3ee45878b0a0ebc12685730b560fcc4218c29051a171404282911432105c59b88528b0b0a343e1855708b617c4042857d10860234561886e8933069443a89d30cfe22cc561886f191e12622abc2ad0aae24e43ee80e7056e203a042c2890fee0a343e187850b0a21bc04282ad11f6155e43a8b7505a606ac3d24085851a1f0c3c2857305121fdc01a858510de226c001824d0aae189c2c387dd149e15ac04241d385121fdc14687c30f0a074c47d82e90c05161e1268035085620d431387dd0ad616b426980770272056c04f8b388b0b00d4287819704a207742bacb030cc915ce29683950a5614843e1884306ee21bc14485c30fee156e54489d48ab30c3c3d2455787a217cc1d7814b07ea081c006454f840e24022a1c2890fed14de2e688d2895715c42b08852892714bc24944a789aa1c021bac5cd04f10db61f583bb08660dd424384ab089228dc1b644878296050c243436588720d920dfc1bf0009058e1ba89cf0776129a049c0cf012603b2043c0870a862b2c427408782da0ffc0ae8b951112213c01a85370456021c0b1840b1036108c2bb8b770f6114de418853712fa0b3c3d84087806a08ac04389050f62199c04f8675018114de5ca884f006a05b4418853712fa108c0f782e90f61150e01a88770622222447d8b3d055a189a29bc627081514ce0a5824d068904a614a81290f7114c61af86ab098900ee1e983b4804700ec0114139807604e20d7c03b035d023e01d808e82ab00ec0aa425580760952293c03b16e5149601d88a281cb00ec072407b807601ea28fc03b14ed147601d8acc8a3700ec5e240198076006228bc03b16b1144e01d8b1c862700ec189450380762c821b0c03b06c113fe01d8b0089fb00ec48344e180762c8a1d3c03b074d136e01d860a899f00ec35d44cd80761b2a265c03b0c21132601d862a80a700ec02944c780762a52262c03b0d89130e01d8616898300ec54d44bf8076269225ec03b0c410d5661a887281770c5c21282b9065a02ac23186790d02095c5be88c50d22190436d8063053a2504206818f019a0d5405d44538762112217cc90b06fd0ad605a894484031e94551877083a705b449987dc81f329e45ae8049058903ce16684b3000e1c140c180f901e6001c3828a830ef2009c0e987730b9a0ad42a48791060a096410086870d261c9414e85d9019617f422a85710ac20ed41e984528403096418289d10789074e003898481e7001c382818305f203ca07cc78f03a62602079c007004e1e440af820101f203cc02584db076a12bc22944b38eea001c3ea44ad87de052c00644ab86ea10cc1ce44a987d60e72253c3eb03d210fc1ba83a31835129621c83b489370fd41d7408188ea0204228449787a22cda246c38b091912561c585e28077218424f803b0fe60a244108781000e3014428449387d616b2246c43b0769122e10b85e08913114422481150296121e0338399079e16aa0d7c50d035d03962e080e4833b0c5c0ce44858b82198218fc16d063d0dfe287837e81cf0c8c07340d98856036201cc0570071093e14c824e829b12cc0a644838966126a240c4b3092d11e62598494834312cc0d0400d899a003223bc4cb001911d6264800c88a3131c0064449899e00320a5c14b001905060a0800c8287050c006443f894a003221ec479001910ee23b800c887311d4006442d885a0032219c433001910d6262800c883f130c00643f587ea00321f8c4c100190fbe1f8800c87d70fbc00643e7897e00321ebc4ab00190f56256800c87a7129c00643d1895200321d8c3eb00190eae240800c87431224006438b890e00321b3c3e700190c56242800c828f051c00642c38916003214fc4bd0019085e241800c840f10d400641ef887600320a4c149001907a621c800c83570e8444d84ee822f0f1c4df4105887e0032046c8d515c22b9201dc08d0076003408285fd1041041601d800d0f020f4c1e88017022e1efc082883f085606aa082c861020a25c208bc28d10c100ee3c0803b10c2005c211843b087e214441f800703d2045c410403b8f0221841eb83d3002e07bc552828d0a121efc0cb85030e0619bc384803b120220fc42c817506fd07be3c082611042009c43481698a320a3a046c08d084605a40cfc377023d05a6046842310c21714082c52b10c102360468851020a1efc4308781000e05a2082c86115960f4c1e88017107e143c3c080350209) (ReplayFast.packedGroup 6 0x1fc42e18423043e15d42b483688aeb0d343f8803502f213be2e0850f049a020c2d6857d07c20e3446b86b6843f134c10f87d30646226c2f98003095e093403f8ad6843f134c0cb85c10a1e096410f84f702c215d41bf421f84b217342a485690ad62b5c5e984af0bb217cc391830316f1038607084370fe103862e181a501c20ee410f841714322cdc2fa8ad7067a30a2070c77702ba12440b2843101671fdc56c8797164e06ac44d84ef0006015c02480b301c1129e10384a689ff09140b244a789520de4253840a82bb20040ae84df09fe168c3fb81ef172a13c442b855f18e9168e400815d09fe001c3f6893902ca05c410384a904de102a27fc4ff0b371fc421b84a882bb1fec58685211202057447d89550fee001c3f6833b06820bdc2f98a750b5a0a7c1e1848089ff200421585190f6a00d427f87f7000e1fb449c816502e22bc435c8a8d06de0a442b1c5870dee1b6c5f0879705ee328228cc28d0a321fb227fc3790d7913564b18164897b059417a85e108760e2c1ae8ad689770b6c0b244b386a62b3a123c24702c912a64c487f088e72d9427f4319832e1704141806504b60c6418d84ff00f62e92221c2f502c910461fd83f90a49084e10a821284bf110c1dc85a7073204420a3c2bd0b9e2ed412f80ce828305040a343fd87fa21cc042882487fb23f417b82cc872710ac3c6436595da14921afc4bd06320392159c2f908ea11241ea856284e307a4254400f83d20d92005c35f001e002c064420b87f61a1412a41d988d611ca02ac05505f211da010c58b004105ce216841082a3085c24584f1000a1354138815082cb1dd43f283fd000e059425d87b282cb0ff43ba820b0fa2029c2cd81730fce118421387e515961f6401a83110fc205940b082b3167905963f2877504161f441fe859b02e61f9c56587d906221f842908427014e0594611834d09a61f5c27b8b3d09aa15a409c8bff055a2f4c16987d30f2a036c0ec41658eea1f942cd81730fce0ff410587d109662b2c3ec803504a2029c00b84270fae1b4c36e88c50d06187c458839304d2233c55a80c5055a05943e98503097e039c18c87e884170ff410584b28b2f065c09a417382e612cc1fec7dd180a1f920b9c1730fa2082e14487e482e71f94146820b0f2a0bdc0b987b30fc21dd42cb87d906220ff22cbcacb0fc90ff647e87dc84171dd40b987e10fca166c04f820b0f6627e4340864112820ff2105c28d0fc905ce3f2828d02e62fec3e841738fca165c3ca8ac30f66168c3ba809f0b361f5c3ec89410c7218fc46286190cb22cf4215803504a2005c26f850f032e295c4e48b9305fa082c0b0816502e612fc5ed8b0b1489168e29087e48b371f9410385c50fca166c103828d0f6624041ca852b06ee1f642cd87e10eea1f941448bad0fa20c443ee459b8fca1f5425980270fba1fa40f7811b82361712253c377094d165e17b85e1100e177c23f8c5688f711ec20844bb851a1f521fecacb0fb1041608284ba8117022c1fe4155808200fc12c815487e70a1c3e5403987e600e220cc42d0831165615b817b15ed164633f88b309c5163e1e9843b08ed16262fb87ae825f094c097434f869e13f22c3c50b1579055612f81548b0b077c180456387de019a250c5ef0be6128411085628aef0b0c2f0457383d2156e1f584488a870fac2d2449182e2323c4f6837e872705cc051896e84132d94359827f016e063c30241f9809213ea0edc177156104d600b8a08810f021c0ed8830810f021c2af813483b7076c24881f883b70e4c043c08703b61f3a043c54311262604401871f0fd2021c3c841db8a86076c4bd883083b7150c4aa81db10ee0824449454388fe31da28fc6f10e4a138c49385d8874b14bc1f583a489e3085c2ee44a787a2081c20c4147828e019a03cc4a700f112ae1e9842e80f301e44394321827e0c841a2435782860f5c00642ab8a5e09244f7422b8716177203cc085104a01e43ee828b0f861e141ab886f1596210c01a8c210cce1bc464788750a1a08ac475880f05ca0aac2ef435788160214412802710ee0a2c1ca821f082e10ba067c0cf01a2149207ac65b01ea16a203cc26110e601e42a1882480f321cc03c802710ee0b5c43a85fd045f155c08dc5c30a560e541bb822e80f301e42b7887480f315ac255811b101e0d5c3e1825910de21cc0428825004e0c1443b84f107a610bc2f789d10afa01e2278c873010a17f44124357851621ca170c43308a1046e08d882504c2150c439411b8236009c43b411b82360b8443985f309422d8c1ab886f09b31484477435790e60b843c28289104a0a2c3e1811b0bde15f43ac8835085e24d457288750e06147c2fe88430553081c4c4411b82360b8438b82a8847308e42d442f98286052c033411b98d2046a155c5490ade2a4c3ee422f87a210620e9c197006a0dfc17e8a2302de089411684be810b021443b8543051a1e143e1825103a6065c11786790cfe231430c896d14ae203c18c82ab0fba091416d8acb108600d4287837f03ba058443785210ad6134c2d384d903f90aae41a85171596210a117c2ab086e0aac2e1822f03a60a343e18543010a210c17c816102da05d43ee886f048a134c4a4856b115e169c1e0839f00b2068217cc22f03a6150c128828d0f861e14042887706fe0be43368303062e190440789410f4a))) (q (q (ReplayFast.packedGroup 6 0x10420aec15d00c507360e6816483cb07ec0b241e3846e2d6a0d6c2bf0b9a09640cb89d10d0e1a2c34987250c320a6c2ec81e503c606b211ac0790fed014e0298234823f10b408f42458af20bd41228ca712c50b6e17d816484530e040b2421788ea0204250406184521e44013877b00c224543bb8217055a0b7c3bc878d051a1dcc18b8207081633244aa878884df0fac1dd8486842f1784030c78d04de12342af821705861dc41148791004e1dec2ef805b12720bc43bc81650eee2efc16d82e30ee613e4296824900c21342171c16d025e19e4462831714ad0b6e1ca811684df12342af82170f0a0b0c3b882290f22009c3bd841f0f1a0a342ef805b08161dcc15682f10ef21ddc18b8a570d0e19d464d42298452155c3c64229843e17742b6855f0b3a0ed41e985ee843f125c2464219891a1772106c2530b2908265298164822315ac0b24021843614a4145856712aa23ec088802106010296052851d15da027427041f980321ffa0f7c24505b60d120f0c707125906ee1e38bfc836b171c2a985d8836310ec1c58bfc81b70b6c0a4843d01b607e407f415d832e127a07cc0070f11000621888750f1e001c41785c310761da414c84230512006432980a701f2048c5db86390c7619d44b7816d02ca04ac3d7800109ea08a207cc43110ea1e3c003882f0b860a2400c80a70ca6108c07c816d12de19fc30c81e081f300643c7865310ea001c417829902ca0b6c09587af02ba115407c415d8f5e059412880a7002e00d4003882f10761da40ae80010cf21a0446286410db62ad419c8c270a0500060538007034e00044b7415d814e2aac05b8b548257029c4a084630c7622ac4ee840d02c20d3430784f6818f01f43b9407384b20c5c4d640198fde1d1c0598803004e1fb42cd812b0ff601cc205828d08461ed43bb8035018e081c56c8797003202e40ae81b515e205c459381b0836b0d4c2df85110d0e1ae403189d7151a2f6c171415d8166200c01387ed00e60a343da80c70b3604ac3fd87770816081c56c87970fa60b74650820c803302cc40180270fda01cc14687b5018e166c09587fb0eee102c1038ad90f2e108c3f7874702ba1f4c00c82dd0d0e06c6650847282bb00d43178a8f0d0e1a2c052809715e219640b383d91519031e039840b08621fda039c59b06f201cc35e87f680e706d429687b502561fec063817100e5031e2cd812b0ff61ddc0da852d04de1ed2039c1b50a5a1ed409587fb02ee01cc3bb80a10b3610a40da852d0f6a00d41bc83770b862f7c0ae8777036a14b43da859b02561fec28584a70c7501ce0598803004e1fb40b2824502561fec0ae859b036a14b43da8777006a142c2de87ef0e8e1e5c593814919420d1440085c30606065c0f7821f118a23241b480e1018e174c10486670172160c0d88073099105762cd81b50a5a1ed43bb803502561fec28580b3100616f41bc80270fda1fbc3a385c30d7a1fdc10c8ad903761e5c593816702ee3284400846102ba0da446288c907c6031c44c8583097d08663bb81b50a5a1ed409587fb0b3602cc40180270fda17dc0b88563100106d63bb85570166200c01387ed02561fec2cd850b0b7a0de43f787470d7a0a343fb87b515b200d43cb81bb02e20594593824519422004230815d06d223241f08a43113104ae0598803004e1fb414687770f6a24042a780b31006009c3f685210b361fbc21887f7167a08640c987d3025600640da866d0c8224343cb82dd11f608362fb8800836b143c01a89c903a605844a481648257148426980b31006065c2cd850f006a2404211854f0b7e1fbc3a3868b0d1a186432c865b0c82272417e889902560584111820d0afa15fc4a485ab185205941f08ad7045a0e34220834e8327065c28780350b7e173c12c831712da1264343868b02c21a4c30c894905fa05940c981b484330d3459e89010b361ed401a84230a9e02cc40180270fda14841bc84d309e608641e084ef034103662e7831712da23cc2f540198166200c01387ed00320a343da40198632166c3e980b310061fbc3a380190c760364578817102ca1594239c80108c2038206cc7470fde02cc401859b0632006431c88c90ff603642878b3c81b32cf403281970bd2238a00cc035085216fc06c80c50256029404b801904fa11cc14143198fa6166c21480b31006009c3f682070b8a0a3428487b5006a0c643cb80a1018a18ec25389010ff5129e37888ab0166200c01387ed0b3610a43f7874706a62ccc55f8be902e2082c25e88008633166c0598803004e1fb414687b5040e129c40089010ff6087c063c59b006a10a405988030fde1d1c07083690c76031c20580710631129e16181d681c31444214835311561bc459980e086d300d4288842906a62d1c1c686b911561bc4599820a843f00d4288842906a61fbc3a3845508d611bc3cb814908920f841c686b911561bc4599820b162e09520f7c0350a2210a41a987ef0e8e1adc0ae838d08aa11bc1f08797029211220aec51108520d4c36986ef06720386105840681671ddc28c815d094e1ed405985fd0fd902ce07084a906f2102c480815d0ff6129c3bb849102ca1af4059415d81c21ddc3f5815d0f6903863bb80e10fda001c03e87f702ba17f40f740e1851a1ed410380e10ff62cf414687b50eee081c0ae84310fee118407087fb1586) (ReplayFast.packedGroup 6 0xbdc51985e30a92046a0c3c24d028a29741a24179851a05ac3e6877305120064053825104d2099c51989a282d70a3409a80030bee1f3a09ac2a9026905a6053846f05a606dc2064135840e067c205411b880616ea08cc55306a6029c0bd8119171616e46188bd8823305ec2a98c010db103e617b8c150b32177a05ec16d017903ce0b885cf0a1a065c4b6831704b21a1c34584851666196c4fd801081cf152456040bd82620b3c18740b385760afc058801880ff0d4c212816a8043084406e4003800601bc1178021180a02f203ec2f30769008601080f7190e3014079800301ce03e40378acb00fe142c01080f707c601f414580790966031a03ec0b3023205ec32b807d17221e12073c00300de2b2c03f802101ee0f8c11785e717ea23ec05982ad05d624740ca813b000e05b42ac4021980a08bc001806f060a09640798021051602c403c82b1000e031c22b80e6804303cc001806f053202cc157802102d21e12079c39504be10bc2af856d1875008600180b3051e000c0378acb00fe08bc296802105ce0f6417e85dd05ea0f0c24081870341008601080f902f6142c5c840e797a2231a05ec999000e208a03fc77f000e210a015c0610f1d000e001824d02f1000e00180bd051a0b5a001cacb0005008e230801e800700ac1dc8377034a162c44d80bd05121dfc0598197175a000c01180850a42039c33c88c5026a02d4487807f0769039e05381a712de0ab40b0816d086100ae2f883af064e0e6407980bd11b217c41d78327073203cc073802a81e714ac11940e786d60a2405985f1064e0e6418187d3017a295c34386750676039c29088fb0b4e2134088816d0225039e2f883270732069401140bd84da005c073818d048e14840798b3d0a1e02f42b48c290b5a15f42c983ed07820ebc03384f70be6058408a8345055a094444c8ae104c902f608d858b076a0de40c680e7048e102459e8377067602f4487411b831a039c12385210b4e157461d85ee81e7039c0c682470a420a3407983b908360fec2ae8a1915f503ce146877301ce0634123852106f20ddc0d58303075e0cec47d87cd023603cc59b82750b5a0fb4106427581e62cdc08d83030ee615a4106cafb175a243c15a808481e714842f685a70aba03ca0d5c28d01ce0634123852114e217cc079c4b1095e03cc57d418d851a039c19e839909fe06340fa87c7146609d20c6c3b918b5039e602808506a60a3426f837900460cf41cc84ff068212c407385f50fa60ee4207818d014e08320b5c0ab02d5008e01184b500461dcc14480b3048e3014042851106a606341dc839508360fec1b58a190a920ed43e984ed05e622d44e9418d86f21dcc0d583070f1e02ac151877080470a240598247180a0214053818d06220a442858023101a10140bd82b285230ee41ca841b07f60dac50c8afb0fa6125c179855f184a1f320c6cc05010a029c16b89f9035e19e414883b909ae23140c6840b0e32105c59f42d795961ef20d7c0a70a02006c0ba81ae8047029c128831108520d4c3a087bb0236026c4588af70d02164451986db0a9615441c7802283571dcc537877f060e161c05586f90ee21a0c0d581130fa50ace2c388b512dd091e123826d851202ca123c28d0f8e09b4123888708b6101451982751596211a13ac2d704a21e24524837e848f0a343e38247180a021400b826d14e210241da83fb032e09d429583e913de30a42d6857d0b26152417683c9056628cc168839d08c22eec1b786fd0a0909d614687c704da29c43c48247180a021420483b507f6065c1288ba9002e211c1bb8035085209d2123c24702f10fee1dc83951851091e1368a71051a1e242e18409076a091c61483fb0771102625785f287f71f1c1288a3305a2237c33f861906fe10dc423426d84da0a343e3426d84da00ae1dc839518522864015426d834a0c8c3e9825906062744343867505120cec05982d7119e221c1ec8a33056e09b216bcc051751046e16982bb0f2606ac07b40f38ad230a42d6859307da019a04cc3fb01321022058c289180a01e408d80f30161046e144811a81f303e4437411b8236301403c411b80de0b5c00382db0f1e17f408d42d7882200120bec2d702fa1782122c35315bd046e103811b048903e607c8828848b091410dcc0504350916144806e83c7060c002416583c605920efc24502c900860ef802083df07bc0b241e183c2059206dc0db02c908e611c816485af0b5c0b2443189b205921aec35d02c903c6078816487230e440b241d183be0742208c96102c9101649c8164826f04dc0b243e38aca05921ecc93502c90f1e54181648703267c0b2434f950e059219cc99b02c90c66499816486032d740b242438486059211bc23702c90bfe539816485fb25740b24049809205920e7c1cf02c9072e0e5816483ab07540b242fb83be15ea17ac2ff02c908fe11f8164809f077c027415b82b605920ffc1ff02c9012e025816483fb07f40b2420384060592179c56102c90bb62b8816485cf15bc0b2418383060592120c24102c90b8e179816483f70b9c0b241d385da05920b7c46111561bc42028c2280cb00c458a4045832e00d41bf81d305fa288c0b78065045a089430480450985025e04b8a1c82ff2d042ec416b88de103436e8683025e1b5c39486d302d605fc00b85cd04a624c438a854b0aa2)) (q (ReplayFast.packedGroup 6 0x9c500806d043102ee00080bb0a1226cc08b8249025616b442583b117fa141c2858c88822f00044d980bb0a121f2c0948b3d110a144442583eb022e16b45fe8341092904a6284803b0002143464c888507d622ba05dc0bb027204a4042414185f210d42c6413985860bdc60f41298176157c278800110e604a409c87cb0256212c214806082730004644855f0cfa07e4278800110e602ac01d809702ea0cdc3e9812f0cf219fc45982cb080213a2094c0bb0abe04a40c2411787d60eec08b41358cf21a44039412b8492124a094c0bb0abe19f40fc82b904a613c4000887301561d9441c85350bba0d7422a84d3110a05ec1358af90cf21a0433f884b0db622cc1f58c95089613a404c83590a4a0db40e28159055606443e540bb800226cc5fe800107162554442849505e207e416f87d304a613540bd8be5010a0ab41db8765107200ec04b8061013e09ac33c867f0d2222cc05d84f110e6325418b8146817715342724055855a0bdc05d88b08077125c095856d0076087c0948055093617ca095c497043104a6095822b025104ae2b681298252125c1da83d30876085a094c49702520f4c19a8129053e1772094c129083e17bc2cf85dc825317cc1668129000e0182094c497000204a46298872825304a402c8497000215b417383b50b1e0504095887309160a84503412b90e6122c0f481510b0904a624b848d094211da08dc027105902be0578084818f0a2409487b9018e025a084c0010f9503e622d809681ef02ac13140f1874e19c206ac5770109030e1718084817f0ff404240bd862a021205dc09f010902ce37888ab08c205bc2038177041502960f4826f0ab502760a48084812f0004449408f8fa605d4196408789760a92042c0010f59011601a8097008901c600082d30f5901be37888ab1666025c12a402d887e11da00cc07107c9000e216843916d500060018001043601ba00ac31719910006602811b05120064042801500021dc401687a9062206bc1ef879e805b000c00a80010f62021c09a81090b1100060438003026a0a2400c811b010a00b40538427014a016c059896f0d021b6c59d809d011e02ec0008ac48177109c05382d10bee2cf45618139109d027614481350006021c052828d017602f404e85f70aa6222205ec289003200b404380a500b60a3440640bb85ba13fc1e3832101e20594162818b048502ce16e816102da090c27f82c501e20d12052c549013a00040528567158902962a4809d005a0a2400c828d101a021c16e8c82800302141448019005a029c043813502360c44052816d12de19fc30c837f081603e400040a582360a2400c802d010e0f8c0478652813b021409a802d084e0a2400c80a702360944230809d05a228b41648a16813b04d404380030bee225a016c135000600b2047c4ff010e0b74001852102f1021e00181350fa60274043802d8f220a8c01640878fa6027409a82890032046c042801504a2005c0538427011e069c33c8681118a1a4432086db139a275c58c8ab515da2cec26484cb0c8a144c04383170c5e0a7405b80d2810f04d421380a7034e1a0436d8aed002e19e44628b190c2a1ca43488003010e22542308b7f003e31f40ec80bf0a722caa047c7d3013a000c059808f010e2252047c28900321f4c15b84ff0166000c09a811b010a0054128808f013a061c14680a5101a148456181110b5a21340d08b3d0782064a052c35d182a077c1da409d800604d414480190236021400a82510f62173c18b809d049e0adc202409d8ee2109c053873d002e080412b86790d0202dc05c88c50d22190436d89d7053a2ad457680d30c8a1322047c017055a023c3b887b10e7a1e7410080a7084e0c5c33c868104ae231434886410db602dc05c89d700c62ad4576851b098e117c04e408f855a005c17b82e313a619e446289cd011e274c33c8691118a16bc30a87290d021b6c3208017014e109c58c8ab51676132c05d8895098201cc0e380a481772bb42308527003d0056144801904a204d400182890032021400a808f0262109c5df811b01760b4c2fb8a0d006a213c56183df035e222205dc085000604d41448019002a023c0718a47084e046c146880d1586213405e812a811f1e44016c5f70f1d00561448019177e021409a84630236000c00a87910e721df4128840502da03043408acb0db61dfc4f184250f1227fc2b380bb00b603da00ac28900322efc042816b011e05ac09a8131010a109c14480e300322efc231811b051a0a641f182df0bc2016c51982cf01820f344ee82e916fa1a04240863b002a00b430d86db0882030c0768b3b000a042c06a81530c0d023e09a8131084e118c08d82890032005c14687d304a20ae45828309142619e43408015005a00c430d8b45011e101451981c5031e0562047c34b011d05ae09a8131010a109c1448019177e118c08d800309be148418c856711f602f40b682cf0182016c1a089dd05d219e434087d30b4e18ec00a802d00620fdc30d86db018608145a28b3b06c2131c559411b851a04d40018acb023614840b587cd0ace23ec2ee83410b5a169c1e18231034105e608885a701e22cf4269831d03dd046e08d8c050109046e1448019051a1f1c3b9813515961ef42158251002e029c0b587cd02f21a0433f86830db622cc4f189e717d211543c985b509aa) (ReplayFast.packedGroup 6 0x2741258b06825f152422a844d089e097c0e882270672171c097422d800210e40048872840b15741e6801d040a06b411d8226840b00742ae83cd00760fac03e85230b5608f417c82a3026a127202cc3eb003a0164291833d0b55016600e82970036000402c87cb0a1a221202cc303067e08141038205003a0a5c00d83cd00760164179829f07690166000845500b10816000801d052e0fac00d8549007616f43e58135032a20e40c981a9110a065c4658a91191e160c11686ef0df22314337827f04fa076c12d84be80fb003c21c83cd040a01f20d6c26108aa00ec00081ad046a10e405e83f30002224400085c706a2221442581a905aa0a120d6c01b0a92115401d8001055206b40888291050e224441c876506a2064c42587cb04be0b5405082ab0d0e18ec33380448523006c0008c99043b00041f941ad8552006c2a48455007600044488193110a212c4fb83530dee1b6c20680a104be06a424883f280370e8c1e6800117fa06b403c8291043a0e5c01d82a908aa00041df8509089a097c44882a100360d241b781930f96221442584210142038401a80b5197d0aa6000869d03250a86000889110721d940c987cb110a212c0708353006a324a148c01d079a00ec1f583bb0b560a4427f421d967a0a1c0d68079003a115401d8001043a16ac1f08891051f000414742058076081210ec03b09fe0f34102c54105f506b62a082a8803b0f3429f84a50a7e0f340008bfd00f20abc15082870b3e14fc2ce83cd08aa00ec000844d04be20e43b281930f96028400e8487001a04d4211884b006a06b40888113110a03841a9863b0d720e2459a80c4803b0a8414380010f96097c227844d055e167c2a48455003a108c0068343067e0be4100821d0b8e0a9c097c7d3058204ba00ec25f00f20a840c980a1050e00043e5844f089a0abc2cf85a10a7e152422a82b104620814110821d003a0d0c15387d3058225b41558686803b20e409a834510960ab40e982ab003a1a1c33385168563064c050800104020be409a81970b82212c1bb8035045e108410380b50fa609645c942af80760652150c53f079a0a82155c8ab0e4a007a154c3cd09490a8e12f83b485430ed421c80790002064c003882c853f113404b4299842e084403342978a5e0fac4884291874606b659e82fa80b322443e981ad0f95015e02c8057048614ca147c8390eca221442587cb06d2064a145c00110e60d4c1aa82e702f61524618896e845305ec05589e5059e2592073c22901ce19f2144c45508c6093c2f14233877608ca13dc42d02ee10720ebc43b03ae046a07fc04901fd09de024810284eb0eec2a1427182ea26ac276426d817a104a135c33316d5041e2148035020e277a08ec11d083909a62be8096824f13740934267840208aa0a6c20100cd038e071814c81f7038c241404d81c60132042c0fb010903fe07f808484cb0bd404242638742021212fc43d010904fe09f8084809301240424145828a021212ac2dd0109093e17b808484970bbc042404b80960212123c48f0109035e06b80848487179c19742318bce0e7a04bc5ef012d08be2f98096845717c404b42278bea025a10fc3d5012d086e194809684330cac04b4217864e025a108c325012d08362578096841712c404b42078646025a100c593012d07ee2c5809683bf0ee404b4045885201120ecc27b04ed055615e815481b316f406c41c9857614da0e2c2d1063d0616231818482c7058c1b64149800205220a3c5d1028d06de1a38530835f0c440d741b585a62632028c24b00a106ae05887da8353000454e40c78516031a0d3c00110950686238830a833f00043b2403d866200f20cac0011121064e000878c8323000441c415f82be07920c6cbed09ca13ac4258509069a09c20c5c17b05a227f446881b4830f15242a98c66830b028409880ee805300a404b418183f60212014c1cd005102ee0008872801f003c0f484d301760ed20bcc0170b9a094c57e417787a2025a0b7c001110902fe04f80a7017d030604f80c082db0eb41d9847882d722c40fc4165812e12ac54e415996a2212a0a8c057012e0fd411c85ad077a0ee20a7c14f1121040e0818084829307e416c88910bc2016c52a89b2828f153429e413980c61c841c34135886610fc006412f8bb226f44b641138002212c288888481e311fc04240db88fa021205dc3ab138501c614d829d03920344078406d857604d4089406182f606a44fe403d84c20004416811b012e089c0d28296801300041ff800906aa19e4000803b1122233c3e9825111622f64163807101b620b2004c001109600243c6402f88d615442ec40098d2223141a98441002e000401d88910eca20e408c8007014e10a4416825102d202140a480db060210f417187d306060aec2e688cf16320a7438c829b013619fc06580d302ae03fc3238609007a0024017860c80770004036843b12aa00ec26a89150176018444281f910e605ec09787d3056e2c1433f88b30272212c2c38bea827301b421d811787d6045a097c06d0876075c01d4129800216b42d483bd079d045e21f82e0817700ec036848b05be25f404284f10a9210ec48a84d500022554030888503f21f4c0bd809f025e19fc45980bb109607a45b0847a8177027c0bd812f0cfe22cc0c0849e8077000401d811b012d01b601d80970176)))) (q (q (ReplayFast.packedGroup 6 0x1864459806516ce33240468597042a043406e4029800e004e1278080801704240b780070036004c0058001004707e4167817b11221e34027855300c211a4098809f0d0219fc30a861b0db622cc39480ef004613ac2ec804100860ffc014400b8016000404ac1f910960184448400b86f2002a027c1f913fa2242005c1f902f60004124819f032622442a982d113fa19e4340867f0c2a190436d88b30e5213ac01183ff0016025405180b70b9a176423281990c01002e027800b016f00cc3e9400b802e04f44c3844508ca12e4075800b016e1ab4318404f80661f4c2e684b70bb100ce103825504360d1411781150459008e1aa8873084e008a009c0070662006c0b7804f017207e4167817b002e00040d3819103260e4c2858013017e04c4128810f05d22bdc075867900660dec46288c903da039205cc16f0036001c02781f902f6093c0fc80010c26069c14580b906aa21cc1448968817307e41aa896e809f07e40c980b90c26015433c88c50202013c1b181eb045d02e61288193033e0644000817b002e0d54439896f084e19e434088c50db60e6c5768101009e025c117857d0606081c14c827f05021f4c034819b0172051c27e41018422099a040c5df0102178207ec14d045503c60bd8463045216e407840c7857a11a41ba4007800e0b32033cbe106a61b7436c86551166161c27181f303e20612028c115045d001e0638006809f08341058caf00a2019a003c007021100f613285df02021782003c193009e006c0b782cd007a001c09d81f9017603f430982e50fa60c14389813307ba069a07ec2db02f903c621288a8810303c4657404f803600040a7401b8076006c0ca402f814211bc214835302fd006e00d8177045d006e00d816f01fa05dc18182070532013c3e9800104b2173441c828703f2005c15d8081013e06d402f82010cf2185443988c50d221ca4237827f053624c40178c1902ae083c2a58070810301a4136884b013610b405e808081370aec00b82590b9a1d9441c887306aa10a41a98b05128a26bc04d86790d02185405c86870d221b6c394827f05360e3c017820f0a3503d604e8255068901e614381f8809f006c49580fc8053172c2e481b6803b0eac229401b809e006c0008891003a064c0b7876510721f2c07e8331040200a42e08c8f032e143437786f9118a19bc14181db16ca1cdc2ff402981fa00a40f4827c805303f416a816f0aa6212c0ef81a3047a062403c401d800222443e5801b009e03f40b781b303f2074c01487d304b208040a88549022213fc2e08197003a0a0c1f580f50d15054610080fd00521f4c2e682c104b2074c3e5816f022217040cb850d003a0a0c0f4851f0d0d044607e84ff03be05940938151053204441134201816a09ea00ec377003901e637987290bb211542168078836700040acc261052501e60bb827b16de11d200dc04f01fa05bc00087cb112221cc03c81b30aa605643e982d9040e14cc00d41b3809e00043e5889110e601e423780fd02de074c01487d304b205642a484ff03660fac2d685a9077615f41008ae505f21c0c1a2868f146906ce07e84ff051e05441f0829902520be41a241598b9a0b04439846f0bb21ca40bb86f3046e0564439402983a6081c01482f9043d01e63e580fd02de07e43c6831104da212a027c0fd013a09d403c80bd049a092c05781030d9a07a422483ef06ce013a03cc27501fa0274138807900021f2c3c6826d02de22442a981711096044c01a8353092210a412284e703661bdc111865d071a077c1f08177046909c613a80fd02de07e412880010f96224443982d10aa609b4138427d83be08ea138c16f1096044c1a9827084eb03f4061809d049a02c40bb826d09fe0d1414c83f502a2003c23b426d82ee08da0c0c207030109360008292846f10cc11b423381621e3207ec2cd0466031e0d2803d03f2031c07e878c84330fac1268492803705dc00d8219045d096e0b78113157a069a119c00105290866110821900cd086e10d8266824f08cc093424d801e114211dc3eb077609d40078488846f12b411d421f845e0d1410f823683330664559423d840e08aa11dc299045d08d623b800f0b51035e12680d682230d141f885a8803f02bc08880bd082a07a400f4181849600a40c0823700ce05141a240d789f6035c033422d828a019a102c22b03f60ea20c0c2190302035c152412f809a07fa093c29901f10446057826c80b302bc05e8415003f0f2c081401d82ee106200dc177012d003e1e6800106b6000400e811b001e006c0d68885045a07e200ec03b0002224421c887304be11342a48455012e08bc00e830303f20b4c0558c9b04ae1a0430a80b50db61ca420e8423003d006e000800f007622442a4845502220d44226843904be21cc00d81f9003a06b404b401b85aa02ac0e487d31162185439485d90b8e081c117400f80760004448854908aa0fac00d81f900b20d44291800f089a113c1aa81c90fa610cc09a84ad06ae0be41628399147a16aa02cc03b0002224400d81f907d6152422a8059089e10e40e8835503921f4c25d8433026a0d5c17c833f0526307409340598002221401d8891003607e41e6854908aa06a45fe817b05a214fc45c82970f9614340b1401b8076000444883cd003a006c03e8059052e08143e58885032e04bc0d4849d0a2a) (q (ReplayFast.packedGroup 6 0x29411d801d087206ea00dc0170026008c000802510e600a416a801b0212001c2e3816f04f211541f581e908a210fc0df4029813a02f42b940258026008c00380170b8e05bc005802505aa11bc0b1827904390096009802300160274143810902c605bc0b8801307d6005c2a988cb141e15f411185a9001e10cc2244023800e0086000811a8037004c01d8297025601f40e8853f180605ca00bc2af0027001c2fb80010326067c0c88007004e0b34005816f032a0bc424f8013084e020409880110a1a019c0b7849f0a1a098417880810142001c2de8001032e03cc3e981490606061c0738a910d0e18ec112827f0192049403d4011804e0874166400b8002001c01382cd03f2002c00d80170022008c2e3816f04a2062c010845510e60294089816f0aa60c32011c16f191e1be434180c10f19005e003801b0b8e05bc2a985d5001607e40bd819f0322009c1668251004221cc0118193009e19e4340867f0bee062c32086731166115422e8471014a069c272809f04a20b3c0bd80170e2a13ac1c28383024a27d4062812d01d2022c26181f703861312011c16f03f2002c00d80070b8e094401088730212154c2ea817b002e009c16680230326013c04a809f0cf21a0433f81e9052e04ac464872d0c8222cc2be853f001e07440c68c030ae60dbc1d281230a0a076401240218aa602ac49888d117b1006e000801a802b001c00a816e803707e40ca8007004e0b3400d801305be1f4c12985cf0076002c167819f03220c5c0c9809f00aa04c412b86790d021a44165861b00e6055414e81c701de0344233808b0989006e0ca81f900160b3c0b7817b033e064401d849f0036143407b86810cfe186c36d88b315262cc45b385550326109c0c28ad10052079c2dc885e803705bc01d81f90016001c24f80f108c602ac167817b032209444b786790d022314320861b0326109c0928185015a0ba401f835e8017000405f800a8027184c439400b83f2001c01382cd00020424124800b032a004c04e801b10e602f42b981a700421f4c07a82c507ea10b42244021800e0c5c168825102de05ec4e2818b00c201b45408679088e07044628691033a18bc32f808902162cba00dc01303f2002c0ca80010212001c01382cd013a09240b781910316115422c846b00361f4c07a82c503260fd408c84490866212a00dc16f02f609444e28679118a001c18b862f00da2a040e380890216034c32584cc8027002c0ca80118bee001a005c007004e004c166400780fe01ac003800b006602c4051801b02de02e401b801110e6008407c8007001600cc05881d309fe05bc00d80a300d601fc05c8037002221cc0108345008210441024041816224b4139804107021f4a020c0b1125a0d3c0a98091032e04c4234876510720104572857d044e0454071820900860ed2020c5cd05821c0c37e86550cde1c9407681a103b617642a580ce804304c423480b109fe1d940e985d50606081c10b829904221f4c03482c10b9a010401081df008e06a41068096808f0824041823900ee080c0ad808d01bd008612c89d10d0e1a2c349865b05360a74572853b019a0082020c06901621d9441c8091125a054c1e282590b9a0b040cb89d10d0e1a2c32787250c3206840ed8046802300dc03f806b000e00cc00580b1017213fc3b2883903a6028c00d816f15b2212c0208011068a010c0d4805101c601d40f18202808708341174011832e170456c84270606081c3e985cd04b2274424285b300221a1c34583f906e2059c378865b0d6211b42c084ce806f001c019800b016213fc0e9803710e6010c01980af000e002c0e980990126036c0d44037801600cc00384ff03a6028c00d80370087010c1a2403787fe060427f81d30baa0a6419f8049006e021c0498085089e06a201bc299009213fc05881d304e6057c4964011832e274424286870d1600dc599865b0021026601980070016074c0c084ff05320844024815b0a8e07fa049c299067e09da043c29904220cfc024815b02da040a03fc007043a00ca035c00b046600ca01bc353016500ce0fc819302de006c003800b014600cc01c809f05a604c42348191033e05ac33c86810c2a186c39480ed019600dc3e98207010d00de04f8131126e0b4c23480ed04a2005c2e68093039203440d0854b099e136c311813d0c6201fc2138a13015a01ac01b4033806600e600080be8067002c00380c3032605bc05180010212026427f80330fa60aec2e6825101860c0c14c833f00d2012401c81a70136031c06d824717fa06a40fd81b90405031e02480ff0206032c048829d127e05aa05fc1a5052502e6005800702de044c28680408147028c0ca40b78f9a1e3c0d783de8147002c202800681330e44021c13f028a03f2020c1df09fe049a005c49f0016001c00d816f0002064c44885530082323c37786f90cde010c06387d3040e2abc1154043918a14340b8819f032217040cb8a0f00ca09740ed822300661f4c3938609008502361d980fa8087096418980e4801705bc003800b008219f42a48915195e113413488ca8083001c10e800a8053118c050809906c9002e003801b02de07e4005850d00520104000889108d20712020c0011122154c1688c3704a61f4c12a80330436035a014c00b03f205bc0148001059e14340bd87650f1a030433c867f118a) (ReplayFast.packedGroup 5 0x760058007004e0b34002801d034a00040ac8010803b0074000800b000e22440eb8136803b001c01382cd003a0a3402d87cc803b001c01382cd00b62242002c16f0fa60014157846f0582007c0fc80ab011e07240c886790a96154400e401f8fa60abc160846f000a001c2e7816f001602c4119801f0bb200bc391884b118a001c0018027059a25b41b6401f8016001c01382cd03a61f4c157800502de15242a5855100ae007c34a868902b9007e00580b104660b0441c8007004e0b340e9801d08de02843268b450dde096418b84ff0b9e01cc14e81bd01a207f409784db02c20ec4373825b0b52128c0b1857d01b1007612c8007062e16fc2e7800b118a1a444eb8063031e01c2008c1f90162074c448835d03621782002c16f003a11bc00881f90156233c0e486790a9615443488179000900460088006803b001c01382cd00760072002c2530572001c2e7800b062e04e4039820f000900763e6828d1121006e06180d4802f00f43e6401587d616a42d6857d15ca0eea001c00700060082002c15700e1000e00b8029002e006c001800b000e064c00e87d3002a07e405881d309fe00141f5805708720eac00785a9025e15145fe4015800e0c5c1608015036a02d41ed401d802e002c00e81f9016213fc002800f03c1007600580030326001c2df819f002e05bc00d8331034a09840ba805f052619e433f8105118a232430c850d14ae065c4e58213063607740188052802f001c00181a50016008c0fc80b103a6007427f801f00ae10b40198439075606b45fe812f0282073c1a28243002e047200fc00b004607e405881d3003a13fc00181a5000e009421c83ab035a2ff40ea83a3003e04ba012c003034a00ca011c2610072000a00dc00b0002006a00fc3f5077a16b200ec00b03a6027400f401b9122110c245400583a600a427f8573000a0be40a58183039607940fe82ed0099000e0848001000e000c08d40178016001c09083e70486088411c400380160904000800303d204ac10c843f0351000e00d83bf085a005c001867a80370ddc08f401787560ec42444013800222440038027059a1014005c01b0016004c0118001003a21cc143810902de005c01282d5034e001c2e3803308aa0a12019c42d04d62dac22983b102860be41cc8128804b002c000801d10e6006c0098023013a092c02c401d82de002c00b81930046006c0d382a9003a0d4c0cf81910aa60a1c0848171022600d42738245120a288c37c86f700ca089430f865d151a0dcc31986b11746041a00ec19f0322154c28589f70dde1be414388c50c3e19bc02281088037004c0118001004a21cc0f4801b04de))) (q (q (ReplayFast.packedGroup 4 0x4a41eb82428013001400587f50f1a1f2c0038027059a001404e800b050e07e4053800d02de0aec46786790cfe1a444598073037a00440d48009002f0fac09a4011800e009c166800b018608fc14381f902de04ac0fe81ff109600240b0804b0b0e19ea006c02b0016001c01382cd002200140b7800d051a005c188801b016e2132006c00b000e009c16680050186035444840058002002c002800f0352045c002800b003a007c3c681a9001e02843b28839034a11bc2ea816f051e0aa4089884b05420f841be80e1005a18ec3db4005800a007400f878d001a001c01382cd001612ec0b784ff00320fac00a85a90b5a1bf428483bb0de213940b081fd039a075411840198f1a028400f801d08de05bc154811310960d4c501840c801b028400385bf08de171c01382cd001605bc2a484ff0032212c1f580150b521c0c37f857d0caa1ccc2198021004607bc006830300b9008e27f84bb05f20cfc0a081cd14aa0bfc5fe4021800e009c166800b0976112409182f9067e073415385d7015100660038027059a002c27f816f0aa215243b28839034a0de4214803506d203841f0863b0d7216b44ef8a8d077a00645a78372803f00740008007004e0b343e580790f1a1f2c00385c702de009c166805f0c2a1ca4498854902560aa4425835302d1) (ReplayFast.packedGroup 2 0x463e98009000e009c166800b02de13fc00883eb002a16b438183bb0d1e25b2008c007004e0b34002809d0016030c27f83450012069400682a900320f842d485ad00220ef4131825f037500663c6884b006a05bc1a98113034a1d9441c828f071a11ac35f86b90c3e01ba008c007004e0b3400584ff08ee)) (q (ReplayFast.packedGroup 1 0x140058009034a00340d58292801b001c01382cd000a027400580110352005c00580110352003c004800d000e009c1668005013a0aa401683e10031) (ReplayFast.packedGroup 0 0x3ea004c00385f70002000c05d40018002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h58 h60 h64 h66 h73 h76 h92 h107 h113 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1127,Z2119,Z3317⟩,⟨⟨(R u71 Z369 71),Z4152,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u27 Z1364 27) u28 28),Z2366,Z3569⟩,⟨Z703,Z1547,(R Z2618 u49 49),Z3789⟩,⟨Z892,Z1831,Z2819,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4068,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3351⟩,⟨Z453,Z1476,Z2382,Z3615⟩,⟨(R u71 Z751 71),Z1582,(R u120 Z2684 120),Z3868⟩,⟨(R Z964 u91 91),Z1868,(R u120 Z2889 120),Z3969⟩⟩,⟨⟨⟨Z264,Z4104,Z264,Z264⟩,(R u120 Z1221 120),Z2276,Z3437⟩,⟨(R Z567 u28 28),Z1510,Z2470,Z3661⟩,⟨Z788,(R u92 Z1643 92),(R u113 (R u101 Z2732 101) 113),Z3899⟩,⟨Z1025,(R u101 Z1932 101),(R u57 (R u27 Z3014 27) 57),Z3989⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4126 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1288,Z2341,Z3501⟩,⟨(R (R Z651 u69 69) u73 73),Z1531,Z2553,Z3746⟩,⟨Z864,Z1735,(R u120 Z2783 120),Z3928⟩,⟨Z1077,Z2011,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1135 7),(R Z2140 u58 58),Z3322⟩,⟨⟨(R u1 Z398 1),Z4157,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1433 92),Z2370,Z3575⟩,⟨(R u7 Z713 7),(R u27 Z1558 27),Z2647,Z3817⟩,⟨Z908,Z1842,(R u120 Z2833 120),(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z153,Z4073,Z153,Z153⟩,Z1187,Z2238,Z3382⟩,⟨Z458,(R (R Z1498 u89 89) u125 125),(R u107 Z2414 107),Z3632⟩,⟨Z764,Z1594,Z2688,Z3876⟩,⟨Z976,(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128),Z3974⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,(R u120 Z1226 120),(R u37 Z2294 37),Z3446⟩,⟨(R Z572 u28 28),Z1514,(R Z2484 u128 128),Z3668⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),Z2753,Z3904⟩,⟨(R Z1046 u5 5),(R u101 Z1937 101),(R u57 Z3110 57),Z3994⟩⟩,⟨⟨⟨Z334,Z4130,Z334,Z334⟩,(R (R Z1312 u28 28) u58 58),Z2345,Z3510⟩,⟨Z667,Z1535,(R (R Z2565 u49 49) u58 58),Z3756⟩,⟨Z869,(R (R Z1760 u66 66) u97 97),(R u120 Z2791 120),Z3935⟩,⟨Z1087,(R u120 Z2049 120),(R u64 Z3220 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1145 7),(R (R Z2164 u105 105) u122 122),Z3328⟩,⟨⟨Z440,(R Z4165 u60 60),Z440,Z440⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2374,Z3589⟩,⟨(R u71 Z736 71),Z1563,Z2663,Z3824⟩,⟨Z921,Z1850,(R u120 Z2839 120),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z158,Z4078,Z158,Z158⟩,Z1199,(R u107 Z2252 107),Z3388⟩,⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z1502,(R u107 Z2427 107),Z3644⟩,⟨Z771,Z1606,Z2693,Z3882⟩,⟨(R Z995 u28 28),(R u101 Z1896 101),(R u57 Z2921 57),Z3979⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4114,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2317 101),Z3454⟩,⟨Z609,Z1518,(R u121 (R u113 Z2516 113) 121),Z3703⟩,⟨(R Z810 u76 76),Z1724,Z2770,Z3910⟩,⟨Z1054,(R u37 (R u7 Z1962 7) 37),(R u57 Z3123 57),Z3999⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4135,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1326 92),Z2349,Z3524⟩,⟨Z680,Z1539,(R u113 Z2570 113),Z3776⟩,⟨Z877,(R Z1787 u43 43),(R u120 Z2795 120),(R Z3939 u76 76)⟩,⟨Z1094,Z2055,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4063,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1165 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3335⟩,⟨Z447,Z1447,Z2378,Z3603⟩,⟨(R u71 Z745 71),(R u27 Z1571 27),(R u120 Z2679 120),Z3841⟩,⟨(R u27 Z932 27),Z1858,Z2850,Z3964⟩⟩,⟨⟨⟨Z186,(R Z4097 u60 60),Z186,Z186⟩,(R u120 Z1212 120),Z2260,Z3432⟩,⟨(R u27 Z499 27),Z1506,(R u64 Z2451 64),Z3653⟩,⟨Z776,(R Z1627 u28 28),(R u37 Z2710 37),(R Z3895 u76 76)⟩,⟨(R u92 Z1011 92),(R u37 Z1908 37),(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4120,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2335,Z3477⟩,⟨Z629,Z1527,(R u121 (R u113 Z2529 113) 121),Z3712⟩,⟨(R Z833 u49 49),Z1729,(R Z2776 u56 56),Z3921⟩,⟨(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R Z3183 u58 58),Z4005⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4147,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u27 Z1360 27),Z2359,Z3563⟩,⟨Z696,Z1543,Z2594,Z3783⟩,⟨Z881,Z1818,Z2799,(R Z3944 u76 76)⟩,⟨Z1102,(R u57 Z2070 57),(R u64 Z3268 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1128,Z2122,Z3318⟩,⟨⟨(R u71 Z370 71),Z4153,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u27 Z1365 27) u28 28),Z2367,Z3570⟩,⟨Z704,Z1553,Z2619,Z3792⟩,⟨Z895,Z1832,Z2824,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4069,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2223,Z3352⟩,⟨Z454,(R (R Z1495 u89 89) u125 125),(R Z2404 u43 43),Z3616⟩,⟨Z758,Z1583,(R u120 Z2685 120),Z3873⟩,⟨(R Z969 u91 91),Z1869,(R u120 Z2897 120),Z3970⟩⟩,⟨⟨⟨Z267,Z4105,Z267,Z267⟩,Z1222,(R u37 Z2278 37),Z3439⟩,⟨(R Z569 u28 28),Z1511,Z2472,Z3663⟩,⟨Z794,(R u92 Z1644 92),(R u101 Z2736 101),Z3900⟩,⟨Z1027,(R u101 Z1933 101),(R u92 Z3098 92),Z3990⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4127 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1309 u28 28),Z2342,Z3505⟩,⟨Z652,Z1532,(R (R Z2562 u49 49) u58 58),Z3752⟩,⟨Z865,Z1749,Z2784,Z3930⟩,⟨Z1080,Z2029,(R (R Z3208 u125 125) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1137 7),(R Z2141 u58 58),Z3324⟩,⟨⟨(R u1 Z402 1),(R Z4159 u60 60),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 Z1435 92),Z2371,Z3577⟩,⟨(R u7 Z716 7),(R u27 Z1559 27),Z2650,Z3818⟩,⟨(R Z914 u66 66),Z1843,(R u120 Z2834 120),(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z154,Z4074,Z154,Z154⟩,Z1193,Z2241,Z3384⟩,⟨Z459,(R (R Z1499 u89 89) u125 125),(R u107 Z2415 107),Z3635⟩,⟨Z765,Z1595,(R u120 Z2690 120),Z3877⟩,⟨(R Z991 u28 28),(R u101 Z1891 101),(R (R u120 Z2910 120) u128 128),Z3975⟩⟩,⟨⟨⟨Z293,(R Z4111 u60 60),Z293,Z293⟩,(R u120 Z1227 120),Z2299,Z3449⟩,⟨Z599,Z1515,(R Z2485 u128 128),Z3670⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),Z2758,Z3907⟩,⟨Z1050,(R u101 Z1938 101),(R u57 Z3111 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4131,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1313 u58 58),Z2346,Z3512⟩,⟨Z673,Z1536,(R (R Z2566 u49 49) u58 58),Z3762⟩,⟨Z873,(R (R Z1761 u66 66) u97 97),(R u120 Z2792 120),Z3936⟩,⟨Z1088,(R u120 Z2051 120),Z3237,Z4018⟩⟩⟩,⟨⟨⟨⟨Z61,Z4059,Z61,Z61⟩,(R u7 Z1146 7),(R (R Z2166 u105 105) u122 122),Z3332⟩,⟨⟨Z441,(R Z4166 u60 60),Z441,Z441⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2375,Z3591⟩,⟨(R u71 Z739 71),(R u27 Z1564 27),(R u120 Z2674 120),Z3830⟩,⟨(R u27 Z922 27),Z1852,(R u120 Z2841 120),Z3960⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R Z1205 u56 56),(R u107 Z2254 107),Z3390⟩,⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z1503,Z2435,Z3645⟩,⟨Z772,(R u64 Z1610 64),Z2697,Z3883⟩,⟨(R Z996 u28 28),(R u101 Z1901 101),(R u57 Z2922 57),Z3980⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3456⟩,⟨(R Z621 u5 5),Z1519,(R u121 (R u113 Z2519 113) 121),Z3707⟩,⟨Z811,Z1726,Z2771,Z3915⟩,⟨Z1056,(R u37 (R u7 Z1971 7) 37),(R u57 Z3124 57),Z4001⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4137 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1328 92),Z2353,Z3531⟩,⟨Z683,Z1540,(R u113 Z2573 113),Z3778⟩,⟨Z878,(R Z1791 u43 43),Z2796,(R Z3940 u76 76)⟩,⟨Z1095,(R u120 Z2056 120),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4064,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),(R u107 (R Z2218 u105 105) 107),Z3337⟩,⟨Z450,Z1469,Z2379,Z3612⟩,⟨(R u71 Z746 71),(R u27 Z1572 27),(R u120 Z2680 120),Z3854⟩,⟨(R u27 Z935 27),Z1861,Z2858,Z3965⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4099,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u120 Z1215 120),Z2261,Z3433⟩,⟨(R Z515 u43 43),Z1507,Z2457,Z3656⟩,⟨Z777,(R u92 Z1633 92),(R u37 Z2716 37),(R Z3896 u76 76)⟩,⟨Z1019,(R u37 Z1910 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3985⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4121,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2336,Z3479⟩,⟨Z635,Z1528,(R u121 (R u113 Z2532 113) 121),Z3713⟩,⟨(R u65 Z843 65),Z1730,(R Z2777 u56 56),Z3922⟩,⟨(R Z1074 u69 69),(R u101 (R u71 Z1997 71) 101),Z3204,Z4007⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4148,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u27 Z1361 27),Z2361,Z3564⟩,⟨Z699,Z1544,Z2604,Z3784⟩,⟨Z882,Z1822,Z2804,(R Z3945 u76 76)⟩,⟨Z1123,(R u57 Z2074 57),(R u64 Z3274 64),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4050,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1129,Z2126,Z3319⟩,⟨⟨Z386,(R Z4155 u60 60),Z386,Z386⟩,(R (R u27 Z1366 27) u28 28),Z2368,Z3572⟩,⟨(R u7 Z707 7),(R u27 Z1554 27),(R Z2620 u49 49),Z3801⟩,⟨Z899,Z1834,(R Z2829 u56 56),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,Z1183,Z2234,Z3372⟩,⟨Z455,(R (R Z1496 u89 89) u125 125),(R u107 Z2409 107),Z3619⟩,⟨Z759,Z1588,(R u120 Z2686 120),Z3874⟩,⟨Z970,Z1870,(R (R u120 Z2906 120) u128 128),Z3971⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4107,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u120 Z1223 120),(R u37 Z2281 37),Z3443⟩,⟨(R Z570 u28 28),Z1512,Z2476,Z3665⟩,⟨Z798,(R Z1656 u128 128),(R u101 Z2742 101),Z3902⟩,⟨Z1028,(R u101 Z1934 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3992⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4128,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1310 u28 28) u58 58),Z2343,Z3508⟩,⟨Z654,Z1533,(R (R Z2563 u49 49) u58 58),Z3753⟩,⟨Z866,Z1752,Z2788,(R Z3933 u60 60)⟩,⟨Z1083,(R Z2035 u56 56),(R (R Z3209 u122 122) u125 125),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4055,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1139 7),(R Z2143 u58 58),Z3325⟩,⟨⟨(R u1 Z405 1),Z4160,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u92 Z1438 92),Z2372,Z3578⟩,⟨(R u7 Z722 7),(R u27 Z1560 27),Z2651,Z3820⟩,⟨Z917,Z1844,(R u120 Z2836 120),(R (R Z3957 u60 60) u76 76)⟩⟩,⟨⟨⟨Z155,(R Z4076 u60 60),Z155,Z155⟩,Z1194,(R u107 Z2250 107),Z3385⟩,⟨Z460,Z1500,Z2418,Z3637⟩,⟨Z769,(R Z1600 u91 91),(R u120 Z2691 120),Z3880⟩,⟨(R Z992 u28 28),(R u101 Z1892 101),(R (R u120 Z2911 120) u128 128),(R Z3977 u60 60)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4112,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u120 Z1228 120),(R u101 Z2304 101),Z3451⟩,⟨Z602,Z1516,(R Z2486 u128 128),Z3689⟩,⟨(R Z806 u76 76),Z1712,Z2760,Z3908⟩,⟨Z1051,(R u101 Z1939 101),(R u57 Z3112 57),Z3997⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4133,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1314 u28 28) u58 58),Z2347,Z3514⟩,⟨Z675,Z1537,(R Z2567 u58 58),Z3763⟩,⟨Z875,(R (R Z1763 u66 66) u97 97),(R u120 Z2793 120),Z3937⟩,⟨Z1089,(R u120 Z2053 120),Z3257,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4060,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R (R Z2168 u105 105) u122 122),Z3333⟩,⟨⟨Z443,Z4167,Z443,Z443⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),Z2376,Z3593⟩,⟨(R u71 Z740 71),(R u27 Z1565 27),Z2675,Z3833⟩,⟨Z924,Z1854,Z2843,Z3961⟩⟩,⟨⟨⟨Z161,Z4085,Z161,Z161⟩,(R Z1206 u56 56),(R u107 Z2255 107),Z3401⟩,⟨Z493,Z1504,(R u64 Z2438 64),Z3651⟩,⟨Z774,(R u64 Z1616 64),Z2700,Z3886⟩,⟨(R u92 Z1001 92),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2924 57),Z3981⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4118,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1244 57),Z2329,Z3458⟩,⟨(R Z625 u5 5),Z1520,(R u121 (R u113 Z2523 113) 121),Z3708⟩,⟨(R u1 Z817 1),Z1727,Z2772,Z3916⟩,⟨Z1058,(R u37 (R u7 Z1973 7) 37),Z3158,Z4002⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4138,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1339 u89 89) u122 122),Z2356,Z3545⟩,⟨Z685,Z1541,Z2583,Z3780⟩,⟨Z879,(R u107 Z1799 107),Z2797,(R Z3941 u76 76)⟩,⟨Z1098,(R u120 Z2057 120),(R (R Z3262 u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4065,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3338⟩,⟨Z451,Z1470,Z2380,Z3613⟩,⟨(R u71 Z748 71),Z1577,Z2681,Z3861⟩,⟨Z940,Z1865,(R u120 Z2886 120),Z3966⟩⟩,⟨⟨⟨Z247,Z4101,Z247,Z247⟩,(R u120 Z1217 120),Z2263,Z3434⟩,⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z1508,Z2462,Z3658⟩,⟨Z782,(R u92 Z1637 92),(R Z2722 u49 49),Z3897⟩,⟨Z1023,(R u37 Z1911 37),(R u57 Z3010 57),Z3987⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4122,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2339,Z3483⟩,⟨(R (R Z646 u69 69) u73 73),Z1529,(R u113 (R Z2537 u97 97) 113),Z3715⟩,⟨(R u113 (R u65 Z847 65) 113),Z1732,(R u120 Z2780 120),Z3925⟩,⟨(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4150 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R u27 Z1362 27) u28 28),Z2362,Z3566⟩,⟨Z701,Z1545,(R Z2615 u49 49),Z3786⟩,⟨Z883,Z1825,Z2806,(R Z3946 u76 76)⟩,⟨Z1124,(R Z2086 u43 43),(R u64 Z3280 64),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4051,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1132 7),(R Z2138 u58 58),Z3321⟩,⟨⟨(R u1 Z392 1),Z4156,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1431 92),Z2369,Z3574⟩,⟨(R u7 Z710 7),Z1557,(R Z2645 u123 123),Z3816⟩,⟨Z903,Z1840,(R Z2830 u56 56),(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z152,Z4072,Z152,Z152⟩,Z1184,Z2236,Z3375⟩,⟨Z456,(R Z1497 u125 125),Z2411,Z3620⟩,⟨Z761,Z1589,Z2687,Z3875⟩,⟨Z971,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2907 120) u128 128),Z3973⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4108,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u120 Z1224 120),(R u37 Z2285 37),Z3445⟩,⟨(R Z571 u28 28),Z1513,(R Z2482 u128 128),Z3666⟩,⟨Z799,(R u37 (R u1 Z1666 1) 37),(R u113 (R u101 Z2745 101) 113),Z3903⟩,⟨Z1032,(R u101 Z1936 101),(R u57 Z3106 57),Z3993⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4129,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1311 u28 28) u58 58),Z2344,Z3509⟩,⟨Z659,Z1534,(R Z2564 u49 49),Z3754⟩,⟨Z868,Z1755,(R u120 Z2790 120),(R Z3934 u60 60)⟩,⟨Z1086,Z2048,Z3211,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1141 7),Z2154,Z3327⟩,⟨⟨Z410,Z4161,Z410,Z410⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2373,Z3579⟩,⟨(R u7 Z723 7),Z1562,Z2657,Z3823⟩,⟨(R u27 Z919 27),Z1849,(R u120 Z2837 120),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z156,Z4077,Z156,Z156⟩,Z1196,(R u107 Z2251 107),Z3386⟩,⟨Z485,Z1501,(R u107 Z2420 107),Z3642⟩,⟨Z770,(R Z1605 u91 91),(R u120 Z2692 120),Z3881⟩,⟨(R Z994 u28 28),(R u101 Z1895 101),(R u57 Z2919 57),Z3978⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4113,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1229,(R u101 Z2311 101),Z3452⟩,⟨Z605,Z1517,(R Z2487 u128 128),Z3701⟩,⟨(R Z807 u76 76),Z1723,Z2762,Z3909⟩,⟨Z1053,(R u101 Z1940 101),(R u57 Z3118 57),Z3998⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4134,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1325 92),Z2348,Z3515⟩,⟨Z678,Z1538,(R u113 Z2568 113),Z3775⟩,⟨Z876,Z1765,(R u120 Z2794 120),Z3938⟩,⟨Z1092,(R u120 Z2054 120),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4062 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),(R u107 Z2201 107),Z3334⟩,⟨Z444,(R u92 (R Z1446 u76 76) 92),Z2377,Z3595⟩,⟨(R u71 Z742 71),(R u27 Z1566 27),(R u120 Z2678 120),Z3835⟩,⟨(R u27 Z926 27),Z1855,Z2847,Z3962⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,Z1210,(R u107 Z2257 107),Z3424⟩,⟨(R u27 Z496 27),Z1505,(R u64 Z2447 64),Z3652⟩,⟨Z775,(R u64 Z1626 64),(R u37 Z2703 37),Z3888⟩,⟨(R u92 Z1007 92),Z1905,(R u57 Z2925 57),Z3983⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4119,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2330,Z3469⟩,⟨Z628,Z1524,(R u121 (R u113 Z2525 113) 121),Z3710⟩,⟨(R u1 Z823 1),Z1728,Z2773,Z3920⟩,⟨Z1064,(R u37 (R u7 Z1974 7) 37),(R u64 Z3173 64),Z4003⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4139,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u27 Z1358 27),Z2358,Z3550⟩,⟨Z690,Z1542,(R Z2593 u122 122),Z3782⟩,⟨Z880,(R Z1814 u97 97),Z2798,(R Z3942 u76 76)⟩,⟨Z1101,Z2059,(R u64 Z3267 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3339⟩,⟨Z452,Z1472,Z2381,Z3614⟩,⟨(R u71 Z749 71),Z1581,Z2682,Z3866⟩,⟨Z950,Z1867,(R u120 Z2888 120),Z3968⟩⟩,⟨⟨⟨Z261,Z4103,Z261,Z261⟩,Z1219,Z2266,Z3436⟩,⟨Z547,Z1509,Z2463,Z3660⟩,⟨Z787,(R u92 Z1638 92),(R u101 Z2729 101),Z3898⟩,⟨Z1024,(R u37 Z1915 37),(R u57 (R u27 Z3012 27) 57),Z3988⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4123,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1253 57),Z2340,Z3500⟩,⟨(R (R Z647 u69 69) u73 73),Z1530,Z2541,Z3733⟩,⟨(R u113 (R u65 Z856 65) 113),Z1734,(R u120 Z2781 120),Z3926⟩,⟨Z1076,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4151,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R u27 Z1363 27) u28 28),Z2365,Z3568⟩,⟨Z702,Z1546,(R Z2616 u49 49),Z3787⟩,⟨Z884,Z1828,Z2817,(R Z3948 u76 76)⟩,⟨Z1126,Z2117,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R Z4031 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
