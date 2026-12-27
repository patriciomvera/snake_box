import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695688749) (lf 1117015867454554312) (lf 14093884496544902529118)) (node (node (lf 10109185075051814354963) (lf 17047347326) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 7010609527555859234970) (lf 8302034753247350751392) (lf 3309867)) (node (lf 10805813393) (lf 55530236715013) (lf 136904835899561) (lf 3539301)) (node (lf 1035923583082487970) (lf 14832738445) (lf 9372026984762365821102) (lf 13422362648))) (node (node (node (lf 11074183301) (lf 16644522042) (lf 11074183301) (lf 11074183301)) (lf 16174686381) (lf 53332555817045) (lf 2072817)) (node (node (lf 117108525670533) (lf 16644866148) (lf 117108525670533) (lf 117108525670533)) (lf 12685107381) (lf 13134568226422340206660) (lf 3326271)) (node (lf 29139809902627) (lf 12027628456416746422278) (lf 15906726059) (lf 3457393)) (node (lf 32438613270563) (lf 53331750363153) (lf 811091) (lf 13087506460))) (node (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (lf 1466531) (lf 139103053766869) (lf 3514795)) (node (lf 50031738724379) (lf 1564735) (lf 108203214755541699262988326) (lf 3195211)) (node (lf 99517145063587) (lf 128107668906183) (lf 68727060930605) (lf 3506557)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 8523849851) (lf 13087604776))) (node (node (node (lf 1695889) (lf 139651399532616) (lf 1695889) (lf 1695889)) (lf 12752142502) (lf 12913153249393756454942) (lf 3162395)) (node (lf 8117414157133615939724) (lf 1548449) (lf 62129454227529) (lf 3211615)) (node (lf 8412490009117514285188) (lf 1794255) (lf 139104127393965) (lf 1695751)) (node (lf 4228243499) (lf 1728711) (lf 16846119099) (lf 13892943916)))) (node (node (node (node (lf 13020446852) (lf 16644472884) (lf 13020446852) (lf 13020446852)) (lf 62125695672337) (lf 104576584825608357357961242) (lf 14093884494345342271550)) (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 9224218816401005428890) (lf 6778806307) (lf 3178801)) (node (lf 1335331) (lf 97926681079912863791333380) (lf 132506789159081) (lf 3457383)) (node (lf 3288670247) (lf 647239) (lf 13577312605488510992432) (lf 15033171992))) (node (node (node (lf 73735) (lf 13423370312) (lf 73735) (lf 73735)) (lf 132503030800529) (lf 68725718605853) (lf 2040033)) (node (node (lf 116558702747780) (lf 16644882534) (lf 116558702747780) (lf 116558702747780)) (lf 103916399665325) (lf 13134568224772871192612) (lf 3227973)) (node (lf 55528894275619) (lf 1646665) (lf 16846250155) (lf 3359091)) (node (lf 102816082665643) (lf 101553901283135817486237712) (lf 2056419) (lf 116558702215196))) (node (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094074917) (lf 139103053717709) (lf 3244301)) (node (lf 120409073885339) (lf 1432213954964602910) (lf 131407143526599) (lf 3244369)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 59930162339885) (lf 3408255)) (node (lf 95119232770189) (lf 12544182333624451366932) (lf 8523833451) (lf 116559507521576))) (node (node (node (lf 2214731789) (lf 15034081376) (lf 2214731789) (lf 2214731789)) (lf 34638710399003) (lf 1144037465621479630) (lf 3522845)) (node (lf 4228128799) (lf 581699) (lf 132506789404901) (lf 3375457)) (node (lf 56627600613411) (lf 1925339) (lf 62129856929895) (lf 15435874311)) (node (lf 7449600047) (lf 53332287332425) (lf 1711436586065690684) (lf 126455380754476)))) (node (node (node (node (lf 4630814725) (lf 13087752250) (lf 4630814725) (lf 4630814725)) (lf 11879702701) (lf 14832853147) (lf 17114718399)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 33539064504349) (lf 15772459235) (lf 3506485)) (node (lf 11476967587) (lf 117111478853765) (lf 9150666052579047833768) (lf 3457387)) (node (lf 89464347790445215167578120) (lf 1695943) (lf 16175177961) (lf 2031640))) (node (node (node (lf 40133852209157) (lf 14228676692) (lf 40133852209157) (lf 40133852209157)) (lf 3557187619) (lf 68725987057741) (lf 3195139)) (node (node (lf 2214797333) (lf 138554572243056) (lf 2214797333) (lf 2214797333)) (lf 12685058205) (lf 1062977070778040484) (lf 3260743)) (node (lf 55528894308389) (lf 44535120437257) (lf 62129722712109) (lf 3449251)) (node (lf 1053937981860438178) (lf 8855446076609906966728) (lf 1859763) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 13893173320) (lf 95118293049477) (lf 95118293049477)) (lf 103366241173668) (lf 9298167940976811344028) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 1564847) (lf 1071984270166769830) (lf 3342675)) (node (lf 99517145063557) (lf 745549) (lf 139104127639781) (lf 3539327)) (node (lf 8707709976289488486564) (lf 119311307415701) (lf 17114833147) (lf 131952670539816))) (node (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 94905178124558541550600218) (lf 53332690051105) (lf 3178789)) (node (lf 6375858207) (lf 1630403) (lf 136905372803303) (lf 3490145)) (node (lf 11342766243) (lf 6241787981) (lf 69826572574767) (lf 17046683655)) (node (lf 12819226795) (lf 15101272277) (lf 16980599021) (lf 139649520484396)))) (node (node (node (node (lf 11074084997) (lf 123157785346106) (lf 11074084997) (lf 11074084997)) (lf 11879686313) (lf 14698569883) (lf 2089209)) (node (node (lf 46731190509573) (lf 138553498501216) (lf 46731190509573) (lf 46731190509573)) (lf 68723570860061) (lf 15772442787) (lf 3522875)) (node (lf 15235113123) (lf 125908377182341) (lf 109412288176133265261609002) (lf 3342703)) (node (lf 1044931881915957384) (lf 53331750395977) (lf 974899) (lf 94568469331996))) (node (node (node (lf 92918464454789) (lf 15302418532) (lf 92918464454789) (lf 92918464454789)) (lf 1482931) (lf 68725718556701) (lf 3350935)) (node (node (lf 10330573015638421438472) (lf 139654889193596) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16980091037) (lf 1892455) (lf 3424585)) (node (lf 55528357404677) (lf 99135754527523827993837576) (lf 68727060930661) (lf 3391869)) (node (lf 1417261) (lf 12470404363979179180050) (lf 205617131085926) (lf 94569274638376))) (node (node (node (lf 647199) (lf 126457259802696) (lf 647199) (lf 647199)) (lf 103366241058964) (lf 69825498701915) (lf 3424531)) (node (lf 121506840682651) (lf 1564861) (lf 57731273498697) (lf 3473749)) (node (lf 125906229502117) (lf 1695949) (lf 132507057627309) (lf 12080021511)) (node (lf 8707709976289488437388) (lf 990909030104334484) (lf 17114816747) (lf 98967589650476))) (node (node (node (lf 14026940553) (lf 2031823) (lf 14026940553) (lf 14026940553)) (lf 105015911211163) (lf 12986944728738600452128) (lf 3522857)) (node (lf 53328528777241) (lf 46734412161093) (lf 136904835915945) (lf 3391845)) (node (lf 11745419427) (lf 14832738501) (lf 110621361574202983892762670) (lf 12080021528)) (node (lf 16040583343) (lf 16711950553) (lf 16980353213) (lf 109963242962996))))) (node (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 6376104027) (lf 14093884496544902529086)) (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 9224227824150620029098) (lf 1859683) (lf 3326251)) (node (lf 15100813469) (lf 55531042086981) (lf 128108474212521) (lf 3359079)) (node (lf 1384489) (lf 8707854109071898083468) (lf 9372026984762097385646) (lf 647192))) (node (node (node (lf 13221666949) (lf 138550948364346) (lf 13221666949) (lf 13221666949)) (lf 132503030833297) (lf 68725987057755) (lf 2072801)) (node (node (lf 117110136348821) (lf 138553766936676) (lf 117110136348821) (lf 117110136348821)) (lf 12685107373) (lf 13134568226422340206628) (lf 3350935)) (node (lf 55528088969251) (lf 12027736546106338197510) (lf 16846282987) (lf 3482023)) (node (lf 58827831877675) (lf 62127843385361) (lf 811059) (lf 109961632350236))) (node (node (node (lf 24740957921293) (lf 2031683) (lf 24740957921293) (lf 24740957921293)) (lf 12550824099) (lf 121510733455517) (lf 3522821)) (node (lf 50029859659795) (lf 69823216705583) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 125905424130211) (lf 128106595131529) (lf 62129722466349) (lf 3539325)) (node (lf 90673421238059478307602444) (lf 46734814781461) (lf 8389615723) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 14227767375) (lf 1695919) (lf 1695919)) (lf 3557105689) (lf 12913288357382577569822) (lf 3244315)) (node (lf 8117414155484147122316) (lf 104466222547104) (lf 62129454227497) (lf 3244383)) (node (lf 8412526037914533249156) (lf 1925327) (lf 9298240007368016167116) (lf 14227767303)) (node (lf 7449468971) (lf 1827015) (lf 9372081034554964132026) (lf 116559775957036)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 14967087323) (lf 115457101795695841518534718)) (node (node (lf 46732801122323) (lf 16644735060) (lf 46732801122323) (lf 46732801122323)) (lf 9224227823600260169882) (lf 7181492323) (lf 3375413)) (node (lf 2617548835) (lf 117111747322053) (lf 136904835670185) (lf 3506535)) (node (lf 57727649128487) (lf 778319) (lf 13577312605488242360368) (lf 15301640216))) (node (node (node (lf 319495) (lf 1695811) (lf 319495) (lf 319495)) (lf 8855234388183685070992) (lf 53332555767885) (lf 1974497)) (node (node (lf 116560313417877) (lf 138553901154406) (lf 116560313417877) (lf 116560313417877)) (lf 103916399665309) (lf 13134568226422339960868) (lf 3342661)) (node (lf 29140078370853) (lf 44535120453701) (lf 1941613) (lf 3539315)) (node (lf 102815948431523) (lf 123709085556937) (lf 2056403) (lf 123155772080156))) (node (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 4094074901) (lf 121510330736797) (lf 3326221)) (node (lf 14631010459) (lf 1564859) (lf 1071984270166999238) (lf 3293521)) (node (lf 99517413531813) (lf 8560262138234951729288) (lf 68726792233005) (lf 3441023)) (node (lf 130303739125925) (lf 12544200348022960848916) (lf 8523833435) (lf 123156577386536))) (node (node (node (lf 5435957261) (lf 15301640271) (lf 5435957261) (lf 5435957261)) (lf 94902964506261946789871642) (lf 1843297) (lf 3211553)) (node (lf 6375612447) (lf 680003) (lf 136904835916005) (lf 3408225)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 69826572574827) (lf 16107044871)) (node (lf 12819243183) (lf 53332287332377) (lf 1711436586065559612) (lf 131952938975276)))) (node (node (node (node (lf 78582687194285503361908741) (lf 109963645616186) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 132503030849709) (lf 14967070931) (lf 1148555359906676926)) (node (node (lf 29138736029701) (lf 126458870415456) (lf 29138736029701) (lf 29138736029701)) (lf 68723570860085) (lf 15369789603) (lf 3522869)) (node (lf 12013838499) (lf 125907571875973) (lf 9150666052578913616040) (lf 3309933)) (node (lf 792726454291169416) (lf 1827023) (lf 1007735) (lf 16912449560))) (node (node (node (lf 40134925950981) (lf 15033172035) (lf 40134925950981) (lf 40134925950981)) (lf 3557187603) (lf 53332555702301) (lf 3227907)) (node (node (lf 1677893641) (lf 139654083887216) (lf 1677893641) (lf 1677893641)) (lf 16980091061) (lf 1044961022799544484) (lf 3342663)) (node (lf 55528088969221) (lf 48933703852041) (lf 68726792478821) (lf 3187075)) (node (lf 1053944579064430763) (lf 1728595) (lf 1728691) (lf 16644276252))) (node (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 103366241173652) (lf 9298167940976811278492) (lf 3260687)) (node (lf 85837127663781805736230924) (lf 2089151) (lf 1071983720075411622) (lf 3375445)) (node (lf 125906229469349) (lf 745551) (lf 130307900350637) (lf 196615)) (node (lf 8707655931444491223180) (lf 990910679573217476) (lf 16980599019) (lf 16644374568))) (node (node (node (lf 11879456909) (lf 16107044943) (lf 11879456909) (lf 11879456909)) (lf 94905178115550791936065562) (lf 53332690018385) (lf 3211559)) (node (lf 1318945) (lf 1728707) (lf 132506789404873) (lf 3514795)) (node (lf 127004935774371) (lf 5167947789) (lf 69826438324327) (lf 10469212184)) (node (lf 16040452267) (lf 14564368585) (lf 139105067180253) (lf 102266661453876)))) (node (node (node (node (lf 13221568645) (lf 125356808634426) (lf 13221568645) (lf 13221568645)) (lf 97318390276241) (lf 16846119067) (lf 2089201)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 68723570810925) (lf 8634112179769926238370) (lf 3211583)) (node (lf 8338730055520019054755) (lf 7822338331541218279556) (lf 16040960235) (lf 3375473)) (node (lf 1044931881915941000) (lf 62127843418185) (lf 1007715) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 15435874371) (lf 110512261111941) (lf 110512261111941)) (lf 12550840499) (lf 68725718491165) (lf 3449251)) (node (lf 1269787) (lf 103915996946589) (lf 65428391780423) (lf 3457353)) (node (lf 55528894275589) (lf 99135754527527676485877768) (lf 62129722662989) (lf 3416479)) (node (lf 26941055131685) (lf 1745107) (lf 16712016089) (lf 98967321215016))) (node (node (node (lf 647215) (lf 131954818023496) (lf 647215) (lf 647215)) (lf 1564851) (lf 53332690034719) (lf 3473689)) (node (lf 121506572230805) (lf 1564849) (lf 57731273498665) (lf 3490133)) (node (lf 125905692565637) (lf 1679555) (lf 139104127590605) (lf 12482723847)) (node (lf 3288719399) (lf 1777875) (lf 17114816731) (lf 102266124582956))) (node (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 138001528610971) (lf 12986944728738332016672) (lf 3162411)) (node (lf 53328528777233) (lf 55530505183301) (lf 128108608430249) (lf 3424613)) (node (lf 127005338427555) (lf 15906480325) (lf 132507192090855) (lf 12482723864)) (node (lf 8781505959783715651750) (lf 16711885001) (lf 1139548160517701820) (lf 12080242740))))) (node (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 26941055115281) (lf 6241869907) (lf 14093884496544902398014)) (node (node (lf 15944596496403) (lf 125358553464916) (lf 15944596496403) (lf 15944596496403)) (lf 9224227824150620029082) (lf 6913040483) (lf 3457325)) (node (lf 15100813457) (lf 55531042021381) (lf 136905372803273) (lf 3408231)) (node (lf 26940786663461) (lf 1695823) (lf 1974385) (lf 1695768))) (node (node (node (lf 13221798021) (lf 139650460008506) (lf 13221798021) (lf 13221798021)) (lf 11879653521) (lf 53332555816989) (lf 16712081633)) (node (node (lf 117110136283269) (lf 139653278580836) (lf 117110136283269) (lf 117110136283269)) (lf 12685107357) (lf 107598382910851810972958756) (lf 3547567)) (node (lf 29140078338083) (lf 15503794375) (lf 16040943787) (lf 3506545)) (node (lf 10994736874783114616866) (lf 62128917192721) (lf 679987) (lf 10469629980))) (node (node (node (lf 24740957888517) (lf 2031811) (lf 24740957888517) (lf 24740957888517)) (lf 1482805) (lf 139103322218709) (lf 3547567)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 128108608643271) (lf 3293515)) (node (lf 99517413499043) (lf 128107668906121) (lf 68726792429645) (lf 3359103)) (node (lf 97318390292645) (lf 12544200349672429731908) (lf 8389615707) (lf 11274936360))) (node (node (node (lf 13825851536) (lf 14228774996) (lf 13825851536) (lf 13825851536)) (lf 20938391592) (lf 15101321435) (lf 3293467)) (node (lf 8117414157133615890572) (lf 1597507) (lf 57731139051561) (lf 3318163)) (node (lf 8412526040113556504708) (lf 1794243) (lf 9298240007368015970476) (lf 15033171975)) (node (lf 4228243495) (lf 122060287918278) (lf 2072701) (lf 123156845821996)))) (node (node (node (node (lf 1409392645) (lf 139650057355316) (lf 1409392645) (lf 1409392645)) (lf 11215841098488869093392) (lf 14832853203) (lf 17114816735)) (node (node (lf 15944596496389) (lf 138552693194836) (lf 15944596496389) (lf 15944596496389)) (lf 1548349) (lf 6913024035) (lf 3424565)) (node (lf 87650737709102135901454371) (lf 112713432342661) (lf 9150666052579048063176) (lf 3539303)) (node (lf 3288670245) (lf 909391) (lf 13577312604388730732592) (lf 15435874328))) (node (node (node (lf 581639) (lf 1597519) (lf 581639) (lf 581639)) (lf 1466419) (lf 68725987057749) (lf 1144052860462170336)) (node (node (lf 116560313360516) (lf 139653412798566) (lf 116560313360516) (lf 116560313360516)) (lf 103916399599773) (lf 128108474425541) (lf 3211591)) (node (lf 55528357437477) (lf 44535120453641) (lf 62129722712165) (lf 3252619)) (node (lf 129204227498147) (lf 123709085524113) (lf 2056371) (lf 125354795368476))) (node (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (lf 3557072917) (lf 139103053717661) (lf 3162383)) (node (lf 14631256219) (lf 12819325103) (lf 1071984270166999206) (lf 3342673)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 110016382146554406048989228) (lf 3473791)) (node (lf 130304812884139) (lf 12544200349672429617172) (lf 8523833403) (lf 125355600674856))) (node (node (node (lf 5436088337) (lf 15302516836) (lf 5436088337) (lf 5436088337)) (lf 94905178124558541550665770) (lf 53332690051161) (lf 3359011)) (node (lf 4228112411) (lf 811075) (lf 128108608659657) (lf 3440993)) (node (lf 10846892702916925472774) (lf 1679437) (lf 69826572574823) (lf 2031623)) (node (lf 16040468655) (lf 48933972287513) (lf 14020088513050138345532) (lf 16644407340)))) (node (node (node (node (lf 9463472261) (lf 12482895930) (lf 9463472261) (lf 9463472261)) (lf 11879702697) (lf 16846151899) (lf 2089213)) (node (node (lf 46730922074117) (lf 131956428636256) (lf 46730922074117) (lf 46730922074117)) (lf 33539064438813) (lf 15772475619) (lf 3211577)) (node (lf 15235063971) (lf 125908377247941) (lf 1925227) (lf 3211631)) (node (lf 1044931881915957412) (lf 1958095) (lf 974947) (lf 17046683672))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 3959840803) (lf 68725987057693) (lf 3252619)) (node (node (lf 2214797321) (lf 16913465468) (lf 2214797321) (lf 2214797321)) (lf 12684992669) (lf 1062975421309026468) (lf 3375433)) (node (lf 29140078338053) (lf 99135754527527676485877828) (lf 59930565189677) (lf 3219847)) (node (lf 1053944578930204834) (lf 6107603027) (lf 137454121795762) (lf 138548935098396))) (node (node (node (lf 918820095555379332) (lf 123158724870216) (lf 918820095555379332) (lf 918820095555379332)) (lf 99517749035156) (lf 9298167940976408625308) (lf 3293455)) (node (lf 88521223397525) (lf 12819325103) (lf 1908841) (lf 3391829)) (node (lf 125905424130181) (lf 876623) (lf 139104127639725) (lf 10469212167)) (node (lf 8707709976289488486540) (lf 990910679573217428) (lf 16980599003) (lf 138549740404776))) (node (node (node (lf 10805715081) (lf 16107823216) (lf 10805715081) (lf 10805715081)) (lf 94905178124557991190806554) (lf 12986944728738600517712) (lf 3227943)) (node (lf 18144022470681) (lf 1859779) (lf 132506789404841) (lf 3539297)) (node (lf 11745435815) (lf 14832771277) (lf 69826438291503) (lf 11274616856)) (node (lf 12819226791) (lf 16711885013) (lf 139105067180221) (lf 12080144436)))) (node (node (node (node (lf 11074117765) (lf 126456320278586) (lf 11074117765) (lf 11074117765)) (lf 132503030833321) (lf 9224371956933029675162) (lf 2089185)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 68723570810909) (lf 1876069) (lf 3277119)) (node (lf 1351717) (lf 8412634141899923931268) (lf 15906726115) (lf 3408241)) (node (lf 1400875) (lf 62128917192781) (lf 1007699) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 15436636262) (lf 110512261177481) (lf 110512261177481)) (lf 12148170915) (lf 123709890978005) (lf 3482023)) (node (lf 32437673631771) (lf 139100905971869) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 88255274378863047984037892) (lf 99135754527527676485861384) (lf 62129722662957) (lf 3441021)) (node (lf 33538393350181) (lf 14698586323) (lf 16712007896) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 16644636744) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466535) (lf 69825498701855) (lf 3490073)) (node (lf 6936696433977169445004) (lf 1564833) (lf 62129454243913) (lf 3539285)) (node (lf 125906229436549) (lf 1794253) (lf 139104127590573) (lf 1597447)) (node (lf 4228259887) (lf 1827033) (lf 17114816699) (lf 13087637548))) (node (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 102816351084699) (lf 12986944727638820388896) (lf 3195179)) (node (lf 53328528744465) (lf 55531042054213) (lf 132506789388457) (lf 3457381)) (node (lf 15503515811) (lf 13758931085) (lf 9372026984762366017742) (lf 548888)) (node (lf 1450033) (lf 123709622493385) (lf 2089087) (lf 13893009460))))) (node (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 62125695672361) (lf 6107586587) (lf 14093884496544365527102)) (node (node (lf 29138736029715) (lf 126458065109076) (lf 29138736029715) (lf 29138736029715)) (lf 9224227824150619963546) (lf 7181475939) (lf 3522861)) (node (lf 123156108116112) (lf 97926090784102505085681668) (lf 136905372803241) (lf 3424615)) (node (lf 2751782949) (lf 663631) (lf 13577312605488510992464) (lf 14227767320))) (node (node (node (lf 7231862348606289805445) (lf 13422362691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686377) (lf 68725718605909) (lf 2040049)) (node (node (lf 98966516703364) (lf 131956831289446) (lf 98966516703364) (lf 98966516703364)) (lf 16980091067) (lf 13134550210374361710628) (lf 3178821)) (node (lf 55528357404707) (lf 1035941177416278210) (lf 15772442795) (lf 3539313)) (node (lf 10994736881380318601250) (lf 101553310987325458780586000) (lf 13651140118577370775602) (lf 13892812828))) (node (node (node (lf 9887797112474236461060) (lf 16912449603) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187605) (lf 123709890928797) (lf 3178765)) (node (lf 10404369013426501148690) (lf 1432179320012783646) (lf 128108608413863) (lf 3342667)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 68726792429613) (lf 3383707)) (node (lf 103915460059301) (lf 12544200349672429731860) (lf 8389615675) (lf 13892911144))) (node (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 17114587355) (lf 3490077)) (node (lf 2214846491) (lf 565315) (lf 62129453998121) (lf 3342687)) (node (lf 1368103) (lf 1925315) (lf 1957999) (lf 15301640199)) (node (lf 7449468967) (lf 1777753) (lf 1711436586065690716) (lf 125355869110316)))) (node (node (node (node (lf 4630618117) (lf 12482797626) (lf 4630618117) (lf 4630618117)) (lf 97318524526761) (lf 16846135515) (lf 17114718431)) (node (node (lf 29139004497941) (lf 139652204838996) (lf 29139004497941) (lf 29139004497941)) (lf 33539064504365) (lf 15504023779) (lf 3473717)) (node (lf 11208532131) (lf 125908377215173) (lf 8855486620552901755048) (lf 3359083)) (node (lf 7046766601) (lf 1712335) (lf 16175194289) (lf 16107044888))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 53332555767837) (lf 3162371)) (node (node (lf 18143619751945) (lf 16644964464) (lf 18143619751945) (lf 18143619751945)) (lf 12685058221) (lf 1062977070778040516) (lf 3227975)) (node (lf 29139809902597) (lf 57729796874309) (lf 68727060930667) (lf 3277175)) (node (lf 129205167038635) (lf 132505178546321) (lf 1859795) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 11363464594523139899412) (lf 9298167940976811344076) (lf 3211535)) (node (lf 1286173) (lf 17114325179) (lf 1044962122311188646) (lf 3227987)) (node (lf 125905692598437) (lf 647245) (lf 132507057873069) (lf 3506559)) (node (lf 6936768500368374268044) (lf 121510599237781) (lf 8255135803) (lf 126455112319016))) (node (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 94905178124558541550665754) (lf 53332690051153) (lf 3522851)) (node (lf 6375596059) (lf 1614019) (lf 128108608659625) (lf 3473761)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 62129856897071) (lf 16912449543)) (node (lf 11745452199) (lf 53332287234073) (lf 1711436585126035516) (lf 138550008840236)))) (node (node (node (node (lf 10000343173) (lf 116560715481146) (lf 10000343173) (lf 10000343173)) (lf 132503030849705) (lf 14967070875) (lf 17114800369)) (node (node (lf 46732801155093) (lf 16644833376) (lf 46732801155093) (lf 46732801155093)) (lf 68723570860077) (lf 15504007331) (lf 3359035)) (node (lf 11476983971) (lf 125907840311429) (lf 7449960491) (lf 3285391)) (node (lf 1044928033423917192) (lf 1712209) (lf 974931) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 15301640259) (lf 40134926082057) (lf 40134926082057)) (lf 3959840787) (lf 68725718556749) (lf 3326211)) (node (node (lf 5972959257) (lf 17047683198) (lf 5972959257) (lf 5972959257)) (lf 16980091053) (lf 1062977070777794724) (lf 3408201)) (node (lf 55528894341157) (lf 99135164195684672269221896) (lf 68726792478765) (lf 3375485)) (node (lf 1053944579064422562) (lf 5704933395) (lf 8523800679) (lf 139648446742556))) (node (node (node (lf 647185) (lf 125357748158536) (lf 647185) (lf 647185)) (lf 846776247694688404) (lf 1826911) (lf 3326223)) (node (lf 88521223397517) (lf 17114325179) (lf 62129454243941) (lf 3424597)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 132507057823917) (lf 11274616839)) (node (lf 8707709974640019669132) (lf 972894631594852500) (lf 16980598971) (lf 139649252048936))) (node (node (node (lf 11879456905) (lf 2031695) (lf 11879456905) (lf 11879456905)) (lf 138001394393259) (lf 12986944728738600517664) (lf 3408169)) (node (lf 53328528793625) (lf 1613893) (lf 136904835915977) (lf 3375461)) (node (lf 15503532199) (lf 15906513101) (lf 110620845065368920025317422) (lf 11543085080)) (node (lf 16040452263) (lf 15101272265) (lf 16980484317) (lf 13087703092)))) (node (node (node (node (lf 13221601413) (lf 131953878499386) (lf 13221601413) (lf 13221601413)) (lf 11879686289) (lf 1810525) (lf 2072825)) (node (node (lf 99516339626117) (lf 131956697071716) (lf 99516339626117) (lf 99516339626117)) (lf 68723570745373) (lf 59930162274341) (lf 3309887)) (node (lf 24741763391523) (lf 1630279) (lf 16846266603) (lf 3441009)) (node (lf 32438747504683) (lf 62128917192777) (lf 1007667) (lf 10469531676))) (node (node (node (lf 109960827576452) (lf 16107044931) (lf 109960827576452) (lf 109960827576452)) (lf 1532083) (lf 139103322218715) (lf 3490053)) (node (lf 32437539397651) (lf 9298010295745849426076) (lf 108203214782563847118798886) (lf 3539273)) (node (lf 95119098552483) (lf 128107132035271) (lf 68727060930637) (lf 3473789)) (node (lf 59927477723173) (lf 1794259) (lf 2056315) (lf 11274838056))) (node (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 1564839) (lf 69825364451359) (lf 3522841)) (node (lf 8117288054694580748428) (lf 1548465) (lf 62129454243881) (lf 3359067)) (node (lf 6641602578041397330052) (lf 1925325) (lf 130307497500845) (lf 13422362631)) (node (lf 7449485359) (lf 1777863) (lf 16846250171) (lf 109962706092076))) (node (node (node (lf 7674638256168252833928) (lf 17046683727) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 138001260044443) (lf 15101305049) (lf 3244331)) (node (lf 10625473221738958618640) (lf 46734143692805) (lf 136904835899593) (lf 3506533)) (node (lf 15503581351) (lf 15906611405) (lf 8855513644349823500462) (lf 1597464)) (node (lf 26941189365801) (lf 136903762026697) (lf 69826438225983) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee2328c6d107710d5e3628356821b19bc086464d8cda0432040c6590101017632a805c8c87193402e463f8ca20172009c643002518de31f8012800318dc00048d1852a23424b7c00512dd250e11f8942937f0bb44df49558bc22552493c2cb124d278628489e093a30ef44e84667847e199a0b7c02b02dd05b6015816c87730bac1dc43a9870e0ea2184c2e7061115de1c685768af30e342bc44638716118a230c38b08c10c1e1738306864700b41914321805a0c821d3c387074d0ec616b8a0c86370bbc18d438f871e0ec22bfc3950afd11a61c98468863b0bbc18e457d872a15f22c0c3950b01160e1ca858289370bd424d432785e20c9a4a7c393129d284e2b68485097d28464dd85ea941f0c942654a0d8bba184a505c6030b12080c300858901e2082c143c287058d18c63188000941300e40c9469985fa0ce234bc4570c2519c64e780bb0e8609bc317c6a50d3107ae3a3869680f701ec0f5413d800204f431787330ce11ca63a38728940f06ac1414a058bbe0a0a501c1ad0235280622b83e487030dfc1c081d493ff05340c949fd936e17aa111c23f0bbe06bc141420f841e086c03242138446084c03249fb853a0a4c3ce49f9829e07624fbc14f096d27d62e085ea8ca714840e742878ca60172140c2870b5a0a0246fc2210202237a208c40f08220a1246fc3af11bd0f0e2d083c3094d27ce1ca839109a127c60ba8260881b103420583e493df0b440324923844a248a4f6c5950945249e11f82a505091b6e36d89270bdd27ae112806493d3151c2a0889e93cf0e7c2c64455891e132a228c45506ba11424aec03b12b9091e2d282470791279609f81ab039d278e0d5811a93c308a44efc03d033127761178293049d276e2e0860493b31ccc31780008d531cb435449d7889a0eec1ec49d58b8e274e21a85ea8d8f1b1c1ab49d1888210724e7c2931259273615882588687006c1a1803e939700bc08e819293930b2c13049c78b3e168c2f689c58dfa128a4e1c2ab04a127062b488c6937f122c24688c6937b10b41e349bb8b3a0f1a4c5c2fd131526e62f689b792920f1a4d8c5070a0226c445949b58bd226ce47f858c936314e445249af8a0212ca4d6c2e30423087c108806491830834460805c93571bf425049a981f211f2495c5e70dfb24ac37e498f87de263a4d3c2af04a11976493865c8cbf14e42f446458c8a197a4d2c3f507a9193e327805c9347098c3ca49a1890a12f2466c8cd049d267e0518252933b014c0eb499b8a1626661fd85bc932f05dc1304995804202a24c9c5ad1323054c128498f873e11f2361c6c306ad263636a897c917f213445f498b890a12824c4c5d1130f187c45b498584c61f5a4c1c2fd09c212aa4c0c42f12f925fe25385a1079125f61f482fd079925ee2d48503096125e627784b092ef025c1e4497582e209824b9c1ef022e06da346c6f30cb918f618984b28c771a34347863b0c7a1cf437e89718bda166c251496f92b605540cb84b109660dec00d831a92db139c1cf833a92d7123c19284ed099d25a626a84a10956121409b81310fd213e43dc49678946166c2f4496585060a042f080ca92c708fc165828492c31044065471785421a7611d82508ca7194c38b869c92bf14044aec155032d256e0aa83190965119623283bf07c9148e29185b4842f085c0324959890a128a4abc3a50b19255614284170c25254e2e085e892a308bc149824f11b217a24a7c41708d118260b38177115212142db84be8c0f18242c98606929b1734136494b8b32167c30241ed83ee07b40cc49498e7a1b5e39886d6928f086449d49458b3e17aa4a1c0650ccf06a433349418ada161a49fc49309611b0636083568ccf0b5414146418c82199a49ec5d70bba18b249dc13f032524e60d58288926f0b3403249358e8a1cda483c42d08f91c0e48387029267050c0cb4931891e12ba358c7170d6124be2e085470bd124b62e385ea8d0b070c34285e892571c8c39f4929919a129a493c6f30e8107ae0f58064924b08540ba81988cd3191433446858e7e1c8c3424923842a0192490c58d09561cee38e86f98e761be248fc14104a10b3e1678284923b08f4128491b853a10d40694919864a133a480c2b304a51b5623e89010da9245e10c82270fd519f639a867c922b053c3ec48319062002237dc7310df5204640880089227202c488c61f1011243e1df85b4921b18043a286e8921708e412849098b6212ca483c7470e35241602e83570c9e1cd43604903888e0f52378c6f30de11ce639c89018e761baa47fc8d50e3923f62c488fb8c0223e63a2871a8e0f1cc438348f78a0212c247ac6f70e8b1d1c3a248f38ada1622478c3f50b7923be1de85b48d27191434948ed87760f92475c4390bd51ca639485a691d3047425842578146095a473c41f0bcd239602781d88caf1acc31cc05d0c72195a471c04f00c9238621a847691bf013c03f48dd8202019246dc2f707912366462873c91af190436d48d58e761ce2469c7470e05234606980d1008a02fc05e88cf8002017431887350c9d18d606980d1009202fc3248633800218d431948cd8d1e232e39186fc91931cec36a48c780020d5c319872d0d85231631d868c9187171c2f448c18c9a1ccc3444279855a09e40ea48bf82820544004436786ce002245ec39d086611f245dc30f07a5) (ReplayFast.packedGroup 6 0xc72557c535155d2bd612082ee95e70c3c25985af07ad05663898159055e09642d8823d096a008c4084af18b8210b44b64aef85621e72576c60111f2161a560c5c109aa13fc27b881b103a14e424285e70e6e1cf439f88d30df619bc56084a295d7254c574c8ff0b112b9e571854715cb232c39f85e895bf17a447f858694cb0fa41e68a4705f224121e1c3e9085a17ac39e86fb0dae1cdc17e84e512fa2b7c55983c50a8a14cc2d28597076e0f0c3638a650266000255ac09108722ad44754ae38a8e28d2570c2b104a52b7e17e84e515bb12842d083c4954b08e455287e51216094c0a28a9e95670ed42138ab30bd52b6e2a08207136920b6516882d09652436486847495b31f9415a87aa95af1e6c15a87d892130564484871295ab18a44494ad38c521f9254dcaa115352b463d7809f0e112b3e1f5842d156a179a566c23904a92b2e32c86d8959323ac39c8a5a958f0fac1d280fd120d03d605e80f501a1296e1f6839f01f2241a4b6c39f09ce179c39e873f0e821ae433786f112da16342c384750406082c2b68a5a958710b42f3873d0dae1bec5614ac5885a0e7c2f3833d0d721cf2561c2391216094c08e8083094616844de4ac18ada16dc2c48185097d2afe3fc84f710092af64858157028a002255dc3eb13792ae60608a6a956f0c4c1774ab58e7a1b5c1e64ab38e7a1b5c1e248e5843e2392558c3b707912abe2438a34955b027c41848eb8b8e0a644754aab890e1282554c6c3091218ca553c7550f3e2412547c6c30d5e0c824d3c49702fa1332389c159134d153654782e284e71be44648305026625fa076c54d06ae1c4a062c27304da03b40624aa58f560aec3f24aa38ad6180a550c2b1055e1e6254fc7ab013e1caa54ec53f0bcd2a6e11c825102ba05640a486ce95330e1c1c58474952f0e1c1c68586950712245414a9590d620dc3b38904952705243684a918ad212f2547c8e513dd2a3624982f49517124c25a4a619492298429d86a4951314ec296849f0d8e00041db808907912a1e43a8007000a0022542c167097d2a0e09184a29503033c0544a7f856629e207dc0fb08f929f60ab872a94f7014436f4a798472094a1b8c37106de0f3253bc2f305ea16d253ac39d085611d2339c6310ce529ce010800894e30acc538440388061182538c0cf14df08e44cac253132a0942175c2eb05ce0f22536c55d0bf5100e1da8403078d29ae1da842108b21022075c0e901d61812534c38d07161802533c2eb05da1ca2522c5cd08ba2912532c12309120f0c3944a638b9a0b0c2b8860294c3292425583030d49297e06983cd00820bdc0134a578f8e295a52ec09f02ae096252dc45d1071296629d86c294af001400386d094ab189c4584a2581f210bc1cf8a24931b0e7c4c64a53823a04b448582af0fdd294627389e6949f098c4044a4d8ada16dc3004a4b815a0392524c52d090e128a523c3b508420f1a522c2c50c0923f626f856d11f9290e47c8588948305740a48710947f0b0451546498d52192251ec4d310e128ee1fd885a909b00144264a178a62285a51cc6f90d6d28de38084a693a3156c2a887fd13a128d609684a294671cec2c44a3188d20f92512ca250b1528be1f58091085e0f1a516c48f09d612c2515c5cd143928a627f8998944f132c26781f70b012486103853d073e24821d0c5670b110e661d083991419289639286f108f9288e24786590cde16342c5852b0ace12bc2658a2185ee0c7c19a4a1f87f613dc2de4a1d8b6e15b43014a1b8d721c7a50cc4850981285e2a18a0c942b13dc2664845800a2112506c45908ba2412102c1a1091a1932021c2050086070a502c3b7078d274600380050e1d254604f8710928714f44c14927847a0514128465b8cb2196a467c39d12091a662728698909b001c3794849806e0fbc4b64845800e1c42420c19f119d20f6103858c90730e2432b8322906b13ac247882f896612c4416c37b063520a6156804f039d1fde0d58a05000d1f7624885b48f83090c1b247a1819217844934231846208cc319477f86fe0dec1ec475d847e1d1e16b85dd05051cd601c807e859f177416747338f9a14e43e8473184860a222abc5b307b1015600f805482c707540e7854f0aae001c00281628e5f0ab44a1472d8b8e25421b5c5d513a10c9e1c8832686470e24191432187120c82191c2e906450c861748320800f001c1b54005800a0daa004c84100111cae41a80088e47212400447218efe0022388c84500111c3e3fb80088e1320f400446f38f420022372c83900111b7e42680088da31f0400446cf8fba0022365c82900111b1641780088d8320b400446a38eba00221b2c36500110bc6178800885cb0b9400442f385e600221adc35b00110bbe177800885eb0bd400440018d460002350c6a30d411a0e35186828c971a8c32543578dca0d5a02ec6e500b9199637286648d7b1b9436543b98e5a0ee233ac72d0ce91abe39686ae8d4b1cd436046318e6a18c2321c7330c8519ee399867a8cc31ccc330410d8d4a0432009c6a5002519e635286788d0f1a9434340818e62020235cc7310d7118de37986368d771bcc35e46558e461952337c7230e4119b639187088cb31c8c35d45198e8e1462204c747081119363a3864c8b731cbc2dc45a78e56169a28cc70f0a311956388851888131b7c20443b98d9e)) (q (ReplayFast.packedGroup 6 0x135c251424b937a092c2f54b6d8a7217045b646258b6e18925b9c6190c4e22ca5b8c62711292dbe0b8872296db179c5b5c5b716d5197632e80b896d715b439b88d316d3121426b84be92d300f40cd4341899a0d0426944738e7e19bc39b874509ae15b44a084730c0109de26a82f7063a25a4255835f06fa0dec08e85e3023609dc0ec49b7898e0c9a4a2c24f0b4a26dc4a24b678d22231446b873d14212d9612082f096c71e245b0c2630f952d7e0ca8077032d0a2606582888b1f026c0478786899305dc27c84c90c2207e42c7819893a717044e945238a4616025aec4f90b7a2d66198817716b206640f6858f02ee2ca4308c5b1092a09843088580866305dc1ef833096b7123c0aa814305e2133a5acc4f90b7a0f7c0fcc17709f227cc19884cf0b5216c424b826114ee07e4426c03900c91e9e3d3884c96af13e42de455190f215442ad884483eb209414c87b683e307c40fa811a96ab052448e4b53852a09ba5a8c005014d2d3e4dd85e684af0aec12b4b4d87922a262d084a0893f127c54483b507911096212845908ed2aa62438aa8969715b425f49c5938a24ba570c42915c127664ec86a7060d2d2633a863e968f077c0ed84be968b04a43194b43826212aa5a0c227032915ee2bd8495099926961dd89a48a1713e428583269677135c59d4b3f8dfa254a51cc2f7067a28e42554a439486180a59ec089012a18c250dc58d14360cf259dca1d0ada290a59ac4a114720cd2595c5010b792b862e285ea941717042f388ff128126ce27585bc92b3081c47048fb8a7204c44ac48e1936617ba411c59b0bcd207e11c8ae09037142c40948178a5e170c2f44815861e12da409c3ff0b7920462b8856b12091ce639c85ea901f005c01081968fe7006c01281968fb714040a781948eb70e7c268c4dd128111b607c88e0866313e4268415982b2189c40f40b3866202cc1e641598c322094408881702b2204c1fd8a0b0b79056630f88230c3220942e0862910321dec236875b101e2054562881b11f61ef4273826314ca1fcc295854102b21f6a47dc61f104611b43bd86291032186441285c1158a206c47d85bd166a1374595881c966b187c41185c1158a206c1cf842d0eb6203c40a8a650a5615043ed81590432053c3f984b70336025c17b802f079a2b2e565833c94cb0e7c21685c10bce1cf439f87410dae19bc3788587158e11f42b8856b016203dc5324ac58a720bf42708acf01662b1247dc39f0c3e208c2e084d50a0213e440d881d0a722cec2b6828d15bd204630f88230c3220942e0862910320fd42de84d51416204c1cf88110a0213e440d881d064e14e42b685b711da250422b88fa902318a440c8619104a0fd42de8a0b10260e7c26a83bb0c3e208c2e0877b08da1ef401b881109d62074193856d0b6e23b45188457081618041e9874f05ee1aec19e48118f7a204c1dd8823104a17042c2875b1036143c29c896d083e10d41e983d50f3a028418e8af510220d741af84970bc616d2505c4d50c3e208c2e0875b102a28a44cd84f710361ef440e8539090a15b42db8b350dee1bec3a2871f14152cee236861f104614e417e84e1159e2b0c04b87f29583140410c814f0336239425b801b007d26d629c84e11369284e39c85ee9343179c39c847488db11b43bd48f589ae16dc2b689a08c4b135c509446d87ce187c4118625103e18643148825103217041f78813145216f440d84d50a1613dc29c87bd103a2b0424285b70ada11b447a462587ce189440c83ef102614142de48f5966a23d43004b398dfa17ba59bc56d15d52cd630f882315c6128c3ed811d02621fcc599c2af1215169e2d387290d261b4c39b824f0796127c2f64b31873e11ea589ca2d162612ba597c6430c8e011a596c3bb13820f541e9846900460d7418e4b2b891e05dc594c3df099d2c7e2e48b1e964f0cd425e88d30d6929662968a58964b0eec1e94b238ada287430385c914192c861cf84850a760bec4a0873b09412c7e2e58904963b283441c82fb06692c6e017833a96331d243a7874d0df21aec33784a7067a162c08e802f03fa064a58bc5cb0c01233e1d288ce962b16842544b13804a0c6a588c39f09ce162a587c53d0b112c3638184bc96170fcc45d4b0988ae2702583c02305e90f4625b83d10b792c1632c86ee9607123c2674b018b660f5257fc3f307ad2bf601b833c94c30a2c14182a50195294e28585bc940f024421c89b711d527061fa88ec931b11fc22841b183de06c2114c243140d06c608b81b0842f08a410b476f829608ec1548250821b18a40864273851a26520f0c1670582048e11c8260821b295444c842f01f20fac048810d115613ac27b89c11145043644c83eb09aa043445184ff0a02217c3ea8263101608e430c871311721fbc2b682071449043644c842f01f20fac04884d510f6211c3b78485131a217c28587d504c6202c30c8a53117215b42db8a61073a0e94091847708b2117457d870d0e0a1c1c46486f904e61d2c5178a490b4a16741db86c7141a2874000816b03c2043257dc4bf097a05ac32b4123885e0fac04886e90dd6234c46486f9079a28bc52383b70245298626a847d0dd21bbc469866f097e06242c549c1931a217a091c485060a0c0c4e083210d5a18c40918a609383130425e81691381195e32b832095f30f4c1ea8af78046) (ReplayFast.packedGroup 6 0x8640db42338ada140447885c102e205d41cf83ef109a08cc117829315be14ac418850116f6143c47442338ada14040ba884d11e205c41f7815913d61bcc41882ef05ea023c51284b3023a08ca34ac1870652140416a86950c3e2dbc426c15517991a56280861f0c221c8c426895e8c2325d40a182db03290b564928175042a1a5400c819483db07b40c68187065211ac2fe8bcb110e184444e850105a9184656281f98c3e22aa0f6c58509f205dc19885bd07be133c0fc81ed0c211cee29e86730e762502473c56d0b8214e44a08adf0e3a092437c8b76905b10d414e87398e7211f23ddc189030e137427087bb0f9a2d7444e47bb89aa16f40c384dd03120ca42c285fd0f761f3c402c8f107be1f6624784cb144e0d7c28d8b128f77061c26e84d5031a0ca416a469580be00fc49242d591e20b540bb817502e221c4443861f012e22ac2e0850f0d2a12cc25882f70a562b3a34ac1550e11143e032850f02aa0bd2287cb8f05e90b5616a850f02aa25bc0ca85b105b60982287c50f032f2d7c01f81968a1f050c38442d591e20b520c6c189030e0ca43dd818d09aa137427088f1100a200c0bb82d5891e25bc5ad882c831b0634401818703121eec194846b0bfa2f2c3ff8ac51225099611f817505aa09820c6c18d0b82244a0dbc01b033506360c487bb0a0223c43ff891303121eec3ac87f50ff6061c1cf83ef085a2994297853f122a099440286950b6e15b43528459121906260db82630312187c40585410fb214ac0c6818709ce00dc47887ff11ce0bdc28748e7885a0e7c1f7833d0d6e1ae446486ed174d143e25b84af022a056c17a41b784c6062430f880b0eb21fd43fd818709ce0fbc4788a650ffd06360c482630c3e202c0c38803158a23c43ff4189836e06241318187006e0fbc2dd850f1366200c56287ff07760632399c3d3160e0f52287c5c103060e7c194846b0b0a17f42878805064e16dc2b687330b5e12b41f28a3108ae102c48683d3085a1ffa399c75909ce0e7c39983b307761ffc2168af10a5615043ec88e705ee12d40a3815b0e1d239e56583c48e67170423585fd0b6a0f94518824108ae102c1b2890d085a1ffc18c83d2836f06240c3832908d617f42d585bb031a0c9c1f28415146106362e0818709ce098c01b839f07de26cc4018ac50a721ffc0c68a1b0b1a0bdc38e83d311aa239a0c6c5390b821d64273839f031a25b420f8a3907a506261318912830f06dc5e883fb036e2f4439987bb17ae1ffc40984d509fe2afc48988030b6e15b429c818716d21c1446986f90e362ddc0c68588830f14e40c481870b121cec5bb4bd7836e2f4439987bb0b7a135427f8abf100615b448985c1085a2db40c48b9497a7062459d473384c61ccc50f87ce8e67098c3998a290f991cce2b685b704c61ccc469874516d223d40b3831f17a62f5630f87d497a715b42db85c1177e287422b82c107f62e5e13085b307c91cce24e82630b0a1bdc39b861f0faa1ccc5cb8b7697a31f0c13187f8836f266c3fc81b7179f187c42f4673826e14f45ba41b796ba266c2fe846b1796214c04b83eb104e1d7c0c188590ce6215c2808bcf0a8206dc3ef817104321f6a5e7c42d0b82214456785e705ee1cdc3a28a1d058225d43658155096616c41308175179b01945c7c2250072066a339c56d085a170426b853916da1a7c5ca81db021604ec5c7816d076e19ca5e5c8f107760fd428084f9064e2bde4e08a3106ba102c4d28af707a506de29585390a82215c3ef85010432053c3ed819b096212dc0ba801b007e124403881d903a60a8c0db49158a56150448a8a2c979303f44084b978492254a125c42d0b820e7c1f785b70ada137450e8a0b121a1d243a7874d0a5e14fc46488d50de219b4337824b158e162c2d08b4714192c66242874d163219b45cb4ac587de170456246d581f210bc36a8091130124d649a8a2a905b123c4164a1989b228625e3c1510e552f160a88acd1787005c0cd4331866216f25e0c2fb0602231a18dc02306352efe2e08600977b0bf41cf8acb12f92eee00d8192977305443914bb78a7a04dc4668b7495bb17b439e86d70df62b725dac29b026e093a5d8c4e105fa1b5c37d8bb116992ece2c985e8976309344c14b0d961a161a5d7cbaf0b6609525d7c14102a20bca5d6c44b0886001259cc3d707aa0bdc20f8b3909412eae1eb83d506f20c725d4c39f07de284a5d3c90701620f32509c0f9086a284c23e4ba58a722b945bb4ba3832a00640cc4ba1843600e40a6819a92eb09044ba4b83970627f25cfc3eb045e2dea5cec293052e1f625bdc097085a2dea5cdc26103322e6601e89ee93d708fc165826102ea27ac5c24b3b8b6e15b429c84d716761624160871b04c2234c5cbc16716d12e5629c842d0b122e4e47f85e684971704216824a972300ec0aa819a971f10b4124824d0bde25244de4b3b8b8214e459d491f847a247a5c6c09f170d2e2e29c8aea8db7024421c86db078d2e26048843913f92e1e0a882588d3f14e45bb86ff0df6235c39e8b4e8ccb14e459f8b76846715b42db85c101f210d414e85eb0e6e1d0c3a286930cd22874300824f01a2077407884590466031c16386650d3d2e1615288dd05c52e0e2d28b7a970327741498b6696ff189c30f88b096fb189c4534b7b96ce093a5bcc61f11192dde29c8b75890a))) (q (q (ReplayFast.packedGroup 6 0xb1a15cc3ef09c21d3c35d839f0de22cc405a833d05fa222c19d831f05ee03e43d9846b0b0a18b44eb82b90a47028438842b982ee09044ba849705a20eec29184d284b70924270839f07de0ca424e887908d6161415c87ed0432131441085cd045e293445481770a5a0b044f7825b0c0e159c2378711092e04fc4a384d3023600bc0388075063e067419d86b50d7207ac376894d04ea11d430882910176107c07087b28a5b1614235849d0652131441085cd149a22a40bb821909c20e7c1f7887904c225d42d885b30e2205340c9802f0072006c00b80150a5a165c032865709a6199e2b381f3039e074c14682b70a56196e56f88b48caf0c7c1ef833b07ae1adc44588c90793025c17e83c88a5b173452688a9073e0fbc43b876d10861804522856709a60c7c1ef833b07ae1adc35c888b11921bb404b8a75148e2f2459844c590f20b2c11f82a3127a0a0c33381ab00ca1c445d0826102ee143215cc24909c20e7c39d88a902ee0ae4410849f8596127a15cc53d026e13841cf83ef0b9a08bc14784c5166202c415c824f05821a3c30288cb13d91316147822f0a7a04dc27086f50dd61bb434986f911aa2ec412784ab125e222c041808f05ee22d44eb87b2857308bc07980f901621ecc396824f116a1a3c15c866f05c607f42c6446f829a2822124c85d049211bc45485b70ada135c26286f70ce614b43f64611856a0adc3d9846d116914b645485b7093a21e417581710c121c1c3a58601177e181c2df85cd116a0b0441082b7047e258c11189eb0936243c06544c591a61d1430486010c0e17341608821093f08fc130446f90f211c2124c85d10f221dc3b6845d093e092417587ed08de22a4238c923031911be2b684d70ce61cec37b86fb074a234c38f88f50312195a124c49d10f2059c0bb8171115216dc2b684d716d21c1446986f911aa1c6c5ba86730b0e09243f6846f0bde22d415b871108e215542b08845093617541df825d0b69127e42e88790a5614e429e88b50fda0adc17581710e2211c60ba8219029a0764026806485d7086443c82eb0e2200ec4ff42eb92ea2e644a342c79746065409f871084ef00d4404418d82ee13ec0c689188497116454741ed92ea050c5af89ee836f140c4ae418d8b6205dc27d8b9a831314f41008588830f13bc58140358b0a17f40c383290312063401a81b70f7607b43e784eb100a26ca0f6c1b7065211ac2fe84b9064e07b43e483f504670eec4e08233081628c20f6c09703d908ce47883f50776270451883d3082a12b418c8af511dd07b62b685b70c3e1f542e087c70f7e1d5c3e2839f07de10b41258a65121a14bc2a0853f08b211743dc86a50d3608cc23e8a5b03da0ad43cb42338dd21bac37788d31192235433783c7139e162c2d08b47058d07b616080f3135906de1cf87cd09c206dc4738bd4836f1f343df87570f8a06dc20f8bd501fb13841cf83ef0b8214e42f389a10e7a1cfc3a0845d0d7219bc378858708fa15ac2b880fd163906de3e681b70f9e13841cf83ef08d617f411986b906520fd41dd81ed14420f4a119c7cd09c20e7c1f7832908d617f438f88f107ea0eec4d281ed0c3e0f4c18f84c5136e1f5417b8023066a14e43688af5063a1adc2c685b506ba1be40fe827683db0fd459641b78f922b145ea403583da06dc0c68189030e0ca423585fd0d8218445e584b9006a08cc5bc4035805613742b685b7073e0fbc04b884d05d6236c2428b2105fa127c4be8b1907922c9c4a0858b0b3a0e2429681db0c0228342388035067a196c05c48db812e21ac489859d076e23a41f7809705d6291c01584dd0ada16dc1cf842d04962994297853f079a24340f286a50d8e0bfc22e869b00020b1c0858b80909b00ac26e856d073e0fbc36c86d70cb2232c33786ed1282162c0fe81db109a21ac46d80f701fa190c344861f041a150445148db920e23a2426c48505fa0cf44e584a6893f1c7438f88c90df21ae424f8bb08c23061c26e81b70c211c2e23880b88d83061c26e81b7031a236c38586118a0223c4280861f0c221b042d882f504c20b6c5d146c18a020fbc194896f109a0b9436086a310621c8c2958a648e1713741f7870b122a20dc3b3886b11e2187c44288a304962994160854112ea1f9c37282191745245626e8329122a1c2e26e839f11ce1c2a48ac4b9064e11ac2fe8bcb0ada16dc442809712260ecc2ce85a1097e1c1c3a5860108ae16ec1f24913957623a246dc18709ba15b42db81b7073e0ca436986d911a61d143378b69098612fc4a0858b063e120c2cd852b03fa18043018457058225d413085b307ca213437285bb17452136280896f05de12ba34ac4830b42236c25941b7836e213430f887d0d2921360db884d11d3187c451484d83da06dc0c38167031a1c2e270839f07de0ca423585fd0b6e15b45b487050e16234c46486f90d761c6c4a0849f17962de224fc48509c2025c17e82eb164e0cf44bf802d071200c4094849e8a1f2e840324233873e221c44284dd11cd06de0db818d0b82061c194817102ea0e7c1f7846b0bfa1eec0f68bcb0b6e15b4473888510da20dc3b3886b085a092c532890d0a5614bc29f85410fce0864372814d00ca019c0268a0d03b20b0c1518158836f06340c3817107de14043dd81ed11e208cc1c287611056219453286c50a5615040aa87e1096e) (ReplayFast.packedGroup 6 0x20b4121807b02f6001c24c85df0b6907c60f8827b113a137c44f427b89b6138c45341f18f9a1f4426b87ce81b70f4c06d83d680f706ac001882d055a090c467807b028e124c0f8827b062a001c2a988e303ad09ee249814707a612d42258553000d01ee46781ab000620b41568bab00f60f4c22580db0dea001a03dc1ab055a090c001831d06f60de41be899d03aa045403d80e104f616d2467c1ab000620b415685830896014c1e9837b109b08440ea48299052138c27388569053227c272885a861714e4255417b8616112c1e94117821e045c0bd882900c9211601282ee907308ec129482d855a03242f087c1127120860448a048407082c101860890230b3414047f78ada28ca3f9c2fd0ccd1eee216870a8f4b10b41e6474f845e2ed23a6c547025a1a1239cc05103b107a630281e90c010cfe19f88ec8e67151c17e8adc8e63232446a8b4e8e170a6c2a381370da91bd62ef87308dab171c4ee88d90bd916be0d481ce851708fc1dd89c11462253c2f088ef08160a2c08c85ae8da729dc1b383650bc504be2828812824304bc09086328d83090c24b813f13c51afe1ea8bad17551a6e3ea82630f2511ce2db84728d130ad45604667825a199a125c2e904950cc627c83308cdb0fb4512466789ce24821ccc38b0731196e1c688108caf0e1c46746118b6e23f2304c38b1419092e1c5824a8b5f16bc39945fb87da1b52199c4df11f502ce19980b28b9f0b9c4ec45cb8f4a2a9a2c1c2430fed06de0db896e8a9b13bc5ad452d8532275215dc2bb1579147e2e28ab28a33173c55c4205846a0812237c21b08dd143e26c898a899b140c5c844c58b9629aa252c2b511c910ce0168838884b18a45b843bf949e1f4a1c7caa115ad0e0e0518aac86d721e4422405586fa015219ec15910410c5e1568a7b01c9072e4408005039509d61da83b7000209d215cc117030109d635986c706422a42132c30f07ad07b637e85ec8397220400386de838f0eec44541c5890a13642514019809a009400c81c7038a072c142807f0706036406541ad84720acc1298083017102ee15a854c81030a4c04082cb10410206146829b05c608643f6401f8b0a17f401a8a4f0fa609dc43c81ad1142007c41082cb047e07b44ba826113d60994454806502ce1ecc38880f9011e002c0aa8b8f04d2135442e83ef073e020405d88b50b8220b210ac4350e7102ee15385d7050a25842fd4081873e15b42db88770eda14ac4a0871b0e3e1c9446986f1097e2cc421288bd08fa168c2d08457137e10d42178081116a222c05d836b0aa102d60db8710803f007c2e6803504ee293c3e981ad114211ac2c285fd03da22a410a85b70ada29340b3817502e21d3c3a686bb0de219b4337820d04d221741f7839f09ba2cc44a084bf016a14ac241833d05ee12d2134c8790a06019412ec22512d1007e13b8035149e1f4c0d688a108d616142fe81ed042a05c400f820d82aa1c4200fc035149e1f4c2358277035a22842fe858503da08540ba887900ca00d452787d308d609dc0d688a10bfa16140f6821502e2059c454856d0b6e117443b876d1086019c112824903361354281885d073e007c24184bf11a61c1c38d874b1282162c53186430d12285c106401f8bfa11ac01a827710f2293c3e981ad114208942c281ed042a05c4124819b0a061c44005825d10ba0e7c26a806702ce22a42b685b708ba08bc2e688770eda210c00f83bb063216d425a852b0a3e250438d871f11a61d1425f8a1d14c61684245848d0c9e2834318836d010e020442282690baa196a00fc035149e1f4c2358277035a22842fe858503da08540b88457044a09240cd8503136e1c4442e839f07de13540338175115216dc43c88770eda210c445840107ca0ecc1df8275096a0bdc00f831712ee0e3c42286d30dae01fc28a87450dda03cc46e8a6308fa1ecc2198a0c84eb0fbc43b876d108614ac2a88a651169092601c8710842b22a4117826710f216142fe8215048225d40a18493058227bc08d8a2b044a06743a881930c5e01c44a6828d05260a3c45a87ed0aba076210ac8790e22055412d89ef04c201942d882490429096e1128a08842b055410a82d103f6064c00d84b50a4206d42ae862c849305542c1857d042a146c0c9801b096907b643c8177091e11c427781ed05aa13343888b5b0b021fcc28d84b6835b21dc3b6884304920ca41cf84e104b60ae425c8177093e208413a87ed043206b213ac53d026e117422c84e1073e0fbc117828f098a143c2c3858d0ae2082458e8a0d0d6e09d417d86f909121292287c7270e3a1a4c37c824f094612ac0438489178113162e6853d0ad6121c52481a30a321bda13ac53d026e138435f86b70d261be41278a490956021c5e041ad86520e7c27082b902ee0fbc24e887908d616142fe84c510421734117850f0e2209044ba8497027e251c16089ef05a2046c017807100ea06740d6858109a60c7c19d86b503d609d44a680bb051a0a4c14881d9116a1ecc2fb80e08a1f05dc270839f07de21e40a6846f032627bc032802f0036005c00a82610b6216cc33384d3063e0f7c19d83d70d7e222c32280970e162ef215cc49d10f21614454850d0e760b543f68219058e05c4287871084b70924270839f065212742c285fd04b61d34336866f057222a4286856d0e7618242c587ed03fa)) (q (ReplayFast.packedGroup 6 0x7e602981cf07020084072418d83f216dc45482630fa605dc2cb85950b321a3c45a818d061a21741d588a107ee025c1f683c905fa1b7436c869311962ed43f68219058e135427a81d709410fde0fc85b71152098c3e981770d1e22d424a818d061a0eac45082450b2a166444581c707e211941fb87430e7a1a4c37d824f176a04743f68219058e064c26a84f503ae2ce4250801705ee029c22383d2892b0a4c2c144658106023c48187b2831b07e434788b50b2e164c44b869b067a0a4c0c68097085a0fac4fe418d806a07e434788b5112e1a6c19e82930b6e22a413187d302ee091444581c707ee1d0c34984650106023c3d9801f115e13d42bd8227031a0eac36286be88cb09144ee801f023a22bc27a8b4087ef071c44585b7115205dc45a89f512a6107c1fb88a103ae24bc27a8227058e1fb21fbcb0b075713bc1d5430d82ee13ec1fb832508ca133c24a849706d60c34388468f8c461a3a37ac01b0bc6064a362c17709ea089c1d58195058e2e8c0b2849716511a6e0fc85b71152098c3e98177093d1a3e0fc889703f20f4431088ae87ab0f4c01183d48bc700d449144c7888211241b54395919612820fcc39507ce098c2db84c70f9e0fd41fc88871126025c0fc80350b6e165c2c9842d13fa0a7414987af13d60cf2263c39507f2131c27c8b590729160e24f833c8ab313842a6c53915bd131e01a861f072a0f9c13185970b261f2c3ea83f50f92025c21689fd051a0a74149829b0f2e1ef43dc849f059605fc46e89ac8757123c2a681b7032d0e5631485b7072a0eac5be44558b062aea1d5c5b7072a0f444494395872a098c1d543db87d60fb442a43958c520e521e8c245003d0e56122826316ae0e521d5cb570c4e1f421cac01f0f950e4e3e78b2b11390a2e1fa849f0596131c14543918ba617541b5438580421c421afc59506bd0d8627184a286bf14f42718a34842300d4108430d861a0eac1a3435980462bd218ec8a910ba25ac450422991161ecc22688b483c3113422084490f4d03ee4548507114d00d643c80350c3e21f2031c56b0ca901861d280fa80ab021c0498000806b21e42ac84550b82078403183db07220e4c4e08865006a2cac436822906c100d61c88393138221942e081e1006a0a3403183db00c20fec428822910da140418d852b0a821f840a782190d1212dc02a81d886370e7c26e842d141508a629c835e83c3018c1ed882b0ec20e441c2839310e208a427c886d0c3216f4440862910d227041fd88650f0a214421680fc806b00d403181e110da054c28083db0ab2170418e887106b20e542f18a1d0e9223542f4852b096e0f444cd831a8bc7018c38b85fd0bca0b044ba823912160b7c5e286d283c30f6c18e88710ab215b42db85c1006a14e44a9873711a61d145b481e1143900d601a85598c32220201ac3db0f0a00d422a406380c61f1a1cac0630f8e0d8e0a98acc86c3266c428431d80c61f1c0bb84f913e5018e0318878859b14fc21d85ee84f715042f4416f969205ba031c06304f506060a4815d05e5018e166818104721864440861f10fa1704314886903060f6c1c8836106c60d641ca87e1040e150418e82d905420ac42f187a7086a17bc39f866f00c621b42718b3b15ce2b6c4388483073e1564265406387b608a4031887109aa23ca18ec90b14f2008418e8b550d890c7608e83db07220e544368161174a043c08a8a3c8303187c43e8183051a242c53c8021063a1f840c0829702c20cf4300c10f093d16fe17e8539078a160e4a485e6859b0b34599422989d608a22acc4f710a11156314886887b721d4313887886f7053439c436d8146207a109c2b314dd0606146829b0ffa29e44858b550425018e11480630b7a08e4130818109260f6c2da435f885a24ac287431d92160b360ab81450d8909ee3fe82630f09090e0a5890a84530e441ca845484270084362417b892605ea0d5c53d0ce6135c519417b828623da0b9c98309c21bec38f839f0b0d02b627b8a0e80f702b415681ab0eba0c740b9817b06be15f403d41e78fee2dd20bdc2130ab2075203dc2cb03560ab418e8211039e05140878173070201ec00181fb11ba292a0b9c003105a0ab4165858282c7138c09983050615036e34788c511961cf44b340ad80f60c740d58003105a0ab410881cf028a036c1658583015a0e04072411783ce077c0c840db855a000c41681ab042205cc18e81cf028a058c0bd807b022e090c3a3827b0206237416681fb0452160c2b385bf06da0dec06d8b631001036e06d87d706fb007c3ba40db839e04740ea852b06fa1d4c3c587950f0e1df4271842d172a179c39b873d0e8a1bec52480db04061654300437d84c609de13b880c84f7000c416837d04f606ac156831d0422073c0a2880b13ca1a6a360c8d30e8a23d4526831f14010df60d5831d055a21321bdc8070fa2098c3c7425784c61e22107c0970f2105ce0b986c080f70ab4001882d0596160c029807b041e279206dc1d5039e14ac08e84a280f706ac1568281000620b42c18053045216ac03d824304ae08440ea8163127a0dec1f880da83af22844578539116905ee0a3817b03ad01ee1dd83f500f50de62c2882909c21f320bdc55302f50c76001882d00a6013c00385df0e5d09ee2b08555000d058e0ea855902c5095e0a2825682f7157c003407b8006) (q (ReplayFast.packedGroup 6 0xe2423d4939814a1c8a23dc47b160a0cea1eac3d307aa0bba155c23b0556267a1e4cbaf079124561fa83bb15ed233e12c8251047a0e0a43ac547138912b61e984ad0b69203e18a83d281430284390452784aa0eec428449b805a00ac26041198a4e046424d42bd857a0e12303c7cf123e2b422a7c54f105d022629c83ed0b7e10dc044453b860614ec48a401986ba0062009c08d002500c6103803087732a641dc42758b2e09d22d3c60710e90c0604085a680270c04009434b8b6e0d2a18bc035062d1cee26b873a8f4f0a4c5cf46d585261b523b0c4ef0ec1157e159891e86f30ca41bc44b18b420f2a230c4370a8a179a0dbc4b1105e157c2a98004832f14040a98197101e233c0db409582a6242a044c3ed05fa13845a684a10112025455442ed823a0c2a173c5d30baa1e9a0f3c2e705da128209cc461149900c626f81e68027011409c8031002628da49bc017032524ce10b8649032924ae2848217125605d40ca492b8a12085c4b48064924b192412c492382ea0192490c9750e21203e40781968617138418549198a720bf42f4873d0dae1bec5a6491595120f2a489c157028a1c42185c2fd0a722b94185490f8292057400442e985d20bb425e49038ada135c5c548fd8a822cda0f3c12d0a7a079a324c6490fa521963cb81510de5101e0a98864818f101c1db80c691e723cc0a5814102a21b3a479c7b902ae23ca47dc149127d23a647487b491ef25443d948f3828a1b42474c09f0e45220617e88810bcd239e48f8b8d0e55239600b80a88bf70e7c2fd48e3813e002246ec23b05051fde17682e7095220da1dcc6390c121b343fb423184620ee439448db8ace1e341988774885710ac1ce847c91b31244258400180021b9a467c5b104a9232e12c891f17710f2612a81530791220639e86fb0dae2c541e2487d93361e8a045c08b1561181e1c6838b0c0d06ae2b681aa90f314e427185e70dfa2d0a189c313096d0d2e2b6834a90eb196c58f860290e3022c502486d863e1302434c5cd0679129e09984a6872b1b642cd8394894f0c14253486582ba2a4a428cbab004a0f5a1a5c8d30e8a12fc2cd8a4c85d72284281834b05d62ada426c48509b62b8a402c10903491f760a08bc68fb305040a888308f8f15cc30446dd82ba052439542b983de0ae2358c4eb0fb119260a081510e210f2612a815117550e1648f8253070a09420c6c4970791061e2d88177031a061a19cc4490671153e01184b286730014003872082df0c8c19c40b5805605ba040c081016a1e42186c2a506790a2e3ae871102fa098210ac31902b612d205ac0810c3202d4040861f0c4e18a42a7828b07ea1e3c10a879285170204313828b0f1d08563c587890f0e287c10a87808517153c30c861f0b7a135427c8649051602043ca878b061a1dd2145c62901021e2430f80810a9e192414981590b7a287c30c86290f161e0414582150f0d19260408792861b0c342dcc539167d153e30c862709d626cc514880486d7153c1b544bb82aa050c38844958abe154c1b5421b88de086c49d8710879305f426742eb82e224ca126c7dd062908561f483c8841b2ba42f4418d89de06da05ac7950b6e1e32040c18d0dba22dc30e86dd112e16e4454818d116e09141df85970b2a164c30d8615115e22d404080b51142075c26b8ba50bd209343a1873d0cd21b5c37d8abb0942083442e83ef0975083617b86dd0b72222c12283bf031a22dc30a88b50b26020430d88af11522e9409b87ed049a047416989750e22002c194803b05d605d40328067009a009c05087b301f2246c1b980490c920c1a05ac6dd048a0efc0c688b70c2a22d4040889705a6165c2c980b510ba0fbc106888b012e10b44fe420d8c2a22d430d88af0776225c1698975016a21741f7839f0e220c6410687b3092a02842ec85db0f8e0f62106c59301f2085205ac975016a05d410682688b73063436e88b70b72187444b45b98dba09141df818d116e0b4c415817704c216b430d87850eba16cc25c84710b7221743588323114222bc270839f07de16542c98615116a075c1e48ba915be2cd444587b30ace0bdc050861307ba0f5a415c17712ea02d41d545558aaa0daa3c2c0810d2f185445a44bb9152228442e84d9116a164c45781d70a1a0e7c5d28bb3136a2b7c08e873d03fa12ec0cd86b91635125642e8897073e0eec41589750b261c440aa80a10f0a107c221844b0bd60dac3a084910de212d423a851b0d2d020614e8081092a1ecc0ba8598905b16c40bb84cf17462d920c3c17716ca061a415c31915ea16d424982ee8ffb0a443da415f800a057a3fbc3a908e90c5618c8315000e0bba186c59506191f8618a855f096d1f1e225836a8f0b0f6418c875d151a16d23aec2410e21115621684548dbb18643ae86dd031a165c2c986290e721e14447809707d610b44fe8293067a0a7434787b68f0b206c5e5475d8c321d723b0c48f029e12ca3aec18d0c3e22e239cc6290c32226a397c52b15bd1b7630c818d130902be05783368d8b14a408d407b87762c2a01ac03500f511c601a8470817700d405d46bf806a2e1234dc03516a11a3e01a89ea8b3300d446e4217806a085a2bdc0351359001601a8004800f00d40034465806a27ba1fbc035126d019601a80648793165c2c9842d0b7d0e063f8829b11710c3609885390945) (ReplayFast.packedGroup 6 0xca41ed84e112ee00dc34c831f0a1600c4552450b88c21eac4bb881f0df61c7c54f8497021e05142698ad30ace2312230c51f0f5505be19483db0a72179c21c87ab0cbe0a34213846105fa1d94419886709c2143c4c184a1155604742d086a501121ab436c86590a1605ba28fc9cd04a208f454f450b865200bc01b87cb12ee13e4400819b0432262a261c5b90a3d110630c88f10a160fd4595862912290dd614e89d2855b0fac212427f88921104543427d852a130a13cc48f09d612ca06cc7eb056a027c471896912390066156837506fe014406c821103f2076413c81a904fe09f400c806481d71174075847692bb189c2dd88a6918b081c2c4482d8872026c14e84b9049e1a4446288d70e7a16764dd85ec8973167c2d289b8872b10b427082fd0a720e542ce85a11355046625c811883e712e40f940fb905a03ea355c6ab01f525664cb80fa8d631ac407d4187830e03ea415c82b01f524c649880fa85170a2c07d47618ec203ea0c6c18d01f502b605680fa857312e415c494b942a03ea496cb5701f522b659480fa87570eac07d447188e203ea264c4c901f50cc619880fa86830d0407d4835906a03ea455cb5d01f522a650780fa914f289c07d489d943e03ea449c9b301f5221e51680fa90df269c07d4859944603ea0bfc17f01f505f60be80fa864b0c9407d4497892e03ea0bbc17701f513ae27580fa89eb13d407d44ef89de03ea27cc4f901f513ee27d80fa89ef13dc07d44ed89da03ea279c4f301f515fe25c857e89a7134c07d44cf899e03ea265c4cb01f515f625c857c891f123c07d450d89721432193c4b9064d13a627480fa89e313c407d4511897214421cac2fd07d210b42df839507890b3e11d82a1059d09ee2e3827a81f703ec56a88a881f703ec454483b859608fc141420b874a082c2c6481d885a24b23f4c2b714d91f3e2f182e28f5f267436140d581aa20422e2c5c512b91e3614d87698a822562384c2410b6903ee3c68709114e03ec00f8619115907562cc88110352035c0ea4231810208c2211c5c50846179a3a3c541107909ee14b827a8e6708ec3a347098c4e22a22a7c25904a216c42a746078df20d7a28cc0a504b10f2621789a881f703ec4544393971e01920f8c12d13ad03ee30c88ad0c52224c1c98887047203ec129861f0c4e2df445585c10792181c568818316aa1e3444e81f107d614e456143c9819e0e4c11c80fb13290e4e11c80fb04a2094c0108083023a21bc41d8769133e1ebc4bc87090f1a1fa4084891f16aa043c3e7889d15aa187c24f88ab13ae207207dcad5051a03ec44382a105620acc157881d0f5e22ac3f485c7085e0f2431388a707260fec42c8ac90f190e4e0c185bd14a60e4c26a885907d21cca1e4c5c710761da43e783c90b7a18645be84d5115a23ac103854115b608342b887370ad607ac3a285190cae24fe162894a87931f3c31388a707f6216449f89f281f70acc14688ab13de0fd43c6881b10b2060c11c85bd072603ec4e583c90f5d27be455828d0f9e0a8415882af103a1ebc3f4878d086a171c437883b0ed22df410385490a821cdc39e873f17521d1437d866f10b2204c26a84ff0c3216342c4889d115a0e941ce85710ad62b8c1af8a450c1224142d080c1081125e60ab81450e110386156881101c1158646a86f9025a15824b8c53909c21282420c6f911aa25c2416c48f12f1018e2e681a300c5202e040822f0b9a1ca23fec155171d1aae27a882d132d152621a89ee83db07b442644c38b9a09bc4a680bd017e21020f6c54703d90dce1b989fb0ff90dce40582990f350c1e18381a70d061aaa177c007000a0bbc17983d2838715240e18373095505ae2b7816b098528162de84eb09fe0c9c11949ff8872179c3a0809111ae0f3248bc11d026e245c0cd49299252093a4fbc6fd109926ae4d585e693e70e7c56d49ef8a820a7c2f745c38b8614cc2f346c98d521b224f6c8c911aa28421c1c3830f5127ae01a87768c0b0b1413780ef0c090ce6220833891030acc48545698a8e220225ec569097920461568599035220424f2c50113ed278e161826d03c6180a4eec41f05ee27661fa8b2493af03e421a82950a8e171c2f687430cd21a1c02188d103ff067c0ff81c093ab234c3a2862511ea28745268167063e0b0422b8b9692cf187c3f648d991e6242a2b0c54712cd044e087811304c1154e2a988d88aab15842aa49cb8a722ea24e2c37f0ac9270e26a88f0937f0fd444149b78a0223c20e2c137038926b609b8ba4933b04ec5a248239046128a28fc5390a3d25261cb8586842f0ebc10b451f87da0bf4270851f0942166c2d0865f1292022215ec8090fa61ecc11c82bc93171f9442a88910a4b04dc4c141f38a4a07cc2bf43c7876a0f1a08fc11f02d208124b5c42f01a1085e10b896a882f105c065495592aa032a4bfc09f0dbd25de47387ca92df29a42e0887a92db08d40d0894c92d700f403f48fb834615cc32a431391f62904189871092d300240a287ea92c3170432f494b8b9a02f422e894b16a5203e2d585d30baa203a4afc0a50e21152e11f8153138514de2a585370d8d257621383b513f90f2605183c8929f04dc43a4947814a1caa25ec48b097924fe49f87cf09ce216249fc4dd09be1f0a49ecb09149902a65e180a89277059c312402d805a00a419d447b870e))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc439886b07b614e42c98b93152d015e097884f0816015c1f7878280af21dc1fa80570c5a21ec3c180590f8a119c2de405990ee0fd402b812f109e00dc02c84d50b790166097884f10ee18b443d8389070e165419d4057825e213c43b838d051a1e0c27883f5125a1f1401b812f109e102c43b84c30ff61e0c1f7835506a60d3c02d805900ae0e2c11c85bd133e13542e580f908f50e3643b835506a60d3c02d805900ae0e3454a84f109d61532278c8770b6e16421c6c12f109e21dc1c6887309e216dc30b887e89e321dc278854c871b164c316887b071a0e1c2ac454d91e221da278c5930c5a21ec1c6838709aa13c42a68872882713dc2de412f882621dc1ff8a530f8a19dc34a886b09b60f6c09788728d2b28a443b4677913a21da209c8770c3221fc2db889c8817141c43b43d38816104c1e9467187762be21edc62d10f60e341c4838707b518b630f88768bf30a542fc462b89c22462314c61912b9188e2e689e28c0b1734302461d85ae2552306c29b129d119e23384f882d7137c0b545258a7a14921b9c26706e512062db88b688d711ac316440188d61002083c46b020d114e2358452889f11ac227446988d611a2228c46b08a102262408088820b0414044443f887e022221ec43d01110fc61f88088875b0eb40444447888e02222efc62b011111fe23f8088888b111404445bb8c3a0222081c103011116be311808887fb0ff4044459d864a133a2cac38b071a1ad43a28bbf0b210fe61fc80888b23186443f450b95321864374887f0e8a25ba283c6290111130e43b82450f06189c30c887310fe18a400f808888cf0e341c4838709aa141c280887310d60f6e29c84851619095e1fa880e81db1ebc0764233855e29e20d7c1af0bbe20ea04ac2a30b3208442d7408981121f2c44b809504ae200205ac9c70169022604488968257164405d408984661e24095850b1336189c30c8855112a226c10c87db1122022444183db084b13e447843db864e2452119c12b112e086411987ab025606e428580950c4e18644008895113605d40bb8ad90b321a3c1718819058211941498a2b009e1d2446a846684671e2444b899b0c4e18644558855064e225444d8233110624544df8b2a8467142c2e0856d09ba04ac04a82191002023c14e80810466219c41987650872130c5c489ed112216843828a850fb5091e15782428467060c09582330a4e2002119c897048e220c1f3892d07b60c9c30c82331229091e1f388970136142c21c829d1656224428584250a7217bc39e86d70df6091c1e5c2fd079616844b8452783720abc46c44678256142c4b08953112214ac4fc41d1829e0742230c22f0526171c07280dd083e19c2095c12b1002025444b442791aa232414f84390b390936281863c8257142c3f2829b112e09340958427112204dc44888950f12142c13186190f96226c332892c884f225c3c4826316561f2a095c8970b7604aa123c3db10a904ae1f387e5049a225444b87890a1604ac44883db10aa11841fa8883084e025c17e86ff176a235c1234461912a215427081370a16150414d80da8257225c1fd8897049a215409583f50c320d8e1ef86b08257225c1f3850b0fca093444a85410f120a6c04084dd06c6047409587cb0e72254c2b68b370e6e1cf40fe89bf11a61b5c0ca80970d2a2a121b1c897112a13741f3850b0a821e2414d89bf012e20b439687390f56206459b868f040e1f2a126c627112d045e0bb822713c2119435540f18526230a05ac63b049d025604a87888153030406840958a1602d444180a91122025444983e701e20a8415881590f562ad417b86dd04f1025604a850b0e7210942b684df01e20a3415787e50a82081c57540f1815222445aa8a790db2242a054c095016a220c285849d01521ce42e080f1084a0224018853910aa1f9408b87ab0872179c39b83fb13a9045e49380cf14fa1182078c50b051a0ac415787ab0fca10e40f640a98a1602d44418425093a1ce4044889d10a9025605a87cb022e03c4448850102a602541b182df015103c63e58619016a266c07841178562239a078c89b093a220c28588550c4e022444a40b5816a093444886191136109407880310fca08e41578253124e251a078c50b0a7217043b288670f96045c14682af1206254c5d287e50412080439b812711a61d143128a1d149a05b40788b48822f247c34c40b5816a1f9411c8467055e249a05ac23907ea24b43e585bd09e22254103824d112204b427b8855006e142c29c84d510ce119c08485270ac219dc38e87490e7206443a385890b8224bc43a81670746045c39b85a30b2a127c05a81eb0c0a0562293c50b051a0a7c4cf87aa88cf0fd42de84f7049a251c293424d87ea281444983bb14520c9c4e08467047218342da824d0926251c1eb4709825a250a285c50b112d1b66010872a8d331cac3ee85188cb321145dd45f992da09f22dfc5f905c516e62ad81431515147e4ac893b04c10fde24b8708837f0fdc14241bd837e06f42c4450b8c3e2262148c291049d109e0dc8539093a262c1edc78904c6266c3e5416f87f61b0444e408985fa138429c87651066219c2e0832907b6142c250816f0b421cf42df86d7084e0222285c32907b6170429c82fd13fe1eac3b288671066130c146850b10022d84149868f0679142e37f86bb0f56) (ReplayFast.packedGroup 6 0x8bc09b828f041e23342924005812a0cf42c281770f22086408b84fb09de2174450807108ca048c4ac88090b661d740a681930686005c00a800503b20a3415b82b5116a075c0cf400580e211944ac875d043205dc0a68193002a005c2c28117068613bc4508123101216cc27d885d012a0cf43c8852b011222d423d8293019a001415a819f8f662ea4078873d033e222c1eb847f07b1067e1f68bb0800b14ac0e7852101e2001439e837f0efe1b5c37d80e31116083c1e584390f6502260bb812300f316bc30a8075803e22da038c585022e13bc10c817700be11bc3ae826105a61c4410d813f092e280c03a807100f2160426983e107c60f7c0cf80890aaa17c42fb833b083902262b1846b06fe02220cfc2d903b106664508585116a075c25186fd01e1045e10c8177058d039e3e98177115e13d4073821d058d039e3e988af09ea05dc49987ed0fa622bc27a81770f221db442188090102039c04a8117044e0cf442e8199032a2e8c355822f005e00fc16082d300ce22dc147811d0776177c25d871107de228408a818d10de22b418f8567033e093c0418850833f1734345869103d61d1435d894d0c16067c0d1860907320bec19b40e79012020445784f502ee1e443b6888b041e025408b8227067a21740cc819517461aac147822f07da00bc08e803f05820b4c1278067116e1a2c34885cd03d61d14346826f04da02e4073819f03460e1c38c85770c0503562d880d50eb9093615e88b4804f0c640aa8026848f09ac2cf82708423177416b823f05060a1420b81f983e6184c1d885d912e5007600e873483ab17045c1416f845e05ba0e5c42d0d3d07261178290837f0d9c1b2835b08a60bba0d7c5df115d06a621c89ec82df0a3c5db40e190120cf445a81d70e5902863bd877313d6028206ec7bd0f2e0aac3e440d785422bba06ac155049901b623b806d08e90326052835a813305bc39b409582ee127a00cc5e505260a741c0882500321eda03fcb5512fe1b7c0ae89cc80a7026418284b1094d00d62e18a830bce166c25084a70606106200cc2a3035e0a8c00c8211012a035401a81cb0bc20324070804f00a21f040df4035806a014c36f802103f2005c0ec81a906ee01fc0324095803200d418b881101ae1e5404a86df02ae05344c2880c803300641bf87a10395006600c82a30422091a00cc2cb00320a8c14081c901b90066064801903950376151821103aa037200cc03500321b7a06ec03501ba008436f4247806a29ec0ec4213934620320fac4af042622e40fa88bf0e2d084e25e821283eb1edc0fa824709e31ce445b44c388ca27c4032424789e2130c12387f089e32dcc45b44c38f2a15045d48861133622da25ec2b3123e22fc28c86de895f0ac448f88bf12fe273221fc29711850f0e21f8401081909f64a088f9145502fe3a281eb052e170429e812d040e138c56d8ae70e9a0d7c5578a83038612ac57585a30b4201ac531800f0c0a196c1e1827d017e10a42ff840888cf07ac23340bf817e030420c447b86ba0da42b1443d820a01921cdc2630f0d00362e3828f0a7a04dc39689b50d0a00341cd83a3078503461de843d1175021605f808501a103b611c85b4800f187c003405780ae03b2233c0570bf1112602b8a5883e3015c0f8427d80ae09f220dc0570a6d106602b88c6850f015c143427580ae09d2205c057118103f602b80fc87b7015c59143c380ae2cba1c8c05715f50e3e02b83c2871b015c482435780ae0d5a1c5c0570d490e2602b86c6870f015c31c435580ae193a02ec05700b90c5602b864285cf015c361427f80ae18fa12bc05711a1083e107888a800f095c40480fb0722001c3e9815502860d6a12bca41000f187c003415f84c61dca003c0070fa6057c07dc2630f21001e00385d50c3e15444bd80fb064e17442ea85ab0b5e100423483e482bf220448840a7877e1de2003c5d50ba616a418a80a702be12d42fa8007121627420afc5d30baa0c540af827f04ae0b9c19cc14906b50b9e05380071011095e13f844904ad09fe30f839082bf17542e985ab0042001422483d8814f174c2ea83150b5616a40af84af0966256c2f98153014e0f620afc5d30baa0c542d585a902be12d42ad85f50be600141ec8993014f029c4e8415f89fa05540a181531312174c0af844504fe007c19c415f8ba6175418a85ab07b21c3c053c15f019e029a003c5d30baa0c54122800683c30d543c8415f8ba6175418a824503c2001e003815f077e1e420f0c5d30baa0c542d581e107b216a41c382e70ab616e425a80210de50e1e2e985d5062a16a41c385f1095d0e1e2e985d5062a16ac0f083d90b52057c1c3855109690e1e0a1852286ab09141df415f8ba6175418a83c1048a1404275815f04c6295c22489d886a714ac3ad415f8ba6175418a800706720d4a003c5d50ba616a425784b30ab61574003815e86a7187c310851100f61e1a06cc77707d6033c54d87e7048a0e3c30f86270fde036429c834f89c62b0a19dc419083616d2097c56f0402162a02dc46300ae1b8c37086af0d4a0c8425e40598ffa002202bc87700ae218c316887b00b2213c02d840b085a0fa4285405b8816165c2c98059109e130c3fd862d10f6015c431842d07d22a6437588c911aa26f42f58083051a29e202cc99900ae218c316887b081610b426a850509fe)) (q (ReplayFast.packedGroup 6 0x1cf408e89210cd21b5c06287b30b321afc171833d056a1fb403a8392818b10b41f580970782033c07c80ab14be00e449140a981aa1fb2038c62100e101e603e806480eb08bc26a850909fa2174450848505fa0312038c61500af01c43c84015899a1c42009c7d3000a02c40cf88090026222c107801504c21e440ce805680e301d4457405790120b2c19e822f05a6119416088b5052601c442e83ed00f202a4450848509b20bf4494811d00ae0652054c4fd0bbe065408e87a680f322d445b85cd115e089c515862b0fda1d2445088d50352053c2f487b30a561292038c2cb067a202445a829308ca019c169800d13c200f426a8503115e064c0eb811d0331009626c860c802b067c0098809041e222c3e980b1000a1e442d8822d047e09043ae833d1746196426a802510ba0fb4054846500e2015c25d84fd032612d4457802f002e005408381b900f214ac19e8809116a03c43a18645017203cc17182bf01be03341ae83690ac9041e3e980b104821d7432c8005033e2024009888b041e08b411f833d174600943c8885d07da1354054846500e2015c2d884bb096a14ac0c98015002e00bc24e800b01021db442187ed0aba22d42e38293020e1b542f689b90e821cdc2d083b70d1a234c09e80b900ca042c07984bf05c6159c0e681fa820f10b421c87b302060ad407240578a1a188445a8057085a177a06ac2b50f6503161478137125102a611f833d0eba08b40e8846f04b622843f6811d090a0bf4147892880e3107c3c8888b041e009442e83ed064e09043ae86591746002c11f833d045a16c43b6884300e222d42e3829300ae12ec27e8193096a00bc29586d50bda26e43a1873d076a0edc32286d701720f3407982f905c602a43f689c5024a145420c40a9892a0ad44c6840c80af0a4c2e3885d09aa1db442188a10a1a121438582fd0b0a0c0456e8929076a0edc299854500ad01c61078025064e16cc2d7840107860f9430a8468804b1d745d1823f067a035401d85091142064c457814d02de1fb2009c19f0fa602c40028791018a22d40e2801304c209043ae865900e216fc22681070889004e3c881c51012004c01e819304c216cc120875d108a008457f4013916a019c1e087910eda210c42e81d31142121426c849f04c20cf4116875d08de096c01287ed023a01c4147841f0b7e131c114861501e6145404788b7049e24a4009869105f60b0c162864101520e320e9c26103a31d7425d825a838b22d40cec5af0c420672009c08f045e121409b84d9049e004c233868a833b0b4c095c8b7003e22ba062c19f10121f4c0588005018a1fb40e982c108ca0b4c165833d045e0a4c118812b027f0b4c45b85c105960cf416085e505b2177c45781c50ea21d2431788d504da17a40ce852b03a2075a095c7ed0bca07cc21a87b3056a0404027846b01ca148c163813f025507ce3f6846f00ce07ca118c2cb05a61fb4232846f00ce0b0420f81f3867a0a4c11788b70b821d742f280810eda273c39b81eb0e8a181413686230c06145c02e8681100a1b4a0e9c0c50fda20243c8849f067a171c14982610b5a16cc3ae82c7029a13540c9802f002e006c00a803b00e20f5c42e83e708fe0f7411888b70c26186c2b381f3115e074c1cf872e846317942fe821d0f660ad4225844306f60dac235421d811e0382062c0c5043a2282113c93504f508760dc85e510120eec24f84bb067a06540c984fd115e150407887370e8a07144908261002e0c6412d85b100ca12d41ec89c50a42146c0fd41c585820b4c51588b6818b202414d83c101021e443b68843090a151c24f833d045e171c0e286f70e021bec0f587290d261cf43a785ed011e024c0438405046219443318055034203120e2c809026e121424e81b9038a128c42e84d5032a2e8c006811302c9086e2dd85df116e1994457419f8c92067a0d1c5af1169067e11c87d30162064c0cf825501122544472419f82460b6448e40e789321b142da40e181f219744e940db8c922202058c5e30fa502264af8acc800b1f4c238800510b901c63ae8557004224da006c4650bc6277a002c7d301ce001404a817701122284038800d016208e44ac8acd11020b4c16880a50da60eec24b811b07ee14a40d940b1800a1fb404488a1012a0cf42c281770f2220241178137034625642d9875d00f222d405886f507b2020c070407580ea16ba006c7d30112228403880e7000a1fb404a833d02ee1e4408e821b024625644ba8809045a16cc3ae884500420f6400688b70d2e02c620f828f09c214f431d8bb5108202c404786eb0f66263c223400d867a202414788a10a7a067c45a800d0e6e254a006c74503d617f419e8809051e228404084e10a7a1db445a819901b62ed431186050412023c006421b823a1f4c04480e7000a1fb43c886490347025419e82d3116e119403388a109c214f4404828f0332067e00f85ae83332284404833d045e020445b85850eda210c45a819912a6038424487370126021c0f587450c66188c302827e811305dc41584ef08ca12ec5af40718f22222c1f687d301ce00143f68095067a01c4404823912b20b4c45b85cd022e022404180910f660af44e682ed1169045e14b829504990226404823901121bec39e8961116a0acc1c2408985fa138429e8943169a047436b88810e7a258445a40719116) (ReplayFast.packedGroup 6 0x5400f8776803b029436740158a0e1fb2009c6270fd9001614b89610e6e1d0c39e86870df602fa000c7d3000a000400a801d023a054c45080130436068a009c0010fa600740a587ed002605d400a843d048a02c41468117018900763e9801302ea005400e88b7000208e40b88167000a1e4444088b5004a0cf401d80271322177c4508075115d009e44088b5007608e42618067116e1704044888b09021db442182af05621fb43d98091087223ac39b87430e7a1cfc0f587450cd21bec07a8027114209a442e83ed17122ad42e285a50b420be43118387071a106c47d402780ea151c457850f1256217200ac001002a036c45a4015803a22dc012833d00021f4c0028481002605c40b387910c9208e4261808911161c4401d842d13ea1d04378873d0dae1cdc3a288d303d60fac2e680670eda210c01c8b8f002a135404188f713fa11b41e485a50b420dc431187c7097d009600082390fa60a841c2401d800208e43e9801302e205d405880050f2217f416986150b7622d401380251242192401c8b8f01121354445861b0c1e22bc00e833d05421afc30e82ce803b00ec00e881c80770a3414c88f704b1009e3e989230025009630d8001000a1f4c1698615116a004c2dd85fd02e21e440fc8921049219245c784d5004a0a3412c873311ee0a6419e4025916a0224445842d115e08e400e881d0bde0cf40eb82a10a96259200ec42d07d6210c39b87430e7a1d0446986690dae1bc400a808311ee26f41e380f908da296c2cb896b117a03bc02d40158e7a1b5c3a1866907d627343d9809101f2297a000c7d3002602c400287910002222c00a861b02ea01941698921115e2024040817502ce00e400e861505c622d40798599087a01f43d98211086a023c19e89cf0e6e1d0c3a088d30d261bc40e4898f023a217412e84cd07e60c4426a88a106921214436401d85a62484457801d056e0ad41518ba1009a22d43d9833d0b760b8429680f9086a1cd43a083970de211f44c7847907ce217422b833e803b0b4c4908039115e20243c2817102ea1fb430a85bb116a009415f801d047e17741d881f901a9009601c85230d7e012c013833d1142171c4d6401d8fda22d42a088090f6615245d4873d10ba0f8c1ee86fb0ce60baa00ac7d3000a02c40098001111605c43c88015003a13f412f80251242130c2d8895a804b13f43fe8710803b2024450803d003a188445a401d890a22dc0b3801d10ba177c02b8025015100762ef82d9065222dc02087b3116e14241468585007609741d7892105c20072020c28d090a1db442182a5056a0cf43f6892f0a8e04dc39b873d0e5a081440586fb0126021c02a84a90ca20d442e7403b811e274c3a1892109861a4c01d822d122e093a01ec809114222dc445817102ea059c2ef8621116a022c284803d0f66023c14e80f913a61d0c1f986691236010405582e3124200ec1888079069902ae23282dd042d00f62cc82e308ca24ac01e83af003a237c0b2408b890a222c42e80250fda015c3d985990a460b8c16084650596013c230833c80af21741f78081011e0a7421a80f913a61cdc3a1874111a619143788a1901720cb423e40158fa60014058801302ce05d40b88001002a015c45a4015915e22dc40487910bca022c16586bf0f660a7403a88a101560a8c3f680bb002a217205dc5c10a8217a439b888b065213741938ba9038e0fc4500834a81570b8c235843c811722bc45b85e5111620240408791067a08bc1498075114202ac3d9808f01761cdc3a186930392047400f843d020e0afc068885d064e022a068c50307fa1f842a980d10d362bca05dc8b7115e01d445085c1111617a413d89d3102e0b34570852b0fda053c05d885d0a06205205dc84307161b8445b88af00ea22842e0856d1116137405d870d0e0e18bc3a58605027102ee25f8483042a1c42055c8b7115e20241498075114217042cc801510ba0c9c04587370bd209ec29587ed029e02ea045c8af09ba22dc2f2888b0696115c0e3846b07e20f9203acb6b12c10006404817502ce1e4404b8071116a01d445780ab116e04ac21e80df020e00041f6885d01160cf408582b50fda15040b7872d11420474134410b916a1ecc15f843916da22840a7826881170b2c35f89210f66133421c8b6d1141000604b876d1086171408587b3056a1fb418685410b8215b404b822702de09ec16182c50e5a1cdc39e873f026a04943a286d70cde29340008437027a0b9c1c684190d520824045830909ba162209ec48b00c5000641080010805042e2e0856d012e020421c81a917122db40ea87050b42228408e84bf09ba09a442e410781be0b8c16082cb067a08bc113813f0fd9037e1468293018b0b8c165833c815701c445a87911012025c3c285bb07d610b45b380ab023a2512055c071116a1e440ba8809012e01d43c285bb085a0fac16988af078202ac2cc86bf05c60cf415a85c70fda27f43dd854107662284134885d064e10041cf83e508ae2682055c8090f0a1e441f58097085a27b437582d3115e0f040ba87b3015603e452d846d10ba115c0fc80c5067a08fc2ee83b101ab29841b4857e818b10b44e787430e7a19a436b89210076297a03ac61b04be01c445a880902ea01d4146829d05c616643d9407580e222d42ef842d0f220fac45b8809012e05d44fa81d50e86))) (q (q (ReplayFast.packedGroup 6 0x227c2808153032e242425b854f04f2059c009852b051a109c5098705065e0cac260409b915e141c5bf8b7306ea1cf436b8119115e026c14e84390f1e045c4cd82ad16e6141c42d89ed01f21bac23e80b304390466458861f115d045e13187d0821704043c941078b922a8a080c61f0f2103d61038b0e802b17f400a40af8a7a20f2013c2a7004d003600680ae81e70574276863c81df0a7c2b040e38b1a077c2c340df89be15b41cf83a5073a11741c8848b0c12092c0b540db867a035c41c40d98c4e222206ac88909ce214a068c147002503363d184e70f61032e24b82f4818b081c47e40bb817602fe313878e817702ec3bc899b0f020e543c583c102a614044cd86270f02153c3c782af05be004c0cd8541063620d400d827881770f0405f80bb0ee502fe21683c10b82163c14e85eb0e7a1b5c05f878b12fa266c3c040bf885a170414e85eb0e7e19bc39e86d70782163c2808a290c4e2cac3c0878f07ce0e7c0ea83cd023a0bdc25b82790a56134205dc5fd0f0e02ec514862716561e043c7808906360d8a05dc619048a1e2c34781590c4e1e3c1ca800308e21e0205cc2af124e141c05c80bb02ae0d6c1b2836d08a502ee1e08259119e02ea05cc2af124e114452e80b8817702941e781be81730d6c1b2844e81630a7c36d40af830e2562055c431153901b60f4806d06a902a62468169169501f603e8627100d01f6283807d0ef1023e0bb83aa811314ac2a08689002501f630c827680df146c265406387da02bc3d240518a0208643b0814f0336006c41a404d885a179a01fc221002500ee1518012806b0d540998630802f10b446486f911aa20842118034802317041f4842d025a15a2001c5390b8e17940c1848509ae00ec00183730cbe1cdc39f88d30e8a19bc008856d0b6e180c531849b058a0092008c5c70bca000c1b98ba5090a197c39b849d010e2034040822f02521ca428387710a72135c32f873d0df6079c24284a10e6e234c5d28011011e223c40d886117521e52001c1830076135c24285390b8e033c0018507010208bc07880510e6e1cf439f81290276234c3a28a670e521bec337849b09420bdc0478017111e206c19389c107ea0f4c234401789ae005a001c1830076022400982b50432141c028811d093a000c29c85c7101a00fc38d87370eb6179c3fc842d10361ffa01fc80d0b6e141c469874511ea18945318a45009a059c0c9819513aa0d1401f405189ae14e42e38ba516ee0a4c37b86fb0fea203446987450e3e005e3ad807c8007021c0318003002e13e40bb85e31745005e30c80a90306005c01d8013043201440a6865306f500ee26b84850a72171c14b80ab0ada18341138875120601d456f875903ca0b14093806f007605b2055c2970b8e02c200bc6190152171c2f2858504ce15f400b8013173a06d405580b1935a2032055c227120601d416081fd02ce0b8c0fd8598802f0864028814d06f6073c23d856312e60dfc0668193002e038a054c5390b0a060c35182f50e1e0bc41b38081045e0a4c36f89610e6e1cf439f81eb0e8a1bec33786230c0a02a426b86730ada0092031c0870b0a0ac45c6891f05ea1b9417883670a0e187c391861903ea018c054c4f9114d018e2e38539171a0b94351848509ae15b42db8095087e0a5c11387370e7e2b7c03a81e5058a1d1403180790cad02561218012810f1ecc283809501521ed43d687b30156021c550808b0b8e021c146865f0e6e234c05882c10472147a058c2270849021e0c1891f010d02ae3d687a9072a21f2054c61f0f6502563d987ad0112024e30f87b4811302243cd408f890a0bf418182748113022426b88aa811314e4078873d0df60224009867311550226044808b8c321eda044c1b90a7203c439f866f0e6e1d140f58293045e02043aa81830c0a298c012856d1155021e43285190de501f62db8485093629142b68a6311ea01e401283210d5e1122013c23f0596175c41d8261010e01f40d88491004d021e2eb883b012a0464013c23f0bae258c013833b019501f63f4823f0596258c0138411019501e622c8b1680b710841e240578412255a02ac1830c3e0782013c02705961f3a026c067020208942198a3f05c5012e1f78790808310d44d4403d862202941eb403b8cea09fa012c589004a161a013c83b047e16640f789c8801b05dc27d800c802b0fcc00a402580de102a00ec17d092e13cc2ce4015864a11a4476401380261fac00a87770fda18643f8801f12ce1fbc3f6801d0fc618643f885c1004a0a3400a823904a229e401380d911e5009e11c801d04e6009200ec025051a259c3f780270472094453c899f003a1e6408782990b05009e3f680130fd600543bb8619003e1fc2012c7ed00261fac00a87770c321fc401287e3004e0db400f403989d623c2013c7ed004a1f8c30c87f100261fac4b387ef002a1ddc3cc843501f2009c3ef83ef073e272c4c78ba90fce1ba4376852b0e8a1ae401c88ab09d624c43dc82f709ce2bf201cc9670fde1fb430c87f10b82004c3f583271279009e3f680130fd6259c3f783ff1026206c20984d509fe1ee42b687e7171619940c28b6c804b259c3f787ed0c321fc42e080130fd6005421685eb0e6e1d043788025004e1f7c51483fb113a27543f3402780261fac4b387ef002a1ddc1ca8a5b15361f9a012c0130fd6) (ReplayFast.packedGroup 6 0x2d5412887cd023a187c3ea829701b9037e5ea80511216189c004801301720cf414b85cd01321f2408e86d102ba1f3406ec665061603da05cc05110721a7401086d100a2180434e409980a2004c04c862700120f043ba80e304ce08ec06f88390556037412887cd014a04743688115022202e430f85070faa0a7c3328ba901ef22743e140b9800602e42ee828881c70cf4313801301c6037c3e680510012082410087750c32187c28380030faa0a5c4b087430cd229e43ab87bf0106028c052801b0da203e421a810904ad038e30c80130132189c00480030c3e1f5414b850701be1f344b089030e7e227433787c306f2279a06fc05116aa101c28c86d08133189c004854117a901463e986270012004c02887c905660ac415087d500360cf42e380df0f861864001850714520eec2a480990f99037e3e980130c4e002415987d50a820ac400d828d0a0e2ea43ba40d78b76000a047c61b0005022e1dd83f304c90226158801a80a31f4c28380890f860a343e9862705661f5400980090a8210b42f7873705620a8400d833d0b8e1dd41f58b8907660fec514889d0c321f34360805081130a343e9862705661f5400980090a820fa41cf82b10036284c3ba406386ae1a0201cc2070b821504026861109be15b42db87370e7e234c33780df0b150066092801a8007000c278808b0fae1e540b6800901fa21841cf83ef116e261c45c8063101a00643b8888f085a025c1ca89ed0b8a2294375871d0082241c5638475011e006c07b84dd0112118c0718038800722dc04587d7084a22dc47880fd10c222dc4c388b909e2022c3eb879502da0024031880d003214044d888a51752000c06b40fd916e022c4cd87d681af2094347801a819b081c2a08a5081270e7c3b4408b80c6084a043c1030035018e3ca806309e101fe2a0829f1751018e03188b700a3004c31388b30c3e22e42a4873d0df60142031c8b7002607d43eb86271166081c425877100360ac403f88a5025a138c29e80630106028c4bf888f047a0fac1288115021e187c3f988b910c2005c0e584130e3a0e841a04063903e006a028c013053e189c459854103ea1f5c2838ba910c228a444e884d1149006e00d87b280730e1c373402782ba0ce2006c00d011d001e247800711020604076401b8126186402887ad00c6224c1fc86270f62009c03e80130a82006c3cb82070f6e170401c87a9009a1cfc3378a290f4603344f340638a0e022c02887ad0c4e1ec4013807d0026150400d8797040e1704308845714521e8c193831b13821ea2028c6270f62006c3cb802700fa004c0288031011501463b98051113a1e8a028c01b0f2e189c3d8802700fa004c3cf87550c32141c3db839501fa199c4ee87a8804f006c0af87968037141c00d86270f62021c3ce8051004e1ed2028c99b0f46006c31387b1010e1e743d6853911560b2c11f86190f6e147c381875a8037141c0498143136e1ea4031812b0f3a035c03e829b00360554028401b8a02050c4db87a900c604ac3ce80d700fa0a6c0a2819b0c321edc31387b102aa1e8c18d852b02c205ec00d86f282ab0ca443e406f891e224c314806f110d018e30c87b70c4e1ec40a181830eaa0f0421689f5133621f439b873d0e7e1d043b9839f0e8a1ae436b866f0de2263c56380f702aa1ac413c831f05ee018a0aac39f0b8215b426e831b143a162c2a081dd0815050e0a181550de5035e06b869c82db189c45b412b85260a5c009807c812b189c000400980121f42009c013022e059404a814f025620c204ac61f0026189c059811702ca05b430c816b0a0e08e40a78095029a04ac39183eb02de1b9429c839510c21f0c2e0834e82df047404186e5085a0fac34f889c82db004c30c85070f0e187c0b687930f2a08e42168117029a02ec2e0878b0eea14e41ca84e30bce1e0456183e708e6104a0b6c61f026b189c05940138c32187c09a813302da004c0b8413582de04d4485416f82ea08e40b78acc82eb08f408b825082e30fd41ea416f814a1b4a0b6c12b02660bca05cc5db11dd004e05c801280a30144009416b8466004a0b4c52700250596493801282c32794009415b836e004a0abc9130025053e5998012829b1c4c009414b8af6004a0a3c2230025013e0278012828b0864009413f8372058209ec1b9045504ee0dc81b28273076400941358552004a099c145002504ae0ab80128253056c0094127843e004a092c2b50025045e157801281672224458809b016622cc08b88af024e0cf4092890f1599049611c871300260a5c514885b07d200243e88083024a0ac43d8878f006e0382092c90f1215045e457889f024e0cf4092811700262ccc0ab8968824f0b2c15087171072044c53941258b7a28ec2e080090fa220fc3b5838f00220a6400982bb0f61045e44f85c1085a00243e8801113d2216c2f389f709ed02ce30c88ae8137141c4574009801222ba02cc25d098500263c780b300b2201c004809b0f610166059809b0f62141c059809707d61a3c19e899b0c3e216c458842d052620743d3873d023a1b5c3d2897d05ee227c28089af05aa124c02c8064816703644cd844080130ac448f8b8d0011026e4578b7f0a0e2dcc04d880701661b5c39e88eb13a60cf414f876f002502ce3c780910a0e0fac5bf842d078228bc1e685970b420bdc4cd885b1302)) (q (ReplayFast.packedGroup 6 0x23600a850702e20052042c0c10b82002401c8047053e197c39f866f0e7a1bec39b874511a6005429e856d090a135c2db8ba51206293424d8adf05d20624250820903760dbc32a86090a0d017600a80c10012058400a8507002a017430f808c80bb005402e818d01bd017606085b70072002426b84850ada0ca433980850e75005602383290072002429e80c110861db400a85c1053e197c3a1873d0e7e1a1c37d866f00ba0f04000812d040e138c0028a8301ea1d340e08aaf0956070c2b88045060d017600a80c10b82002401c8047053e197c39f866f0e7a1bec3a186870e6e1db442183290a7a222c000812d040e138c0028adb0086058c54180f50382070c0718571034e19fc34086330d7a01741ab80c3098a0e9a00ac0c1116a01dc05885af012a032c08180148163011c45a8a7100ef045400040478232141c0608009016200e4421876d02821db442180c10232021c05880090b0a00e44458047011200040c18031000a0cf424f82cb02fa05fc17188f7027a01cc03b8259075a0394422847f02bd05be01c800909ae03042b6853d0dee1c6c39b8174808f1db442180c1001202c42e080390a7a037c09b829b0cbe1d0c39e873f0d0e1bec3378001040e138c0b18a83155e1d1c07a80050d0a07040e1857100d6011c0d3867b0c8d04660b78009018200e408c816f02e305c40c6c99b00a105d65bb81bd12a505c600480c113360df20b7c009018202c401c88430eda05bc0a0c001000a0cf40cf80fb0282037a0b7c009016203043b688430b8200e429e888b085a013439b873d0e7e1d043a286fb0cde1bc4000812d09c61d1c1af8ae31506082c07a80e3073a16842b886090f220fac22a8b3d00d902c605885070162068a089c8a9036a16740fb819881630304004809b0162044c028816180720466018889c8227022448f8118816300e400480c10136058429e88b5016200c4103888114fe23dc065817d02260c9424f84d305820cf42b385cd01ea290c303871c82c302242718051123e02c408cc61f021723a446540b18112014448f88f71249026e00480c1003e042a04ac039018200240188000811b11c43ea408583560e941ce86f70402234c3a288f509360ba403c83210d5a1acc1c583870b92117452640098012026c00485de80230a840d08838801305b4060803902de05c405f8011115e002404680950b820a7c21a808503da0cf444e82a1107205d4041803707de038204ac011023102360b68011011204642f281410165004605f817102de03040b680390c4e06e42e08011053e10d404a81ed0162222c042833d0542127c41c817d12bd021601c80c1053e24bc3a186870a8e04b4021873d0df619a439b874503d610d407c8161127e02140f8808d0c6207fc1aa40b18072030414f892f0e7a1bec2a383eb012202c42d08ae3031e0382008c62702da022400881411115004604a816d018202240dc85c10072151c313804d00221cf442e86fb109a13cc192818d039106e631081c4830303ec000416d82da037c3138181017d05b608a816c81b3036444540c1818206e40a7c157029d06de0ab825882db02e400040ef91aa1be441140c1836e071c103803909c614f4096816d01ae065c0e5829f086a152407789c711c21cdc3a1873d0e3a0e740f586870df603d40e081e706c2292454181e30b3616842bc87150e3219f41c586a1034e0304137840908b60b220e5c1b9011205b404c8003024605f40e4c8f714f1065e04c81971169071e0478099115d071652a88b482db065c0dc8039011e06dc0c18099116a22bc42686fb0e7a09ec19e816d032608ec15c8260837f027c1b341b981be06dc04c80fa836f0264000405180a21f4a0c9c2a1032623720d9c0130f2100e60db80390366026445041b78a0e22820dac51d0a3622a20d9c8031142189c44f83d10f1500e645085070366022401c8141814629e201cc8850132187c45181410f9a189c00989e9113e20dc3b385c10072013439f866f019a227442b41b38c3e228c313889f002605043e6820713d2152439f866f019a215c44e84df0b1215b404c41418282187c4518089051a189c00989e90a0e1e2c313889f1752266c42b4141921605440a086e4836322bc45084e110b90686150891f1271036e1cf878c819f09ec2a480a301b5013e06784528037013c00d409f813e006a0cfc2a5003506762fe846a833717f423441998bfa1602001c2d30005065e30a800283271774001406d81d601b20c5c5a104e9061e24d8390818b137c06240d3885e034a037c4eb00dd02be27180ae81eb138c07a40a98b6e02a202dc3b500b506161f583c88303098c00440f3891e03ca0abc01302ad05ee11c895882eb2174313885a82e31db4313876a817f02fc3c8416f9086189c41f40d3812203e4069416d85ae000a0b0c12d0912068411a8a830c9a062c0e0415f864a0d22072c0e50035055613180de828b1e2c271878e82872904566412586da006a08ac0fb01bd0446414862710ba139445041098966095417b80830f49040e1de85d501d9032e15985b101962404010825080c709b413781a50182018a07ec7a1003503de130817f00c9038e24385350945037e03e880881bb1f4c05cc6270011028e051801a80a3014404cc6190005014604c87c90c4e0024009805101720cf42e680df047a) (q (ReplayFast.packedGroup 6 0x1402380df084a22743ba87c317aa006c0178039053a272a00dc01b003a00bc0608009000a222c06c8013003d007600e801b000a011c0aa401d803600bc00080c1000a05a400f80b88037040400e8793005e03042e080090f0e00e43c880bf0a72006c3ba881b0f021d6c38d83f513a9006e06080bf0f2200140d980df0b8200e40988ba50256006a00ec101003a1e4c3c88035084a1dd201ac039017e14e400281b301be04c401a80830e5a028201ac791000a02fc0d980df0182170400b8038803b00243c3401b8182170400281b301be002401c87870f2202fc050801787ea0eec4d283d7083e0bdc43c4009805e005c00480050036004c03e82630202005c3c9401b800a005c45a805b01be055c4404017800a00d400b801300fa098c01c8035000a005c009807d0262189c017842d0182170405f8145072a14e443c8781009a03bc17b873d0e3a1bec199836109ee120c1fd80ad064a159c4a48346802f00d4017842d0182170401c800510861db43c883eb002e0244025801b0b0a00741c785eb03521d0c39e86eb0cd21b5c0c280d3079a01ac1d486cd0c960c14024401d800a005c146829d00ba037a00dc02f018217940ce4017800a0064017879107d61db44218035030610b406085c10bca00e40ce803f003a0efc01d808311ee012c099806300ce006c09c852b002e2b3c38286eb05fa1d24029406388ca01940bc8122803b00d401c811109b6016c06f801d11ee016c01d80de80b703ec01a40538b0a1db4421802f018200e442e801d090a16dc07581870ae615d41dc404b805e03042e080390a8a0c0c567403b800a00640db403587820044017c02f006a141c44540358a0e068c00080c10b8217943c8876d108600e40028183077e045c2ef8239115e075c27180630872024401d85e7067a1cdc3a1873d053207ac46987450cd21b5c37d805b00a62a0c29d804b08ca0b7403380350c6a165c05b8a0680c71e440c183bf000a006402ec157121500ee06082cb047e10e4002803b007200c424f816716da012a02dc0c100722f4c312403580ba0304002812705c60b0408389db00ce298c14c85c10072016c031845f046e00d44e3405d853210ec214805b8182298c0028067024e0b8c16081070b4e0e2405e8683034a091a025c14b020a03da017c005005e037c023c117002605ac0b2895e8063141c0d7402f805e060c28381e0805f141c000402996020d645924021881a00560cd83e48023030400880dd00a20df2008c0090182001400080130172004400f87868023001400980c1003e02ea004c0050002004c06080b900ae03040028013005100160178507008e03042e08009007200442718005073e2b6c14b833d053e0a340258031030608e4129890b013e016c24f40058096030400880090072011c0188183002a1d7c4138005067a1c5c24f82a11072008402dc17d027d012e00480c1008e170401c801109c6005406f829b003e2b6c1cf8780808f00bc2838009007200442718207025a030429e809b00960e7c057871b0e4e1c7438f87450cf21be435c835f008e1e4c01b88490322059c091849f0582119419e806704fa291453184328097012c0174057803e1e4a025c015179d00a600f8100802300bc2838009002200a4028802f0096033c39b88d30e8a03042e080390472147c1608a1d0849012e008802900a200bc0048039009613841cf83950ec608e402b84f902f605dc16d87d90329015e00480c10b8200e429e856d0b6e05bc59d8adf15da1d141008209052e11741438a1c8097002406080110b8200a4028802f002a00e429e8853009a1cdc46987450472147c16082d1143a24b427c817706620f7c26484ce802300bc283802900a200bc025842501820054014802f00a2012c02b8009007214f43ad871b07760fd430f86c1002221a202bc85f0566157c36580a5170d012e0148051005e00545bc804b10be0acc2af890b02a21b2a025c0090052014401780390c3e1e4c2fd8089123e042a014c02f0a0e00bc01c80c10052170406f8137053600245d280150a7a010c270839f15be007c46d4043803e1e02014c02f0a0e00bc01480df002a03040048039008e1f5442f839f0e761092014c04301be0054023802910bd011e30f802e8087141c017402980720024060839f0e7600540178043026e14f4423888d05fa14940b983e90dfe1bec2b8856b0d76235c378871f066a016c02b8028808700e42708bce805f0304004803910861db401780430002001419e818101be0a8453c890b093e043c4af4043916a16bc0048001040e22d4017801510ba16140d880390a7a0e7c2c687270c8a060406f8a7f01461e44025803701f206b2017c01510ba00242c2876d1086030401c853d111600bc2e083950086037c0008183006204b438480050a260c2c37d833d051a0a7c39e871f010e179c07a841f0ace127c165886f02fe0b8c47b806500e60392021c13705360c2a017c88b002a21740048039116a00043f985ae80530c8c21986ad08ba29d41c54015802a011c01c80090a7a030402e85c1053e197c39b87430e7a1cfc3a087450d0e19e437d866f0de2021427b808d025a081c2718adb00860d7c5718a83155e03d40e087f7038612ac1cb84830ace15c417b894b02ce0644014802f000a0d340d383e707f219f421a860900d9) (ReplayFast.packedGroup 6 0x6000428381a28007000406b80010a0e00040098239010e177c006800b115d000600080990002065c00080130146000c42e8239010e1e4403f808f115d0006003800f0002004c11c808700060c9c30f8bcf16fe1e4c423856d09ba0e7c1f78005002a23245bc8009021a10bc3368091030a081c1e686ef00a20bdc337802506a600aa004c01301120022007c0070002000c1938015000e000400885e5002608e40438003026a00642a0831b001e0fac3c04011800e17940098239010e000c0928089026a242c53c80490a8200e41c1831b0d950006009801100261e440518239010e000c42e829f07de000401b8017159a020c0704017809a004a008c0111169004e03b809900ee141c003816d003a13741cf856d003601dc03e80810c3e007c3be87530f261e1c2e0801707d210b418d80bb121a14bc3ba845d08b2080c1c582e7162219ac38d871d0e4a232446a86f110e20dd44838013024203fc01982ff013a01a431b401f803e05b200ec16d0006010a00dc00700ee000c193801593820eec1fa88f1002a008420a802900a5005e00385c1015614fc39f866f0eb5004e003856d11a61d1405480790831001600384dd0d6e1bac38e8749000e16dc2b68079073e1d6c016858b025e150c298820907b60e3430480e91661000e001861f000a000c008c04d1101001603880038006141c45a800301ae01dc0088005029e002e003829f018a0002002c0310007011c45a8011065201dc00280130f22001c11c8087053e03e43b688430002222c1f58091002e000c09182b9009a064c566833d1502002c04781a911d6281c45787050dd61cdc26f842b023e062a00bc00701220fac14f8435018a274c0d487430e7a1bac33486d70082034c1e68371008a01ac04940138472006c0128058800b00741dd804b01160fcc01e800501da103c02780c906fe009c02e4011808e00360518076801329e402488e8800f001c30f8017000e019c00685bd07ce02641fc8627002202cc0098009003210bc007879310be024407c839f131e1bac37788c9079a0bdc032802500a2081c273803e801f10bc00985c10a920a7c2a087370e861d043a286690de2003c3c080bb006a0142007c42f00c2170404880f9171227fc5d480d308da10ac4b58597001e00bc3af845d0d4e198418a8a63018d0066446885300fe1e1a006c00700ce16f41f3809907f201f400480110b1e00ec011842f000e0dd4006873d023a1b5c03282f70f49003614e81d48013003400380670b7a01ec044890b14f2012401c81bf0011003600b80070a0e0264006807d003200ec011842d00aa02fc3c080a10ee90156131801f01b900ee003862700221e1c00f88888033005c0038507013201f401d80190047015c0e24019800e141c00c805502b2008c08e808d012a1e9c3904055800e019c2de807b0596051c1ef86288047001c03380990b82141c21685bd07ce0034032806d05ee14ac2f3873d0dae1e9404b80bf0f021dd41cf84e7004500ee00380170a0e0044006807d0c4e223442988890f920e7c06a8023011a02544184023800e019c2de83e7002201ec032806d00de015417b852b063e03f419a815900c61ada00bc047000d00261788628800f01dc003800901ae22d42e0805b067a01dc11c808701460a7c008888b0872005c42e800110861db43c8809107da008c4578541040e139c4a986db13fe1cc425c8adb041a171439b859705f21d241d1865b03d61812011c077002e01cc0268077002201ec566809f004600ea02dc0770e2e00e402f401780ee0214052807700ea026c2c2801700b5026e00481ae80bf0b2c1454009916a002442e807704720004051808700be023c457854911fe033202fc0770472021c051829f0022222c1f4800100f6274c02f873d0dae013404d40a580060a2a004c077010a0ca4004817d0e21028e044804d1215028627380da81270ea4364802e80bf0044445842d09aa01cc04988ae806b03342a08b92802f01ec00b4011806a017c008406391aa03c202fc00d03c10046008803580ce23c200bc075022500460088239010e01ec1dd8017006a05f408d80e700c61c5c02f813a800b2a34002409f905e001204dc1090009001e003800480df01bc002408b8116001204ac129000902360688004810f0534002408581e60012013c027000901ee247800480eb13b4002407389d20012036c8870009019e275800480cb09e4002405d9516001202dc313000901560ad800480a712b4002404d94820012025c07b00090026004831c80932d5400240479452001201fc859000900ee259800480730574002403582920012017c009061100ae25b8004804b054c002401d861e001200dc5030009005e002895f02850046053800d801a0012004c49d000b001400480171116004c03e802f0736004200bc01d000a011c06f8055018200ac4e18039000a011c06f801d0262006c0178025017e1e4c29c85c1086a0a7405a8083002d00ae3c88025800a011c06f8263003b0014060804701be020400d802f0072000405c801d0ada135c30f80350b8210d414e8375120601d429c87370e7e1d0401581db08e61d1433786f101d6009201ac02f01821f5440d832707ea0eec010801506ba19c200ec0010172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h28 h58 h60 h64 h75 h91 h96 h107 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1186,(R Z2275 u76 76),(R Z3232 u64 64)⟩,⟨⟨(R Z410 u11 11),Z4131,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1494,Z2483,Z3524⟩,⟨(R u96 Z798 96),Z1728,Z2688,Z3783⟩,⟨(R Z966 u67 67),(R u101 Z1940 101),Z2856,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1223 96),Z2330,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨Z484,(R Z4155 u60 60),Z484,Z484⟩,(R u96 Z1527 96),(R Z2562 u58 58),Z3612⟩,⟨Z866,(R Z1787 u43 43),(R u101 Z2736 101),Z3829⟩,⟨Z1028,Z2029,(R u57 Z2926 57),Z3967⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,(R u121 (R u91 Z1276 91) 121),Z2361,Z3337⟩,⟨Z609,Z1553,Z2618,Z3663⟩,⟨Z892,Z1852,Z2768,Z3878⟩,⟨Z1098,Z2117,(R u57 Z3106 57),Z3986⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4113,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2404 u43 43),Z3441⟩,⟨Z702,(R u128 (R u96 Z1648 96) 128),Z2659,Z3752⟩,⟨Z913,(R u101 Z1895 101),Z2799,Z3918⟩,⟨(R u7 Z1143 7),(R u107 (R u75 Z2211 75) 107),(R u121 Z3150 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z4031 u60 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1198,Z2299,(R Z3236 u64 64)⟩,⟨⟨Z444,Z4136,Z444,Z444⟩,Z1498,(R u57 Z2497 57),Z3545⟩,⟨Z811,Z1735,Z2692,Z3789⟩,⟨(R u28 Z975 28),(R u37 (R u7 Z1971 7) 37),(R Z2881 u64 64),(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4080,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1227,Z2339,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z4159 u60 60),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1531,(R Z2566 u58 58),Z3635⟩,⟨Z873,Z1818,(R u101 Z2746 101),Z3833⟩,⟨Z1051,Z2034,(R u121 Z2939 121),Z3971⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u28 Z1299 28),Z2372,Z3375⟩,⟨Z635,(R (R Z1578 u27 27) u32 32),Z2632,Z3691⟩,⟨Z899,Z1866,Z2772,Z3882⟩,⟨Z1108,(R Z2141 u58 58),(R u57 Z3116 57),Z3990⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4119,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1450,(R Z2432 u79 79),Z3458⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2674,Z3758⟩,⟨Z921,(R u101 Z1901 101),Z2807,Z3929⟩,⟨(R u7 Z1149 7),Z2234,(R (R Z3180 u58 58) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4052,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1210 96),(R u101 Z2311 101),(R u128 Z3246 128)⟩,⟨⟨Z453,Z4147,Z453,Z453⟩,Z1506,(R u121 Z2519 121),Z3569⟩,⟨(R u65 Z843 65),Z1753,Z2698,Z3806⟩,⟨Z993,(R u101 (R u71 Z1997 71) 101),(R u128 Z2896 128),(R (R Z3957 u60 60) u76 76)⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,(R u57 Z1244 57),Z2343,Z3319⟩,⟨⟨(R u28 Z558 28),Z4163,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u96 Z1538 96),(R Z2589 u122 122),Z3647⟩,⟨Z879,Z1831,Z2757,Z3861⟩,⟨(R Z1072 u69 69),Z2058,(R u121 Z2943 121),Z3976⟩⟩,⟨⟨⟨Z290,Z4104,Z290,Z290⟩,(R (R Z1336 u92 92) u122 122),Z2378,Z3385⟩,⟨Z675,(R u96 (R u91 Z1584 91) 96),(R Z2645 u123 123),Z3706⟩,⟨Z904,(R u37 Z1875 37),Z2784,Z3886⟩,⟨Z1124,Z2158,(R u121 Z3132 121),Z3995⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1471,Z2439,Z3488⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2678,Z3762⟩,⟨(R u91 Z945 91),(R u37 Z1907 37),Z2815,Z3937⟩,⟨(R u71 Z1169 71),(R u107 Z2250 107),(R u128 Z3186 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1219 96),(R u101 Z2320 101),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z458,Z4151,Z458,Z458⟩,Z1510,(R u121 Z2532 121),Z3596⟩,⟨(R u65 Z856 65),Z1758,Z2722,Z3825⟩,⟨(R Z1021 u92 92),Z2022,(R u57 Z2922 57),Z3961⟩⟩,⟨⟨⟨Z179,Z4092,Z179,Z179⟩,(R u121 (R u91 Z1265 91) 121),Z2348,Z3328⟩,⟨⟨(R Z568 u11 11),Z4167,(R Z568 u11 11),(R Z568 u11 11)⟩,(R u96 Z1542 96),Z2594,Z3654⟩,⟨Z883,Z1842,Z2764,Z3874⟩,⟨Z1076,(R Z2086 u43 43),(R (R (R Z3024 u27 27) u43 43) u60 60),Z3980⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4109,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1340 u92 92) u122 122),Z2385,Z3405⟩,⟨Z682,(R u128 (R u96 Z1636 96) 128),Z2650,Z3712⟩,⟨Z908,(R u101 Z1889 101),Z2795,Z3903⟩,⟨Z1128,(R Z2168 u122 122),(R u121 Z3142 121),Z3999⟩⟩,⟨⟨⟨(R u71 Z367 71),(R Z4127 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1487,(R Z2459 u64 64),Z3515⟩,⟨Z771,Z1723,Z2682,Z3776⟩,⟨(R u91 Z954 91),(R u101 Z1936 101),Z2832,(R Z3942 u76 76)⟩,⟨(R u71 Z1175 71),(R u107 Z2255 107),(R u128 Z3200 128),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1189,(R u37 Z2278 37),(R Z3233 u64 64)⟩,⟨⟨Z440,Z4133,Z440,Z440⟩,Z1495,Z2488,Z3525⟩,⟨(R u96 Z800 96),Z1729,Z2689,Z3784⟩,⟨Z970,Z1957,Z2857,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1224,Z2332,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨Z485,Z4156,Z485,Z485⟩,(R u96 Z1528 96),(R Z2563 u58 58),Z3613⟩,⟨Z868,(R Z1791 u43 43),(R u101 Z2740 101),Z3830⟩,⟨Z1032,Z2030,(R u57 Z2927 57),Z3968⟩⟩,⟨⟨⟨Z261,(R Z4097 u60 60),Z261,Z261⟩,(R u121 Z1279 121),Z2362,Z3338⟩,⟨Z612,Z1568,Z2619,Z3665⟩,⟨Z894,Z1860,Z2769,Z3879⟩,⟨Z1102,Z2126,(R u57 Z3110 57),Z3987⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4114,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u28 Z1408 28),(R Z2408 u43 43),Z3445⟩,⟨Z703,(R u96 (R Z1653 u92 92) 96),Z2660,Z3753⟩,⟨Z914,(R u101 Z1896 101),Z2800,Z3921⟩,⟨(R u7 Z1145 7),(R u107 (R u75 Z2214 75) 107),Z3155,Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,Z1201,(R u101 Z2304 101),Z3237⟩,⟨⟨Z450,(R Z4137 u60 60),Z450,Z450⟩,Z1499,(R u57 Z2499 57),Z3563⟩,⟨(R u1 Z814 1),Z1749,Z2693,Z3791⟩,⟨Z977,(R u37 (R u7 Z1973 7) 37),(R Z2884 u64 64),(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1231,Z2340,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4160,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,Z1532,(R Z2567 u58 58),Z3641⟩,⟨Z875,Z1819,Z2753,Z3841⟩,⟨Z1054,Z2048,(R u121 Z2940 121),Z3973⟩⟩,⟨⟨⟨Z284,Z4101,Z284,Z284⟩,(R u28 Z1300 28),Z2373,Z3380⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u96 (R u91 Z1580 91) 96),(R Z2641 u123 123),Z3694⟩,⟨Z901,Z1868,Z2773,Z3883⟩,⟨Z1109,(R Z2142 u58 58),(R u57 Z3117 57),Z3992⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4120,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1468,Z2435,Z3470⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),Z2675,Z3759⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2808,Z3931⟩,⟨(R u71 Z1163 71),Z2236,(R (R Z3181 u58 58) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨Z61,Z4053,Z61,Z61⟩,Z1212,(R u101 Z2313 101),(R Z3263 u123 123)⟩,⟨⟨Z454,Z4148,Z454,Z454⟩,Z1507,(R u121 Z2523 121),Z3570⟩,⟨(R u65 Z845 65),Z1754,Z2699,Z3816⟩,⟨(R Z1017 u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,(R u57 Z1245 57),Z2344,Z3321⟩,⟨⟨(R u28 Z560 28),Z4164,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u96 Z1539 96),(R Z2591 u122 122),Z3651⟩,⟨Z880,Z1836,Z2758,Z3866⟩,⟨(R Z1073 u69 69),Z2064,(R u121 Z2944 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z293,Z4105,Z293,Z293⟩,(R (R Z1337 u92 92) u122 122),Z2379,Z3386⟩,⟨Z678,(R u96 (R u91 Z1586 91) 96),(R Z2646 u123 123),Z3707⟩,⟨Z905,(R u37 Z1879 37),Z2786,(R Z3895 u76 76)⟩,⟨Z1125,(R Z2164 u122 122),(R u121 Z3136 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4124,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1472,Z2440,Z3500⟩,⟨Z758,(R u101 (R u65 Z1703 65) 101),Z2679,Z3763⟩,⟨Z947,(R u37 Z1912 37),Z2817,(R Z3939 u76 76)⟩,⟨(R u71 Z1171 71),(R u107 Z2251 107),Z3192,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1220,(R u101 Z2322 101),(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,Z1518,Z2537,Z3608⟩,⟨Z859,Z1760,(R u101 Z2729 101),Z3826⟩,⟨(R Z1022 u92 92),Z2023,(R u57 Z2923 57),Z3962⟩⟩,⟨⟨⟨Z183,Z4093,Z183,Z183⟩,(R u121 Z1268 121),Z2349,Z3333⟩,⟨Z599,Z1543,Z2611,Z3656⟩,⟨Z884,Z1843,Z2765,Z3875⟩,⟨Z1077,(R u121 (R u107 Z2093 107) 121),(R u128 Z3095 128),Z3981⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4110,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 (R u75 Z1379 75) 91),Z2386,Z3436⟩,⟨Z685,(R u128 (R u96 Z1641 96) 128),Z2651,Z3713⟩,⟨Z909,(R u101 Z1890 101),Z2796,Z3907⟩,⟨(R u7 Z1135 7),(R u107 (R u75 Z2200 75) 107),(R u121 Z3143 121),Z4001⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1489,(R Z2460 u64 64),Z3517⟩,⟨Z773,Z1724,Z2683,Z3778⟩,⟨Z956,(R u101 Z1937 101),Z2833,(R Z3944 u76 76)⟩,⟨Z1177,(R u107 Z2257 107),(R Z3209 u122 122),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1194,(R u37 Z2281 37),(R Z3234 u64 64)⟩,⟨⟨Z441,Z4134,Z441,Z441⟩,Z1496,(R u57 Z2490 57),Z3531⟩,⟨(R u96 Z804 96),Z1732,Z2690,Z3786⟩,⟨Z971,Z1958,Z2859,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1225 96),Z2333,(R u128 Z3307 128)⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,(R u96 Z1529 96),Z2564,Z3620⟩,⟨Z869,(R u107 Z1799 107),(R u101 Z2742 101),Z3831⟩,⟨(R Z1046 u5 5),Z2031,(R u57 Z2928 57),Z3969⟩⟩,⟨⟨⟨Z264,(R Z4098 u60 60),Z264,Z264⟩,Z1288,Z2367,Z3339⟩,⟨(R Z621 u5 5),Z1569,Z2623,Z3668⟩,⟨Z895,Z1864,Z2770,Z3880⟩,⟨Z1103,(R Z2138 u58 58),(R u57 Z3111 57),Z3988⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4115,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R (R (R u28 (R Z1416 u27 27) 28) u32 32) u60 60),(R u107 Z2409 107),Z3447⟩,⟨Z704,Z1659,Z2663,Z3756⟩,⟨Z915,(R u101 Z1898 101),Z2803,Z3925⟩,⟨(R u7 Z1146 7),(R (R u107 Z2217 107) u123 123),Z3158,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4033,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1203 u32 32),(R u101 Z2307 101),(R u128 Z3240 128)⟩,⟨⟨Z451,Z4138,Z451,Z451⟩,Z1500,(R u57 Z2503 57),Z3566⟩,⟨Z833,Z1751,Z2694,Z3792⟩,⟨(R u28 Z981 28),(R u37 (R u7 Z1974 7) 37),(R Z2885 u64 64),(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1235,Z2341,(R u128 Z3311 128)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4161,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1534,Z2570,Z3644⟩,⟨Z877,Z1825,Z2754,Z3854⟩,⟨Z1056,Z2055,(R u121 Z2941 121),Z3974⟩⟩,⟨⟨⟨Z285,Z4102,Z285,Z285⟩,(R u28 Z1302 28),Z2374,Z3382⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u96 Z1581 96),(R Z2642 u123 123),Z3696⟩,⟨Z902,Z1870,Z2776,Z3884⟩,⟨Z1111,(R Z2143 u58 58),(R u57 Z3118 57),Z3993⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4121,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1469,Z2436,Z3477⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1678 1) 37),Z2676,Z3760⟩,⟨(R Z938 u27 27),Z1905,Z2811,(R Z3933 u60 60)⟩,⟨(R u71 Z1165 71),Z2238,(R Z3183 u58 58),(R Z4014 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1213 96),(R u101 Z2316 101),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1508,(R u121 Z2525 121),Z3582⟩,⟨(R u65 Z847 65),Z1755,Z2700,Z3820⟩,⟨(R Z1018 u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2920 57),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,(R u57 Z1253 57),Z2345,Z3322⟩,⟨⟨(R u28 Z563 28),(R Z4165 u60 60),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u96 Z1540 96),(R Z2592 u122 122),Z3652⟩,⟨Z881,Z1839,Z2760,Z3868⟩,⟨(R Z1074 u69 69),(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4107,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1338 u92 92) u122 122),Z2381,Z3388⟩,⟨Z679,(R u91 Z1590 91),Z2647,Z3708⟩,⟨Z906,(R u37 Z1880 37),Z2788,Z3897⟩,⟨Z1126,(R Z2166 u122 122),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4125,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1473,(R Z2456 u64 64),Z3501⟩,⟨Z759,(R u101 (R u65 Z1704 65) 101),Z2680,Z3764⟩,⟨(R u91 Z948 91),(R u101 Z1933 101),Z2824,(R Z3940 u76 76)⟩,⟨(R u71 Z1172 71),(R u107 Z2252 107),Z3193,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1221,Z2325,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,Z1519,Z2541,Z3610⟩,⟨Z864,Z1761,(R u101 Z2732 101),Z3827⟩,⟨Z1023,Z2025,(R u57 Z2924 57),Z3964⟩⟩,⟨⟨⟨Z186,Z4094,Z186,Z186⟩,(R u121 Z1270 121),Z2356,Z3335⟩,⟨Z602,Z1545,Z2615,Z3658⟩,⟨Z887,Z1844,Z2766,Z3876⟩,⟨Z1087,(R u121 Z2096 121),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4111 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 (R u75 Z1381 75) 91),Z2392,Z3437⟩,⟨Z699,(R u128 (R u96 Z1642 96) 128),Z2653,Z3715⟩,⟨Z910,(R u101 Z1891 101),Z2797,Z3912⟩,⟨(R u7 Z1137 7),(R u107 (R u75 Z2203 75) 107),(R u121 Z3144 121),Z4004⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1490,(R Z2461 u64 64),Z3519⟩,⟨Z776,Z1726,Z2686,Z3780⟩,⟨(R u91 Z958 91),(R u101 Z1938 101),Z2853,(R Z3946 u76 76)⟩,⟨Z1182,Z2260,Z3211,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1195,(R u37 Z2294 37),(R Z3235 u64 64)⟩,⟨⟨Z443,Z4135,Z443,Z443⟩,Z1497,(R u57 Z2493 57),Z3534⟩,⟨(R (R Z806 u76 76) u79 79),Z1734,Z2691,Z3787⟩,⟨(R u28 Z972 28),(R u37 (R u7 Z1962 7) 37),(R Z2880 u64 64),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z87,Z4079,Z87,Z87⟩,(R u96 Z1226 96),Z2335,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4158,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u96 Z1530 96),(R Z2565 u58 58),Z3632⟩,⟨Z871,(R Z1814 u67 67),(R u101 Z2745 101),Z3832⟩,⟨(R Z1049 u5 5),Z2033,(R (R u57 Z2929 57) u58 58),Z3970⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4099,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u28 Z1291 28),Z2368,Z3372⟩,⟨(R Z625 u5 5),(R (R Z1574 u27 27) u32 32),Z2630,Z3670⟩,⟨Z897,Z1865,Z2771,Z3881⟩,⟨Z1107,(R Z2140 u58 58),(R u57 Z3112 57),Z3989⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,Z1447,(R u107 Z2420 107),Z3456⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1666 1) 37),Z2666,Z3757⟩,⟨Z917,(R u101 Z1899 101),Z2806,Z3927⟩,⟨(R u7 Z1148 7),Z2223,(R (R Z3179 u58 58) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4051,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1209,(R u101 Z2310 101),(R u128 Z3245 128)⟩,⟨⟨Z452,Z4139,Z452,Z452⟩,Z1505,(R u121 Z2516 121),Z3568⟩,⟨(R u65 Z840 65),Z1752,Z2696,Z3801⟩,⟨(R u28 Z990 28),(R u101 (R u71 Z1988 71) 101),(R u128 Z2894 128),(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u57 Z1242 57),Z2342,Z3317⟩,⟨⟨Z557,(R Z4162 u60 60),Z557,Z557⟩,(R u96 Z1537 96),(R Z2588 u122 122),Z3645⟩,⟨Z878,Z1830,Z2755,Z3855⟩,⟨Z1058,Z2056,(R u121 Z2942 121),Z3975⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,(R Z1313 u58 58),Z2376,Z3384⟩,⟨Z652,(R u96 Z1583 96),(R Z2644 u123 123),Z3701⟩,⟨Z903,(R u37 Z1873 37),Z2783,Z3885⟩,⟨Z1123,Z2156,(R u57 Z3124 57),Z3994⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1470,Z2437,Z3486⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),Z2677,Z3761⟩,⟨(R Z943 u27 27),(R u37 Z1906 37),Z2813,Z3935⟩,⟨(R u71 Z1167 71),Z2241,(R (R Z3184 u58 58) u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1215,(R u101 Z2317 101),(R u128 Z3295 128)⟩,⟨⟨Z456,(R Z4150 u60 60),Z456,Z456⟩,Z1509,(R u121 Z2529 121),Z3589⟩,⟨(R u65 Z849 65),Z1757,(R u37 Z2716 37),Z3823⟩,⟨(R Z1020 u92 92),Z2011,(R u57 Z2921 57),Z3960⟩⟩,⟨⟨⟨Z161,Z4091,Z161,Z161⟩,(R u57 Z1254 57),Z2346,Z3327⟩,⟨⟨(R u28 Z565 28),(R Z4166 u60 60),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u96 Z1541 96),(R Z2593 u122 122),Z3653⟩,⟨Z882,Z1840,Z2762,Z3873⟩,⟨(R Z1075 u69 69),(R u57 Z2074 57),(R u57 Z3010 57),Z3979⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4108,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1339 u122 122),Z2382,Z3390⟩,⟨Z680,(R u91 Z1592 91),Z2648,Z3710⟩,⟨Z907,(R u37 (R Z1888 u5 5) 37),Z2792,Z3899⟩,⟨Z1127,(R Z2167 u122 122),(R u121 Z3138 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4126 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1482,(R Z2458 u64 64),Z3509⟩,⟨Z765,Z1712,Z2681,Z3775⟩,⟨(R u91 Z952 91),(R u101 Z1934 101),Z2829,(R Z3941 u76 76)⟩,⟨(R u71 Z1174 71),(R u107 Z2254 107),(R u128 Z3198 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4061,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1222 96),Z2329,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨Z483,Z4154,Z483,Z483⟩,Z1520,Z2560,Z3611⟩,⟨Z865,Z1765,(R u101 Z2734 101),Z3828⟩,⟨Z1025,Z2028,(R u57 Z2925 57),Z3966⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4095,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u121 (R u91 Z1274 91) 121),Z2358,Z3336⟩,⟨Z605,Z1551,Z2616,Z3660⟩,⟨Z891,Z1850,Z2767,Z3877⟩,⟨Z1094,(R u121 (R u107 Z2102 107) 121),Z3105,Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 (R u75 Z1384 75) 91),Z2398,Z3439⟩,⟨Z700,(R u128 (R u96 Z1647 96) 128),Z2654,Z3733⟩,⟨Z911,(R u101 Z1892 101),Z2798,Z3915⟩,⟨(R u7 Z1139 7),(R u107 (R u75 Z2205 75) 107),(R u121 Z3149 121),Z4005⟩⟩,⟨⟨⟨Z386,Z4130,Z386,Z386⟩,Z1493,(R u128 Z2473 128),Z3521⟩,⟨(R Z779 u32 32),Z1727,Z2687,Z3782⟩,⟨(R u91 Z961 91),(R u101 Z1939 101),Z2855,(R Z3947 u76 76)⟩,⟨Z1183,Z2263,Z3231,Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446505 ok2446505)
