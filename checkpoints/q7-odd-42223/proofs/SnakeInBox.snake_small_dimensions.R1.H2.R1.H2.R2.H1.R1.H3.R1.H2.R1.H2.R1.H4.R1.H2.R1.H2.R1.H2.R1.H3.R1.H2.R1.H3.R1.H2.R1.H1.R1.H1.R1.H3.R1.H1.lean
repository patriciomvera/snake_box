import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2481207 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440955) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 15435874383) (lf 127005338427555) (lf 127005338427555)) (lf 35738356162593) (lf 1892455)) (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 9298226494919463764140)) (node (node (lf 972865490711134344) (lf 1695900) (lf 972865490711134344) (lf 972865490711134344)) (lf 1387141674136125476) (lf 5973401673) (lf 8523800663)) (node (node (lf 123705863938201) (lf 117659958689846) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 69825498701915) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (lf 1728707) (lf 57731273498665)) (node (node (lf 14026940553) (lf 12885426183) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 5839167571) (lf 16040960177)) (node (node (lf 981886983952629915) (lf 11274936360) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512784544503578662) (lf 123709622493337) (lf 8523849851)) (node (node (lf 15235063971) (lf 138550948364346) (lf 15235063971) (lf 15235063971)) (lf 103916399599773) (lf 53332690051161) (lf 3178765))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (lf 32438613270563) (lf 44535120453701) (lf 15906726115)) (node (node (lf 46732801155093) (lf 16912539772) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 48933972254741) (lf 811059)) (node (node (lf 4228128799) (lf 11543371820) (lf 4228128799) (lf 4228128799)) (lf 9076653868811560468630) (lf 16846119067) (lf 2072701)) (node (node (lf 88255274378863047984037892) (lf 1597519) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244527) (lf 1859683) (lf 3195163))) (node (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (lf 59926403964965) (lf 1925315) (lf 15906726117)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187603) (lf 103367511432038939215151126) (lf 1859763)) (node (node (lf 14966841503) (lf 13893009460) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665754) (lf 123709890928845) (lf 14093884494345342271550)) (node (node (lf 125906229436549) (lf 1695816) (lf 125906229436549) (lf 125906229436549)) (lf 106115691372719) (lf 59930430971941) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 17046683727) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1441187618913386528) (lf 131407277777095)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 1712335) (lf 13503584176538181550126)) (node (node (lf 972878685320454280) (lf 15302099044) (lf 972878685320454280) (lf 972878685320454280)) (lf 101716973740197) (lf 53332287332377) (lf 17114783975)) (node (node (lf 106113677861009) (lf 138550679928886) (lf 106113677861009) (lf 106113677861009)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 139653010145376) (lf 97318121824393) (lf 97318121824393)) (lf 55531042021381) (lf 7047258153)) (node (node (lf 1204243) (lf 1105992) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 14430150867) (lf 1941737)) (node (node (lf 121506840682651) (lf 123156577386536) (lf 121506840682651) (lf 121506840682651)) (lf 101717107957927) (lf 6376104027) (lf 8523833435)) (node (node (lf 1351717) (lf 12885491776) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 12986944728738600517664) (lf 3211535))) (node (node (node (lf 84122371432581) (lf 3457381) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 57729796874249) (lf 16846282987)) (node (node (lf 84023517438318590189256710) (lf 92369177608216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879686313) (lf 121510599237843) (lf 2056437)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 68725987057755) (lf 14020088513050138345532)) (node (node (lf 99517413499043) (lf 14362894422) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211743) (lf 106993846205060452603936802) (lf 3293473))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 97318390292645) (lf 6241755205) (lf 130307900350637)) (node (node (lf 48930482233367) (lf 138548666662936) (lf 48930482233367) (lf 48930482233367)) (lf 3959840803) (lf 9076798002144061571270) (lf 16980549845)) (node (node (lf 35736342700049) (lf 125356405981236) (lf 35736342700049) (lf 35736342700049)) (lf 103916399648939) (lf 123709890863261) (lf 140204578693311)) (node (node (lf 8412526037914533249156) (lf 15301640264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117023) (lf 13134550210374361710628) (lf 3375413)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 57727112241189) (lf 125358553464916) (lf 57727112241189) (lf 57727112241189)) (lf 12953559217) (lf 9076870068535266394278)) (node (node (lf 3288604689) (lf 11275395112) (lf 3288604689) (lf 3288604689)) (lf 4228243499) (lf 1712209) (lf 17114718439)) (node (node (lf 102815008792731) (lf 94569274638376) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759972) (lf 6510288969) (lf 16577781943)) (node (node (lf 8265006124671624741008) (lf 12482838586) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311917) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 882795696314450053) (lf 3490139) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 6789194545579406164104) (lf 138553901154406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747289221) (lf 15638257833)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 35737416622121) (lf 14430134419) (lf 1071986469257216176)) (node (node (lf 846764701413228684) (lf 139649252048936) (lf 846764701413228684) (lf 846764701413228684)) (lf 100617327796375) (lf 14967087323) (lf 16980599003)) (node (node (lf 55528357404707) (lf 117660629778496) (lf 55528357404707) (lf 55528357404707)) (lf 103915996946589) (lf 15101321437) (lf 3162391))) (node (node (node (lf 684626317392527492) (lf 3178861) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167055019) (lf 12175328519692063703106) (lf 9224444023324234498218)) (node (node (lf 118207768879251) (lf 102264782405656) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 990910679573217476) (lf 2056439)) (node (node (lf 10805829783) (lf 139649520484396) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 68725718556749) (lf 16980484317)) (node (node (lf 95119098552453) (lf 15302418532) (lf 95119098552453) (lf 95119098552453)) (lf 69823216705591) (lf 15772475619) (lf 3309863))) (node (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (lf 130303739125925) (lf 14027432133) (lf 15906676909)) (node (node (lf 10330573015638421454856) (lf 12080873524) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12148170899) (lf 9076798002144061472918) (lf 16443416757)) (node (node (lf 10625756950164884619280) (lf 102266795671606) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 138001528610971) (lf 139103053717661) (lf 2089185)) (node (node (lf 56628540153895) (lf 14227767375) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 128108474179749) (lf 3506485)))) (node (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 123159664394326) (lf 57727112224777) (lf 57727112224777)) (lf 680003) (lf 9076870067985174806694)) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 14027432081) (lf 131407411994799)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 1098981675520925860) (lf 103971162662587912732344344) (lf 966744)) (node (node (lf 87650737709102135901454371) (lf 117660227125306) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187741) (lf 8265145767599913156766) (lf 3514795))) (node (node (node (lf 1122439) (lf 3293535) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 954875284410613892) (lf 7315742819)) (node (node (lf 46730922074131) (lf 15301640199) (lf 46730922074131) (lf 46730922074131)) (lf 11215841098488869093392) (lf 48933972369429) (lf 974899)) (node (node (lf 990895282651873420) (lf 105564659515436) (lf 990895282651873420) (lf 990895282651873420)) (lf 9076653869361651925158) (lf 14967070931) (lf 17114816699)) (node (node (lf 55528894308389) (lf 138551351017536) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 15101305041) (lf 3408153))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064430763) (lf 1925325) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 10201137176) (lf 100615985488019) (lf 100615985488019)) (lf 1466419) (lf 1098999269854716100) (lf 2056419)) (node (node (lf 12819095707) (lf 12080144436) (lf 12819095707) (lf 12819095707)) (lf 864792845495894168) (lf 123709890977949) (lf 14093884496544902529118)) (node (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (lf 96114251522628260181950494) (lf 1876069) (lf 3522857))) (node (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (lf 130303739076749) (lf 13758931085) (lf 139104127590605)) (node (node (lf 119307817394327) (lf 1278019) (lf 119307817394327) (lf 119307817394327)) (lf 12550824099) (lf 5973401685) (lf 974951)) (node (node (lf 106113677910169) (lf 12214403126) (lf 106113677910169) (lf 106113677910169)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 2072769)) (node (node (lf 127004935774371) (lf 15033172047) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751483038) (lf 8707908163813707907236) (lf 3424567))))) (node (node (node (node (node (lf 1106053) (lf 3522875) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 15436734566) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779502624) (lf 61029942616103)) (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 8707709974640019669132) (lf 663631) (lf 1957999)) (node (node (lf 972878685320454294) (lf 14228357204) (lf 972878685320454294) (lf 972878685320454294)) (lf 1387141674136125460) (lf 5973401625) (lf 8523800631)) (node (node (lf 106113677893777) (lf 123157516910646) (lf 106113677893777) (lf 106113677893777)) (lf 35738222026805) (lf 69825498701911) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3195219) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 125359358771296) (lf 92919941079177) (lf 92919941079177)) (lf 1859779) (lf 7047274569)) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 6107603027) (lf 1958121)) (node (node (lf 981886983952621714) (lf 13892911144) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503578646) (lf 123159866687700) (lf 8389615723)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 53332690018337) (lf 3195149))) (node (node (node (lf 22541666164741) (lf 3228003) (lf 22541666164741) (lf 22541666164741)) (lf 58827831877675) (lf 48933166964805) (lf 16846266603)) (node (node (lf 46732801122309) (lf 17046683655) (lf 46732801122309) (lf 46732801122309)) (lf 11879702697) (lf 12544200349672429731908) (lf 679987)) (node (node (lf 6375612447) (lf 13892943916) (lf 6375612447) (lf 6375612447)) (lf 106115288719541) (lf 9224371956933029675162) (lf 1711436586065690716)) (node (node (lf 95119098552483) (lf 14227767363) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244511) (lf 6913040483) (lf 3326235))) (node (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416805) (lf 1925339) (lf 16980484331)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959873587) (lf 122610110881991) (lf 1728691)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 94905178124558541550600218) (lf 139103322218709) (lf 17114816735)) (node (node (lf 6641602578041397330052) (lf 14227767368) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372703) (lf 57731139018789) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 17047347326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953575613) (lf 128108608413863)) (node (node (lf 1187857) (lf 1277959) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 1695943) (lf 16040943847)) (node (node (lf 1269787) (lf 15436316774) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 5973385289) (lf 17114783959)) (node (node (lf 123705863905425) (lf 139650191573046) (lf 123705863905425) (lf 123705863905425)) (lf 68723570860077) (lf 105785658223678075989245982) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 126459138850916) (lf 101716168335497) (lf 101716168335497)) (lf 97926090784102505085681668) (lf 7047028777)) (node (node (lf 1543675923) (lf 1105999) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 14698586323) (lf 1941681)) (node (node (lf 121506572230797) (lf 125355600674856) (lf 121506572230797) (lf 121506572230797)) (lf 105015777091751) (lf 6241869851) (lf 8523833403)) (node (node (lf 24741763391523) (lf 12885549120) (lf 24741763391523) (lf 24741763391523)) (lf 139101174472885) (lf 12986944728738600452128) (lf 3244303))) (node (node (node (lf 92918464454789) (lf 3539301) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 647245) (lf 16040943787)) (node (node (lf 84023517546408279781031942) (lf 94568200896536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766673) (lf 121510330785989) (lf 2007267)) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 68725718605909) (lf 1711436585126035516)) (node (node (lf 125905692565667) (lf 15033172035) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 15504023779) (lf 3424547))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (lf 97318390292621) (lf 7315497029) (lf 139104127639725)) (node (node (lf 48930482233365) (lf 139648178307096) (lf 48930482233365) (lf 48930482233365)) (lf 12282405043) (lf 8191327264458147414166) (lf 16980549813)) (node (node (lf 53330676293657) (lf 126455917625396) (lf 53330676293657) (lf 53330676293657)) (lf 103916399648923) (lf 139103322218653) (lf 9408965512754617893054)) (node (node (lf 8412526040113757855876) (lf 15435874376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 13134568224772871192612) (lf 3391797)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 57727649128487) (lf 126458065109076) (lf 57727649128487) (lf 57727649128487)) (lf 12953526449) (lf 8781695141208057757862)) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 12396576851988690042896) (lf 16040911023)) (node (node (lf 102814874558611) (lf 98967321215016) (lf 102814874558611) (lf 102814874558611)) (lf 1098981675520925874) (lf 53332287234073) (lf 16577650871)) (node (node (lf 2617548835) (lf 12482895930) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 73735) (lf 3244381) (lf 73735) (lf 73735)) (node (lf 8560118009301034123428) (lf 139653412798566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311429) (lf 15638241449)) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (lf 35737416605737) (lf 14698569875) (lf 1007735)) (node (node (lf 990879889489084556) (lf 98967589650476) (lf 990879889489084556) (lf 990879889489084556)) (lf 105015642742935) (lf 14832853203) (lf 16980598971)) (node (node (lf 55528894275619) (lf 123158187999296) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 123710025212065) (lf 3227927))) (node (node (node (lf 756683911430455428) (lf 3211631) (lf 756683911430455428) (lf 756683911430455428)) (lf 129205167022243) (lf 1695949) (lf 1941613)) (node (node (lf 100615985504407) (lf 105563317338136) (lf 100615985504407) (lf 100615985504407)) (lf 12953460905) (lf 1098999269854716114) (lf 2023651)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 12839366271999406669900) (lf 16980484285)) (node (node (lf 125905692598437) (lf 15435874371) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 15504007331) (lf 3326247))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 130303739125901) (lf 14832771277) (lf 16980484301)) (node (node (lf 10330573015638421438472) (lf 12215091254) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12550856883) (lf 9076798001593970114710) (lf 1135041811574325428)) (node (node (lf 88521357631641) (lf 105565330604086) (lf 88521357631641) (lf 88521357631641)) (lf 102816351084699) (lf 139103053652125) (lf 2089153)) (node (node (lf 88859811084653856798556166) (lf 14228774996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866527) (lf 130307497435301) (lf 3522869)))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 125358687682646) (lf 57727649128457) (lf 57727649128457)) (lf 811075) (lf 1908841)) (node (node (lf 11879456909) (lf 12214255623) (lf 11879456909) (lf 11879456909)) (lf 11879702695) (lf 15101206673) (lf 140203773485231)) (node (node (lf 120407194820755) (lf 11274838056) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 123709622509781) (lf 7919698008)) (node (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 9371954918371161129118) (lf 3547567))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 1026932878448541828) (lf 7315742763)) (node (node (lf 46732801122323) (lf 15301927012) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 51132995624981) (lf 1007715)) (node (node (lf 990895282853224588) (lf 11543273516) (lf 990895282853224588) (lf 990895282853224588)) (lf 9076653869361651925142) (lf 16846151899) (lf 16846250171)) (node (node (lf 29140078338053) (lf 139650862661696) (lf 29140078338053) (lf 29140078338053)) (lf 9298010295745849426076) (lf 15101272273) (lf 3424537))) (node (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422562) (lf 1794255) (lf 68726792429613)) (node (node (lf 118209782145171) (lf 10201194520) (lf 118209782145171) (lf 118209782145171)) (lf 3691421747) (lf 1761367) (lf 2056403)) (node (node (lf 14966579355) (lf 13087703092) (lf 14966579355) (lf 14966579355)) (lf 864792845361676440) (lf 139103053766869) (lf 14093884496544902529086)) (node (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (lf 106115691405495) (lf 59930430972003) (lf 3309867))) (node (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 6936768500368374268044) (lf 15906611405) (lf 139104127590573)) (node (node (lf 119307280507017) (lf 1597596) (lf 119307280507017) (lf 119307280507017)) (lf 12550824083) (lf 48934106603545) (lf 974935)) (node (node (lf 123705863954585) (lf 12214460470) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150619963546) (lf 9298154428528259072156) (lf 16980385985)) (node (node (lf 100617059377319) (lf 15034081376) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588483047582) (lf 9003056068993060733092) (lf 3522871))))) (node (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 16912449615) (lf 127005875364007) (lf 127005875364007)) (lf 1441187619047702576) (lf 61029808365607)) (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 778319) (lf 69826438324327)) (node (node (lf 972878684850667656) (lf 14362574934) (lf 972878684850667656) (lf 972878684850667656)) (lf 1387137825643986964) (lf 53332287332425) (lf 7986798679)) (node (node (lf 123705863938193) (lf 125356540198966) (lf 123705863938193) (lf 123705863938193)) (lf 35738222026797) (lf 69825498701855) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3391829) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 126458870415456) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 7047274537)) (node (node (lf 14027071633) (lf 1597575) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 5704933395) (lf 1958097)) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (lf 11437512780695877238806) (lf 123159866687640) (lf 8389615707)) (node (node (lf 12013854883) (lf 12885450816) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 53332555800609) (lf 3326221))) (node (node (node (lf 22541666230281) (lf 3391845) (lf 22541666230281) (lf 22541666230281)) (lf 10994736874783114616866) (lf 57729796874309) (lf 15906726059)) (node (node (lf 10182981044251920580612) (lf 17046757502) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106114751766697) (lf 12544200349672429731860) (lf 13651140118577370775602)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (lf 101717107974313) (lf 1810525) (lf 1711436586065690684)) (node (node (lf 99517145063587) (lf 14228676692) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 7181492323) (lf 3178785))) (node (node (node (lf 918820095555379332) (lf 3539315) (lf 918820095555379332) (lf 918820095555379332)) (lf 90671650296583557193433100) (lf 1053962173398220994) (lf 15906726061)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 3691405347) (lf 122610110881943) (lf 9224480056518695862450)) (node (node (lf 35736342749209) (lf 117659824472116) (lf 35736342749209) (lf 35736342749209)) (lf 94905178124557991190806554) (lf 123709890928797) (lf 17114816703)) (node (node (lf 8412526040113757855906) (lf 14362001480) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 140200686117047) (lf 13134568226422340206660) (lf 3260721)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 12953575601) (lf 131407143297191)) (node (node (lf 2214731785) (lf 1278087) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 1827023) (lf 17114718443)) (node (node (lf 1270064574955216914) (lf 16912711804) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 103916265447589) (lf 48933972287513) (lf 17114783927)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (lf 35738221977645) (lf 123710025195735) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 138553766936676) (lf 128104984289445) (lf 128104984289445)) (lf 97926681079912863791333380) (lf 15638257893)) (node (node (lf 1812127763) (lf 1695879) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 14295916691) (lf 1908913)) (node (node (lf 121508719730843) (lf 126455112319016) (lf 121508719730843) (lf 121508719730843)) (lf 105015777091735) (lf 6376087579) (lf 17114833147)) (node (node (lf 29139809902627) (lf 13893107776) (lf 29139809902627) (lf 29139809902627)) (lf 106115557073053) (lf 12986944728738332016672) (lf 3260687))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 745551) (lf 15772442795)) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (lf 12953460909) (lf 121510599237829) (lf 2007251)) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 68725987057749) (lf 16980599021)) (node (node (lf 125906229436579) (lf 15033983072) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956079) (lf 15772459235) (lf 3178789))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (lf 103915460059301) (lf 5167947789) (lf 16980484325)) (node (node (lf 10330573015638421454868) (lf 11275567144) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12550840499) (lf 9076798002144061571222) (lf 16443547861)) (node (node (lf 53330676293649) (lf 138550545711156) (lf 53330676293649) (lf 53330676293649)) (lf 105015911276699) (lf 139103053717709) (lf 2089213)) (node (node (lf 1368103) (lf 16912449608) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3424565)))) (node (node (node (node (lf 873787397950718084) (lf 3227973) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241161) (lf 138552693194836) (lf 57727112241161) (lf 57727112241161)) (lf 7121298999747529801888) (lf 9076843046387410583718)) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 15101206733) (lf 17114718383)) (node (node (lf 120407060603027) (lf 100066832859176) (lf 120407060603027) (lf 120407060603027)) (lf 1098979476296319140) (lf 6510288921) (lf 7919698008)) (node (node (lf 2885984291) (lf 13893058618) (lf 2885984291) (lf 2885984291)) (lf 106115557187765) (lf 140202699579551) (lf 3416479))) (node (node (node (lf 188423) (lf 3277149) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182341) (lf 128108541542568)) (node (node (lf 945853788618670227) (lf 15033171975) (lf 945853788618670227) (lf 945853788618670227)) (lf 35737416605713) (lf 1744981) (lf 974947)) (node (node (lf 990895282853224602) (lf 100067101294636) (lf 990895282853224602) (lf 990895282853224602)) (lf 135802505322647) (lf 16846135515) (lf 17114816747)) (node (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 15101321433) (lf 3277079))) (node (node (node (lf 1207006482650996740) (lf 3244399) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 837765199746654370) (lf 1679555) (lf 68726792478821)) (node (node (lf 118208171548823) (lf 10201096216) (lf 118208171548823) (lf 118208171548823)) (lf 11879653521) (lf 1098997070630109380) (lf 2023635)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 12839492372788973043788) (lf 9335178535360133824700)) (node (node (lf 99517145063557) (lf 15436636262) (lf 99517145063557) (lf 99517145063557)) (lf 69823216705567) (lf 15772442787) (lf 3408169))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 103915728511141) (lf 14832738501) (lf 16980484269)) (node (node (lf 88520954929289) (lf 12483526714) (lf 88520954929289) (lf 88520954929289)) (lf 12282388643) (lf 1777753) (lf 2023543)) (node (node (lf 106113677910173) (lf 12214362166) (lf 106113677910173) (lf 106113677910173)) (lf 7010609527555859234970) (lf 9298167940976811344076) (lf 17114603713)) (node (node (lf 88859811120685952419553286) (lf 14362001487) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 140200551833775) (lf 9003074085041039229124) (lf 3359031)))) (node (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 126458199326806) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1614019) (lf 7047274597)) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 1008921229322190992) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 13087604776) (lf 120409073868947) (lf 120409073868947)) (lf 34638307680295) (lf 119311441764505) (lf 852056)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 9371954918370892693662) (lf 3178761))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 963883583311200390) (lf 7449960491)) (node (node (lf 29138736029701) (lf 15435874311) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783085) (lf 51133264076869) (lf 1007699)) (node (node (lf 2214846491) (lf 13087637548) (lf 2214846491) (lf 2214846491)) (lf 9076626847213796245654) (lf 14967070875) (lf 16846119099)) (node (node (lf 55528894341157) (lf 589891) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 15101272225) (lf 3490073))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 1925327) (lf 68726792233005)) (node (node (lf 118209782210711) (lf 13892780056) (lf 118209782210711) (lf 118209782210711)) (lf 3959857203) (lf 52232775720983) (lf 2056371)) (node (node (lf 12819095703) (lf 12080185396) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 121510733455517) (lf 14093884496544902398014)) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 57731139264549) (lf 3391789))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 14832738445) (lf 130307497500845)) (node (node (lf 119309428072601) (lf 1278024) (lf 119309428072601) (lf 119309428072601)) (lf 6863008549520194945170) (lf 53332287348809) (lf 974903)) (node (node (lf 88521223381137) (lf 13893025846) (lf 88521223381137) (lf 88521223381137)) (lf 9224218816401005428890) (lf 9298167940976408625308) (lf 1843393)) (node (node (lf 127005338443943) (lf 15301640271) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 9003074083391570215076) (lf 3359035))))) (node (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 16913129596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441187619047702560) (lf 108203214755541699262988326)) (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 909391) (lf 13503516619794991923246)) (node (node (lf 7969822190145161576584) (lf 15033663584) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387141674136010772) (lf 6510288981) (lf 7986798647)) (node (node (lf 123708011454621) (lf 126456051843126) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 69825364451415) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222823) (lf 138553498501216) (lf 101716705222823) (lf 101716705222823)) (lf 55531042054213) (lf 7047258185)) (node (node (lf 7674638256168252833928) (lf 589831) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 102157552558725185994768402) (lf 1958065)) (node (node (lf 103914654638235) (lf 117659019165736) (lf 103914654638235) (lf 103914654638235)) (lf 11437512784544503480342) (lf 1794139) (lf 8389615675)) (node (node (lf 8338730055520019054755) (lf 13087801408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 12986944728738600517712) (lf 3162383))) (node (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 96218878664867) (lf 57729259970569) (lf 16040943843)) (node (node (lf 1237015) (lf 10470227992) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 12544182333624451366932) (lf 2023669)) (node (node (lf 4228112411) (lf 117659287601196) (lf 4228112411) (lf 4228112411)) (lf 101717107974297) (lf 53332555817045) (lf 1711436586065559612)) (node (node (lf 125905424130211) (lf 14362001475) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 6913024035) (lf 3277089))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238057828838834188) (lf 5436448837) (lf 139104127639781)) (node (node (lf 48929945346069) (lf 126454038577176) (lf 48929945346069) (lf 48929945346069)) (lf 3691405331) (lf 119311441649815) (lf 16980549861)) (node (node (lf 53330676293663) (lf 123157382692916) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559987) (lf 139103322218701) (lf 17114587327)) (node (node (lf 8412490009117514285188) (lf 15033172040) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 13134568226422340206628) (lf 3309873)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 123159530176596) (lf 26940786663461) (lf 26940786663461)) (lf 12953575585) (lf 9076870068535266394310)) (node (node (lf 3288473609) (lf 11274616839) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 1958095) (lf 16040943791)) (node (node (lf 87421711769747) (lf 17046929534) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 5973385241) (lf 16577781975)) (node (node (lf 8265006124671624773776) (lf 13087752250) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723839311925) (lf 140202833862875) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 139653278580836) (lf 128104447385737) (lf 128104447385737)) (lf 125908377247941) (lf 128108608659625)) (node (node (lf 5570256915) (lf 14227767303) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 14698602707) (lf 1712305)) (node (node (lf 121508719763613) (lf 138549740404776) (lf 121508719763613) (lf 121508719763613)) (lf 135802505339063) (lf 104576584825608357357961242) (lf 16980599019)) (node (node (lf 29140078338083) (lf 116561118134336) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472861) (lf 12986944727638820388896) (lf 3178773))) (node (node (node (lf 92919001391241) (lf 3359083) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649251) (lf 876623) (lf 16846250155)) (node (node (lf 100615582834835) (lf 100065759117336) (lf 100615582834835) (lf 100615582834835)) (lf 11879686289) (lf 9003002018649834406084) (lf 2007219)) (node (node (lf 10805829787) (lf 138550008840236) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 68725987057741) (lf 16980599005)) (node (node (lf 99517413531813) (lf 15301640259) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 15369789603) (lf 3227943))) (node (node (node (lf 385031) (lf 3375485) (lf 385031) (lf 385031)) (lf 95119232770189) (lf 7315628109) (lf 15906676941)) (node (node (lf 10330573011789929414664) (lf 11544002604) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170915) (lf 9076770979996205891734) (lf 16443547829)) (node (node (lf 10625612834976808763408) (lf 139650057355316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 105015911211163) (lf 121510330736797) (lf 17114833121)) (node (node (lf 30239724216359) (lf 17046683720) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 125909316706469) (lf 3473717)))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 139652204838996) (lf 57727649128485) (lf 57727649128485)) (lf 565315) (lf 9076870068535266164902)) (node (node (lf 9731940489) (lf 12080021511) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 1098981675319574692) (lf 5973286937) (lf 966760)) (node (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 9371954918371161194702) (lf 3449251))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 1026937276964839618) (lf 7449976939)) (node (node (lf 29138736029715) (lf 15033491552) (lf 29138736029715) (lf 29138736029715)) (lf 35737416572945) (lf 51133264076883) (lf 974931)) (node (node (lf 8117414157133615939724) (lf 102266124582956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7010591510958326464662) (lf 14832853147) (lf 17114816731)) (node (node (lf 55528357437477) (lf 126456722931776) (lf 55528357437477) (lf 55528357437477)) (lf 139100905906333) (lf 15101305049) (lf 3293463))) (node (node (node (lf 86321394720901) (lf 3260783) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 1794253) (lf 68726792478765)) (node (node (lf 118209782161559) (lf 13087473688) (lf 118209782161559) (lf 118209782161559)) (lf 7084346957107568115856) (lf 1098999269653364932) (lf 2023603)) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (lf 864792845495992488) (lf 123709890978005) (lf 2089087)) (node (node (lf 125906229469349) (lf 16912449603) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672799) (lf 8634112179769926238370) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3473789) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390243469) (lf 15906480325) (lf 15906480301)) (node (node (lf 101715631349911) (lf 12886179904) (lf 101715631349911) (lf 101715631349911)) (lf 12282388627) (lf 53332287348821) (lf 1040503)) (node (node (lf 123705863954589) (lf 13087719478) (lf 123705863954589) (lf 123705863954589)) (lf 9224227824150620029098) (lf 9298167940976811344028) (lf 2072801)) (node (node (lf 100616656707747) (lf 14362992726) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 9003074085041039229092) (lf 3408183)))) (node (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 138552827412566) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1630403) (lf 57731273498697)) (node (node (lf 11879456905) (lf 12483354682) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 1728595) (lf 1958125)) (node (node (lf 981871590655615122) (lf 11274879016) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 123709622509721) (lf 2056315)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 1843297) (lf 3211529))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (lf 32438747504683) (lf 1035941177349128326) (lf 109412288176133265261609002)) (node (node (lf 46730922074117) (lf 15436144742) (lf 46730922074117) (lf 46730922074117)) (lf 11879702701) (lf 51133264076821) (lf 1007667)) (node (node (lf 2214846487) (lf 11543314476) (lf 2214846487) (lf 2214846487)) (lf 9076653869361651826838) (lf 14698569883) (lf 9372081034554964132026)) (node (node (lf 55528894275589) (lf 1597512) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244535) (lf 8302034753247350751392) (lf 3522841))) (node (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 59926672416811) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187619) (lf 103367511432038939215151174) (lf 1859795)) (node (node (lf 14966579351) (lf 12080242740) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665770) (lf 139103053766813) (lf 14093884496544365527102)) (node (node (lf 125905692565637) (lf 647240) (lf 125905692565637) (lf 125905692565637)) (lf 106115691405471) (lf 59930430971973) (lf 3522861))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 8707655931444491223180) (lf 15906480269) (lf 139104127393965)) (node (node (lf 828750302635278472) (lf 1278031) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 6510288983) (lf 8523800679)) (node (node (lf 106113677893785) (lf 116560447045686) (lf 106113677893785) (lf 106113677893785)) (lf 9224227823600260169882) (lf 1826911) (lf 139654889996480)) (node (node (lf 127005875314855) (lf 15302516836) (lf 127005875314855) (lf 127005875314855)) (lf 1581121) (lf 9003074085041038983332) (lf 3391803))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28de27f851113c9 0x28e650684ff141d 0x28ee27f851511c1 0x28dc50c850113cd) (w 0x11862308014947b 0x8e251fc19d04ae 0x247a520c63103fe 0x187431489eb03fe)) (q (w 0x6140bb80889487 0x1e9c43587e0948b 0x1faa3f0c0770572 0x187438b4a4790e6) (w 0x43c987909493 0x1e4e39387448f23 0x1c62525c7970fd9 0x219c40d4a4d947a))) (q (q (w 0x293e00084510f0e 0x1192528c8731049 0x2042529c55b0ada 0xb6c18148118f36) (w 0x295e42e884894ab 0x1e243c34a598fde 0x21b43d447878002 0x1e2600080770f0a)) (q (w 0x79a52dc869101d 0x1c6a52ec005001e 0x21fc3fa4a5f8a0e 0xc84530c80b0feb) (w 0x213643f884c94c7 0x1c6a532c4b30dc9 0x1be438b4a6789ea 0x29ae439887094d3)))) (q (q (q (w 0x101c3a38a6d901a 0x29c6536840694df 0xc0a537c16b14dd 0x1e644154a7385ba) (w 0x29de525887494eb 0x17da53cc1b90601 0x7742fb4a7b8ce2 0x97c2024a7d8ce2)) (q (w 0x8ca12fc35f0e8a 0x82a53fc2d306aa 0x13c46c4a818346 0x2a160de83009507) (w 0x6d41804a878726 0x24fc1d688fc9513 0x2a3602d82849517 0xde2547c63313d1))) (q (q (w 0x21ac3ce4a918222 0x1e7603b80470f4e 0x1b12549c04101e1 0x18944f54a9590be) (w 0x2a660c58088952f 0x1fc254dc4ad09a5 0xc042618a9d94ea 0x1d2c35f85e10bbe)) (q (w 0x178c2614a9f8e8e 0x1e5c3f688270602 0x21ba2f1ca9f10ea 0x21cc3dc479790fe) (w 0x12a427447eb8fd6 0x2a863cd87f2953f 0x1192551c50313c9 0x17d2552c5690ab2))))) (q (q (q (q (w 0x1d363a68465085e 0x220c3fcc8690ff1 0x2aa62b88754954f 0x1d32555c4a909d9) (w 0x1d3636c872f0e62 0x37a556c2f70029 0x1842557c1570162 0x17da558c5cb0c5e)) (q (w 0x21f2559c1d70c66 0x1e6c3fd487d90fe 0x2ad617883128ff7 0x20f255bc4a909dd) (w 0x16a4438c87110e6 0x20fe420883e9573 0x1022531ca630809 0x15942694abb94da))) (q (q (w 0xcf40ae80e0957b 0x21b440c4abf8672 0x2b0603b84510f52 0xc4a561c3d10eb9) (w 0x17543724ac58dae 0x1ec643587b0958f 0x2b2637586f11429 0x2b2e1a883531231)) (q (w 0x52547ca8f123d 0x211a4c7c98f113e 0x12b405a484790d2 0x2b3e27a8718959b) (w 0x2b4645889f30111 0x27a2569c4f90e31 0x5256ac95d03ae 0x73c4a549c5938a)))) (q (q (q (w 0x2b6636f85fa95af 0x24e256dca471019 0x1f7256ec2c905a6 0x21b43e047dd90e6) (w 0x2b7e37685f68f83 0x1eda570c70b09d9 0x12ac269478f8f1e 0x2b8e17783108f6f)) (q (w 0x2112572c1c50621 0xb04044484590e6 0xb040fd823895cf 0x2bae1f0833695d3) (w 0xa74576c1530111 0x7dc17a833695df 0x2bce36b833e95e3 0x7ec575caeb07c2))) (q (q (w 0x212442e882895eb 0x2bde1ef80889053 0x9ec13e847f00c9 0x2bee52c85e895f3) (w 0x2bf60fb82f50679 0x1daa42ec85d10ed 0x1af43a34aff8c1a 0x2c0e39387469603)) (q (w 0x2c16390865b0e89 0x100a1bfc73906fd 0xecc1884403877e 0x7fc11b43b38dd6) (w 0x1c341fb833a960f 0x73c164823a9613 0x2c3633685f69617 0x17d2587c1c9062d)))))) (q (q (q (q (q (w 0x1bf438b4b118b96 0x2c5615180889627 0x2c5e17d82f90029 0x2c6616481d30475) (w 0x2c6e1c6838f129d 0x131a58ec38f11d1 0x7ec0444b1f953a 0x2c8e1ed833a9643)) (q (w 0x2c9611c819b0475 0xf9e1f383e90111 0x24da1f4c87d10dd 0x1c62593c38d0706) (w 0x13fc38c4b298df6 0x1cbc39884649657 0x2cbe36f84d2965b 0x2cc60fd83eb066d))) (q (q (w 0x222599c3ef0675 0x54c58a4b358576 0x1c5a58ac37906fa 0x160c3ae4b378c36) (w 0x2bde1ee8af69673 0x2cee39987391469 0x15c437484a909a5 0x2cfe125837c967b)) (q (w 0x8c25a0c5070e31 0x4440444b438386 0x2ab617a8aac968b 0x2225a3c2d30829) (w 0x1c625a4c3f107e6 0x1c3419d4b4b8dfa 0x1e5441284c6969b 0x102438c880d0d6e)))) (q (q (q (w 0x20960eb83148f2b 0x4da5a7c3851341 0xfac1bb4b5184e6 0x2d561cd837896a7) (w 0x17da5abc81908a1 0x1c4c19d4b598b9e 0x2d161248b4496b7 0xde25a9c24916a5)) (q (w 0x2245aec11107da 0x1afc3a34b5f96a6 0x1c0c1e8832296c3 0x2d96434882696c7) (w 0x6044d94b6790ea 0x1ddc5074b6982fe 0x2db6315871c96d7 0x17a452cca590601))) (q (q (w 0x1b2402d8b5e96df 0x1bdc5174b718d9e 0x2dce38e87190c4e 0x2dd635c86bf0eb9) (w 0x1d7a5bbc72b06bd 0x13823afc7610d66 0x14f42cd44e18942 0x108c2fe476182b6)) (q (w 0x21a443a4b79883a 0x2df6390874496f7 0xc025bfc5c30bcd 0x23f25c0c2dd0706) (w 0x11425c1c71d0a22 0x243a3c1c783102e 0x2e1638b86f70ee2 0x2e0e5c28b83120d))))) (q (q (q (q (w 0x2e1634881ff0c21 0x1bdc37e890f11e6 0x242c38c85cb0dea 0x188c28888ed1212) (w 0x2e0c30d862b0c4e 0x7fc30a4b8791fa 0x19842e685f49713 0x2e3616180889717)) (q (w 0x1ff25c7c1c70bed 0xf2c20247978f2e 0x2e4e06980889723 0x2e562c684af09d1) (w 0x2e5e34585d10c1d 0x1c625ccc6f70e31 0x1be438c4b9b8dea 0x76421a85fa973b))) (q (q (w 0x16c42764b9f8dda 0x12a40688ba189a6 0x17dc34f86109747 0x2e8c00a81c703f2) (w 0x231c376870f173e 0x140428b8903120a 0x243c5cc84f50a16 0x242448585cb0ee2)) (q (w 0x18ac313862311da 0x186c5c3890711fa 0x2e0e47d888d1706 0x1cbc398842f08c9) (w 0x12ac26b4b87899e 0x2e9621784ce9747 0x525c3c6db170d 0x1eba5d3c1df0396)))) (q (q (q (w 0x4062878110d6 0x1ebe0518088818b 0xf643d688591009 0x19142324ba980ee) (w 0xe4c1804bab88f6 0x79400381ea975b 0xbcc1ed837883cb 0x20b643f882c83d7)) (q (w 0x2e8a5d7c0c1060d 0x2aec3a24ba38ab6 0x1aec3a24abb82d6 0x28725d9c5e71763) (w 0x1c443898a1309f2 0xd401b8324976b 0xc3c3678318976f 0xc663178232861f))) (q (q (w 0x1bf45dcc5110e35 0x1c1c0f883209777 0x2efe28b871c977b 0x1c725e0c0d70679) (w 0x5ec54c4bc38a22 0x11dc01484389533 0x76411b85f70bf6 0x18bc5c74bc5973e)) (q (w 0x9341414bc78b96 0x296c3dd4bc98746 0x1ef642087bc94b7 0x28a25e5c1570245) (w 0x68c12d4bcd8eee 0x18c1424bcf8542 0x11443c5881c97a3 0x101240ec8350f17))))))) (q (q (q (q (q (q (w 0x7dc19c4835870a 0x2f5607a823097a7 0x1c6a5ebc4f91651 0x2f6e2858bd98c46) (w 0x2bec5c04bdd8df2 0x2f7e285871c95f7 0x23ac5f0c0c1098d 0xcf43cc834d1056)) (q (w 0x545c080db0fe2 0x71c0ec81a9084a 0x19e42fb85f503fe 0x189c3158a2f1262) (w 0x1b6436886c917be 0x1ccc4d188c50dba 0x28844ee8a0b165a 0x1e66285872d17ae))) (q (q (w 0x24c25f1c0630275 0x109c57d81b90c62 0x1e6430d862d145e 0x1bf44c587791376) (w 0x1ccc4d186b50d6e 0x17da3ccc72d13de 0x48c09a4afb8c5e 0x25bc3cc871897cb)) (q (w 0x1e6639689ef0a16 0x2f9e06b834d0675 0x27bc3cc8bdd1465 0x1be451947998e5a) (w 0x2fae06b833a97d3 0x3b25e5c0b11795 0x13ba5f6c50902d6 0x1bf438d4bef81ae)))) (q (q (q (w 0x206e40d845097e3 0xcf25f9c6fd1315 0x20a42634bf581b6 0x1c6c35a86b70bd2) (w 0x142c2ec8b728bd3 0x18b42fb48298e5a 0x2fe60ee831697ef 0x24c25fdc50b16d9)) (q (w 0x1b643648bfb1566 0x20a451786790f32 0x1cb44ee8a0b165a 0x1f5e43487d68f33) (w 0xce2414c6fb0e35 0x187438d4ab383fe 0x1cb43cc89ee965b 0x2ff633f8bd08f33))) (q (q (w 0x1e9a5ffc0d10169 0x124c03b882110d6 0x20860ad81228927 0x1c72600c51116e5) (w 0x1ea403b4c0389ea 0x1e6e3cd87be8f53 0x1d345c3861b1805 0x1e6450b8a530d92)) (q (w 0x1cb4505872f13ba 0x1eee43487ba8e9b 0x17943dfc85d1091 0xb2c15e80889093) (w 0x294e5b384c490bb 0x29ca5b3c54d1451 0xb6c5d64a738712 0x30162a684c4970f))))) (q (q (q (q (w 0x171e2e285c7149d 0x179a603c39d0621 0x1b3426c4c098f7e 0xea418744d189a2) (w 0xc5437184d489b3 0xef41a04c0b8de2 0x303e1c38792981b 0x7aa608c3891605)) (q (w 0x1b1c18a41eb8e76 0x304e19b833b0446 0x2bb260ac4b10169 0x2bb619e833b054e) (w 0x305e19d822b0681 0xc9260cc57109a5 0x1fac1814c1b85b6 0x296c20447eb81e6))) (q (q (w 0x7b41a04c1d81e2 0xbb41cd8316983f 0x142406087ea9843 0x207e40f84508fd7) (w 0xc3a611c38f1375 0x12a42924c25869e 0x192613c4d709a2 0x2a742624c2988fa)) (q (w 0x262a616c3031857 0x166a617ca330e0e 0x30c627784f1095e 0x183a57ac34915e9) (w 0x2052619c7090d22 0x1e04000481590ce 0x5f409d478190d6 0x1c843ae4c3580b6)))) (q (q (q (w 0x1b1c3658b88986f 0x30e619982389713 0xb540be804f01fe 0x30ee1fb83f50112) (w 0x1b2c0fe86930c21 0x92c0d34c3d8d8e 0x70c125827a987f 0x1b9c0ec85f69883)) (q (w 0x311632582569887 0x311e063857f09d9 0x1d1a624c6b90e31 0x1acc5bdc7ed16f6) (w 0x312e62487190606 0x20ac26286b70e31 0x143c06087f11082 0x31241814c4d8a8a))) (q (q (w 0x143c0608c4d189f 0x227c0444c4d8726 0x31462e58c32913f 0x30b635c86b71859) (w 0x10f2629c7731451 0x172c19f861501ae 0x15da62ac62f03fe 0x183a2bbc57d08ae)) (q (w 0x1dcc4d9457d8b96 0x1c64359874698af 0x1fb4434887518b3 0xe4c6248a8918b7) (w 0x312462d830098bb 0x7f434e86109893 0x317e231857498b7 0x318622a845f0ae9)))))) (q (q (q (q (q (w 0x17e2631c6f90e29 0x130a2ffc5ff0d96 0x1c7235ec7470d7a 0x6f46244c658a0e) (w 0x141c3b98393136a 0x2452633c54518ae 0x2e744db4c699696 0xd3445189ad18aa)) (q (w 0x18cc45189ad1876 0x30ee283870d069a 0x30ec62acb4b12e5 0x319c3b988d31232) (w 0x315c2838c5d18c2 0x151425a87410aee 0x13c0534c3b989a 0x30ee3b88c3a98cf))) (q (q (w 0x31ae1fa83f70111 0x26a2573c2d115cd 0x18ac4544bdd97ba 0x2a5c48f4c6d9122) (w 0x18ac311892c952f 0x2a944764a97952e 0xb6c5444c6f923a 0x6f40da892a98e3)) (q (w 0x31d6285871a98e7 0xf840444c778c56 0x1bdc5f44c7987c6 0x14cc29884e897d3) (w 0xef4341875a8a67 0x31f6556833c98f7 0x31fe0bf818d0aed 0xce25bdc72116f5)))) (q (q (q (w 0x33c07f4c8183f6 0x32162858b4a9907 0x290406b804d18f9 0x1bec5f48a2103fe) (w 0x31f646289dd0dea 0xcec19c80d31641 0x321e5ec8a329643 0x2ab463c8b210e22)) (q (w 0x2774505804f009a 0x2ab61698c7d118a 0x31f45568a41190d 0xd2c498850b05a6) (w 0x142c642898b16da 0x279a556c8eb13de 0x31f628585070efa 0xa42fd4c879732))) (q (q (w 0x2ab66438aac9913 0x26a4643c50b1731 0x313455689bb1917 0x142c4d44aad9876) (w 0x74c2e585f89877 0x323606884ec989b 0x17c0958b1706f9 0x324639d8464991f)) (q (w 0x1c6a649c5071695 0x325e37e8c958c52 0x29c23e805b0af5 0x326602d81308af7) (w 0x326e37d86fd1301 0x3276229845b0ae9 0x327e29a853706f1 0x327c098805f162d))))) (q (q (q (q (w 0x2d141404ca18a6e 0x15d423e8131168b 0x327463085771942 0x141c27c8a189947) (w 0x329e23d8574994b 0x31842bb8ca11946 0x141c28788e29943 0x2fce37b8bf29947)) (q (w 0x1b741ba4ca98e32 0x224124837b86f6 0x3274650812902ea 0xa122bbc577075a) (w 0x2d2c49a4ca18ca6 0x32b665187189957 0x4c23d6c8590f59 0x32be088837b04d6))) (q (q (w 0x1d1a020c0410201 0x1b542784cb18e42 0x2bdc65744eb89d6 0xeb40c384f18112) (w 0x2e9a657c2cb057a 0x32ce09882850226 0x1e9e3d3886b0f89 0x1c620b7c07702de)) (q (w 0x32144d44cb58a16 0x1f9265cc973196f 0x141c4f34cbb90b2 0x32fe38c8cbd8a16) (w 0x11062d3844109bd 0x17fa26fc7a700ed 0x330630d87a78ce2 0x32fc5f987731971)))) (q (q (q (w 0x3316315871a9987 0x323a663c1830aed 0x93439d82810742 0x22a4647c665154a) (w 0x142c4f089bf154a 0xaf416584f09993 0x142c45489e11992 0x12d463f88fd072e)) (q (w 0x402278c50b0e82 0x17c01481311796 0x27a433485f90872 0x6a436285c10bba) (w 0x29cc180861b0972 0x204c42f87f30e2e 0x15641d68aa510fe 0x2e0c437887b0ad2))) (q (q (w 0x264439383891822 0x142c4f089bf09e2 0x1bf416d8b4b09ea 0x32e463f8cc30a8a) (w 0x323a25cc741096a 0x25f44bb8aa5113a 0x2e643ba898a89e3 0x32e425c89790a16)) (q (w 0x143c38c44b99986 0x1bf464288d90b83 0x3041c48c4a8bbb 0x177625c85dc8bf3) (w 0x23cc4b88caf09e1 0x30462583810712 0x22744be88cf0a16 0x12e465c85dd12f2)))))))) (q (q (q (q (q (q (q (w 0x1b9225cccc30a8a 0x2e644a844f1834a 0x1fce313871a8bbb 0x1df449c485f9296) (w 0x12e66618aad0972 0x11cc2bdc0270af5 0x44c2ba8285002a 0x16c1258bab0252)) (q (w 0xddc1bc8c9f059e 0xe8439c83ef16be 0x2a9664e8c6105e6 0x130c4da84250f4d) (w 0x1adc0d4861b0bc6 0x141c38c8c490e3a 0x21a4413838905ba 0x26342f1cc1110ea))) (q (q (w 0x12d425c8545154a 0x209e4d988a30e82 0x26ec37b8b411365 0x15ec1424827904e) (w 0x1adc61583048af7 0x7a2552c7190d72 0x31842bb8cb30af6 0xa045e8819d08e6)) (q (w 0xeb42ba847d08f6 0x331c20a8349198e 0xf6c1798c9f05fe 0xb343a084b5075a) (w 0x15de0608aa488fb 0xd2c5e888890352 0x22dc19b8507059a 0x11ec23e803b007a)))) (q (q (q (w 0xbcc1ed8c9f0aea 0xeb42a284b50e82 0x9ec29b8baa88fb 0x31240d48131050a) (w 0x16c37b89a30712 0xf9463c81830e32 0x12d464e8c610a8a 0x312a2bdc3ad0e82)) (q (w 0x17e44754bab8182 0x30ae3b985f99346 0x30aa624c4150696 0x12d42a28c4918fe) (w 0xeb42bd8b990e82 0x12e44138cbd08fa 0x186c348861688fb 0x1be4462871d117e))) (q (q (w 0x141c38c8b990dea 0x12e601e803f116e 0x209c25c82cd08f9 0x322c3b889ba88fb) (w 0xdda2bdc47d0973 0xbcc413c73b049a 0x209e1d088269857 0x30ec38c4c4985e6)) (q (w 0x227e4ca889e9897 0xbcc01d803d066d 0x13aa630c89f0112 0x1df42bd4c7f81ae) (w 0x294c3a3447d88fa 0x231438683408af7 0x15da529c03b007a 0x37419d45778a1e))))) (q (q (q (q (w 0x143c4704c8b8e26 0x11f45c14c8f89f2 0x327630d871c88fb 0x252428387730bb9) (w 0x2ab423e89390efa 0x1f9442c87c688fb 0x13b436f86108bbb 0x206443688528f8f)) (q (w 0x26a23f2c4510d0e 0x12cc05a481998ee 0x542328111019a 0x92c1268b170112) (w 0x9f45e8805f0492 0xdda556c3a1050a 0x16c5564caf8e76 0xdea556c3a1050a))) (q (q (w 0x1994232811716a2 0x32425a8c3a10cee 0x2c5c1bd8377022e 0x9ce02f82731923) (w 0x4da659c3a11869 0x32425a2c3a1168a 0x2d14031805f04de 0x2ab61d08aad1966)) (q (w 0x2ab25a2c24b06ed 0xafc0444aad96a2 0x17c6484cc3859e 0x32461d0806304d6) (w 0x2d2a54ac87f1529 0x1cf41bc4cc78a1e 0x542328b170226 0xa14125824d00be)))) (q (q (q (w 0x2c5e1d0827d17a2 0x9ca664c3a10275 0x330a139c3a100c6 0x333609b8ccb8222) (w 0xafe4d982bf1489 0xfac1f68cb30111 0x269c23e88f7155a 0x32ce65c88a3135a)) (q (w 0x1ce4667cb991375 0x2da40be850716be 0xbcc45189ad0742 0x32ce6598cb911ee) (w 0xfe22f1c54d0bc5 0x334603e807b0ee2 0x1b6c57fcaff0681 0x164457084eb0dc6))) (q (q (w 0x26c44db80d70a3e 0x1bdc37d86f91376 0x214432f4cd38dea 0x1146228881710d6) (w 0x26342f184b91365 0x2da447b44b99966 0x3344635465f8bc6 0x214602d813a902f)) (q (w 0xfac1f683a10112 0x1bdc40b89ba90d7 0x26342f187191366 0x228c4d6847d10d6) (w 0x12e4469850f1972 0x2c5c1398cc8902f 0x119408b837490d7 0x21ac09d806304de)))))) (q (q (q (q (q (w 0x9be17983a11892 0x1b3c659c0db0675 0x172c2fa8ba706b6 0x177c4da85ff189a) (w 0x1d145f08653084a 0x26c44db88751056 0x1bec37c88691082 0x1fc430d86f50d6e)) (q (w 0x29cc38e87190fda 0x9bc4c687270712 0x11f417f88f7102e 0x32e445189ad134e) (w 0x12e446980c10a1e 0x32e41f78cce902f 0x2e9e25c88d30a1e 0x1bdc0c28c6b1375))) (q (q (w 0x26342f187191366 0x32e445189ad174e 0x234c47b88170a1e 0x2745af4ba78972) (w 0x119400a84770062 0x1ce41bc81170226 0x9ec1258b991376 0x15dc0d48b1704e6)) (q (w 0x143c45189ad134e 0x31241d082f3102e 0x12e446988f7174e 0x19dc14042739972) (w 0xdd423281250aef 0x29145af82490e7a 0x9cc2a689b3030a 0x269c17983a11892)))) (q (q (q (w 0x205c65c88a3135a 0x1842092cba711ee 0x81434e876b0db2 0x26ec4d889b70b22) (w 0x1bec37c861b148a 0x1c744d986f50dee 0x4944c685e30e32 0x228c4d688f7174e)) (q (w 0x12e4469850f1972 0xfb46614125902e 0x49465c88a3135a 0x9cc2f1898c84e7) (w 0x12e61fb8cc286eb 0x58427a86af0b7d 0x11f44dd83f91732 0x228c4d684b9053a))) (q (q (w 0x26cc13981251972 0x173c0d3427386ea 0x1b441ad833886eb 0x2245af82bb0536) (w 0x333225cc3a105e6 0xe8445181251922 0x269c13989ad08fa 0x205e6698c4a8d5f)) (q (w 0x17fc13b82750275 0x194c21285df136a 0x21d44158745098e 0x1fc435b88691082) (w 0xc0c38c861b0fda 0x234c28780c10e3a 0x11f42f189b3102e 0xb7413981251972))))) (q (q (q (q (w 0x1abc4c683890e4e 0x3dc1a0427391ee 0xfac14d86d10672 0x22417983a116be) (w 0x26b432f8173131a 0x9cc0518cb91146 0x28c57740f7824a 0xd04113835a84eb)) (q (w 0x12e4368815115da 0x28c17983a116be 0x178c15f422784ea 0xbfc07b8227131a) (w 0x49465c88a3135a 0x2a9207bc8f704e6 0x1ff2092c54d0a0e 0x9ce3f4822790fe))) (q (q (w 0x1c9c1c48a7306c2 0x9de4c1899b05b6 0x2d0215fc3ad1869 0x32f45cc44b997e6) (w 0xf9c25c877d1452 0x18a438b42bf857e 0x9dc08581348bc7 0x197e409880284ef)) (q (w 0x3044085887b06c2 0xe2425f81350d5f 0x11f415f80f68fdb 0x1ff60d48124857f) (w 0x22436786c91521 0x9f44e8824916f2 0x2e62401c1a90372 0x27344ee88178a0e)))) (q (q (q (w 0xafe15f847d155a 0xafa415c57f0ed5 0x2c4a15fc0f70ee6 0x1fb413b4a918c52) (w 0xb6c5a5872107a2 0x12e44c18a291336 0x11f407b83ad057e 0x3dc3be80f70ee6)) (q (w 0x31e423e8c3484ef 0x9dc1d6834b082a 0x13d42df427781ee 0x12346498b4b13f6) (w 0x16fc4fd42bf8912 0x282c5cc84f50a0e 0x25f41a5841507ca 0x9dc2468489057e))) (q (q (w 0x9de07b83ad08fa 0xafe1d6885115ed 0x12e65a88b411399 0x1ff23f6cca31695) (w 0x233c4c1886b0182 0xafe15f87ed12ee 0x1c623f6c04b0461 0x3042a68389185a)) (q (w 0x328c467898312e2 0x11f465182bf1696 0x3da15fc27701ee 0x215fc2bf0efa) (w 0x331c46e47858f0a 0xafe13b82bf12fa 0x273409284b91005 0x1df439c89dd0dee))))))) (q (q (q (q (q (q (w 0x247409d805b16be 0x105446b83490182 0x11f41ed826f05e6 0xafc13b80f7075a) (w 0x1dcc5b385f884df 0x3dc65e87190dee 0x3dc3be826f04ee 0x1c3439c876a84df)) (q (w 0x280c36c860e8973 0x1be430d83e50ed6 0x1c6438e8a0b0dea 0x122c46e850f1732) (w 0xafc137848f091a 0x1da07bc27701ee 0x3dc5c1426f8f5a 0x9de01d8aae81ef))) (q (q (w 0x311215fc48d0ec1 0x107c21f45f9854a 0x10f620f843c887f 0x16722cbc48d0b2d) (w 0x12342cc459d891a 0x175e21185d68b33 0x10da21dc41d0875 0x12342cd4437883a)) (q (w 0x1d866528a388b37 0x81a105c03d0415 0xf41044207807a 0x1eb61508a808413) (w 0x38a06fc03b01bd 0xec07040e38076 0x1276244849c81c3 0x14a028c03900a1)))) (q (q (q (w 0x107421c40538072 0x1ff63788ab48873 0x12e2401c6e91745 0x18c461e44b987de) (w 0x21ae3778a7c90a3 0x32a064c0350191 0xcc02340cb806a 0x10ae20b842a808f)) (q (w 0x162a2c4c4850b11 0x121c343458b890a 0x10b620b842c8d0f 0x129a2e4c41b0b91) (w 0xdc0fa44a78832 0x7ce01b81f283eb 0x1a2251cc6271485 0xd245744689890e))) (q (q (w 0x29f63198b189487 0x2cc2540c2e316c5 0xbcc5a94aa585e6 0x2abe30e8b7e955b) (w 0x3132574c66b1791 0x1c2462d4aef8c5e 0x2c664918c6e962f 0x20a2598c6f91491)) (q (w 0xcc3ce482989fe 0x2d461d08b708f3b 0x1f922e3c41b0b8d 0xbcc5af47e5890e) (w 0x2d7e0048bc496a7 0x1102590c34d1641 0x1e34000444189fa 0x1de3d580768003))))) (q (q (q (q (w 0x129a0ccc7cb0331 0x20c429744a79046 0x172642185c88a5f 0x1b1231fc84f0c7d) (w 0x218c362478d90c2 0x1b1643286c48f57 0x14ba31fc87f0c7d 0x21cc3ff452f9082)) (q (w 0x1e36439878c8f97 0x1eaa0ccc8690331 0x204c3ef47ab90d2 0x1f6640987d88fbf) (w 0x1e123d1c86d0f45 0x21b45ab478590da 0x129e43684a68fff 0x1f3a3d9c8670f65))) (q (q (w 0x219c2e447cf90ce 0x204e42c88568b93 0x1f22411c83b1071 0x20ec00047c99076) (w 0x1e9640487a48003 0x1f4a3e1c8090f85 0x108c00a47d39012 0x107620e80148847)) (q (w 0x5222ac4550029 0x107c00a44218842 0x117e22f8014883f 0x52404c9c10029) (w 0x24f400a4831937e 0x20ee48e80149073 0x52420c9dd0029 0x23ec00a484393a2)))) (q (q (q (w 0x215e4ea8014909f 0x5242cc9c90029 0x269c00a486192b6 0x21964bb801490c7) (w 0x52433c8d70029 0x273400a486993b2 0x460088464802b 0x1192004c00908c9)) (q (w 0x229423240138026 0x10fe245843e88cb 0x1eb221ec48b0879 0xfc20f47ad807a) (w 0x20264558808883f 0x20c2232c8ad08c9 0x225441c48319152 0x20ee448883a9073))) (q (q (w 0x210a420c8c51081 0x223442748439176 0x215e45f8856909f 0x271242cc8b310b1) (w 0x2264430486d9162 0x218e451886290c3 0x219a432c89d10c9 0x230443448679112)) (q (w 0x5645b801490d3 0x2d4a439c62b177d 0x240f4487f8742 0x9ec33286710026) (w 0x19640e0488d8502 0x1e043c387cd1036 0x19601680648383 0x117a3c0c41d09ad)))))) (q (q (q (q (q (w 0x1b4c30b47cd823a 0xb6c19046138c26 0x229616d83228c2f 0x22ae36786e309ad) (w 0x22c636486db09a9 0xdea46bc2f906f9 0x23ee57b80890222 0x12b406681190169)) (q (w 0x1bb42fe491d85f6 0xaf416588fa927b 0x12c053495b872e 0xfbc39c837692ef) (w 0xfb41bd49a785e6 0x1f341bc49bf8222 0x11dc26b47cd8e7a 0x11e426b49c188f6))) (q (q (w 0xb7c1708786938b 0xbec17c845e9393 0xbcc1f7837e939b 0x1bb42e686e486ff) (w 0x13b4387843e93a3 0x144446c49d589d6 0x145c4f349d98a2a 0x23824eec9d911c6)) (q (w 0x23625a9c5010a2e 0x27ba551cb531546 0x2d5e4758b538a2e 0x2d8e4bc8517119d) (w 0x150a5b3c4ff13ed 0x291c3fb4b718e7a 0x2de616d88a50606 0x28ec50c850311c5)))) (q (q (q (w 0x5428a886696ff 0x23ac28a8a289747 0x260c28a88ce974f 0x219c2818858978b) (w 0x278428889fa9793 0x2d9e5b389fa987b 0x31164fd851511b9 0x31361258caf0025)) (q (w 0x1c441bb824b0411 0xbcc19b833b0da2 0xb141aa841498b7 0x21740698c5a98df) (w 0xd2c6378415057a 0x2cba15ec3db072e 0x17443284b2f8d96 0xe845464c5b8d2e))) (q (q (w 0x4041158102951b 0x7b419280c70457 0x1b2436d84d29923 0xe8402d827a9973) (w 0x1bd45558c9a9993 0x288c31489289557 0x333e3818320999b 0x17ec2fb84770871)) (q (w 0x23bc1c288f499a3 0x335612187e499a7 0x335e0098011109d 0x33660098011131d) (w 0x91241ac2b31069 0x631e80010fb6 0xc42122c2ef10d1 0xc0a3edc2ef0392))))) (q (q (q (q (w 0x291c5444cdb8182 0x244314cdd901a 0x218266fc0130022 0x338600980110012) (w 0x210a671c4a50989 0x2466c4ce58022 0x339e0d086e499b3 0x82259cc7011671)) (q (w 0x444324ce9854e 0x33ae4be80130012 0x3382676c1b70bcd 0xf1459c4ce192c2) (w 0x2466b4cef8e56 0x337e4d68cde99af 0x33c639786670ea9 0x20ea679c3bd0829))) (q (q (w 0x33d600480130022 0xc3a67bc3c50eb9 0x1a0c3084cf983b6 0x33d64918cf499f7) (w 0x10a626384290f09 0x33f620c841b1529 0x33fe24384850eb1 0x5060a081430eb9)) (q (w 0x2e62680c8370b11 0x1b9c3aa4d038a1e 0x1db44dd467b8cf6 0xf042024d058ef2) (w 0x1ddc4fc4d078562 0x5941e184069a13 0x131423484c69a17 0x120c24285ac898b)))) (q (q (q (w 0x108421186e48b5b 0x343e3b68a089a1b 0xd625e6c76d1799 0x344618b830f05d6) (w 0xc4a689c6290e39 0x3c268ac2eb0686 0x16a268bc0350066 0xf1441a45478a8e)) (q (w 0x34663b688ea906b 0x346e16e838306c1 0x3476022816901e5 0x206a60fc3bd183d) (w 0x1bf44a94d1f9392 0x4c0048ce49a43 0x337a672c9ff0ce6 0x19b46724d238ce6))) (q (q (w 0x1cbc3988cde99cb 0x349e37b87169a4b 0x278a694c16b080d 0x444344d2b8c56) (w 0x34b650380130012 0x1da697c165080d 0x12bc3724d3182d2 0x273c45c8ac09a67)) (q (w 0x24ec5604d3593fa 0x130a49dc9411126 0x219269bc419082e 0x12142d34d3985e2) (w 0xe9c4774d3b8906 0xf945a64d3d8752 0x154e40e8552969b 0x28ba40ec51713c5))))))))) (q (q (q (q (q (q (q (q (w 0x252269fca230ee2 0x10226a0c9070762 0x1d6a6a1c2b702d2 0xe244ab4d4587a2) (w 0x1a5c3b54d47870e 0x6b60d687849a93 0x18426a5c50b11b1 0x353638885d30406)) (q (w 0xac615883cd0809 0x2b026a7c2cd01ed 0xd82445c88b11f2 0x4f61e18407027a) (w 0xc3a47ccb13119d 0x15fc61b4d5186b2 0x35561d488f49aa7 0x2aea6abc5cb10d5))) (q (q (w 0x1bf44bc4abb8566 0x356e37b89ee9ab3 0x2e626aec3a91705 0x15345374d5f89ea) (w 0x30162848c0494df 0x207a6b0c3b1062d 0xd8431d810d0f86 0xaa410347c386be)) (q (w 0x33b632d8cec9ac7 0x1d626b2ca770601 0x1d126b3c7010b06 0x33b432d8a5710ee) (w 0x72455a898e90ef 0x255449b830f03b6 0x35a61c0838f0722 0x35ae36586df09a9)))) (q (q (q (w 0x35b617a82f70839 0xcf2129c253034d 0x2e4a6b7c2eb068e 0x31e419c833b040a) (w 0x11d465c4b938696 0x1b3c55e4d719162 0xc126b9c5210dc6 0xbcc5914b1f963e)) (q (w 0xb6c1e583229647 0xb5616a8b8c9aeb 0xde25c6c1a304ad 0x2d126bbc2fb0226) (w 0x35dc4348b4585f2 0x6c00e8b1e9af3 0xc140118be08037 0x3cc3dc8a4714a2))) (q (q (w 0x2e3200dc0bd0036 0x5ac3f5401d8542 0x1fae1c38d68860b 0x2c7e1c7838712a9) (w 0x2e361e48167080d 0x10723d5c7ab10e9 0x18cc5864d69886a 0x35f60eb8c249af7)) (q (w 0x27526bfc6e309a5 0x18526c0c0c70afe 0xbbc6b44d838b96 0x35a618a8c0b05e2) (w 0x36160e581df08c1 0x361e0ea81c5131d 0x1fa26c4c4750bfd 0xb6c53c4d8b952a))))) (q (q (q (q (w 0x1354014810494f3 0x363e2e886e49b1b 0xeca6c8c4a9099d 0x58464543b3839e) (w 0x13ac2778c310dc6 0x1d5436c85f69b27 0x1c4410183409b2b 0xe442024d9785ea)) (q (w 0x2df41e58a709b33 0x36762a287469b37 0x21c63a188710b4d 0xa1413d864504b5) (w 0x36860e8805f1b3f 0x272255ccab90e8d 0xc1c1808da3817a 0x369e2a284d29b4b))) (q (q (w 0x2b026d4c15f01c5 0x10245c683c702da 0x83c1804dab880a 0x152440d420f8642) (w 0x36b63a3874508de 0x36be2a487250e8d 0x40a6d8c6d509a9 0x83c2024db382fe)) (q (w 0xb6c4088aa10ff6 0x2e405f8784841f 0x1d6c55383269b6b 0x36e615382069b6f) (w 0x36ee284854d0b51 0x6a42fd4dbd82d6 0x37061c083109b7f 0x30126d3cda70e8d)))) (q (q (q (w 0x29ac528854d1602 0x370e0b584089603 0x371639186570e89 0x1c6a6e3c2db0601) (w 0x372e37d8dc98a02 0x1be46e6c6250e2d 0x31463168c509b9f 0xb437684790871)) (q (w 0x74c57785f7050a 0x2226e8c5cb0ce2 0x1b9c6bd417582ea 0x374e1648bd09af7) (w 0x26440ff862b122d 0x26426eac61b0c22 0x37542e5899d0c4e 0x267c4b889a30d22))) (q (q (w 0x1bd437c86fd0dee 0x17443084dd78e32 0xd3c1194dd98d16 0x60c0ba4ddb85a6) (w 0x15cc339875482eb 0x355e3168d569bbb 0x172c6efc6e70be9 0xd3419c4de18c5a)) (q (w 0x30326f1c1ff0e22 0x1da606c407018e 0x5440824de58f9e 0x291c6274de78212) (w 0xd345834c4f901a 0x2e4e3888b92960f 0x2c126f4c51d09a9 0x145438c4deb9812)))))) (q (q (q (q (q (w 0x1c4c28e8ab69bdb 0x34c19f4def81ae 0xb441608c790112 0x19543a242c186aa) (w 0x1bc46b0433f8e46 0x119417e8d0c9be3 0x37ce00980110012 0x13cc274851f01bd)) (q (w 0x107c42c85910e16 0x119400880130842 0x37de1a883129beb 0x7345714df985e2) (w 0x1c2c6994ae38dde 0xa9c0d34d338e6e 0x1cf46964dfb8546 0x53c3d74dfd8e66))) (q (q (w 0xcde57983368f5f 0x2d52480c90119ad 0x107c30a4af385da 0x2d562e581d9038e) (w 0x8da5fac2f717e9 0x7a266bc233013e 0x107a0f4c005001e 0x15343a34dff85ea)) (q (w 0x380e00382089c03 0x381617a82030679 0x1e22703c15701c1 0x10041af81950512) (w 0x29ac582419582da 0x38261d8830e8f13 0x95a705c2f110c5 0x5d420a4e0d8546)))) (q (q (q (w 0xea468a4e0f8732 0x384e1c88b049c23 0xc4a586c1d71619 0xbbc5724e15873a) (w 0x7140ea884095cb 0x38660ec823a9c2f 0x23ec0ab81eb04ad 0x383c16282d10112)) (q (w 0xcec19c81fb03ee 0x55e17983db0732 0xcf20f5c0b11c0d 0x1b7c26b4e0783fe) (w 0xbd45e94e0f973e 0x386e0e8823a97a7 0x8e270ec2c70096 0xce270fc233004e))) (q (q (w 0xc52710c1fb07ea 0xf419e4e2385e2 0x11d421d4e258076 0x1d2a713c4d509a6) (w 0x10942a285e50f7e 0x223dfc4d509a6 0x1734714c56f0aba 0x383e5cf84351c1e)) (q (w 0x1af65288a6b0d79 0x38ae0e281d50841 0x12b471586e30629 0x38be02b81309c5b) (w 0x38c619e815d0671 0x4e219fc33f1b59 0x13ca719c3a10226 0x17ea71ac4b101b6))))) (q (q (q (q (w 0x1e244404e37884a 0x174c0fc86108f13 0x38ee37184e89c73 0xbcc0fd83eb0671) (w 0x335c02882369c7b 0x31e4645808880a3 0x10f601f843c9c7f 0x360a55fce25157d)) (q (w 0x1c4c0f54d838c5e 0x1fb60e887ec9c83 0x390e1ed82f30671 0x39160ff87111b05) (w 0x391e36986c70bed 0x118c3e68e0d06f9 0x47417d800f000a 0x58429c859a823b))) (q (q (w 0x1204094811e8f9b 0x9a41388379014e 0x14017802704da 0xe3c5d5405980b2) (w 0x2af2134c5090a9a 0x2102136c6d50d8e 0x9c650580130022 0xdf2706ca770e95)) (q (w 0x2740294e49849a 0x39366f380e29c97 0x87a727c1d50629 0x1b4c6684e518fb2) (w 0x241384e538d8e 0x44c42042719416 0xe8409d813500be 0x1c9c12083649cab)))) (q (q (q (w 0x10fe01f843e86cb 0x37f2032c47900c9 0x265466c4dfd8e76 0x316e39a8c5a932b) (w 0x378266cc6e719e1 0x1c4c71a4cf18cda 0x2fd63898bf49bc3 0x2ffa136c52104d9)) (q (w 0xbc46b04bff8962 0x94e17c82529ac3 0x2fba5fbc5cb17ed 0x1c347104bef8e26) (w 0x1fb616387ec9c43 0x2caa08ec73d0239 0x1b9c6ca4e358df6 0x374e33b8dd29b2b))) (q (q (w 0x2d52707c6ed1c1d 0xba41b24b558c5e 0x2bb67128aec86cb 0x23ea626c2f91899) (w 0x23fc44548fb8732 0x35a63768d689117 0x36826bcc3a11af1 0x1c446ea4da1800e)) (q (w 0x37463168dd09bab 0x134a0abc34902ad 0x119c2494e578de2 0xd42d485a70126) (w 0xa5c270814b090e 0x21e441f84411672 0x160c43a8b650986 0x13dc41684a10e02))))))) (q (q (q (q (q (q (w 0x1d1c437887d1ace 0x184a220c54d0e42 0x2652250c48b091e 0x138639c87350e6e) (w 0x472129c5d504a5 0xb246e8411d8016 0x1b1c36b8df6905b 0x359e02780fe932b)) (q (w 0x35ac2fa4dd186aa 0x45c5b84df78dda 0x1994345865096e3 0x45c09c4e59849a) (w 0x19dc3328d2c9cb7 0x33ee0f68cfa9cbb 0x389a6bac7031ae9 0x30fa714c4d31c52))) (q (q (w 0x30fe17c85d30386 0x34b226fc4df02e1 0xcfa72fc66f0cc2 0x29ac18383011b46) (w 0x2f4219fc38f148e 0xe3c6d24da38cee 0x9bc3da80ca9b4b 0x398628a8b988f6b)) (q (w 0x4ea646c4b11919 0x32ba731c18300ae 0x45c1bc4caf8c8a 0x92413d4e658e7a) (w 0x15bc2ae8cea9ccf 0x39ae33085f69cd3 0x24f246bc73b11ad 0x14444bc4e6d8cc2)))) (q (q (q (w 0x260c738cb991cdf 0x1dcc4c58e738efa 0x1d7414b87589ceb 0x34e61778d38852f) (w 0xc5a73bc05f0509 0x2f1438c4e79839a 0x39f62878ca89cf7 0x4da73fc5110e31)) (q (w 0x2fcc38b4e81822e 0x292c43a8b049d07 0x297e3148a5e9d0b 0x309a743c1dd1be1) (w 0x1e1c6d64e898dda 0x22aa6d6cdc5035e 0x344c4c24e8b886a 0x3a3e1ee837a9d1b))) (q (q (w 0x2cfa748c0b919c5 0xe8408b873d139a 0x12b473484d6939b 0x3a4e1768312967f) (w 0x291c5358b610605 0x317e22c8c5e96c3 0x19a74ac3d1199d 0x3a5e09a81390132)) (q (w 0x4a74cc6b30e89 0x7246f84e9b8cfa 0xa0433b888c9d3b 0x19fc3358012911b) (w 0x37ec0ac80889d3f 0x18c00985d511ae 0xbe40e18c411992 0x3400389cd0742))))) (q (q (q (q (w 0x9e43284ea18496 0x21fc1fd8dfb0556 0x175446b873b02b2 0x16c0098af71692) (w 0x27341d082f900c6 0x1756125800d000e 0x4a6fdc6691d35 0xe8409b88d70ade)) (q (w 0x92c0068007139a 0x2ce63908b389d37 0x330c750cea11119 0x17540068007139a) (w 0xe841bb837d02b2 0xa0a751c2f90496 0x16fa6fdc1cb1bf6 0x9d47504ea58aca))) (q (q (w 0x92c2ea82f91d3a 0xe840068007139a 0x3a9e2b784809d43 0x3a8474d83711d45) (w 0x3a6e17c8e9d0baa 0x3462082c71669 0xbe474e888c966b 0x92c1bd8111166a)) (q (w 0x273474d8c4d00c6 0x330c1d0800d000e 0xe8474d837b0222 0x30fa59ac24b001a) (w 0x17546264c3f83f2 0x1c4e683a100c6 0xe3c4b945d5801a 0x3136665837a9883)))) (q (q (q (w 0x2a465168a911311 0x3a8a665c4f50211 0xe8414181c90e66 0x2a4274dc24b0baa) (w 0x3a6c4978cc3137e 0x37ec14182810386 0x1c4e6824b0baa 0x3972548c3a1001a)) (q (w 0x1c4e68a911d3e 0x311c3ae4a91801a 0x37ee3808964988f 0x284274dc8810eb5) (w 0x223274fc9250c52 0x3400389cd0baa 0x69c0e483a1187e 0xbe412585d30406))) (q (q (w 0x3412589bf1986 0x11f44d749bf8742 0x295c43a8bb29d43 0xc7a754c7ef1496) (w 0x17a218fc3270d72 0x19940094327884e 0x17a60068007139a 0x4442f48cc30501)) (q (w 0x92c2ea801311ae 0xe840068007139a 0x3a8c1b881308bd3 0x9d41d085d50392) (w 0x19dc1414371801a 0xe8412585d506e2 0x17542bb43718bd2 0x17562f483a10496)))))) (q (q (q (q (q (w 0x342ea83711899 0x15da1b8c24b0742 0x2b6c52a45779986 0x36645368b048bab) (w 0x7b453145e98722 0x15cc2af801291af 0x298e2808718939b 0x2782626c6df09e5)) (q (w 0x2f62751c9f30a16 0x2df2755c9e1187a 0x2782536cb9114da 0x1be438b8ead8c46) (w 0x3ac630d8a689d5f 0x280c759c6310941 0x29642f34eb59662 0x29661a283108bcf))) (q (q (w 0x3abe7598eaf1405 0x333e16d83cb199d 0x3ace50181ff12f9 0x3ade61e8eab1696) (w 0x1dcc50586f70efa 0x280c37c8eaa9d73 0x122c2cf877f18a2 0x35a44f94eab8e82)) (q (w 0x1c6445684f50a16 0x145c46e48ad83ae 0x278445683530e32 0x27ec3b88a0b0dee) (w 0xad456048ad9d56 0x1d04456868093e7 0x1c62456c45d08a6 0x1ddc50586f7187a)))) (q (q (q (w 0x22b45038eab8eda 0x280a456ceaf1d72 0x333c4be81ff1d5a 0x282c5be886f0fea) (w 0x7b438b8eb70ee2 0x282c6288a029d5b 0x3ade24586f70df2 0x3aac50386811d5a)) (q (w 0x26b44568961071a 0x114c4a18eaf1d72 0x1a06491865308ba 0x3aca192c0ab0649) (w 0x2782456c6f90dfa 0x22b44ff87170c4e 0x258649186810ce2 0x25843388eb513fd))) (q (q (w 0x2df2340c9230d02 0x8241a04961871e 0xacc1c88a6c9d57 0x3abe63f8b669d5b) (w 0x183c3878b670e31 0x2d9e245848f0b96 0x2d9c759cdcf1405 0x3aca5b3ceb70efa)) (q (w 0x15f2759c48b18a2 0x373c4be8a030e22 0xe447598a0b14da 0x281c5b389ad0566) (w 0x123c338866d1286 0x15f634086530916 0x27fc4a1c6291a4d 0x1c5a503c6810afa))))) (q (q (q (q (w 0xccc27989f70df6 0x1b7c2e9876b040e 0x30cc25087090db2 0x281c5058b311406) (w 0x122c043848d091e 0x15f44ff8629041a 0x31c279457d8d02 0x281e287871a8d03)) (q (w 0x34522bec6a90af9 0x13d47574b678de2 0x3842757c48b091a 0x147454f4eb38de2) (w 0x3ae637e8b369d6b 0x309274ac2e31d29 0x74473b4ebb839e 0x186c5e189e09cef))) (q (q (w 0x1bdc3b88a0a9d7b 0x3af44fd8b371d7f 0x1bbc0ee8c20966f 0x3b061cf83129d7b) (w 0xc4a5f5c71317d5 0x27fa761c2eb068e 0x1c6438e8eb70c52 0x22b42508a0293ff)) (q (w 0x35c62644a18df2 0x1bec50189f70c1e 0x123424786f50df2 0x3abc38c48ad8916) (w 0x33c19e48ad915a 0x31363128b129407 0x22b461e8b4b12f9 0x9b448048ad966e)))) (q (q (q (w 0x114e22d845d08a6 0x116e17583470629 0x2a7c4fb850113c1 0x13d4245848d08a6) (w 0x1176311871688a7 0x1c62229c4531d45 0x22b4229848b9d7e 0x122c28b89e088a7)) (q (w 0x1c62245c45311ba 0x1fc1ff82d70942 0x3984505407f810e 0x237403f89ad0ee6) (w 0x248a03fcc4513f6 0x21e62282c913fe 0x1fa16bc6f10625 0x2cdc358848b010e))) (q (q (w 0x114c24784890afa 0x21e0eb8d7a80ff 0x1082229c1a3040d 0x15146584489895a) (w 0x123602f813a8917 0x3b0a247c2e30641 0x390419b44a18dd6 0x1bc418b457d8672)) (q (w 0x23763778bf8915b 0x35a2491c05f0271 0x754187497d8a3a 0x27860bf8c6e935b) (w 0x27de38982f317cd 0x12824fdc3bf0809 0xe0c20344a1876a 0x282e2138be093ff)))))))) (q (q (q (q (q (q (q (w 0xcf259bc4251b7d 0xf144ff4be785e6 0x156c2b6890093ff 0x15746964bf98ae2) (w 0x30f650a890d0ade 0x336a3d9c7b30195 0x1cec72c4a9d953a 0x2dec1804c458ba2)) (q (w 0x35a629d86e496f7 0x172c5aa8b5f00a1 0xa42684dbf8c5e 0x2fb2720c1d1046a) (w 0x2d5418c4bed8182 0x308e6118a349cb3 0x3a8e486838f11ed 0x1342757c4330bfd))) (q (q (w 0xe4c49c4eb78862 0x135275fcb1b1372 0xafc2764ec58952 0x4ec29b81229d8f) (w 0x31044c44ec98262 0x3abe33e8eae9883 0x3b2e518838f136d 0x222522c07f1489)) (q (w 0x1fc57b408980fe 0x21fe03f887e95ef 0x2a6258ac07f1629 0x1fc5a84a9980fe) (w 0x30c603f8c3096a3 0x330a576c07f15d9 0x1fc6304cc380fe 0x2c8603f8b2098c3)))) (q (q (q (w 0x2d221f3c07f07cd 0x1fc6354b4980fe 0x9d603f827498d7 0xaf263cc07f18f1) (w 0x1fc00942bd80fe 0x23ee03f88fa8027 0x21724adc07f12b5 0x1fc008485d80fe)) (q (w 0x2603f80088023 0x2e4a16ac07f05a9 0x1fc0ba4b9380fe 0x364e03f8d9282eb) (w 0x38fa707c07f1c1d 0x1fc0ab4e3f80fe 0x37ce03f8df282af 0xb026fac07f1be9))) (q (q (w 0x1fc3d742c180fe 0x2cd603f8b348f5f 0x2232548c07f1521 0x1fc573488d80fe) (w 0x38a603f8e2895cf 0x15da4dfc07f137d 0x1fc1b8457780fe 0x1fe03f89cc86e3)) (q (w 0x27360e985cb14f5 0x2a8466d8cb9142d 0x3a64138887b0a6a 0x17dc329867d0c86) (w 0x1b6437b86b903a6 0x1b7c32985f68c87 0x3b3617d801494f7 0x282a767c73719e9))))) (q (q (q (q (w 0xa343ce450d8a1a 0x1a443084a0b8296 0x3b4e0cd82069da3 0xde276ac1150a85) (w 0x1c145104ed783d6 0x172c0e985fa9db3 0x3b76163887e9db7 0x28ca76fc3bd080d)) (q (w 0x15ac4874ed99db2 0x14345114ee19452 0x1ae45078a9d141e 0xf419b450d8d6e) (w 0x3042a68c2c953b 0x2a7601d8a9c9dc7 0x3b8e4dc8ee3135d 0x3b9601d803f09dd))) (q (q (w 0x27bc773c62b1785 0x27ba775ca291dd3 0x24c45ab8eed96da 0x286a777c0e50dee) (w 0x145438e4ef19a26 0x3bd63b68eee9de7 0x314277bc5711215 0x344c4f44ef9887a)) (q (w 0x348a77ecb6d1df7 0x2db44f54d238cc6 0x3c06313871c9dff 0x36e43b54f039256) (w 0x134c21a84e31ada 0xfc25486ed09ae 0x3b7c3b541a5834a 0x2ae443d857f1022)))) (q (q (q (w 0x1b940d285450e8e 0xe3c0b586b30dea 0x1b920d2c4a90dda 0x268459d8db985e6) (w 0x3b7e1c783831882 0x135a782cb6d13d9 0xbd417b8831086a 0x20c2783c6ed12f2)) (q (w 0x10bc0088f098026 0x34cc39a84d7086a 0x1bd45b68f070dca 0x12a428a86ed0dfa) (w 0xc0410b871c9e0f 0x21ec4088aa11b86 0x145435986b90e8e 0x3b7c78385451e0a))) (q (q (w 0x1bd42e58ef90952 0x1bdc28a86ed0dfa 0x85e28a86f91dfe 0x26a26dcc7391b71) (w 0x3bbc28a821716da 0x3be65b689e6842f 0x39410b8f0793ba 0x344c51642179dea)) (q (w 0x3c361c78f049e17 0x14545b685151df5 0x33345df89e69df7 0x32ca10bc2171df6) (w 0x2c44017883b1ada 0x3a641de865317ee 0x1bd44078875080e 0x249c37c892d071e)))))) (q (q (q (q (q (w 0x3c3e37e89150df6 0x6944e086611d9d 0x292c18081a917ee 0x1a446a686111e1e) (w 0x1bd430d8c6d18a2 0x39417f835b0d72 0x24540b585151dde 0x1bec49384a90dfa)) (q (w 0x24641c785cb0dda 0x145438e86f9125a 0x24ac780891e834b 0x24bc4948515034a) (w 0x10220d2cef5042e 0xc1438e8c4f0436 0x85e0b585150182 0x3c3410b8b6d13c5))) (q (q (w 0x3bd428a81a50d72 0x9a43b6892e842f 0x6947778217124a 0x3b3e37b8d04842f) (w 0x45c30d8eaf19bd 0xde438e8c4910c6 0xdc417983ef1aee 0x263449c89b50e72)) (q (w 0xe241c981a90372 0x3b8c09283811d46 0x25cc0608ecf1372 0x145410b89af1232) (w 0x85e37e81a51dde 0x3be2757c62b13cd 0x85c50789290a1e 0x314450e41a5834a)))) (q (q (q (w 0x1dc47774217887a 0x3aa418041a5834a 0x2cce1798b329d53 0x17fa75bc56f1d6d) (w 0x3bb2767c42f0cfa 0x3bbe37b80e5174e 0x44009800910ad 0x3bbc3b981a49deb)) (q (w 0x44009841c9ddf 0x3c3621a842f08ca 0x27a2787c00903c5 0x3bb2788c62b0c52) (w 0x4c00a4f138dee 0x216278ac0110012 0x3c5e00480110026 0x210478cc43509a9))) (q (q (w 0x146c37282f705ea 0x2fcc37a86ed0952 0x1bec5108be90b96 0x1df40d24f1b8dee) (w 0x3c346c84eef9dde 0x3c3426a4d918a36 0x24c278fc51b1e3b 0x3bbc0d286f70ee6)) (q (w 0x37fe17b8dfe834b 0xa94786873d04b1 0x107c5aa81a70bf6 0x192427380db0c86) (w 0x1b943a68a350c22 0x360c3178b9f1bfe 0x1bb45f981a503fe 0x12a437a8be90b96))))) (q (q (q (q (w 0x190e37b86fb1442 0x2dc4a88dad0601 0x27345238a6b017a 0xef4203880d189e) (w 0x28d461186430682 0x2e7c6ff86e50e9a 0x1acc35c84a90dda 0x288450489db1186)) (q (w 0x360c4dd816b0df6 0x6945f981ff0c5e 0x1bdc5f485cb0dea 0x2f625886e4816f) (w 0x35ec6218d6d16aa 0x1d34373866d19e2 0x2dc50b8269146a 0x231437a862f0b96))) (q (q (w 0x6945f48bf303fe 0x1bdc4dd86fb1442 0x2dc5b989ee816f 0x1bdc0728ba71452) (w 0x2dcc3768dbe816f 0x27bc5fa80e5174e 0x1bd41a486fb1442 0x2dc0d28be903fe)) (q (w 0xc9a627c6f717e6 0x39640d48a2f0c4e 0x30431882d30466 0x2fd44f78c4f142e) (w 0x7fc51080b70692 0x2fcc5f48ba70df6 0x69437b80e50dea 0xc9e0f58340816f)))) (q (q (q (w 0x3b25d3c3a506f1 0x292c3de880f181a 0x1ae437a83030fe2 0x313e78685fa981b) (w 0x7ec0444dad8e6e 0x3bbe346876a9cb3 0xfbc1798327174d 0x1cb41c189051332)) (q (w 0x12d45fc8c3c864f 0x7fc6ff8d82974f 0xfbc179834097f3 0x287c0ff83269e43) (w 0x1be437a8c9b143a 0x1db450f43278df6 0x3c963138bbe9e47 0x1db45168f2793da))) (q (q (w 0x1bd40ff86110b96 0x69405b86310d22 0x3cae3b689889e53 0x3ca605b86fd1e52) (w 0x3ca4796c76d1461 0x1b92794c6f9016e 0x18bc2e58b9f17f2 0x1a4421e86129e5f)) (q (w 0x326c0ff8f318c62 0x1142799c0b7034a 0x14ac130863b08de 0xd7c18087450e8e) (w 0x89c5238a6b06c2 0xef4203880b101a 0x139c7908341133a 0x27f44e789091c52))))))) (q (q (q (q (q (q (w 0xe3c35986b90dea 0x17843a242618952 0x101c4068a6b067e 0x38a42738341077a) (w 0x229c4de89df11fa 0xe3c35986f50c4e 0x98438e816b0952 0x3c04511426182d6)) (q (w 0x1b842e5826113ce 0x376430989dd0d96 0x39437a81ff0c22 0x6943188f331e52) (w 0x952130c0b70d22 0x27443308c5b05f6 0x1cdc76a433f8e6a 0x2cfc2698f0d09c6))) (q (q (w 0x7e4432833f1cd2 0x27347078b170c22 0x18c425485cb18a2 0x3c044c286ed0d22) (w 0x9845e288f312f2 0x69407286f51e66 0x2742130c6fd016e 0x135c7868b3f8e6a)) (q (w 0x15fc2c98ab90a8a 0x1acc37a82f71bc2 0x3c325e2c6ed0952 0x17ec3728d330c9e) (w 0xbd42e781c7034e 0x383c5e2885703ee 0x3c0451586ed0c66 0x5ac254843f13d6)))) (q (q (q (w 0x28944858a1d0a2a 0x1bd41c78261130e 0x1bec37c80b7034a 0x3b42130cf290dfa) (w 0x7fc327c62f0b96 0x2f1478089b4978b 0x26dc4b985151352 0x1be437e82611366)) (q (w 0x98605b81a50dea 0x9861308773016d 0x7fc30a8e1f1bfd 0x1bec50e4bc58dc2) (w 0xf47214c5b8df2 0x2a320abc34902ae 0x26c26f0c2c70cfe 0x2da193c6fb064e))) (q (q (w 0xe0c4c74e1f8eda 0x26bc1c78a14931f 0x12c64e82349c87 0x21fc6bc82c703a2) (w 0x9a41c18b1b1342 0x16c6504e698a2a 0x21d443f8743058e 0x6a45b2898d1272)) (q (w 0x15346028d470726 0x1acc73489b9024a 0xe040d282ff0d6e 0x30437e8c411d46) (w 0x218a092c2611c86 0xc00688c104d2 0xe0c4d04c058016 0x2632734c2691943))))) (q (q (q (q (w 0x39a476ac9b91a8e 0x390c602812507de 0xbfc70f8c4103fe 0x1bf413080b7034a) (w 0x1ce476f8ed4824b 0x1b6436486db0e5a 0x2ff40044c0585fe 0x21fc08b81d1058e)) (q (w 0x35dc529837910ae 0x2a441f782f31856 0xe0c485894d133e 0x261c7658269071a) (w 0x30140928a13136e 0x69437b86f50702 0x1bf437c8261016e 0x9a60a68ba8824b))) (q (q (w 0x101c223808f1415 0x1c74204801b0b5a 0x8340b5830517da 0x203c41f87bd034a) (w 0x1fc453a8be11496 0x1adc28a86b919b6 0x9844b9897f0037 0x2842047c1250dfa)) (q (w 0x6c4f18f010c9e 0x1bd40ff8e1f1dc6 0x145413080b7034a 0x26da047c08f024a) (w 0x4940478a130036 0x2200dc6f904c2 0x45c43f81d11bc2 0xde46158a53002a)))) (q (q (q (w 0xfbc1798d77187e 0x241c51389491336 0x30141c7838d0706 0x23e4c189b30702) (w 0x18444f385cb0a19 0x7fc04786310d22 0x1bd400d8a251306 0x98405b81a50dee)) (q (w 0x2dc3b986fd0df2 0x2c00188568037 0x2ba424b8270816f 0x44c42081d112ee) (w 0xb1c02d8137022e 0x2cec61f887f030a 0x243c77089511346 0x23144dd838d0706))) (q (q (w 0x1dbc3a083810b3e 0x49600d81a50dee 0x1bec4d8838f064d 0x107c0e1823484c3) (w 0xb1c7528e410142 0x1a743048089148a 0x2845a143058aca 0xb1c3f68ea5083e)) (q (w 0xfd4635832d148a 0x36c06e83050ed6 0x2a7c25481ff13aa 0x12a477285910a36) (w 0x125c69640dd8a36 0x12c1638117014e 0x35e443f837900be 0x26e41c189a105e6)))))) (q (q (q (q (q (w 0xc1675f8ea30702 0xe3c07b8edd1319 0x1a7452283051a8e 0x164417f876b0d2e) (w 0x3a8c75f80dd1c86 0xc1665089b881bb 0xc146a3838f1319 0x294c06e430585fe)) (q (w 0x98418283ef05e6 0xc6c0928c23180a 0x69437b80e50dea 0x1dbc00d40dd8036) (w 0x3102092c0dd17e6 0x37606e81250dfa 0x6c37c876f1d95 0x2f3206ec0dd17d2))) (q (q (w 0x1bdc00d81258b3e 0x1a5c2e8861884c3 0x27542c68f1e864f 0x1bb432186110c92) (w 0x2dcc31785cb1e36 0x146c25489ef16ae 0x7fc00d80e50dea 0x1bec51088c5034a)) (q (w 0x1ecc40d44978dee 0x2a46e280ef02ca 0x2d544a88447181a 0x17fc57789ef0d9e) (w 0x177c51785cb0bea 0x2f8474c84250ca6 0x186c3de8a7510ea 0x1fc452585510a96)))) (q (q (q (w 0x143c66d8bab0e3a 0x1bec24b8a170182 0x276c50489bb146a 0x1bdc35b86b90dea) (w 0x6940ff831b01ba 0x1a4430940dd84c2 0x6a0d2c63101df 0x37606e82618ee2)) (q (w 0x207224bc43d0c31 0x1cd4675450d8a1e 0x2cc3728d331ae2 0x12a43768b9f10ca) (w 0x3741308bf28167 0x9863b88be881bb 0x6a06ec0dd0036 0x287200dc0dd0efa))) (q (q (w 0x37676c86ff0e02 0x234a2ffcc3510fd 0x307c10e4609963a 0x134082421d880a) (w 0x19263178b5e8c87 0xcf45e2827501fd 0x1341a681ff066e 0x1bfc38189868e03)) (q (w 0x141426147b3985e 0x130a3dec6b7084e 0x2a845b28301166e 0x15343a3887b10ea) (w 0x1ae44f389e313da 0x1daa40ec6b70d66 0x59c0ca4a0b8b32 0x8140698088832b))))) (q (q (q (q (w 0x389463583390676 0x2ba6024810894eb 0x13f650684fd13c5 0x13f427b850513c9) (w 0x1ad435c8b6e89ef 0x7c05d81ac89fb 0x6b635c83030602 0x14160ec80570061)) (q (w 0x2bbe7128c6b1641 0x2c760448c6b1915 0x17fa59bc2030c29 0x1daa2ffc7390742) (w 0x1cdc7864b438656 0x2dbe34e849696ab 0x38025b9c2d51481 0x246fa4bab8d66))) (q (q (w 0x2fb62ae8f0c97c3 0x2400880131085 0x303634b800897fb 0x22260fc17d0111) (w 0x40c08480d5009e 0x30fe0088866985f 0x2c8a650c51d1679 0x5e40444cdb81ae)) (q (w 0x96c1404d478312 0x10d40ef893c9ae3 0x37d623a85749bc3 0x1ae41c48d651821) (w 0x387e39c8d769c03 0x390639b85930ed5 0xb02604cc090e89 0x7fc19b4e4383fe)))) (q (q (q (w 0x37fc19e4e69869a 0x360a76acd931d4b 0xbd44204ea59d4a 0x3ba276ccbf5067a) (w 0x1c047524edd8dee 0x2e82752c34d03fe 0x285c06b84a90dda 0x28a46ad862b17be)) (q (w 0x18b475289311dba 0x2fcc06b88c50dea 0x6c47586fb1442 0x2f0c4f74ba18dee) (w 0x3b7637b8a2f0c52 0x3b5631887011da9 0x3b74498834d03fe 0x35c46286f51452))) (q (q (w 0x23ac37d8a2117e6 0x2e843bb86f70036 0x12f42688a169dbb 0x21d43a3871d0a8a) (w 0x13f418084251496 0x6e476e8c23146a 0x28bc35986b90c52 0x3b625d0c6f71742)) (q (w 0xd340ff86310e02 0x3bb2611c0d7118a 0x2e865d08ed989ea 0x2fcc37a8c231262) (w 0x1bec510801b11d6 0xd2c0814edd8dee 0x1bec5108edd01ae 0x2fcc37b801b11d6)))))))))) (q (q (q (q (q (w 0x2db276cc6f71db2 0x374463c4edf89ea 0x3b7476c89311cd2 0x28845f980d7118a) (w 0x1bdc00d88eb0df6 0x351c1028aea9db3 0x3b645d08aeb8696 0x231437d8a2101ae)) (q (w 0x1bdc5f9801b11d6 0x2e8461189309743 0x1bd45f988eb1442 0x2e8637d86f70036) (w 0x2774611cb6d11b1 0x6b43d44ed98036 0x1ae41c1813d1a0e 0x1dc476c41ad8d66))) (q (q (w 0x1db43044d079742 0x1bec37c82169dbb 0x1bb478c42179742 0x37fc3b186e49dc3) (w 0x172c06b8def09da 0x1d8e2548ee10dda 0x3b8e4c18ee712f1 0x1bf437a8ba10ec6)) (q (w 0x3b9c4f14f019a0e 0x3c0478dca0f1e33 0x15cc78b4f01842e 0xfbc1798c2b193e) (w 0x24144a389990cf6 0xe3c1c68383143e 0x19ee4d88381180a 0x3302482c76d1741)))) (q (q (q (w 0x130c38e81a9084a 0x251c5508b650602 0x2eac62e887b10ea 0x19ec4828a1f0a9a) (w 0x1bd464d8ca51432 0x1bec37b86b70d72 0x40233dcba10dfa 0x21fc652c04902fa)) (q (w 0x3afc46083ef1af2 0x2414660c3051d46 0x1bdc37a8c05071e 0x19ec06b8ba10dfa) (w 0x207278fcd071e02 0x172c38e861b0c56 0x1ac240ec507096a 0x330c33881010142))) (q (q (w 0x81449f81630112 0x15343088c5d1572 0x186c31589ed0d22 0x172c5d086b30dea) (w 0x15fc2ca871d0a0e 0x20743668ee509da 0x241406b86f50a0e 0x32f477c4f299742)) (q (w 0x341c78f8f291e67 0x356233dcf010cf6 0x19ec4c1850716da 0x2db233dcf010dfa) (w 0x3c7e4d48d598a0e 0x19ee780867b1366 0x3c063148a3d0e39 0x286a794c5730011))))) (q (q (w 0x3c0633d86fb1e02 0x17fa79acb3d1705 0x23041f78c2b187a 0x310475183051d7e) (w 0x13422ffc381071e 0x292c21288751b3a 0x36760dc830109fa 0x1acc35c89e913da)) (w 0x3cde7888bc31e22 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,7986389017),(14,128654404575399),(32,972865490711134217),(35,9740205152083120300036),(40,70124486700667224745771140),(41,92368641532036),(44,22838394147670992534588661047346903572227323732101),(50,108312365498509),(59,14610172612439680614406),(63,1139539363417579677),(67,1139536614974202025),(68,95668115996806),(71,347128892706018892511544518447924966244405),(89,23295425652440774763887298735507540648618494189622),(91,126454709936230),(94,75566940623001156840734867),(98,207993875130454222513822023684),(100,10256777031044749778962),(101,10256777044239291965458),(110,139653413519479),(111,819742003801809042),(112,963857191877664914),(113,963870386419851410),(119,1148545463832068262),(123,435807185773713844138603446325),(142,986391685037916307),(146,16980385918),(158,792376530320781445275872280607),(160,14093884496544901898271),(171,9076667381809801404573),(183,193137990638882247014325813254),(186,869290396399935622),(202,1924905699427054138844654238666713368797608075438134968324),(204,127243058301481241373081635),(210,1148544911861424294),(214,29233534382861877709138360278776298142717268066310),(224,11419197076555677939049360733958707010131013451780),(242,1026919682631073957),(244,1026919682362613907),(245,117658147291287),(249,10847144907794660253730),(250,10847144912193109426215),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(263,1072091739731173935371474346025),(267,1040457422366236725),(270,3568522166964807085882078008816484914179637256),(275,3383611),(277,7969754639999511502998),(290,9297974263098257735804),(297,1058448727910678691),(303,517282373208643998530327267998798855946285),(304,15436882039),(308,2555818842243952729146609094492166),(310,1112512817314111641),(311,14794640053176776130566),(312,1144042962843959422),(313,2580789),(314,105015240040582),(315,100065961246871),(331,14093884496544902397999),(344,11806488200064943906857),(350,58337570702943275355152518),(351,139653010940059),(352,609124836751509062139663032454),(362,97318121750662),(363,959370087072440498),(386,1135012671696379957),(391,103366442524836),(396,69823915520289693616095396),(399,1396149973036613654),(402,93696104699460626340290579),(403,9408947492308324499622),(411,855785096552431766),(415,347128892787165873270888718726625968275603),(434,94905288805022433112514586),(440,102815948365981),(442,8449410519962276364451),(445,855787295844155546),(447,1148520721598988442),(473,9334881263146218397865),(499,1148524020670529670),(500,3137917),(513,96716463916148333144834080),(526,887298196832829572),(527,109412279795844),(528,950348591616016516),(529,1022406185653944452),(532,534980375038277396597455464525082944225286),(533,11953868503918762827780),(534,11953940561512800755716),(539,125358554316997),(540,116561924366468),(541,125358017388676),(542,1753287),(543,1884359),(544,4686035998007800537148),(552,269902968788186869195566759980),(553,819750801170038951),(554,923326993851793540),(557,1098978926540390553),(558,7919689801),(559,986377388634980484),(560,1058434982672908420),(562,128657491853447),(574,995364242830393397),(580,959382729979379844),(581,1711489362959507516),(582,8117414164280642871429),(583,11437512784544772055078),(585,200569863221943473470368251910),(587,9076870067985174937766),(590,123159329734800),(592,1139511323186667673),(595,14499546213186808733714),(604,1148548761762881719),(610,12544182333624451440660),(616,120960776315076),(620,869295895300309149),(623,237708063293524588112805756934),(624,140204578537530),(629,999917878962077846),(632,75566940623001156505100451),(635,117661972045913),(638,35969380511203499320975396),(642,69218235057809072816455813),(646,14227808281),(663,129661795582611912733114394),(665,9076793500193768792262),(675,106389051217826065685323808),(681,262472305979671137239970709570),(699,61964385010237664622903430),(701,309521885453440587979123294228),(702,57430765657770610398552216),(708,12913153249393756520478),(709,12913288357382577635358),(715,1144037465621479638),(716,1008928926708973726),(717,1144037465621479582),(718,1144037465621446814),(726,1585320401054588960),(736,7919542297),(739,255045572327589054522597621764),(740,14647192232167689969698),(746,1445688469426184212),(747,1053968771944571042),(750,2498849),(753,7919673385),(755,267426484283635808378470940708),(756,38388006913682204338290733),(764,131403183644834),(767,5172638428745060213291960666341429),(772,9298023787845046935576),(777,1071984270166769830),(779,11437512784544503603238),(799,124826092376219787239112746),(801,7969822195092963901573),(804,604184563086975019426784788613),(807,9408947490109166788774),(815,3547451),(829,571997517418132852626141126697),(832,9076798001593970114583),(835,1648378493627318318),(836,1648386740300070958),(855,3144083010451462239192467322085426),(862,126035128795223068785541180),(866,15938536383717355175986),(896,4990047236498757693006849277739141),(934,139105067114622),(943,1720444884026638398),(944,123159665344601),(945,5172623585254420029628124568674457),(960,604181237950603199147639095428),(961,14352044320389790793794),(962,14499438098204019703812),(963,14647012050793696116740),(964,14130777986340447813677),(965,14794766178158820032578),(966,15385134061506068627506),(967,3318039),(968,15089733908562725355524),(969,1711436585125773371),(970,217903139096943700241056792596),(971,3121467),(972,139105066270805),(973,3547417),(974,193140408490553001469529890820),(977,3219725),(978,3350797),(979,1044961020786090148),(980,14462598659850004201478),(981,14056968488198980911154),(982,126456052408487),(983,797232802361991302),(984,3186967),(985,139653413257335),(986,1744480360882367976155257424183302),(987,1098999270056067285),(989,3449113),(990,102763085447249917576388681),(991,40545835399340252837651917452054642748),(992,3219739),(993,28683330126454147512456834814838543505086860214290),(995,4990062092083231698630300707111062),(996,3318049),(997,3416379),(998,1144037465621422271),(999,3252519),(1001,3350823),(1003,3449129),(1004,3547433),(1005,9002857885867424719011),(1006,3416365),(1007,3547437),(1008,193133457167108237248782532614),(1010,33551602663466231138893870),(1013,9002848878664410996797),(1014,6789181034780523896965),(1017,64877964755017),(1018,3383607),(1020,3449143),(1021,3547447),(1022,959370087072440467),(1023,14499618272979467206722),(1025,139102919499972),(1028,89070240825423),(1032,3547457),(1033,3285359),(1034,3252549),(1035,8523620437),(1036,864756005345951785),(1037,14610298737421724516418),(1038,343045171995981073790970402908953536536617),(1039,15053020595190753755202),(1040,1004422576154566802),(1041,3318111),(1042,9003042533452146950313),(1043,8670825501388973645981),(1044,6980116567),(1045,9408965512754617630815),(1046,1040457420621848745),(1048,89070240825416),(1050,11806488200064876781609),(1052,774708206148550700),(1053,756693807639068712),(1055,3514721),(1056,1144003375592931454),(1057,1026909785281298532),(1058,3416421),(1059,3449189),(1060,14056905430107817787460),(1062,3383655),(1063,89070912028804),(1064,134705677983913),(1067,1035916984536039526),(1068,963859390498111574),(1070,869292046472691846),(1071,8412489981624555479084),(1072,810737003167514676),(1073,864780198695960640),(1074,819744202422255670),(1075,729666712316706840),(1076,1134996176338190460),(1077,1044961022799421613),(1078,954852191243370580),(1080,309521886043776935682948923472),(1081,4899282969),(1083,309521885896220999688657412137),(1086,3383679),(1087,75564763632451740893315206),(1093,47152018080079915230937104),(1094,539798683283568282616250826892),(1103,837765198806908986),(1106,11437512784544503603222),(1109,120960574849203),(1110,959370086871089316),(1112,138003206545604),(1131,413507638831351629125140234288),(1134,1031427680909017261),(1148,100065759526936),(1149,58337570662409229239976070),(1152,128657491853468),(1154,139103724036149),(1166,959369535638675603),(1169,8117414164280441520261),(1181,425883413369146834369548369936),(1182,8707894651364685938852),(1185,8523653161),(1197,58337570675921678262050950),(1200,14020097521898660306997),(1211,62870636635070970534658181),(1214,567041525614650189470453932166),(1223,56221028014758256244662325),(1226,1112495223450542233),(1235,1148521271623344298),(1238,846777897163497605),(1247,8523238035801056239773),(1248,1099008615502201037),(1250,9003002017000365596813),(1252,14647012061241271173124),(1254,9003056070092773499049),(1256,75566940582470409327886514),(1258,8191327264458147020934),(1260,10201342041),(1262,15033630809),(1264,58337681405925716353327257),(1273,144294678971646624732516993322805295824902),(1275,7932955738440927092889),(1277,11806208974139200823344),(1279,11806488200064876847136),(1281,74355727132375418844422291),(1283,64878166056985),(1285,5172633493308538213648956292317342),(1307,14362091609),(1308,100616521982053),(1309,117657945514073),(1310,15034138713),(1311,52594619603403980974112900),(1312,8523224525002375504008),(1313,8560158545546373832840),(1314,1013405584475791494),(1315,3416373),(1316,7919689829),(1317,3449141),(1318,15034138742),(1319,2150158270771006118228631549427716),(1320,3416405),(1321,855784546460819582),(1322,1387141674270367764),(1323,3481957),(1324,73751411796522344006361252),(1325,2629913),(1326,1026915284316102803),(1327,531480287877177385),(1328,2629943),(1329,7919558729),(1330,75566940623001157109170323),(1331,14563590248),(1332,852071),(1333,3416445),(1334,38388006945207401595723824),(1335,309521885637894506920878243865),(1336,1715907196317302816),(1337,1387177408666705940),(1338,631423777496674764895307374736),(1339,3121461),(1340,11363649245956488470569),(1341,9003056068992053837933),(1342,1031425481348817032),(1343,8560158537849188417689),(1344,1396185707433091094),(1345,761188060813131800),(1346,11363649245956354228269),(1347,11363757354887399489581),(1348,11363464594523139973161),(1349,106115556245548),(1350,71333523232275341860118673),(1351,128099816112168),(1352,842268249014116476),(1353,10330793722806957973526),(1354,15237560108916392214578),(1355,15436415081),(1356,1013405584475758726),(1357,1098999269854716051),(1358,104465954168967),(1359,9076798002144061595846),(1360,3547445),(1361,14362542169),(1362,6899911046515867852950),(1363,3137847),(1364,76473782561670215822180509),(1365,8191327263356756344951),(1366,9224218816401341014189),(1367,1603340847884836900),(1368,9076870067985375895718),(1369,74357461157846844609806505),(1370,1098981675520925843),(1371,9076770979996407218326),(1372,309521885637935054162676383776),(1373,2535603290470620526492733315293209),(1374,9003024536647971258525),(1375,609131183648982553635815882898),(1376,2150158270771006118235229424582662),(1377,115457101795695840444506167),(1378,1112523260997075125),(1379,75566940623006104307515555),(1380,134702322122836),(1381,833265447134036008),(1382,959364587500781715),(1383,1777782),(1384,954858789118541908),(1385,7919558741),(1386,761199053446381620),(1387,8412530542063915925548),(1388,9003056068992054100132),(1389,2629941),(1390,97318120980524),(1391,8707908163813708046500),(1392,9408839395470833500310),(1393,1031427681110368419),(1394,9002857885867424686243),(1395,869292046204256390),(1396,7969822190145161535621),(1397,69822587350204539489927302),(1398,74355727132375418508853392),(1399,631423775762676315617599103120),(1400,7010591510957722460310),(1401,9224227823600461521050),(1402,869295345141883030),(1403,869299743993495686),(1404,465518653890705178656339263620),(1405,73753182900152593737392292),(1406,9076626847213192241302),(1407,42374213577181429352155366463240552598),(1408,126035128817739415976878100),(1409,1711436584052031547),(1410,14020097521898190503981),(1411,70126220757662197494259848),(1412,9408668240540568117398),(1413,8560118012050081652872),(1414,76473561146694288360775849),(1415,9002857884217955950755),(1416,9003074085041173471428),(1417,852023),(1418,619026846056096037842839535750),(1419,9408884439714182324393),(1420,1053966022695256104),(1421,1135001668459929653),(1422,631414406587574302241830600838),(1423,837768495126552637),(1424,609123930057148854766536884358),(1425,9076667381809868628118),(1426,8560118009301034098824),(1427,837764093053476917),(1428,720983),(1429,7919640663),(1430,64878099079256),(1431,124809335472341),(1432,843877),(1433,9408947465916891193494),(1434,959369536578281629),(1435,74357498236005667501957283),(1436,14093884498192760496190),(1437,138001259675772),(1438,1139529467410686109),(1439,77078097856988695796269234),(1440,7919640661),(1441,631424986976139917556593385639),(1442,9224227824150619988131),(1443,7121298999747529744544),(1444,1148522920890466438),(1445,720951),(1446,9408708773487305965718),(1447,9297996750854388424749),(1448,74053606357933454424907910),(1449,139646433173529),(1450,9408970009756571443397),(1451,139648178307161),(1452,9003074085041038721187),(1453,7932955736791659724950),(1454,75564800543959785789448349),(1455,604184865318429923084078465157),(1456,15385147558008749203476),(1457,100065759404086),(1458,3449173),(1459,959372836119961781),(1460,725165861937872960),(1461,139102448779348),(1462,5906178089),(1463,77078097838972648086167718),(1464,8191345281055680061597),(1465,69822255308815611099938950),(1466,1720444882952634419),(1467,94905362591999278646181930),(1468,35665599345142918407176212),(1469,38388006873147058308923428),(1470,1711437685778645052),(1471,123159664853081),(1472,1387144423317872676),(1473,156),(1474,77078097843478997297979561),(1475,11363757329598632009764),(1476,9039949558238112309417),(1477,1099007517265797316),(1478,11806353092076122857503),(1479,73753182904656193364762787),(1480,11806488200064943972400),(1481,69822587350213885338714246),(1482,9076811514592278274246),(1483,1108014716520554694),(1484,1040472),(1485,2023512),(1486,843864),(1487,8560320698775009304709),(1488,139653479850037),(1489,8264871011734195830873),(1490,73752924596188818204934349),(1491,128657693253756),(1492,2555776747748960717202868393869318),(1493,14020088511400132649020),(1494,11363757328498919055396),(1495,11363577188362316185625),(1496,1711436585126092860),(1497,940942028867007175288410308644),(1498,1112505668474814553),(1499,1396180759362289671),(1500,64878166155337),(1501,57181114802231),(1502,11437445230550093021225),(1503,6979919897),(1504,74356870835014338048475289),(1505,6980116553),(1506,609136625549169268745078964393),(1507,9003074084491282948259),(1508,7895936130260004798553),(1509,119859250946199),(1510,16979574880),(1511,128655344099495),(1512,71334187369106840803901597),(1513,9076653869361651851427),(1514,455615133428830169469295992983),(1515,712789),(1516,64878098972745),(1517,64878098948169),(1518,105560029175872),(1519,6980018249),(1520,631420150498008126055739801686),(1521,8117490733721517818013),(1522,544759510679549847462653173906),(1523,9076640358562769715350),(1524,17047535735),(1525,7932955736791659724953),(1526,8634107672321068671133),(1527,7969961829224420925593),(1528,6980042807),(1529,17047142519),(1530,968375087236694163),(1531,1099008066954502308),(1532,74357461333486680052932740),(1533,5704851497),(1534,1053967671761666148),(1535,968371786755547283),(1536,139653278343241),(1537,1777768),(1538,631425289207387602846147330101),(1539,73751374907537796214587549),(1540,309521886043808464729033637924),(1541,7969952814327645249700),(1542,9408915964911037284485),(1543,1711436585125814331),(1544,1711436584052023349),(1545,470472832268470357781831139465),(1546,968371786755522707),(1547,74355948493304303560343689),(1548,9335151498367663227037),(1549,11437512780696078565398),(1550,217897094172621145327458762760),(1551,6420192104062886551686),(1552,1098981125563719844),(1553,83568789626904),(1554,869298094323605668),(1555,9003020035247367028888),(1556,995381289220677764),(1557,8670825501939333521581),(1558,35968937730808280984756244),(1559,534855083523274103454310801542),(1560,628947897159993720095179522198),(1561,1148545463832297670),(1562,8117414164280441512081),(1563,14093884498194169839678),(1564,574461911225529120721575534728),(1565,105559089651776),(1566,1135035763789889620),(1567,70730204146695338711875608),(1568,9298023804337721360437),(1569,76473265998789109007851653),(1570,129208119943341),(1571,63475626806347315724374178415581315095),(1572,8670825501389309190301),(1573,105561035808832),(1574,6912663593),(1575,604185469892033728732838142116),(1576,140203236565190),(1577,123158255353952),(1578,105565330800704),(1579,140202765713472),(1580,1711436584052260924),(1581,15436791927),(1582,4612100397975174750249),(1583,1135036313747824852),(1584,57430765657768410838335546),(1585,6980165720),(1586,6980116565),(1587,62870636635070971071570060),(1588,100066833137704),(1589,1148522920622030982),(1590,11275395177),(1591,58337681405925716353351833),(1592,11363464595622852927529),(1593,1026913077574344741),(1594,64878166057033),(1595,64876890890281),(1596,869299743725060230),(1597,14094388937636923261046),(1598,12952739925),(1599,8191327264457341984921),(1600,74355948497810652570968233),(1601,6789226065828122878088),(1602,5704851511),(1603,8523522121),(1604,73753035317191151377784965),(1605,7932955736791659724959),(1606,9076798002144061104275),(1607,117657945448533),(1608,6288081818312266927601166880006194),(1609,6510256183),(1610,64877964754985),(1611,55531243233321),(1612,6936754982421794078865),(1613,14362787959),(1614,1908824),(1615,8154447273364238590130),(1616,1139528917520195737),(1617,123155503587413),(1618,7969700589106730508421),(1619,9298226489421435977940),(1620,17047142488),(1621,100067101573164),(1622,123155503824981),(1623,8744815141316982169778),(1624,1711437685778513980),(1625,74356870862036485904154771),(1626,7919542345),(1627,105558821044279),(1628,138003475005653),(1629,3285297),(1630,15033114709),(1631,15033352277),(1632,347129890012361706627718998734764413263925),(1633,97318390186118),(1634,64877092216873),(1635,5704704025),(1636,56523776100114064710279313),(1637,828750302635163737),(1638,1026943871617933408),(1639,11437553318590417379366),(1640,73753035317191154599231620),(1641,837764099160416317),(1642,2251600032976984778332598683672619),(1643,8560118005452542083217),(1644,1139539913710731452),(1645,74356870875548934120857753),(1646,11843079940439588315177),(1647,1053962173263904832),(1648,1053962173263806516),(1649,12544200349672429223955),(1650,1139541013557887076),(1651,75566940622992358264578211),(1652,1035932928931324066),(1653,1053962173263822902),(1654,107599010100150317097525289),(1655,14093884482798926438459),(1656,139103724937412),(1657,7121289990348714803263),(1658,1053962173263708200),(1659,115457101795695840444555323),(1660,846777897163530373),(1661,9076843046387409870887),(1662,1860053724232704050),(1663,1720444884832141391),(1664,14462679751585358856222),(1665,8523522073),(1666,16979574848),(1667,1040415084792684585),(1668,16979329103),(1669,11806208974139200626713),(1670,619044377583409274917980520580),(1671,16979574863),(1672,73751559392992931148497048),(1673,6778716201),(1674,1098984424568447157),(1675,1261056276323049479),(1676,139098422493208),(1677,94905178138070439944429594),(1678,84628054292737532555853841),(1679,2150158270771006118239079124484100),(1680,100067638698036),(1681,1139541012483932224),(1682,1139548708125802560),(1683,1040488),(1684,11806353092076257116185),(1685,116555279663145),(1686,1135035763589218428),(1687,11806208975238779363353),(1688,980472087565787576298069237766),(1689,9408938480160462266546),(1690,564532698138107373520033136656),(1691,1531274456747122755),(1692,819754649997312054),(1693,1585320401323098191),(1694,106115557138476),(1695,125352782102624),(1696,1008910232527306796),(1697,11806208974137992618001),(1698,115457101795695841518247991),(1699,869290396399902854),(1700,77078245480484181116698814),(1701,83568857096216),(1702,1071984270166646947),(1703,477897147109416773485173669941),(1704,58035376137028564436680856),(1705,14094316844858378993726),(1706,869298644415062074),(1707,127008962420909),(1708,53332018798633),(1709,17046626376),(1710,12953559221),(1711,1777791),(1712,9002826354621578190995),(1713,1076460377775333538),(1714,1715904446934171684),(1715,6789163015433339715729),(1716,74357940935343790536409266),(1717,124809067012292),(1718,887309743919513732),(1719,9076622342513851834518),(1720,4787228079226556281432398798012556),(1721,1013427026160492697),(1722,11437553318590417379350),(1723,9224227824150619857043),(1724,623997344674162589130818617468),(1725,1139536614974103716),(1726,1031430430157873321),(1727,1098999269854716083),(1728,7969961829220125237271),(1729,9076838541686392299686),(1730,8671001134076987064454),(1731,6863004039872313966650),(1732,8707908163813372436644),(1733,11400637341584805478450),(1734,604180029024783596613562187909),(1735,75566940623006105717063858),(1736,604185469781335246593536483541),(1737,5152341173534668555019712390946966),(1738,76473265998789108605354148),(1739,1040435979809480854),(1740,11806479192865823391789),(1741,38388006945207401595723808),(1742,294039358250681899612896671663610300612649),(1743,465521676315952699018382164108),(1744,465521676315952699018717667461),(1745,7564011843719496237213),(1746,8052879221495280078494403244793862),(1747,940908182301838323323258224700),(1748,1004420376862843026),(1749,3568263527607189239452275158109090302256349190),(1750,5172635968584006336684446965211300),(1751,1711436584387829820),(1752,1112523262876360900),(1753,7969862735736215904406),(1754,118780098020886115820675078),(1755,314473646569911867457222787094),(1756,77078097897519442973647031),(1757,106390084249006641368006681),(1758,106390084249006641368277017),(1759,4990076947061397710151019712938130),(1760,9002839869819446394941),(1761,11806353092076122800153),(1762,1711436585058664493),(1763,1387141674270367780),(1764,64878166073417),(1765,6980034633),(1766,7919689769),(1767,843817),(1768,7121204408760111644817),(1769,7564011842069960360093),(1770,71939609680748272356761658),(1771,102261628534842),(1772,1108014716520554662),(1773,8560158544446459527332),(1774,9335178535358053187741),(1775,9335115478367811158212),(1776,8707894651364685750405),(1777,8523251546600273944729),(1778,10883930309550351187974),(1779,972878685253345416),(1780,9002979499002228670617),(1781,2576175537318417996189787459264548),(1782,7919640601),(1783,968391031162069145),(1784,7859128224800969097373),(1785,5071211541165355067697820354396340),(1786,9298167940976811344069),(1787,8707908163813036957892),(1788,9002880406064584663187),(1789,963869284827586612),(1790,138002401026172),(1791,109413689352324),(1792,4612221997364539727908),(1793,1035923583082487941),(1794,9076838516946373992598),(1795,74357461130824696754151574),(1796,828761848849662109),(1797,7084364974254185283648),(1798,1391681011582730300),(1799,8560320691625230835845),(1800,1098984424232886429),(1801,14020097521898190544941),(1802,9002853382267797389469),(1803,9371761233896812986494),(1804,70126146975193350909526149),(1805,70124486732196270763475077),(1806,8560118007651766509701),(1807,9408695264887715373203),(1808,9408668240540568248489),(1809,1098979476296204435),(1810,1107986675685277831),(1811,9003038047446853369988),(1812,73753109099658352319414429),(1813,7785341243557791547526),(1814,73752334259828468519084166),(1815,6936696433977169420421),(1816,9076626847213796245663),(1817,8117409660680814092428),(1818,794711),(1819,9003056068993060470853),(1820,9076870068535265927331),(1821,9076798002144061472947),(1822,9076640358562769789097),(1823,532372554352735999789439778950),(1824,9408947493956786774206),(1825,609136321915757308587025834118),(1826,1040457421293019305),(1827,1112518865903722660),(1828,75566534542408513138040986),(1829,92369782382724),(1830,534854781291855219797339029640),(1831,9002839869819446435973),(1832,15975348768584749072420),(1833,9113736533434378256516),(1834,628940037776913479627451900030),(1835,990910679573217461),(1836,6752269531134546804870),(1837,8117553784117240504460),(1838,1135037412856406140),(1839,1135037413594972284),(1840,8523620377),(1841,8117436690524915507333),(1842,8080529691580627828893),(1843,56826413396900891879309452),(1844,8523251546599669833878),(1845,9003069581441411858596),(1846,8671001163217266835620),(1847,100062068416566),(1848,100064081748022),(1849,106115086934070),(1850,12953501750),(1851,71333560125763489614766213),(1852,9003042535651170205859),(1853,1008906382290632758),(1854,139650191237145),(1855,7919640649),(1856,66499000599488434414002316),(1857,17047142504),(1858,11400659863431434174509),(1859,8449568151997353664669),(1860,8449617713036080480408),(1861,1031445275242553477),(1862,1026920776504623145),(1863,7121289991997915218074),(1864,12544200349672429264915),(1865,1098981675722277045),(1866,1396185707433091110),(1867,66498447197157976588894340),(1868,1711436585864364092),(1869,15348263093557152038974),(1870,7859128224800969089181),(1871,1026937274548166740),(1872,8154415749262129758261),(1873,1135012669683114037),(1874,4990047236500454856520821634154630),(1875,71334482607099957166186636),(1876,309517654655852327595355291684),(1877,4990042272347110940979743367118998),(1878,38388006945207401260097577),(1879,123152349528105),(1880,1908839),(1881,959372835784401053),(1882,9076798001594171441305),(1883,972894631258988677),(1884,1908791),(1885,869298094323638441),(1886,125906632220845),(1887,1135012670756855861),(1888,9335151482422798229682),(1889,1098981675453816985),(1890,1098997070764351684),(1891,628947897159993720095984803990),(1892,56826376431345803499552908),(1893,9298194946623871098933),(1894,8264983616569360810080),(1895,8560320691627646886052),(1896,9408947490659057287334),(1897,819750800968704165),(1898,23204081798745632893491867720311469444484234920070),(1899,619034704184649047666267979927),(1900,1008889887401091113),(1901,73753035326200002047746217),(1902,9408704252287304245272),(1903,14563221545),(1904,1031443076219551877),(1905,123157516566569),(1906,1108004270019068039),(1907,6510157865),(1908,139646433239081),(1909,139653010145321),(1910,139646433165353),(1911,9408965512754416566462),(1912,1026938368690929705),(1913,6980116505),(1914,1053968771273293926),(1915,1139537164394733670),(1916,123151745482793),(1917,125350835462169),(1918,15301541929),(1919,126450683019305),(1920,571996005965701421961065177129),(1921,1026913079923384360),(1922,138546787319849),(1923,123155503644713),(1924,8634058123374821933128),(1925,1135032458745151529),(1926,1053968221517553861),(1927,579421832369809290518511001762),(1928,15301681193),(1929,139645963403305),(1930,1053965472738410592),(1931,1053962173935091798),(1932,116554742792233),(1933,123159530078249),(1934,73753109104163051659763922),(1935,864744460473860137),(1936,9408947465916823945366),(1937,140202094854230),(1938,6778593305),(1939,138546787426329),(1940,9335106465120503701637),(1941,140199947370550),(1942,140203168596070),(1943,5071211541165244436777923411108009),(1944,1148544912935166118),(1945,123151745458217),(1946,139102718189781),(1947,5111731786067988188387123025846313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481207,get4 s2481207 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481207 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cdc7888bc313c5 0x3ce62a284d09e6f 0x289c5118d9d141d 0x1acc35c8f37199a) (w 0x1bf448285ff041a 0x17fe33d8d071742 0x279a6cec5071df9 0x288c0dc84fd084e)) (q (w 0x22279bcd9d199a 0xe3c6604f3b8222 0x1bd406b8f37180a 0x8345d086fd0dee) (w 0x17fc780867b1a0e 0x35945d54cc1920a 0x260c62089890372 0x17fc4828cc1130a))) (q (q (w 0x6e633d86fd0d72 0x26a22ffcf1f135d 0x26cc4da86291786 0x2e820dcc67b0372) (w 0x1cdc009467b8ee2 0x19ec0dc4cc18e6a 0x13d410b8ef08373 0x3b7210bc6fb0372)) (q (w 0xc2683cba10036 0x30d4239847500b2 0x45c024805f0012 0xde46bc887f0222) (w 0xfbc17989a71856 0x3afc7518c411182 0xe3c6838905060a 0x1bdc37a8381180a)))) (q (q (q (w 0x6b2602cba10dfa 0x89c4088aa10116 0x21bc43d8dd518d6 0x138c5d584b90ed6) (w 0x26f44ef89ed0d22 0x18ac6368c33114e 0x8345d086f50c36 0x1b2438e82170372)) (q (w 0x147478d85cb103a 0x30144828ed9042e 0x13d477c81b909ea 0x3bf437e8ee30372) (w 0x26a20d6c1b909ea 0x6b60d681b91dbe 0x85c0d6851f1845 0x6b600d81b909ea))) (q (q (w 0x6e60048013187d 0x6b410bc7731741 0x12e628e8762835b 0x1b840ff864917f1) (w 0x363420f46498d9e 0x1d8e06b851d1bde 0x252240ec61b1da1 0x31ac27e87ed037a)) (q (w 0x545118003084e 0x1bd40478a0f13ce 0x7fc5d086fd0dee 0xc0268b72811f) (w 0x23c632834d10da 0x20741a68ba107ee 0x1b8c17a86490ec6 0x2fd419e86e10d9e))))) (q (q (q (q (w 0x7fc7988ba0811f 0x13f637d81ad124e 0x1b3c364857f15fd 0x109422285fb0b4e) (w 0xc042618bc30352 0x21e45508b65107e 0x2eac2a6887b10ea 0x12e43168c51124a)) (q (w 0x1adc35c86f50b96 0xe3c48f851101ae 0x6b45d0801b1192 0x6b448f85111e06) (w 0x10140ca8406903b 0x89c40880c30176 0x21bc43d8c2d1c02 0x1ae45d585070a9a))) (q (q (w 0x2f0a061c38f0d66 0x24ac48f81958c4e 0x245c06189250972 0x1bd440e83bd07de) (w 0x248400d88c91742 0x12e60d6888f1236 0x24a425c87731231 0x24140d68ba1125e)) (q (w 0x1bd432744b989fa 0x65446c464f9742 0x6c471864f11ca 0x39a2327c4b903fe) (w 0x193c06b834d011e 0x7fc27e8ba10dea 0x23e5d087730972 0x21944e6833f1e39)))) (q (q (q (w 0x14742548ee10dda 0x7e42e5862f162e 0x20aa19fc6911562 0x11142fd85a70d92) (w 0xc0426181a9084a 0x21e45508b65107e 0x2eac2a6887b10ea 0x1a44720833f12fe)) (q (w 0x1ae42e5862f1786 0x25e428889890d6e 0x6c46781ad122a 0x260c37a8ba11936) (w 0x1bf404789051882 0x260c0ca89788973 0x2aaa27ec6fd011e 0x1474059833f0b26))) (q (q (w 0x18bc2e58c9b0dfa 0x1bd43488ab103f2 0xcfe08980b48167 0x219436786cd01a2) (w 0x6a421285050bf6 0x2d2418084c3009e 0x23cc4b88aa116ca 0x1534061887b10ea)) (q (w 0x7e4059897f1756 0x12e41de86911562 0x13f44c285cb0c5e 0x1adc35c89731882) (w 0x22744bd89751136 0x25e428889051312 0x6c46781ad122a 0x260c37a8ba11936)))))) (q (q (q (q (q (w 0x19ec10b86fd011e 0x2ce21f8dee811f 0x261c00d88e718b6 0x6b637c86fd011e) (w 0x6b450985071dfd 0x6b604786f9125a 0x1b843678e370985 0x21d40d4833b16ca)) (q (w 0x30c5d58e01077a 0x18cc3b68a310a9a 0x28044e988bd0d6e 0xd34599899f0706) (w 0x141c4db8be901ae 0x261c0d680b31426 0x316c00d88e70dfa 0x30e37c808f0dea))) (q (q (w 0x28ac4f5862718c9 0x239c0598a130186 0x1be437e89870036 0x2fa200dc08f18b6) (w 0x6e047801b0ee6 0x1be400d82611449 0x37ec4b7401b811e 0x174c59b408f8036)) (q (w 0x30e3978d8e8167 0x12c406d8ec70169 0x75471341ad85ee 0x2bb210bc6f1062a) (w 0x4d2130c0fd02fa 0xfac1a0438380fe 0x20d225cc711040a 0xc227ecb8115b6)))) (q (q (q (w 0x6d427e45058866 0x193e2558b7089fb 0x1d6233dcadb1701 0x249240ec2970fca) (w 0x14a415c9270882 0x1ec0a980ff004e 0x24163758ec0906b 0x2aae58f830512d9)) (q (w 0x2bfe2b980610275 0x24ca4c7c98f10c1 0x2c7e5938955070a 0x2c9e489838f125d) (w 0x2c6c4b683911265 0x2cde3888e049637 0x9825d0c6750ea9 0x360c4da426181f2))) (q (q (w 0x2fe64d4843d0c4e 0x135a602c2b30811 0x1a8c3284c23805e 0xa02333c6670bea) (w 0xacc2024c2d9986 0x5640984c3f871a 0x157c09a4c419d92 0x359666182849a0f)) (q (w 0x15cc03f84390ccd 0x4a333c733000e 0x4ec66c8d7980ba 0x67437284af0cce) (w 0xe9439981e50342 0x45c6bc813a83cb 0x794129838300fe 0x1c4c19583eb0112))))) (q (q (q (q (w 0xe943998b5d001a 0x44c64c808880ff 0x23426f41e58016 0x94e2af8f28811b) (w 0x1b9c1c1c66d0ea9 0x32660b981308ccf 0x101420382b709bd 0x360e3388d649af3)) (q (w 0x1714342878d1d35 0x12862508b828b8b 0x1a1648b839d11d9 0x52674cce91add) (w 0x23da6c6c1e1039a 0x396419b4dd5873a 0x5cc60f4dfb953a 0x13c0be80fe983f))) (q (q (w 0x1e0621087809c03 0x380407f81730111 0x187456a4e05809a 0x189c5154e378c46) (w 0x21b271bce3713d6 0xc5272cc1c503aa 0x218a74dc1d70dde 0x137a760c1c503aa)) (q (w 0x101c2028091055e 0x3b6616a82309d8f 0x3b760e281d50029 0xaec76fc2c70111) (w 0x1c52771c1c30462 0x380c0294ef18c36 0x5cc3e681010682 0x13ac371808500f6)))) (q (q (q (w 0x1c4c21f8bef1862 0x19ec4ff47cd81ae 0x27fe1c68c048cf7 0x2fba602cdfd1629) (w 0x34326ffc6e31bfe 0x16042a34e038336 0x8740b180408a8f 0x10615981b513fe)) (q (w 0x38d449386010f99 0x373c4768dcf159e 0x1c4c21f8ab69dff 0x2745764f0181ae) (w 0x35c04ec1050206 0x373c4924f038e26 0x3c763b08b989e37 0x33b62e1862119d9))) (q (q (w 0x1c4c06b843f1b25 0x3bfc6e789289e3f 0x13b4366807e9dff 0x107c15f8d971522) (w 0x40404b80490262 0x12e401f808902fa 0x6b43e68b3d1862 0x2d743a0871301ae)) (q (w 0x1fe1d282f30e66 0x22415fc1111931 0x2304434805f194a 0xe0458d838f137e) (w 0x10225cc2f30972 0x1061c687d91022 0x1c642838f011425 0x1fc78147cd943a))))))) (q (q (q (q (q (q (w 0x134a03fca3d05e6 0x104376887b0916 0x12a44f6893f1e22 0x35c315871113c6) (w 0x20c42548ee08083 0x1044df89e31e22 0xbcc06b81ad0972 0x1fc51e862b0e22)) (q (w 0x2e0c38b87190a0e 0x1fe5678eff0f9a 0x1fc38b862b12b9 0x72c20f407f9c6a) (w 0x19c43768ee117ee 0x10455b84a91e22 0x10638880d7035a 0x3c743788e151705))) (q (q (w 0xbcc03f83471e06 0x3cd44f1407f959e 0x37fa245cee7102e 0x257478880411dc2) (w 0x2aac38b89e30952 0x2b3c26d87cd0916 0x3b9c40b807f1dfe 0x1fe71a89e48083)) (q (w 0x1fa020cee70082 0xbac1a38f031dce 0x247a020cacf0082 0x10438c807f8a22) (w 0x122e5a089ae8083 0x1c6425cc5111351 0x1c5a020c0410f9b 0x10449487d99d5e)))) (q (q (q (w 0x26fe51e8b988083 0x21f45238b750601 0x2a46203880b101a 0x179e35f86bb0bcd) (w 0x1c625bac0090871 0x2f9c1fc44f789ee 0xf40408083153a 0xd3478f4c318076)) (q (w 0x329671a8a1a9933 0x1c441a680d71da9 0x2b3c64c4d9783fe 0x30663748c189dab) (w 0x3b564df8ed50081 0x1c446188d97137d 0x1041a68acf1daa 0x3b5630d823a8083))) (q (q (w 0x135277fc0cf0209 0xec0e28e2b083a 0x1bc408283151c9e 0x75c2448e269e03) (w 0xe43788315038a 0x3bfc7804489809a 0x3bfe175834d0912 0xb7e16f82e10189)) (q (w 0x10449880411dd5 0x3c7e71a8a209e3b 0x3c7a64cca291932 0x28a44628c991b2e) (w 0x1060208acf1e3a 0x3266713802f09a9 0x25c219fc4b1067d 0x21926cbc3cb078a))))) (q (q (q (q (w 0x73441d4f1d83c2 0x1b6c05a4f1f83c2 0x37d2794c1131aee 0x4ec09880310a6e) (w 0x66c6b14df580be 0x341a6b1c6150c1e 0xacc6cc4d07822e 0xfee0a983fa9e63)) (q (w 0x30fe1c68cdd187d 0x241219fc0d1067d 0xbec19f490585da 0x83e1c7820e867f) (w 0x3c7266ec02d0875 0xdc18f4f1d839a 0x1b5c71d4f37806a 0xcfc78e83169c77))) (q (q (w 0x14444f14f1d85da 0x3cfe38c85071e7b 0x3d060e681e110ad 0x427a1c1db062d) (w 0x3d1617d81131c92 0x47a532c2fb14c9 0x2ec671411f82b2 0x7b434187c699c7)) (q (w 0x229430b875b018e 0x3cfa3e3c7f71102 0x2e6279acacf1e6a 0x14445cc4f4780fe) (w 0x253c1c389369e93 0xc8c6c08c36926f 0x1dfa6c0c7f510fa 0x10724dfc9bf1e6a)))) (q (q (q (w 0x47c1be4f3585de 0x1c8467e411f86ee 0x9340044f4b93ae 0x12b421083771d6e) (w 0xe8437186db0956 0x348c3aa4b35966a 0x2292691c5710dd2 0x311e3fa887d188e)) (q (w 0x283a7a6cccd0e2d 0x1f9265fc9bf197e 0x3abc5894f4f850e 0x24a402089831ea3) (w 0x71c4324f53937e 0x23cc1da830e9eab 0x7140ea88649eaf 0x3d5c1da8ab51eb3))) (q (q (w 0x399a7abc6eb11e6 0x3444ea4e678576 0x74c7234f5b8962 0x3d560ec8f549ebb) (w 0x3652683c3a51a0d 0x12143af4d958c66 0x75c1884487890e 0x26b4431475f86a6)) (q (w 0xc3a7afcae5156a 0x3d861a98ab51cb2 0x2c327b1c0950b5d 0x3cf438c4b0d8b96) (w 0x2c363188b0c9ecb 0x13424480d11e69 0xd4c08481030072 0xc540eb82169e6b)))))) (q (q (q (q (q (w 0x3d6e0058f5a842f 0x3c061a984891e01 0x25727b3ce6f0e31 0x3b9420e4f699cfe) (w 0x1ff457281d50dae 0x12a426a830f0626 0x182c70e4ee58de2 0x3540c7843f0fda)) (q (w 0x38ec27683b9083e 0x3c0436b82ed05de 0x4bc2bc85311eb6 0x134c79a84751dca) (w 0x1bc428e84a909aa 0x3a4c3f5418f86a6 0x1bc4716460b8702 0x63e0c78a4c8fd7))) (q (q (w 0x2e825c7c5cf171d 0x3a1454343a38746 0x8dc15688d69743 0x235e0ea804d0476) (w 0xc3a70ece230029 0x2cf45264e2d9dba 0x26fc5678907197e 0x5045538d74949b)) (q (w 0xf2c2038ec7027e 0x295425f8cb0954f 0x1d6a59ec7e910de 0x21f454a8ccf0c0a) (w 0x181616d83cb0fea 0x64c36287fb199d 0x152c2a881c10b8e 0x2584658801f0176)))) (q (q (q (w 0x21bc6e38a55154e 0x171430287e91016 0x1c8416d838f0796 0x171637083148383) (w 0x2c4c2e3c62313cd 0x1b162548d808c0b 0x1b1450c84dd0e31 0x1fd443e88a5186e)) (q (w 0x1b1616d83cb116e 0x288c4a486ed1399 0x258430d85e104c6 0x21bc6e38b911626) (w 0x289436287e91016 0x3d4c1c78acf0c0a 0x289c4d980411306 0x10665f89bf149a))) (q (q (w 0x1514302c4f509a5 0x22045358cb11732 0x2a9e32d8d9a8d8b 0x32fc020818f12cd) (w 0x1067a989bf149a 0xd4c55a8e17061d 0x26fe0f0830e831f 0x27ba526c62b13dd)) (q (w 0x28a465fc7190a22 0x37144f98daa9aeb 0x196c70649f3971a 0x1046ba4e0d950e) (w 0x145465188de8083 0x1ca42c0875c9947 0x10465187189aeb 0x3a146568a0e9d0b))))) (q (q (q (q (w 0x1e7c0234cad8082 0x19fc3aa40478f0a 0x17342fb467f8ae6 0x1e7e2af8e808f0b) (w 0x129625184a50219 0x2d84181854b1a3d 0x10c0794b61948e 0x29ac6e28b608087)) (q (w 0x19e633c875481e7 0x36520d6c7130359 0x219a5b0c66d03ae 0x273a68fc1c503aa) (w 0x105e20d84170bd6 0xece17583450765 0xc4a6cac2990d61 0x3a161758e81868a))) (q (q (w 0x19e276cce311db1 0x36c27645738ae6 0x77c6c146798962 0x10e05f80429b07) (w 0x3b9646e86e110d5 0x36de145828f1b6d 0xc423dac0350f69 0xc4a780c39b03ba)) (q (w 0x375c38e4f358762 0x3d6e17683169baf 0x24ba21cc02d0871 0x32b27b5c989068a) (w 0x32b63ab83ff096a 0x1d6a5acc1cd16b1 0x1fd443e8e9519f6 0x5a60b487a899f7)))) (q (q (q (w 0x24440ed81c91075 0x7140ea88389edb 0x2aca7b6cf6d039e 0x75c78f4ab38e22) (w 0x2c666158b189e3f 0x8ca7b7c54b0e8d 0x38c45fa82d51a3e 0x23627b8c71305d6)) (q (w 0x73c7044bdb97b6 0x3dce484894b1c13 0x27927bac51f18fd 0x3c0a7bbc43f18fe) (w 0x21a27bcc2eb0a3e 0x189c63a4f7b838a 0x34327bfca2b1efb 0x1b2c36c85d31c9e))) (q (q (w 0x3e0e0d084229f03 0x2d27c2c04f0211 0x4ea06cc0d9021e 0x50c6bc4f878ad2) (w 0x420a1c2b1080e 0x15a4158cf450e76 0x1cf41584d798ab2 0x4d4031805b162a)) (q (w 0x215c0898d791c66 0xdc405b8c2103b6 0x295425d8746816f 0x44c6bc81348977) (w 0x65e0cb81f29af3 0x50c61b4f4586be 0x21bc43d887d1022 0x34c60b28d308287)))))))) (q (q (q (q (q (q (q (w 0xbb448580b71299 0x3e2602480a6816f 0x3c2600880091e11 0x175a0b2c16502d1) (w 0x19a467041698c82 0x1c4c5e0467d8cfa 0x236019808c9783 0x2f8a7c5c6ef1a21)) (q (w 0x1bbc78e4be38ad2 0xd4c7044f1d873a 0x2aac49b88f51c13 0x3e1a47ac3ff070e) (w 0xc0a7c3cceb00be 0x15ca05dc0bb05c2 0xbac69c42e18dce 0x114e15084528ae7))) (q (q (w 0x265266ec47919b9 0xbbc74e49958752 0x397e3368e5e9a73 0x136272ec6751cb9) (w 0xe9c75d4e9d86a2 0x2ce38880b29d77 0x2cca193c709064d 0x1c347904b338e1a)) (q (w 0x39063858e409e43 0x2a5a555c3ff1555 0x1bbc5ac4f8d841a 0x328e2cf8ca296b3) (w 0x185a33cc7130cf1 0x6c45246178036 0x37460c48dd0914b 0x3b6a7c7c3b11245)))) (q (q (q (w 0x1c346dc4edb8c5e 0x273631689cc9b73 0x192266dc34b19b5 0xd4c72746498dae) (w 0xac61d082b09f23 0x2c325aec2f316b9 0x1bbc3af4b0d8dce 0x1e7e1d2879e8ebf)) (q (w 0x3c0233fc3b70cfd 0xbdc06c4f018dde 0x36463768d9081b3 0x29d25e2c6d71789) (w 0x1c447214a758e22 0x2bbe1a68aee9c87 0x122271bce37152d 0xbec794448986a6))) (q (q (w 0x3b8e0068ee29e53 0x3d7a702c0031c09 0xc6c14f5f86a6 0x3dce1a98f729b07) (w 0x1c626bcc3a11af1 0x6c38d4f938036 0x2de600d8b789f2b 0x39526c9c7131b25)) (q (w 0x18bc7524e5586e2 0x1c0600187009d4b 0x3cba3b1c4a90ec5 0x57441a4f2f8e22) (w 0x7961d081e482bb 0x383241ac70517b1 0xd1c7bc4e0d8726 0x83e00d820e9ef3))))) (q (q (q (q (w 0x3b6210bc6f1042d 0x1b4c7c04ed99c4a 0x16603d80589f03 0x235a623c01b188d) (w 0xe444f948d786a6 0x1f1e38787c693e7 0x3c0266dc71319b5 0x1c345774f0185da)) (q (w 0x3a963888ea495df 0x3cba380c7110e01 0x140441a4f2f8dda 0x23d61c888f4906b) (w 0x1627c0c3531f01 0xe4c079405988ae 0x1f1e38187c681e7 0x3a52297c4a30a5d))) (q (q (w 0x3d16171872b1e8a 0x4fc0a086bf0645 0x4c68646bf89be 0xd145ad4f978012) (w 0xd143888e0696b7 0x3e661a28ab29c0f 0x3e6e0a280ad0f69 0x3e7650f80d711d1)) (q (w 0x3d1434387d310b5 0x2ddc3ad82950c7a 0x1fd4113887d1d2a 0x1bdc5ed485b85c6) (w 0x3dee0ea8f7a97b7 0x3e7e311861d13d1 0x13d40814fa19a4e 0x3c7c38c80cf1f47)))) (q (q (q (w 0x32b44768181062a 0x209437782eb0dee 0x373c1758fa10dde 0x18ac46c4bdb97b6) (w 0x3e9e37b87171f4b 0x7fc7b88c8f0e31 0x30c47d388c90c62 0x1d5c1ff88e70e22)) (q (w 0x18ac4f44c318dee 0x323e37b89430e2e 0x13d427c8f0313c9 0xbac38b87190c56) (w 0xc52618cc310dee 0x3a6c7bf4f7183c2 0xbac37b892d13d6 0x3ea60268e269eff))) (q (q (w 0x3eae2b7855d0561 0x369c4b081a914f5 0xe3c3f4886f1b8e 0xbd44304a7b8e42) (w 0x133e78684ce9b4f 0x3eb636d873b0e7a 0x15647d7c5690011 0x1fa443784ba9f63)) (q (w 0x1c8400d849f1b02 0xa2c35f449f85b6 0x2e4420386170122 0x6c40687f71102) (w 0xbc20e44bb871e 0x2fdc2fa80b31f67 0x41a7dac5cb0c5a 0x2a64044804f1872)))))) (q (q (q (q (q (w 0xd341f683eb05aa 0x30e621a84d09533 0x337421d847704fd 0x39ae2e68e6a9f6f) (w 0x2aea6f5c65b1bd5 0x2a9a55dc3910cb6 0x354c3e34aa78722 0x6c3f48a4710fa)) (q (w 0xe7416b47c78e42 0x13427dcc2ed1aa7 0x12b47134fbb99ba 0x1dc5508da49f7b) (w 0x3efe70982b510f6 0x24d27e0c56f19e9 0x1c0c67d4fc38722 0x2e544e88d9099f7))) (q (q (w 0x220461b4d918952 0x3f1e39e8f0c9f8b 0x17d27e4c73d0dc9 0xe744564fcb8cde) (w 0x10246d28d309f9b 0x21ec7df88111542 0xf3c1c78e13037a 0x6f46f54d31879a)) (q (w 0x3efc4088d2e9b4b 0x6f42f4887b055e 0x354a2f4c38f1c26 0x15ea697c2f3068a) (w 0x2742251c54b0946 0x6145764d538e76 0x197432b881e9f7f 0x1e4605c8790903f)))) (q (q (q (w 0x301a743c2eb1d0d 0xbcc37781d7068a 0x3f361768fcc980f 0x1c0c1e58d8114f5) (w 0x107a6c0c2db0dda 0xed416b4fcf85f6 0x1cbc39884ce9fa3 0xb409d44cf8db6)) (q (w 0xe340de8a909fa7 0xe741cd88ee9523 0x23c41d089328737 0x2b6c4ff4fd58736) (w 0x17a669885e895b7 0x1d52698c1cf06b1 0x17aa7ebc733073e 0xd1c5f54fd98d82))) (q (q (w 0x189c38b4fdb85d6 0x1bdc7efc8d91fbb 0x3f8e7cc89169fc3 0x189c4f58de3123d) (w 0x25e4179861d0c52 0x3f8469386271322 0x378e1e583c5077a 0x33fc3ff8d011039)) (q (w 0x27a465a8a109a03 0x284a6f1c6f71bc6 0x2f6c6184fe59f32 0x32b446f4c31868e) (w 0x1bdc3ab83ff0082 0x3fa66a58b989fcf 0x3f8c7bf4feb91be 0xbac1a38c3117b6))))) (q (q (q (q (w 0x27a25edc3c5077a 0x3f8e5cc8f7f8a16 0x3e527f6c7771fcd 0x178c4644fef8a16) (w 0x2c00188669fe3 0x3fd631388d89fe7 0x3f7e37b8fdf11c9 0x177615c85dd02e1)) (q (w 0x2fd457e87011061 0x28e44f589e501ae 0xd34313861d0c36 0x189c27c8bb5123e) (w 0x1c5c38c861d0c52 0x1c625dacfdf0dee 0x2ed637b8bb51efe 0x1f927bfc1cf1ba5))) (q (q (w 0x3f7e2a58d0100e2 0x20c402f8fb10275 0x6041b88d79188a 0x23f44c8893f13d6) (w 0x3ec631389789af3 0x2ed47fbc6f70e2e 0x3cdc24386be976b 0xabc43787f510fa)) (q (w 0x101c04886f7160a 0xa3c2ee4487880a 0xa3e048875b0282 0x257449f83b11af1) (w 0x5c409f831e8bbb 0x1f9c3e787c903e6 0x7ce04882b90fc6 0x5c406487b10f89)))) (q (q (q (w 0xb9c0f980711b6e 0x12dc2ed878d05ca 0x1fec5358cb116fa 0x121c14788851102) (w 0x1c8420284070122 0x1c6427c87170c3a 0x29542ee40718dee 0x29ac7098cb1097e)) (q (w 0x202c406885b148e 0x2e0c30e862700e2 0x167c39087170e32 0x189c4f640718dee) (w 0x1c40b8c7170193 0x189c6bc40718dee 0xe441c38d270c3a 0x3f9c0b880710702))) (q (q (w 0x378c4a18fe10dee 0x1c5a038cfed176a 0x1c47f141f39e22 0xa3e3138dc880e3) (w 0xb9638b862713c5 0xb9218fc5e116f9 0x1c4172ca110dee 0x176e2a58d00890f)) (q (w 0x12fc18381bb01e5 0x29ac5be8cb10cba 0x27240d78bac81e7 0x27dc4f241af8f0e) (w 0x13e4285899112f2 0xf141de8fe91732 0x142c4f245dd8796 0x1afe4fb8b9909f2))))))) (q (q (q (q (q (q (w 0x13d428588a91531 0x1afe37b86bf0e32 0x12ec079ca4701e5 0x2cf467e87f51e6e) (w 0x12ee39086f705b6 0x1bbc1a982ed0629 0x25e425d895d15aa 0x1ec628589de8f1b)) (q (w 0x1afc5cc850b0f1a 0x3fa42ec8fe70b3e 0x1afe2ee84870c66 0x3ddc079857f1f89) (w 0x35c7bc8ea512ba 0x279445389bd1152 0x2e6427a84f90a16 0x3fa437b84871fce))) (q (q (w 0x1e3465a89de8f1b 0x1714668478d8dee 0x2b5446b86ef06a6 0x264425d82e312ba) (w 0x2e6428587b112f2 0x3f9c2cf86bf0f1a 0x121c3198fe90bb2 0x27b225dc5dd0dee)) (q (w 0x1bdc25d86bf996a 0x1e3654c89f68977 0x2e0c4f583a11059 0x26f42cf849f0382) (w 0x1bdc453820d13be 0x18cc454878d12f2 0x1e367f38fe9090e 0x1e344ae83531e01)))) (q (q (q (w 0x40a3c6cfe9090e 0x216a3e2c34d01ae 0x25e424f8b3d0382 0x167c5c181810f8a) (w 0x13e44f284f50e42 0x8344ef89bd1152 0x70637b850b114e 0x1bbc1a985c510d5)) (q (w 0x1e344c881c112ba 0x142c4f2893f03a6 0x3f9c5cc84f509f2 0x177424386331fd2) (w 0x70637b86bf0976 0x1f544ff808d0439 0x2360da82b3101a 0xf146cb8bdb12a9))) (q (q (w 0x127e27c8b98843b 0x12ee4c08c3112c9 0x177637b8cb5123d 0xbcc06b87130119) (w 0x26444bc89e501e6 0x142c4ef88a7137a 0xf2c1e2849f1732 0x254a046c3cd079e)) (q (w 0x2572079c8f31e3a 0x12ec0798c3117f6 0xf2c046821d093e 0x7042ee84870b3e) (w 0x3f7a046cfe71fd2 0x32c46e28dcf0cba 0x21f4535875b16fa 0x142c405880d137a))))) (q (q (q (q (w 0x2345cc8f3109f2 0x1bdc7f3859f0bba 0x1772046c7210382 0x123441840f38382) (w 0xe841b88181067e 0x87649f88fd13ca 0x87464f8faf1061 0xe841b8833f05e6)) (q (w 0x27944c889791892 0x13e4285893f11fa 0xef41e283cb1732 0xf360468fe91fce) (w 0xf3e16e8d8b14e5 0x18e41e7886b12b9 0x87422885cb1322 0x12fc25b861b152e))) (q (q (w 0x1c5c2a2854b0aa2 0x26f40a18b7d1962 0x142c49f89df114e 0x3cc1e68b9909f2) (w 0x121c2ec8fe70b3e 0x1c840e086f71fd2 0x142c4f6408d811a 0x1ddc046cb99011a)) (q (w 0x11e421c40f39fce 0xb2414287a70287 0x2c6c319867103a6 0x2d3a0e0c381164e) (w 0xf3649b821d8722 0xf3e1e683811dc9 0xc02f81db1ac9 0x38cc03182b08873)))) (q (q (q (w 0x18c02d8c04893f 0x392225bc139026a 0xa543ad44bb8e76 0xba41208b76852b) (w 0x4ec0318cf485d3 0x24544888e651892 0x1c8450245dd91da 0x227479d463999fe)) (q (w 0x3dba35fc24911e6 0x3e644a6478d8e4a 0x1afc1bb47c9926a 0xc3c364834506f2) (w 0x1bf43e481cf1842 0xbb41de85c10df2 0x354235fc08b0736 0x1ce470f887f1eda))) (q (q (w 0x23b449889111122 0x1e3c40347cf8736 0x1bec1ec80cb8196 0xadc38c8b4b183a) (w 0x22c35f87cf008a 0xef468183ff01ca 0xade28780b906ba 0x3e6445c8d13111d)) (q (w 0x224c44d88bd11ba 0x170437c86fd1752 0xd741de8d03056e 0xade287839b05da) (w 0x1afe4a887711291 0x1f3c49481850bb9 0x17761cd82ed11da 0xbb435f88dd1a7d)))))) (q (q (q (q (q (w 0x374c00488648f1f 0x23cc1268e1f1cca 0xd141bb8b4517e6 0x73c18b830f0d92) (w 0x1be41cd82ed0f92 0x1774689878e8f93 0xffc07285450a9a 0x1f56287839b1a06)) (q (w 0x24544948b190bb9 0x3c438e821b1222 0x1d1c55c887b0f36 0x340c1ff80e50faa) (w 0x17043e486b30736 0x18a43c747d58a1e 0x1d1c2a285dd8bba 0x1c744068a6b1756))) (q (q (w 0x1acc3e487d50812 0xf240a5814d0b82 0xffc072850f056e 0xade1cd83bd1a06) (w 0x34dc391846b0f15 0x29443a3874b0d7a 0x1c621e4ca6b0f1a 0x39404587cf0f92)) (q (w 0xae460e446b87fe 0x11ac13780350066 0x331c1ec88051976 0x143c1ae83bd1a06) (w 0x347452d8d428067 0x18a475e88b884df 0x2ea215cc8930e3a 0xcc13782b9198e)))) (q (q (q (w 0x143c15b835d1a06 0x131c2ef878e8067 0x2c0438c86b71d32 0x1c743dc8a5114d6) (w 0x143c019814b01da 0xce15b839b1a06 0xade25184c51581 0xae6392854b0a5d)) (q (w 0xe6c1ff87c90bb9 0x1acc5d587470a8a 0x39428787190e3a 0x10244068a6b1a06) (w 0xef4019828d078e 0x26141a2892a8067 0x6c418b830f0dde 0xddc11e82670352))) (q (q (w 0x1dc448341b185da 0x11ae02a81b084cf 0x206c3c187870f42 0x272c3b889da8947) (w 0x131e3598718898b 0x241c4c18c071445 0x24a2297c65b0ee2 0x28ba297c52f0ee2)) (q (w 0x24c44c5890f180e 0x131c3a2865b0a5e 0x243c1ce8e848a5f 0x1b2439c89311316) (w 0x1534287852e8a97 0x17762878c590a5f 0x214c3c387a308d5 0x128c31f868910aa))))) (q (q (q (q (w 0xbb42a58377047a 0x6643e981f488d7 0x195c131881f149e 0x152c1bb823d08d6) (w 0x6c402341f585da 0x1974261846d088e 0x152c26281f50aa2 0x3b46de80190172)) (q (w 0x52c0a682b901e2 0x1ad435b86f9028e 0x2ea41ce86b90d66 0x345c5c187190e3a) (w 0x1e6c3ef8b65107e 0x21bc43d887510f2 0xad41598cc70bba 0xcc1ae83bd1a06))) (q (q (w 0x32c60e40198a1e 0x9bc02283d90172 0x293a022cd0300d2 0xddc262823d0332) (w 0x11c39c8d5a808f 0x3b410c82150172 0x1145d4814b183a 0xe742978b6d0086)) (q (w 0x2eac68b8b830cba 0x1d143a3878d1b8a 0x1ad437d8a6b0f76 0x203440786b90d66) (w 0x10245a587190e3a 0xd741de8d030032 0x66287803305da 0x9943ca81ab0f21)))) (q (q (q (w 0x1e9440a8055085a 0x1e343ee881f1036 0x1d1432d865d1b8a 0x203453587190d66) (w 0x1eec287804316da 0x14bc2628409101e 0x1acc53587471756 0xf1c2048719101a)) (q (w 0x1bc035828d0522 0xcc681850f0032 0xce32e874a8033 0x20fc68b82691b75) (w 0x142443d88790f36 0x116325801c8087 0x243c13885691ca9 0x1cec39e8a2912a2))) (q (q (w 0x154401940478e72 0x3e6477c892880ab 0x1ae38c86f9144a 0xef428787711306) (w 0x331c00c816b05da 0x3e6478989308033 0xc5a037c71917d2 0x262a05cc6ef03c2)) (q (w 0xef4681801900de 0x66663850f05da 0x32e4c18be317c1 0x329c6fa809f1519) (w 0x1dc400a813b03b6 0x32c529887f00b6 0x44435f8b45049a 0xde43a08e651aee))))))))) (q (q (q (q (q (q (q (q (w 0xbb4023839b06ee 0x260c7c38864813f 0x3b627d8b288197 0x32e44e8a450195) (w 0xbb45298a45013d 0x924065850f1652 0x12d435f8b45049a 0x39941bb83911a06)) (q (w 0x27e1c08d7705da 0xc3c1a28ccd0e39 0x143c00a88dd03b6 0x27c4a48983168a) (w 0xbb41c083911aee 0xef400c8cc704ce 0x9c45228be2813f 0x243c12682491cca))) (q (q (w 0x27c4628a2912a2 0xbb41de8d0306ee 0x27e00c83910702 0x44c18b81db08a9) (w 0x29141b8824906f6 0x28a44a8890f04e2 0x1cec39e8047118a 0x340c04f86c90e72)) (q (w 0xe441c082ed077a 0x14245a540478032 0x344c488409f808e 0x2e41a280cb9296) (w 0x93c15088390afa 0xddc1bc850901ca 0x1ac20a3cd7705da 0x4ec3d780a5193a)))) (q (q (q (w 0x95c02b8caf18be 0x1d0425a85f91072 0x35dc1bb85090b3e 0x340c52981470112) (w 0x51e17683790222 0x24447c58d131295 0x6740d1857d068a 0x39404f8935028e)) (q (w 0x11c284839107fe 0x641c0837906ee 0x10e20a3c2ed077a 0x28e438e414d8cee) (w 0x68e1a2830e8333 0x210c6898f6d1076 0x2d146bb850910ca 0x220d5c2ed11ba))) (q (q (w 0x44473281ab029a 0xbb41bb824d06f2 0xef40a3809f029b 0x11c00c83910702) (w 0x344c498409f9706 0x237451781cf028f 0xdc47a188411ac2 0x1b2439c8951121e)) (q (w 0xe440238509013e 0xbb468180190702 0x11e3b88a088033 0x53449d409f9a06) (w 0x2eac1c0839111fe 0x20f453587190dfa 0x27c4fc816b0b5a 0x1cc03683bd0a1e))))) (q (q (q (q (w 0x113c226844b00ea 0x340c00c8a090e72 0x27e06d8b5a8033 0x90c1208db5056d) (w 0x2d2c4b841ab8e4e 0x7d628780190363 0x15fc10ac6910ed5 0x1bd437c8ab9130e)) (q (w 0x260c5a0816b0a9a 0x7d41c38727077e 0x7d628783bd0ee2 0x203441e8f631b85) (w 0x2ea41ec88050792 0x15340b5850f1a06 0x20345358baa8433 0x8f62878dc30e32))) (q (q (w 0x1a40218bab0e31 0x340c11e828d0432 0x375a021c16b0a1e 0x1c62034c50f0032) (w 0x254249421998b6 0x130c2d78467088a 0x2d9441f84851a2e 0x21d443c8ab90f36)) (q (w 0x5ac2a6823d10f6 0x1c7403586b71756 0xe1c175850f0e32 0xf0c3b8806b8e4e) (w 0xef40fa80690782 0x262c175806e83eb 0x143c0fa89a3077e 0x7d600c83bd1a06)))) (q (q (q (w 0x33b40db8e511095 0x2ca449342418c42 0x3c410d871c849f 0x21ec408879b0812) (w 0x9965948f168437 0x266a133cf7f06b1 0x25e2134c9711926 0x20fc26185af088a)) (q (w 0x1c7443a887916ca 0x5ac2a686b71756 0xe1c1df89831682 0x9a6287801904d2) (w 0x1a41e083c300d5 0x1a63b883bd04d2 0xefc4c5850f00dd 0x7d436e80691346))) (q (q (w 0x661de8d030032 0x646638f9312a5 0x399400440698a1e 0x1be2878f9280d7) (w 0x126433b80591519 0x44c67082cf10c2 0x30ac43f8371022e 0x2c6c4d3837911e2)) (q (w 0x255402182f30702 0x1a418d8741077a 0x259c44b895f1132 0x25aa021c0190ee2) (w 0x2ae437c857f042a 0x10c1c387271682 0x5ac034870d077a 0x1dc44b3854d0a12)))))) (q (q (q (q (q (w 0x16400a40438032 0x15dc33b8d7717a2 0x22dc1b883a1059e 0x10a0fac05d0932) (w 0x14f42cc404380de 0x1e74078421582b6 0x1ed405f84450436 0x1adc04a857b0986)) (q (w 0x2d0411e871d1c6a 0x2d94748887b0f36 0x21e441f85af10ea 0x5ac2a685090e8e) (w 0x259c4aa83c10786 0x1dc4034831b12be 0x10c39c8aab0e3e 0x10e03787410032))) (q (q (w 0x64034c06f12dd 0x1c7200ccd030086 0x2d2c79540438c46 0x12c76a40958032) (w 0x21a416a871d1ef6 0x2f4c6458c6101b6 0x24bc7b58e3d16b6 0x1c3418d80191e0a)) (q (w 0xef468182f314a6 0x1db44b640bf8eda 0x2fe00c80bf047b 0x3c8c05f876d1341) (w 0x25628780950032 0x28c205fc1911d91 0x9a61758f99173a 0xef41348f05125d)))) (q (q (q (w 0x2541df80191312 0x289a04ac01912da 0x2e0a134c90d0ad2 0x447cb426f876a) (w 0x143c3b68094851b 0xa46312871a812b 0x252146c4650519 0x2d2c4c4409581da)) (q (w 0xad62eb86e481db 0x28b215bc0c90e39 0xae630d8629079e 0xe6e18b8d310625) (w 0x9e613c81150271 0xf064cd83bf1305 0x2f4204ac06f0129 0x3974661849900b2))) (q (q (w 0xddc12480891cca 0x3c521e1c3790222 0x6c5a041f583ea 0xf3e28487188793) (w 0xc5c4828e1706b1 0xe7c176890f1aee 0x3944c583bf1346 0x28d43cc83bd07fe)) (q (w 0xf6604a8d030032 0x340c00c8bcd1469 0x3ba4498442d812a 0x28d417583b51d02) (w 0x10e668180950032 0xf62222c6470d61 0x340c487842d0872 0x237451743d9812a))))) (q (q (q (q (w 0x340c1ec8068885b 0x1bac03443d9812a 0x6404a8a3507b2 0xed474240199a06) (w 0xf663b88982812b 0xf6421cc4c714dd 0x143c00c8b4b1312 0x111e663898887b3)) (q (w 0xbac71283451121 0xbac0e78a5888cf 0x11b6742892888d7 0x10e628780190871) (w 0x143c3b88ef908d9 0x35dc686446d8872 0x11b623683d88927 0x24bc55a8f7b0621))) (q (q (w 0x143c78244a39ed6 0xbac18d84a30987 0x1d12236c3d908da 0x1dc44cd44c594e2) (w 0xd7a263c39d0872 0x1ae435b81650356 0x10146858719055e 0x89c4088b65080e)) (q (w 0x64437887b10ea 0x288a0b2c7270a1e 0x5943a2865b104a 0x22d44fc89cb0e4e) (w 0x2c740458d410872 0x286449483451c42 0x10e417584c70ee2 0x143c594870d08ce)))) (q (q (q (w 0x10e43b88ef882cb 0x5965c181650a1e 0x8fc7cd8a931481 0x1be41af83611462) (w 0x1eec38c86b90d66 0x101c405880f044e 0x289c0b58a050636 0x1ec04582d50ee2)) (q (w 0x23047108a1f163a 0x26841d8894f1652 0x64486850f073a 0x59418d8f6b125e) (w 0x6623683d905d6 0x620d5cdb50851 0x11b41ec81650986 0x5961f783388033))) (q (q (w 0x254a1ecc06f12cd 0x10a638c8b4b0036 0x10e41ec446d8a1e 0x130e346828c87b3) (w 0x641ecc77107b1 0x131c037896c898f 0x198c67240198032 0x663b68018898f)) (q (w 0x279a27dc43f09e5 0x10e4284ca231e4a 0x10e600c86ef0ee2 0x143c37782b71459) (w 0xade00c86eb0872 0x10e636686c709f5 0x8f21ecc2b707b1 0x279a11ec3d9056e))))))) (q (q (q (q (q (q (w 0x288c38d82b78c4e 0x6c1e78a270dce 0x642878771047a 0x1bbc4b5401987b2) (w 0x1bac4b5423d9456 0x6473e43cf9462 0xd14175882487b3 0x13ec7928a2e89f7)) (q (w 0x27bc681801907b2 0x340c03480191a06 0x3bb449843d98032 0x64681850f07b2) (w 0x6479289ee87b3 0xf643778a2f1a06 0x340c03480191a06 0x73468640198032))) (q (q (w 0x152e29e81308a5f 0xc602581d10061 0x2241638e7708ee 0x934670811100be) (w 0x39941bc88610492 0xdc444c8d7706ee 0x15462ca876a8097 0x9240888edf1ced)) (q (w 0x35dc1bb837908aa 0xe4441c457786e2 0x2c001800d1182 0x15f637a85c08af7) (w 0x8347bd83911ed9 0x16b67e189888b2b 0x26609c80990269 0x2d2404c8c5f04ad)))) (q (q (q (w 0x44c6bb837d07e2 0x12d418b81c50b2a 0x642bd82ed0702 0x16b666385ac8baf) (w 0x28c12b8caf0d61 0x17e40c8807d014a 0x95c2398d948bbb 0x4ec62f8575194e)) (q (w 0xac38e861b0bba 0x39940ce8d0d0bf2 0xfbc4d38b5d1aee 0x175c688831306b2) (w 0xe0425a83ff01ca 0x642bd82ed0a1e 0x73c7ad42578afa 0x124a2bdc0190702))) (q (q (w 0xc4c1ac83ef14a6 0x340c1ff80e50af6 0xe0412b8f4306e2 0x1dc42be82ed0032) (w 0x143c1f7842884af 0x12c17984288927 0x2c6c28783810926 0x368a025c2570032)) (q (w 0x2184670849900b2 0x31846bb8e651986 0xfbc4d38b5d1892 0xd6c23682f3155a) (w 0x2c6c44c83710096 0xe041ff80e504ae 0x62025c35d0032 0x164421c40598b5a))))) (q (q (q (q (w 0xc423b857684af 0x2194675808900be 0x39946bb8371113a 0x9341248af30222) (w 0x641c08cc706ee 0x10dc018435b8d9e 0x25e2018c4b510ca 0x3c42d7871d0892)) (q (w 0x3c60b587b9107a 0x29ac3a186b31681 0xc405a80c701e2 0x194c1b7809908f6) (w 0xb1c02d8a8d1992 0x260c44e854d0112 0x143c00c8381198e 0xdc437786cd0d9e))) (q (q (w 0x3b41f983f1039e 0x1dc4025850f06b6 0x3a3448a403180b2 0xc4377850f198e) (w 0x165418740318096 0xe041f78d77068a 0xe4406540598032 0x24ba065c0190a1e)) (q (w 0x143c02c80cb1e16 0x32e36781f480b3 0x641c0825d0299 0x2d74065831b07de) (w 0x399402c887f1892 0x340c1f78a530dde 0xc400c83810d9e 0x2182018c04b0ee2)))) (q (q (q (w 0x2d745a88d771b06 0x1bcc1b8846d07de 0x12c0188b1b1132 0x1bc00c8381096a) (w 0x12e43989ec8063 0x143c00c83870361 0x375a02cc031088e 0x64018850f070e)) (q (w 0x3b60e781a28197 0x3b449782b90e39 0x1641e6850f0702 0xc406580191556) (w 0x39413340319706 0x375a02cc38107fe 0xe1c01887390a1e 0x16479a40cb8032))) (q (q (w 0x128a02cc019121a 0x1b2436e831b1e0a 0xf340658d2d00b2 0x1ce439b87351556) (w 0xe0401886dd0d92 0xc63b6850f0032 0x23c202cc68d0ca1 0x39f2065c8ef071a)) (q (w 0x3b40a340f18062 0x25440788ebd145e 0xc400c83810722 0x28d2076c50f1a06) (w 0xc468180ed024a 0x3c404a89311dd6 0xc40768a350dd6 0xc4681890f1a06)))))) (q (q (q (q (q (w 0x1c74314842c81db 0xbac04a89310a1e 0x254448786eb01e2 0x268c1c38385146a) (w 0x641c08d0301da 0xc403440198062 0x229200cc0191a06 0x97a018c40714c2)) (q (w 0x1fd43e58a6b1016 0x1a639383910fee 0x2562b7855d1e29 0x3b650a865b1421) (w 0x3c637686d91b59 0x29ca092c1c70465 0x6920a3cc1114ee 0x3c347e5414d83fe))) (q (q (w 0x1f41638da08347 0x16aa0d2c14f0322 0x54409841b18b16 0x32ca06fc27701be) (w 0x19a43c241f585ee 0x13545f684d284bf 0xae62ae8e5a84cf 0x2d2a1adc7fd1ed9)) (q (w 0x140c38c442d8a2a 0x3f9221cc6fb086f 0x34a438c83bd0df2 0xbac00c887b1022) (w 0x1dc450744478a2a 0x284a224c019085a 0xbac1f78f99173a 0x1d1474d80ec88db)))) (q (q (q (w 0x111c23689970e4e 0x28541c882eb068a 0x3e4a076c5150032 0x3b44b144478a2a) (w 0x25fc3b88a0f088e 0x3b600c89450892 0xabe1e382af1b31 0xc420380e70ba9)) (q (w 0x3a40758b788063 0x2dfc38c40318062 0xf1e4ee8b4a81d7 0x2af2224c77101ca) (w 0x39473d446d8de2 0x15cc37244938ee2 0x172c7358b9f01e2 0x1c74313898503ae))) (q (q (w 0x2d8c4bc86f10c62 0x326c4a989870952 0x124c37a801b0df2 0x112607680e50892) (w 0x124e254851b08d9 0x318a251cbf50879 0x147476245778a02 0x66c0cf83388af7)) (q (w 0x12b425581228afb 0xc541a385248b17 0x17bc372459585d6 0x16ae22b87370876) (w 0x79c1108223014d 0xcf47128c6b0336 0x2f2c1d8830d0676 0x1c3417581330276))))) (q (q (q (q (w 0x14ec23182b48443 0x1cdc2a142b58b32 0x2b3406d85248a77 0x7540e284d30f02) (w 0x4bc60f8a450fd6 0x38842338315024e 0x1bc410683451d0a 0x79a093c70d05d6)) (q (w 0xc541d8812f1846 0x1daa2d6c6f10626 0xcb439a86e50c8e 0xbac3788acd0022) (w 0x1cd46c745af8e1a 0x175e2ae8fc08bab 0x38a22eec6fb1929 0x1c3437885d50a4a))) (q (q (w 0xbac09385ad068e 0x1886666871a8bbf 0x16b41a38c5b01d5 0x3ae17585df024e) (w 0x16b604080d90839 0x2141fb81511d55 0x38dc38d41518e1a 0x2dfc17f85df98b6)) (q (w 0xc9c34b8b428c7f 0x166475b80090c7e 0x1c3403c807b0842 0x3ac25584ad0db6) (w 0xbac16b8525087a 0x1dac75b8c0c8c7f 0xfdc0aa81510842 0x12b436d870d0102)))) (q (q (q (w 0xbc61341518956 0x1e431f8421025e 0x1bc429281510322 0x12b40938eb305d6) (w 0x3524104463f81d6 0x1112325c70d0656 0x1754372863502d2 0x15742b780090e6a)) (q (w 0x18fc61380a50952 0xbc6358275148a 0xbac3788003000e 0xfd41a381270e1a) (w 0x10f419385de82d3 0x330400986e50952 0x309c4ee855d0ade 0x79c00681a1148a))) (q (q (w 0x1c3417586f105fe 0xcac1fa8347024e 0x1da4279444582d2 0x12a4566841f1a1a) (w 0x309c31f80790252 0x1c3417586f10322 0xcb41fb83471d66 0xcb62228d3902d2)) (q (w 0x3fcc4548c6d177d 0x111469c832d148a 0xcb61fa8347024e 0x3c13a8d7103cd) (w 0x11dc09c81230016 0x10ec22b84590ade 0x49c0b4832d19ba 0xfdc1fa83ef061a)))))))) (q (q (q (q (q (q (w 0x26d437d85e282d3 0x130a196c9b11232 0x30b2222c76b0ade 0x3a142d781e70256) (w 0x2c0028ab5115a 0x1b943268641001e 0x12b417586f10e6a 0x15bc2ae80110e1a)) (q (w 0x2b3406785248987 0xbac2b2812d0bbf 0x18fc76185248c7f 0xa0231fc5650de2) (w 0x22b474281e7059e 0x36c566812b025a 0x1b94320864d0c7e 0x15742b780110e6a))) (q (q (w 0x12b463584d709aa 0x1bc4002800b001e 0x1ac2140c70d05d6 0x269c76480a3014a) (w 0x18d432086470c9a 0xac39a85d50dca 0x15bc2ae870d0012 0x1bc474282eb115a)) (q (w 0xb3e6608ce6814b 0x12a4002807b0149 0x31ac2a880be814b 0x191c32689a7014a) (w 0x1c3475984a90dca 0x143788ec30aca 0xbac456802b0006 0x15bc2ae80090e6a)))) (q (q (q (w 0x31040ad876a814b 0x193409889a70246 0x1bc437280eb0c8e 0x15742b2870d05d6) (w 0x192c1a040bf8e6a 0x5440988bcb02b6 0x1c3404283f716ba 0x157422240eb8e6a)) (q (w 0xfbc0b48ec882a3 0x1324075859902a2 0xac0528735017e 0x159438680050012) (w 0x3a14456856f0aba 0x2fe17582d70de2 0x20ec42185dd10b1 0x3b0c5bf8e85017e))) (q (q (w 0x86205fc5650de2 0x2dfc32886a90c22 0x2fc0ce81a10d1a 0xa3476188ad0986) (w 0x16640a8832b0ade 0x1bc4386855d0aca 0x216205fc2eb05ae 0x7344e884ad1652)) (q (w 0x1c3414680bf0172 0x2dfc17588ad0ade 0x15742b286f11d86 0x157439a8264817f) (w 0x1bc47618b7f0ade 0xac70140eb8aca 0x57c0988acd0682 0xfdc0a8815502b6))))) (q (q (q (q (w 0x1bc407580bf0102 0x2fe17588ad0e1a 0x1d1c2bf86810435 0x14540b5841f1572) (w 0x337c0dc8009070e 0x13845d385d71e2a 0x15942a2871f0e6a 0x3ae254856f0aba)) (q (w 0x2e8c0aac6f91659 0x274405288571086 0x3acc075828d0baa 0x3a14761855d0aca) (w 0x22b405f84a9059e 0x1bc4175870d0ade 0x19043268c2c814b 0x2b3437281e70256))) (q (q (w 0x4406d873513a2 0x294002800b01b2 0x3a1405f84a9059e 0x1c3417586f1115a) (w 0x542052c56f0aba 0x2b3414080db056a 0x1c3417586f101b2 0x2fe052812d0aca)) (q (w 0x1662075c6f11931 0x36456685af01b6 0x15bc2ae856505d6 0x239a095c0a5025a) (w 0x1be4512812d8a2a 0xc541a3871d0e2e 0x1bc41758c0301d6 0x300c45841518aca)))) (q (q (q (w 0x242328013083a 0x5442ea8011051a 0xbac386855d0ade 0x107c61941518de2) (w 0xa3400480130db2 0x5a630d85d50022 0x245fe861d10ad 0x210a0d0c7351982)) (q (w 0x393a10dc8570c3a 0x2a5c132c2eb068a 0x2b1c14642818de2 0x6860b481a10436) (w 0xc5405f84cd01d5 0x3c008812b0e6a 0x5440b482810342 0xbac386855d0ade))) (q (q (w 0x189478f40bf8de2 0x215c601861b01e2 0x4c133841f18a2 0x2cfc008828d0012) (w 0x1c3417586f1017e 0x86205fc56f0aba 0x66c21e8a3d064e 0x286c314892681d7)) (q (w 0x3c638e87190df6 0x3434013810916fe 0x3ae3868e2501d6 0x1fac07581e10a5d) (w 0x4bc2b283151c4a 0x132425684a9014a 0x157405f86db051a 0x1c3437882eb0ade)))))) (q (q (q (q (q (w 0x2dfc73680f081d7 0x3ac1a28347061a 0x1b6c25484cb051a 0x15bc05280bf0dbe) (w 0xbac37885650aba 0x2aec47040a58e1a 0x286c50f8947124e 0x1c6435986fb1432)) (q (w 0xbac6f880bf865a 0xd1c5bf83451d66 0x2dfc1a280be81d7 0xe2c4c640bf868e) (w 0x3c61e689b91272 0x204790819117c9 0x343401d803d00f2 0xc3405f8d391e86))) (q (q (w 0x1b6c25684ab01d6 0x1c3475982eb0de2 0x134a05fc347014a 0x2fc05286f10a4a) (w 0xbc7c140bf868e 0x3f346dc8d7714a6 0x1d5c1ce83ef0e72 0x29437884d705d6)) (q (w 0x2324792891e81d7 0xd14095cefd1256 0x1bc426984f5068e 0x2fe05f84a9014a) (w 0x54638b86b510ed 0x2f2c09941a18c52 0x4ec0a781228437 0x2fe3b880be84cf)))) (q (q (q (w 0x294c140c1cd0841 0x3f346bb80eb0172 0x1d5c1ce83ef0e72 0x1dc429240eb85d6) (w 0x12b4686843509a2 0xbac37886db0952 0xad61a380a50e1a 0x14ec06d858f0b29)) (q (w 0x3c342d58115159a 0x134c59f8435083a 0xbac37882b509ae 0x215a15ac0a50e1a) (w 0xfc2338dcf18a2 0x1c3415a800b0006 0x2d5437242b5817e 0x962167c4d7167e))) (q (q (w 0x69c1938619054a 0x173c3868203087a 0x2a8c54b871c854b 0x73416784a9054a) (w 0x3a1c07582b50b9e 0x1c3417586f1017e 0x1db41a38345014a 0x307c4ee812a817f)) (q (w 0x79c2be83f5148a 0x115c2388221024e 0x38940528cdd0876 0xc4c1d8839d0e1a) (w 0x1bc405f8315005e 0x12b416740eb85d6 0x3ac0e685ef1f66 0x38943788315014a))))) (q (q (q (q (w 0x3ae38682eb017e 0x4ca093c1e10501 0x4ae0bb8b0903d6 0x162c0708fbf0265) (w 0x12a438685250256 0x86c07f40e1895a 0xac070812b84c2 0x1fac1d881e7004e)) (q (w 0xc5471284ad024e 0x3ac26884d70956 0x2fc3788313073a 0x386175870d014a) (w 0xc9c62d8a970e35 0x4ac21e805d051a 0x31ac19e8abf01f6 0x13d4070857d0336))) (q (q (w 0x12a425684ab0fd6 0x3ac26b84d10db6 0xc4c18a8e25073a 0xbac38680a5017e) (w 0x7f45b7405d8de2 0x2fe7268104814b 0x2af2070c65b1765 0x27a075c6f10a42)) (q (w 0x18c45c2409f85d6 0x7dc771412b8e1a 0x189c28b8f9483d7 0x88631587168437) (w 0x3412140c01b1352 0x1c24768428d9cc2 0xad631389a8854b 0x1d6a167c01b0bc5)))) (q (q (q (w 0xa4e1e9835f0526 0x3442186c5e31231 0x76c176813b034a 0x6967a1805f1f1e) (w 0x2a844238fd90601 0x196c582887b10ea 0x5d41248e8e864f 0x5243ae41758742)) (q (w 0x5920a4c3d506c2 0x3e9446441658e1a 0xcb639983a28657 0x23a21d1c9dd1731) (w 0x189c4728d810eee 0x3fac44484a911b2 0x186c46784f50746 0x2df42f088e4879b))) (q (q (w 0x1fa44378a7b0602 0x23a416d861b1fd6 0xc021e9c3ff0c12 0xc7e3f4886f063e) (w 0x21f419184dd186d 0xf561e586f70fea 0xf4c18f86ed11c9 0xffc474860907aa)) (w 0x1ddc16d84f51fd6 0x233c1d183cd11c2 0x1e6c6f70e2e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2251510887994791519974630409420804),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(12,5704785945),(13,974901),(14,128654404575399),(24,26900997842411247316148249),(25,14020088496555383291949),(32,1144037463540572278),(33,6912933961),(34,131403183644839),(35,15100526671),(37,138546786934809),(40,70124486700667224745771140),(41,92368641532036),(42,14020088492707092594733),(44,9408965507256858460330),(46,1148535015250239645),(50,108312365498509),(52,93998594453823910320685101),(53,579417600612967842296559280261),(55,5704687641),(56,8412670130557251231768),(59,14610172612439680614406),(63,92365487022120),(67,1139536614974202025),(68,95668115996806),(70,76170148627212777139175448),(71,139652339499127),(74,8634085154322931490912),(76,990895282651873425),(78,74356907728502485467472022),(79,7932955736241769619603),(82,77078097838972648086167721),(89,1044962120432017571),(91,604184260707775028044046843948),(92,1031427680909017221),(93,1387155418501259283),(94,75566940623001156840734867),(95,65289890294415920385376392),(97,76473634987717077598093490),(98,207993875130454222513822023684),(100,138546787459173),(101,810742501396193341),(108,945856537733341331),(110,139653413519479),(111,56826228843879116003491980),(112,940942028866989159237881798692),(113,963870386419851410),(117,8301994215350797050009),(118,77078319114303449845997593),(119,1148545463832068262),(120,1135012671697289277),(121,7821991491139132686360),(123,435807185773713844138603446325),(142,986391685037916307),(143,619035913036677177452637946002),(146,70126146975193350909771939),(147,8449559144797226287238),(149,1148544913740587177),(150,1035911484024823897),(158,792376530320781445275872280607),(160,14093884496544901898271),(161,14228693133),(163,563000534916046868),(164,7748657933327505630536693407170591),(166,1148544911861538985),(168,37783433336941037450797097),(170,6913040472),(171,9076667381809801404573),(174,7047484990858535887001),(178,9408681751889541742758),(180,5172623589183502739356414096326761),(183,193137990638882247014325813254),(184,138546787565669),(186,58337570657900681810362502),(199,76775792403413169945649278),(202,6778789961),(203,10847144907794861588519),(204,100616521949272),(208,4612235513111291207721),(209,604185469892033728732838142157),(210,40545997675942804759440921044477739141),(213,534980375038277396597455464525083279769606),(214,9371954914522668916883),(215,8052879221495280024446808461721604),(216,58493130969887786238063657035741003806),(220,1053962173263577112),(224,76170776199369478392750120),(242,56523702313132271911280787),(244,1026919682362613907),(245,55617339989819574940057736),(249,15301787689),(250,9076766462650938220691),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(263,130870831952070099880812585),(266,123160269340827),(267,65289853518022464668844201),(268,15436791896),(269,55530236583961),(270,1135009365041324077),(272,7919444009),(275,3383611),(277,7969754639999511502998),(286,1103508359388889140),(288,37782732347126299540922406),(290,9297974263098257735804),(295,117659019182120),(297,1139539363417530501),(299,9408942985959515545750),(303,9003069581441411424420),(304,74356944617484283339317401),(306,1098978926540431493),(307,544759510679549845813184315532),(308,1135028615890567264),(310,1112512817314111641),(311,16980091061),(312,1144042962843959422),(313,2580789),(314,105015240040582),(315,100065961246871),(316,586850077621869731040353034387),(320,105557411668009),(326,139094730997785),(327,64877964746825),(328,64878098972713),(329,7748657933327505630536693407170607),(330,115457101795695838296924199),(331,14093884496544902397999),(338,1148545463832297638),(343,11806479192865353621549),(344,8043699253277296402579),(346,105560163524672),(347,123152349569120),(348,8080633274372057178252),(350,58337570702943275355152518),(351,6936818032266821443724),(352,609124836751509062139663032454),(359,6778429481),(362,97318121750662),(363,959370087072440498),(367,207993875831552096154192756740),(368,9335178527111715979421),(370,125358553686100),(372,94905362591999278646140963),(386,1135012671696379957),(390,864783495351541824),(391,103366442524836),(396,69823915520289693616095396),(399,1020100980378085062910801256498),(402,93696104699460626340290579),(403,314474552636898127638983712804),(405,92369178140696),(406,1139544860908806317),(411,855785096552431766),(415,968376734759198867),(429,64382236699012566656319528),(434,94905288805022433112514586),(440,102815948365981),(442,8449410519962276364451),(445,855787295844155546),(447,1148520721598988442),(449,9335178535359664062652),(461,604172774547402602715880464536),(465,15033630847),(473,1139511323186798761),(480,8264979114614571147327),(481,340316432242453798605056338104238419779708),(483,15033630775),(484,6510256181),(486,55011733174670120458821656),(487,1103508360865300532),(492,1098925042685149209),(499,1148524020670529670),(500,3137917),(509,9371810785588483047585),(513,96716463916148333144834080),(523,1603406818917769252),(526,887298196832829572),(527,109412279795844),(528,950348591616016516),(529,1022406185653944452),(532,12215287896),(533,11953868503918762827780),(534,6510010393),(539,7919558681),(540,712729),(541,125358017388676),(542,1753287),(543,1884359),(544,4686035998007800537148),(547,6509994009),(548,77078318979195461024882713),(552,269902968788186869195566759980),(553,100067035119783),(554,923326993851793540),(557,1098978926540390553),(558,7919689801),(559,986377388634980484),(560,1058434982672908420),(565,9002857885317668905129),(566,8302007727800892956829),(574,995364242830393397),(579,1026937271796375576),(580,65289853387414776134705289),(581,954868682038452288),(582,8117414164280642871429),(583,11437512784544772055078),(585,1013428127954018461),(587,9076870067985174937766),(590,123159329734800),(591,8117549279966917795987),(592,139100503318681),(593,896317493198766227),(594,1270061829732941851),(595,14499546213186808733714),(603,4462595634781988683334969405259900),(604,105559626555456),(605,8670816494189718904986),(610,37783433354935644885319712),(611,139104127500388),(615,76473819455154515420578005),(616,120960776315076),(620,869295895300309149),(623,237708063293524588112805756934),(629,999917878962077846),(632,75566940623001156505100451),(635,117661972217953),(637,1099004215442186409),(638,4685765761137155350569),(642,8449532113851935424645),(644,125359358738457),(646,14227808281),(665,9076793500193768792262),(669,9408839397670125191322),(675,106390158035981287140532256),(677,8228234248557685874828),(681,262472305979671137239970709570),(697,99517815881782),(699,57181517570121),(701,1098996520874180761),(702,9076653869361651818659),(708,12913153249393756520478),(715,1144037465621479638),(716,1008928926708973726),(717,1144037465621479582),(718,1144037465621446814),(726,63475874371180876157657220),(736,7919542297),(738,1099003115997667492),(739,123152349585504),(740,14647192232167689969698),(746,77078097897524392185446578),(749,285857938298936282707347226200775570227977466122092574),(751,554662729721730287673114050707),(753,7919673385),(755,37178453918299658996064292),(756,21104029984373460365543212132409221126),(764,131403183644834),(767,954868680628895785),(770,1098999269653364825),(773,9002839869815888814141),(777,1071984270166769830),(779,1396149973036736550),(784,8412724196294982893656),(796,1720513604644421711),(801,7969822195092963901573),(804,8523427187535832834217),(807,8191345281055881388189),(815,3547451),(819,1139548160047939772),(828,999917878961954963),(829,4685765761137155276832),(830,8744788135111843749940),(831,9335178535358053064861),(834,851279846650101800),(835,1648378493627318318),(855,3144083010451462239192467322085426),(866,115763650198590891613986876),(896,70126220757662196756037765),(934,139105067114622),(943,8449455562006669369497),(944,123159665344601),(945,604179726793211598816805068946),(960,73752592523240602730545284),(963,14647012050793696116740),(964,14130777986340447813677),(966,1711436583985127484),(969,1711436585125773371),(971,3121467),(975,9335038892430503157900),(979,1044961020786090148),(980,14462598659850004201478),(981,14056968488198980911154),(982,126456052408487),(984,5973385295),(985,139653413257335),(987,1098999270056067285),(990,102763085447249917576388681),(991,40545835399340252837651917452054642748),(992,3219739),(993,28683330126454147512456834814838543505086860214290),(994,7969961814379067605145),(995,51346137428214010855224758015877374005),(997,3416379),(998,105561035907136),(1003,3449129),(1004,123153221943337),(1005,9002857885867424719011),(1008,193133457167108237248782532614),(1010,33551602663466231138893870),(1013,7859263336088862007430),(1014,6789181034780523896965),(1017,64877964755017),(1018,3383607),(1020,3449143),(1021,3547447),(1022,959370087072440467),(1023,14499618272979467206722),(1025,139102919499972),(1028,89070240825423),(1032,3547457),(1033,3285359),(1034,3252549),(1035,8523620437),(1036,864756005345951785),(1037,14610298737421724516418),(1038,63473212966842433501781209536843579458),(1040,1004422576154566802),(1041,3318111),(1043,8670825501388973645981),(1044,6980116567),(1045,529902416081260367648156778536),(1046,1040457420621848745),(1048,89070240825416),(1050,6912925769),(1052,774708206148550700),(1053,756693807639068712),(1055,3514721),(1056,1144003375592931454),(1057,1026909785281298532),(1058,3416421),(1059,3449189),(1060,14056905430107817787460),(1062,3383655),(1063,89070912028804),(1064,134705677983913),(1067,1035916984536039526),(1068,963859390498111574),(1070,869292046472691846),(1071,8412489981624555479084),(1072,810737003167514676),(1073,864780198695960640),(1075,729666712316706840),(1076,1134996176338190460),(1077,1044961022799421613),(1078,954852191243370580),(1080,309521886043776935682948923472),(1081,4899282969),(1083,309521885896220999688657412137),(1086,3383679),(1093,47152018080079915230937104),(1094,539798683283568282616250826892),(1103,837765198806908986),(1106,1396149973036736534),(1109,120960574849203),(1110,959370086871089316),(1134,1031427680909017261),(1146,76169189585709516013969469),(1148,100065759526936),(1149,58337570662409229239976070),(1152,128657491853468),(1166,959369535638675603),(1169,8117414164280441520261),(1182,8707894651364685938852),(1185,8523653161),(1197,58337570675921678262050950),(1200,14020097521898660306997),(1211,62870636635070970534658181),(1214,567041525614650189470453932166),(1223,56221692169610204904169533),(1226,1112495222980583577),(1238,846777897163497605),(1247,1031427681110368389),(1248,1099008615502201037),(1250,9003002017000365596813),(1254,1099005318040756393),(1258,8191327264458147020934),(1260,10201342041),(1262,15033630809),(1264,58337681405925716353327257),(1273,34714232175998011382568290275386300969195655241734),(1277,11806208974139200823344),(1281,74355727132375418844422291),(1283,64878166056985),(1285,5172633493308538213648956292317342),(1307,14362091609),(1308,100616521982053),(1309,117657945514073),(1310,15034138713),(1311,52594619603403980974112900),(1312,8523224525002375504008),(1313,8560158545546373832840),(1315,3416373),(1316,7919689829),(1317,3449141),(1318,139646433304617),(1320,3416405),(1322,1387141674270367764),(1323,3481957),(1326,1026915284316102803),(1327,531480287877177385),(1329,7919558729),(1330,75566940623001157109244051),(1331,14563590248),(1332,852071),(1333,3416445),(1334,38388006945207401595723824),(1336,1715907196317302816),(1337,1387177408666705940),(1338,77077544224957612397109392),(1340,11363649245956488470569),(1342,1031425481348817032),(1343,8560158537849188417689),(1344,1396185707433091094),(1345,761188060813131800),(1346,11363649245956354228269),(1347,11363757354887399489581),(1348,11363464594523139973161),(1349,106115556245548),(1351,128099816112168),(1352,314467298823712513132631269408),(1354,15237560108916392214578),(1355,15436415081),(1357,1098999269854716051),(1358,104465954168967),(1359,9076798002144061595846),(1360,3547445),(1361,14362542169),(1362,6899911046515867852950),(1363,38388006913682203868504096),(1364,76473782561670215822180509),(1365,1135009372758876221),(1367,1603340847884836900),(1368,9076870067985375895718),(1369,8523251547150365376681),(1370,1098981675520925843),(1371,9076770979996407218326),(1374,9003024536647971258525),(1377,115457101795695840444506167),(1378,1112523260997075125),(1380,134702322122836),(1381,833265447134036008),(1382,959364587500781715),(1383,1777782),(1384,954858789118541908),(1385,7919558741),(1387,8412530542063915925548),(1388,9003056068992054100132),(1389,11400380600668360351776),(1390,97318120980524),(1391,8707908163813708046500),(1392,9408839395470833500310),(1393,1031427681110368419),(1394,9002857885867424686243),(1395,869292046204256390),(1396,7969822190145161535621),(1397,69822587350204539489927302),(1398,74355727132375418508853392),(1399,9408663734191557648528),(1400,7010591510957722460310),(1402,869295345141883030),(1403,869299743993495686),(1404,465518653890705178656339263620),(1405,73753182900152593737392292),(1406,9076626847213192241302),(1407,9334975842585475784837),(1409,1711436584052031547),(1410,14020097521898190503981),(1411,70126220757662197494259848),(1413,8560118012050081652872),(1414,1139537714687156393),(1415,9002857884217955950755),(1416,9003074085041173471428),(1417,852023),(1418,619026846056096037842839535750),(1419,9408884439714182324393),(1421,1135006073687121981),(1423,837768498280669245),(1424,609123930057148854766536884358),(1425,9076667381809868628118),(1426,8560118009301034098824),(1428,720983),(1429,7919640663),(1430,64878099079256),(1431,124809335472341),(1432,843877),(1433,1148520721666203798),(1434,534854480056560543610554261638),(1435,1040432681274597526),(1436,14093884498192760496190),(1437,138001259675772),(1440,7919640661),(1443,7121298999747529744544),(1444,1148522920890466438),(1445,720951),(1446,9408708773487305965718),(1449,139646433173529),(1451,139648178307161),(1452,1062977070777671843),(1454,9224218816401340883101),(1455,604184865318429923084078465157),(1456,9335083946570597965993),(1457,100065759404086),(1458,3449173),(1459,959372836119961781),(1460,725165861937872960),(1461,139102448779348),(1462,5906178089),(1464,8191345281055680061597),(1465,69822255308815611099938950),(1466,1053962173800874181),(1467,94905362591999278646181930),(1469,38388006873147058308923428),(1470,1711437685778645052),(1472,1387144423317872676),(1473,156),(1475,11363757329598632009764),(1476,9039949558238112309417),(1477,1099007517265797316),(1478,11806353092076122857503),(1479,9003074085041038762147),(1480,11806488200064943972400),(1481,69822587350213885338714246),(1482,9076811514592278274246),(1483,1108014716520554694),(1484,1040472),(1485,2023512),(1486,843864),(1487,8560320698775009304709),(1488,38388006913679454955257901),(1489,8264871011734195830873),(1490,73752924596188818204934349),(1491,128657693253756),(1494,11363757328498919055396),(1495,11363577188362316185625),(1496,1711436585126092860),(1499,1396180759362289671),(1500,64878166155337),(1501,57181114802231),(1502,11437445230550093021225),(1504,7932928714643804045465),(1505,6980116553),(1506,70126220762173494709846185),(1507,9003074084491282948259),(1508,7895936130260004798553),(1509,119859250946199),(1510,16979574880),(1511,128655344099495),(1513,9076653869361651851427),(1514,455615133428830169469295992983),(1515,712789),(1516,64878098972745),(1518,105560029175872),(1519,6980018249),(1523,9076640358562769715350),(1524,17047535735),(1525,7932955736791659724953),(1527,7969961829224420925593),(1528,6980042807),(1529,17047142519),(1530,968375087236694163),(1531,1099008066954502308),(1532,609136322690561087681225105472),(1533,5704851497),(1535,968371786755547283),(1536,139653278343241),(1537,1777768),(1540,309521886043808464729033637924),(1541,7969952814327645249700),(1543,1711436585125814331),(1544,1711436584052023349),(1545,470472832268470357781831139465),(1546,968371786755522707),(1547,74355948493304303560343689),(1548,1139529467276443805),(1549,11437512780696078565398),(1551,783714856385847430),(1554,869298094323605668),(1556,995381289220677764),(1559,534855083523274103454310801542),(1562,8117414164280441512081),(1563,14093884498194169839678),(1564,1031445275444158597),(1565,105559089651776),(1566,1135035763789889620),(1567,2398355981899552628777),(1569,76473265998789109007851653),(1570,129208119943341),(1571,68626385290013864731876430770409496629),(1573,105561035808832),(1574,6912663593),(1575,604185469892033728732838142116),(1576,140203236565190),(1577,123158255353952),(1578,105565330800704),(1579,140202765713472),(1581,15436791927),(1582,4612100397975174750249),(1585,6980165720),(1586,6980116565),(1587,62870636635070971071570060),(1588,100066833137704),(1589,1148522920622030982),(1590,11275395177),(1591,58337681405925716353351833),(1592,11363464595622852927529),(1593,1026913077574344741),(1594,64878166057033),(1595,64876890890281),(1596,869299743725060230),(1597,14094388937636923261046),(1598,12952739925),(1599,8191327264457341984921),(1600,74355948497810652570968233),(1601,6789226065828122878088),(1602,5704851511),(1603,8523522121),(1604,73753035317191151377784965),(1606,9076798002144061104275),(1607,15301861417),(1608,6288081818312266927601166880006194),(1609,6510256183),(1610,64877964754985),(1611,55531243233321),(1612,9003038047446853370021),(1613,14362787959),(1614,1908824),(1616,1139528917520195737),(1617,116558433886297),(1618,125358687682657),(1620,17047142488),(1621,100067101573164),(1622,1008876143438897217),(1624,1711437685778513980),(1627,105558821044279),(1628,138003475005653),(1630,15033114709),(1631,139646433411169),(1633,97318390186118),(1634,64877092216873),(1636,56523776100114064710279313),(1637,828750302635163737),(1638,1026943871617933408),(1639,11437553318590417379366),(1640,73753035317191154599231620),(1641,837764099160416317),(1642,2251600032976984778332598683672619),(1643,8560118005452542083217),(1644,1139539913710731452),(1645,968380035307593881),(1646,15302434957),(1647,1053962173263904832),(1648,1053962173263806516),(1649,12544200349672429494291),(1652,4990042272649342409390900605296790),(1655,14093884482798926438459),(1656,139103724937412),(1657,7121289990348714803263),(1659,115457101795695840444555323),(1660,846777897163530373),(1661,68626385329632782282582868442585980983),(1664,4259615216634865379300079022350520556188090398),(1665,8523522073),(1666,16979574848),(1667,1139531114798645405),(1668,16979329103),(1671,16979574863),(1672,73751559392992931148497048),(1673,6778716201),(1674,1098984424568447157),(1676,139098422493208),(1677,94905178138070439944429594),(1679,6678482553739794333720),(1680,100067638698036),(1681,626473225785868121846104432704),(1682,1139548708125802560),(1683,1040488),(1684,11806353092076257116185),(1685,116555279663145),(1686,1135035763589218428),(1687,7859155249148049301661),(1689,9408938480160462266546),(1690,564532698138107373520033136656),(1693,1585320401323098191),(1694,106115557138476),(1695,125352782102624),(1698,115457101795695841518247991),(1699,869290396399902854),(1701,83568857096216),(1702,1071984270166646947),(1703,477897147109416773485173669941),(1705,74357608907455764484284594),(1706,869298644415062074),(1707,127008962420909),(1708,53332018798633),(1710,12953559221),(1711,1777791),(1713,609136625549358428175966994597),(1715,6789163015433339715729),(1716,74357940935343790536409266),(1717,124809067012292),(1718,887309743919513732),(1719,9076622342513851834518),(1721,1013427026160492697),(1722,14093884494344469831742),(1723,9224227824150619857043),(1725,1139536614974103716),(1726,1031430430157873321),(1727,1098999269854716083),(1729,8449455557607280443525),(1730,8671001134076987064454),(1731,6863004039872313966650),(1732,8707908163813372436644),(1734,8449617691592382103648),(1736,41543364908085667526766038615963779250),(1737,628941247772833421508950286486),(1740,11806479192865823391789),(1741,38388006945207401595723808),(1742,125350835822633),(1743,465521676315952699018382164108),(1746,314474552747727231760135004205),(1747,6752319077326712242228),(1748,1004420376862843026),(1749,3568263527607189239452275158109090302256349190),(1751,1711436584387829820),(1752,1112523262876360900),(1753,7969862735736215904406),(1759,4990076947061397710151019712938130),(1760,9002839869819446394941),(1762,1711436585058664493),(1763,1387141674270367780),(1764,64878166073417),(1765,6980034633),(1766,7919689769),(1767,843817),(1768,869287647083937937),(1770,864795044854800448),(1772,1108014716520554662),(1773,8560158544446459527332),(1774,9335178535358053187741),(1775,9335115478367811158212),(1776,8707894651364685750405),(1778,10883930309550351187974),(1779,972878685253345416),(1780,9002979499002228670617),(1781,314474552747727231760134938660),(1782,7919640601),(1783,968391031162069145),(1784,7859128224800969097373),(1785,5071211541165355067697820354396340),(1787,8707908163813036957892),(1788,9002880406064584663187),(1789,57430765657765662059315344),(1790,138002401026172),(1791,7969961814379738636420),(1792,6789163013784072274065),(1794,55617007930405251917725829),(1795,8523220020303370723478),(1796,815246651652546713),(1797,7084364974254185283648),(1798,4612140932570844381229),(1799,8560320691625230835845),(1800,1098984424232886429),(1801,14020097521898190544941),(1802,9002853382267797389469),(1803,9371761233896812986494),(1804,70126146975193350909526149),(1805,70124486732196270763475077),(1806,604182445806381054213051416672),(1808,9408668240540568248489),(1809,1098979476296204435),(1810,1107986675685277831),(1811,9003038047446853369988),(1812,73753109099658352319414429),(1813,7785341243557791547526),(1814,67706782702952797156032608),(1815,6936696433977169420421),(1816,9076626847213796245663),(1818,794711),(1820,9076870068535265927331),(1821,999917878962077875),(1822,9076640358562769789097),(1823,532372554352735999789439778950),(1824,1148548761561784510),(1825,69822587350213336656715910),(1826,1040457421293019305),(1827,1112518865903722660),(1829,92369782382724),(1833,9113736533434378256516),(1835,990910679573217461),(1836,7822234731705210650708),(1839,130307497607292),(1840,8523620377),(1841,8117436690524915507333),(1843,56826413392396192471875724),(1844,8523251546599669833878),(1845,1099007517265797284),(1847,100062068416566),(1848,100064081748022),(1849,106115086934070),(1850,12953501750),(1851,71333560125763489614766213),(1852,9003042535651170205859),(1854,139650191237145),(1855,7919640649),(1857,17047142504),(1858,1098981675453817001),(1860,8449617713036080480408),(1861,1031445275242553477),(1865,1098981675722277045),(1866,1396185707433091110),(1867,66498447197157976588894340),(1868,1711436585864364092),(1870,869294244891959449),(1871,1026937274548166740),(1872,8154415749262129758261),(1873,1135012669683114037),(1874,69823915515782244624154758),(1875,71334482607099957166186636),(1876,309517654655852327595355291684),(1878,38388006945207401260097577),(1879,123152349528105),(1880,1908839),(1881,959372835784401053),(1882,9076798001594171441305),(1883,972894631258988677),(1884,1908791),(1885,106115020202153),(1886,125906632220845),(1887,1135012670756855861),(1888,7084364968756828586048),(1889,1098981675453816985),(1891,53171067135856878937267547814341312518),(1893,9298194946623871098933),(1894,8264983616569360810080),(1895,8560320691627646886052),(1897,819750800968704165),(1899,619034704184649047666267979927),(1900,609122116668419432823647404168),(1901,9003051565391419908265),(1902,8264956589474239889504),(1904,1031443076219551877),(1907,6510157865),(1908,139646433239081),(1911,9408965512754416566462),(1912,15637332056),(1913,6980116505),(1914,1053968771273293926),(1915,1139537164394733670),(1917,125350835462169),(1918,15301541929),(1919,7969952807180618244249),(1921,7969961814929763090585),(1923,123155503644713),(1924,128657491853384),(1926,1053968221517553861),(1927,579421832369809290518511001762),(1928,15301681193),(1930,1053965472738410592),(1931,1053962173935091798),(1932,116554742792233),(1933,116559507677268),(1935,1031423831544315944),(1936,1148520721598955670),(1939,138546787426329),(1940,7010609527554449784979),(1942,140203168596070),(1943,75566387153117803982545065),(1944,11806479192865823367209),(1945,123151745458217),(1948,118761551593565),(1950,116554742833236),(1951,14228045921),(1952,8486533697737938059366),(1953,9002857884217955950725),(1954,427446166400878266673539187374803858604072),(1955,92367500353576),(1956,8523620425),(1957,15238145581817094758450),(1958,1026943871618039904),(1959,52894600262762031548563522),(1960,123151745212457),(1961,76775054551657472173531254),(1962,8449428533810962776118),(1963,9334881263696175505462),(1964,6715430087282637553718),(1966,9113754549483296104617),(1967,73751559392992931215515712),(1968,73752297262755879597580372),(1970,116556152184916),(1971,100063477768246),(1972,98963966140468),(1976,9003042533452146950277),(1977,8412530542063110619180),(1978,8302034750497363517593),(1981,9297974257601974780028),(1982,64877964730441),(1984,571996911368631905544590999686),(1986,7969822195093433688209),(1988,62870636594534725597626501),(1990,15435898921),(1992,9002826357370692771973),(1993,720949),(1994,6980042805),(1996,8523251546600475345065),(1998,9297983254902872915992),(1999,15301681255),(2000,15301861479),(2001,828750302635278425),(2003,83571406872600),(2004,604183655912936430036950655113),(2005,8154420250116200046739),(2006,75869098223371226418159803),(2008,100062605385782),(2009,887299847174111366),(2010,604186074318050032504494243974),(2011,68916040527927558104449156),(2012,959369537316626589),(2013,1026941675816788109),(2014,9003038047446852853892),(2019,9261319493223376789691),(2020,74357940935341590908985522),(2022,959369537115160733),(2023,896319142197739652),(2024,9335011869184880951453),(2025,8117454704923626414213),(2026,103916398608428),(2027,9335151509363249078453),(2029,968378385771700377),(2030,7919673417),(2037,116558434131992),(2039,57180309495861),(2040,756688308201627672),(2041,89070643503128),(2042,83569930969112),(2043,100064081780790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481207 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc0dc85571cad 0x23240eb8bf71cd6 0x2364551862b0952 0x1bc430d84f50746) (w 0x159446343d39fd6 0xf4c7fa88e487ab 0x1bdc38b83cd119a 0xf4e2548e56879b)) (q (w 0x189c2548f2f11c9 0xcac65c88d91546 0xf3427a8feb1a4e 0xcae7f583a307aa) (w 0x4140f0818b00a5 0x1efa1e6c3150206 0xa405f43d58952 0x119639d8fc6888b))) (q (q (w 0x10f2233c2ef161d 0xe4c5d0447189c6 0x13263958d448987 0x3aa42f386c11811) (w 0x22641c788c08997 0x64c00044e19146 0x3a545bb875b0156 0xa4c00f83d11502)) (q (w 0xcae19588e68003 0x389c26a80050889 0x138e3c48b38888b 0x3f6a297c6c71589) (w 0x344277455187ca 0x2f14559458b8962 0x14f4410458f8c62 0x2e542c980408b2b)))) (q (q (q (w 0x16ae00d84af09d2 0x206a2d7c01b0e2d 0x1566e280550f1a 0x17522ebc5cb15f5) (w 0x1744b945d58e12 0x1c6437b86fd1376 0x17fc14089570972 0xbbc0e288ac8973)) (q (w 0x179e33883ba8bbb 0x6c38c851713d5 0x21140db80e08bdf 0x14444f540e194d6) (w 0x198433780088bff 0x10d440180088c13 0x178c515463599b2 0x12d41ec80f28c7f))) (q (q (w 0x19063be89b687b3 0x5d61d08175026d 0x2fa451280410259 0xd843cb8744825b) (w 0x1f6c67c88568c8f 0x72442b464b956a 0x13cc292464d83b6 0x37c09d85950b7a)) (q (w 0x215c016843f0272 0x1b8c1788e571156 0x3f342ee85710dae 0x641ac8a13115a) (w 0x28c41da89b701ca 0x135c07e8fd281bf 0x1022cac57109a6 0x16f609d856b0eda))))) (q (q (q (q (w 0x195e0c08c931449 0x28cc3b78b411449 0x17c4a6838501e6 0x165450986570b7a) (w 0xbb41778857133e 0x239c18b86e305e2 0xf3c18d89b701be 0x1bf451883b505fe)) (q (w 0x37e51883b5061e 0x16561d8864d062d 0x3cc2dec7711465 0x19361c380e5096a) (w 0x2441098de5032d 0xc841af813d0516 0x1fec32f89fb080e 0xefc17186fd1022))) (q (q (w 0x4fc2d284de832f 0x101c145809101d2 0x1c9c1c3874713f6 0xb8c37e83210646) (w 0x14ac3e144df877e 0x89c1b08145015a 0xb8c19184df1016 0x1d1c2378719077e)) (q (w 0x1c5c0cb887b0e8a 0x195e39383870dfa 0x14ac31d85a50aa5 0x202c1b0835f080e) (w 0x195c3fb87f50f96 0x21ec3a3874508de 0x1bf438b8719032e 0x1c9c1c383bf05c6)))) (q (q (q (w 0x289432688e68cbf 0x1c6432f85070032 0x1bf450089d3117a 0x35cc65c8d908c9b) (w 0x239c50e8a2b04da 0x27ac28b85010c4e 0x19be2b284f5087e 0x33c17b8e0115dd)) (q (w 0x75442b4681869a 0xcea344c681038a 0xbac00780cf19d2 0x3d0451546b7868e) (w 0x344c11e46b99a26 0x17448546bd85fe 0x148a360ca130d7f 0x13c700810901ae))) (q (q (w 0x22fc7108aef183e 0x1bce02e834705d6 0x1ae417586bd0629 0x141c379892d0d6e) (w 0xd1c485805d1426 0x1b0235ec70d0b3e 0x26dc35e88e70032 0x4b438c46bd9466)) (q (w 0x167c35e87570dee 0x1af65cc8a32825b 0x140c50e84931215 0x1af60968a250d7a) (w 0x3bfc7a0863f1259 0x239c1a38521062a 0x4b451282eb0d7a 0x370231fc6f117d2)))))) (q (q (q (q (q (w 0x3cc1a386ef1e82 0x284c00c88e700e2 0x28cc4db82eb0c7e 0x18fe0798a1280e3) (w 0xe0431f85210799 0xbac37784fb156a 0x28cc0968a25136e 0x1c447380cf068e)) (q (w 0x12b4075890a879b 0x26dc47383cd090e 0x1c4519812d144a 0x1bc46af8abc81d7) (w 0x3ac00c8a13095a 0x4b45128a3300e2 0x1afc038c90b136e 0x13e47818a1c81d7))) (q (q (w 0x24b435b86b909ea 0xbac48583150d12 0x239c1a380710e1a 0x26dc0758a130032) (w 0x316c7be89ea879b 0xf3411e80eb1426 0x35c12b44fb85fe 0x6447383cd09f6)) (q (w 0x289403880eb1426 0x242a038c9b7025a 0x31d2075c0711c22 0x27ac075823d1472) (w 0x1c4c06b833d05fe 0x15445f482eb0686 0x1474781412d80e2 0xbac0968a1304af)))) (q (q (q (w 0x242a096c0710686 0x13ee03883cd9d66 0x8fc34381ab10a5 0xd8c3ad86c30c7a) (w 0x21f45b2836506c2 0x21bc43a810b044e 0x36c1c58b05016a 0x73c42b894d0152)) (q (w 0x274c45e81c503aa 0x13ec509850f05d6 0x8f4366812d11ce 0x267c3938be9077a) (w 0x1c41f28a3307b6 0x6ae07582ff079e 0x143c0d58c951259 0x4b447384fb1426))) (q (q (w 0x1c41f28be9047a 0x242a075c2ff01d6 0xd0c07581ab89b2 0xd0c0d540eb80e2) (w 0x1ae449641ab80e2 0x6ac2be885703aa 0x284c28780eb03ea 0x1c4c09688e709f6)) (q (w 0x864075c0710686 0x6ae1d4890a825b 0x4b427c83cd1425 0x1c60758a1d00e2) (w 0x3ae0388c93130d 0x284c075877d1449 0x2b944d6885681d7 0x325a096c7fd0de2))))) (q (q (q (q (w 0x1b8c51584d509ea 0xc3c1898f411f66 0x1bc40388987117e 0x4b6096892d0ffa) (w 0x3ac09682ef05ad 0x4b63318ef481d7 0x261a075c1ab01d5 0x16520d5c0711696)) (q (w 0x86637888ad04f2 0x1d0a11ec72b1585 0x289211fc7250a92 0x239c37e877d1bda) (w 0x1c44c380eb06a2 0x10473088e681d7 0x261c2cf86fd0eae 0x3bd213cc0eb00e2))) (q (q (w 0x19ac33f83090432 0xed417f83cf0c96 0x1c44c380eb01be 0x866518890b0ae2) (w 0x28c413c876d1465 0x26dc03889870c9a 0x2d04509427981d6 0x9e613c899e8613)) (q (w 0x28c21b1c2f11599 0x261c32683658eee 0x289407589b700e2 0x2b3213cc99f04f2) (w 0xb5c18443cd8216 0x9e4176890b073a 0xc2603889870dfa 0xd4c4968f8d0e2d)))) (q (q (q (w 0xc2403889870dfa 0xc2421688e68613 0x16f2184c071130e 0x26dc5098019011a) (w 0xc24512874101d6 0x124c21b8a1c89f7 0x1bf447380191426 0xc245128071130e)) (q (w 0x10de48580eb136e 0x4ec2688f4119b9 0x11b42b28fcd095a 0xe740d584f509f6) (w 0x242c21b818104f2 0x16f20d5c309144a 0x2dc75e86f1090e 0x3940d58391129a))) (q (q (w 0x2894485839d086e 0x9e407589b70612 0x3cb20d5c365016f 0x284c6568a33016e) (w 0x6ac03889870dfa 0x3a5a0d5c0eb136e 0x115c15c81170056 0x1c44c380df025a)) (q (w 0x3f5c399821901d6 0x6ac48582ff079e 0x9e405b8a31073e 0x38ac07e8358825b) (w 0x270409d84d1095a 0xb5c096847f08ee 0x22fc7eb890b01be 0xbb40758071130e))))))) (q (q (q (q (q (q (w 0x28c41cf82ff079e 0x3bdc0d58279016e 0x1c605b8a310356 0x1c6205bc7771449) (w 0x1c44b5801b0bfe 0x3ae3748aa881bf 0x4b6254851d09a5 0x3862092c1f70249)) (q (w 0x14443f941ab809a 0x9e67d581348433 0xc2600d831f0e2d 0x331218fc6271775) (w 0xe7e00d83658a22 0xf3e16e83890601 0x3a5a02ac1af00a9 0x3e457a41af822e))) (q (q (w 0xedc07544379a8e 0x11fe2a68b0288db 0x2da249c72b0001 0x17bc47340b781be) (w 0x289227dc07112d6 0xc9a2a4c0df0ee2 0x19bc4854327837a 0x6c31f87170e32)) (q (w 0x13ec07280df144a 0x25ac05b83ff1d96 0x1524519407180e2 0x6c7ee407180e2) (w 0x15605d8054816f 0x37c51280710c81 0x2c730801480e3 0x3c84462800d0006)))) (q (q (q (w 0x20403c8083113e 0x2ee44e803b007a 0x2ec444834b0081 0x1e4041889f1e42) (w 0x1bd401d803d0102 0x138205dc89d153a 0x9b443680f30eee 0xd2c1a38863109e)) (q (w 0x34001800b1112 0xec01e8f21118a 0x140c5cc40df953a 0xf479088c509f7) (w 0x1c4c45980df0076 0x20c44f80bb113a 0x22ea05dc08100f2 0xcb433388951522))) (q (q (w 0x5ac7e885711132 0x32b42c18ff315a2 0x20403c80150082 0x2c00188630106) (w 0x1ddc1d288c5001a 0x1bd436886c7109e 0x3400580031166 0x15265e48b9881bf)) (q (w 0xe3c1ec8ad104da 0x1e400680030016 0x9b636380830102 0x1b1c1368e151131) (w 0x34001800b109e 0x2cac00a426d9182 0x218c06f826d07b3 0x2ec1de83db065e))))) (q (q (q (q (w 0x2c37a87131166 0x2314179800d0006 0x1e4041889f1e42 0x227401d803d0102) (w 0x2c00185488177 0xf479088c5001a 0x31b438b40df8076 0x2f9c06f834d0dee)) (q (w 0xec01e8f21118a 0x9b63bb804081bf 0xbcc1a083db0dee 0xec01e8f21118a) (w 0x19c3cf884e865f 0x166c22b8531065a 0x12a428d84f30322 0x645688ab70dd2))) (q (q (w 0x1e401f832f1fe6 0xf6c43180830102 0x2c00182f30682 0xec01e8f21001a) (w 0x357c55b419181be 0xcbe01f803b065b 0x21b4079c01901e5 0x218c270832f0a93)) (q (w 0xcbe006800b0006 0x3fcc00c832d15a1 0x37c0c8832f1ade 0x2ec1a083db10c6) (w 0x227c1798f21118a 0x34001803b0016 0x20403c803f007a 0x213a05dc89d0106)))) (q (q (q (w 0xfe400c8ad100ba 0x38947f9834310c6 0x2c2b98d6f0682 0xf400680030076) (w 0x2274041808100f2 0x5206fc0bb06ba 0x37bc28d8ff3088e 0xc01d800b156e)) (q (w 0x226444e803f001a 0x1bc44c419181be 0xc0c8886d01be 0x11fa037c00d0016) (w 0x15fc00a8c3707d2 0xf94279851f118a 0xcdc3718dff077a 0x1bc444834b067a))) (q (q (w 0x227401f803d0076 0x37c44c83890036 0xc0c8886d0176 0x3dd2037c00d0016) (w 0x21045a088b70b22 0x218c00c8889011a 0xe240c8886d00de 0x2c06f88990036)) (q (w 0x227401f800d0006 0x2242037c0bb1182 0x13e47c9408d869a 0x4040c0884e81bf) (w 0x186c07788be8323 0xfc01e87171b9e 0x35cc42740ef8036 0x3bc4488aef065b)))))) (q (q (q (q (q (w 0x2b4400680030016 0xec6b7889901be 0x1bc459803d113a 0x3be03c80830102) (w 0x3bc1fc832d0681 0xc00580df15a2 0x20c0408079001a 0xffc03788b306ba)) (q (w 0xec6b788990176 0x2c1ec803d113a 0x1bc459800d0006 0xec6b788990036) (w 0x1c6203cc03d113a 0x2c00180df9792 0x22cc37d80ef801a 0x389203cc06f00f2))) (q (q (w 0x227400185730686 0x2c1a580de865b 0x6c44e800d0006 0x3be00d80ee81bf) (w 0x13fc083818d116d 0xcbe01c803b09ea 0xc005817f109d 0xec07780ff001a)) (q (w 0x226403780df0072 0x1be03c88a3065a 0xc00588410eda 0x30644274079801a) (w 0x13d4006800b0006 0x22644c78f930a92 0xfe41a086e305d6 0x2c43180790eae)))) (q (q (q (w 0xf400680030076 0xd7444e80830102 0x1ba01ec06f0176 0x2f2201ec03d0ef2) (w 0x34001800b065e 0x227401e87131166 0x1e65cd803c80df 0x2c5e4834b00dd)) (q (w 0xf4389800d0006 0x2f22037c079113a 0x1c4c5cc8dcf011a 0x2c001871100e2) (w 0xfe454e88c5001a 0xf4386808100de 0x227404180bb06ba 0x21b428588a8807b))) (q (q (w 0x1be00680030016 0xe401d84f50321 0xe6001800b001a 0xe47f985171151) (w 0x14c40964039801a 0x13ac363870b0b36 0x2e8c27f88b3156e 0x13d40378039002a)) (q (w 0x34001803b0016 0x1bf438c8081007e 0x4a41bd4003807a 0x3631680708017) (w 0x10fa01cca4100e1 0x172c038403b8c02 0xfe2e88070807b 0x1c2037c69100e1))))) (q (q (q (q (w 0x185403840798c1e 0x20e30880708103 0x1c2046c61300e1 0x180410540bb8c32) (w 0x3be300820881bf 0x1c2094c6010f59 0x18bc03841918e22 0x82e31880708413)) (q (w 0x1c2196c70f00e1 0x7fc038432f8e12 0xd062e9807083ff 0x1c21ecc69900e1) (w 0x1a5c03843db8d16 0x10fe34e807087d3 0x1c223fc69300e1 0x7e403842038406))) (q (q (w 0x1386306807083f3 0x1c20fec1fd00e1 0x8040384205840a 0xc6618c80708403) (w 0x1c2275cbc700e1 0x2c5c03845499712 0x160e3008a968afb 0x1c22cac85100e1)) (q (w 0x2e4c03845bd9a9a 0x174662880708b97 0x1c22e9cb0700e1 0x2fdc03845ef99e2) (w 0x18366ec80708bff 0x1c2307c82d00e1 0x311403846119aae 0x18566df80708c27)))) (q (q (q (w 0x1c224bc49700e1 0x1c0403846199d4a 0x2ce05980708c5b 0x1c2317cedb00e1) (w 0x2bac03846319622 0x18fe73480708c7b 0x1eca06ec60101b9 0x2dcc03846418c02)) (q (w 0x19364e680708c97 0x1c2333cbc500e1 0x2ac403846498c92 0x19be53a80708cd7) (w 0x1c233fce4300e1 0x2cdc03840c38186 0x1a2e6b180708d13 0x1c2348cbf900e1))) (q (q (w 0x39140384693961a 0x1a6655980708d2f 0x1c234ecf9900e1 0x3e0403846b99c0e) (w 0x1afe71c80708d7b 0x1c2360cfb500e1 0x2e5c03846c38f8e 0x1c0667d80708de7)) (q (w 0x1c20a6c14d00e1 0x4ac03842a5854a 0x163e2c780708257 0x1c22eac5d500e1) (w 0x5a403845d78bae 0x1c6052807082d3 0x202052c6010d6d 0x1806105819103fe)))))))) (q (q (q (q (q (q (q (w 0x1ade7c985171061 0x13d45d18abd109d 0x218437880e50842 0xc00c886d0d6e) (w 0x1be42b981688e13 0x1c6438e86f50dfa 0x117c3848b991082 0x2184378842108aa)) (q (w 0xc00c886d0d6e 0x1bdc3ab826c82d3 0x9b61ff816910ce 0xc2308ba70f01) (w 0x16140a085a88d6f 0x161673a89728283 0x81a384c4311d4d 0xc51f470f8536))) (q (q (w 0x22600180888e23 0x2c52391c00315ed 0xc66147438006 0x1dbe0018b208ed3) (w 0x2d221f3c00307cd 0xc63547838006 0x9d600182748f0b 0x3da3c4c00318f1)) (q (w 0xc15e40f78006 0x1e2e00189d4857b 0x11523c6c00311f5 0xc4ad44558006) (w 0x108600184208f1f 0x117a230c00308c1 0xc211445f8006 0x1076001841c8847)))) (q (q (q (w 0xb523c8c00310b9 0xc2e542d58006 0x1e560018d848b97 0x38fa3cbc0031ad9) (w 0xc71547998006 0xb0600182c08f37 0x25f23cec00315cd 0xc30c479f8006)) (q (w 0x18f6001863c8c33 0x30ba325c0030c95 0xc6a347a18006 0x19fe001867e8f47) (w 0x1faa3c0c0030f01 0xc59a47a58006 0x1af600186bc8f5b 0x12da360c0030d81))) (q (q (w 0xc1e144b78006 0x1ebe0018fb28787 0x49a3d9c003183d 0xc0ba41278006) (w 0x10de001843682eb 0x1b92001c0031a9d 0x47a3dac4a9065a 0x47e007824b06e2)) (q (w 0xce2051c0a30111 0x34c044433998f6 0x1eee17c8ecc8f73 0x1e743dfc0d3066d) (w 0x1f1e1aa840d881a 0x1e223e4c7791365 0x3e4a3e7c58f009e 0x1f5602087d393ba))))) (q (q (q (q (w 0x289c1ff801b0eda 0x1f7627a8f928fb7 0x37ba3efc3a501d5 0xbd437247e38076) (w 0x319a3f3c3410322 0x2c943d180970142 0x2f4c16083e10f12 0x1e8204bc35503ee)) (q (w 0xf6c32840a18f46 0x279a01fc72f007e 0x1f6c3e442c1998a 0x1ff471647db944e) (w 0xc3c1788edc8fd7 0xeac37587f38626 0x1f6c4b3834f144e 0xed45b085088757))) (q (q (w 0x645078a270ae2 0x259c1d589b311c6 0x2321d5c9070fb6 0xed43f945098416) (w 0x289c3ed89670dd6 0x259c1d58353120e 0x32f450743ab8fb6 0x1fce3b68a268fb7)) (q (w 0x28a2402c7571799 0xbac7b848079a4e 0x19b42ff481f868e 0xb064ee82c09043) (w 0x28a437b8f531e0d 0xeac49483ff0fe6 0x3c521d5ca270f92 0x522eacd330baa)))) (q (q (q (w 0x3f6a3e4c2ef05e2 0xe243c947f3877a 0x9ac0888174904b 0x4ea0bac78f0f22) (w 0x1c8c02d81830732 0xf4372426b920e 0x7440ed888c8f1f 0xdbc29b80151992)) (q (w 0x16c135813103ca 0xf7c1ee839906e2 0x60e48387230306 0x1c6409f80e91d8d) (w 0x3a61c9801b080e 0x1bb44ee812d1479 0x22d438c8055141e 0xe4c00d89f91396))) (q (q (w 0x288c5d681bb0756 0x25241c982db150a 0x3a2202ac5450756 0x6ee78a8f0d0ade) (w 0x6ec22b855d035d 0x18cc3768e6b1c1e 0x6bc0608a0e835f 0x30647189070732)) (q (w 0x1543b98cb11451 0xe4c3fb8a4714d6 0x1d2a0d7c3ab1292 0xe4c202826300aa) (w 0x1fdc5238bad14d6 0xeac0d789b305b6 0x1563fa880b1292 0x2df4294846f0fc9)))))) (q (q (q (q (q (w 0x30dc3ad8dc51962 0x6be1c9801b0e42 0x98e006803d0549 0x3cc44d981af18a5) (w 0x292c43e880f10ea 0x31c45de81ef0fd2 0x25241c989cb1252 0x15430b82db0756)) (q (w 0x203c0748c5683df 0x98c5118a871496 0xb6c1d589f9116a 0x220c14a81ae81d3) (w 0x6be390801b10ea 0x39c4718a7f0081 0x2eb418187190352 0x3a451481af1496))) (q (q (w 0xe4c00d89cb0416 0x39e0f682db0756 0x6c074c5c70e2d 0x185c0f780e7035f) (w 0x6c16d80550646 0x173c21140559292 0x7be00d87d881cf 0x17ac23484bd0aa5)) (q (w 0x1d1470686bb0e4a 0x295c4fc89cb1b8a 0x2a1c52588750fde 0xe4c32d81bd05b6) (w 0x6c51187190756 0x7f4050426b9292 0x3041aa8319147a 0xe4c5c383030352)))) (q (q (q (w 0x3e4c27a82db0756 0xf444cd894904d6 0x1541e589b305a6 0x1f6a050c1ef1252) (w 0x2a6c50740c18dda 0x18c427587af197a 0x194c2a280c10bae 0x292c43a87450e8e)) (q (w 0xeac1c987210142 0x9ac7c984f50c66 0x2864a481ef1252 0x8ac23a87b30af1) (w 0x2a6c0688e4109aa 0x12b427a89dd147a 0x1f6c3768b9f002a 0x98c197857d0d7e))) (q (q (w 0x3e4c0508a2900de 0xef41d58741007a 0x24a4135863300aa 0x188c2d7405583de) (w 0x1560d780548143 0x188c00d8a3d0e35 0x3fbc50740c193ce 0x188c01d80c11bde)) (q (w 0x1544c187d313ce 0x6f430e84ca835f 0x279a0f7c3930cb6 0x18ac2d740b7816e) (w 0x18644f389290457 0x9ae06b80b71446 0x9ac0a6c43d0299 0x28f43158f94852b))))) (q (q (q (q (w 0x9ac14a892913ce 0x1f4c02a8983035e 0x9ae3158d26835f 0x288c34b82959252) (w 0x6c4f3843d051e 0x33340a843039432 0x288c1d583931252 0xc0e06b830282a3)) (q (w 0xe4c30e85c31b49 0x279c51e8bd887bb 0xc0e00d80d70606 0xec06087dd1b25) (w 0x6c02083030696 0xa52060c9831452 0xc0c4f380c10c32 0x1f4c0d789831452))) (q (q (w 0x37443c440c180aa 0x288c0a883dd0c7e 0x10439083030182 0x260c3e981af1452) (w 0x25241d5801b00aa 0x1bdc7d18c9480ab 0xcec49483e51452 0xd1c0c8863d0d72)) (q (w 0x288c02a896705d6 0x1e2460980fe8183 0xd1c57a8dd10f46 0x2ccc4cd415185d6) (w 0x21dc6f587271452 0x170c0a88929036e 0x25241d580c10c3a 0x288c02a8967068e)))) (q (q (q (w 0x1bbc70889068183 0x30602a89670182 0x266c48389951645 0x25241d580c10716) (w 0x30602a8967068e 0x3b7437787610c41 0xea474e8ec31d66 0x35c50c86fb019e)) (q (w 0x30602a89670182 0x241a0d7c1890b95 0x118c50540c18182 0x288a00ec01d008a) (w 0xacc077824116b2 0x259c4a483ab041a 0x8ea022c1ed00aa 0x1144948edd009e))) (q (q (w 0x1a9c34a806f0112 0x8543b5869f0d46 0x33c069801d06fe 0xfbc59981651fb6) (w 0x1c9c020899b0e1a 0xd1c1d586b30e3e 0x26cc02a896705d6 0x1fcc798401d8182)) (q (w 0x21ec37d88111432 0x25241c887450e2e 0x1544b3801d0756 0x3cc2022c0c11366) (w 0xcec3eb83bd101e 0x540d480cf043e 0x207c01e800d0bee 0x194c32d8a230dde))))))) (q (q (q (q (q (q (w 0xbac1a383ab008a 0x2524159805512ce 0x80c75780c11366 0x373c49481ed0e1a) (w 0x75c70e40459252 0x6de1a386ef103e 0x179438a844313cd 0x18742e186f90c0e)) (q (w 0x21bc43a884d108e 0x6dc511865b0e8a 0x7b402281ff03ee 0x3044d989490722) (w 0x7402a89670756 0x1741dc8312803b 0x1bec38c87610de2 0xcf40b280d71432))) (q (q (w 0xbac1a3870d003a 0x259c1d587410182 0x1bdc020401d80aa 0x76060801d1452) (w 0x24a2022c3a9120d 0x30600e89831ea2 0x2c4a0b2c29b1da5 0x7600e8983056e)) (q (w 0x8ea0dbc1891f09 0x13431985f70d56 0x75c18a86e10f92 0x259c06083530dde) (w 0x7451140c180aa 0xd3c18a401d8182 0xb02060c2ef038a 0x1bf46be8929003a)))) (q (q (q (w 0x241c75983a90b0a 0x85602a896707fe 0x8546668773100d 0x8541a787ea842b) (w 0x1544b389070752 0x1540228966842b 0x8542e08a0e808b 0x87e37e801d11c6)) (q (w 0x259c0228d151306 0x281c507404580aa 0x344c4944241842a 0x238c10a8a0f0a1e) (w 0x1143778a23003a 0x3b7210ac05512ce 0x18046ed843d01b6 0x85410586b903fe))) (q (q (w 0x1b3c365805512ce 0x85610f8983008a 0x1be400e824111c5 0x1bbc51182150c3a) (w 0x11602a8967008a 0x260a10ac01d1e0d 0x85449481ff078e 0xadc38b421f803a)) (q (w 0x744ee42418dee 0x87e10f86f90e32 0xa5617583450629 0x6ea074c6f901d1) (w 0x346c6860d023a 0x64451486f71e9a 0x3a410f835900ba 0x645078fcd1f72))))) (q (q (q (q (w 0x7447180451366 0x6ee02a8967073a 0x112451182411451 0x3f340dd8d2f03ae) (w 0x1544b383ab0e82 0x1144d98019141e 0x6ee483801d11c6 0x87e3a0805d0891)) (q (w 0x90600e83a31451 0x87c1a283b90fd5 0x85449482410892 0x26cc00c8a0f0376) (w 0x259c00e88e3008a 0x761d5874100aa 0x149456684e50a85 0x173c20e84d3022a))) (q (q (w 0x3c3436c86df0dc2 0x1e9c2fb8e0f012a 0x74c3198e6b0ce2 0xa0a022c6ed003a) (w 0x11202ac24d0cd2 0x241c00c8a0f01ca 0x9ec3228094808b 0x1f2402f81a51cee)) (q (w 0x741d886f11be2 0x2543e98966812b 0x283c483801d0592 0x2561ff80e50032) (w 0x73c4b3821b13cd 0x740228a23012a 0x25626f8718808b 0x27e445a86811306)))) (q (q (q (w 0x1040e881c3002a 0x1fa43fa801b07fe 0xf3c5258875101e 0x740e781a912ce) (w 0xeac02288e31336 0x69617b8a02802b 0x9fa00ac015120d 0xaa406f41bb979e)) (q (w 0x1b842e786b115de 0x3b3c2eb85f7093a 0x85631982c90dda 0x266c4c183c1091d) (w 0x32f410a8a0e8437 0x19c453e8233009e 0x238c020801d0592 0x186c38c83ff008a))) (q (q (w 0xadc51140418e2e 0x1ae2020c7170082 0x28644c182eb01ae 0x1be437d86fd12ce) (w 0x12fc53942158036 0x21ec3fb8747148e 0x1c9c0cb86570cbe 0x259c4c185c7043f)) (q (w 0x1c6438b8353069a 0x27e44e588b50082 0x1d0400a899b11ea 0x11447182150756) (w 0x10605b8a22802b 0x188c30783a1120d 0x1042d7801d13ce 0x38244834015802a)))))) (q (q (q (q (q (w 0x238c00e801512ce 0x1d0c09a4015808a 0x151435740418132 0xe24393813b0262) (w 0x21f4000404585ba 0x2dec43787f5044e 0x1c9c00d8c11028e 0xf3a000c2dd0712)) (q (w 0xa8c525827d0352 0xd8404486531002 0x4d408581590c8e 0x28a44c180010a8a) (w 0x11402d83e70f12 0xeb412e89cb116a 0xe2439383bd003a 0x60c4cd82dd0756))) (q (q (w 0x2da470489e112ce 0x544d983ad058a 0x259a022c7d3003a 0x544d980451d76) (w 0x44c13c4015803a 0x5600a8906808b 0x2bd204cc7cf0071 0x2de3d181fb17aa)) (q (w 0x51e16382bb0111 0x60e00a8f331251 0x6c2d7821f0e31 0x60c5074215871e) (w 0x87e3638db08307 0xd0c17583a70625 0x9ac51442418de2 0x279c00a89290ba2)))) (q (q (q (w 0xf341b0427981d2 0x28a454083d1018e 0xf413c843d0baa 0x18c43d784ad085e) (w 0xe2439381cb001a 0x1fa411387f505ba 0x19c42ff81a9079e 0x18444b381830dda)) (q (w 0x9e61d5801d01d2 0x24a40d684f51989 0x259c00d89e7002a 0x3431887af0c22) (w 0x3a433885ff0396 0x175400e81830dda 0x18ac2808bf0835b 0x1b9450c81911306))) (q (q (w 0xf400a89290f6a 0x18c43d784ad13ce 0x19c42ff81cb001a 0x60c00e86ed01d2) (w 0x15042ef84d28553 0x10f43798f0d0a6a 0x17fc0e587af095a 0x266c13c89830da2)) (q (w 0x3a4006863108ca 0x60c376801d0ce2 0x266c13c8983035a 0x1c020d6c2a908ca) (w 0x1c9c4c1827987a2 0x1eec4cd83cf0fd2 0x18444b381a903be 0x18c43d782f70756))))) (q (q (q (q (w 0x17fc006803d0396 0x60c36b86ed0ce2 0x26ca154c01d01d2 0x98c3b981ed0436) (w 0x1fa43fa82a91452 0x1eec17b899b079e 0x259c00d81df0352 0x18c43d783ab0c22)) (q (w 0x19c42ff81cb001a 0x740c186ed01d2 0x10bc01e81ac8437 0x3431887af095a) (w 0x3a433885ff0396 0x86c0c1801d0dda 0x3a61a38256803b 0x28f44c1896705d6))) (q (q (w 0x1c5c38e8b130036 0x5400e8ccd0306 0x74666871d13ba 0x6c3ea4015802a) (w 0x15bc21884d6803b 0x134a0c1c6db1bfa 0x1df400a41ad8f5a 0x6c22e89de8437)) (q (w 0xade31189de8553 0x141c15dc7710029 0xc0e3118bb88583 0x34ea1bfcc1911fd) (w 0x14447ca43a38a9a 0x14447c943a78c4e 0xdfe254837e8757 0x3b842758a9b1011)))) (q (q (q (w 0x194c31389fd0dda 0x32c43a287170a8a 0x1c841c7888114d6 0x26ac1bf8a050c72) (w 0x8ac49082a90036 0x27d44f8877d0952 0x3e4c27a85010a16 0x5402383ab002a)) (q (w 0x74c2eb40478756 0x24404422b8dda 0x72154c0130022 0x362200ec76d0eee) (w 0x1dec00a437f88f6 0x61e0c380148773 0x521e0c7750029 0x158c00a43c78eee))) (q (q (w 0xf7e2908014879b 0x521f2c5b70029 0x15ac00a43e78b6a 0x6160c280148887) (w 0x520c0c1810029 0x159c00a44498aca 0x123e2b4801488bb 0x5225ec5610029)) (q (w 0x16c400a4495892a 0x137e2c88014897f 0x52287c5b30029 0x126c00a45218b76) (w 0x14d62dc80148937 0x5228fc51f0029 0x63400a451b8a36 0x155e2ab8014831b))))))))) (q (q (q (q (q (q (q (q (w 0x522acc5590029 0x5ec00a45618b1a 0x5de0bb801482f7 0x520c5c18b0029) (w 0x167c2cb40158b7e 0x15962cf859c8ac7 0x166a2b3c59f0b31 0x167c24e45698b3e)) (q (w 0x14962cf8524893b 0x15e22b5c59f0ae9 0x167c29145758b3e 0x15e62cf877e8a47) (w 0x193a00ec7790039 0x1c0c11e457d8aba 0x132638184c8847b 0x15da0dbc355036d))) (q (q (w 0xd5404c45778c3e 0x2de1aa80b68133 0x5220d1c4570345 0x1cac14941498e56) (w 0xc9e1c983268527 0x2f62001c3ff0005 0xf447a2458d8dfe 0x124e38184928b23)) (q (w 0x3cc7eb83851325 0xaa4786847513e2 0x114c04642a98dd6 0x1bcc1ed803f0322) (w 0x184400689410552 0x257c33680870bde 0x11d601e89df008e 0x165e1968dcb13e9)))) (q (q (q (w 0x11d42ccc7791355 0xbc425880c288eb 0x7344a0826d0552 0x17bc4108611005e) (w 0x11c4af86eb098e 0x11d421e832d13be 0x112c22680731a6a 0x1664227806d00ea)) (q (w 0x11c349895e8187 0x1bac41042a993be 0x34d44ef804712be 0x1d4225844d00e6) (w 0x1b9223ac44f00da 0x117c25982f10b2e 0x11d431581e1039a 0x30c39882a91242))) (q (q (w 0x1cc0368d35007a 0x113c226844b00ea 0x277c023895f0dd6 0x30c3138d268187) (w 0x222a061cd0f13be 0x2cac68442a980ba 0x11d606189f50e0a 0x27c446d8ca11115)) (q (w 0x1cc03685070a2a 0x113c226844b00ea 0xadc38e447588ea 0x3092061c4750186) (w 0x30c68442b783aa 0x11d631589de8187 0x1b12259c5170e31 0x1bc41a9860b0f4a))))) (q (q (q (q (w 0x236c28b89de898f 0x18e45028b99098e 0x2482263c0c30dee 0x11d669384c708ea) (w 0x11d44af804713bd 0xaec50444759356 0x277a23ac21b08ea 0x25ea23ac4751cfe)) (q (w 0x1bf44af8a090552 0x1b423a801b0dee 0x1134225807500e6 0x8242fb42a9889e) (w 0x194c377803d03ae 0x1be43de88711a6a 0x1b424284830d66 0x1134225807500e6))) (q (q (w 0x1534023895f089e 0x28141d1883d14a2 0x248415489f10186 0x2822023c71916da) (w 0x277c02382bb1732 0x11e15489f10f62 0x2b5a036c1d71c45 0x2a0c11d407383ae)) (q (w 0x6449c407585a2 0x150437240c39196 0x14e46b442a98a7e 0xe8e0098f0e85a3) (w 0x3c3436c866d1bbd 0x9b2225c72f0e62 0x337c00880130012 0x242b684d6889b)))) (q (q (q (w 0x113e398872f0db6 0x4c136877910c5 0x3c34227874d0022 0x113e373872f0e62) (w 0x133c27a8c9d0895 0x112e373844f0ada 0x1c5a227c6d91af5 0x1b9c41084758b06)) (q (w 0x113e227874d0dee 0x19aa241c6f70e35 0x7fc251448583fe 0x3c0f144c78d2e) (w 0x66c077400f800a 0x133e1cf89e281df 0x14e607981d3163d 0x206a03bc04700ed))) (q (q (w 0x11c3d4453f808e 0x165e02387fe8adb 0x11422a9c0470aa5 0x11c3e14451808e) (w 0x166e0238daa8b33 0x27ca0b7c04702dd 0x11c3f0459d808e 0x16c602385e88b3f)) (q (w 0x65a2d9c0470cad 0x11c04a4197808e 0x11e0238214812b 0x112c4b18c8712b9) (w 0x15a43c542158e9a 0x1a2c5e5810f087a 0x3b0c09c813b01fa 0x646698feb156a)))))) (q (q (q (q (q (w 0xf1c23c8f1901e6 0x1b6c36c800d0bde 0x1cb439887330da2 0x1d3410686e70896) (w 0x16d63a7844f03ba 0xe041da80f31205 0x113422582150b6a 0x1cbc398874d0ef2)) (q (w 0x24441c280f2842b 0x75c0ee8917124a 0x258c29c8912870b 0x373c10a4385870a) (w 0x1ccc225844f070a 0x1de42268455003a 0x85639787310e9a 0x75c29cc01d12ad))) (q (q (w 0x35ba2dac779089e 0x142c24145b7819e 0x2464315844b135e 0x1de43a689a90b6a) (w 0x186c6934215842a 0x1b9c21985f50b6b 0x1de4226866d0db2 0x16e639787310e9a)) (q (w 0x265c49284fd1289 0x16ee58f80f312c6 0x26bc48c86f71031 0x7340e381cb0b76) (w 0x1ccc3bc85b9042a 0x856227844b0e9a 0x1ac203bc78700ed 0x3d5c4a9409b8136)))) (q (q (q (w 0x10ac40a853e8897 0x3a5c4e28138889f 0xbac0c886e48a7f 0x16ee2ac8b828b73) (w 0x2d5a2dfc3a91569 0x9c22e3c0e5191e 0x134a138c4bd0aae 0x2e0a2e5c4a90dda)) (q (w 0x172e2e585d58892 0x177e3768e6b189d 0x13d407285cb1545 0x171e28685c70a2a) (w 0x2e642e5c87313dd 0xd1c78145e58b8e 0x15a22f4cbf305d6 0x12407f453d8a7a))) (q (q (w 0x181e0e6841e8c03 0x25bc510851f0bd1 0x3ba438b801b0df6 0x17a652685e511d6) (w 0x1eba305c38f01e5 0x1944309800f033a 0x39ac5c586610e76 0x258a0cec03d07b6)) (q (w 0x45c020461f803a 0x34ac69340418e7a 0x11bc31b84508c43 0x12160c8848488a3) (w 0x295c43a8bb10bd5 0x17ae6e387ef1496 0x2e1a24ec07d0939 0x1bec1474639837a))))) (q (q (q (q (w 0x8245af8cd08c7b 0x191601e81d70dde 0x4222dbc1910b6d 0x16842a943e587ca) (w 0x193e1e580308c8f 0x30da32bcca30e31 0x137c274465f8dee 0x18ec2d285528d03)) (q (w 0xd84203846f0a56 0x1f2c405874706be 0x65c3fb87f510f6 0xefc38b85b30e32) (w 0x1bf41718727070e 0x82c16482328aa7 0x16960e7834503fe 0x16222d9cfdb1419))) (q (q (w 0xd843e8852d1046 0x14b6171872b0b22 0x162665184ff0b65 0x1e4a2c6c5010b19) (w 0x26fc43645918716 0x16ce57186ef156a 0x4246f3829b0145 0xa41a981ab0c8a)) (q (w 0xf410481d70bf6 0xd442d940a38dde 0x6160c280888537 0xe1c4a28ebd132d) (w 0xd4c036463b8722 0x84183406d8dde 0x36404440218046 0x2102011c0cf1c02)))) (q (q (q (w 0xc5437082ef173e 0x1b40eb86ef06a6 0x1a8e16989ba8d27 0x28c27a81ff1951) (w 0x1a4c01e864519a2 0x75c37783530412 0x8dc16180de8d27 0x1c02681ab103e)) (q (w 0x37e0eb86ef06a6 0x37c42082ef0629 0x1a4c03681d70dde 0x38ea349c3530c66) (w 0x134c22281090a1e 0x190401d8bb907be 0x21044f7804d052a 0x186c3d28e2305de))) (q (q (w 0x1a4c1a986f1062a 0x58c66544458416 0x1fd440584030e36 0x189c35183bf0642) (w 0x8dc5f982ad03da 0x1344f784450476 0xbbc4c589a31082 0xc5414a82d905da)) (q (w 0xd4c3498a2f1c46 0x8de378818f0702 0x27bc64c862714cd 0x1bc41a987a517e6) (w 0x100e3498a2f046e 0x288435c857713dd 0xd4c2018257019e 0x63c1858693145e))))))) (q (q (q (q (q (q (w 0x63e11b8e170de2 0x7fc51082eb1781 0xd4c37c86fb17e6 0x82c0ff860c846f) (w 0x63c63a8a168617 0x8dc3498a2f0c4e 0x6a426c890e831f 0x189c213865b0bda)) (q (w 0x63e0c789ee846f 0xd3c2df8e1709b1 0x23aa222c90f0807 0x26ea287c18f1cfa) (w 0x341451a4445888a 0x134c2548a208aef 0x1bc438c84f50a06 0x2f322dfc8eb142e))) (q (q (w 0x28d45f987190a2a 0x16fa2f6c18f11d6 0x143c50b818f0892 0x17b43a0857917e6) (w 0x1bc4222890f07fe 0x1e62222c50f142e 0x143e38987891902 0x21d4423823713dd)) (q (w 0x73c4a8865b0b22 0x28bc3758a35068a 0x268c7598a170dde 0x243c20186c702ae) (w 0x243c26c89bb088a 0x55e22283451376 0x285c11bc6f10529 0x63c47581570032)))) (q (q (q (w 0x10e45104157888a 0xd1459881ff17ea 0x385c0c788eb088a 0x55e0ab81d7145e) (w 0x55c4988ee9078d 0x306a0c7c01d12de 0xf404142958036 0x11160de84ca8807)) (q (w 0x9f42fe82cb00c9 0x19a437685cd00aa 0x3b82032c24d072e 0xbc405e427d8a3a) (w 0xb2e32d8444817b 0x2d2a049c0930b4d 0x18dc343444589fe 0x136601e85f68997))) (q (q (w 0x2322049c0930b51 0x169e56588d3069e 0x37522d4cd551319 0x23a22d4c5a9072a) (w 0x12e447b45bf9cc2 0x17b61aa8b468973 0x23403c8ed31c8d 0xcb42014641807a)) (q (w 0x7b430d86830c06 0xfcc0be81e48807 0xe846bb878307e2 0x12b421046698e72) (w 0x12a438586808d27 0x19fc04c46818a36 0x264181821a8133 0x134430801b1062))))) (q (q (q (q (w 0xc0e17582f705ea 0x8c405b833101fd 0x2de1a6830305a6 0x179a181c5310acd) (w 0x1d4c20e85ad123a 0x1b547298e470bf6 0x1dbc0a886d30d8e 0x7ec02780fb0112)) (q (w 0x8cc092823b0356 0x104405b834d0c66 0x46c2ba43318816 0x15d61a68023016a) (w 0x2164418858d1081 0x10ec26b85750b5b 0x13402780891382 0x86c35485230476))) (q (q (w 0x2fac20880990ea6 0x2d345788af50662 0xd3419d86d50d8e 0x6ea2f3c40b016e) (w 0x2242ba8c2908b2 0x96a0ddc34d0046 0x135c21d8fb708b2 0xd3401183bb0376)) (q (w 0x16b43bc8089123a 0x54407f8dd1009a 0x2fac2088099086e 0x1b1c5a68af115ea) (w 0xcdc05b833b0daa 0x8e1ef840b069a 0x8c0a8c5230435 0xd342058beb0bce)))) (q (q (q (w 0x8ea011c331016e 0x13d401180fb1de2 0xd3420880990df2 0x8c419980fe8047) (w 0xb4c2f68789009e 0x8e0118437069a 0x16340ddc77913d9 0x96c3bc8f9c84b7)) (q (w 0x27ba198c3ff0aee 0x37606e8a211b92 0x2a3a1ddc58d0131 0x69c123893f07ba) (w 0x8341dd883112ba 0x224072833101ba 0x33c363831501a6 0x1e243b786d3066e))) (q (q (w 0x8c4026804f15de 0x2f043e382330c36 0xeee04c80b7069a 0x251c1ee86331435) (w 0x259442c81a7048e 0x22419880dd0776 0x1b1c06780d3062a 0x1e243b783370da6)) (q (w 0x186c026804f15de 0x1f1c1198bc10462 0x2dc04c834d01ca 0x6dc3dc8102816f) (w 0x279206ec7a3069a 0x6de1a6804f0a1e 0xcc637c84f90e29 0x2dc1ddc1fb01b9)))))) (q (q (q (q (q (w 0x18cc4b440238046 0x13c3c48336816f 0x102e011834d0446 0xd3457a87a301fd) (w 0x24fc1ee81ba8823 0x27bc4f481d10a1f 0x15d601180990ee6 0x15d441881c30a1d)) (q (w 0x8c112834d034a 0x2643b989ef13d2 0x96c6f58a8a844b 0xcd421b84150702) (w 0x1b1c36a84111932 0x170c3b989ef044a 0x186c0d4834d13d2 0x37bc4f28023045a))) (q (q (w 0x1042112c0990076 0x8944ae422d819e 0x8c0e381c5044b 0x7540ec8224866b) (w 0x278c11683351062 0xf7c08442258046 0x1be45dc4335831a 0xd3419a80990c36)) (q (w 0x1de450f4335844a 0x28342c68a16886f 0xcd4208877301ae 0x2162112c099044a) (w 0x1f8c19ac831106a 0x1efa287c22d0132 0x1034592457587c6 0x1036011834d0336)))) (q (q (q (w 0x27a44f783dd04b5 0x96e41a895d127e 0x188c2e18deb086d 0x27945108a1b128e) (w 0x10541c0877304b6 0x34c3ce82390666 0x7540ec81d10822 0x2641a687e30a1e)) (q (w 0x290c3d180230352 0x148c290425b881a 0x35c3ce808912ee 0xac20880dd01a6) (w 0x96c52187a30046 0x8b443640dd844a 0x894206825b01ba 0x8961e4821a81bb))) (q (q (w 0x104406b81510775 0x2620a8c0dd096a 0x1e7411c861b18c6 0x141c0a8834d0aea) (w 0x26206ec0dd0436 0x35c0678027066a 0x54601180dd0816 0x278c506828f1421)) (q (w 0x31d40db422d8df2 0x326411686f90662 0x25c36a80fb0d8e 0x5440cf81c7045e) (w 0x37420580d70046 0x5440e38f9f0132 0x962011c0990046 0xcdc36383ed1cd6))))) (q (q (q (q (w 0xb5416480d31c62 0x71c1ba81250532 0x25e1a682f503ee 0x38c40ac86d50169) (w 0xbdc1a682d50452 0x3cc4f14099819e 0x8cc0fd808881bb 0x13c1a6809902b2)) (q (w 0x1b4c08d85de8133 0x2b3404c8c171bf6 0x33c17b804f069a 0x37400e81c08133) (w 0x8c4d4820d0132 0x2bbc4f7806d12ba 0x13404b883105ee 0x9cc5c04099809e))) (q (q (w 0x264416e872b06c2 0x42c0ac808907d6 0xe341de80dd159a 0x74c111893f066e) (w 0x2bbc4f780990352 0x1b417b80cf12ba 0xd34026804f1062 0x26604b80231352)) (q (w 0x1be40678acf0209 0x27a41a6861b0132 0x23f204cc6230c3a 0xb5416180d31c0a) (w 0x25c04c88310356 0x186c311861d13d2 0x13470d4099869a 0x3ee04c8a6881bb)))) (q (q (q (w 0x99208dc6f104c9 0x2a9404441258dde 0xf1468d41198232 0x142c7c941518e56) (w 0xfb436a833a836f 0x2a9408c8089016a 0x349c510411985ee 0x8a431389e48453)) (q (w 0xe3c00e8a1e8453 0x26438b422d9362 0x8a450d843d0d2e 0x3ec0a68a210dee) (w 0x8be758820a8453 0x1c5212dce0111e1 0x99637c84f50132 0x8a406b80fb0c7d))) (q (q (w 0x35c1a6864284e7 0x41a14cc2290a3e 0x31fa083c04f0316 0x2240b082c38076) (w 0x2f040fd81ff020e 0xd3428f82991bfe 0x41e139822901ae 0x37fa14cc7c50451)) (q (w 0x8a406b834d0c86 0x2f0401d81fe8663 0xcd61a682290662 0x2fbc25787670ad1) (w 0x8a40a98107066a 0x7fc16182730532 0x8a41a683311782 0x99613281fe82a7)))))))) (q (q (q (q (q (q (w 0x54c371834d1782 0xbac35c42998452 0x242437c82188587 0x41c17581250d72) (w 0x49611480d711fa 0x13d40928f9311e1 0x29a405d412582a6 0x2f0411c86e10c36)) (q (w 0xd340fd829d0556 0x8a4389804d04e6 0x2ec70281248177 0x2ee11480d7069a) (w 0x15a44278e010f09 0xd3457e80bb08be 0xa642798161020e 0x9cc11480d70e26))) (q (q (w 0x258c079896e8177 0xd341328bf4824b 0x2ee11481530176 0x2fd420f820b0c59) (w 0x2bf405d803b03fe 0xd3411480d70e26 0x8e430d8a668177 0x136c04780ff04ea)) (q (w 0xd34321804d0176 0x54c12d878482a7 0x2a947024153869a 0x5861a68b1f0196) (w 0x642114c0fb0d11 0x9961a681a501f6 0x54c132822910c1 0x148c0814153869a)))) (q (q (q (w 0xd3447887b30453 0x54c0fd80bb09b6 0x218425680d884cb 0x23c412d8e050112) (w 0x7dc13280d9869a 0x8a20a9c15303f6 0x1ecc1a680bb09b6 0xcdc0fd88f101b2)) (q (w 0x3661a6815315e2 0x1bec26d8a490299 0x1bec596415392d2 0x8a64b480bb09fe) (w 0x8e20a9c1530175 0x8e60fd834d05aa 0x2574430858d0165 0x136c11c804d087a))) (q (q (w 0x34c0678ef10176 0x25bc27f86fb01b2 0x192a0a9c0bb02a6 0x54c044804f0452) (w 0x54e06c80d3069a 0xb5404b81ab10c1 0x335c5774229869a 0x8e61a682f5038e)) (q (w 0x34c0a986330451 0x8e206cc0d9019e 0x17640d28861016e 0x54e1a6896f0e1a) (w 0xbdc067825b15dd 0x25bc0a981f710c2 0xd3412d4153869a 0x3cc1e381c08473))))) (q (q (q (q (w 0x155c09041c192c6 0x134c08c818102f6 0x1bb42568acd0206 0x218417b81c107be) (w 0xd3410680b7012e 0x54c11c85d901b2 0x34c05b82288233 0x4662ec8119019e)) (q (w 0xf7c0a9c2bb0249 0x34c0bd810302c2 0xd3405b8a7d0452 0x13400285d901b2) (w 0xb5411840b78232 0x4240c5808903f6 0xd3406c83df1bce 0x2abc1ec84968233))) (q (q (w 0x196c3a48875108e 0x25544b680090e4e 0x15141e684bd0aae 0x134449980cb1c7a) (w 0x1ebc0e8821f1ad6 0x136c00381190352 0x33c05b89690176 0x2240fd8181020a)) (q (w 0xf7c6f381090316 0x2572003c34d01b2 0xbd4577808f051e 0x33c0c5800710c2) (w 0x136c1a681050212 0xf7c05b89690176 0x6946d3400781b2 0x7ec1a6870d1c42)))) (q (q (q (w 0x2dc14789688197 0x2ec26d808f12ba 0x23e003804d0196 0x224069817b0205) (w 0xd34003804f011e 0xaea003c0d907be 0x1c243896f01b2 0x1ee2003c0b701ca)) (q (w 0x1e14370833700e2 0x2ec26d834d15de 0x642038c1ff0322 0x23e19b833b01de) (w 0x2de37886ef090d 0x2761a382eb0139 0x125a065c05d1705 0x146c1e940d980de))) (q (q (w 0x24fc2808b6c81df 0xbac1a38257128e 0x58631e89468233 0x5ba0bdc6e70f1d) (w 0x151c14b80930282 0x174a049c5810e52 0xa3c30d862300e6 0x2544577804f18ea)) (q (w 0x30c05d86fb05d6 0x3cc1c0875e8283 0x50400c84b5090e 0x24fc06182eb1272) (w 0x5045fd89108283 0x24420a0c93f1266 0x17447741198232 0x1e6c18a416f92a2)))))) (q (q (q (q (q (w 0x12b437882eb068a 0xd1c12b81608317 0x5864a2893305d6 0xc540b080730231) (w 0x24cc17583470de2 0x1ce49f8141128a 0x5044a2816f1265 0x1cc46585171732)) (q (w 0x6c2594073927e 0x24fa08cc073127e 0x46446580bb14c6 0x46603989110036) (w 0x4620a0c44911dd 0x24fc039801b0442 0xf0208cc77300e7 0x398446541618a2a))) (q (q (w 0x5be03980230436 0x1c5c488862b127d 0x4644a8816f0036 0x24cc75988ee82df) (w 0x5be039894502de 0x5ea0e0c21b00e5 0x31dc48841fb842a 0x1bdc73088cb0046)) (q (w 0x1ce49f816f00e6 0x704039811912a1 0xc9208cccab00e7 0x142c08c416f85ce) (w 0x87e28882ba8383 0x13aa110c5110281 0x20e4114c6bf0d3e 0x1bb401e8b9f1536)))) (q (q (q (w 0x188c488894b065a 0x13d430d862b0c4e 0x24e211cc501128e 0x87c741425b8436) (w 0x87e110823900e6 0x1cc49a86fd10be 0x884376812c8443 0x254441a85d08443)) (q (w 0x10f44a3821f1732 0x24d437e885f0442 0xf1a110c21f00e6 0x1b3c6bf4239888a) (w 0x9ce093831684cb 0x9d62e782f90dc9 0x24fa0adc15b0a79 0x24d437e8719043e))) (q (q (w 0xfa43b5407380e6 0xa5e27a8b4a843f 0x2c4a14cc019090d 0x11bc2cc42ab8c4e) (w 0x1d1c0a280ad0a56 0x1c9c1c383610e8a 0xc8c4068a6b044e 0xefc171880b0fea)) (q (w 0x144449f40ad8dfa 0x50411041198232 0x24fa0a0c119127e 0x5060a089450382) (w 0x50406180731289 0x146c269407387fe 0xcb462340c38952 0x1cc12d41418952))))) (q (q (q (q (w 0x12b425480e280e7 0x1ce08c807281c7 0x26d208cc72b04f1 0x27043c08635063e) (w 0x1b7437182f101d6 0x3a144b985dd0ae2 0x189c5f841458dd2 0x22b40eb89b50383)) (q (w 0x234c4b98513028a 0x5163748f5f1d0a 0x14fc23c8a5d04cd 0x1ccc69282150e62) (w 0xbc37485710db6 0x11dc2f9843a8443 0x3ae017822101d6 0xb468880fd0275))) (q (q (w 0x99417782f10f02 0x514075830f115a 0x3ae1e386e90ae2 0x200c26b86db1a45) (w 0x14e4374857101d6 0x5160fe823081d7 0x14e2075c77901d5 0x3ae07583af076a)) (q (w 0x254c110c44512c9 0x3ac3bc89ae84b7 0x99e22289b081d7 0x3ae07587791351) (w 0x412173c01b1655 0x31da17ac1031c96 0x5dc0c243258036 0x2624225891482ef)))) (q (q (q (w 0x23b46508924830b 0xcc649789271192 0x59e0b3816d0ad9 0x233c0c2835312a5) (w 0x23246f7892482db 0x146c54f4185924e 0xcde32d8590866b 0x17e412a82a10105)) (q (w 0x99e133897284ab 0x2232150c3f106ed 0x57c08143758ed2 0xe5c03943af82f2) (w 0xb361668072872f 0x33821ddc0c705e9 0x7fc30a43c1891e 0x1e0c3b543cd898e))) (q (q (w 0x145c4ae43d38e72 0xfa628a821a87bb 0x102e17183d116ed 0xabc2ce854f0065) (w 0xabe37e8f688067 0x10364b4862712b9 0x1bf438b81530dda 0x54e4ab82af0722)) (w 0x157cb410575 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576175532481312576006844515188742),(1,7121222423156741546037),(3,6752319071829623316532),(4,128657491853445),(5,66800162143235817224806557),(6,15638241382),(7,810742502202318995),(8,128657491853459),(9,128657491853475),(10,8191345279406278180960),(12,5704785945),(13,974901),(14,2072629),(16,1387146622408237061),(17,106115154387097),(24,26900997842411247316148249),(25,517282369375199249126591926659286647021574),(28,6789226074625289551974),(29,1630311),(30,15369789542),(31,1139540463868788838),(32,8117553784117240676509),(33,6912933961),(34,64382236712518967157301395),(35,309515839865008225913460400134),(37,138546786934809),(40,70124486700667224745771140),(41,92368641532036),(42,71032841357924768882655372),(44,9408965507256858460330),(46,1148535015250239645),(50,581901037326483939667140182172),(52,93998594453823910320685101),(53,579417600612967842296559280261),(54,1031423831812808851),(55,17114718310),(56,9408663729242681507942),(57,1409068),(58,574462515688375871042698674200),(59,163421989087109479419942584324),(60,9076870068534930620518),(63,92365487022120),(64,9076843043636752203878),(65,9076870068534930358374),(67,1139536614974202025),(68,11678236816),(70,1071984267951915110),(71,470472832268456844783858786454),(73,4259921471595861698996825273899758552220893190),(74,7708108024709140642088573473316870),(75,8560320675132556468377),(76,824251650809864295),(77,8781713156155114659981),(78,9076770962402073321622),(79,7932955736241769619603),(80,6912811061),(81,567041827809198087583638265958),(82,74355690229874573739974759),(86,11843372681563199725623),(89,1044943977483362406),(91,1103481423031443480),(92,1031427680909017221),(93,100616656592982),(94,75566940623001156840759443),(95,65289890294415920385376392),(96,1098984424098570403),(97,1098999269787607136),(98,207993875130454222513822023684),(100,138546787459173),(101,140202028228789),(108,9408947487359381061734),(110,70124486732196270763614341),(111,70126146961678702662951015),(112,126035128849273409461657641),(113,959382731321753751),(115,125909316288644),(116,7933059319033199214745),(117,1139505274261504064),(118,77078319114303449845997593),(119,990910129817165920),(120,1135012671697289277),(121,954832945695694908),(123,53199119357137852752724021),(125,100616656592999),(131,824251650809790550),(140,1022612829947937540303772672055),(141,959367338091946117),(142,986391685037916307),(143,75565907353110007013286051),(146,9371900851525863833652),(147,1031440325292630162),(148,100067035111527),(149,1148542162075721830),(150,1098999269787607193),(158,792376530320781445275872280607),(160,68625776815249267578101099259446616117),(161,14228693133),(162,55617081744409742328004710),(163,97318390276254),(164,945881095376874730880709836831),(166,1148535565005955174),(168,11585127271180362227738),(169,74053790811836997513412653),(170,6913040472),(171,139650124816510),(173,139652943274081),(174,7047484990858535887001),(176,140200685281305),(178,819752450236145829),(179,14462684238689358585862),(180,729663412841750553),(182,55012360350438585375457304),(183,11437512780695071793171),(184,138546787565669),(186,8117436689976502100125),(187,95668317429856),(189,76473782570673566584815718),(192,88521223381088),(193,75869098151295486478295164),(194,59848580335907143879557144),(195,106113677893728),(197,959382731389051049),(198,106113677860960),(199,17047724158),(200,16577388646),(202,6778789961),(203,8782585447488825119798252865511430),(204,100616521949272),(206,604185772123488610947104571494),(208,4612235513111291207721),(209,73753109117679898526916813),(210,9076626847212990832787),(213,70126146975193350909665413),(214,604181238061297189784693088413),(215,7121267469051036377190),(216,58493130969887786238063657035741003806),(219,5704851509),(220,1053962173263577112),(221,12953026632),(224,55531243380791),(242,56523702313132271911280787),(244,1026919682362613907),(245,55617339989819574940057736),(247,563006585048571949),(249,15301787689),(250,9076766462650938220691),(252,92919941062758),(253,9335160512713541959782),(254,96218610196582),(255,100616656707686),(256,96218475946086),(257,100616522457190),(258,100617059360870),(259,819750800968704162),(260,128108473950310),(261,15637749862),(263,130870831952070099880812585),(266,16980599013),(267,65289853518022464668844201),(268,64877964828745),(269,1581152),(270,1135009365041324077),(271,77078245480484180512456806),(272,963869282813796404),(274,12952707125),(275,3383611),(276,74357940962368683479687270),(277,8707894644215175782502),(278,963875879145414709),(279,1908905),(283,959367338091946148),(284,16979255351),(286,1720444882952609847),(287,1711436585126076507),(288,959372835784401069),(290,9297974263098257735804),(295,117659019182120),(297,1139539363417530501),(298,609136625364710829159387250790),(299,7933059319583089246361),(301,963870387895803956),(303,9003069581441411424420),(304,74356944617484283339317401),(305,140203101831270),(306,120960776315059),(307,963875885588160576),(308,1135028615890567264),(309,8523423785),(310,9334782164709875376193),(311,16980091061),(312,9371999953267587006560),(313,73752924555641026248065170),(314,75566940623002805772705955),(315,100065961246871),(316,8377244302933504330179503731466295),(318,8449577176790941769861),(320,105557411668009),(326,139094730997785),(327,64877964746825),(328,64878098972713),(329,945881095376874730880709836847),(330,1396146124611698710),(331,1777719),(332,1026937271796539457),(333,69218825461722867425288276),(336,77078245219249010892988586),(338,1148545463496261734),(340,9076897086833690034331),(341,6778593335),(343,17113727061),(344,8043699253277296402579),(346,105560163524672),(347,869298094323605637),(348,8080633274372057178252),(349,2089056),(350,7121285486199130292377),(351,6936818032266821443724),(352,17113489493),(353,824258248953741414),(357,4612154448317998604333),(358,12953460780),(359,6778429481),(360,9076897086833958805682),(362,11879653534),(363,959370087072440498),(367,207993875831552096154192756740),(368,9335178527111715979421),(370,125358553686100),(371,6510272565),(372,94905362591999278646140963),(378,7969822194543208087684),(385,1004424227301081185),(386,1135012671696379957),(388,124524045456307010006327346),(389,1108014713231712358),(390,864783495351541824),(391,103366442524836),(396,69217792367483099658092646),(399,55531847360567),(402,46734143561769),(403,4686036000205548462125),(405,5608382211641445982232),(406,16577650790),(407,17114783846),(408,6198664502404840751128),(410,9076798001594171441248),(411,1711436584656003117),(412,63475626863283187360505185475377447030),(415,968376734759198867),(416,15235047526),(429,64382236699012566656319528),(433,959366236768223379),(434,64877696196649),(440,102815948365981),(442,539798683283554770167966974092),(445,855787295844155546),(447,1044961022464073892),(449,9335178535359664062652),(450,567040617924075700431878520872),(459,106115557187628),(461,604172774547402602715880464536),(463,53331213328425),(465,70730204146705235658997925),(467,55531847360565),(469,6510157877),(471,8228220740509193461913),(473,1139511323186798761),(476,16980123744),(477,7969822194543207940119),(480,70730314890220071692271668),(481,41542533232721410962531291272490033276),(483,2072672),(484,6510256181),(486,609140252252841136337093591142),(487,1387177408666705956),(489,9408947493956987871376),(490,40545835404292919689158149523532169276),(492,131407411535974),(493,16040943718),(494,98962019614745),(495,119311307055200),(498,8154289630882256978016),(499,14967054432),(500,12952739865),(509,9371810785588483047585),(513,1031442519617773607),(517,11585127268431583174698),(518,125356406022196),(523,1603406818917769252),(526,108312768168068),(527,109412279795844),(528,116009349562500),(529,124805442584708),(532,12215287896),(533,11953868503918762827780),(534,6510010393),(540,712729),(541,125358017388676),(542,1753287),(543,140203772993638),(544,4686035998007800537148),(545,139103053258848),(546,6510272567),(547,6509994009),(548,121510330343520),(550,9335106463470297022591),(551,262470492258837264976979705860),(552,33551713334925124348428332),(553,100067035119783),(554,112710814679172),(557,1098978926540390553),(558,139103053652064),(559,120407396073604),(560,129203489095812),(562,1130529414847176891),(563,1098981675319533731),(565,9002857885317668905129),(566,9335178530960543424669),(568,14967054535),(570,11275255911),(574,995364242830393397),(575,16040452198),(577,8523677784),(578,1071982617677865062),(579,1026937271796375576),(580,65289853387414776134705289),(581,954868682038452288),(582,8117414164280642871429),(583,121509793472608),(585,34896853230242714295130581202346624021084325978118),(586,14027432032),(589,14026940512),(590,114912656744545),(591,8117549279966917795987),(592,139100503318681),(593,896317493198766227),(594,1270061829732941851),(595,14499546213186808733714),(603,544750443698973227946163257468),(604,105559626350633),(605,8670816494189718904986),(606,121510330736736),(607,14967087200),(609,4686036000204541804589),(610,37783433354935644885319712),(612,1720444884026351671),(613,1648378493828644910),(615,954816452954071081),(616,120960776315076),(620,9003074085041038721126),(623,140202699579488),(624,131404995551334),(625,314474552637028746872188534829),(629,9003074083387744739430),(632,75566940623001156505100451),(635,117661972217953),(637,8523538457),(638,4685765761137155350569),(642,8449532113851935424645),(644,1071965574308085862),(646,14227808281),(653,119311441764448),(657,119311374647393),(658,119311374155873),(662,234991013240874057862871503236141138340979123733987358),(663,135802304004277),(665,9076793500193768792262),(666,14832771168),(668,139101107290176),(669,9408839397670125191322),(676,9039949540095163703398),(677,8228234248557685874828),(680,9408807857626910466201),(681,2535571102215730766344075073740806),(683,121510733455456),(684,121510732996704),(688,122610245099616),(689,1144036915530088545),(690,1144036915261194337),(691,1004422578033639521),(692,1144036915529629793),(693,9298154428528259072097),(694,1765436344710070278),(697,99517815881782),(700,139654889734241),(701,1098996520874180761),(702,999919528095211677),(705,11275149415),(706,12214337590),(708,64080079026581600010444884),(709,9076770979995400216723),(710,69825901289545),(711,7010591510958192271462),(712,1711436585125765165),(714,134701919838310),(715,1769972933713297474),(717,435579043897361967101744708191226041860102),(719,14811038588914364519153670),(722,824258249222332518),(723,833265441161150488),(724,103915996053562),(725,609132695986992818824632541237),(727,852021),(728,2576175535201395697160257873846278),(729,8449563652246419710036),(730,1908863),(731,6752323573779983917158),(732,75566866754951270469378150),(733,14832853088),(734,1071984266945257574),(735,1134990677504917601),(736,7919542297),(738,1099003115997667492),(739,139643949752345),(740,14647192232167689969698),(741,139646432780313),(746,14832803936),(747,9003074083387744747622),(749,285857938298936282707347226200775570227977466122092574),(751,8560320698775345209508),(753,7919673385),(754,17045987353),(756,17046683689),(757,309517654545023244365528997924),(758,7121298999746523037849),(759,139103590449254),(764,131403183644834),(767,1099008066819752038),(768,6789122479188201316485),(770,1098999269653364825),(771,8449505101601697841284),(772,130307497607301),(773,7821991513130707460149),(774,1108014716520022118),(775,1031427680372072550),(776,125906229502054),(777,129205167038566),(779,1396149973036736550),(780,8449433037409784873062),(783,139102449467476),(784,116556756058153),(791,9003042540048679772262),(792,9003074085041038983270),(796,11363757354887533731885),(797,69218825407645030770286653),(800,4827797863493787298636242756108390),(802,69218825421186621683056742),(803,262472003748216236331858755650),(804,8449437548707738624102),(806,1099004214770999398),(807,38386678585976561416445977),(811,116558434058337),(815,1720444885033271358),(819,70124486763724767159984230),(820,9408681745840482754707),(821,9076870066881837711462),(823,77075810226508333615022182),(828,999917878961954963),(829,4685765761137155276832),(830,8744788135111843749940),(832,1148536116775272544),(834,851279846650101800),(835,1648378493627318318),(836,828762947690086502),(837,609136625364764877852272533606),(840,609131183944067401819221704768),(841,117112149655684),(843,1031433178601300070),(844,7010591510958326489190),(846,7010587006259187490918),(859,9002970463761131929724),(862,68613218786218541195608166),(863,9076870068531105128550),(864,73753182891128349166551142),(865,51346137391075504198572469295090425909),(866,115763650198590891613986876),(889,1108014716520284262),(900,71334482607099954548801669),(903,819752450236145826),(904,6420241650806150021252),(913,106115691405456),(945,604179726793211598816805068946),(948,11879686302),(951,74355948493304303560368272),(960,9003002016997143888004),(961,140200551866512),(964,106115691372688),(965,999917878962176150),(966,7121285481251126616208),(970,1058471818124632210),(971,108314177724548),(973,950359038520238226),(974,106114751733918),(975,69218936232257103206842521),(976,65289927187899670831825049),(977,106114550341785),(978,959382731456159913),(981,14056968488198980911154),(983,108312969625746),(985,95668317429913),(986,75566866754954021261688934),(987,1098999270056067285),(990,102763085447249917576388681),(992,3219739),(998,105561035907136),(1006,1777717),(1007,9335178530960543539357),(1011,9224471030624857383014),(1014,6789181034780523896965),(1018,3383607),(1020,3449143),(1021,3547447),(1022,959370087072440467),(1026,17114832992),(1032,3547457),(1033,3285359),(1034,3252549),(1035,8523620437),(1038,63473212966842433501781209536843579458),(1039,9003042532902390931589),(1040,1139544861512597606),(1042,1711436585125765173),(1043,8670825501388973645981),(1044,6980116567),(1045,529902416081260367648156778536),(1048,89070240825416),(1050,6912925769),(1053,756693807639068712),(1055,3514721),(1057,1026909785281298532),(1059,3449189),(1060,14056905430107817787460),(1068,963859390498111574),(1072,810737003167514676),(1073,864780198695960640),(1075,729666712316706840),(1076,1134996176338190460),(1077,1044961022799421613),(1078,954852191243370580),(1081,4899282969),(1086,3383679),(1106,1396149973036736534),(1109,120960574849203),(1134,1031427680909017261),(1148,100065759526936),(1152,128657491853468),(1169,8117414164280441520261),(1182,8707894651364685938852),(1185,8523653161),(1200,14020097521898660306997),(1248,1099008615502201037),(1260,10201342041),(1277,11806208974139200823344),(1307,14362091609),(1309,117657945514073),(1315,3416373),(1317,3449141),(1322,1387141674270367764),(1327,531480287877177385),(1329,7919558729),(1330,75566940623001157109244051),(1332,852071),(1333,3416445),(1334,38388006945207401595723824),(1336,1715907196317302816),(1340,11363649245956488470569),(1344,1396185707433091094),(1347,11363757354887399489581),(1348,11363464594523139973161),(1351,128099816112168),(1354,15237560108916392214578),(1357,1098999269854716051),(1360,3547445),(1361,14362542169),(1363,38388006913682203868504096),(1365,1135009372758876221),(1370,1098981675520925843),(1380,134702322122836),(1381,833265447134036008),(1382,959364587500781715),(1383,1777782),(1385,7919558741),(1388,9003056068992054100132),(1389,11400380600668360351776),(1390,97318120980524),(1391,8707908163813708046500),(1392,9408839395470833500310),(1393,1031427681110368419),(1396,7969822190145161535621),(1398,74355727132375418508853392),(1399,9408663734191557648528),(1404,465518653890705178656339263620),(1407,9334975842585475784837),(1410,14020097521898190503981),(1413,8560118012050081652872),(1417,852023),(1421,1135006073687121981),(1428,720983),(1430,64878099079256),(1431,124809335472341),(1432,843877),(1437,138001259675772),(1440,7919640661),(1445,720951),(1449,139646433173529),(1452,1062977070777671843),(1454,9224218816401340883101),(1457,100065759404086),(1458,3449173),(1459,959372836119961781),(1461,139102448779348),(1462,5906178089),(1464,8191345281055680061597),(1466,1053962173800874181),(1469,38388006873147058308923428),(1470,1711437685778645052),(1473,156),(1475,11363757329598632009764),(1478,11806353092076122857503),(1479,9003074085041038762147),(1480,11806488200064943972400),(1484,1040472),(1486,843864),(1487,8560320698775009304709),(1490,73752924596188818204934349),(1491,128657693253756),(1495,11363577188362316185625),(1499,1396180759362289671),(1500,64878166155337),(1504,7932928714643804045465),(1505,6980116553),(1509,119859250946199),(1515,712789),(1518,105560029175872),(1519,6980018249),(1525,7932955736791659724953),(1530,968375087236694163),(1535,968371786755547283),(1536,139653278343241),(1537,1777768),(1541,7969952814327645249700),(1543,1711436585125814331),(1546,968371786755522707),(1554,869298094323605668),(1562,8117414164280441512081),(1564,1031445275444158597),(1565,105559089651776),(1566,1135035763789889620),(1567,2398355981899552628777),(1569,76473265998789109007851653),(1573,105561035808832),(1574,6912663593),(1578,105565330800704),(1582,4612100397975174750249),(1586,6980116565),(1588,100066833137704),(1591,58337681405925716353351833),(1592,11363464595622852927529),(1593,1026913077574344741),(1595,64876890890281),(1598,12952739925),(1601,6789226065828122878088),(1602,5704851511),(1604,73753035317191151377784965),(1606,9076798002144061104275),(1607,15301861417),(1608,6288081818312266927601166880006194),(1609,6510256183),(1610,64877964754985),(1612,9003038047446853370021),(1613,14362787959),(1616,1139528917520195737),(1617,116558433886297),(1618,125358687682657),(1624,1711437685778513980),(1627,105558821044279),(1628,138003475005653),(1631,139646433411169),(1639,11437553318590417379366),(1640,73753035317191154599231620),(1642,2251600032976984778332598683672619),(1644,1139539913710731452),(1645,968380035307593881),(1646,15302434957),(1648,1053962173263806516),(1649,12544200349672429494291),(1655,14093884482798926438459),(1657,7121289990348714803263),(1659,115457101795695840444555323),(1660,846777897163530373),(1664,4259615216634865379300079022350520556188090398),(1665,8523522073),(1667,1139531114798645405),(1672,73751559392992931148497048),(1673,6778716201),(1676,139098422493208),(1679,6678482553739794333720),(1680,100067638698036),(1683,1040488),(1684,11806353092076257116185),(1685,116555279663145),(1686,1135035763589218428),(1694,106115557138476),(1695,125352782102624),(1701,83568857096216),(1705,74357608907455764484284594),(1708,53332018798633),(1710,12953559221),(1711,1777791),(1715,6789163015433339715729),(1717,124809067012292),(1722,14093884494344469831742),(1725,1139536614974103716),(1726,1031430430157873321),(1729,8449455557607280443525),(1731,6863004039872313966650),(1740,11806479192865823391789),(1741,38388006945207401595723808),(1742,125350835822633),(1743,465521676315952699018382164108),(1748,1004420376862843026),(1751,1711436584387829820),(1753,7969862735736215904406),(1762,1711436585058664493),(1763,1387141674270367780),(1764,64878166073417),(1765,6980034633),(1766,7919689769),(1767,843817),(1768,869287647083937937),(1774,9335178535358053187741),(1776,8707894651364685750405),(1780,9002979499002228670617),(1782,7919640601),(1783,968391031162069145),(1785,5071211541165355067697820354396340),(1787,8707908163813036957892),(1788,9002880406064584663187),(1790,138002401026172),(1791,7969961814379738636420),(1792,6789163013784072274065),(1796,815246651652546713),(1797,7084364974254185283648),(1798,4612140932570844381229),(1799,8560320691625230835845),(1801,14020097521898190544941),(1808,9408668240540568248489),(1809,1098979476296204435),(1811,9003038047446853369988),(1812,73753109099658352319414429),(1815,6936696433977169420421),(1818,794711),(1821,999917878962077875),(1827,1112518865903722660),(1835,990910679573217461),(1836,7822234731705210650708),(1839,130307497607292),(1840,8523620377),(1841,8117436690524915507333),(1843,56826413392396192471875724),(1845,1099007517265797284),(1847,100062068416566),(1848,100064081748022),(1849,106115086934070),(1850,12953501750),(1852,9003042535651170205859),(1855,7919640649),(1861,1031445275242553477),(1865,1098981675722277045),(1866,1396185707433091110),(1868,1711436585864364092),(1871,1026937274548166740),(1872,8154415749262129758261),(1873,1135012669683114037),(1878,38388006945207401260097577),(1881,959372835784401053),(1882,9076798001594171441305),(1883,972894631258988677),(1884,1908791),(1885,106115020202153),(1887,1135012670756855861),(1888,7084364968756828586048),(1889,1098981675453816985),(1895,8560320691627646886052),(1897,819750800968704165),(1899,619034704184649047666267979927),(1900,609122116668419432823647404168),(1904,1031443076219551877),(1907,6510157865),(1911,9408965512754416566462),(1913,6980116505),(1917,125350835462169),(1918,15301541929),(1921,7969961814929763090585),(1924,128657491853384),(1926,1053968221517553861),(1928,15301681193),(1931,1053962173935091798),(1932,116554742792233),(1933,116559507677268),(1935,1031423831544315944),(1939,138546787426329),(1940,7010609527554449784979),(1944,11806479192865823367209),(1948,118761551593565),(1950,116554742833236),(1951,14228045921),(1953,9002857884217955950725),(1955,92367500353576),(1956,8523620425),(1957,15238145581817094758450),(1959,52894600262762031548563522),(1962,8449428533810962776118),(1964,6715430087282637553718),(1966,9113754549483296104617),(1967,73751559392992931215515712),(1968,73752297262755879597580372),(1970,116556152184916),(1971,100063477768246),(1972,98963966140468),(1977,8412530542063110619180),(1981,9297974257601974780028),(1982,64877964730441),(1988,62870636594534725597626501),(1992,9002826357370692771973),(1993,720949),(1999,15301681255),(2000,15301861479),(2003,83571406872600),(2004,604183655912936430036950655113),(2005,8154420250116200046739),(2006,75869098223371226418159803),(2008,100062605385782),(2013,1026941675816788109),(2014,9003038047446852853892),(2020,74357940935341590908985522),(2023,896319142197739652),(2026,103916398608428),(2030,7919673417),(2040,756688308201627672),(2043,100064081780790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481207 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a4770822910c1 0x18ac4b489631226 0x257431186270a16 0x1c5c30d8965191a) (w 0x1c641ee88cd09ea 0xcb4311895c8453 0x8a64b287170452 0x258c0928b4109bd)) (q (w 0x1046362865e824b 0x144426f896f0796 0x15fc09284a912ba 0xe4437e87190452) (w 0x4964b2815312ae 0x1bf40928a6312b9 0x54e06b8600824b 0x6440ff86490671))) (q (q (w 0x192434c4229890a 0x34b422189008673 0x10dc22e8268886f 0x74e0e9807284d3) (w 0x10de4f1854d13d9 0x98e315826313d1 0x2574225c86b00e5 0x20441078d9908bb)) (q (w 0x186c201875b110a 0xf439083cb0426 0x64472421383e2 0x24008841e88ef) (w 0x72c03944798026 0xcb421e808c8397 0x136224bc60d07b6 0x2d646fc86310f5e)))) (q (q (q (w 0xe2c27144af8dde 0x98c2f244b387a2 0x131e0f681f10c52 0x107a257c69f095d) (w 0x23f44f183711bc2 0x2e1c271c0730006 0x16842378d008a1f 0x37145bd8b7d0a52)) (q (w 0x21d427187210726 0xf437e850f1496 0x12ba271c69f137a 0x138c4ae8395872a) (w 0x15fc38c84f5191a 0x1d644c883d7063a 0x84443e82790eb6 0x98c4f787210dfa))) (q (q (w 0x1e8c04084030c52 0xf4196808308fe 0x7c40f688d90c36 0xeea13cc62b098e) (w 0x1fec26c8a8103c2 0x13242c888850ca6 0x21ac03983951322 0xc7601e83510dde)) (q (w 0x23f4287804513c5 0x1cc1c086710006 0xf3c5c383011322 0x13d418e895d05b6) (w 0x9e43f4886f0e32 0x26a446c847f0f46 0xcb420180810106 0x1bf4108861b041a))))) (q (q (q (q (w 0x18a413189ef098e 0x7c431581ed007a 0x9e631589e48423 0x846315821113c9) (w 0x1bf4108821313c9 0x18ac314826313de 0x181a108c1ed03e2 0xbc00e895d017a)) (q (w 0x1b9c10a88210bde 0xf4196808113da 0x3c4410889e50103 0x18ac30d81f103da) (w 0x84e2ac82688423 0x844315823913d9 0x83c798845c8473 0xf2c3ad88851022))) (q (q (w 0x26a2131c7210dfa 0x1a0c13182698436 0x10f44f7808d088a 0x8e410884db0c56) (w 0xf40f6861b054a 0x13e45a541f183e2 0x7c60f88f108423 0x129a11cc21b1369)) (q (w 0x1f0454a84a5015e 0x1a1c42a88530b92 0x35d43ad82930486 0xba41af83610292) (w 0x21bc311822710fa 0x1bdc3938cb10e2a 0x14441e882e30716 0x18cc7ae40af888a)))) (q (q (q (w 0xa9600389528487 0x25a4489803d0255 0x254c4ae86270c56 0x25bc38c86f90dfa) (w 0x1ca174c71d1732 0x188c46c431d8ce2 0xe5619586f70e2e 0x6e60dc855d118d)) (q (w 0x11321cac3951731 0x23221ddc6630ce6 0x189c31588e5090a 0x23ac37c806f11b2) (w 0x1bc43da43d78dee 0x7760ee80728807 0x6c466805d118d 0x1c72252c6f711d6))) (q (q (w 0x23ac15d8ca307ae 0x2521ebc4a50dee 0x200411387f910de 0xa242cf40958dfa) (w 0x24404a835f027a 0x1c9c056840713f6 0x25617183bf070e 0x1b92056c3951a31)) (q (w 0x234a09ec69305ee 0x234a056c0ad0ef2 0x21f42494289872a 0x2d021afc7f5044e) (w 0x7b404643878e06 0x124e1778e78811b 0x286c5168ca11211 0x49c26a44a59422)))))) (q (q (q (q (q (w 0x129e37683511816 0x14c0148d6b1bc1 0x6b622481ac895f 0x2b8c25384350839) (w 0x129e1a885b31bf2 0x1ca263c3dd1199 0x2ec48c41ad835a 0x336c48b44e392e6)) (q (w 0x1352287c0bb124e 0x9ec0394513883a 0x926124807284f7 0xd5404281790f41) (w 0x22943ce8cf282f3 0x2b8206ac0c701aa 0x1b8435e451f8a36 0xec61d880728a43))) (q (q (w 0x1ca1d0c3a100e5 0x73c03943ad875a 0xb261648072839f 0x1ca163c2c700e5) (w 0x76c03941df83be 0x7260e4807283b7 0x1ca0e1c1c300e5 0x19d403941d183a2)) (q (w 0x14f633b80728a57 0x1ca29fc66500e5 0x18c0394285850a 0x9fe13f807280c7) (w 0x1c42141c28300e5 0x97412c454784ba 0x19e12e806684b3 0x79a0f1c25d03c5)))) (q (q (q (w 0xb1403941e784ba 0xede1db8072858b 0x1ca125c24b00e5 0x934039405f80be) (w 0x91e1238072849b 0x1ca02dc05b00e5 0x2c2c039454f95f2 0x15de61a80728aeb)) (q (w 0x17e22c8c76900e5 0x3dc039459984ba 0xaf615e807281ef 0x1ca2cecc6f00e5) (w 0x367c039459f8f2a 0x47612e811c8b43 0x1ca2d6c7ed00e5 0x3aec03945b391ba))) (q (q (w 0xdc61b880728b87 0x1ca2e4c64d00e5 0x97475f45d19d9e 0xac615880728ba7) (w 0x1ca0f2c1e500e5 0x97458d45dd9246 0xece1d980728bcf 0x1ca2fccd8300e5)) (q (w 0x12ec03946019c12 0x12de25b80728977 0x1ca12fc25f00e5 0x3eac039446b88d6) (w 0x185673380728c0f 0x1ca1e1c3c300e5 0x119c039439b8736 0x3c612e80f088cf))))) (q (q (q (q (w 0x1ca0f5c1eb00e5 0x1234039460f8c1e 0x18463088072891b 0x1ca001c00300e5) (w 0x209c03946138c26 0x18be31780728c5b 0x3a115c22b00e5 0x9741d1400f84ba)) (q (w 0x11602280728747 0x1ca0a3c14700e5 0x47c039446d88da 0x18d667c8072823f) (w 0x1ca31ecf4300e5 0x5d403942418482 0x15602a807282eb 0x1ca076c25d01d9))) (q (q (w 0x127c03945a58b4a 0x18fe6f08072893f 0x1ca032c06500e5 0x97407546438cd2) (w 0x192633e807281d7 0x1ca12ac25d04a9 0xdd403940dd81ba 0x90e121807284bb)) (q (w 0x127a039c4af00e5 0x11dc4da43758082 0xa8c14e827a88ef 0xa8e0ed8692853b) (w 0x1e02257c6931c4d 0x219a0edc2f103b6 0x44004864b82d2 0x119c15183168c9b)))) (q (q (q (w 0x11de23b8a108547 0x25cc4bf8019119d 0x19a630e85a48ccb 0x1932338c6331cd5) (w 0x1c84510464d8026 0x8c4474673943e 0x19d6443889b1142 0x278a33bc41d0bf5)) (q (w 0x285233ec8d90032 0x117a33fc8e90032 0x190c1d083710bba 0x12642b545dd822e) (w 0x1a1e18e8df68933 0x43608687c10ad9 0x3e4a046c6830119 0xeb409d456d96a6))) (q (q (w 0x7f43354187830e 0x172c49846a388fe 0x15b62b6896f02ae 0x55c2e5c5e91261) (w 0x127624e86b082af 0x6be15e82f3035d 0x320a070c39101c1 0x1342a742bd868e)) (q (w 0x6243d18249028a 0x6261aa82c50b3a 0x4220bdc4b102f5 0xc742ff454f809a) (w 0x197c29484508b3b 0x11465be87210eb6 0x20cc2aa83911b89 0x11a4215844f102a))))))) (q (q (q (q (q (q (w 0x113e28d86788857 0xf3c41285e11a4d 0xd545658912879f 0x15b4475446987fe) (w 0x14c03d80e28aab 0x38e377849280a7 0x124e0ab81b712dd 0x15b602f82bf0bf1)) (q (w 0x27ba33cc3ad1705 0x25bc083801b14c6 0x17a4498898b02ae 0x1a9e0c08b82820f) (w 0x1552357c5d509a5 0xb9c05d4107820e 0x1ae46f688ea8d73 0x17a4498898b0036))) (q (q (w 0x41e083815712de 0x55c4b7801b197d 0x6c7ee89ee8bd3 0x151a35cc15712de) (w 0x19841ed8651191a 0x9c425f84650bbe 0x30c26a86a30aae 0x268c5cf84a9065a)) (q (w 0x11c01e85c91442 0x1bb44f786230a02 0x28bc31989db1186 0x1c6427a87170d72) (w 0x55c4b7801b020e 0x86c4dd818f146a 0x124c4f740478bd2 0x15542e58047142e)))) (q (q (q (w 0x5dc017829c808f 0x1a4c02f848d09a2 0xdc41d081ad09a6 0x29e44bc41078892) (w 0x13420f4157923e 0xc140838ea2831f 0x138c14789a8820f 0x2c1443d8aa10c72)) (q (w 0xb3c11289b90ba6 0x11c25a82990036 0x247a0d6c01d0bb2 0xaec02342258c4e) (w 0xa3e112871684e3 0xa763778f1f0629 0x13d45cc80cb008d 0x249c3b280bc8927))) (q (q (w 0xf437787190df6 0x29638680a509ea 0xcec05281991255 0xbac27a80cf034a) (w 0x80c41d40a58e1a 0x93c3378bc102a6 0x29414e892b02aa 0x11c3868b8304c2)) (q (w 0xc42052c2eb09ea 0x3cc1c08ab51e3e 0x249405280b70532 0x29607282eb0926) (w 0x3c0a05bcd5d1231 0x24541758347014a 0x2f5c49382c11696 0x3cc00c80471192))))) (q (q (q (q (w 0x2961c084b5016e 0x13d4269807f0891 0x1bc402e89151696 0x29449284a91706) (w 0x1d1c2d18a7080bb 0x13d426985450892 0x1d7405bcb9900ff 0x11c37b83c50d8a)) (q (w 0x1bc41c084a900ba 0x24bc39380a5124a 0xea448c8685076a 0x296127805d9706) (w 0x2940a9c501123d 0xbd202ec05d124e 0x32c49240a5819e 0x23241ff801906b2))) (q (q (w 0x66621689148197 0x232406589190686 0x93e30383748197 0x14540658b99008d) (w 0x70449540cb9192 0xf4a0e0c915123e 0x4bc00542618d36 0xb0634787b28017)) (q (w 0xc462228d9b143d 0xc441accb311309 0x14fc30482670bce 0x3ad4331865308c6) (w 0xbb417986d70076 0xb04328817f02c6 0x1ecc12886dd0dc2 0x5cc0c087570ad2)))) (q (q (q (w 0x121c245426788c6 0x39437f82670c12 0x1944231818102fe 0x94436e86e10582) (w 0x2d0450842678f66 0x7be383812503de 0xd640f78b311459 0x7be231853f0c12)) (q (w 0x7ba188c1d10c29 0x19440bf82ed05e6 0x159c09686dd0dc2 0x118c36b82c107a6) (w 0x1e0c005818102e6 0x9440be8267008e 0x11c3b686cf0f66 0x198c32841ef84ce))) (q (q (w 0x94436e86e10582 0x12e448c42678f66 0xe8402f831086b3 0x7f410580828623) (w 0x20a1bac6d70dc2 0xea636b86e10d52 0x7021dac01b1a41 0x1c5c7888e9f0a0e)) (q (w 0x159c096848b876a 0x1b3c2bc83d30927 0xbb417984630dae 0xdd41d482a70016) (w 0x19440f782670c12 0x1b8423182510582 0x6040b9817f0dba 0x22aa005c17d0f66)))))) (q (q (q (q (q (w 0x15f400484310ade 0x121c714851d0aca 0x1b8c36780e5008e 0x7be005818102e6) (w 0x9461d0824904b9 0xbb417986cf0925 0x1a541e981730302 0x1b5c0f7817d0f66)) (q (w 0x291c54482e884cf 0x7041598409101a 0x179c0b184d309ea 0xb6413385dd0916) (w 0xbb40c086e30d9e 0x122a0e0c1ef05e6 0x70429880090ade 0xbcc36b869507a6))) (q (q (w 0x5f400587b305da 0x25b20e0c1ef0302 0x30fa092c953024a 0x99e4bf89250796) (w 0x2492153cadb1511 0x49415389151926 0x17c2fc42a78bce 0x157400442c18742)) (q (w 0xb041538e8b0ade 0xbb417982d90382 0x6040b9817f02c6 0x5fc0c083590016) (w 0xbb40bf85388383 0x157c1c142a78382 0x1b7436782e10012 0xb060e083a50016)))) (q (q (q (w 0xb040f7c76d03dd 0x7ba0e0c1c1054e 0x45c09c802b1af6 0x94c0e086e10012) (w 0x1b746ee83a50016 0xbb429c86cf074a 0x18428241ef82fe 0x3f42d584f684a7)) (q (w 0x18cc01d81ab1c1e 0x1ecc36b86a305aa 0x76412980090036 0x7041768125009a) (w 0x7bc179817f0016 0xdd20f7c1730302 0x147471442a788fe 0x38d46498a1b1422))) (q (q (w 0x7bc1538b31130a 0x60417986e30d9e 0xc440e0800b0f66 0x9ea005c7b30382) (w 0x9820a3c14703a2 0x9720c0c07d097e 0xbb415f81c1828e 0x4ec098853706e6)) (q (w 0x7be1d0805f0016 0xc0c3a8857b0ad5 0x1a6c13081810ca2 0x1b7436b86cf0dc2) (w 0x116403e83730a6e 0x6c381895280fb 0x9861b68e2e8303 0x4ca153c78306ce))))) (q (q (q (q (w 0x3222160c13b06d6 0xb5636786e1004e 0x42407f84e51b51 0xc0e176853885c3) (w 0x26bc188cc3b1f25 0xd9e25f83e704ca 0xdb622483df09a5 0x255c00d87cd06cd)) (q (w 0x134170436785da 0x38344f4437586aa 0x99477085450707 0x278c1d4c6e305b2) (w 0xf9e7c984f50a22 0x4c450f802d1bd1 0x28543b9815b088a 0xe6437186cf1312))) (q (q (w 0x56a204c2f30016 0xf9c20444318ee6 0x3ae0f780eb06ce 0xed41b2c36512b9) (w 0xdd417680eb1226 0xbcc17d800b06ce 0xdd63b9804681d7 0x15aa1f3c77906cd)) (q (w 0x4d4098853100c2 0x3ac25a83e70862 0x3ae00583670732 0x9861cc82610e45) (w 0x3ae1b380eb0435 0x110c0ad807d0111 0x9409d8131057e 0x2bfc00480290092)))) (q (q (q (w 0xa60058d07074a 0x11c24386331885 0xd5c33187df0eda 0x2bfc004802905c2) (w 0x1b8407283a51a0e 0xbec17682f30dba 0xa607583ff0016 0x17ec004802d0a95)) (q (w 0x18cc02682530ce2 0x121c079826703b2 0x37a42b1407d81ca 0x4d40988531005a) (w 0x174c03e836d02b6 0x104203ec04707fe 0x28b20adc6e30d9e 0x16bc28e86271dc2))) (q (q (w 0x11140ad89ed143e 0x1b3c1b68e710796 0x56e1ff85d30dc6 0x2401685310265) (w 0x13412986710bf6 0x3cc13381d90c66 0x1f41b5815b090e 0xb6437080e5008e)) (q (w 0x15fc00586e30d9e 0xffc0f781250ba6 0xa417982ed01d6 0x17ec319835680fb) (w 0x94015802d05c2 0x1b8475c85f4804b 0x1645ba42538d9e 0x16630482530866)))))))) (q (q (q (q (q (q (q (w 0xdac1b481330a62 0x162099c6dd0dc2 0x4ec098853106e6 0x16636e86e10266) (w 0xf2427c84df1301 0x162099c97f1f26 0xbec36786e1004a 0x49403e81330016)) (q (w 0xa417680eb07fe 0x10aa02cc2f303de 0x292c43a82bb047e 0x196c70686270bd6) (w 0x284416581bd150e 0x174c16c8a151386 0x4cc02c82af07fe 0x49403e801b002e))) (q (q (w 0x3ac1ff81ef0052 0xb8200bc2f305da 0x1660ec802706ae 0x16403ec6610bf9) (w 0xbcc36786e1086a 0x27b202cc2fb05da 0xe0c4f641338752 0x2402c823f8756)) (q (w 0xb042a285310ade 0xffc0f7812505b2 0xa417982ed01d6 0x1b8c00b836d0016) (w 0x151411f40598d9e 0x16401680251156 0xa4092801706da 0xb6437080eb07fe)))) (q (q (q (w 0xbb417986e30d9e 0x5e0f7800b05f6 0x1a3400480610e11 0xa9c3b5869f0d4a) (w 0x962be86dd0dae 0x1b3c33980b7143d 0x4ca014c0470dc6 0xa428e8ee11802)) (q (w 0x39c4222815b0796 0x2c3718025008e 0x7bc09285d3002e 0xa617982ed07fe) (w 0x3cfa02ccf3d1731 0xbcc09280290036 0xa61ff81ef05da 0xec27940b78eda))) (q (q (w 0x745a0896281d7 0xbcc05b80470302 0xb0205bc02905da 0x15c40adc8ab005a) (w 0xa60058029016e 0x2466c8487008d 0x341c57f8443100a 0xdb400580e5074a)) (q (w 0x2de36786e30052 0x121c023868d07a5 0x18400480570dae 0x1f43718b710582) (w 0x184015802d0012 0x1b840728b710582 0xa41b680170016 0x19c203ec6cf0dc6))))) (q (q (q (q (w 0x174c079826703b2 0xdb416c827107fe 0x2dc09286cf0dc6 0xffc17982ed03de) (w 0x1f42ac848f0012 0x121c138407d8052 0x394014836d00fa 0x3bba014c6e30d9e)) (q (w 0x1f636e86d7054e 0x1a947c984f50029 0x26e44d7857908fa 0xf2449240b792ae) (w 0x17b41ed821b189a 0x1f405b83991cea 0xbb400580170052 0x11a420a423f85e6))) (q (q (w 0x94e1ec829f189a 0x14d41f28413014d 0x12402b8e630ad6 0x1261cc846308b2) (w 0x1e3411f825312a5 0x2dc1cc804904c2 0xa403e82ed05e6 0x7bc2cc800b002e)) (q (w 0x130c508404985f2 0x28b202bcb4112c6 0x15c4b68a15035a 0x4d41b986510cc2) (w 0x1b842b585790732 0x118c22c86dd05b2 0x5c03e80470302 0xbcc176800b03de)))) (q (q (q (w 0x86c4dc40578092 0x6b602b8029016f 0x8fe261847d1421 0x8fc129c21b12ad) (w 0x4c4015802d0bfa 0x19441b48373026a 0x1b7436782d90dc2 0xa403e804705da)) (q (w 0x12400581ef002e 0x94a016c1ad00ae 0x12602b82ed0052 0x86c1ab86711369) (w 0x21ec55083010352 0x1241c984c316fa 0xbcc17686cf05b2 0x1f402381ad00ae))) (q (q (w 0x2c0f780170052 0x31ca024c02d0ca6 0x13d4084804d05aa 0x1c5c18087190c36) (w 0x21ec550839305b2 0x7bc005839316fa 0x94c17982ed0302 0x6b401686530092)) (q (w 0x1f402382ed00ae 0xb600580170052 0x2dc416080610011 0x6d449240498dc6) (w 0x15141c9847d16f6 0x28545a0821280af 0xa40f782d900ae 0x2c00b802d0092)))))) (q (q (q (q (q (w 0xbcc17680470302 0x258c0c08b4080af 0x15641e04061808e 0x3a844dc406180c2) (w 0x15c030407d92ae 0xbcc03e83990bda 0xb4024802905da 0x1f202bc00b002e)) (q (w 0x12417680290ee6 0x5c02b800b005a 0x15c130807c80af 0x2c176802d0092) (w 0x11a016c029002e 0x9601289a91e92 0x287c4b28c5d124d 0x262462e89148093))) (q (q (w 0x13d4024844512a6 0x2572024c4d50af6 0x1242668e7f0266 0x56c2a282610bda) (w 0xe6417982ed076a 0x1b3c371836d004a 0x2c00b8029005a 0xa4181800b83de)) (q (w 0x2182005c00b0ef2 0xbec17c800b0792 0x1f7426a401785da 0x1b8c367801710da) (w 0xbe40058861083a 0x3da00bc2ed05f6 0x137c71d402582ea 0x107c27a84f910b2)))) (q (q (q (w 0xbb47c988608053 0x1b8c1b6886d0052 0xbec00580170d9e 0xee4226402985f2) (w 0x1154230845f10d2 0xffc23e8024805b 0x12600b821a804b 0xb4024860b10c5)) (q (w 0xdb44368029008e 0xbec0058861002e 0x1b3c37182ed05f2 0x12d407982708017) (w 0xedc5c14017871a 0x246400c89248053 0x25e41928914805b 0x26d414c8a108093))) (q (q (w 0x186196843c80af 0x26e203ec4c71731 0x81404141338cfe 0x5d625e8ba482b7) (w 0x349c48f8f9f0615 0x5d20d6c7570b8e 0x21f418441758dda 0x1c8437b8cf705ba)) (q (w 0x8fe1b88b8283df 0x26f407284c70b62 0x143428a817513d2 0x1152129c8a709ea) (w 0x115c5c18eb7093e 0x7bc4c882530b62 0x26f445382ff071e 0x12a40ba89e9097a))))) (q (q (q (q (w 0x11c2bf84f50a1a 0x14540728aa309be 0x94e07784c683df 0x2a8c28684bd03de) (w 0x27b20f7c51501ca 0x14540f78261878e 0x69c0d4867a83df 0xdc410082471322)) (q (w 0xcd420f803b0682 0x12043898797089e 0x193c031853d12f2 0x2d4c0b181770b62) (w 0xe3c24a80150576 0x2e0c75b80ef098e 0x27a425e89bd114e 0x2a8c254851502ea))) (q (q (w 0x7bc27a850d01ca 0x145413083e91352 0x58e28a83c6802b 0x2a8c28684a90c09) (w 0x5444d4417581ca 0xc242618227030e 0xb741c482bb008e 0x42c5c181171322)) (q (w 0x12a428a85610a86 0x1b24551816313da 0x39437884c713d2 0x5d426886ed19ba) (w 0x6b2085c50d09ea 0x1bb40728aa30e26 0x42c784850d02ea 0x145415d410b802a)))) (q (q (q (w 0x544085804682a3 0x131c1c780308217 0x1cd410f80ef077a 0xec13b853b1e12) (w 0x137c340851f1352 0x12a428a81610e16 0x27b400a8aa30a1a 0x3940858b6302c6)) (q (w 0x9a41c7864e802b 0x3940858b630a2a 0x58c4f68015008e 0x2a8c286851504a6) (w 0x145428685d501ca 0x141c0c68002802b 0x2792018c01511b2 0x9340e040ef89ba))) (q (q (w 0x17c15f82b90012 0x278c02288311d6e 0x26440bf8371004a 0x25741c083891706) (w 0x1947d08612804b 0xb4c1aa80dc80cb 0x42e30d89e902ae 0x1bb4770843515b1)) (q (w 0x2792085c61b0216 0x155c29b844517fe 0x1bb42e884d31e12 0xd5403a872282a3) (w 0x27a47d081570312 0xe5c30d806502a2 0x42c41882fb0d26 0xc6c16d83010352))))))) (q (q (q (q (q (q (w 0x5fc022406591b2 0x6a4085883100ca 0x236418d82db0602 0x27a2022c23f072e) (w 0x2df41e7865315be 0x1941af886e80cb 0x26440008545165e 0x186c4de88a7008a)) (q (w 0xb6c18081a914aa 0x1374301852c808b 0x52414984c9047a 0x1961e88a811d2a) (w 0x27941d680d51b65 0x1fd410d84451706 0xc44f180450fd2 0x247c1aa84f51a4e))) (q (q (w 0x2e0a03ac01511b2 0x72c418410b82fe 0x1bb461c8a9b09b2 0x42c03a8f110c4a) (w 0x32c45be85450ca6 0x278c0228a4b10ea 0x236427a80250062 0x2574693861b002a)) (q (w 0x1ed4077881c804b 0x10bc1d182f90a4e 0x18c40ce8fad1062 0x1bb461c8a9b09b2) (w 0x257400d89bd09ea 0x13e42ed4031807a 0x197401889e3086e 0x37144c8814b0ca6)))) (q (q (q (w 0x3a5414a832116fa 0x1fd443e88750a8a 0x6d43f48a4b16f6 0x83431281f118e2) (w 0x1c843a0801b137a 0x130c4f483930c36 0x86a018c95d05b6 0x20c2022c741086e)) (q (w 0x1143768a9b171e 0x151432982d30356 0x186c27a8cb116fa 0x130c4f483931a4e) (w 0x11600a88d906aa 0x1bb459787b70bbd 0x11143c589e480eb 0x155c255853101ea))) (q (q (w 0x8ec1198f091922 0x1bb41aa82d31cd6 0x6c27a807506fe 0x130c4f48d270c36) (w 0xc040d4886f0fea 0xe4c022887b1542 0x1d600a88d905b6 0x40c4c8839901a9)) (q (w 0x2e0c0c6806513ca 0x1d44f1850709f2 0x21bc3fa822710fa 0xc448f8355008a) (w 0x13d416d80250726 0x349c00a88d90036 0x4845ff402592ba 0x37fc16883af0ec6))))) (q (q (q (q (w 0x3b843c586891b66 0x6442548cdb01ae 0xc6376834b007a 0xc44f284ff0435) (w 0x18944bc8c7d13c6 0x13d469380251e22 0x11144f2403185fe 0x16e417889790f6a)) (q (w 0x25740e6869304da 0xbc10a803d1352 0x1d63158978808b 0x3561c7839108b9) (w 0x34ac07980ef93da 0x189401e862b0c36 0x151409688d881eb 0x264416e8b7b0bca))) (q (q (w 0x6a43cb87b508ca 0x16744ae86310c7e 0x1bb4023844b063a 0x3c22090c03d01aa) (w 0x1ed40a5c1a30e7a 0x13f44c882f3033a 0x1bb401e820d05fe 0x1bb46a9814a82a3)) (q (w 0x1794074832a8297 0x5444ae82eb0e32 0x18ac30d89ed0242 0x11c07a86250dee) (w 0x3a6314862b13d2 0xbc3d7879702f5 0x2042f788210336 0x1d044f486e7042a)))) (q (q (q (w 0x18a4315861b01d2 0x2e0a074c6250322 0x3a44f240f58aba 0xf1c07740e98c56) (w 0x186c69580f3102e 0x3be312803d0c56 0x25740d486c31b8d 0xf41e5844b0b3a)) (q (w 0x13641438ed28243 0x48475686530996 0x20c28c882f1026 0x98c34185e51732) (w 0xf1c28d89ed01aa 0xf41968047041a 0x197a090c6ed096a 0x2e0c5cc86c500fe))) (q (q (w 0xf41e5872101aa 0x138424e407f8dda 0x10bc34581651da6 0x2042f7866d1042) (w 0x834090807f13da 0x1bb401e832d008e 0x18ac30d80ef0952 0x1894074807504f2)) (q (w 0x18a431589e9008e 0x1fe2288cb080eb 0x2574040c6250c21 0x2214408820f1e62) (w 0x1fa074c3cb0c56 0xb6c1078c3f10f6 0x1bdc4de80d512ba 0x34aa03fc3cb007a)))))) (q (q (q (q (q (w 0x186c03f40ef95a6 0x3a431486250c56 0x19747a7864080ff 0x10f475686530c6e) (w 0x1a0c03f8081137a 0x3a432f875b0b0e 0x18ac30d820d0e42 0x3c4426d86f70c4a)) (q (w 0x1fe02383cb00ea 0x1fc040c62b04c1 0x18ac4bc8075088a 0x3a61798fc880ff) (w 0x26441e286c50eb5 0x68c78484ab01d2 0x35403c86f30d06 0x18ac30d86ed087a))) (q (q (w 0x64403a84db0dee 0x1c84312803d00fe 0x1d437b80ef008e 0x84c5c1407f808e) (w 0x3be37b80ee81ab 0x4864f6801d12b9 0x20820a8c07f0c56 0x27b404085ef008a)) (q (w 0xbfc37686250c56 0x1fc07783ff02a2 0x1d52022c04700ea 0x27a203ac6f104de) (w 0x1163158629008a 0x278a03fceb31705 0x18ac10d8047102e 0x3be22289888103)))) (q (q (q (w 0xc446c4151943e 0xc60238b990b8e 0x18ac02280811351 0xd4406882f48103) (w 0x5427f88d913ca 0x7344188b9909ea 0x11431589a903c2 0x55e788820d008e)) (q (w 0x23644f283510f3d 0x55c5cc801509fe 0x18ac78880811352 0x2572040c047008a) (w 0x18ac4d480810062 0x52c3da4031808a 0x26a4018821a8103 0x26a40dd80450c56))) (q (q (w 0x3b4a018c0450c56 0x2d2022c165093a 0x52e06d84a90552 0x3620abc13b1705) (w 0xd04344820301ae 0x155c26940d98e1a 0xa8a0b0c4ab07be 0x58e37884d304ca)) (q (w 0x36620b2c6e30545 0x38615980e1101a 0x436149810d06c1 0x11a0bac6fd03e5) (w 0x15444c241778eda 0x1bf44b480471436 0x5ee00d86f70df6 0x1d120bfc4df008d))))) (q (q (q (q (w 0x145c00a41878f56 0x1c620c4cf93002b 0x28520c6c6f70a1a 0x2f4436419b96d6) (w 0x283401781cd065a 0x11142f78821007a 0x25fa0d6c215189a 0x258c56481ad0942)) (q (w 0xe5450a819b003a 0xd4c2e241ad890e 0x6b44928385010e 0x258c5648395090e) (w 0x39841ae8a15003a 0xc469340878336 0x39841ca419b8eae 0x66c4928ac91ec2))) (q (q (w 0x265c50a8b83074a 0xf1c50a861f010e 0x173c6684087942a 0x75c03686ef10da) (w 0x1aac2ff419b92c6 0x75c0cd80df0356 0x66e4b186ef06a6 0x4fc145819300ed)) (q (w 0x185c04880ab003e 0x101c52a8dc7114a 0x204455087fb1722 0x14a4323401f8796) (w 0x1d6c32f846f0c6e 0x21ec44289610e8e 0x1bdc1e58719003e 0x264114401f8e42)))) (q (q (q (w 0x1de1a686f7110a 0x21b406780990c31 0x25c20282ad0356 0x25fc03b8811069a) (w 0x270c30d819b003e 0x1d5c0188925115e 0xce203bc0870e42 0xd3403b83bd0132)) (q (w 0x270c457801f12fe 0xc4492819b010e 0xe54693861b0eae 0xe3c31d89628063) (w 0x1dc0c6803080ef 0x3a7a018c2e5010e 0x2844598871d0b4a 0x258c6f686fd12fe))) (q (q (w 0xc402382bb0a2a 0x7ac43640778312 0x69403d804f0b5a 0xcbc1a681ff00e2) (w 0xb2410580dc80e3 0x2463008b82810f 0xaac4f1409792c6 0xc4023807112fe)) (q (w 0x1c603b88df1422 0x1c430e85af012d 0x1c6508807711be 0x300c08140979e36) (w 0x19bc436817d019e 0xd1c175863501b2 0x16bc4b140998762 0x11c589897f0132))))))))) (q (q (q (q (q (q (q (q (w 0xb7c18040998062 0x25c04c40ab860e 0x1c474f807711be 0x92415040719706) (w 0x25e28089e280ef 0x237c65183c701d9 0x2ea04cc031008e 0x9c204bc099012e)) (q (w 0x2cb450840998062 0x11c26d86fb029a 0x25e03880970062 0x2ec46f876d01d9) (w 0x1c40188047012e 0x3660188176812f 0xaec06ec21913c5 0x1bf45088031008e))) (q (q (w 0xaea04bc09712fe 0xef44b1897f0b12 0x344c07082cb1626 0x3a7c06c8a150722) (w 0xc40238097124a 0x11a038c0711422 0x2d2c4bf406f80de 0xf401880470256)) (q (w 0x24944f1851100e2 0xc402382bb1e32 0x3661ce8b82812f 0x2e0a070cdcf012d) (w 0x38449240ed8742 0x2e0c3d98ae881c3 0x388405d84db0a46 0xc40238aef069a)))) (q (q (q (w 0x71c76c412b8132 0x13c1a6870d03ee 0x38045c1413f95de 0x4ac09f886d019e) (w 0xc4023807115de 0xb9c4b14031869a 0x26405d803105d6 0x328c5ce80968063)) (q (w 0xc607080310132 0x29ac4058daf0065 0x2c4a019c7f70fea 0x25fc04b89e30c46) (w 0xa2c0b340318062 0x3e22038cbb70642 0x2242c881170932 0x1ecc02f82bf0262))) (q (q (w 0x2665a08030812f 0x141c04c801b05d1 0xefc19040998062 0x17c04b813a81c3) (w 0x190c03b88690f66 0xe8400580471676 0xe842b6407786e2 0xfb43d981e4812f)) (q (w 0xe840678f2907d6 0x21a419f822d01de 0x1dc14c80f3012e 0x23a45c183ff06e2) (w 0x226a03bc0310032 0xd601a8037052a 0x342e683db0105 0x1bb422c81a2806f))))) (q (q (q (q (w 0xf0c316806a812f 0x3be17d824e80d7 0x972095c6c90305 0x17c09c814f0572) (w 0x3bc434848d05fe 0xdc41c783810cfe 0x2e0c1c683ff060a 0xdcc1b7806a8277)) (q (w 0xdc407788690256 0x1ac0a3813a80d7 0x17c2468139029e 0xe0433f80ef10d2) (w 0xffc1828371071e 0x702035c38d1706 0x21a402f82b905fe 0x2e0c1c0837101de))) (q (q (w 0x12d40358c3d049a 0xffc182838f0cfe 0x1e0c1fd413b871a 0x4445ae837b0262) (w 0x93409d808500f6 0x17c095806b187a 0x19fc25a80ef10d2 0xc141b8838f0702)) (q (w 0x1ae5c1838d07fe 0x444434805f0381 0x118c12684bb0562 0xdc41c082ff08b2) (w 0x1ac005838f071a 0x2161ff83051706 0x44403182510111 0x1042bb84b71a5a)))) (q (q (q (w 0x1dc10940418016 0xe0417f8041174e 0xc145c1838f071a 0x106042806b07fe) (w 0x29c08b84731a59 0x15dc0be82c70262 0x51a03bc05b009e 0x21a4044805f0492)) (q (w 0x29e1b881130222 0x12dc5d380990425 0x2140208077014e 0xffc182806b0016) (w 0xe3c1c6838105fe 0xf1a005c01d1706 0x11b45c140418132 0x15c45c1406b8a56))) (q (q (w 0x1a5c26d843c80ef 0xec45c140858176 0x3be01889ae814f 0xc2079c0f30061) (w 0xbac34e412b8532 0x4fe38981f48277 0x208201fc663007d 0x1bbc40f41478dce)) (q (w 0x53e0c8830a829b 0x395a0b3c31d0485 0x2c6e341838d26 0x64e3768fac831b) (w 0x3ba0cdc6f108cd 0xbe408f41a38536 0x6b61a9854e823f 0x19120dac73d14c9)))))) (q (q (q (q (q (w 0xe4c16541bb86a6 0x796390875a8383 0x9ca06fc63301bd 0x5b448a41eb8dc6) (w 0x7be37784a682db 0x3820f8c6290449 0x1e9410b40e185c6 0x676006819c83e7)) (q (w 0x41a0fac0850799 0x1405241078ba6 0x7de00585ea814b 0x11a0a5c2f70295) (w 0x1c3402342018e72 0x84e3858046841f 0x11a10bc735008d 0xcbc023421f8e6e))) (q (q (w 0x8b63b280468453 0x11a11fc3ef008d 0x164c0234243887e 0x9361fb8046848f) (w 0x11a127c3f5008d 0xfc4023425187e6 0x11e3b5804684a7 0x1cfa12ec7570ad1)) (q (w 0x1d5c1fe42638eae 0x9a63ab83f884cf 0x2e0a136c7570af1 0x4545c141138226) (w 0x43e0878b82822b 0x2e0a088c1111705 0x15bc5c14117822e 0x18e0318b8284e7)))) (q (q (q (w 0x2e0a0bec17d1705 0x4bc5c1405f80be 0x16e02d8b82825f 0x2e0a0b9c1731705) (w 0x4d45c14277891e 0x4e609c8b82826b 0x2e0a09bc1371705 0x93c04441318262)) (q (w 0x93e36386cf0ede 0x972143c1130975 0xdf20afc4ef02be 0x3b4125811f022e) (w 0x47e2ea84d0822f 0x1eda145c0f50f6d 0x8fc10342958aae 0xf7c357420784a6))) (q (q (w 0x4de02d81368533 0x163a14dc06f0a11 0x13c214fc34905a6 0x11e403c42a18682) (w 0x8a436c821f042e 0x1bbc01e85b88547 0x82c0ff8232854f 0x1e9464c8c0a8467)) (q (w 0x108428942ad8de2 0x1bc400480130022 0x352a157c55707be 0x84c19a42b18a1a) (w 0x5d44c2417f82fe 0xae600c803082eb 0x26a478486610255 0x11ec10d80ef0a16))))) (q (q (q (q (w 0xaee1388b990b76 0xaea140c2811231 0x18430642bb8baa 0x1ac2030c20b0a12) (w 0x3ef215fc2bb0a6a 0x44c09a4005800a 0xb1e0648a2c8583 0x349a165ccdd02ad)) (q (w 0x71418b42c7858e 0x30c50d42df85de 0x1e6c0a9892685c3 0x13d40028c990952) (w 0x3f418740058de2 0x337421d8157005e 0x1bc426b84d31382 0xbc25583ba805f))) (q (q (w 0x9bc095807707fe 0x5465c82890eaa 0x1dc1378b9909ea 0xb1c09586f107fe) (w 0x54e165811e805f 0x1bdc00e840d0e2d 0x5c4516402f805e 0x55a017c6f7005e)) (q (w 0x1bc474941719f76 0x9261248376858f 0xba2165c05f02ad 0xc060c482e587ba) (w 0xc0e17d82f910c1 0xdcc00480f50271 0xa1413d89c10a7e 0x1b8c36781d10592)))) (q (q (q (w 0x2d2c4c2400980be 0x7460538d108273 0x1b8c3678c0309a5 0x9ee1ff801901de) (w 0x189c182cb4b12f1 0x3a2c175827b0272 0x1b8c36784d309ea 0xc0417782f10c96)) (q (w 0xffc00c80ef01ca 0x26147d8871c84f7 0x1822185c7190dfa 0x1b8421a893d01ea) (w 0xbbc178864b03c2 0xffc00c80ef04f6 0x54185830101ca 0x91213dc30105d6))) (q (q (w 0x5f4576424585e2 0x2ec4c440f981f2 0x167a180c6fb0dfa 0x17340e5863f027a) (w 0xc2e02d8088827b 0x446076811106f1 0x27a2190c6f11d85 0x94c124432b8a22)) (q (w 0x94408842498402 0x29c18741118402 0x1bf45a0827084a3 0xffc02b8031130a) (w 0x27427a8efc84a7 0x24ac0e48843019e 0x15c1078f7304a2 0x11dc12983470c6a))))))) (q (q (q (q (q (q (w 0x3b0a0e4c0a707fe 0x94e0e486f1014e 0x2394495887313d1 0x5d4495425384a6) (w 0x2392129c253065f 0x29c7b9831704f6 0x7243788253039e 0x6b409782648393)) (q (w 0xa5c1a981d5061e 0xbc442182eb130a 0x4be13d88e505de 0x4e435384f50359) (w 0x210c17589851926 0x9ec47282ef05e2 0xbac197812f0062 0x95c6e58a1a825f))) (q (q (w 0x27a40ba8347025e 0xc209cc92b1e22 0x3c444f4813917be 0x16344f441399256) (w 0x4120bac0bb0322 0xc8c27a80c70912 0x26141718b4b0066 0x273c45c83c502ea)) (q (w 0x26741c086f50392 0xc4c1378a2d01b2 0xa64097813906a6 0x3292019c6c70daa) (w 0x1b5414c80330426 0x84450d40338d8e 0x15c1078213130a 0xce1ff80330062)))) (q (q (q (w 0xc60188c8513d1 0x27411180f90579 0x71442180cf034a 0x31e1a983151f22) (w 0x93407c8d67049d 0x2761a9833b013a 0x3e60ea81c51085 0x27a2082c3331db1)) (q (w 0x3e40828699106a 0x34c067824f009e 0x261405d80c7013a 0xd4c02b80330062) (w 0xc61ff812f0272 0x31c4c280051695 0xcc01886f1062a 0x4bc09c820d06a6))) (q (q (w 0x140c2ea82e0800b 0x23944c28b4b085a 0xffc00284770de2 0x286c27a8b288063) (w 0x62c2ea80c309a6 0x1401884770de2 0x2fd450d403387fe 0x37b437c86fb03fe)) (q (w 0x3e41a288e50066 0x1423b8031046e 0x10e450d403187fe 0x11dc3788efb0186) (w 0x24ac1ff800511ca 0x3bec2ea40338062 0x11dc018892b0066 0x161ff800511ca))))) (q (q (q (q (w 0xc6107823f0675 0x8e2019c0151731 0x39841ba409d800a 0x27600289b5013a) (w 0x31e139806302ad 0x34e00283751369 0x44c2a680af1339 0x1ff425880b51422)) (q (w 0x3e44f482f101a2 0x286c6ae8f73061e 0xd440118985088a 0x144da809d11ca) (w 0x3c445dc40d381a6 0x274472817b13d2 0x34c4958005136a 0x27600289b50436))) (q (q (w 0x28b400287791369 0xbe408b4005813a 0x1d0471a84a4813b 0x26425a818911ca) (w 0x26d40028969078e 0xf7c0a940d38ef2 0x15c69f40f98baa 0x27a202bc23907fe)) (q (w 0x24aa082c0bb0a02 0x7c4c281051e22 0x12d469f8b990e2e 0x62400588e500ae) (w 0x6c4e788b90472 0x144b480d3145a 0x6c195871880af 0x16002805712d2)))) (q (q (q (w 0x2ea02bc00b003d 0xc2c0ab40d39c6a 0x1c5a082c1110492 0x12f4157411787ae) (w 0x1ad41ea8c9a825f 0x87c10b864c8273 0xc84589891482a7 0x2b2c187417580ba)) (q (w 0x62e0ff829a82f7 0x69637d86fd09c5 0xd142d48ed70061 0xc6179823f0402) (w 0x3b408882490111 0x10f407d818a8223 0x1ad44248e988317 0x196c31384271efa))) (q (q (w 0x18740cb41ad8722 0xcdc589872710f6 0xe444bc88a71322 0x7265a588ce832f) (w 0x75637880a70735 0xb1a107c4c705d1 0x29c235421181b2 0x4ea111c6f103aa)) (q (w 0x4ee64d84c5077a 0x9c211cc09906b1 0x3192124c0ef1b3a 0x9c40028249044a) (w 0x5f4088424981de 0x936773895c8223 0x93e1388005059e 0x344c27a81390e2d)))))) (q (q (q (q (q (w 0x4e6314865b0722 0x18f407e80c70875 0x1bc40b284d705ae 0x942129c0a702c6) (w 0x94c0ab81db01fa 0x5940b184d719ba 0x3f6053819b0de2 0x18a47738b1312f1)) (q (w 0x344a0b1c00504e2 0x141a38257146e 0x58c175824904e2 0x18a408b4165849e) (w 0x45e002816302ca 0x1448983a7123d 0x5d20b1c271022e 0x23240b18005044a))) (q (q (w 0x9c208bc249022e 0xc4a0b1c1171df6 0x244c02e86f10196 0x2464016818904f6) (w 0x9c408b80e502c6 0x4160888104805b 0x26a2088cc6501dd 0xe9c4d441179efa)) (q (w 0x58e469809112ae 0x59616f8e0b062d 0x1454779866918a9 0x14016844712ae) (w 0x9c4002816304e2 0x9940824163805a 0x2c4c152417581da 0x8dc47c419b8122)))) (q (q (q (w 0x8961eb88ce83b7 0x1c2124cca30e29 0x2440e440718802 0x44433485070132) (w 0xc0a088c09901de 0x255407681050012 0x23340e781da8013 0x4142d7819a820b)) (q (w 0x8d2082c1110b5e 0x5bc0f6829b031e 0x8a403786bf0152 0x2a44de80c48153) (w 0x6340d481bf0366 0x1fd4550803514aa 0x6c25a886f10f6 0x3ce2054c31b0016))) (q (q (w 0x6c0fb8425159e 0x13d40ba8990818b 0x5be2a2801b0e32 0xb240548c0f0e96) (w 0x2ec73741758016 0x63e00d82e70e32 0x1c40d8417582ea 0x5bc2cb859b106e)) (q (w 0x2e3417389bd0aa6 0x1fd441f880f006a 0x36bc3f487f11496 0xc6c16d80a9031a) (w 0x1954005801b096a 0x194c35884910cb2 0x63c164806f02ea 0x187430d81750bc2))))) (q (q (q (q (w 0x184c67040718c4e 0x244aa827301ea 0x225c1528959012a 0x1874106809100e2) (w 0x444082862711b2 0x58c0168271000a 0xc0410c89ec8013 0x1400488e900e3)) (q (w 0xba2004c02d04e2 0xba204ac1890a2a 0x39401685150446 0x3bc138827b0312) (w 0x260b180090032 0x2a60be81730111 0x22082c2fb050d 0x1c092400982ee))) (q (q (w 0x69410c89a88223 0x9c40168005041a 0x27c760830e82c7 0x25cc1a28031047e) (w 0xe041c580f1085a 0x26e4469844712ae 0x9243de89a88063 0x2d9415a80ef0a9a)) (q (w 0x1534018874b10ea 0xc64dc865b01de 0x5540ff84a30535 0x25cc1a282371d82) (w 0x111c4ab80311696 0x140b188d30a2a 0xc6016800904e2 0x6f416d80c51c19)))) (q (q (q (w 0x2c4a04fc18f0cb6 0x264088809f0192 0x3140698988818b 0x27e04c8111013e) (w 0x25e40c584db0175 0x141c0d68b4b018b 0x84415581968193 0x27c1a980c901de)) (q (w 0x1413880090062 0x31204fc31b005a 0xb40028271032a 0x1c4016409f813e) (w 0x1c604f800504e2 0x233446c86270381 0x10b446c4095812a 0x6b433e409f863e))) (q (q (w 0x36c16140c581de 0x7142928b3102d2 0xd1408d823703e6 0x65446c897904f6) (w 0xf5c38c40c5818a 0x1acc09d40c9919e 0xe44064816b1bda 0x27c06240c99476)) (q (w 0x3c9c4744095812a 0x140188071012a 0x5dc004802d04e2 0xb6177841c8013) (w 0x8ea004c3750011 0x5ea018cfa91932 0x12038c3ff1aba 0x8c4bf40959662)))))))) (q (q (q (q (q (q (w 0x5143d1409f924a 0x3ea40bc81090f3a 0x2f2a062c51d1932 0x3fc0ab81310a6e) (w 0xbbc0f380270056 0x42c1898e93061e 0x2492015c3511aba 0x34f4048807106b6)) (q (w 0x1c42e188c880e3 0x892038c3ff0b4e 0xd3c06540d38dfa 0x8c3bc892e8197) (w 0x426693800881b7 0x46e002831f1351 0x64426d86911051 0x46c4b984e303fe))) (q (q (w 0x46e004802f1232 0xc209dc3870011 0x12a428e87a10b2a 0x82c50f813b142a) (w 0x24bc22282d306aa 0x42c06d87790b0a 0x254004802f0236 0xc41e380b68063)) (q (w 0xa22018c009005e 0x4ee004811b9cc2 0x2409d87790b7d 0xbc05b40318062) (w 0xc405bc3c70012 0x144a180088063 0x223a018c0310277 0x38d473780ab0176)))) (q (q (q (w 0xc9c5a08b990042 0x21ec5508b870dee 0x196c0de8847082e 0xe4c58288751cc2) (w 0x398446c8009000a 0x1bdc01880050432 0xe4c0d041458012 0x130408f80ee82c7)) (q (w 0x2e64183842509ea 0x21ec55081bd064e 0x141c98009160a 0x8426080aa82d3) (w 0x2a841938b99060e 0x21d4423841710f6 0x6f41c98009160a 0xffc33a80050cb6))) (q (q (w 0x2a845c380e502d2 0x6f41c98b0510f6 0x14004872102c6 0x109427a811e8043) (w 0x2ebc1938b9901de 0x21ec55081bd0512 0x141c98009160a 0x58c0a280210436)) (q (w 0x2400280310e42 0xc637b8f688043 0x349a055ce610011 0x840a2c009081a) (w 0x9bc7af830c8043 0x844dc82890dd6 0x2401786f7000a 0x16540ac808882c7))))) (q (q (q (q (w 0x3446fc80b51ba2 0x17b47bd82450962 0x1de44978a1f056e 0x3aa0b4c351061e) (w 0x1b1c0ac811504ba 0x12c40688df9016a 0xadc2f68f7b048a 0x11140b4892f143e)) (q (w 0x42c17f80db02da 0x36e6ae8351061e 0x8340158a5f1591 0x1bdc002877901b6) (w 0x36e01081630012 0x58c06d877911d1 0x2206dc0091cc2 0x33bc05d40eb902e))) (q (q (w 0x3644d481971322 0x2c1410c886f10fa 0x2437b80050702 0x5662f1805c822b) (w 0x140ac81150235 0x3d6208ac0090dee 0x21bc2908d870232 0xb1c3fe852f061e)) (q (w 0x82c7af83531c26 0xc843788009000a 0xf2c2d1865e82b3 0x245443e8b99154e) (w 0xd64709813910de 0x24002832102b2 0x46c08a80950de2 0x36c010800901de)))) (q (q (q (w 0x1654133411581d6 0x1c8c27a810f02aa 0x3446e88103016a 0x17b43668445141a) (w 0x3d84011809f05e2 0x1446f8e590216 0x30941a7820d0012 0x147478b40b59aba)) (q (w 0x115423084b309aa 0x361c7ac87af08be 0xb1c3fe8b671a3e 0x71405a86f10f4a) (w 0x141a782b7184a 0x3c0a05acd5d0012 0x20a464a8a0d09ea 0xac3678b130b0a))) (q (q (w 0x3a7c46f892506a2 0xffc00486f7000a 0x36c0758115016a 0xac7f8410f8042) (w 0x1bdc05a810f0de2 0x3ac00280db0012 0xae0558021022a 0x13242c0829319a9)) (q (w 0x2ae11e82e30816 0x232402e8ec31229 0x36e3d28fa8816b 0x1425a812b022d) (w 0xa62087c0090dee 0x43c07786f10f4a 0x86015802106a6 0xa2401081f11a4d)))))) (q (q (q (q (q (w 0xac10d80050012 0x545cc80088043 0x57c27440218042 0xe9c4f1402b8a66) (w 0x1c44b1410f800a 0x3ac07780e5021e 0x189c084410f8042 0x45601982888213)) (q (w 0x12ba08bc21b0012 0x82c04385490166 0x841ef843d01f6 0x45c05d84db069a) (w 0x86c08489a8810f 0x1a9c07c40b3800a 0x3fdc00240f98702 0x50418441098012))) (q (q (w 0x51408483cb05b6 0xf7c3908005012a 0x79208dc00901f2 0x1fd443e8ccf011a) (w 0x4241e582db0612 0x10f404a820b028a 0x2437b80050236 0x4a4105408d81f2)) (q (w 0x15d411882bb04fe 0x36c3d284d319ba 0x1bc40e78353055a 0xb2405b80b3011a) (w 0x21c08b83df0042 0x1bdc1478004810f 0x2464780870012 0x2446818288810f)))) (q (q (q (w 0x84043812b1232 0xa22046c0090436 0x3dc35380918b82 0x246437b802115ba) (w 0x21c095821b12ae 0x23600480b7011a 0x232059c32513d9 0x23600480051286)) (q (w 0x21c05bc21b01dd 0x2360758087811a 0x21a06dc2730371 0x7f43d040eb821e) (w 0xf6c48b806106aa 0xac00084790c26 0xcb40b8854501ea 0x21c004851d0952))) (q (q (w 0x840858679018e 0x41d389e48003 0x21c22280eb000a 0x1e842ca80c48003) (w 0x2594030c51d0952 0x3ac085891308d2 0x287c1aa8060818b 0x111406280010662)) (q (w 0x840468071010e 0xffc2c280eb0216 0xe9c46c40018276 0x44668087000a) (w 0x84046813b00e2 0x410c88a68003 0x1409d80710302 0x23404380210012))))) (q (q (q (w 0x1bdc06e40018ef2 0x2340438009000a 0x1a240f485a080c3 0x4c407a8bcb0246) (w 0x1e241f1805b02ae 0x904166841507c2 0x42c1a58023035e 0x4da02dc0210cf2)) (q (w 0x103c433833d0162 0x70c06d86670f12 0x53c105829f004e 0xd240ff80390466) (w 0x16c09d88c9058a 0x644010867900c2 0x21a000c0950002 0x600480011cc2))) (q (w 0x1bdc00282191379 0x60008009010e 0x4004826d010d 0x3f436e81d4804f) (w 0x7429589570eaa 0xa403b86e9005e 0x8400480270e82 0xa6046800101de)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867969),(1,7121163857117447626796),(2,1867876),(3,6752319071829623316532),(4,1867902),(5,4362575925),(6,15638241382),(7,810740302977589293),(8,128657491853459),(9,128657491853475),(10,729113),(11,432392297834258477),(12,5704785945),(13,974901),(14,2072629),(15,2576175530063460963801932843360262),(16,1867821),(17,106115154387097),(18,58337312196298271244222519),(19,2064612),(20,1867958),(21,609133300449902632736692101217),(22,887308644407984260),(23,125352849408065),(24,98964570120244),(25,1040409),(26,170436516552711),(27,1108014716318695526),(29,1630311),(30,15369789542),(31,139103992889446),(32,139102449467457),(33,6912933961),(34,4827797863492864889367266189418593),(35,9224480053219892379774),(36,819747496862859317),(37,138546786934809),(40,70124486700667224745771140),(41,64383085240225610276610180),(42,71032841357924768278478892),(43,314474552009699824682517569542),(44,116556756164692),(46,103915996905512),(47,9463439404),(49,13758472236),(50,34896853230242715349927306379587425367658248683560),(51,918813498284212269),(52,93998594453823910320685101),(53,139104999874604),(54,1031423831812808851),(55,16040050790),(57,584376917515825226204436308012),(58,9335178530961013514421),(59,16980353237),(60,9076870068534930620518),(62,98966248087604),(63,117110941868213),(64,2743323813561638591524915526945095250529271880),(65,9076870068534930358374),(66,1031424931324436582),(68,11678236816),(71,470472832268456844783858786454),(72,864774699862638677),(73,4259921471595861698996825273899758552220893190),(75,1044961022799683789),(76,116560312934465),(77,8781713156155114659981),(78,137451504164908),(79,7822288766099209502760),(80,6912811061),(81,567041827809198087583638265958),(82,7969822202790551953555),(83,12685058092),(84,11678261401),(85,4259869748676089728731289837586334811593039917),(86,16979787800),(87,2576175534900308061997356567420973),(89,1134975281522974761),(90,9002826351865416187928),(91,14227865684),(92,1031427680909017221),(93,100616656592982),(94,75566940623001156840759443),(95,65289890294415920385376392),(96,1098984424098570403),(97,1098999269787607136),(100,291311783295831553018264988944562873876525),(101,7121276477898954121256),(105,10201522200),(106,128657692524640),(108,12685107381),(111,8449424030210529992807),(112,11437512786194039496742),(113,125906699329699),(115,125909316288644),(116,74357940935341590908985527),(118,12685107244),(119,14228652116),(120,1135012671696379949),(121,116556755902524),(122,14832853205),(125,100616656592999),(130,1058449279075639340),(131,623995532244780963051531116597),(133,12953329817),(134,285875019621623332833409737309050503583924406519463942),(136,623979814880762219739010727981),(137,12550627475),(138,12886147199),(140,1022612829947937540303772672055),(142,986391685037711405),(143,118761551593568),(144,12080611400),(146,9298023804345707298861),(147,1031440325292630162),(150,1098999269787607193),(151,8634071639123855351904),(152,103364831690892),(153,1135023667216056444),(154,120958896832666),(158,41543364945227193804792254998085148716),(159,968378385838825619),(161,14228693133),(163,139103590187110),(164,945881095376874730880709836831),(165,609140252142318315476933337235),(166,1031424932129742981),(168,1135024766056366177),(169,1130515666857607233),(173,74357719601438150637248614),(174,7047484990858535887001),(176,1098998719897084000),(178,604172774547398092518243467328),(179,135805055344684),(187,2072702),(191,968391031161602144),(193,8117540287061851127940),(194,59848580335907143879557144),(195,309521886412761358951392968754),(196,434201),(198,1387144423049437220),(200,16577388646),(201,9261296970277639069883),(204,819747497668050969),(206,73753145997634154232348774),(209,8449563652246218154068),(213,70126146975193350909665413),(218,9076897086833690108051),(219,5704851509),(221,69218825407669225529745510),(229,125905155678252),(232,73751559361460586662789164),(233,125905424130092),(238,125906229436460),(239,125905155432492),(241,6641584561993418833965),(245,9003042548296023711890),(247,69218973035675457101701204),(250,74357940948833146525524070),(252,92919941062758),(253,9335160512713541959782),(254,96218610196582),(256,16845856894),(257,100616522457190),(258,100617059360870),(259,7047498501657552240766),(260,128108473950310),(261,15637749862),(263,12080840756),(264,117110539223221),(265,16577650814),(266,16980599013),(267,16846250110),(269,1581152),(270,1135009365041324077),(271,16846119038),(272,963869282813796404),(275,3383611),(276,16576921702),(277,8707894644214906798124),(278,16845889662),(279,1908905),(284,954868686199783521),(289,131403384602726),(291,122610245099646),(293,102815814148140),(294,98962556485673),(298,609136625364710828609026965549),(299,7933059319583089246361),(300,1053944579064422445),(301,963870387895803956),(302,1004422574275289185),(303,9003069581441411350572),(304,8322285640),(305,9298289545313575714943),(306,120960776315059),(308,7084410014099555205247),(309,8523423785),(310,138551351042145),(311,16980091061),(312,1032288),(313,14832804045),(314,75566940623002805772705955),(315,14832738400),(316,117654791307305),(317,12013019161),(318,8449577176790941769861),(320,105564391079989),(321,8707709972990349377580),(322,8707709976288884260908),(324,105563317854232),(325,134155117199573),(326,139094730997785),(328,64878098972713),(330,1098998720098902112),(332,1098995421160874080),(334,8449437547608159698984),(336,75566940622992357526364262),(337,9261337509270549151846),(339,9224403476630446973030),(340,9076897086833690034331),(344,116558433820757),(348,14227611673),(349,15906611296),(351,1071984269495500896),(352,990895284665188499),(354,106114751733804),(357,990895282853027884),(360,9076897086833958805682),(362,1044961019644944517),(370,12080021529),(372,12080316468),(378,7969822194543208087684),(385,842272098378350644),(386,12214534216),(390,864783495351541824),(391,103366442524836),(392,105558821044277),(396,69217792367483099658092646),(398,15906676780),(402,46734143561769),(406,16577650790),(428,105564391350336),(433,959366236768223379),(434,810712810622713897),(442,1581182),(463,53331213328425),(465,70730204146705235390537773),(469,6510157877),(473,1139511323186765868),(474,12215287927),(477,1139541012483932287),(483,2072672),(491,100615515463704),(493,16040943718),(495,119311307055200),(513,75566202622626670157643878),(526,108312768168068),(527,109412279795844),(529,124805442584708),(532,12215287896),(534,6510010393),(542,1753287),(544,4686035998007800537148),(546,6510272567),(549,1044961022799421484),(550,9335106463470297022591),(553,100067035119783),(557,1098978926540390553),(559,120407396073604),(568,14967054535),(570,11275255911),(572,128657491853511),(575,16040452198),(577,8523677784),(578,1071982617677865062),(587,129208186880102),(589,14026940512),(607,14967087200),(615,954816452954071081),(629,9003074083387744739430),(637,8523538457),(647,7121267455302107086888),(649,73752444949314402407039108),(653,119311441764448),(657,119311374647393),(668,139101107290176),(697,99517815881782),(705,11275149415),(706,12214337590),(709,9076770979995400216723),(718,1099004214166470700),(727,852021),(729,1031427680909017132),(730,1908863),(731,6752323573779983917158),(733,14832853088),(734,1071984266945257574),(735,1134990677504917601),(740,1099004214502015020),(745,1135012663307706413),(746,14832803936),(747,9003074083387744747622),(751,8560320698775345209508),(755,1135006066506440749),(767,1099008066819752038),(775,1031427680103088172),(776,125906228920364),(777,129205166456876),(784,116556756058153),(791,9003042540048410787884),(798,9002857884217955622956),(799,8707894651364685422636),(804,8744788135111842758700),(811,116558434058337),(818,954868686333870134),(821,9076870066881837711462),(824,1099007517063979172),(827,604184865318429912088492261508),(828,12953559084),(835,8560320693277451386924),(836,828762947690086502),(837,609136625364764877852272533606),(841,117112149655684),(851,10805780576),(859,9002970463761131929724),(863,9076870068531105128550),(864,73753182891128349166551142),(889,1108014716520284262),(903,819752450236145826),(945,604179726793211598816805068946),(964,106115691372688),(971,108314177724548),(977,106114550341785),(983,108312969625746),(986,75566866754954021261688934),(987,1098999270056067285),(1011,9224471030624857383014),(1018,3383607),(1035,8523620437),(1045,529902416081260367648156778536),(1048,89070240825416),(1050,6912925769),(1053,756693807639068712),(1055,3514721),(1068,963859390498111574),(1072,810737003167514676),(1073,864780198695960640),(1075,729666712316706840),(1076,1134996176338190460),(1086,3383679),(1260,10201342041),(1307,14362091609),(1317,3449141),(1332,852071),(1334,38388006945207401595723824),(1351,128099816112168),(1357,1098999269854716051),(1361,14362542169),(1365,1135009372758876221),(1370,1098981675520925843),(1382,959364587500781715),(1417,852023),(1440,7919640661),(1445,720951),(1457,100065759404086),(1458,3449173),(1462,5906178089),(1469,38388006873147058308923428),(1470,1711437685778645052),(1475,11363757329598632009764),(1484,1040472),(1486,843864),(1487,8560320698775009304709),(1505,6980116553),(1518,105560029175872),(1525,7932955736791659724953),(1546,968371786755522707),(1564,1031445275444158597),(1573,105561035808832),(1574,6912663593),(1582,4612100397975174750249),(1588,100066833137704),(1595,64876890890281),(1602,5704851511),(1606,9076798002144061104275),(1609,6510256183),(1624,1711437685778513980),(1627,105558821044279),(1639,11437553318590417379366),(1640,73753035317191154599231620),(1648,1053962173263806516),(1649,12544200349672429494291),(1683,1040488),(1684,11806353092076257116185),(1686,1135035763589218428),(1705,74357608907455764484284594),(1708,53332018798633),(1710,12953559221),(1711,1777791),(1717,124809067012292),(1726,1031430430157873321),(1764,64878166073417),(1766,7919689769),(1767,843817),(1783,968391031162069145),(1785,5071211541165355067697820354396340),(1790,138002401026172),(1791,7969961814379738636420),(1809,1098979476296204435),(1827,1112518865903722660),(1839,130307497607292),(1840,8523620377),(1845,1099007517265797284),(1847,100062068416566),(1848,100064081748022),(1849,106115086934070),(1850,12953501750),(1861,1031445275242553477),(1889,1098981675453816985),(1904,1031443076219551877),(1907,6510157865),(1926,1053968221517553861),(1935,1031423831544315944),(1944,11806479192865823367209),(1955,92367500353576),(1956,8523620425),(1957,15238145581817094758450),(1962,8449428533810962776118),(1970,116556152184916),(1971,100063477768246),(1993,720949),(2003,83571406872600),(2023,896319142197739652),(2026,103916398608428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481207 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x744ab83b30619 0xa40138741005e 0x8400480050dee 0x1a243b140018002) (w 0xd2c28e80d7014a 0x176400040058046 0x46ae8d7c8013 0x146c0c987b48043)) (q (w 0x9e000803d0dda 0x202014c6110001 0xf4376899105da 0x419684a9001a) (w 0xe60f68496805f 0x74202dc03306e9 0x18600081dd0dda 0x75c0b2827b062d))) (q (q (w 0xf43768209173e 0x39405380610002 0x3240a987b480c3 0x10bc21689730ae6) (w 0x75c2eb85fb0ca6 0xf43768209173e 0x1c60cc800101ca 0xf4104806f00f1)) (q (w 0x10f463480010452 0x1c42ea80c3002a 0x18600080610dda 0x9c428a8b6d0609) (w 0x16c172803300c2 0x12e025892e80b7 0x3473540218042 0x844b640618002)))) (q (q (q (w 0x34a408c880a8043 0x100c6fe80f11342 0x9ec2228a1f065a 0x17ec21789b90796) (w 0x75c376803d0412 0x13ec50f40718002 0x262403882bb0186 0x40eb86ed0bae)) (q (w 0x10f2025c0290096 0x25c15180790f6a 0xf4376800d00de 0x12c038c0010452) (w 0x25b401089b904f6 0x1474110402180b6 0x1074066810302c2 0x7e402787a30112))) (q (q (w 0x192418c823b03fa 0x8ac162862f06aa 0x1bb41048b9f03a6 0x86a025c001007a) (w 0x254c025891306ca 0x1bb42e4404b876a 0x85c670404f8002 0xc0c6a9405b843e)) (q (w 0x9cc67080af12aa 0x4b4145895d0a8a 0x12a4770832d0dda 0x422289650a3a) (w 0x3437940818012 0x1b542178ce1087a 0xa6408f8295025a 0x41ef86ed0baa))))) (q (q (q (q (w 0xdd402589530102 0x2063158b128097 0x13e4ae804f1226 0x167404b80450105) (w 0x1bb4006831d00de 0x1160008229007a 0x254c0258125009d 0x219a025c021119a)) (q (w 0xd3c02881f91c46 0x1bb41048b9f03ae 0x2322027c001007a 0x233c46c804f0102) (w 0x1b40608676809f 0x1bb41048b9f03ae 0x2162028c001007a 0x38c187851d03c2))) (q (q (w 0x1bb425a8ab503de 0x11146ae800106a2 0x12c010804f1cea 0xf7c6ae81ee8103) (w 0x8425a804f0102 0x382027c0010096 0x7b446883bf00d2 0x1c404182d905da)) (q (w 0x8a4014800d00de 0xa2446988cf01a6 0xc52034c001007a 0x18440254081805a) (w 0x2042fd40878002 0x2e7c1a981d700da 0x401e86ed0412 0x9e4055802e8103)))) (q (q (q (w 0x3b9c32e822710fa 0x3cc4536880b0e2e 0x1bdc1e583910566 0x3d1c0408359088a) (w 0xafa017ce710102 0x4bc24b83db0e1e 0x177c0f081cd0306 0xf7c040803d001a)) (q (w 0x22600086ed02c2 0x13c0348087005e 0x107a017c04b0042 0xbc4177843d04fa) (w 0x1bc03880790dc6 0x4114803d001a 0x13c034802f010f 0x222017c0210096))) (q (q (w 0x24bc4f6862b1786 0xbc4b688e90102 0xd240fa40218042 0xdd2017c0010322) (w 0x12ac074404b80fa 0x2b341548010809f 0x1b043cb86f3019e 0xc742fa843d0c7e)) (q (w 0xf4376800d012e 0x120a008c0010322 0x259427f895d0c56 0x1bb4002802f1226) (w 0x12c1ba821b0002 0x9ac4ae404b8042 0x255c00380699226 0xbd419487b480fb)))))) (q (q (q (q (q (w 0x12a406b851d1dc2 0x16c03c8083087a 0x1bb4006809700de 0x1f40008191007a) (w 0x12c4ab820f000e 0x1bb400040078042 0x16e37380008097 0x203ec6ef0001)) (q (w 0x19b4000408983ae 0x25618e8000811b 0x2052c44b0001 0x17f400040ab8b9e) (w 0x2c62fb8000815f 0x2060c5f50001 0x17c400040c3886a 0x31e2f98000818b))) (q (q (w 0x2064c1cd0001 0x76400040cd83c2 0x36e0e3800081a7 0x2a3a06ec5fb0001) (w 0x2e7c00040098012 0x3a6723800081c3 0x2075ce5f0001 0x3b8400040f79e1a)) (q (w 0x3f6668800081f3 0x2084cf1f0001 0x30e4000410f9eaa 0x46612f8000822f) (w 0x208dc1270001 0x17fc00041238d82 0x4a63078000824f 0x2006c00d0001)))) (q (q (q (w 0xf4000412b89d6 0x4be2eb8000807b 0x209bc66b0001 0x5340004139828e) (w 0x2e605c80008277 0x20a0c1ab0001 0x6ec000405580aa 0x51e0ce8000828b)) (q (w 0x2036c06d0001 0x1214000414d8bbe 0x54e0d18000829f 0x206fc0df0001) (w 0x28c0004155842a 0x55e0fd80008147 0x20acc1eb0001 0x1724000415f84ea))) (q (q (w 0x5960fa800082c7 0x20b4c1cb0001 0x59c000416b8c7e 0x5b60ee800082cf) (w 0x20b7c5b30001 0x77c000417183a6 0x1ce039800082e7 0x20bac6870001)) (q (w 0x38c0004179853a 0x5ee2ce800081c7 0x20bec6710001 0xdc0004085810a) (w 0x6067458000806f 0x20c1c2d50001 0x4f40004097812e 0x62e1538000827b))))) (q (q (q (q (w 0xd8a000c0e70001 0x4ec2a0845f019e 0x63e175807081cf 0x1fe010807f000d) (w 0x12c06180cd01b9 0x11fc0278258819b 0x16f40d38061029a 0xf402580c90406)) (q (w 0xa400682eb0322 0x1bcc1088262809f 0xd1c12b80e7087a 0x13c34981150316) (w 0x64401e800d019a 0xd140b2404f85d6 0x13c03840cd8322 0x84003807f05d6))) (q (q (w 0x12c2da80dc800f 0x13e39e815e8043 0x2d8c01285110435 0x1c600382ff1732) (w 0x86a03fc3ab000d 0x2e62038c0710b7e 0x151409680e7946e 0x1ca0afc04b16f6)) (q (w 0xa2c080825d00f6 0x147419680d1191a 0x3d409a40738096 0x2664309811301ee) (w 0x19e40af838900e6 0x86c20e84450216 0x5ac06081a902d2 0x12c04a817b02c6)))) (q (q (q (w 0x1ce16d800d007a 0x2e64012851102c1 0xbfc01e804b029a 0x9c493407b801a) (w 0x19406d819f122e 0x2a6c288862b083a 0x9428080c1022e 0x349c5cc865309ea)) (q (w 0x89c43e887516fa 0x1fa452585450fea 0x1ec0d48b8716f6 0x12c16d80730726) (w 0x3400d82ff007a 0x1c40038e73004f 0x37408c80f680cb 0x144401240718096))) (q (q (w 0x5cc349829880e7 0x27b203dc04b02d2 0x196032821b00fe 0x357c3db407f822a) (w 0x1c207ac04b01ea 0x1c601e80f50b6a 0x5c41ac800b02bd 0x1c16d80710352)) (q (w 0x3d403080f680e3 0x8601e804b0042 0x4b401a801f1361 0x2dec3f485450fea) (w 0x174c01081a9170e 0x12d416d844500e2 0x1fc00380650096 0x7e003801b1ece))))))) (q (q (q (q (q (q (w 0x86025807b02f5 0x12c030c1610299 0x1ee2da8071807a 0x194c140812b10c5) (w 0x2a6c01a8b7d00ae 0x15143fa8875022e 0x2e1c5bd87e91496 0xb6c010807b0352)) (q (w 0x861ef804b096a 0xf4025800d00c1 0x10f4087868a806b 0x4b436a84ad018a) (w 0x12c14c85d5023e 0x8401a83df007a 0x12c00f83df020e 0x7e03f800700ca))) (q (q (w 0x34b2010cf4913d9 0x1fd40b08ccf0072 0x1c40d4818d0fd2 0x16bc30d80970042) (w 0x1fc00f89891372 0x1c01e804b00ca 0x864ec8718803f 0xd6003801b8036)) (q (w 0xd601a801f04e1 0x10b446a40398e82 0x45201cc03912ea 0x9c2030c0390436) (w 0x1aa01cc0610072 0x1de4144406182aa 0x1fc1e3807f1cc2 0x1940bb803480cb)))) (q (q (q (w 0x9ec3bc89a4806b 0xf422289c70f6a 0xe44eb81550096 0xf1c01a88d512ea) (w 0xd601a803913ae 0x53201cc14b01ed 0x10f2032c1470746 0x12c01e80c10072)) (q (w 0x3e9c46440398322 0x12c0198289005e 0x46c09c402f806a 0xce0aa818b095a) (w 0x9c2035c06f029d 0x6e003802f0036 0xbc0c7818912b1 0x5dc00d88d5006a))) (q (q (w 0x9c4ac401b805e 0x275c4ba801b00a2 0x349c31589bc804f 0x9e013802f9236) (w 0x194c0c681a9025d 0x2c7a581870fd2 0x12c040895905b6 0x1c8420d84190036)) (q (w 0x9c4d2802f13ae 0x7e00f89750dee 0x3e093800f0245 0x12c00d800501cd) (w 0x1a002c01f0436 0x14136402792b2 0x13b425f812c800b 0x12c00880d70952))))) (q (q (q (q (w 0x1400d83df0322 0x37244e34005803e 0xbac4de82570c56 0x9c1a38081016a) (w 0x6c072804b000e 0x21400d40078636 0x78c10180368023 0x37fc168814d08f2)) (q (w 0x35c25484ed01f2 0x64400d804b1bde 0x3401e80970022 0xbfc6af80e7005f) (w 0x3a01ac6f7000e 0xbc21e80790d3e 0x644025803d001a 0xd400d83df0022))) (q (q (w 0x1e37b800705fe 0xf4006809700c9 0x1c00240358096 0x3f3c3da4005803e) (w 0x12c0b18044800f 0x3e422f401f800a 0x12c25581b5009e 0x1400f8270806f)) (q (w 0x6c0438026803f 0x10f2022c005004f 0x12c07086bf000e 0x11a003c03d00f2) (w 0x13c01b820708e2 0x20c00380350956 0xf4037800d00f2 0xbfc10082290096)))) (q (q (q (w 0x31c3284007804e 0x1354123814d1be6 0xa8412a82fd191a 0x10f428e84a90f6a) (w 0x25c03c80830546 0x12c01e806f001a 0xbfc00382290036 0x1e00f8005004e)) (q (w 0x107a00fc1fd026d 0xa8c0b5813d0072 0x2540bd85bd00f2 0xf4037800d012e) (w 0x1c00282290096 0x6c28e802e804f 0x1bc0068079087a 0xbfc017c229007a))) (q (q (w 0x140038027008a 0x1e1268912800b 0x12013c0610009 0x144417440358ef2) (w 0x6c040801d12ba 0x740034037800a 0x144a003c037000a 0x3e400380bd05de)) (q (w 0x147419684a90f6a 0x55400d804b007a 0x7412d4007800a 0x125a003c005000e) (w 0x1d201bc03f08a6 0xdc226403982aa 0x3404b80390ab6 0x204002803d011a)))))) (q (q (q (q (q (w 0x1e01a80070036 0x134c05f805305e9 0xf1a01ac1170096 0x12003c005000e) (w 0x117a003c00702ee 0x1f9c0ab82f70302 0x55402584ab0ab6 0x9943da40378322)) (q (w 0x6c025803d0a3a 0x1de41dd800e8037 0x554025801b087a 0x1c01b8011004e) (w 0xe7c430400f800a 0x3a008c83b1062 0x9c017800500ee 0xcc002400f800e))) (q (q (w 0x195a002c007001e 0x10a2003c0050dee 0x3e00289630a0e 0x285400dc0b3125d) (w 0x205c1d589e2804f 0x2e62007c005001e 0x35740a9402f80e6 0x3c0038817000a)) (q (w 0x1f4044812e801f 0x145a080ee8067 0x205c07740378dee 0x3d92007c005001e) (w 0x7a01cc3b5000a 0xe200fc2290486 0xdd201cc3b51682 0x26429c403f801e)))) (q (q (q (w 0x141c5a58664808b 0x1e2023c00501de 0x2a407f86a109ce 0x1340a08523007a) (w 0x1b40fc841d0146 0xcc0028353028a 0x82c01e808901ba 0x8a400f804700fa)) (q (w 0x3e01c803f001e 0xfc0028c9301dd 0x24546ac8978803f 0x1401f80ef003e) (w 0x1b2407e400f801e 0x86a00fc169013a 0x2c0794033801e 0x254c642895c8017))) (q (q (w 0x4a201cc00512c6 0x2aac079403f81da 0xed401f8c4b008f 0xc4201fc00501de) (w 0x3bc01f81250016 0x3c13880050066 0x16ec13b8ce08067 0x1360058280807f)) (q (w 0x7e002803d003d 0x247a027c6211249 0xc940124051836e 0x6c02480511f26) (w 0xcc0028039009e 0x26a419289188037 0x6c07780690016 0x9c200dc033000a))))) (q (q (q (q (w 0x2da00dc01b001e 0xa400d4025800a 0xce1c880f28053 0x9410d8029196e) (w 0x292012c00f000a 0x39d44b98033001a 0x6c002803d004a 0xf6c24d809a804b)) (q (w 0x3ac13b80d500ce 0x44c08e82c10262 0xbb407180b910d2 0x34052821d0d4e) (w 0x26e409980f30702 0x1401e80250436 0x5ba00dc01b001e 0x6c138402585e2))) (q (q (w 0x3e00783c7001e 0x3ba003c0070435 0x1bdc003801b8122 0xa61ba8007800a) (w 0x64401e824302b5 0x26403583588073 0x140148007001e 0x244a003c00704e2)) (q (w 0x1c007802318ee 0x1bdc4ae800512c6 0x126267809e8053 0x3c18d80050006) (w 0x1402440038216 0x3fa024c00f0636 0x4fc5f580110306 0x35c085834b0046)))) (q (q (q (w 0x1e24045810c8023 0x24c6718011077a 0x2d9441f81490d12 0xb7406b822710fa) (w 0x20ac437887510f2 0x3174658850f111e 0x124283854d0882 0x8c1ff80e5000a)) (q (w 0x1c8437b800f0696 0x1c001800d0726 0x8c00280270052 0x86c0148007001e) (w 0xb04430400386ea 0x184c01f82cb003e 0xcc3538381001a 0x255c01b80f3008e))) (q (q (w 0x14026800512da 0x3c00380850006 0xc11c82708023 0x3c0038085000a) (w 0x357418940038022 0x1e175807d0686 0x6a008c07d0199 0xc0078005000e)) (q (w 0x574134401b8dee 0x16dc0678205011e 0x36406480f310c6 0x3b0c22d83811aba) (w 0x6c04283470276 0xc175807d000a 0xf5c5a0401b801e 0x1407783590032)))))))) (q (q (q (q (q (q (w 0x3c0018011000e 0x2f2008c01b04e2 0x33c047843d045a 0x3401c8079083e) (w 0xbac0c8803d00de 0x21409d83470036 0x3c008845b0192 0x1de4001c00300fa)) (q (w 0x255c00e8002801b 0x140018041001a 0x2b415c828c801b 0x3b0c1e380050006) (w 0x34001805b04de 0x165ce8003801e 0x3602584ad02b1 0x1b84055863d0845))) (q (q (w 0xa007c02500fa 0x1bfc01040119b9e 0xbc73840198006 0x34406d87ae8037) (w 0xac08180eb01d2 0x1474096828b09aa 0x8bc02581510952 0x42c1aa803b0036)) (q (w 0x6602c80190006 0x6400dc6ff08e9 0xc200cc7790006 0x6401189d91f26) (w 0x2ac0b480b08033 0xc00c801a803b 0xdd400186ff1682 0x6e06d814c8033)))) (q (q (q (w 0x7e02585d50259 0x237a00cc0190435 0x2a8c0bf80150562 0xa00ac0030076) (w 0x31340014023906a 0x9e1e38a1e804b 0x357455a8109061d 0x32c014c01900fa)) (q (w 0xd44014402b8032 0x1612014c0190056 0x86c01483ff004a 0x940038018804b) (w 0x3a00cc115000f 0x135a012c0a5014e 0xc5c3aa800d018e 0x9bc0aa807d00ee))) (q (q (w 0x5600a87188053 0x8600186f90041 0x8437c80190029 0x35ac0b540158006) (w 0x39400a40198186 0x400d841c8043 0x3e42c5828b09aa 0x12c10984a90a3a)) (q (w 0x6e00180150076 0x54015c1111225 0x162c20e402f800e 0x247c0ba801d02ce) (w 0x13fc288800913ca 0xec04a84f50096 0x25400c8003002a 0x1c4d4400989ea))))) (q (q (q (q (w 0x39bc02b801a8033 0x2ec4de88a713ca 0x144427f84b5045e 0x64017891f002a) (w 0x1400487410a22 0x255a002c0031b9e 0x2600380150056 0x5400180fb12f1)) (q (w 0x5e401680dc8033 0x22411783530002 0xc00a806d01be 0x2d42c18b128003) (w 0x8400180050096 0x44002804b0002 0x4842888042800b 0x24ba00dc003000a))) (q (q (w 0x12c4f68ee70002 0x1ada00ec01b000a 0x1dc17782f10302 0x6c002804b0052) (w 0x5f407b4005803a 0xf7c025817502e2 0x35aa00dc015000a 0xf7c0be814d01ee)) (q (w 0x54002804b02c2 0x12b401a401d845e 0x12c00f82990baa 0x7e00a800507be) (w 0xa60028b7b04e1 0xb6c01480a104c1 0xa014c003000a 0xa400c862314d2)))) (q (q (q (w 0x174c34984d30a8a 0x6a406d80d30012 0xf7c117801d0036 0x54002804b02c2) (w 0x7a00cc0070006 0x6e003831b06ae 0x6c48a80230309 0x12d401d8019123e)) (q (w 0x141e380030042 0xa6200cc0031b9e 0x12c000805d001a 0x4400a8019000a) (w 0x1400380ee800b 0xb2c02a803e801b 0xf1a008c6a700be 0x3f540084019808a))) (q (q (w 0x540b9800b008e 0x18c0094011800a 0xe0439e873b0506 0x11c079824b013a) (w 0x32009c00502d2 0x6e003800317ba 0x9c200ec00b04e1 0x3734004401f81e6)) (q (w 0x2600b80030df2 0x9c4008801310c1 0x1404a801b0132 0x1400d8099003a) (w 0x4e002801e8023 0x6c04c80110bce 0x140038019000a 0x1c18889568023)))))) (q (q (q (w 0xfc09a4017801a 0x3b408981050d4e 0x1400a800b008e 0x4400b809904e2) (w 0x5c04c8009000a 0x1c00c8005001a 0x1be40014009800a 0x4606880148017)) (q (w 0x3200ac4f90019 0x2d0400640178a0e 0x1e00380f0801b 0x50a001c2910005) (w 0x140194019800a 0x643568284800b 0x3c04a8025015e 0x240b6807d014e))) (q (q (w 0x1f41068000801f 0x2c00640018012 0x3c0028271001b 0x4460a40058036) (w 0x44c00a8017004e 0x1449788690006 0xbb406c80b901c6 0x600480010016)) (w 0x1c00d800d0025 0xf1a000c00f0002 0x1001a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h74 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2481207 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3593,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4122,Z956,Z956⟩,Z1614,Z2594⟩,⟨⟨(R u71 Z327 71),Z3882,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1126,Z1957,Z2804⟩,⟨⟨(R Z594 u74 74),(R Z3970 u14 14),(R Z594 u74 74),(R Z594 u74 74)⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2231 60),(R u57 Z3011 57)⟩,⟨⟨Z797,Z4042,Z797,Z797⟩,Z1500,Z2385,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z4146,Z997,Z997⟩,(R u101 (R u65 Z1703 65) 101),Z2651⟩,⟨⟨(R u71 Z367 71),Z3909,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),(R u57 Z2067 57),(R u120 Z2889 120)⟩,⟨⟨(R Z649 u69 69),Z3988,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1363 u28 28),Z2262,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z847 65),Z4063,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1534,Z2436,Z3372⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,Z1028,Z1819,(R u101 Z2732 101)⟩,⟨⟨Z456,Z3936,Z456,Z456⟩,Z1213,Z2132,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z713 7),Z4006,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1393,(R u101 Z2322 101),Z3158⟩,⟨⟨Z887,Z4083,Z887,Z887⟩,Z1555,Z2488,Z3443⟩⟩,⟨⟨⟨Z291,Z3835,Z291,Z291⟩,Z1083,(R u101 Z1899 101),(R u120 Z2780 120)⟩,⟨⟨Z541,Z3952,Z541,Z541⟩,(R u57 Z1245 57),Z2193,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z751 71),Z4024,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1470,Z2366,(R Z3236 u64 64)⟩,⟨⟨Z910,(R Z4104 u100 100),Z910,Z910⟩,Z1584,Z2554,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,Z4130,Z966,Z966⟩,(R (R Z1632 u28 28) u64 64),Z2626⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3896,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),(R Z2831 u56 56)⟩,⟨⟨(R Z598 u74 74),(R Z3974 u14 14),(R Z598 u74 74),(R Z598 u74 74)⟩,Z1316,Z2236,(R u121 Z3036 121)⟩,⟨⟨Z801,Z4048,Z801,Z801⟩,Z1507,Z2404,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z4152,Z1002,Z1002⟩,Z1732,(R u60 Z2662 60)⟩,⟨⟨Z387,(R Z3916 u100 100),Z387,Z387⟩,(R u71 Z1174 71),(R u121 Z2093 121),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z682,Z3992,Z682,Z682⟩,Z1369,(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z864,(R Z4067 u100 100),Z864,Z864⟩,Z1538,(R Z2458 u64 64),Z3384⟩⟩,⟨⟨⟨Z178,Z3780,Z178,Z178⟩,Z1051,Z1837,(R u101 Z2740 101)⟩,⟨⟨Z515,Z3940,Z515,Z515⟩,(R u120 Z1221 120),Z2144,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z720 7),Z4010,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1425,Z2332,(R Z3183 u58 58)⟩,⟨⟨Z895,Z4088,Z895,Z895⟩,Z1559,Z2511,Z3473⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1103,(R u37 Z1910 37),Z2786⟩,⟨⟨Z553,Z3958,Z553,Z553⟩,(R u57 Z1253 57),Z2217,(R u121 Z2978 121)⟩,⟨⟨Z775,Z4028,Z775,Z775⟩,Z1478,Z2370,Z3253⟩,⟨⟨Z914,(R Z4108 u100 100),Z914,Z914⟩,Z1589,(R Z2565 u58 58),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z4134,Z974,Z974⟩,(R u128 Z1647 128),Z2642⟩,⟨⟨(R u7 Z342 7),Z3900,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1143 7),Z2011,(R u120 Z2837 120)⟩,⟨⟨Z628,Z3980,Z628,Z628⟩,Z1336,(R u60 Z2240 60),(R u121 Z3040 121)⟩,⟨⟨Z809,(R Z4053 u100 100),Z809,Z809⟩,Z1515,Z2414,Z3327⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3739,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1017,Z4160,Z1017,Z1017⟩,Z1756,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z424 65),Z3922,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1187,(R u121 Z2106 121),(R u120 Z2908 120)⟩,⟨⟨(R Z699 u74 74),Z3998,(R Z699 u74 74),(R Z699 u74 74)⟩,Z1381,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z871,Z4071,Z871,Z871⟩,Z1543,(R u128 Z2464 128),Z3422⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3810,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1064,(R u37 (R Z1888 u5 5) 37),Z2748⟩,⟨⟨Z523,Z3944,Z523,Z523⟩,Z1225,(R Z2165 u74 74),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z736 71),Z4016,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1432,Z2346,(R u128 Z3198 128)⟩,⟨⟨Z902,Z4092,Z902,Z902⟩,Z1566,(R u121 Z2525 121),Z3505⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1109,(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨(R Z571 u28 28),(R Z3962 u14 14),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1271 121),Z2221,(R u121 Z2982 121)⟩,⟨⟨(R Z780 u14 14),Z4034,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1489,Z2374,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z926,Z4114,Z926,Z926⟩,Z1594,Z2583,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z4140,Z986,Z986⟩,(R u37 (R u1 Z1677 1) 37),Z2646⟩,⟨⟨(R u71 Z362 71),Z3904,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R u120 Z2053 120),Z2845⟩,⟨⟨Z637,Z3984,Z637,Z637⟩,(R Z1340 u74 74),Z2245,(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z833,Z4057,Z833,Z833⟩,Z1529,Z2430,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3755,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1021,(R Z1760 u100 100),(R u37 Z2706 37)⟩,⟨⟨Z444,Z3927,Z444,Z444⟩,(R Z1205 u56 56),Z2121,(R u57 Z2922 57)⟩,⟨⟨(R Z703 u74 74),Z4002,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1389,(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨⟨Z879,Z4077,Z879,Z879⟩,Z1550,(R u128 Z2475 128),Z3433⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,(R Z1073 u69 69),(R u101 Z1892 101),Z2770⟩,⟨⟨Z531,(R Z3948 u100 100),Z531,Z531⟩,Z1235,(R Z2169 u74 74),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z745 71),Z4020,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1445 u124 124),Z2359,(R Z3232 u64 64)⟩,⟨⟨Z906,Z4100,Z906,Z906⟩,Z1579,Z2541,Z3515⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1121,(R u101 Z1938 101),Z2796⟩,⟨⟨Z579,(R Z3966 u14 14),Z579,Z579⟩,(R u121 Z1279 121),(R u60 Z2226 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z790,(R Z4038 u100 100),Z790,Z790⟩,Z1496,Z2379,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z947,Z4118,Z947,Z947⟩,Z1603,Z2590,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,Z4123,Z958,Z958⟩,(R Z1627 u28 28),Z2601⟩,⟨⟨(R u71 Z328 71),Z3883,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),Z2806⟩,⟨⟨(R Z595 u74 74),(R Z3971 u14 14),(R Z595 u74 74),(R Z595 u74 74)⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2233 60),(R u57 Z3012 57)⟩,⟨⟨Z798,Z4043,Z798,Z798⟩,Z1501,Z2388,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3699,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z4147,Z999,Z999⟩,(R u101 (R u65 Z1704 65) 101),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z368 71),Z3910,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),(R u57 Z2070 57),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R Z651 u69 69),Z3989,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1364 u28 28),(R (R Z2270 u100 100) u124 124),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z849 65),Z4064,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1535,Z2442,Z3373⟩⟩,⟨⟨⟨Z155,Z3769,Z155,Z155⟩,Z1032,Z1820,(R u101 Z2734 101)⟩,⟨⟨Z460,Z3937,Z460,Z460⟩,(R u120 Z1215 120),(R Z2138 u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z714 7),Z4007,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1421,Z2325,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z891,Z4085,Z891,Z891⟩,Z1556,(R u57 Z2490 57),Z3449⟩⟩,⟨⟨⟨Z293,Z3837,Z293,Z293⟩,Z1089,(R u101 Z1901 101),(R u120 Z2781 120)⟩,⟨⟨Z545,Z3953,Z545,Z545⟩,(R u57 Z1248 57),Z2201,(R u121 Z2944 121)⟩,⟨⟨Z758,Z4025,Z758,Z758⟩,Z1471,Z2367,(R u128 Z3240 128)⟩,⟨⟨Z911,(R Z4105 u100 100),Z911,Z911⟩,Z1585,Z2557,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z4131,Z969,Z969⟩,(R u128 Z1636 128),Z2630⟩,⟨⟨Z334,(R Z3897 u14 14),Z334,Z334⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z599,(R Z3975 u14 14),Z599,Z599⟩,Z1319,(R u60 Z2237 60),(R u121 Z3037 121)⟩,⟨⟨Z802,Z4049,Z802,Z802⟩,Z1509,Z2408,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z4153,Z1004,Z1004⟩,Z1734,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z389 1),Z3919,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),(R u121 Z2096 121),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z687,Z3993,Z687,Z687⟩,Z1372,(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨⟨Z865,Z4068,Z865,Z865⟩,Z1539,(R Z2459 u64 64),Z3385⟩⟩,⟨⟨⟨Z179,Z3783,Z179,Z179⟩,Z1054,(R u37 Z1873 37),(R u101 Z2742 101)⟩,⟨⟨Z519,Z3941,Z519,Z519⟩,Z1222,Z2148,(R u121 Z2932 121)⟩,⟨⟨(R u7 Z722 7),Z4011,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1426,Z2335,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z897,Z4089,Z897,Z897⟩,Z1560,(R u121 Z2516 121),Z3481⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1105,(R u37 Z1911 37),Z2788⟩,⟨⟨Z559,Z3959,Z559,Z559⟩,(R u121 Z1265 121),Z2218,(R u121 Z2979 121)⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,Z1479,Z2371,Z3263⟩,⟨⟨Z916,(R Z4109 u100 100),Z916,Z916⟩,Z1590,(R Z2566 u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4135,Z977,Z977⟩,(R u128 Z1650 128),Z2643⟩,⟨⟨(R u7 Z343 7),Z3901,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),(R Z2034 u56 56),(R u120 Z2839 120)⟩,⟨⟨Z631,Z3981,Z631,Z631⟩,(R Z1337 u74 74),Z2241,(R u121 Z3041 121)⟩,⟨⟨(R u1 Z814 1),Z4054,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1518,Z2420,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3745,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1018,Z4161,Z1018,Z1018⟩,Z1757,(R u120 Z2686 120)⟩,⟨⟨(R u65 Z427 65),Z3924,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1193,(R u121 Z2109 121),(R u57 Z2919 57)⟩,⟨⟨(R Z700 u74 74),Z3999,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1384,(R u101 Z2307 101),(R u121 Z3138 121)⟩,⟨⟨Z873,Z4072,Z873,Z873⟩,Z1544,Z2465,Z3425⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3820,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1067,(R u101 Z1889 101),Z2753⟩,⟨⟨Z525,Z3945,Z525,Z525⟩,(R u120 Z1226 120),(R Z2166 u74 74),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z739 71),Z4017,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1434,(R Z2351 u14 14),(R u128 Z3199 128)⟩,⟨⟨Z903,Z4093,Z903,Z903⟩,Z1568,(R u121 Z2529 121),Z3506⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1112,(R u101 Z1933 101),(R u120 Z2793 120)⟩,⟨⟨(R Z572 u28 28),(R Z3963 u14 14),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1274 121),Z2222,(R Z2998 u124 124)⟩,⟨⟨Z785,Z4035,Z785,Z785⟩,Z1490,Z2375,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z940,Z4115,Z940,Z940⟩,Z1595,Z2586,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z4141,Z989,Z989⟩,(R u37 (R u1 Z1678 1) 37),Z2647⟩,⟨⟨(R u71 Z363 71),Z3905,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1161 71),(R u120 Z2057 120),Z2847⟩,⟨⟨Z638,Z3985,Z638,Z638⟩,Z1341,Z2250,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u65 Z840 65),Z4058,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1531,Z2432,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,(R Z1761 u100 100),(R u37 Z2710 37)⟩,⟨⟨Z450,Z3928,Z450,Z450⟩,Z1209,Z2124,(R u57 Z2923 57)⟩,⟨⟨(R Z704 u74 74),Z4003,(R Z704 u74 74),(R Z704 u74 74)⟩,Z1390,(R u101 Z2316 101),(R u121 Z3149 121)⟩,⟨⟨Z881,Z4078,Z881,Z881⟩,Z1551,(R u128 Z2478 128),Z3434⟩⟩,⟨⟨⟨Z287,Z3825,Z287,Z287⟩,(R Z1075 u69 69),(R u101 Z1895 101),Z2771⟩,⟨⟨Z535,Z3949,Z535,Z535⟩,(R u57 Z1239 57),Z2170,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z746 71),Z4021,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1446 u124 124),Z2361,(R Z3233 u64 64)⟩,⟨⟨Z907,Z4101,Z907,Z907⟩,Z1580,Z2542,Z3524⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1123,(R u101 Z1939 101),Z2797⟩,⟨⟨Z581,(R Z3967 u14 14),Z581,Z581⟩,(R u121 Z1280 121),Z2227,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z791,Z4039,Z791,Z791⟩,Z1497,Z2380,(R u128 Z3306 128)⟩,⟨⟨Z948,Z4119,Z948,Z948⟩,Z1604,Z2591,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z4128,Z961,Z961⟩,(R (R Z1628 u28 28) u64 64),Z2607⟩,⟨⟨(R u71 Z330 71),Z3886,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u37 (R u7 Z1973 7) 37),Z2817⟩,⟨⟨(R Z596 u74 74),(R Z3972 u14 14),(R Z596 u74 74),(R Z596 u74 74)⟩,(R (R Z1312 u28 28) u58 58),Z2234,(R u57 Z3013 57)⟩,⟨⟨Z799,Z4044,Z799,Z799⟩,Z1502,Z2392,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,Z4148,Z1000,Z1000⟩,Z1712,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z369 71),Z3914,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z680,Z3990,Z680,Z680⟩,(R Z1365 u28 28),(R (R Z2274 u100 100) u124 124),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z851 65),Z4065,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1536,Z2448,Z3380⟩⟩,⟨⟨⟨Z158,Z3776,Z158,Z158⟩,(R Z1046 u5 5),Z1830,(R u101 Z2736 101)⟩,⟨⟨(R Z462 u14 14),Z3938,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1219,(R Z2140 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z716 7),Z4008,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1422,Z2329,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z892,Z4086,Z892,Z892⟩,Z1557,(R u57 Z2499 57),Z3469⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3841,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1097,(R u101 (R Z1904 u69 69) 101),(R u120 Z2783 120)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,(R u57 Z1250 57),Z2203,(R u121 Z2945 121)⟩,⟨⟨Z764,Z4026,Z764,Z764⟩,Z1473,Z2368,(R u128 Z3241 128)⟩,⟨⟨Z912,(R Z4106 u100 100),Z912,Z912⟩,Z1586,(R Z2562 u58 58),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,Z4132,Z970,Z970⟩,(R u128 Z1641 128),Z2639⟩,⟨⟨(R u7 Z339 7),(R Z3898 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z3978 u14 14),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1325,Z2238,(R u121 Z3038 121)⟩,⟨⟨Z803,Z4050,Z803,Z803⟩,Z1511,Z2409,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z4156,Z1009,Z1009⟩,Z1735,(R u120 Z2674 120)⟩,⟨⟨(R u1 Z398 1),Z3920,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,(R u121 Z2100 121),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z688,Z3994,Z688,Z688⟩,Z1373,(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨⟨Z866,Z4069,Z866,Z866⟩,Z1540,(R Z2460 u64 64),Z3386⟩⟩,⟨⟨⟨Z181,Z3784,Z181,Z181⟩,Z1058,(R u37 Z1879 37),(R u101 Z2745 101)⟩,⟨⟨Z520,Z3942,Z520,Z520⟩,(R u120 Z1223 120),Z2154,(R u121 Z2933 121)⟩,⟨⟨(R u7 Z725 7),Z4012,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1428,Z2341,(R u128 Z3186 128)⟩,⟨⟨Z899,Z4090,Z899,Z899⟩,Z1562,(R u121 Z2519 121),Z3488⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1107,(R u37 Z1912 37),(R u120 Z2790 120)⟩,⟨⟨(R Z569 u28 28),(R Z3960 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1268 121),Z2219,(R u121 Z2980 121)⟩,⟨⟨Z778,Z4032,Z778,Z778⟩,Z1485,Z2372,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z917,(R Z4112 u100 100),Z917,Z917⟩,Z1591,(R Z2567 u58 58),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z980,Z4138,Z980,Z980⟩,Z1653,Z2644⟩,⟨⟨(R u7 Z344 7),Z3902,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),(R u120 Z2051 120),(R u120 Z2841 120)⟩,⟨⟨Z632,Z3982,Z632,Z632⟩,(R Z1338 u74 74),(R u60 Z2242 60),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z817 1),Z4055,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1527,Z2427,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3746,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z4167,Z1019,Z1019⟩,Z1758,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R Z436 u74 74),Z3925,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1196,Z2117,(R u57 Z2920 57)⟩,⟨⟨(R Z701 u74 74),Z4000,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1386,(R u101 Z2310 101),(R u121 Z3142 121)⟩,⟨⟨Z875,Z4073,Z875,Z875⟩,Z1545,(R u128 Z2467 128),Z3427⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3821,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1070 u69 69),(R u101 Z1890 101),Z2758⟩,⟨⟨Z526,Z3946,Z526,Z526⟩,(R u120 Z1227 120),(R Z2167 u74 74),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z740 71),Z4018,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1437,(R Z2354 u14 14),Z3209⟩,⟨⟨Z904,Z4094,Z904,Z904⟩,Z1569,(R u121 Z2532 121),Z3509⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3876,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1113,(R u101 Z1936 101),(R u120 Z2794 120)⟩,⟨⟨Z577,(R Z3964 u14 14),Z577,Z577⟩,(R u121 Z1276 121),Z2223,Z2999⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,Z1494,Z2376,(R u128 Z3300 128)⟩,⟨⟨Z942,Z4116,Z942,Z942⟩,Z1597,Z2588,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z991 u28 28),Z4142,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z365 71),Z3906,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),(R Z2059 u100 100),Z2850⟩,⟨⟨Z644,Z3986,Z644,Z644⟩,Z1352,Z2253,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u65 Z843 65),Z4059,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1532,Z2433,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,(R Z1813 u100 100),(R u37 Z2716 37)⟩,⟨⟨Z454,Z3929,Z454,Z454⟩,Z1210,Z2128,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z707 7),Z4004,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1391,(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨⟨Z882,(R Z4079 u100 100),Z882,Z882⟩,Z1553,(R u128 Z2480 128),Z3437⟩⟩,⟨⟨⟨Z288,Z3830,Z288,Z288⟩,Z1076,(R u101 Z1896 101),Z2773⟩,⟨⟨Z538,Z3950,Z538,Z538⟩,(R u57 Z1242 57),Z2177,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z748 71),(R Z4022 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1447,Z2362,(R Z3234 u64 64)⟩,⟨⟨Z908,Z4102,Z908,Z908⟩,Z1581,Z2545,Z3528⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1124,(R u101 Z1940 101),Z2798⟩,⟨⟨Z591,(R (R Z3968 u14 14) u100 100),Z591,Z591⟩,Z1282,Z2228,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z795,Z4040,Z795,Z795⟩,Z1498,Z2381,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z950,Z4120,Z950,Z950⟩,Z1605,Z2592,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,Z4129,Z964,Z964⟩,(R (R Z1629 u28 28) u64 64),Z2618⟩,⟨⟨(R u71 Z332 71),Z3895,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,(R u37 (R u7 Z1974 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z597,(R Z3973 u14 14),Z597,Z597⟩,(R (R Z1314 u28 28) u58 58),(R u60 Z2235 60),(R u57 Z3014 57)⟩,⟨⟨Z800,Z4045,Z800,Z800⟩,Z1504,Z2394,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,Z4151,Z1001,Z1001⟩,Z1726,(R u60 Z2661 60)⟩,⟨⟨Z386,(R Z3915 u100 100),Z386,Z386⟩,(R u71 Z1172 71),Z2086,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z681,Z3991,Z681,Z681⟩,(R Z1366 u28 28),Z2276,(R u57 Z3112 57)⟩,⟨⟨Z859,Z4066,Z859,Z859⟩,Z1537,(R Z2456 u64 64),Z3382⟩⟩,⟨⟨⟨Z164,Z3778,Z164,Z164⟩,Z1050,Z1834,(R u101 Z2738 101)⟩,⟨⟨Z493,(R Z3939 u14 14),Z493,Z493⟩,Z1220,(R Z2141 u58 58),(R u121 Z2930 121)⟩,⟨⟨(R u7 Z719 7),Z4009,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1423,Z2330,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z894,Z4087,Z894,Z894⟩,Z1558,(R u57 Z2503 57),Z3472⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1101,(R u37 Z1906 37),Z2784⟩,⟨⟨Z550,Z3955,Z550,Z550⟩,(R u57 Z1251 57),Z2205,(R u121 Z2977 121)⟩,⟨⟨Z768,Z4027,Z768,Z768⟩,Z1474,Z2369,(R u128 Z3247 128)⟩,⟨⟨Z913,(R Z4107 u100 100),Z913,Z913⟩,Z1588,(R Z2563 u58 58),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z4133,Z971,Z971⟩,(R u128 Z1642 128),Z2641⟩,⟨⟨(R u7 Z340 7),Z3899,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z626,(R Z3979 u14 14),Z626,Z626⟩,(R Z1335 u74 74),(R u60 Z2239 60),(R u121 Z3039 121)⟩,⟨⟨Z808,Z4052,Z808,Z808⟩,Z1513,Z2411,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1012,Z4157,Z1012,Z1012⟩,Z1755,Z2677⟩,⟨⟨(R u1 Z405 1),Z3921,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1184,(R u121 Z2102 121),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z694,Z3997,Z694,Z694⟩,Z1374,Z2299,(R u121 Z3136 121)⟩,⟨⟨Z869,Z4070,Z869,Z869⟩,Z1542,(R Z2461 u64 64),Z3412⟩⟩,⟨⟨⟨Z184,Z3801,Z184,Z184⟩,Z1060,(R u37 Z1880 37),(R u101 Z2746 101)⟩,⟨⟨Z522,Z3943,Z522,Z522⟩,(R u120 Z1224 120),Z2164,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z733 71),Z4015,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1431,Z2343,(R u128 Z3187 128)⟩,⟨⟨Z901,Z4091,Z901,Z901⟩,Z1563,(R u121 Z2523 121),Z3501⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3873,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1108,(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R Z570 u28 28),(R Z3961 u14 14),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1270 121),Z2220,(R u121 Z2981 121)⟩,⟨⟨(R Z779 u14 14),Z4033,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1487,Z2373,(R u128 Z3293 128)⟩,⟨⟨Z922,(R Z4113 u100 100),Z922,Z922⟩,Z1592,Z2577,Z3568⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z983,Z4139,Z983,Z983⟩,(R u37 (R u1 Z1666 1) 37),Z2645⟩,⟨⟨(R u71 Z361 71),Z3903,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2052,Z2843⟩,⟨⟨Z635,Z3983,Z635,Z635⟩,(R Z1339 u74 74),(R u60 Z2243 60),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u1 Z823 1),Z4056,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1528,Z2429,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,(R Z1759 u100 100),(R u37 Z2703 37)⟩,⟨⟨Z443,Z3926,Z443,Z443⟩,Z1199,Z2118,(R u57 Z2921 57)⟩,⟨⟨Z702,Z4001,Z702,Z702⟩,Z1388,(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨Z877,Z4074,Z877,Z877⟩,Z1546,(R u128 Z2473 128),Z3428⟩⟩,⟨⟨⟨Z284,Z3822,Z284,Z284⟩,(R Z1072 u69 69),(R u101 Z1891 101),Z2762⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,Z1229,(R Z2168 u74 74),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z742 71),Z4019,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1442 u124 124),Z2356,Z3211⟩,⟨⟨Z905,Z4099,Z905,Z905⟩,Z1572,Z2537,Z3510⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3877,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1114,(R u101 Z1937 101),(R u120 Z2795 120)⟩,⟨⟨Z578,(R Z3965 u14 14),Z578,Z578⟩,(R u121 Z1277 121),Z2224,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z788,Z4037,Z788,Z788⟩,Z1495,Z2378,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z945,Z4117,Z945,Z945⟩,Z1598,Z2589,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z992 u28 28),Z4145,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 (R u65 Z1698 65) 101),Z2650⟩,⟨⟨(R u71 Z366 71),Z3908,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2064,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R Z647 u69 69),(R Z3987 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1362 u28 28),Z2256,Z3105⟩,⟨⟨(R u65 Z845 65),Z4060,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1533,Z2435,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1025,(R Z1814 u100 100),Z2722⟩,⟨⟨Z455,Z3930,Z455,Z455⟩,(R u120 Z1212 120),Z2130,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z710 7),(R Z4005 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1392,(R u101 Z2320 101),Z3155⟩,⟨⟨Z884,(R Z4080 u100 100),Z884,Z884⟩,Z1554,Z2483,Z3439⟩⟩,⟨⟨⟨Z290,Z3833,Z290,Z290⟩,Z1080,(R u101 Z1898 101),(R Z2776 u56 56)⟩,⟨⟨Z540,Z3951,Z540,Z540⟩,(R u57 Z1244 57),Z2191,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z749 71),Z4023,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1469,Z2365,(R Z3235 u64 64)⟩,⟨⟨Z909,(R Z4103 u100 100),Z909,Z909⟩,Z1582,Z2553,Z3534⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1125,(R u101 Z1941 101),Z2799⟩,⟨⟨(R Z593 u74 74),(R Z3969 u14 14),(R Z593 u74 74),(R Z593 u74 74)⟩,Z1288,(R u60 Z2229 60),(R u57 Z3010 57)⟩,⟨⟨Z796,Z4041,Z796,Z796⟩,Z1499,Z2382,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z952,Z4121,Z952,Z952⟩,Z1606,Z2593,Z3591⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
