import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2373496 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033663584) (lf 155653) (lf 155653)) (lf 29140078338083) (lf 745549) (lf 2056439)) (node (node (lf 112710479093893) (lf 12214796342) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 14698586323) (lf 572024230804963390)) (node (node (lf 86321931657349) (lf 983119) (lf 86321931657349) (lf 86321931657349)) (lf 279253416822489110) (lf 68725987057749) (lf 3211559)) (node (lf 2214846491) (lf 69823216705583) (lf 1630375) (lf 11543085063))) (node (node (node (lf 1089541) (lf 14362001448) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 1053962173398220994) (lf 8121147447)) (node (node (lf 1302663) (lf 12885450816) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 121510330785989) (lf 141304291885248)) (node (node (lf 47832446984211) (lf 139652339056726) (lf 47832446984211) (lf 47832446984211)) (lf 105565532897460) (lf 139103322218653) (lf 3342661)) (node (lf 14966579355) (lf 140200551866543) (lf 1941613) (lf 1695751))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (lf 1400875) (lf 1695823) (lf 8523833451)) (node (node (lf 10805715081) (lf 1597519) (lf 10805715081) (lf 10805715081)) (lf 3557187619) (lf 9076798002144061571270) (lf 3326217)) (node (lf 18143619768341) (lf 12953542813) (lf 123710025195735) (lf 3178845)) (node (lf 123705863954589) (lf 1597507) (lf 139104127393965) (lf 17046757502))) (node (node (node (lf 40134925950981) (lf 123157382692916) (lf 40134925950981) (lf 40134925950981)) (lf 59926672416811) (lf 62127843385361) (lf 68727732019293)) (node (node (lf 1220629) (lf 647240) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 6241869851) (lf 3227927)) (node (lf 7969822190145161576596) (lf 16980025501) (lf 53332488618016) (lf 3309933)) (node (lf 2885984291) (lf 954875284410613892) (lf 508967238280806448) (lf 10201530392)))) (node (node (node (node (lf 548883) (lf 17046929534) (lf 548883) (lf 548883)) (lf 29140078338053) (lf 745539) (lf 2056371)) (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 12819226795) (lf 14698569875) (lf 141304358887615)) (node (node (lf 117108257235077) (lf 17046683727) (lf 117108257235077) (lf 117108257235077)) (lf 531458844581478422) (lf 12839492374438441861196) (lf 3195179)) (node (lf 2080595991) (lf 96111964126363120197550110) (lf 7449976939) (lf 12214255623))) (node (node (node (lf 4630585349) (lf 16912449576) (lf 4630585349) (lf 4630585349)) (lf 100617059360931) (lf 7315529805) (lf 13798732086666477617206)) (node (node (lf 1695919) (lf 13893107776) (lf 1695919) (lf 1695919)) (lf 35737416572945) (lf 8117540287063797563540) (lf 3187075)) (node (node (lf 100615582834835) (lf 139653010145376) (lf 100615582834835) (lf 100615582834835)) (lf 279255615845777434) (lf 9298167940976811344076) (lf 3293511)) (node (lf 1318945) (lf 7084410014100092207262) (lf 68727060930637) (lf 14228185172))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 10994736881380318601250) (lf 909391) (lf 8255135803)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 9076798002144061472918) (lf 3326221)) (node (lf 17593863946260) (lf 16980074677) (lf 140202833862815) (lf 3342685)) (node (lf 88521223381137) (lf 811075) (lf 69826572574767) (lf 98966247473176))) (node (node (node (lf 79790579942186610048679940) (lf 139650057355316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 486415151055323172) (lf 123709085556881) (lf 8389492828)) (node (node (lf 29138736029701) (lf 917576) (lf 29138736029701) (lf 29138736029701)) (lf 29140413874196) (lf 16846135515) (lf 3244315)) (node (lf 1269787) (lf 35738356244535) (lf 9445746397716005191888) (lf 3309935)) (node (lf 6644097059) (lf 963883583311200390) (lf 974947) (lf 11544002604)))) (node (node (node (node (lf 1335429) (lf 12482723880) (lf 1335429) (lf 1335429)) (lf 12148056227) (lf 1679555) (lf 16980549845)) (node (node (lf 385031) (lf 13893058618) (lf 385031) (lf 385031)) (lf 1450033) (lf 51132995510293) (lf 9445881521099733975230)) (node (node (lf 117110136348821) (lf 14227996756) (lf 117110136348821) (lf 117110136348821)) (lf 9076653869361651925142) (lf 123709890977949) (lf 3178801)) (node (lf 6375596055) (lf 140200686117051) (lf 7449960547) (lf 12885426183))) (node (node (node (lf 4630683653) (lf 102266124582956) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 6241755149) (lf 2023639)) (node (node (lf 2214731785) (lf 12885819456) (lf 2214731785) (lf 2214731785)) (lf 91880723694654925561987088) (lf 9003002018649834291348) (lf 3260675)) (node (node (lf 118209782161559) (lf 16912449656) (lf 118209782161559) (lf 118209782161559)) (lf 549471593488007194) (lf 69825498701911) (lf 3244363)) (node (lf 35736342700049) (lf 4362584112) (lf 13429734148749316948012) (lf 15033491552))) (node (node (node (lf 581639) (lf 105565196386356) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 1958095) (lf 16980598971)) (node (node (lf 1812127763) (lf 917571) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 123709622509721) (lf 3260687)) (node (lf 88520954929301) (lf 12953493677) (lf 9371954918371161129118) (lf 3318163)) (node (lf 123708011454621) (lf 1613893) (lf 17114718383) (lf 10201096216))) (node (node (node (lf 79174032212100) (lf 13087719478) (lf 79174032212100) (lf 79174032212100)) (lf 8707655931444491223180) (lf 5839167571) (lf 16980484317)) (node (node (lf 10182981044251920580612) (lf 14227767375) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12148170917) (lf 14698569883) (lf 3211553)) (node (lf 120409073885339) (lf 35738356211759) (lf 9445746397715736690848) (lf 3187075)) (node (lf 11476967587) (lf 44535120437257) (lf 1007667) (lf 12886179904)))) (node (node (node (node (lf 1335443) (lf 589864) (lf 1335443) (lf 1335443)) (lf 12148056197) (lf 1925327) (lf 16443416757)) (node (node (lf 1187975) (lf 12483166266) (lf 1187975) (lf 1187975)) (lf 62125695688745) (lf 414377900465750036) (lf 141304359002337)) (node (node (lf 30238247673875) (lf 123159664394326) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719541) (lf 139103322218709) (lf 3350935)) (node (lf 12819112095) (lf 140200686117039) (lf 16040960235) (lf 1597575))) (node (node (node (lf 11074084997) (lf 11543314476) (lf 11074084997) (lf 11074084997)) (lf 26391030841380) (lf 13758931085) (lf 8523849851)) (node (node (lf 5436088337) (lf 589891) (lf 5436088337) (lf 5436088337)) (lf 105564995960976) (lf 531472590289027094) (lf 3350935)) (node (lf 7895918115861830975622) (lf 12550824091) (lf 69825364451359) (lf 3178833)) (node (lf 10625612834976808763408) (lf 12953575609) (lf 139104127639725) (lf 1106040))) (node (node (node (lf 1630343) (lf 12080242740) (lf 1630343) (lf 1630343)) (lf 1053944579064430763) (lf 62128917192781) (lf 16846250171)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 123159866671256) (lf 3227925)) (node (lf 119309428007063) (lf 16980123821) (lf 53332555735073) (lf 3309923)) (node (lf 123708011454609) (lf 11953868503918561476612) (lf 62129722499121) (lf 116558433779736))) (node (node (node (lf 86321394720901) (lf 116560447045686) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 5839151123) (lf 69826975096895)) (node (node (lf 117108257235091) (lf 15033172047) (lf 117108257235091) (lf 117108257235091)) (lf 9002839869819446395028) (lf 53332555817045) (lf 3178789)) (node (lf 10537361549) (lf 69823350956063) (lf 1613989) (lf 1277959)) (node (lf 801734203301724323) (lf 43985364631560) (lf 2023669) (lf 1278031))))) (node (node (node (node (node (lf 286725) (lf 1278064) (lf 286725) (lf 286725)) (lf 29140078370853) (lf 876621) (lf 2023635)) (node (node (lf 918820095555379332) (lf 138550679928886) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 14295916691) (lf 572024230268092478)) (node (node (lf 99516339658901) (lf 1695864) (lf 99516339658901) (lf 99516339658901)) (lf 531458844581576742) (lf 68725987057741) (lf 3227943)) (node (lf 2214846487) (lf 69823216705567) (lf 16040648871) (lf 11543830572))) (node (node (node (lf 872488965) (lf 15033172008) (lf 872488965) (lf 872488965)) (lf 30239724216359) (lf 1679437) (lf 8523800663)) (node (node (lf 1433735) (lf 13087801408) (lf 1433735) (lf 1433735)) (lf 35737416605713) (lf 121510599237829) (lf 141304291655872)) (node (node (lf 47832447049751) (lf 15033303136) (lf 47832447049751) (lf 47832447049751)) (lf 105565532897432) (lf 139103053717709) (lf 3211591)) (node (lf 12819095703) (lf 140200551866527) (lf 68727060930667) (lf 1105999))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 32438613270563) (lf 663631) (lf 8523833435)) (node (node (lf 11879456905) (lf 1695939) (lf 11879456905) (lf 11879456905)) (lf 3557187603) (lf 8191327264458147414166) (lf 3178765)) (node (lf 13745439023113) (lf 16980123835) (lf 140202833862875) (lf 3195229)) (node (lf 106113677910169) (lf 565315) (lf 1135037413930401964) (lf 10470227992))) (node (node (node (lf 22541666230281) (lf 12080513076) (lf 22541666230281) (lf 22541666230281)) (lf 59926403964965) (lf 62128917192721) (lf 68727664902236)) (node (node (lf 29138736029715) (lf 14227767368) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 8255168603) (lf 3277079)) (node (lf 7969822186296669536392) (lf 16979959965) (lf 141302345490653) (lf 3211631)) (node (lf 3422855203) (lf 1630279) (lf 62129789599792) (lf 138548666662936)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543085096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773096719422698307588) (lf 876635) (lf 1728691)) (node (node (lf 385041) (lf 13087752250) (lf 385041) (lf 385041)) (lf 16040452267) (lf 8043744303020015894674) (lf 140204578693311)) (node (node (lf 117110136316053) (lf 17047347326) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091751) (lf 12839492372788973043788) (lf 3244331)) (node (lf 4228112411) (lf 96114251527134608856825886) (lf 7315742819) (lf 12214919222))) (node (node (node (lf 1409392645) (lf 17046683688) (lf 1409392645) (lf 1409392645)) (lf 12282290339) (lf 6241755205) (lf 2089207)) (node (node (lf 927837191354318982) (lf 116561118134336) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 118207768879251) (lf 983152) (lf 118207768879251) (lf 118207768879251)) (lf 549473243359494186) (lf 1826911) (lf 3342663)) (node (lf 35736342749209) (lf 9371810785588751483038) (lf 68727060930605) (lf 14362001415))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 96218878664867) (lf 1712335) (lf 17114833147)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 9076798001593970114710) (lf 3162383)) (node (lf 13745371906056) (lf 12550774941) (lf 140202699612375) (lf 3211615)) (node (lf 106113677893785) (lf 1614019) (lf 13503521126143666798638) (lf 100065759117336))) (node (node (node (lf 79791760533807327459983364) (lf 102266795671606) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 486415151055323148) (lf 114912791199888) (lf 17249050875)) (node (node (lf 46730922074117) (lf 983112) (lf 46730922074117) (lf 46730922074117)) (lf 29140413874196) (lf 14967070931) (lf 3277083)) (node (lf 50031738707987) (lf 35738356244527) (lf 8302034753247350751392) (lf 3342703)) (node (lf 6644129827) (lf 44535120453701) (lf 974931) (lf 12080873524)))) (node (node (node (node (lf 1597573) (lf 12885426216) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 1794253) (lf 16980549813)) (node (node (lf 647199) (lf 116560715481146) (lf 647199) (lf 647199)) (lf 26941189365801) (lf 50583239802948) (lf 9445881521099197104318)) (node (node (lf 117110136283269) (lf 14228062292) (lf 117110136283269) (lf 117110136283269)) (lf 9076626847213796245654) (lf 139103053766869) (lf 3211583)) (node (lf 6375858207) (lf 106115691372719) (lf 8255299691) (lf 12886007872))) (node (node (node (lf 4630814725) (lf 105564659515436) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 7315496973) (lf 2023607)) (node (node (lf 3288473609) (lf 12885884992) (lf 3288473609) (lf 3288473609)) (lf 91882494582086001678942224) (lf 1761367) (lf 3285391)) (node (node (lf 118209782145171) (lf 17046683768) (lf 118209782145171) (lf 118209782145171)) (lf 4501284809600976371738) (lf 53332690001951) (lf 3260747)) (node (lf 53328528744465) (lf 4362584096) (lf 13429788191944845393964) (lf 917511))) (node (node (node (lf 1122439) (lf 12080144436) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 1712209) (lf 17114816747)) (node (node (lf 3422740499) (lf 1597552) (lf 3422740499) (lf 3422740499)) (lf 12148170915) (lf 123709622493337) (lf 3293455)) (node (lf 101715094462613) (lf 12953493661) (lf 9371950412022486253726) (lf 3342687)) (node (lf 106113677861009) (lf 46734412161093) (lf 1144045712696787118) (lf 13087473688))) (node (node (node (lf 83572548509830) (lf 12214403126) (lf 83572548509830) (lf 83572548509830)) (lf 1433647) (lf 6107603027) (lf 9445872513900345131228)) (node (node (lf 10182981059645083369476) (lf 14228774996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 99517816152213) (lf 16846119067) (lf 3244321)) (node (lf 981871590655615122) (lf 35738356211743) (lf 9445746396616225063072) (lf 3219847)) (node (lf 12013838499) (lf 43985364631620) (lf 811091) (lf 1278019)))) (node (node (node (node (lf 1597587) (lf 647208) (lf 1597587) (lf 1597587)) (lf 810742502000967812) (lf 1794243) (lf 2023543)) (node (node (lf 1302673) (lf 12483231802) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 50583239688212) (lf 141304359002305)) (node (node (lf 30238650343447) (lf 14362214486) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 123709890928797) (lf 3178821)) (node (lf 14966595743) (lf 140200686117023) (lf 15906726059) (lf 589831))) (node (node (node (lf 13221568645) (lf 11543371820) (lf 13221568645) (lf 13221568645)) (lf 22542538801160) (lf 15906611405) (lf 8389615723)) (node (node (lf 5436219409) (lf 1597512) (lf 5436219409) (lf 5436219409)) (lf 1466419) (lf 531476438915268630) (lf 3178761)) (node (lf 7896026205551489900678) (lf 9224227823600260169882) (lf 105784551419033653416149022) (lf 3211601)) (node (lf 10625756950164884619280) (lf 17248559295) (lf 16980484301) (lf 16912449543))) (node (node (node (lf 1122313) (lf 13893009460) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 53331750395921) (lf 16846119099)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 1794139) (lf 3277077)) (node (lf 119309428007061) (lf 16980123805) (lf 53332622934096) (lf 3342691)) (node (lf 8265006124671624773776) (lf 14295867589) (lf 62129789829200) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 6107586579) (lf 69826438225983)) (node (node (lf 99516339626131) (lf 15034081376) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 68725987057755) (lf 3195173)) (node (lf 10805813397) (lf 34638576148527) (lf 134156257886372) (lf 1278087)) (node (lf 1351717) (lf 43985364615176) (lf 2056437) (lf 1695900))))) (node (node (node (node (node (lf 548869) (lf 1278072) (lf 548869) (lf 548869)) (lf 24741763391493) (lf 745551) (lf 2023603)) (node (node (lf 918828891648401540) (lf 139650191573046) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 14698602707) (lf 572022031244836926)) (node (node (lf 117108525703317) (lf 16912449615) (lf 117108525703317) (lf 117108525703317)) (lf 531458844581576726) (lf 68725718556749) (lf 3309863)) (node (lf 4228128799) (lf 69823216672815) (lf 135255903748262) (lf 12080021511))) (node (node (node (lf 1409359877) (lf 917544) (lf 1409359877) (lf 1409359877)) (lf 10846892702916925472774) (lf 5436448837) (lf 8523800631)) (node (node (lf 1433759) (lf 12885491776) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 119311307415701) (lf 141304157438144)) (node (node (lf 84022336846697872777953286) (lf 15033368672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105565532881048) (lf 121510330736797) (lf 3227975)) (node (lf 14966579351) (lf 140200551833775) (lf 62129722712109) (lf 1695879))) (node (node (node (lf 13221798021) (lf 11543642156) (lf 13221798021) (lf 13221798021)) (lf 58827831877675) (lf 647239) (lf 8523833403)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 9076798002144061571222) (lf 3195149)) (node (lf 18143619768329) (lf 12550840493) (lf 140202833862871) (lf 3244381)) (node (lf 123705863954585) (lf 581699) (lf 1957999) (lf 10200875032))) (node (node (node (lf 40134926016521) (lf 12080578612) (lf 40134926016521) (lf 40134926016521)) (lf 59926672416805) (lf 101553310987325458780586000) (lf 8389607532)) (node (node (lf 46730922074131) (lf 14362001480) (lf 46730922074131) (lf 46730922074131)) (lf 3557179428) (lf 6376087579) (lf 3326231)) (node (lf 7969822190145161576584) (lf 1135012671697289372) (lf 141302345490649) (lf 3244399)) (node (lf 6644080675) (lf 12027628456416746422278) (lf 62129655382064) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 12080021544) (lf 1106053) (lf 1106053)) (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 1126035163149123762)) (node (node (lf 647185) (lf 12482838586) (lf 647185) (lf 647185)) (lf 12819226791) (lf 1744981) (lf 9445881521099734106334)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (lf 7010591510958326464662) (lf 123709890978005) (lf 3309867)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 8255283307) (lf 12482723847))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (lf 12282355879) (lf 7315497029) (lf 17114783959)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 9002984002601856041108) (lf 3227907)) (node (node (lf 100615985504407) (lf 16912449648) (lf 100615985504407) (lf 100615985504407)) (lf 549473243359494170) (lf 53332690034775) (lf 3162443)) (node (lf 53328528793625) (lf 1581121) (lf 62129722466349) (lf 14362402902))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 1695943) (lf 16980599019)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 123709622509781) (lf 3211535)) (node (lf 17593863946248) (lf 16980074669) (lf 140202699579551) (lf 3244383)) (node (lf 123705863938201) (lf 1630403) (lf 13503584176538449985582) (lf 102264782405656))) (node (node (node (lf 79791760605864921497911300) (lf 105565330604086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 486413501586505740) (lf 123159329751184) (lf 16980599021)) (node (node (lf 46732801155093) (lf 16912449608) (lf 46732801155093) (lf 46732801155093)) (lf 3557064724) (lf 16846151899) (lf 3326235)) (node (lf 1270064574955216914) (lf 35738356244511) (lf 9445746397716005191840) (lf 3211639)) (node (lf 3615787041520735256611) (lf 40136939708425) (lf 974899) (lf 12215091254)))) (node (node (node (node (lf 1204359) (lf 548904) (lf 1204359) (lf 1204359)) (lf 12148121765) (lf 1925325) (lf 2007253)) (node (node (lf 647215) (lf 117660227125306) (lf 647215) (lf 647215)) (lf 35737416622125) (lf 50583239802900) (lf 9445881518900173848766)) (node (node (lf 6641530511650192507012) (lf 138552693194836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653869361651826838) (lf 121510733455517) (lf 3244351)) (node (lf 3468267126628559306774) (lf 106115691372703) (lf 7449960491) (lf 1597447))) (node (node (node (lf 9463472261) (lf 11543273516) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 14027432133) (lf 16577650871)) (node (node (lf 5435957257) (lf 138551351017536) (lf 5435957257) (lf 5435957257)) (lf 91882494649641645491191824) (lf 531476438915366982) (lf 3293443)) (node (node (lf 118209782210711) (lf 139654889193596) (lf 118209782210711) (lf 118209782210711)) (lf 12819325107) (lf 69825498701855) (lf 3293515)) (node (lf 53330676293657) (lf 35738289045536) (lf 16980484331) (lf 1106032))) (node (node (node (lf 1237127) (lf 13087703092) (lf 1237127) (lf 1237127)) (lf 837765199746654370) (lf 53331750395977) (lf 17114816731)) (node (node (lf 3025491222364862709779) (lf 983107) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170899) (lf 123159866687700) (lf 3326223)) (node (lf 119307280507029) (lf 16980123829) (lf 1843297) (lf 3195235)) (node (lf 123705863905425) (lf 46734143692805) (lf 62129856946257) (lf 10201137176))) (node (node (node (lf 42334217707533) (lf 12214460470) (lf 42334217707533) (lf 42334217707533)) (lf 3288719403) (lf 5704933395) (lf 2089087)) (node (node (lf 86321931657363) (lf 14362001487) (lf 86321931657363) (lf 86321931657363)) (lf 12416622757) (lf 9224371956933029675162) (lf 3277089)) (node (lf 981886983952629915) (lf 69823350956087) (lf 1594332548849745954) (lf 10200743943)) (node (lf 11476983971) (lf 360328107062231048) (lf 679987) (lf 1597596)))) (node (node (node (node (lf 1597603) (lf 1695784) (lf 1597603) (lf 1597603)) (lf 1368103) (lf 1925315) (lf 8523817079)) (node (node (lf 1433745) (lf 138550948364346) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 119311307530437) (lf 141304358772929)) (node (node (lf 47830836387863) (lf 14362280022) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719513) (lf 139103322218701) (lf 3195205)) (node (lf 10671579287) (lf 105015911309487) (lf 16040943787) (lf 1105992))) (node (node (node (lf 11074117765) (lf 13892943916) (lf 11074117765) (lf 11074117765)) (lf 26391030841352) (lf 15906480269) (lf 8389615707)) (node (node (lf 2951695242168969035784) (lf 647235) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3691421747) (lf 122610110881943) (lf 3211529)) (node (lf 7896026205551422750854) (lf 12953542837) (lf 105785658228184424664121374) (lf 3244369)) (node (lf 10625756967207516225552) (lf 17248559289) (lf 16980484269) (lf 16912539772))) (node (node (node (lf 22541666164741) (lf 116560312827956) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 62128917192777) (lf 9372081034554964132026)) (node (node (lf 12013723795) (lf 17046683715) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 6376104027) (lf 3326229)) (node (lf 6789122479188201341064) (lf 12148121757) (lf 53332622934048) (lf 3178861)) (node (lf 1335331) (lf 13758931077) (lf 62129789829168) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 4228243499) (lf 102157552558725185994768402) (lf 572024230805094494)) (node (node (lf 117108525670547) (lf 917583) (lf 117108525670547) (lf 117108525670547)) (lf 34638307680279) (lf 68725718605909) (lf 3227941)) (node (lf 8117288054694580748428) (lf 34638576148511) (lf 1958087) (lf 327687)) (node (lf 24741763391523) (lf 647245) (lf 2007251) (lf 14228357204))))) (node (node (node (node (node (lf 286739) (lf 16912711804) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 876623) (lf 2056403)) (node (node (lf 139271) (lf 105565599039546) (lf 139271) (lf 139271)) (lf 11745452199) (lf 14430134419) (lf 141304358985951)) (node (node (lf 99516071190661) (lf 16913129596) (lf 99516071190661) (lf 99516071190661)) (lf 531454995955236886) (lf 12839366271999406669900) (lf 3326247)) (node (lf 6375612447) (lf 69823216672799) (lf 1925227) (lf 12080701492))) (node (node (node (lf 2483101701) (lf 983080) (lf 2483101701) (lf 2483101701)) (lf 10846928735012479320070) (lf 6241787981) (lf 7986667575)) (node (node (lf 1695903) (lf 12885549120) (lf 1695903) (lf 1695903)) (lf 62125695672337) (lf 9003002018649834406084) (lf 3162371)) (node (node (lf 84023517546408279781031942) (lf 138553498501216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 139103053717661) (lf 3260743)) (node (lf 14966841503) (lf 140200551833759) (lf 68726792478765) (lf 14227767303))) (node (node (node (lf 7231862348606289805445) (lf 11543707692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736874783114616866) (lf 778319) (lf 8255266875)) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (lf 3691405347) (lf 9076770979996205891734) (lf 3244301)) (node (lf 18143619751945) (lf 12550840477) (lf 123710025162911) (lf 3277149)) (node (lf 123708011454623) (lf 680003) (lf 69826572574827) (lf 94568200896536))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 216197523944275980) (lf 101553901350691461298487312) (lf 8389607516)) (node (node (lf 46732801122323) (lf 15033172040) (lf 46732801122323) (lf 46732801122323)) (lf 3557179412) (lf 14967087323) (lf 3195163)) (node (lf 7969822190145161560200) (lf 1564735) (lf 123710025179297) (lf 3285391)) (node (lf 2886000675) (lf 12027664488512300269574) (lf 1007735) (lf 1277992)))) (node (node (node (node (lf 1204357) (lf 12214255656) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 1695949) (lf 2072821)) (node (node (lf 253959) (lf 12482895930) (lf 253959) (lf 253959)) (lf 16040583343) (lf 51132995624981) (lf 9445881521099734106302)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651925158) (lf 139103322218715) (lf 3326251)) (node (lf 4228112407) (lf 106115691405495) (lf 7315742763) (lf 12483354682))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (lf 819750800901554310) (lf 7315628109) (lf 17114783927)) (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (lf 62126769446929) (lf 9003002017000365523092) (lf 3252619)) (node (node (lf 118208171548823) (lf 17046683760) (lf 118208171548823) (lf 118208171548823)) (lf 549473243359428634) (lf 69825498701915) (lf 3195211)) (node (lf 53330676293663) (lf 35738356162593) (lf 68726792233005) (lf 15033171975))) (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 1827023) (lf 16980599003)) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (lf 12282405043) (lf 119311441764505) (lf 3244303)) (node (lf 17593863929864) (lf 16980074653) (lf 8265145767599913156766) (lf 3277151)) (node (lf 123705863938193) (lf 1728707) (lf 17114718443) (lf 105563317338136))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (lf 486415151055273996) (lf 1728595) (lf 17249050845)) (node (node (lf 46732801122309) (lf 17046683720) (lf 46732801122309) (lf 46732801122309)) (lf 12416622771) (lf 14967070875) (lf 3178785)) (node (lf 102814874558611) (lf 69823350956091) (lf 9445746397716005126304) (lf 3252619)) (node (lf 11208532131) (lf 44535120453641) (lf 1007699) (lf 12483526714)))) (node (node (node (node (lf 1335431) (lf 1597480) (lf 1335431) (lf 1335431)) (lf 11611185285) (lf 1794255) (lf 2007221)) (node (node (lf 9961593105864873607174) (lf 123157785346106) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 46734747664404) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 123709890928845) (lf 3277119)) (node (lf 10805829783) (lf 140200686117047) (lf 7181459499) (lf 1105987))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (lf 216195324652584968) (lf 14832738501) (lf 2056315)) (node (node (lf 3288604689) (lf 139650862661696) (lf 3288604689) (lf 3288604689)) (lf 97318457409680) (lf 531476438915366934) (lf 3326211)) (node (lf 6715326495144419672198) (lf 12819325099) (lf 69825364451415) (lf 3342667)) (node (lf 53330676293649) (lf 4362469408) (lf 15906726061) (lf 983047))) (node (node (node (lf 1368199) (lf 12080185396) (lf 1368199) (lf 1368199)) (lf 1053937981860438178) (lf 62127843418185) (lf 17114816699)) (node (node (lf 10134659219) (lf 1597560) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 123159866687640) (lf 3178773)) (node (lf 119307817394327) (lf 12953428125) (lf 53332690051105) (lf 3228003)) (node (lf 123708011454617) (lf 11953832472922519257092) (lf 62129856946225) (lf 10201194520))) (node (node (node (lf 1207006482650996740) (lf 13893025846) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 6107619411) (lf 69827243663423)) (node (node (lf 99516071190675) (lf 14362992726) (lf 99516071190675) (lf 99516071190675)) (lf 12148056213) (lf 1810525) (lf 3326241)) (node (lf 981886983952621714) (lf 69823350956079) (lf 1941701) (lf 10201653272)) (node (lf 12013887651) (lf 40136872591368) (lf 549504032302579762) (lf 1278024)))) (node (node (node (node (lf 873787397950718084) (lf 14227767336) (lf 873787397950718084) (lf 873787397950718084)) (lf 25841275035683) (lf 1925339) (lf 8121147479)) (node (node (lf 1695889) (lf 139650460008506) (lf 1695889) (lf 1695889)) (lf 26941055115281) (lf 119311307530389) (lf 141304224555201)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 106115288703129) (lf 123709890863261) (lf 3227973)) (node (lf 12819095707) (lf 140200551866551) (lf 1126030764565946538) (lf 647175))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (lf 26391030824968) (lf 8707854109071898083468) (lf 8389615675)) (node (node (lf 14026940557) (lf 1695811) (lf 14026940557) (lf 14026940557)) (lf 3959857203) (lf 122609976631495) (lf 3227913)) (node (lf 1253401) (lf 12953542829) (lf 105785658223678075989245982) (lf 3342675)) (node (lf 88521357631641) (lf 9445602264933327044768) (lf 15906480301) (lf 17046683655))) (node (node (node (lf 40133852209157) (lf 117659824472116) (lf 40133852209157) (lf 40133852209157)) (lf 26941055131685) (lf 53331750363153) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 17047249022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 6241869907) (lf 3211543)) (node (lf 7969714099905612644488) (lf 16980025517) (lf 53332622835744) (lf 3195245)) (node (lf 2617548835) (lf 14295801989) (lf 508967238280806448) (lf 10201464856))) (node (node (node (lf 95118293049477) (lf 12214730806) (lf 95118293049477) (lf 95118293049477)) (lf 7449468971) (lf 14430150867) (lf 572024230805094462)) (node (node (lf 117110136283283) (lf 1695856) (lf 117110136283283) (lf 117110136283283)) (lf 34638307581975) (lf 53332555767885) (lf 3309861)) (node (lf 1302559) (lf 69823216705591) (lf 1958055) (lf 1105960)) (node (lf 29139809902627) (lf 630851) (lf 2007219) (lf 14362574934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda449bc2a50761 0x12dc2fa83049273 0x48c29983731277 0x107620e801e927b) (w 0x7060e781c10155 0x24fe36587710e21 0x19ca4a0c63f0cc9 0x1dbc39849438a32)) (q (w 0x2516005840d0d5a 0x251e04d809d0751 0x132a4a4c2bd05cd 0xafc172494b890a) (w 0x1abe35786ac929b 0x1dcc366494f8016 0x254600580970d56 0xeca4a9c4890c19))) (q (q (w 0xafc1734955836a 0x71c0ec80aa92af 0x76610182e4838f 0x1b5604b86b90da9) (w 0x1dc435d49598e56 0x256e04b806d0d96 0x12aa4aec1d50155 0x19924afc0f90906)) (q (w 0x11fc26049618b42 0x147c288842092c7 0x259e298855c92cb 0x25a60ce80db026d) (w 0x18324b5c6310c19 0x1944306496d8906 0x25c60b4832c92df 0x12aa4b9c47f098d)))) (q (q (q (w 0x146c25549758a32 0xc4c0d1813892ef 0x1dcc3974979861e 0x25ee04b840d0d9a) (w 0x7a4bec37f0d01 0x37a4bfc88b0f1e 0x23cc05549818906 0x231c00f49838f52)) (q (w 0x1c263b98708918f 0x1312373c7730dcd 0x11c424b49858c5a 0x262624084aa930f) (w 0x2aa4c5c3930619 0x181418a498d8332 0x262e4c58393062b 0x263e1cb862f0d1d))) (q (q (w 0x1a5a4c8c2bd05d1 0x18fc33345838b06 0x1b8c3b387269327 0x265630786728e4f) (w 0x192c33949978c96 0x168427b86729333 0x26761c783109337 0x9224cfc5010ac1)) (q (w 0x926133826f0b1e 0xc42137c10502bd 0x14c434049a1873e 0x1ae635c87369347) (w 0x12aa4d2c1cd02bd 0x269e293861108fe 0x18b434849a9820a 0x26b634c89ab8a8a))))) (q (q (q (q (w 0xe8e1d083a30155 0x26be16283690659 0x26024d8c72f0819 0x13dc25749b382de) (w 0x26de2f88666936b 0xc124dcc46f0989 0x22ba4ddc62506fe 0x1a024dec1cb039a)) (q (w 0xcaa4dfc5ed0be2 0x179c34149c18c8a 0x17d424b46838d0a 0x270e076868585ce) (w 0x27161fb80b507e5 0x15424e3c471096d 0xbaa4e4c1a109de 0x18e433242eb857e))) (q (q (w 0x27363b986aa9397 0x273e354872d0819 0xf5c39687710e35 0x274608484ac8e5b) (w 0xec24e9c481094d 0x4b405549d586ea 0x276624084ae93af 0x1b5a4edc3db094d)) (q (w 0x2c07886a70ee2 0x1b443b387168daf 0x277e04b838d13bb 0x1ce40dd806708c9) (w 0x25c36586a90dde 0x2e411c823f0502 0xaf40f1820c8d53 0x278607682ec83c7)))) (q (q (q (w 0xc1a4ecc51313b1 0x25024f1c04d009e 0x11741fc49e58b56 0x7160e2895c93cf) (w 0x16124aec2bf03b1 0x19c0a549e987c6 0x88c1bd830293d7 0x1034359873293db)) (q (w 0x8fa399c7470d67 0xf6c2bd49ef840a 0x27ce4ab889e93e3 0xd8c42581d91055) (w 0x10e621c857a93eb 0x20224fbc0ed05d1 0x3b424b49f98c96 0x227c15f89f493f7))) (q (q (w 0xba24fac6510c96 0x27d44fc49fd83f6 0x53a4fac64b10d2 0xd9c18749f980ce) (w 0x2806098831093ff 0x8fa501c1b50291 0x155c0a44a0580b6 0x282609884c6940f)) (q (w 0x282e04d809d0755 0x2212506c7310819 0x4cc1894a0f8c42 0x284e22e85609423) (w 0xeda50ac3670621 0xd844044a17853a 0x27d632589f51433 0x125250dc29d047d)))))) (q (q (q (q (q (w 0x6840bb4a1d88e2 0x15cc21a84a6943f 0x129c0ad84ae9443 0x28820adc6070bf6) (w 0x12ba510c6070bf6 0x3841734a2387b6 0x1b363668096944b 0x25a513c2a5076d)) (q (w 0xac6158893f927e 0x28a608f86270609 0x1252515c21d0479 0x28be1748a2d8bea) (w 0xfea518c5a10af5 0x28d60338a3388ba 0x28de08d811912a1 0x125251cc2bd05c9))) (q (q (w 0x140424a4a3b8bde 0x12a42fe84b0947b 0x12c6076814e8953 0xbe451fc60b0959) (w 0xd9c18b4a418c32 0xc44146898c9487 0x117c1fc498d8626 0x291e15e8306948b)) (q (w 0x1032524c21d062d 0x11fc26b4a4b8e6e 0x149c526c4af0952 0x28b41734a4f8c22) (w 0x13242428550945b 0x18ac3064a51898e 0x1afe3b786be94a7 0x1c7a52ac11f0295)))) (q (q (q (w 0x1a9c005471f8ede 0x18e43404a578ee2 0x11dc29684b494b3 0x297612681f894b7) (w 0x2aa52fc9b705cd 0x45c262478f8f1e 0x298e31c866694c3 0x199a532c5ed05cd)) (q (w 0x26dc0ec4a678bce 0x29ae22e85e494d3 0x124a536c4710971 0x2092537c6670bde) (w 0x13dc53486690b56 0x1a54300869294e3 0x1a562d586688d27 0x29ce1d283a70155))) (q (q (w 0x2aa53ac2bd03b1 0x12da1c9c3950726 0x4ac2624a77822e 0x29e623884928257) (w 0x222e44589650fdd 0x22524b2c0ed0f85 0x29ee44b889f0a62 0x29f630f862110f5)) (q (w 0x178a507c61d141d 0x1b4253fc463055a 0x277404b46d18ece 0xab41c5c38b13bb) (w 0x16c0af4a818532 0x1cb6396840c9507 0x132237dc7730df5 0x1fba261c4c30c06))))) (q (q (q (q (w 0x173c34744c99326 0x264c1a58886950b 0x1b2c3b886ee950f 0x2a2e04b81b91513) (w 0x1612546c5c50b09 0xfac25a4a8f8c62 0x2a2404b4a918ab6 0x1a5c2e285da9513)) (q (w 0x264c1a088309527 0x13dc54387f0952b 0x2a5e2fc8584950f 0x2a3a54cc6010b09) (w 0x18c42624a9b843a 0xcfc1ab84c8953b 0x18ac34844c989ee 0x13262648a86953f))) (q (q (w 0x2a52543c0ed14bd 0x13dc4c94a9589ee 0x2a8e0768a2e9543 0xafc552c0ed05cd) (w 0x2aa60fd8270954f 0x1a5a555c6390cc5 0x22443c74aad8b9e 0x2abe09884c28f1f)) (q (w 0x15c3e0862f062d 0x139c3484ab180aa 0x18cc18844e989d2 0x18d409a83109567) (w 0x20cc54a87e8826b 0x1c3a264ca710992 0x1ae6123840d0d72 0x172c39787730ec5)))) (q (q (q (w 0x1abc374470f881a 0x3bc357c16d0016 0xb940f080d10312 0xc14195832d12ae) (w 0x1082397c63f057a 0x264a538c5bf0b6e 0x93c0fc4a958a02 0x1adc38c875a956b)) (q (w 0x168c55bc00b0aea 0x17dc33282e503ca 0xb9c07780e7091e 0x18fc15e86211326) (w 0x1e441a588871162 0x5b41984ab99142 0x10341be85971577 0x18fc27e85050e5e))) (q (q (w 0x1ba435b87190e6e 0x79400586ad0ede 0x39c07782bd05ca 0x264c24785f712ae) (w 0x18fc15e862105ce 0x1ba655c886c8d5b 0x1cbe45488a314e1 0x1fc2374c6e90fe1)) (q (w 0x25c40be47378696 0x1ec15f82e701c2 0x2ada03dc367110e 0x17dc17281e10b2e) (w 0x3bc073848f1382 0xafc450879105ce 0x29cc45b861d0c7e 0x1e4c45484c900f6))))))) (q (q (q (q (q (q (w 0x1cdc443863f0dd2 0x1cdc443899306ce 0x7942c5894480f7 0xafc2fb866505ca) (w 0x160c18b49718c7e 0x130c30586070b07 0x4c42688545130a 0x187430f88b7115a)) (q (w 0x123c4b84a718c36 0xafc17380ef01ce 0x1e444b8c50509fa 0x29c44c988a71142) (w 0x2a5445786e900f6 0x1ee3f88737110e 0x82c35387710df1 0x26f43f846a78016))) (q (q (w 0x1cdc443807b152a 0x1ba64ab888680f7 0x1f3c07687f10696 0x25c4531407b80f6) (w 0x140451747378c3a 0x26f615e830292e3 0x1a5a517c5010cc5 0x2ae62ad8a718a56)) (q (w 0x15d4398876f0ead 0x3844c84731881a 0x2afe1e485f6957b 0x2a560c35700f5) (w 0x27741c446ab8d56 0x17740c982ad0713 0x19fc2ee82990cfa 0xb04103894e93bb)))) (q (q (q (w 0x195c34b4ac38586 0x273436f4ac58c5e 0x1b4404b49cd8016 0x2b1e19f807a8da3) (w 0x2b26238811f096d 0xefc076831d0f85 0x20041cb89570d3a 0x1cdc28087ed1012)) (q (w 0x1fe43f789930d5a 0x15b2356c7790fe6 0x199a39bc69d0a8a 0x2b1c3564acb9476) (w 0x25a203dc07b1582 0x113c4e446ad80aa 0xfa61e683e892d3 0x154a2a7c44f0a9d))) (q (q (w 0x11442e94553889e 0x122e1e7848a8ba7 0x8ba2a8c44f0aa1 0x15409d422f80ae) (w 0x4de02a81368277 0x4e209ec0550279 0x112c236413980aa 0x11ae225846a88db)) (q (w 0x1c2039c05300e5 0xf2c1f0407180a6 0x272630889d887c3 0x49a4ecc39f1589) (w 0x110c2334127809a 0x1196221846488cf 0xf9a1f2c05107c9 0x12c03443e780a2))))) (q (q (q (q (w 0x1ae025806a80d3 0xf62036c04b00d9 0x111c29e43d98786 0x14ee223853a8a7b) (w 0x173229fc4470a7d 0x11242e545cd8892 0xf5e1e183d68b97 0x11f21e4c3c90ae9)) (q (w 0x13c112447d878e 0x4960268124844b 0x26ea113c04f044d 0x22444454575858a) (w 0x26ee28b8a209117 0x1c3a4adc04b12b5 0x189c49e470f8892 0x28860268a36927b))) (q (q (w 0x1aa251bc2ab1501 0x1adc00546a98886 0x1ac6358800a8d6f 0x25a005c6b50015) (w 0x1b2c04b46b58d9e 0x25e36980968d97 0x11f2206c7350819 0x1d541e4447d8e7e)) (q (w 0x1b4e3ad83c88d9f 0xf2239ac7570791 0x1db431443c98eb2 0x1b2e3b886ca8c53) (w 0x1c72362c7730d89 0x1dcc3a1471d8ee6 0x1d0e3b9875e8e7f 0x26c2355c7730d55)))) (q (q (q (w 0x1dcc36747558ee6 0x1c963b787248d9f 0x1b8236cc76f0db1 0x1dbc37e46e18ede) (w 0x1c0e3b787028dfb 0x1ac239ac76f0e69 0x1d4439446b18ece 0x2e3a8800a8e53)) (q (w 0x103204bc751012d 0x1c64360440d8ea2 0x1b2638c86c88d83 0x1b9236ec7190db9) (w 0x1c6437646e58e32 0x1bde38c86f68ddb 0x1ada383c7190e0d 0xf2c00f46b78e32))) (q (q (w 0x1046208801e8797 0x7a1e7c3cf003d 0xf3400f43c18782 0x106e20d801e879b) (w 0x7a38cc795003d 0x230c00f47519182 0x1d6645d801e8eaf 0x7a3adc837003d)) (q (w 0x237c00f475f902e 0x1db63fa801e8ecf 0x7a3b7c8cb003d 0x228c00f477190aa) (w 0x1e56438801e8ee7 0x7a3fac8d7003d 0x236c00f47d38fa6 0x20de467801e902f)))))) (q (q (q (q (q (w 0x108200fc8d3003d 0x4c210401b8036 0x7600e84208027 0xf92210c7990841) (w 0xf141f343e5878a 0xf9622283e487cf 0x1d5a1f3c44507cd 0x11341f447578f4a)) (q (w 0xf063cb83c087d3 0x1c621e6c0590799 0x1e8c3a847198092 0x10863d284208ea3) (w 0x1d6a3acc79d0eb1 0x1dfc3af475b8f06 0x1d9e3e087668ebf 0x1dba3b6c77b0ed9))) (q (q (w 0x1ea4463476f8f5a 0x1dc63c387708ef7 0x1e523b9c7930ee5 0x1ee43fa47958f16) (w 0x1e963bb87d28f33 0x20da3d4c7bd102d 0x1ed400f47d38f62 0x1fd63138ac8803f)) (q (w 0x12ba354c1850d51 0x182c16e88178796 0xaf418248378bfe 0x17fc30584ae90ab) (w 0x17ec30384ac90e3 0x22ee30a857a9147 0x230616082c3129d 0x230e16f82dd0835)))) (q (q (q (w 0x13d2463c6150c19 0x1d444a848cb8cb6 0x173c2cf47518782 0xa6c2d1897a919f) (w 0x23e43d7895091a7 0x181c25548d7919a 0x20544a848db8bf6 0x189418148df9036)) (q (w 0x11144ac83e69363 0x8840fe823a92b3 0x2b0615085e49503 0x1e62562c2211441) (w 0x1aba563c01d0036 0x88c5624ac989ca 0x2b3603389e6958b 0x1db24dcc52b1371))) (q (q (w 0x25fa567c01d0036 0xc0a568c01d0036 0xb142ba8ad3958a 0xec256ac37f0c4a) (w 0x16842f24ad7853a 0x6c00e875a95b3 0x2c386824695b7 0xf3a56fc59515bb)) (q (w 0x1642428487003a 0x25ea570c4c3098a 0xb4c3d44ae388b2 0x25c3b485ca95cb) (w 0x2ba61b48ad695cf 0x7400d80130ee5 0x6c009877095d7 0x11d424a4aed803a))))) (q (q (q (q (w 0x2b6e0098ada95df 0x53a578c067047d 0x2f2579c0630366 0x14d44bd40bd88c6) (w 0x4c5634af58a5e 0x2b4257bc5bb158f 0x1c941f24ad18026 0x188c4d14af98d6a)) (q (w 0x2bee2e387549347 0x2bf622f845515e9 0x2bfe27c84ff1495 0x1e52580c6451345) (w 0x21dc00e80130036 0x2c160da88009607 0x268a576c85b15d9 0x2bb2583c64506de))) (q (q (w 0x1ad2584c5bb0b6a 0x49a585c37706f2 0x80c5784b0d8a6a 0x134025814a961f) (w 0x2b3e0098ace9623 0xc5a575c8a915d5 0x2782589c21d022e 0x17143474b158406)) (q (w 0x188c48e4b1786ce 0x2c6e15583b69633 0x1a0258ec3611009 0x13e424a4b1f8706) (w 0x2a944894b2188e6 0x219415f87e11647 0x2c9e1b783b0964b 0x2c92594c3631009)))) (q (q (q (w 0xeda592c89b163a 0x2cb61558b2b836a 0x1d7a592cb251261 0x2074009801d0036) (w 0xe042e4867e965f 0x116457d4b318c8a 0x8fa57dc5e50bba 0x14d458f4b3383fa)) (q (w 0xab405e4b358c8a 0xf1c55f40bd80c6 0x1124223867c957f 0x2ce6113823c966f) (w 0x1a0259dca890379 0xf5a59ec185030e 0x11d424a84970856 0x1b2c366871b0d56))) (q (q (w 0x19140c88b1e967f 0x11d44e68126963f 0xd6c3f549cd88e2 0x2f60d980bc9683) (w 0x2a9c5a1cb4110a1 0x2d1e2988126968b 0x1a8e33a85550d45 0x2d2623984dd0929)) (q (w 0x2d2e0d581910291 0x1fac5a6c3631059 0x2d141b78ad7154e 0x2cf458f8148969f) (w 0x1a6c4284b518c8a 0x2d564ab8b5390d2 0x2d5e14b836b0761 0x402e81270295)))))))) (q (q (q (q (q (q (q (w 0x1b4438d86e307ae 0xeca000cb110d96 0x218a5acc1ab06da 0x2d6e34c8861165a) (w 0x2d565aa895710d2 0x3b44348b5b16a5 0x125a5a7cb4f16aa 0x14ea5a9c3c70786)) (q (w 0xdfc51486811692 0x1b3c3804b558c8a 0x11d408c85f7044e 0x2d5411346cf83be) (w 0x16ca5aac7010e96 0xcc102849b085e 0x1b3c5aa87430d56 0x1b3e0ef8b530c8a))) (q (q (w 0xcc5aac6ab0e01 0xb141668497044e 0x16240ef86cf0bea 0x179411e85e3047e) (w 0x22c5a98b511622 0x2e405b814b15e6 0x1b3e30e8063029e 0x261c24a842b0a11)) (q (w 0x1d043a7853b08e2 0x2d6e5a486cb0da2 0x2d7635987470a11 0x2d7e24a842b092d) (w 0x1a6c4534b618eaa 0x11741eb4b639212 0xcc11f4b658bc6 0xa0c2f14b6780ba)))) (q (q (q (w 0xa64033845d047a 0x2dae38d83d696d3 0x11d4093836915a5 0x157a569c5f508e2) (w 0x18325b6c443088e 0x6d45b64b6f879e 0x2dce15583b496e3 0x21125bac71f07ad)) (q (w 0x1c841eb4b778b7a 0x2dee0c4832c96f3 0x98c2d94b7d831e 0xcc42ee85e30d52) (w 0x142420584e10b9a 0x25c3a0875d0ed2 0x1aa6155836b0d96 0x1d0604b87690b99))) (q (q (w 0x2d7c58d86a90761 0x17b42f385eb092a 0x1b42354cb110556 0x2dfe284874716ae) (w 0xd7c5c0c3610fd1 0x8f40ef82269707 0x1c145b5806715e2 0xda41b586cb012e)) (q (w 0x125c1d882ab16ce 0x2b4c4f54b858556 0x1b2c3688b6b0dc6 0x2d5c1558b671622) (w 0x2e142398b7f0936 0x1aa63548b1116a6 0x1aac0f081e70471 0x49c198814b00ba))))) (q (q (q (q (w 0x1b4437386e302da 0x2c441b4836b0d9a 0x109c212849a95a7 0x2b4c1d84b6b8bca) (w 0x17d42f7847108ea 0x2d4c354840116be 0x6ac5b946a98556 0x11242f14ad386da)) (q (w 0x2b4c3548b7f8886 0x1a6449146a98556 0x6c40a74b85925e 0xedc14e8b82970f) (w 0x1dac2e64b89836a 0xd541b087f09717 0x5325c4cb89171b 0x21ba5c7c04d0096))) (q (q (w 0x8ea5c8cabf058a 0x1a644044b9380ce 0x8fa5cac3611002 0xdbc56b4b97828e) (w 0x2e6e5c18b8d1733 0x2e7611f81470769 0x2d3c5c48b9b1729 0xdb40d78b72969f)) (q (w 0x2e261b087c296e7 0x2e5611c80270479 0x1f0c4ab83610f91 0x1aac0db86cc973f) (w 0x3bc5ab83b703fe 0xd843e4894d01ce 0xaac5b987c3173e 0x1a643e787dd0fbe)))) (q (q (q (w 0x1dd43e887e50d36 0x2d7c5ae4b738fae 0x2e7e5a4849516bb 0xdbc5d0c2ab0761) (w 0x2dce3ef8b731747 0x179457d84630d99 0x2e961aa87ce95f7 0x1f1a5d3c5bd0af5)) (q (w 0x2e943e4895d06b2 0x2d3e5a78b730f9e 0x1a6444b8b2d1131 0x2e1a5b9c7cd113e) (w 0x253c5854b8780c6 0x29261b38a48974b 0x2e925d4c3610fdd 0x2e9616082c3040e))) (q (q (w 0xaac55289e10762 0x2e1c44788890f1a 0x2ea4427889901da 0x5225b9c7cd16e6) (w 0xd544434bab831e 0x2ebe4608a0c975b 0xd644f082031061 0x2dcc4438bad109e)) (q (w 0x50c11e4b738f9a 0x2eb611082c7060e 0x2ec61c383850d99 0xeda5a7cb4f16e5) (w 0xaac4194b73960a 0x2dcc5c64bb38542 0x1aa25b9c3610aaa 0x2ecc5b98b8d170e)))))) (q (q (q (q (q (w 0x2132354c35506be 0x16e45764b738c42 0xd9c56b882d0b82 0x17142b7868f0a86) (w 0x17942ee886108a6 0x16e62d082ab154e 0x21342a287f510bd 0x2d122e0c52b10c2)) (q (w 0xda44264bb5965a 0xaac2dc83b10c5e 0x263c2e045b9954e 0x177422985c50ade) (w 0xd6441682a10bca 0x21842d085b910a2 0x16e64348995154e 0x27d43548aa7176a))) (q (q (w 0x1aa65968b8c8b83 0x1fac1ad8b2d10a1 0x7f435546a98d52 0x6c40a386cd047e) (w 0x1fe45698b57076e 0x2e0c5d987790fe6 0xd541af8361171a 0x39407586a90b72)) (q (w 0x16e64fa85c101da 0x14ec2e3847116c1 0x2cdc340867f1692 0xdbc5a245c196a6) (w 0x1d4c5cd8bb50b82 0x2c445a886cd0daa 0x191459b8b310d9e 0x2e6441645c18c3a)))) (q (q (q (w 0xd6c1b188510d53 0x17040768b9b0fd6 0xd8440145b98b72 0x1b3e30f89c68b83) (w 0x16e42e08aa710c5 0x4c00d801e8b73 0x16ec4cac8ff003a 0x2d2614f823e968b)) (q (w 0x2d46326864f15d5 0xf445b0c60f174d 0x7ec10189fb1062 0x3b417389e10bea) (w 0x2c942dc8ba9109e 0x18bc3e545b9969e 0x2b5c1b383690d1e 0x1f242e283550f9e))) (q (q (w 0x1f1c150895d0bba 0x19cc3ef85a10b7a 0x2c963f289f50c1e 0xd7c3e78b990f8d) (w 0xd8c3e14b9b86aa 0x1f244ae8ba98f8e 0x16e43e68b251736 0x16f441f45b9969e)) (q (w 0x2cb44884b2592ba 0x1a6c34c88ab121e 0x2e6e1b087fc969f 0x25744558359107d) (w 0x2ed65cd885d1746 0x224c4888b4f122e 0x183c5928672969f 0x2c964fa8b9b10ba))))) (q (q (q (q (w 0x2c925cdc52b0d01 0x1f645a78911176a 0x1ea22dcc5b91126 0x241c00e80130036) (w 0x1d061418740964b 0x514166816b01a9 0x87c1da8b9d129e 0x1cf439c86cb06d6)) (q (w 0x18c3a085e308ca 0x2bc411c823f00ba 0x35620584010556 0xcc20b5c7630b99) (w 0xdf4182421f81a2 0x9ac10280768e83 0x100c2d2824504d2 0x16b45b54b4f8542))) (q (q (w 0x2c4e589823c96d7 0x8141eb806713d6 0x292c23980d5092e 0x2b5c1b38b2d16d6) (w 0x2d3c5cc871b0daa 0x2d5c56986cb0d86 0x35615083b70362 0x2d3e11f81df0479)) (q (w 0xd4c4034b6b929e 0x219a5dac8b5173b 0x1fc0234b9d973a 0x18bc16780d480ff) (w 0x1eec56b83691106 0x2a9c433890511b2 0x51c599894e81ab 0x1ad406a80e501d6)))) (q (q (q (w 0x21241b781b1126a 0xd745ab83b1076e 0x24b456982ab100e 0x219c48288d90f76) (w 0x3563f1889d154e 0x9a4133843300ed 0x2cce0fe82430867 0x1ad2589cb130299)) (q (w 0x35448a4bb78362 0x2a9c43340d58b72 0x2ed648a87e3176a 0xc125dcc06711d9) (w 0x8e25ddc303158a 0x27ba5dec1fd0442 0x3545da49ef80ba 0x1f9a06ac5b9113a))) (q (q (w 0xabc1db45b986c2 0x2efe242860c976b 0x20325e0c2110ebd 0x20a45538bc38b72) (w 0x26aa5e2c81f0f8a 0x2f144084bc7872e 0x20d44bd4bc581aa 0x25ea5e4c83b0f02)) (q (w 0x8325e5cb1116a6 0x13c0ef86b50dfa 0x3ac0a3823d047e 0x168c27e8b7f1796) (w 0x199433385ab0b52 0x2b4c1db81b116ae 0x20fa569c2ab0c7e 0x1ff433285ab06ba))))))) (q (q (q (q (q (q (w 0x2f361718ad30c7e 0x2f3e22184490bb5 0xf5a5e8c9e30f11 0xf0c2494bd396ce) (w 0xb543ca4bd5878e 0x50e0a1823a97af 0x2f6622184470ab5 0x14145edc5a90cc5)) (q (w 0x2f7e0a38b4e97bb 0x25ea5f0c35d0fe1 0x1745dd837d06f6 0x2df4093437b80c6) (w 0x17d42f5847506f6 0x1c6c1eb8497130e 0x2d4c52589cf0dca 0xd443f4437b80ba))) (q (q (w 0x1ccc283437d86a6 0x1b962e3867e8a0f 0x8f2399c1e50bed 0x5325bec2990446) (w 0x20fa5ddc1ad0236 0xfe25f1c5ab06a2 0x256439c806708ce 0x125c1b686cb0002)) (q (w 0x17ac30f86210656 0x65c38b110bda 0x2f96400835d1085 0x2f9e401835d1089) (w 0xaa45f4c1b1076d 0x1ecc468897a97d7 0x1efc46e897a97db 0x87e166821e97df)))) (q (q (q (w 0x16c25f8c2150af5 0xcca2d8c40d0ec2 0xdfc33f476186fe 0x2fd61a9880297e7) (w 0x21425fbc36f14b1 0x1faa5fccaa715a6 0x1aaa5fdc82d06ae 0x2ffe3668bfd83fe)) (q (w 0x244431f85a30cc9 0x38c0748bfc9803 0x2fac4ab82e50d9a 0x300e15f8b5716b2) (w 0x9f41234c059156 0x28342708331065a 0x10bc005894f0e1a 0x199407180e903fe))) (q (q (w 0x25744ab82e51326 0x217460082bf0c7e 0x1c363d388c511e2 0x19942d5835d0f8d) (w 0x30063ef863f0f86 0x1adc52585a30fbd 0x3bc0ff842f09fa 0x25344c9866501ce)) (q (w 0xdf2603c7c912ae 0x8ac1874c098b56 0x3036142897a9817 0x303e14b83770761) (w 0x304623a82c90bed 0x522609c5011555 0x14045314c158236 0x28342d18898982f))))) (q (q (q (q (w 0x230427e85050cca 0x2a9452f82070be2 0x223c444878d05da 0x25045e24c1981da) (w 0x16ac5f088329837 0x2aea569c2e315a6 0x53a55dc5f508ea 0x1745b3832f075e)) (q (w 0xb2c166894f02da 0x1bac55d84970bee 0x2c4400086b50da2 0x2d9e16583308003) (w 0x2f863bc87f312f5 0x3ac4a7816d16cd 0x163c375800101ca 0x307635a86d10b16))) (q (q (w 0x20ec3c088351792 0x141427e85010c7e 0x1fcc60e8be0983f 0x307c1ae87f90ef2) (w 0x18fc5f58b5716b2 0x141427e850115a6 0x2f1460d8ad31162 0x25c3828226983b)) (q (w 0x8f4610c04f183f 0x23f45e58147169e 0xa7456b83b706d2 0x308e5f58b5716b2) (w 0x53c0a489f906f5 0x3ac599894e86f7 0x6f4149837b01ca 0x1bdc3648a0d0daa)))) (q (q (q (w 0xb3435b46c99496 0xcbc196805d0486 0x60c0c281810296 0xcaa197ca4b06f6) (w 0xb2c12183310316 0xcbc07280eb129e 0x3440a5432f941a 0x1adc16680e50662)) (q (w 0x2d3c11f8263040a 0xcbc3648063053e 0x229c45087911496 0x141460e85a71846) (w 0x2b4c31f850109fa 0x18fc3338bc51836 0x60c4fc42cd978a 0xb144f64ad393d6))) (q (q (w 0x2cce13d870e93db 0x1c6c0de8ad307ad 0x1d544e7837b0de2 0x52a60dcb531622) (w 0x306c02e81bd0306 0x1d543788b1106f6 0x17342f1405d96a6 0x6060c0832c9837)) (q (w 0x125c0de85f5030a 0x1d541bd805d0de2 0x2e3a02ecb531622 0x8e260ec08f037a) (w 0x253a611c28304f6 0x52c1318205043e 0x2dc0318b4f047e 0x2c44506837b00ba)))))) (q (q (q (q (q (w 0xdf42d388fd16a6 0x18fc28084fd0a0a 0x18fc3338941075a 0x307419786c880bb) (w 0x2daa10fc7550de2 0x87c0438063053e 0x169c46888fd141a 0x140427e850506fa)) (q (w 0x3ac07283ad0c7e 0x2504604805d0cce 0x1765e2863f059a 0x21e08680fb0ef5) (w 0x2f144558bcd1221 0x2f8c4a040fb80ba 0x2f1402e80fb1222 0xdb40c083b280bb))) (q (q (w 0x60c0c8855c81f7 0x2f1402e8c00821b 0x5b45b386aa80bb 0x163c00080e501d6) (w 0x1b344bd86e70b16 0x14145f58b5716b2 0x2164428850109fa 0x199c332878510a6)) (q (w 0x631f8bf9154e 0x23144788c0510b9 0x20b2000c0010f4e 0x1fac33285ab06ae) (w 0x2a9c4318aa70c7e 0x1c345e2805d0002 0x301a000c05d178a 0x1f643e887750fae)))) (q (q (q (w 0x2f1431f805d0002 0x1762958a588003 0x2f4c35b8475092d 0x8e4033814703fa) (w 0x1c6c4bd8281047a 0x27bc4e78a4b0356 0xa742d383b70762 0x14143f7835d1062)) (q (w 0x2f14333866509fa 0x2fac44788890f1a 0x43e68893110e 0x25ec13e826a8303) (w 0xec44f781ab00ee 0x87e418829d076e 0x20c414e8bdf076d 0xd74361821e853f))) (q (q (w 0x19a428287ef139e 0x2fac44788890f1a 0x1adc1ae829e843f 0xc40728a4b0fde) (w 0x19845378495085a 0x17bc31d863d043e 0x1e345e288870302 0x1f34449888f1112)) (q (w 0xd4c3f741818002 0x6060008181043f 0x1f340c08c19109d 0x65e280011126) (w 0x18320c0c5010ccd 0x2c0214fc48905aa 0x16442fb42cd86fe 0x118c0d9899e865f))))) (q (q (q (q (w 0xb54169879886f7 0x198610c875a88eb 0x1b2642183571001 0x199a386c5ab0cc9) (w 0x1bb45254b6789fa 0xcac196858f02da 0x2dae19680d10ddb 0x126c59083d312f5)) (q (w 0x188c298867c979b 0xb1c16486aa97a7 0xb6416d83ca97bf 0x2fe612981f897c7) (w 0x300623b84791289 0x3016167831b0625 0xc3c188822d13ad 0x19fa1c9c31d0726))) (q (q (w 0x10dc46d49d78be2 0x150c2b648a39146 0x4142554c078a1a 0x134c30585ff0a36) (w 0x30660cb81369813 0x2ffa4ffc21d13fd 0xb5c4ce4bff840e 0x30761f785e2933b)) (q (w 0x309615e83750609 0x95a613c6451139 0xeca614c28703ea 0x30b61b98c2b835e) (w 0x30be19d834102e5 0x2232618c3df0795 0x19343064c339426 0x30de30584aa986b)))) (q (q (q (w 0x30e608b852b1539 0x290416a82d31861 0x85c20e4a4185f2 0xaac5784c31841e) (w 0x30f61508af09877 0x2f4a61fc5990d1d 0x11742f14c418bde 0x311635b87209887)) (q (w 0x28a4623c5f5096d 0x118c5714c49823e 0x312e28984aa95c7 0x424256803b02c5) (w 0x313e321897a989b 0x12d2628c47f094d 0x19046274c5388e2 0x182c0d38134989f))) (q (q (w 0x4d626184c714a2 0x156a528c203047d 0x25ec57d8ae3085e 0x6dc2e485c70c86) (w 0xed434189a3035e 0x69406b813698ab 0x12b262bc4c70982 0x11742af4c5981c2)) (q (w 0x18cc115831698b7 0x85c4bf4c5d85b2 0x13dc3334c5f841e 0x318e065812498c3) (w 0x299262fcc5f1061 0xa3c1d54c6581da 0x2b0c17346898d12 0x171c4bd4c6785da))))))))) (q (q (q (q (q (q (q (q (w 0x18ec3324c698b92 0xa6c469897b18d7 0x31ae2d18c6a98db 0x31be1bb837912f5) (w 0x81c0ff82c30d55 0x6ac4ef4c718d9a 0x2fac1db83b10502 0x38c1734c73847a)) (q (w 0x1b3435a86ab1182 0xb9407488c098eb 0x13dc2554c7785da 0x14b44bd4c7981c2) (w 0x69409e4c7b8a66 0xaa40db83b698fb 0x32060db897a98ff 0xec41db8c2d06e2))) (q (q (w 0x321611882e49907 0x13ec5064c878606 0x32263338665085e 0x322e27d863d0ccd) (w 0x321e15e8c870761 0x1aaa212c42512f5 0x8ba646c0e501d6 0x14042ae4c8f851a)) (q (w 0x25fa649c1b51923 0x199a64ac2d305aa 0x52a63cc2e718f2 0x8844a84c978466) (w 0x140c3aa4c998446 0x1d2c29e4c9b89f6 0xabc2d488d2993b 0x327e15e8a2891a7)))) (q (q (q (w 0x328631d85a70cc9 0x328e05a80b10abd 0x250a652c5ef096d 0x65c0b149438c22) (w 0x2cc4ef4ca782ce 0x17441cc868e9953 0xe4e31983929957 0x1992656c52d1521)) (q (w 0x18ac6554caf8be2 0x18d426789729957 0x11742ad4cb18262 0x32d651d86629967) (w 0x2dba64bcc97060d 0x6c009842105c2 0x32de101880e85c3 0x4c08a4cb9905e))) (q (q (w 0x741704cbb8036 0x154316894a85c3 0x252e20d876f079a 0x2efa21cc43d0871) (w 0x7e221ec6550c5a 0x13d2146c289051a 0x2efe23785ef1736 0x2bde48185b515ed)) (q (w 0x32f630e83750d01 0x2b3a186c3150619 0xb6c50843158ff6 0x284616c83cc8ff7) (w 0xde0b0803702c9 0x2b3e16c822b0625 0x32fe2a186550d21 0x53a4bac4cd12e9))))) (q (q (q (q (w 0x4e2660c0e900be 0x6d44fc4cc3833a 0x78413a8950998b 0x331e0db83af0656) (w 0x12661e383c30931 0x3326228844f0d19 0x12ac25380ff0795 0x22ac152883e9997)) (q (w 0x333e2e285e0999b 0x272a06dc0db1985 0x7ec17c4cc38b56 0x15402b831299a3) (w 0x1a340d3854e99a7 0xd5c4204cd58d1e 0xd8c4194cd78ffe 0x336e31c867c99b3))) (q (q (w 0x337618981a3061d 0x14c44d185ef0969 0x338622f83fa99bf 0x338e22f81b70ac1) (w 0x25e21f4c05907d1 0xf441f9497999a6 0x339e0878a4e99cb 0x33a608780fd0ee1)) (q (w 0x1dc2675c52315d9 0xc3a676c2d905b6 0x1e62677c38f05ae 0x3f44024cf185b6) (w 0x2e405b85e099e7 0xcec0ce8c2e99eb 0x244c23f891c833b 0x33e621a846a99ef)))) (q (q (q (w 0x1c267dc501150d 0x33f60b081630182 0x1b5a67fc45d07e5 0x329c09e4d01804a) (w 0xdac0db86b4994f 0x3252681c3b1076e 0x240c5634c9585a2 0x2b464488ad0958f)) (q (w 0x233a56dc83d15b5 0x16d45a248cf8ca6 0x21e0888086968b 0x1fea5fdc37d17f5) (w 0x1444ac47fb8c6a 0x2fe616e8bf892b3 0x25d2504c6351411 0xb7c41b49758c22))) (q (q (w 0x3416307857a906f 0x26325b3c63d16cd 0x1df446f498d99a6 0x2f863fc8be091bf) (w 0x2fba5f6c8fd17d9 0x1344e64bef9212 0x290630a8a40939b 0x332a600c3c71801)) (q (w 0x111c57a4ccb8c32 0x1c6638c875095eb 0x32623a8c6271891 0x189c49d4c49809e) (w 0x31ee2238c7a9277 0x31a2571c44315c5 0x188c66f4c698892 0x2bf62238afc9933)))))) (q (q (q (q (q (w 0x2aea5dfc5eb177d 0x11dc6564abb8bde 0x2e7e2238b9e995b 0x2f325adc44716b5) (w 0x2d4c59f44998932 0x2f361578c6c967f 0x31524eecb3713b9 0x19545684c558a62)) (q (w 0x25d2636c6570ca6 0xf1c4e6497588fe 0x2aee2398aba939b 0x19ca5cfcb53173d) (w 0x337e4fa86110a26 0xcea465c1711195 0x30922cdc6590b36 0x2a240dd4c258c4a))) (q (q (w 0x1514268856c9513 0x342618e83109a0f 0x253a360c6c10e55 0x1972685c20703fe) (w 0x19765b7841d0836 0xc3c0fc82890755 0x13ec4bd4d0d99ba 0x344628186689a1f)) (q (w 0x344e36886e3024d 0x4aa68ac111095d 0x19f2095c545090e 0x2f5a68bc681050a) (w 0x98c3324bd785a6 0x346615f833105ca 0x12a268dc3df10e1 0x11bc24a4d1d886a)))) (q (q (q (w 0x348638082269a3f 0x17542ad4d238d56 0x3496321852f0cfa 0x15842ad81b315e9) (w 0x2bba57ac5d50b92 0x3b424a4d2781ca 0x144c2918b029a53 0x34b61bf89b09a57)) (q (w 0x1992522c0651489 0x16fc00e4d2f8bce 0x18e44d14d318b6e 0x208c15589229a67) (w 0x83c2df89f09a6b 0x218c155880c93e3 0x34e6155892c9a6f 0x1aaa69dc3e71489))) (q (q (w 0xc3a69ecbd501ce 0x18cc1158c5d02a6 0xc242f6830082a7 0x5160a2823c8603) (w 0x248a184c1a90769 0x244443187df19f6 0x350622e85da9a7f 0x3322696c2c51a59)) (q (w 0x31b434b4cc98c56 0x34ca6a1c36706d2 0xdd44d84d4586ce 0x42c52049b1857a) (w 0x3526151897a9a8f 0x242a6a5c0cb060d 0x18fc31c8ad113b2 0x1064227840f08a2))))) (q (q (q (q (w 0x2a6c1814d4d882e 0x2a6254dc44d08a2 0x161254cc44d08a2 0x6dc36a4d4f843a) (w 0x354e14e8b2a9aa3 0x8fa6aac3670761 0x230435a4d5780c2 0x83c3ab4d5980c2)) (q (w 0x3b45014d5b842e 0x280631a8a009abb 0x350a6afc20305d9 0x350e227840f08a2) (w 0xb3c6b0c31b05f1 0x2b0e56189e09ac7 0x31ac64480e31a15 0x7d41174d6585ca))) (q (q (w 0x35a624183ce9acf 0x28326b5c4f714c5 0x6d462d4d6d9a16 0x87431585849adf) (w 0x113622684510606 0x35c615e89030c42 0x35c46a1c62b1a85 0x2a6c62a88f69ae3)) (q (w 0x11046b8890b06ea 0xaf415588bf0f42 0x23de48188ff0c42 0x23fc54dc2ab13a9) (w 0x1a643258cc89ae3 0x23dc47d8d711216 0xd2456848f7920e 0x106420b840f058a)))) (q (q (q (w 0x113447b885b120e 0x11366a189030c42 0x11362268d711215 0x192c47bc62f0d2d) (w 0xb9a481c44f08a2 0x2e8447f4cc981ce 0x2b441a783149ae3 0x106420b840f06de)) (q (w 0x35c41b389031216 0x1136483844d10ee 0x11344548343120d 0x216c4ae883c9207) (w 0x240c448835506b2 0x113622688a9120e 0x242c4ec8a3910ed 0x113c22882031396))) (q (q (w 0x78456e4903889a 0xd2c18a490781d2 0x25326b8c83d13b3 0xd7415c885b1552) (w 0x16842d5883d06ae 0x23fc054809f0cca 0x5e4554c44d0c7e 0x2a400c825b02ea)) (q (w 0xc9c05381770832 0x9f456e4175882e 0xb9401781e11ae7 0x255c198832d18d6) (w 0x22fc3d082bf1a32 0x3466226863f11fe 0x113447f85ab1205 0x2b440b783149207))))))) (q (q (q (q (q (q (w 0x106420b840f02ea 0x216c481883c82df 0x5d456883470696 0x5d620c8417081e) (w 0x29c0ba816f02e5 0x355419d40a7882e 0x22a42d586650c6e 0xcf441e8bb304ae)) (q (w 0x11340548419068a 0x2aa2053c0a711fe 0x27c2078365010a 0x2244007844d0cbe) (w 0x106400c80a904b6 0x168410a827082df 0x5bc1ae80830cca 0x3c04f840f0572))) (q (q (w 0x18fc20c80a904b6 0x6416a80a71122 0x1c3441e4083889a 0x224431f808306a2) (w 0x23fc22682d5014e 0x16a46b640838032 0x264c33282e509c2 0x110431f82bf1a32)) (q (w 0x31ac06488bf0f42 0x23fc226808310b6 0x2b444818d70814f 0x103c041885b014e) (w 0x15ba041c4170832 0x6a427b86970d42 0xec41db866706ce 0x1854479818111f6)))) (q (q (q (w 0x113c22888a90556 0x17e46a6865f0896 0x29e22688ff0bf6 0x5be41e83570629) (w 0x106420786650b56 0x113447f8d4d082e 0x1132053c0a702e7 0x2e820bac8ff0e1a)) (q (w 0x240e34b88f386ce 0x2e8c1b388f71215 0x23fc22784511742 0x2b42228c1731152) (w 0x5d441e845113b2 0x353420b8419081e 0x13ec6404175889a 0x6a427b856f11f6))) (q (q (w 0xedc607866706f2 0x19942d485a30762 0x103c636890b0d42 0x1e84220844b089e) (w 0x11346a6865f117e 0x23fc15583ad02ea 0x96c01f82708883 0x15ec54c822b0eae)) (q (w 0x16842d5883d1ab6 0x29c6a680830cca 0x23fc05483ad0572 0x10642208327013e) (w 0x22a2041c175089a 0x5ba041c08302e6 0x106420782bd03b2 0x27e0418877082e))))) (q (q (q (q (w 0xd4444889e51079 0x216c22688ff067a 0xf242fb409f813e 0x27546a1890a814f) (w 0x27c45482ab1742 0x20e47f808310ee 0x344204fc5a90cd1 0x77c4a840a98b52)) (q (w 0x5ce05883fa82df 0x3ec33384e11799 0x20720bac32d0762 0x133c6a340838106) (w 0x9c609e816084b7 0xae607180e90d6d 0xec21a8c1b71769 0xb5c189440f86d2))) (q (q (w 0x10661b783b2882f 0x149c28985230629 0x149428a8b248883 0x24aa225c915100e) (w 0x157a226c2ab0c3a 0x24c2227c55d084e 0x114648988050a4e 0xed2350cb771259)) (q (w 0x24ac4758d6f0cf2 0x113622681b50c3a 0x19e6226861d1249 0x24c4290861d1009) (w 0x2c8a33cc61d0cf2 0x113449285ed099a 0x1d5e30e8623123a 0x193c3d0c3db158d)))) (q (q (q (w 0x1e6416c860d0c9a 0xeaa40ec0430c22 0xc44116854712de 0xb6c09987fb153a) (w 0x25d430884a7103a 0x1d5c632891319ee 0x249448e83251102 0x19d409f82e30c36)) (q (w 0xeb431186250c3a 0x18744988679089a 0x19e630a84aa8a8f 0x1d5e2f682e701c2) (w 0x113449284cd08fe 0x3184311861d123a 0x244a226c5470bce 0x1874226854798ca))) (q (q (w 0x3b42f58a3c889b 0x151e30e85468ff7 0x27c440ec1d9108d 0x201408780fd0f32) (w 0xf6c30a85ed095e 0x20f42928804907b 0x183432c865b158e 0x220430a861b05ae)) (q (w 0x151c2468cf70c4a 0x8fa41ec61d0c46 0xd6442382030542 0x113445988eb00ce) (w 0x24c430e892b0c3a 0x33cc3cc444d8c3a 0x12bc2bd820f042e 0xf441fd485b8c2a)))))) (q (q (q (q (q (w 0x34bc2d0885b10ef 0x24ac22e870d108e 0x23ac033844d0bce 0x151c311848d19ee) (w 0x8ac55a485b8c3a 0x249426687569123 0x123467b891d10b6 0x151e30e85470c46)) (q (w 0x20f444d89930899 0x11362a384f70c3a 0x2b1a2a3c9571021 0x12aa3abc5130a46) (w 0x201241ec4a70086 0x12a242dc0e112ee 0x113441348a987a2 0x25a4262444d8c3a))) (q (q (w 0x195c16e8a52917f 0x23ee5f1896c91ef 0x2aa0e0c0830381 0x20c0e340ab8106) (w 0x71604181c4838f 0xe8a47fc0831319 0x20c53943a38106 0x76041801c9217)) (q (w 0x6a4a8c08315c1 0x20c009401b8106 0xe4e04183928027 0xb8209ac0830269) (w 0x20c65d42e18106 0x20e0418d3092db 0x26362b084dd0a7d 0x31e24ecc4a10af5)))) (q (q (q (w 0x2baa539c5e70bda 0xd8c3fe4a998a46 0x286a554c915107e 0xa945954a1b8406) (w 0x2dde13c8c7495c3 0xc3265dc18f0299 0x31d2679c05500ae 0xecc14b81ff031e)) (q (w 0x33041db82e517d6 0x6d44778067029a 0x23743df85ed1252 0x330622688b71212) (w 0x20f44fa8be30c19 0x186c308851918a2 0x133423f8a0f0f82 0x1134499861f1242))) (q (q (w 0x34be30a8a729a33 0x11fc2668d19126a 0x3304499861f1242 0x2a9448b4cc1889a) (w 0x17b44158cc11a33 0x2cb44954cc1889a 0x246a698c8b3124a 0x293a6a1c1b51636)) (q (w 0x38400f880307be 0x21fc66282d905b6 0x4fc3108b2d11d2 0x186c6a1847f0c1a) (w 0x34c430f86110c96 0xf7c67387f0949f 0x183416c82db0ee6 0x293c456886d08fe))))) (q (q (q (q (w 0x187c308864b0c36 0x293e09f8d310c42 0x1f4c1ef8ce71001 0x11fc30682d905b6) (w 0x186c527887d1232 0x188430f86110c96 0x293e660813f1a62 0x331617380e1095d)) (q (w 0x20945098ce789ee 0xb6416d875f07be 0x18442f6861b0c1a 0x208423f8621101e) (w 0x208c40c81b50c3e 0x192c5278813104e 0x7ec45d4a4f9982 0x33c26a6c5a11a8f))) (q (q (w 0x38452f4cf185b2 0x356e16b860c9aab 0x85c350c6a11175 0x1ea4155884907be) (w 0xb6416d83b7142e 0x43c2574d6f9106 0xb6416d875907be 0x35c630a88730fee)) (q (w 0x63c6bac95907ed 0x12bc1d9814d07a2 0xb9c154829701c2 0x187c2f68067076e) (w 0x6c00e87589aef 0x38425783df07b6 0x183421e865314ca 0x188430d8d771ae2)))) (q (q (q (w 0x35de23f81b50c2a 0x35bc30686530895 0x11fc6bb84f714ce 0x187c246861b1a86) (w 0x299e0da86150c42 0x22c26a1c6571ab5 0x38c6858a0d18d6 0x255c172850309f6)) (q (w 0x11fc6a188871326 0x1e4445a88ad10da 0x186c53388a71142 0x188430f8cc10bda) (w 0x7fc46b4a678c2a 0x3ec5f58b5705ca 0x225c17380e901c6 0x21f448c847f1a86))) (q (q (w 0x186c30a8a67115e 0x293c66085e70bda 0x299e69886210c3e 0x140c27d8bcd1049) (w 0x20441db80fb0cce 0x17b430d86151a86 0x205440d8cc10bce 0x203c40981b50efa)) (q (w 0x187c410847f0c42 0x299c4148823104e 0x2a944884a4f949e 0x293c0da85ed1636) (w 0x34c6632881e94cf 0x22aa533ca4f14ce 0x293c5338d5b98ca 0x299c552890e94cf)))))))) (q (q (q (q (q (q (q (w 0x2072527c5ed149e 0x192c2f689430b7a 0x299e2f68b230d32 0x2c8e5278cc1104e) (w 0x35be28e850f158d 0x216a6bbc5e712c1 0x244c48e8cf7099a 0x25e6115897890b7)) (q (w 0x18346698483079e 0x12cc313888119e2 0x22ec1ef8a6510b6 0x7ec30a813f0c36) (w 0x23ac1558067047e 0x19543d0485b9226 0x35dc42d88bb0ca6 0x23ac033823f03f6))) (q (q (w 0xc9449589130556 0x293c660813f05c6 0x22cc5918931104e 0xa0460f47a198ca) (w 0x7fc42dc23d009e 0x2fac1728185028e 0x2dfc5d083b705ce 0x1e8431085ed0556)) (q (w 0x307e34c892c9647 0x15b406b817b0229 0x14644ba8985107a 0x5ee2a2847f099a) (w 0x246c496860f1222 0x18440bd4975983e 0x4fc171897482f7 0x1e8430f8a4f1982)))) (q (q (q (w 0x133469749759646 0x187c48d891108fe 0x1e845278b2312ea 0x1a640bd497598ca) (w 0x146c45483f682f7 0x19c4f580e10fe2 0x26141f18117114a 0x186c23f84cd12c6)) (q (w 0x356c30f88ad0a8a 0x258e16b89a09153 0x293c66089751151 0x11fc69748a98f42) (w 0x4fc0bd882912eb 0x187c41084cd05c6 0x1e844548a4f1982 0x20723d0c8a91a62))) (q (q (w 0x20763d085ed06b2 0x1c344028357108d 0x38453248a98bce 0x24c4454892a9343) (w 0x29ca40ec7a1103a 0xd644254a4f88fe 0x183416b889f12ba 0x187c490861108fe)) (q (w 0x2c8e226861b141e 0x43c660c4f71499 0x1d9c697c99307be 0xb5c16d82d9113e) (w 0x283c30d86150c1a 0x187c490847f027e 0x1e8459189351012 0x2562591c44d103a))))) (q (q (q (q (w 0x356e57989f9035a 0xf6427b842d0cc5 0x38407484af1af3 0xf44391871d1ab6) (w 0x2da456683fb07ce 0x19c30f85e708ba 0x11fc477892f1af7 0x24d448b861f1242)) (q (w 0x2c8c2fd89f5089a 0x20742268929122e 0x112c2e78ab89647 0xf7c08784af09ee) (w 0xb6449687a908ba 0x11fc30688ed05b6 0x249c441891f072e 0x188430f861b06b6))) (q (q (w 0x7643f44ab98c2a 0x35f62f689990b7a 0x1fb46bfc5cf131d 0x35f42918513062a) (w 0x35f634d86150c42 0x148c6c0c5bb1331 0x35f43d04d838c2a 0x1e8455c8807103a)) (q (w 0x2b3255ccb23103a 0x350a5b4cb691ab6 0x2da4472888d08fe 0x1c746bc4d5b92ae) (w 0xf9c1e887230952 0x19c22e8acd07f6 0x4fc2f388e509ae 0x35c4550888c9af3)))) (q (q (q (w 0x11fc6bd860d1a86 0x356c07080e91af2 0x1854310861f0c36 0x21cc23f8d7a9ae3) (w 0x2c8c3108d7114fa 0x35e640e8ab90c2a 0xf7c0878cc10ccd 0x21fc16d82d9003e)) (q (w 0x186c48d847f0c1a 0x188430f813f0bce 0xf2a660c81d0c2a 0xf6c210801b003a) (w 0x35e46604d7d87be 0x34bc3e94cc19572 0x350c16d82d9112e 0x246443e847f0c1a))) (q (q (w 0x187c09f861b1982 0x2ae4591881d0c42 0x35c44014cc18c2a 0x330440086210fda) (w 0x2ae655c8b23103a 0x198a660c61f1235 0x1c741ec842d0a06 0xfec07483e70e46)) (q (w 0x19c22e8b69159a 0x179c1ad891511c6 0x1ff43d089110c3e 0x2ae640e8ab9121e) (w 0x1ea44f8895d1091 0x112c257810f01fa 0x2da66be889d164a 0x22e44708d651ab5)))))) (q (q (q (q (q (w 0x17b430d8d7b0f36 0x86a697c61f0bce 0x3844da4d5b8026 0x181c2fd89571326) (w 0x17ec6978899136b 0x19546be86570c0e 0x26d44354d2f8ca6 0x35f432b86211a5e)) (q (w 0x225a6b2c6530caa 0x20745b48d65136a 0x195c32586070bf6 0x2ae432986551afa) (w 0x34bc3f64b699646 0x207440388010c42 0x2c8c55c8b690c96 0x25741ab883e96d3))) (q (q (w 0x195c5b487fd1126 0x2ae63d08b231572 0x2ae2591c2031879 0x743e94ab998ca) (w 0x24c25b4c01b0026 0x299e226893314ce 0x80c11f82a1125d 0x23bc03383591096)) (q (w 0x1dba697c44d126a 0x3596009801b003a 0x250c1cb85b5197e 0x186c4868a7d1b06) (w 0x21e24a1c69d0c3e 0x250c0bd89ab072e 0x247a4a1c69d0c42 0x187c4a18883178e)))) (q (q (q (w 0x129a4a1c69d0c42 0x2c946be84cd0a2e 0x194c32a8915123e 0x250c2fd86070c96) (w 0x14746c049438c3e 0x173c6b24bc78c1e 0x29f41cb898f197e 0x35c634e861f0c36)) (q (w 0x299c6978aa51285 0x250e09f82e30bda 0x1e824ddc4cd1375 0x35524a1cab91286) (w 0xf7c41e84ad09ee 0x183416d82d90ece 0x186c30a847f099a 0x24cc30f8921141e))) (q (q (w 0x11342f68d19089a 0x25da533cab91286 0x13342fd86071342 0x1134499861f1242) (w 0x245a4bbc44d1012 0x1134533897718ca 0x2ac405549779572 0x15cc25384690c16)) (q (w 0xd040bb4a678a2e 0x2ac4055807d02fa 0x1f63058483093e 0xe6c09b80dd118d) (w 0x261434e89ab072e 0x71a06ec4cd0a8a 0x129c533860b1562 0x12bc03e87fe826f))))) (q (q (q (q (w 0x4dc2b38a6501c2 0x15242e883db0c2a 0x1a3c53e8d71121a 0x186c4d58cbf0d22) (w 0x1f630f869d089a 0x29f443c847f01b9 0x4fc30d807d072e 0x25dc40e8c650c42)) (q (w 0x203ec7a11572 0x4de3c580dd838e 0x250c1d684c900f9 0x35f4662407d8f42) (w 0x127c632890c893f 0x194c30385fb0bda 0x187c4bb807d0caa 0x1e841d684c9103a))) (q (q (w 0x35f4628449f9286 0x6c00f4567899a 0x1a4c2e880dc94cb 0x2ac42b3869d0a8a) (w 0x4fc2b385d1026e 0x182440e8621089a 0x195432986570bf6 0x127c2a2869300fa)) (q (w 0x1e8455c89770d3a 0x250c3d083ad0992 0x11a4264856e81bb 0x1e2c58180ab038e) (w 0x1a2c1cb839b0732 0x1f4329865501ba 0x25dc34e881d0c42 0x250c55c87a1075a)))) (q (q (q (w 0x3763298d7e80fb 0x34c209bcd1d0ae5 0x1a442a58b2f1b06 0x208430d83970c96) (w 0x20a434d80dd0c3e 0x20ac4138621101e 0x127e03e87a1089a 0x1c941e883e707e5)) (q (w 0x140c27d8a0d149a 0x3844c98c6b09ee 0x4fc2f6845d05ce 0x208c30f88151036) (w 0x127c03e8819104e 0x185423f8d431022 0x188440788250c36 0x20ac413861f1042))) (q (q (w 0x127a2b3c07d089a 0x127e03e88230ff6 0x1f424f8567103d 0xb9c076881e893f) (w 0x174455881c71376 0x3743498b2f0c12 0x1a742a28cbf1356 0x20844078397093e)) (q (w 0x209c415861f0c42 0x17b430d87a100fa 0xb6c508407d889a 0x127e243860c889b) (w 0x112a2b3ccf10c19 0xc5a3d0c48d0882 0x2da23fdc39f05ae 0x194c463481d8a46))))))) (q (q (q (q (q (q (w 0x25de2da857a9287 0x2b1a508c5cf0b09 0x1a643464a4d8b9e 0x2e8c44d4a678c96) (w 0x12ac08288049573 0x17b41724b6989ee 0x168421a857a98cb 0x179c062866508d6)) (q (w 0x15ec01d83e09a33 0x20141a58ab887c3 0x24ac6328203108e 0x347645988271266) (w 0x8da599c5891665 0x21b2524c3b11492 0x310a697c8b70c4a 0x6bc6634d318556))) (q (q (w 0x8b409680aa998f 0x334c485830f0622 0x35c603781669aab 0x2ff2687c2851a1d) (w 0xb9c172802f01ce 0x8ac5084bfd8bda 0x12042418ac716de 0xf7c1ed8cf10c1a)) (q (w 0x14344e94d798f72 0x15ec2df85b7158e 0x19546be4d7b8c2a 0x28326bccd790ca6) (w 0x35fe2f38c6b17ba 0xb9c0738d0b16ce 0x2ca659488469b03 0x1a946c2cc650406)))) (q (q (q (w 0x211a6c3c8270aaa 0x35e40fd82031af6 0x185426983e918ca 0x249403e87e10c36) (w 0x36066c08c649af7 0x1a644988d7b1226 0x17b46c389251256 0x1edc46a89011a3a)) (q (w 0x2e9c4234d7b904e 0x35e463281d903f6 0x18542f6861b07d2 0x19940fd8a30974f) (w 0x24c41f48d7918ca 0x179c30d8615174e 0x36140c08930974f 0x35e62f38ba71226))) (q (q (w 0x1a3a5d3cba7104d 0x333a526ccbf149a 0x25745944ccf88a6 0x2f1c526839f1136) (w 0x35e4492861b0c96 0x24042f68d80949b 0x24c449587b711aa 0x209c5d38913149a)) (q (w 0x159a526cd1d1af6 0x159e4898cf707be 0x211c2de857b17fa 0x183c63281fb0406) (w 0x1edc46a861b0c96 0x2ca617d86750c52 0x33dc30a84cf16d1 0x2da625985011226))))) (q (q (q (q (w 0x33da5d3c5550d49 0x151426884c517fa 0x186c5948ba7124a 0x4c441387b711aa) (w 0xbec314807d0fc2 0x347433a8a4d0966 0x12b40848cf09653 0x33dc2b384cf0c1a)) (q (w 0x183c5fe84b31226 0x18a43db88d50c36 0x192c17d86750966 0x199a2b3c07d0fc2) (w 0x1f43f085e716d2 0x2b1c23485708c53 0xe9448585cf038a 0x181c24289ab0d1a))) (q (q (w 0x24942a284d1098a 0x2ca42b389310c52 0x209c3dc8d1d0c36 0x1f43f08a4d0262) (w 0xc4434584c48acf 0x34c2526c6090c0e 0x179c0c04b298b8a 0x33de005876896d3)) (q (w 0x35e61b8829b0761 0x26a26bdc01b0f49 0x36144134d81899e 0x24742688a4e9b0b) (w 0x1f842b388810c4e 0x35dc1f04a4f80fa 0x59c68c856b0a3e 0x20140e682e701c2)))) (q (q (q (w 0x34742a285ed149e 0x2204313891d09a2 0x7ec03e87e10ace 0x13f46bf43e198ca) (w 0x15f44814a4f8cce 0x17ec2fe84c10afb 0x1a942a284d107c2 0x1f8468e861b1256)) (q (w 0xc84313891d00fa 0x3614498882705c6 0x240e2b388811166 0x173203fc10100fd) (w 0x18a448e4d198b12 0x24c42b388810c4e 0x35bc68346299b0a 0x299c2e785d1038a))) (q (q (w 0xf826b7c5450f72 0x35bc49882e30642 0x24744818629124a 0x1f842b388810c4e) (w 0xf8630d8d1d00fa 0x11a456385111009 0x71405585711a0e 0x13142e785d1025e)) (q (w 0xf842fd85fd0d1a 0x186c31489250a8a 0x1f43f087b91a3a 0x159c4408627123a) (w 0x2da4498412f9206 0x249426789131b0a 0x189c48e812f09a2 0x1f43f085671102)))))) (q (q (q (q (q (w 0x74c0e180aa825f 0xf861ad88048387 0x125c02d80e102b9 0xf322b3c5eb07f6) (w 0x85c45d457181f2 0x22a409745eb87be 0x1e62097c9311256 0xc32314ccf11816)) (q (w 0x153405548a98afe 0x30e1df86910186 0x35f22a6c6531509 0x185425684ab09d2) (w 0x4be6c2812e89d3 0x2022481c1d9104d 0x764542c84b06c6 0x302e097861d0bda))) (q (q (w 0x11344e8c3df13a1 0x32c430a8581062e 0x293a68ec13108fe 0x245c17380e71a16) (w 0x302c49a8c651a3a 0x1efc2f385ed0c36 0x187c490890911ba 0x283c30e807d0fca)) (q (w 0x7644254c0b825e 0x4bc30e85ed06c6 0x18745b489349a3b 0x24a44048d1d025e) (w 0x302c26784d1122e 0x1f9430f89211056 0x302e097861d00fa 0x4bc30e8ba1116d)))) (q (q (q (w 0xd9c097861d1056 0x4bc30e892f1816 0xc744d081609817 0x187c4908c0b0262) (w 0x283c30e807d0fca 0xb6c24f49a1825e 0x15ec10782170ece 0x34764fa860f0b7a)) (q (w 0x212c68e8a951269 0x11742b3895d07a2 0x248450781310c36 0x24a403e87e50c3e) (w 0x1344497812f0c3a 0x2684267891711de 0x302c18e899d113e 0x248450781310c36))) (q (q (w 0x187403e87e50c3e 0x4bc30e882b025e 0x187458d88b68acf 0x159c0d4892f025e) (w 0x262a4d0c12f0c3a 0x262e18e81c3045a 0x248409885671342 0x1f43f287c10c3e)) (q (w 0x20ac0978a0f0c3a 0x1f8a2b3c12f0c3a 0x1f0c0708a73134e 0x1f6c23f85ed05ce) (w 0x1f430a812f0c3e 0x269e5fe86cc9343 0x17b407d8b5706a2 0xd2c3e34a0f8bce))))) (q (q (q (w 0x87411c82031817 0x1f341cf82d7061e 0x186c15587c3141e 0x1dd43e887d70ace) (w 0x4bc03e86210f96 0x3ec5ab89a69adf 0x1f7a4d3c5e70bda 0x1f744d087d91ade)) (q (w 0x29cc3f149a180fa 0xb8c2b389a102f6 0x187c3ed847f0c2a 0xc943ec812f00fa) (w 0x5ee03e87cf05c6 0x6ec05c806507f1 0x61439186f107ce 0x35be58d8ba117fa))) (w 0x187c3ba87d10faa 0x26842aa807d025e 0xc943e7817b0fbe 0xbdc07d05c6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281397801),(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(27,7969822190145161576581),(46,1004372544281559102),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(56,9664798852),(57,10201727113),(61,435807185773673309542933856309),(62,7986389017),(63,59243748473242993885773957),(65,130306759041187),(67,815240603533221972),(75,14942214005766452543494),(79,68727060791373),(83,122106009318114567425245218),(84,68727060832333),(85,95668115996806),(94,4169401032363879833612),(97,2854842514969543992762978494268262407537238150),(106,66498742336049359281422377),(109,117658147291287),(110,1153061708111552695),(125,549474892626935839),(134,53332488216599),(146,10256632915856673923090),(147,10256777044239291965458),(149,77078097811945552830734483),(151,8054038581),(154,5152341173534668555019712390946966),(155,633893310309008310702890549396),(156,963857191877664914),(157,963870386419859607),(158,963870386419851410),(161,1512804170622910521365),(162,1771072099553774870551),(169,7010587004608913285269),(173,9261256434031359631513),(181,1765480330611736622),(183,12961311711839042777250506621497425924),(185,360328106927726609),(186,170161456479510378529542199666225619288070),(189,7969858214541851533353),(192,68727664812117),(206,5071142201107727433211534411751570),(224,1013405584475791494),(225,869290396399902854),(226,1013405584475758726),(227,1013416030708703366),(236,29140413947945),(241,10773146265066383122436),(271,106115355811898),(274,1324083581899038754),(275,1324087980348203042),(279,100067236438178),(292,737829794609565677363315097612),(301,64987621946023566655037574),(311,65289853292827638014066824),(312,4381530368342877992108847482962066),(326,860285397108031651),(335,9224480056518225862803),(344,1582186420220897410657437207363590),(348,123615100264523036400721926),(358,572010484828954679),(368,5071211541165355067697820354396340),(373,32439150084116),(384,34088551759894),(388,88515048620080),(390,855785096552431766),(394,128657491853468),(407,4501537039771236974642),(424,62128917061649),(445,4612194978517299175441),(446,12953493548),(452,1582186424452580546205703156662278),(453,2555776748051376657561661292544006),(457,7121267469050499432582),(465,1148522920890466438),(480,89070240825411),(484,222108463161378),(485,887298196832829572),(486,109412279795844),(487,950348591616016516),(491,1459208065542299652),(492,1459212463857246212),(496,16980123768),(498,21878079559),(499,21878194247),(500,1753287),(518,14942340130748496445506),(519,35738087776304),(520,923326993851793540),(523,9076640358562769715350),(524,69823350923296),(525,986377388634980484),(526,1058434982672908420),(528,128657491853447),(530,17614096561584326929975633642000613382),(537,80999801004296306214174724),(540,134154177249421),(542,1148552060096667826),(544,139103926198485),(549,1135035763789889620),(550,109413689352324),(551,53332622811168),(552,121504357351508),(562,12396644407632368042000),(563,12396716473473078755344),(565,14027423888),(566,15034097808),(570,99517815881848),(574,15052948535398095282194),(581,981902380739747986),(588,144295842330118957532808900163662967341062),(591,9224480056517957402771),(596,990910679573102740),(600,382835107532316680),(609,999917878962077846),(612,121504424001589),(628,5192928282312435127891516791963796),(643,262472305979671137239970709570),(669,12913153249393756520478),(670,12913288357932669026334),(671,12913288357382577635358),(675,102258138480660),(678,1153061708850094270),(679,1008928926708973726),(680,1144037465621479582),(681,1144036915530088606),(691,17046626357),(696,7859209280796826443908),(698,69822948237334),(702,631424986976067847313338933289),(705,5172633493307947805233211659141270),(717,8744815141316914987162),(728,277331515939624790701357154348),(732,16980025384),(736,16980025456),(741,1648379043718709294),(742,1648386740300103726),(745,139654017663150),(757,129756667682949),(788,74355948497810650423132280),(814,42208100642531449852036821725117202564),(816,6678496064539347533868),(828,990910679573217428),(833,69826371108926),(834,46733808017428),(836,9482702919763586662558),(841,1153061708313116862),(842,68727060791341),(848,7859195771095509499948),(849,141300130111585),(851,163421384845592134983488684036),(852,54408008134612559711338537),(853,14499438098204019703812),(854,100065961246871),(855,222849155601905810708910620676),(856,14794586003383372529668),(857,14794766178158820032578),(858,14610172612439680614406),(859,15089733908562725355524),(860,2150158270771006118235230364327970),(863,3252489),(864,2679049),(866,3219725),(868,123158255108140),(869,14351918195407746891782),(870,14462598659850004201478),(871,544987237797502998),(872,14794640053176776130566),(873,224307486416930),(874,15089787958356128956422),(875,207993875130454222513822023684),(876,3252501),(878,3350805),(880,3252503),(882,4686022498755535527998),(883,3219739),(884,864793387331919892),(886,166075907614470545595699802427335911915538),(891,3350817),(893,3219749),(894,3252517),(897,3252519),(899,3350823),(900,3219755),(902,68727664943149),(903,33854018603825024037568558),(908,3286111874179291240596150509764612),(910,3219781),(911,3252549),(914,3252551),(915,2679063),(916,3318087),(918,262470492037476336092465086468),(919,1067472971340554304),(920,32040187080481120138575906),(921,4501537023824492797987),(922,218260172464162),(923,77077323026176458893041824),(927,3219805),(928,4353697344013394501654),(929,3219821),(936,423386197889835033),(938,14499618272979467206722),(939,1139539363417989240),(940,89070240825416),(941,774708206148550700),(943,89070240825384),(944,38387896044061079367925786),(947,1144003375592931454),(950,89070912028804),(951,963859390498111574),(952,810737003167514676),(953,864780198695960640),(957,954852191243370580),(967,837765198806908986),(970,819744202422255670),(972,89070240825464),(976,128657693253756),(978,729666712316706840),(980,1134996176338190460),(1001,1008895386771816544),(1018,423386199433338905),(1021,9408947465916823945366),(1035,4949452701291341407418559786696836),(1038,76473192175779618567659616),(1051,66498779234051551420006532),(1054,9003002018649834406021),(1066,531458844581601302),(1069,1582183945852049887877371298709512),(1080,990909029164671124),(1083,108307264643080),(1093,1053966022695403578),(1096,8670793971243444109475),(1105,1130522268021661844),(1108,1076464776895717526),(1117,129756667871396),(1119,628947897159993720095984803990),(1120,14647012061241271173124),(1121,986391134744920196),(1123,1126035161068748978),(1125,8191345281055680061597),(1127,140203572158634),(1129,20771479616322655426023469252228661254),(1131,554626153516774707917492453380),(1133,1130524467246309524),(1135,13904122818233013486354436),(1145,105010944286761),(1147,1148552059492458659),(1149,5071211541164580209859584888717444),(1151,74355727132375418508853392),(1153,65974254845997),(1155,144290690780524746841345679812003532783622),(1157,1148522920622030982),(1179,62126769553453),(1180,508942495980642349),(1181,423386197889835030),(1182,436896996973273119),(1183,11252865191024542220294),(1184,8389492795),(1185,9408947492307116638386),(1186,2150158270771006118228631549427716),(1187,864796144299327633),(1188,3691421716),(1189,77077212341178725563400278),(1190,3959857188),(1191,14647012050793696116740),(1192,609137229680181815514833797252),(1193,9224480056518225838227),(1194,53330676531225),(1195,3959857172),(1196,387348603703902224),(1197,193140408490553001469529890820),(1198,32439150157865),(1199,9003002018649833939091),(1200,15905824890),(1201,9408947465916891193494),(1202,702645110458195989),(1203,572010485164728352),(1204,139653010940059),(1205,1126034061691338930),(1206,70730204146705234585125013),(1207,9335160520959879241906),(1208,4612122914324044087316),(1209,9076770979996407218326),(1210,7969961830868788895797),(1211,1139544861915512996),(1212,609131183648982553635614556306),(1213,2150158270771006118235229424582662),(1214,4686022498754260066359),(1215,837758600931737658),(1216,7859114700806403817619),(1217,954858789118541908),(1218,9408839395470833500310),(1219,47834460618772),(1220,9003002020299303198868),(1221,7121267459704650645638),(1222,866596112242180292797012377630),(1223,9445881521099196866743),(1224,30240126828564),(1225,8389361723),(1226,128657491853424),(1227,1153061709319864540),(1228,9445881522748867313884),(1229,9445872513900344090717),(1230,9076667381809868628118),(1231,563003285440167968),(1233,572024229395619902),(1234,68010047053911997807755400),(1235,19773990635255529804315600903741767686),(1236,9335025397028340605081),(1237,9445881521098324631742),(1238,9408979025751650787518),(1239,549474892626976794),(1240,571992890495377446),(1241,64382199778489626327679123),(1242,9261224899483353440309),(1243,8389361715),(1244,9076770979992178516051),(1245,77380513734289397330321568),(1246,531458844581601318),(1247,69825297104947),(1248,571991241496346666),(1249,46733808017433),(1250,40136872591377),(1251,531476438915391510),(1252,1139531116543770772),(1253,8523849836),(1254,25692736069540179337207812),(1255,14352044320389790793794),(1256,9002984002601855688837),(1257,9003002020299303198916),(1258,69823350890544),(1259,572022031244574771),(1260,9003074078992651411620),(1261,9003002018649834406093),(1262,172883715516376600335676513985399561199622),(1263,2555776747748960717202868393869318),(1264,46732801245209),(1265,64874877435911),(1266,68727060521005),(1267,508960089106333704),(1268,135255903486023),(1269,328785314464317460),(1270,531457195314110505),(1271,216197523877076997),(1272,1098995420825493667),(1273,1144016568389640212),(1274,16980598910),(1275,382835108740366361),(1276,328785314934104084),(1277,382851052867067929),(1278,90713266470932),(1279,9076626847213795401767),(1280,7932955736791659724953),(1281,436884899660742676),(1282,75319768064036),(1283,3579096243393221804052),(1284,7969961829224420925593),(1285,1144019871287689361),(1286,14610298737421724516418),(1287,161993183967411375482650370651277851172870),(1288,1148553160681898150),(1289,508960090381426720),(1290,9076626847213796114495),(1291,35737148137504),(1292,139654956753022),(1293,292763115857453064),(1294,50583374045204),(1295,1004422576154566802),(1296,1582191373794443236556237485244420),(1297,9003002017000365596820),(1298,9999654962),(1299,62126769414176),(1300,391847256133091353),(1301,91812442480648),(1302,50583239565332),(1303,563017030879158357),(1304,134153573269613),(1305,508960089106317320),(1306,4169401049958951755801),(1307,2555863408085367002833756348465158),(1308,3691421732),(1309,67626139820052),(1310,563003285440184340),(1311,9002984002600916377748),(1312,65289853400927223948673158),(1313,9076622340864584368191),(1314,436889300727308305),(1315,531454996156563478),(1316,4989925902355422662305114845642760),(1317,15053020595190753755202),(1318,631425289207495738173727105174),(1319,980486294547425679350715498562),(1320,238717171549937672),(1321,1148555360309231794),(1322,391843405828882440),(1323,14351864145614343290884),(1324,572025880072405054),(1325,531478088451285062),(1326,6899884019419941470371),(1327,68725651185684),(1328,9076798002144061571095),(1329,8523849820),(1330,8634058123375895674992),(1331,9408979023553500029150),(1332,563000534513328169),(1333,508966138030923824),(1334,531472590490353686),(1335,68725651447876),(1336,9408965512754617630815),(1337,73752444949314399923789877),(1338,30240126902313),(1339,680108421227929682),(1340,50583374045252),(1341,9371954913421210411066),(1342,117659958976631),(1343,508967237542289425),(1344,247722721268752392),(1345,7969714099905612644361),(1346,139654956302380),(1347,563000536660877337),(1348,237708063293524588112805756934),(1349,193137990638882247014325813254),(1350,135253219131503),(1351,130856313733286),(1352,292183169190877664491053064261),(1353,631424986976067842365536960592),(1354,68725986992187),(1355,134706147934374),(1356,76473192162267170082390080),(1357,572019279445549097),(1358,999917878962176150),(1359,1153061709118423230),(1360,14832083003),(1361,414377898519330841),(1362,46732801359897),(1363,46733204037657),(1364,116556554731564),(1365,69827377856604),(1366,9408965512754416566462),(1367,8191327264457341984921),(1368,855784546460819582),(1369,855785096552530070),(1370,8670771450496058425507),(1371,32040186972370535933067268),(1372,6862760818550910754857),(1373,10404346509174205923358),(1374,81917307691044),(1375,67078128689202),(1376,508966136889843753),(1377,982950083301467685690076766214),(1378,1582191373794258791633498526580740),(1379,128657491853432),(1380,235228555994759613457901862916),(1381,68725651447828),(1382,4169401049959085973529),(1383,1107986675685154966),(1384,1053962173263855674),(1385,328785314866995220),(1386,2576059158259343650326785458044932),(1387,35738289020969),(1388,130299711848496),(1389,1053962173263740972),(1390,2150098839976533167854894152990724),(1391,2251510887994791519974630409420804),(1392,508960088569258009),(1393,2292174757820739162940200003551238),(1394,9297974263098257735804),(1395,277332120402480537225142599686),(1396,292766415063457833),(1397,1053962173263904832),(1398,1053962173263806516),(1399,50583239294995),(1400,328789163828871193),(1401,436871705521192977),(1402,172882219992894570350111999319061985173510),(1403,139104127500408),(1404,23576710133412747406344198),(1405,172882219932017626141809767078320173989894),(1406,2576128492272047016320048250077190),(1407,123314344747336099095494722),(1408,572010484828979259),(1409,1053962173263822902),(1410,1008892082800304153),(1411,572010484829003835),(1412,1139541012483833908),(1413,119688341966159519812812806),(1414,688333048816540436867087261714),(1415,2693463351933144473625),(1416,1677885447),(1417,4989943235028162873250335076589576),(1418,382835108404863001),(1419,9445881521099733065791),(1420,117656267980919),(1421,62126769381408),(1422,16980025464),(1423,572022027821768727),(1424,53332421550100),(1425,4169292952571235082265),(1426,1135035763589218428),(1427,69823350923312),(1428,8818052627322271965225),(1429,53330676416537),(1430,508960088569225241),(1431,128657491853352),(1432,572022031445876783),(1433,33854018617335822919680049),(1434,572022030372134943),(1435,69827176611919),(1436,88858040206233278605443080),(1437,237708063957665923211175526406),(1438,572024230804463647),(1439,14124629661441085538430061719322673156),(1440,139101174399028),(1441,139100301033524),(1442,139104127500400),(1443,688333048816540419273290604562),(1444,202684525636100104),(1445,427877700808679444),(1446,1139509672307753004),(1447,26391030816776),(1448,1139548708125802560),(1449,5704802324),(1450,10883876259756947587076),(1451,35738087710761),(1452,35738087579673),(1453,2515256504055474295104290190131206),(1454,20605184107796781495969785073182982164),(1455,46734747738132),(1456,139101375668388),(1457,1157564200911495232),(1458,802219301670051118574847000580),(1459,8389353557),(1460,68727463485525),(1461,166075907614470545595699802427335911915543),(1462,6510207008),(1463,619044377583409274917980520580),(1464,53331616079897),(1465,819754096349077556),(1466,1787970838340345860),(1467,106179065888221067641339624942728562917380),(1468,1837510434241421316),(1469,4501284809600976281623),(1470,508936997617082376),(1471,7583948848),(1472,139100369027116),(1473,16980025388),(1474,1157564200911765600),(1475,292756517445337105),(1476,139100368863256),(1477,1837537924649664558),(1478,16980025408),(1479,2147688455),(1480,819722210310119483),(1481,328785315336847385),(1482,26391030841349),(1483,1771072098454263242773),(1484,571992890763747369),(1485,1004372544080232510),(1486,138551418126388),(1487,37480611550194927575646228),(1488,62126769553449),(1489,572019279445581865),(1490,172876403707595627457809703618777637322758),(1491,141304157175905),(1492,139098421821464),(1493,283744370790965268),(1494,35665341036674993155678229),(1495,2150158270771006118239079124484100),(1496,118479416146543790589607942),(1497,864785694038827049),(1498,62126769307665),(1499,980472087565787576298069237766),(1500,1134975278569955337),(1501,436879402505281544),(1502,247724370804678691),(1503,75565981279679744934830142),(1504,815242252062326824),(1505,16978968616),(1506,8117522257818525302908),(1507,1153061709319774413),(1508,425883413369146834369548369936),(1509,17614096571487847502423012084151386128),(1510,20771479569277307081933198623699615750),(1511,7584186447),(1512,100063477383175),(1513,572024230268117079),(1514,6174711875),(1515,819754649997312054),(1516,6510313551),(1517,563017031214661709),(1518,563017031214604365),(1519,14499438109751106387972),(1520,47152018080079915230937104),(1521,887309743919513732),(1522,123157449801772),(1523,12147621932),(1524,35737349333009),(1525,35736879570961),(1526,33853834064318994309169168),(1527,628911625031406149845175746576),(1528,1099008064605298861),(1529,4686022498755333808183),(1530,12953493616),(1531,4686036009553142227003),(1532,1058448727910678691),(1533,12952436780),(1534,118781352485069115055480838),(1535,12961311729172319095035640455412973574),(1536,262469585527588075253608267780),(1537,193138595802885435365712404486),(1538,9076622342513851834518),(1539,77380661308244186231382176),(1540,1013427026160492697),(1541,842259452181970968),(1542,18445188599786478742658567536663199750),(1543,69823350825001),(1544,4501537032622934777875),(1545,572025879401341013),(1546,247715573772001300),(1547,69827377766485),(1548,819743653069250706),(1549,110621361583210181670862894),(1550,4169459596754308956169),(1551,1157565307067269232),(1552,23576045938032255156076560),(1553,61026049794084),(1554,571992890495377430),(1555,1135009369202589819),(1556,128654404575399),(1557,53330676531231),(1558,53330676473887),(1559,5071142201107727433211534411808914),(1560,1058441031262027910),(1561,6862697755510334504992),(1562,9335160520961557151922),(1563,9003002018649834152084),(1564,972895731105652759),(1565,4169292959168036372505),(1566,4169292948172920094745),(1567,77380661420849021732085950),(1568,572017632325853267),(1569,508967237542551600),(1570,11990680904179520684036),(1571,531476438915112982),(1572,1582191373794258791636246970105860),(1573,76473561088140345507201172),(1574,604180029024783596613562187909),(1575,2576170576490284032236265043787782),(1576,9003002018649968648388),(1577,531476438915391558),(1578,21103786585557416757035583448711299078),(1579,609131789255712101706524459157),(1580,9002984002601856040981),(1581,508960090515644448),(1582,104465886896278),(1583,837760250198573100),(1584,14832083066),(1585,10256632915856673923093),(1586,7986389028),(1587,14647012061240600199174),(1588,2576145827663652890332513010057222),(1589,8389533803),(1590,140204578537530),(1591,21103644591356310488466182758950109190),(1592,12961311729173830436795617726582358022),(1593,20936923122511246352476432229346639878),(1594,12961311729172318836749695477174288388),(1595,14647012061240264695814),(1596,604180029024783564175887999026),(1597,2150175607069896720337866078683142),(1598,1004420376862843026),(1599,53330676359185),(1600,144295842289536806560234485344763241545734),(1601,17614238560734473457059873699916021766),(1602,238718271330000935),(1603,4353724369459785146409),(1604,119688268377364150849486914),(1605,8389402715),(1606,118780098020886115820675078),(1607,105015575634082),(1608,563003286044188704),(1609,4612122919273994133529),(1610,99517815881786),(1611,292170473846228521325665894420),(1612,572010484829044798),(1613,118781573940590636859768898),(1614,14462814860124271362078),(1615,391847256133115929),(1616,8389484589),(1617,53332622319625),(1618,554007631661555734),(1619,4381530368342877960579801465110664),(1620,20936923117559486195339417478492135430),(1621,1153061709118185647),(1622,35666890761363059643064389),(1623,8389492787),(1624,968391031162069145),(1625,508960090515800137),(1626,563009333223923732),(1627,819684822552518693),(1628,819749693805731877),(1629,283744370790965256),(1630,4686022500403527557175),(1631,9445881518899301408958),(1632,117655865319536),(1633,69827377897517),(1634,73752592523266994364391474),(1635,11145031676969329415326203763697160579795533217796),(1636,46732801359891),(1637,544758907139085341769740632196),(1638,7822284272946888998961),(1639,1076475217490837552),(1640,9002839869819446263845),(1641,1107986675685277831),(1642,633902378359595186578265948374),(1643,117660696887340),(1644,1139516269377617964),(1645,572025880072536158),(1646,9076626847213796245663),(1647,9445872506202085826686),(1648,436889300592893960),(1649,436899746289295377),(1650,108307264643142),(1651,73752334255331460054949938),(1652,7859123712404174839860),(1653,76473192162267170082291764),(1654,824257699868868660),(1655,9076667381809868628134),(1656,100617327509624),(1657,104465954168967),(1658,508967238280421393),(1659,13540207406371123019780),(1660,14027366544),(1661,563003285439946777),(1662,7969822186296669536388),(1663,508960089106333764),(1664,207993875130454222513822048262),(1665,980477830443131674390876635142),(1666,139104060211364),(1667,77380661308244735919653017),(1668,74356059205296692592320662),(1669,119988322805682997972582406),(1670,42207978814358774201044346730204922019),(1671,1393947677893315411185873823138376547330818054),(1672,68726725288013),(1673,1744480360882367976155257424183302),(1674,73752592523266994365440157),(1675,572024230804963375),(1676,1648386740300128302),(1677,990909028023566469),(1678,628950013591830270893461184638),(1679,116004651442196),(1680,1765440743830511650),(1681,163424407381511107640194809860),(1682,38387748713332559537995867),(1683,50583239335955),(1684,414377900465627161),(1685,9335106465120168362038),(1686,69822948237350),(1687,1144019870683160640),(1688,4169459609948582846505),(1689,572025878663061566),(1690,123151745294385),(1691,98960409002033),(1692,1134975280180764713),(1693,12027714032506381869073),(1694,973048679308345234545711300612),(1695,8265096207109129740400),(1696,508967238280945737),(1697,9408947497254717448375),(1698,860257356205531223),(1699,129756667871269),(1700,144294678971646624732516993322805295824902),(1701,4353679326865300561939),(1702,117111142588453),(1703,135255903748135),(1704,1012664271464551554390421651462),(1705,436884901003075609),(1706,77078097627279823683657872),(1707,328789163828871173),(1708,106180229023564608858589108253176358838278),(1709,70730204146705235658973346),(1710,3579051192005664382998),(1711,29140078370836),(1712,73751227320072757449007252),(1713,9002835366218879410324),(1714,1053962173935091798),(1715,100067236470951),(1716,959382729979379844),(1717,14832099453),(1718,17614096554156082120614530692296097798),(1719,1327048162894900788223637211032875416351342598),(1720,65288783381669163501232261),(1721,2150098845114467901217068145491972),(1722,25994598652619354292748296),(1724,62126769496111),(1725,70730204146695338711875608),(1726,128657491927237),(1727,980486294436718180666310246466),(1728,1139528917520195737),(1729,1153061709319676109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373496,get4 s2373496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc10183631081 0x2686097861f18ca 0x2e843038b171885 0x247c35288e514e6) (w 0x246430a82ab1342 0x186c097861f0ace 0x4bc30f890d1236 0x274630a89d0962f)) (q (w 0x1a2c2748c5d0ae1 0x113430686530d0e 0x18540988cb1098a 0x1fb2274c47f13a2) (w 0x186c2b384e91352 0x220a2b8c12f0c42 0x185423f857114e6 0x188430d856709d2))) (q (q (w 0x279a2b8c17b025e 0x57c142805b12b2 0x6bc0db8ba11886 0xb9c1db80e10352) (w 0x17b447189110556 0x188443c81310c3e 0x2c5c2b8890f025e 0x13a4455457182f6)) (q (w 0x186c2b888ad10da 0x159c09786210c3e 0x34c4472457182f6 0x2e8450789df050a) (w 0x187458d81af036e 0x232447a87ab0c42 0x187c48d812f0c3e 0x187c4568919025e)))) (q (q (q (w 0x7240af4687825e 0x216a345c10100de 0x16c5d08b7f169e 0x6bc0db80e102be) (w 0xaac58d82e70352 0x29ce1b1884490b7 0x216c0ec8b179006 0x4c409786210bda)) (q (w 0x8f41408d209aef 0x16c5d08bfd169e 0xb9c0d480e102be 0x18842f682ab1636) (w 0x23343d78923025e 0x35de0988d771a43 0x216c6c2cb691259 0x4c409786210bda))) (q (q (w 0x5ec0988d211aee 0x32e2343c5710d0e 0x17b43f682e506c6 0x220a42dc12f0c42) (w 0x1a1c43e885b16d2 0x1a1e2b8812f0c42 0x16842de8bb30bc9 0x33660ec8cd890b7)) (q (w 0x348634385ed0fe2 0x22bc69081811169 0x15c62f385710d0e 0x341c28e801312a1) (w 0x130c2428059038a 0x1a1e2a28699130a 0x341c287851d1605 0x1a1c02a8131038a))))) (q (q (q (q (w 0x151434685cf0ba2 0x186c32586991342 0x5ec2b3812f0c42 0x23ec3b749518ae2) (w 0x15c11588bb07be 0x1dbe30a8a110b6e 0x35f46b285bf1175 0xb6416d894a91f7)) (q (w 0x150c24089d10c1a 0x1dbe30a876f11f6 0x1dbc329865511f5 0x31940fd82031082) (w 0x29f42b3861b07d2 0x293a3b7c12f0c3e 0x246c17380e7129e 0x1eac632820703fe))) (q (q (w 0x1dbc48688c911ea 0x4bc30f85e70bda 0x1dbe097861f123e 0xe962e883a50d2d) (w 0x226247dcba11221 0x23f446887b3134e 0x242c05688fb1742 0x1642c18367073e)) (q (w 0x2614261860b0c0e 0x1dbc2a2813109d2 0x7247dc61b0ace 0xfda4a5c6530caa) (w 0x1cac24889a787ce 0x59c35b866700b6 0xb9c0e680e101ce 0x21cc4ba88790fda)))) (q (q (q (w 0x220c632820703fe 0x23ec3c4886f0642 0x187c17185e70bda 0x5ec4a885710ede) (w 0x1a1a3b7c12f0c42 0x1a1e2a28a670b9e 0x1fc407080bf02f9 0x22d426482e70ad6)) (q (w 0xe7c48581770d0e 0xe942c181c5074e 0x182c303848500b2 0x4ac09889850986) (w 0x1dbc456886d0a8a 0x17b430d817b0ae2 0x4bc2b386210c3e 0x199c6878d308257))) (q (q (w 0x6dc2d185a91742 0x246c58d8665035e 0x23d43d585e711ca 0x268448f89191192) (w 0x5ee097861f115a 0x24344728d6f1235 0x23240bd855509a6 0x1f445687db0f56)) (q (w 0x5ee095812f0c3e 0x1f42f681d91751 0xf444ac83f2838b 0x34c42b8c57b050a) (w 0x238c1a885bd08ba 0x1dbe307890f107e 0x1b3403582810479 0x22e452b86ab0d76)))))) (q (q (q (q (q (w 0x216c2b848fb8f36 0xd4447d845d1a62 0x15c61558b7f0c1e 0xf9c0dd83d11389) (w 0x16f439186f10af6 0x1ebc42188e717fa 0x1dbc0738571119a 0x1f458d8ba1030a)) (q (w 0x764173860f0c3e 0xb940ff820703f6 0x200a2b8c12f0bda 0x15c458b476f86c6) (w 0x17b40e284cf03b2 0x25ea2b8c17b0256 0x16a427d885b86a2 0x199433387df0b46))) (q (q (w 0x350c3e680fb16ae 0x17b430d847f0c2a 0x1f5c0bd85670bce 0x136403e87750fa2) (w 0x4ac03e87dd0fc6 0x6bc60648fb8ae2 0x2e841a88d3118d6 0x140c48889519636)) (q (w 0x1e9c471866709f6 0x243c48a88f1118a 0xa144ef4a4f8bce 0x1eec4768a0f1a62) (w 0x2e845b48b7f11b2 0xaac58d81af036e 0x361409786210c3a 0x23ec0bd84cf149e)))) (q (q (q (w 0x119a507c12b0ae2 0x35fc1f383f3138a 0x1cec21784fd0922 0x19943338d0b0e46) (w 0xb9c07382e517fa 0x1ebc49388e708cf 0x293c50788f9119a 0x179c2f688fb099e)) (q (w 0x5ec095812f0c3e 0x2da443c48fb8ae2 0x1f2c43e8883099e 0x4bc310807d11f6) (w 0x15c62b8817b0256 0x16f41f38ce50af5 0x7ec419872308ba 0xb940ec8bfd1162))) (q (q (w 0x228430f85ed0c1e 0x133c45588af0f22 0x4ac03e87cf114a 0x23ee097857102f6) (w 0x22ac47d8b691169 0x15c43e788af099e 0x15c60bd812b00fa 0x1a644d588f30fbd)) (q (w 0x119c3f148fb8c96 0x1f3c3ec87d511f6 0x13343eb87d10eea 0x5ec2b8855509a2) (w 0x1f42f385ed0256 0x4ae09785670c3e 0x5ee009801d1af5 0x70c0618a2502b9))))) (q (q (q (q (w 0xe5c098831d19e6 0x192c65585ed0c36 0x30e2b3812b0d36 0x17b417283591971) (w 0x30c095812f0c42 0x22a2061c9a1038a 0x318425741c58262 0xb9c3d280e107be)) (q (w 0x185430682db05b2 0x179c2f6861b08fe 0x18843e5861f0fb6 0x1f62233c07d025e) (w 0x179c23385718302 0x1f406187e30fba 0x194c6be89b488cf 0x159c32b87cd0caa))) (q (q (w 0x1f742f3857100fa 0x1f43f1846700fa 0x133c27444678186 0x32c401b844c89d3) (w 0x335a01bc131099e 0x179c0958cc10e1a 0x4bc30f80c3123e 0x22a60c0890c8ae3)) (q (w 0x85c332803b1461 0x1c34070883f02ba 0x24543bd891105ce 0x201a47dc5e70bda) (w 0x6044d0c84906ae 0x179c2f681d90d92 0x17fc16d803711f6 0x4c46848c5d1316)))) (q (q (q (w 0xe5c18e8cf30ae2 0x30c09585670c36 0x133c4ba403788ce 0x2da443c812f14fa) (w 0x119c01b887d1106 0xde061812f0c42 0x71c4dd84c90001 0x182432b85d11562)) (q (w 0x5ec2a289ab0d26 0xe5c1d687db0fc6 0x29320e3c69d01ba 0x15c409889ab09a2) (w 0xe5c65f81c7063a 0x187c30e807d0c36 0x159c01b869d025e 0x1cda0e3c0c30256))) (q (q (w 0x220c26881d70992 0x188403e8a7d0f96 0x159c01b83ad025e 0xde0e380c30256) (w 0xfec1f386c100d1 0x33466340c387e6 0xecc66382e48257 0xb9c07780e70762)) (q (w 0x1f120e3c5e70bda 0x2082233c03700fa 0x15c601b812f0c3e 0x156c2d0852b1525) (w 0x7ec1e884910af6 0x3bc1a882e50186 0x207c40c845d05ce 0x17b430d860f09d2))))))) (q (q (q (q (q (q (w 0x2094325861f00fa 0x208c09780370ace 0x119c2b880371026 0x13a40e3881e8187) (w 0x205440d85670c36 0x208c40880370efa 0x15c423380371026 0x159c061839f06ce)) (q (w 0x32c462683cc8187 0x20820e3c131099e 0xe5c4c7831d038a 0x187c23380c30d36) (w 0x159c3258037025e 0xdc0978621101e 0x13a45b4881e8187 0x159c03e87c50c36))) (q (q (w 0xdc4148823006e 0x188440785710186 0x237a061c037025e 0x3ec195894d03c2) (w 0x3bc07383b10536 0x204c40880ad05ce 0xd9c1cb839f1216 0x11fc2c1881f104a)) (q (w 0x261402c860b0c0e 0x4c42a284d10986 0x17b430d87c51042 0x4bc30f807d0bce) (w 0x203c06180370ace 0xde0978621006e 0x2dba03ecb191265 0x2602061c0ff0226)))) (q (q (q (w 0x84c1d5865d033e 0x644bc412f868a 0x4cc45f80de833f 0x2daa099c2db090e) (w 0x2b5c42341c596f6 0x119e0e488fe8427 0x18cc116839d062d 0x121e0738cc6873b)) (q (w 0x226a274cc171261 0x184460456792ba 0xb5c09489b28ae3 0x17b6583889a8b07) (w 0x1ad4360c8c105c9 0xec41db8379036e 0x1b26101829d181e 0x1cde07a81010ef5))) (q (q (w 0x19f20abc15708cd 0x1c2233cd170e1e 0xbe41d580390136 0x1e6245fc103068e) (w 0x1c246fc0f7020e 0x26c0cc815d0072 0x25d63198ace91f7 0x132a4bcc95712fd)) (q (w 0x3bc17649818aa2 0x34f43664985840e 0xf4c4a885b09317 0x19a431d863d14d2) (w 0x24d40c0850114de 0x223c3648830931f 0x262a4d9c8890f1a 0x6dc0ff87810aae))))) (q (q (q (q (w 0x2cd44ab8b370d02 0xdbc20c894d15ae 0x261460789b30c8a 0xcac12f83b0930b) (w 0xafc322836f129a 0x26164c288111016 0x1aa640686a9109d 0x257444f4985930a)) (q (w 0x20ac4dac84b1317 0xd8c1a7898510d2 0x6bc0db8d58930b 0x80c50b81d91492) (w 0xb5c1a58849053a 0x26ee48287bb11b2 0x255c1d88207090d 0xdbc20c8487929a))) (q (q (w 0x2274507c2bf0c8a 0x1eec4828c0f1376 0x219c41488ed11b2 0x263c4774a25982e) (w 0x1efc46e89091056 0x4c44c28a2510d2 0x263e319848d09aa 0x1cda512cb291221)) (q (w 0x81c0954737820a 0x25344ab832d0762 0xafc322836f0832 0x23c446287a71126) (w 0x133c5838820949b 0x217a527c81f1022 0x21742678a7d960e 0x2c1c4184a93909e)))) (q (q (q (w 0x355c4d94acf9082 0x257414e8203111a 0x26d452684cf159e 0x26cc527882a9367) (w 0x26cc35488689367 0x1aa64c78363069e 0x119a4dac55708cd 0x140c2c48a4f92a2)) (q (w 0x272c2988bd309f6 0x20ec420863914c6 0x212441c8781106a 0x6dc14089de962f) (w 0x285c1d88239035e 0x16ac2334b198406 0x2936526881e9653 0x2dae48f8b071139))) (q (q (w 0xdbc20c855714b1 0x1624527881096f7 0x1e344468a7b19b6 0x13ec2818b7b1112) (w 0x18e453189cb166e 0x293e52684cf16d6 0x13ec2818951125d 0x23bc49a889f1326)) (q (w 0x1efc46e89091056 0x2a4c4344a4f949e 0x140c4da4a4f949e 0x285c65085ab09f6) (w 0x20fc31c8a631396 0x26d6462881f122a 0x247c4dd853114ed 0x2fb24ddcc0f11da)))))) (q (q (q (q (q (w 0x328427d85030b56 0x6dc4dd8a631396 0x7641db85f5035e 0x18cc6078b17053a) (w 0x140c59449bb8696 0x2a4e2988a7789f6 0x18e453189cb1942 0x205441488211016)) (q (w 0xd2c4da84cf1376 0x140c2b88a0c936b 0x80c0ec823f09f6 0x212c5348ca1053a) (w 0x242441588ef126a 0xd2c4da87bf11ba 0x6dc68b897a8ae3 0x140c2ab85a7035e))) (q (q (w 0x298c3328a1709f6 0x2034433882d0c72 0x1e14429885910d2 0x1aa4527834b0ae2) (w 0x283c3f74571931e 0x1f9c3f987790ff2 0x2c1c3f746a99012 0x1844a7498f8ffe)) (q (w 0xb0416181b71616 0x76450b83b11492 0x1fa4098829d0406 0x1f9c3f987790ff2) (w 0x123426a87f71012 0x1de46ab86d6936b 0xb0416187f70fe6 0xa7410181d905da)))) (q (q (q (w 0xd344da87e70fd2 0x26d6319813f05ae 0xedc40882ab1131 0x2934267898e9377) (w 0x15c44da86a91012 0x201a4dac5710fd6 0x25443874a4f982e 0x2f4c27d85030b12)) (q (w 0x18e453189cb0ffe 0x1de43fc8807099e 0x303c3fe87f70fe6 0x26d44048a4f0fce) (w 0x29b43d545718ae2 0x23224a8c04d00a2 0x2be24dac3c51932 0x14c46294af9888a))) (q (q (w 0x49406982e6962f 0xde461540d398c6 0xf9439380d2824b 0x1c9e2988b170d9e) (w 0x140c2c4885b0e1d 0x1c9c3ff485b89f6 0x1d92393c7fd024a 0xb942e580e71a16)) (q (w 0x1a0c4df864105ce 0xde40c38b3d1742 0x1ca43824bfd981e 0x8f41fc822707ce) (w 0xaa403280b9169e 0x1ca66078bfd1512 0x1064421834b112d 0x12cc4738729142e))))) (q (q (q (q (w 0x233447c82fb027e 0x135443088230f5e 0x1ca64948801091a 0xfec0fd83d11175) (w 0xaa403280b9047e 0x272c59e85a11512 0x23e41a789270c72 0x24a460788e70f5e)) (q (w 0x2ff469a83b697fb 0x2a225fec823027e 0x106407d83b1016e 0x225c15f864506de) (w 0x1ebc47c813f17fa 0x20044948823181e 0x15c44308729121e 0x1ca659888b08ae3))) (q (q (w 0x2dc0328d4f0479 0x142c20585ca97fb 0x1ad23a4c7490ed6 0x1adc394872b1a76) (w 0x39c07781ff1a16 0xafc59a82e705ca 0x1354259834f110e 0x12343c888a1114e)) (q (w 0x204c4288c17116a 0x22942b888af116e 0x32c68547298ae2 0x1bcc17382e5096e) (w 0x345c0dc85f10bde 0x310c3504c0d8116 0x7ec10183d119b6 0x2ff411f83fb0b8a)))) (q (q (q (w 0x1a8605b806508be 0x2cf25fecc0d1515 0x1a845fe8183194a 0x14c43c888a1114e) (w 0x2ff61a788b48d43 0x1b5a606c8b70c72 0xb9c172820703fe 0x142a626c5f508f2)) (q (w 0x1b4468b86390c86 0x34c36f86e30e7e 0x221c60689a298c7 0x12dc6318b35031e) (w 0x113c2af845f189a 0x229429886a10aba 0x22ac26783e9115a 0x18cc17d813f0e52))) (q (q (w 0x21443c888a1114e 0x15c445788b71026 0x1dc22b8c5710fe2 0x14bc38746a18202) (w 0x328433f842f0b56 0x272c52c8a6304e6 0x2dac1d58acf0c72 0x26d41b3834706ba)) (q (w 0x30140988cdd06c2 0xb3c18d830f06ce 0x212a139c6330ae2 0x9cc415835d15ae) (w 0xc6c319830f06ce 0x225a139c571059e 0xd1c5f287299732 0x9cc4948823181b)))))))) (q (q (q (q (q (q (q (w 0x2e6442442738ae2 0x31965318829113a 0x57464cc617117d 0x55c08181310622) (w 0x15c4319831b059e 0x572652c273045a 0xc6c1678311117e 0x86432e48bf8206)) (q (w 0xbe41a388bf0252 0x40c66984d50c32 0x18cc18d82cf02ae 0x8ac116857106c2) (w 0x22a2139cca504e6 0x326232ec6391a66 0x3014188815d045a 0xb3c0ab81030262))) (q (q (w 0x22a62b886330636 0xc6c1678d45061d 0x329610c87729933 0x186417c88bf0252) (w 0x3264116822b09aa 0x22bc45a88a9115a 0xd840ab8273116e 0xc6c16786330206)) (q (w 0x41c3b641578ae2 0x23ec17c427381ee 0xd241d582731153 0xc6c16783110c26) (w 0xec414e87e884e7 0x1ff264cc345117f 0x4c41398cab949e 0x25d426781571002)))) (q (q (q (w 0x4c4602822d0636 0x55c40486330ae2 0x2084583881084e7 0x33061a4898e9973) (w 0x32aa663c61909a9 0x4bc1b24cd78216 0x335c17c8c991956 0x8b44ba8cd3198e)) (q (w 0x18cc1888367180a 0x4be2b8831b059e 0x4bc4148d331041 0xb3c319831106ce) (w 0x55c1398cc10636 0x32845f0412f8ae2 0x298c28184fb0fd2 0x8b405580ad100e))) (q (q (w 0x4946078367061e 0xb3c6698c99068a 0x1f9c4c7831b0c66 0x15c4660812f025a) (w 0x55c404827302ae 0x221a097c1571002 0xc441b383491602 0x9ce18d82cf0c66)) (q (w 0x4be09781570fe1 0x1ff20abc2111949 0x31521b2c7eb0d52 0xa5c38745718556) (w 0x12ea354c3b5089e 0xec262ac04d00a2 0x3ec544836f016e 0x191415f841916ae))))) (q (q (q (q (w 0x32960588a889933 0x285c6078379047e 0x331e14e8ad70406 0x32066508c81142d) (w 0xf1c46485310969 0x328c11f4cdd878a 0x322437080d299cb 0xecc1548a888dc3)) (q (w 0x2e45454cf38762 0x345c2ae855b167a 0x343e22a855a9a0f 0x205a690c5570765) (w 0x4ac1d84817879e 0xdbc322832d0832 0x216a095c02f057e 0x2a2242dc1251a2e))) (q (q (w 0xecc1d880b7052a 0x11e406584b89a77 0xa7410182369a7b 0x182c2268a089a8b) (w 0xafc24383b29a9f 0x355e60b88b4890f 0x219a6accd5f1091 0x357c4184d65982e)) (q (w 0x2a0e0d48a829adf 0xa741018a171492 0x285c541823e9493 0x1ff2541c29d0406) (w 0x29644034d778882 0xb0c0258d009af7 0x76411f82ed0582 0x2102680c29d0406)))) (q (q (q (w 0x2ec2af4d7f8696 0x1944308860c9b0b 0x26a41b18ace9b0f 0x9260158248959f) (w 0x20144d48b071239 0x14c425b4d899226 0x58406088fe9b17 0x4c46c6c16311ff)) (q (w 0x10bc6404d8f8c6a 0xd2c4244d9189f6 0x36561a5883e9b27 0x13dc6ca847f0cf1) (w 0x29246c98c1714c6 0xb5c09786350262 0x10bc6408d7e9b2f 0x298c0928c0f09f6))) (q (q (w 0x1eac464891f1396 0x35fe1a78d9711ea 0x32046cbc34b1059 0x272c53184fb085e) (w 0xd3c4338125181e 0x35fc3c2885310b2 0x30d46bb84aa9aff 0x35de246847f0c22)) (q (w 0x11fc33cc4f70cf1 0x201c3fe8a631b33 0x29243f4834d149e 0x1fac3ff86330262) (w 0x35fe16b812f1afe 0x31342c486e1096d 0x272c66d81250dc3 0x1b8466d4d9b8c72)))))) (q (q (q (q (q (w 0x20ec31c8c171396 0x33742988c551092 0x45c62346e18966 0x1b84524ca4903b2) (w 0x14c417d813f024a 0x1b8631982d70696 0x20b44e58d9114c5 0xde41a5886710b2)) (q (w 0x219c31c8d331a2e 0x3154097834f0dc2 0x35fc2598cdd0a62 0x311e1a687e88dc3) (w 0x311c5278d9b100d 0x1fac3fc86331492 0x14c462a8cdd0dc2 0xbec09f8d7f0966))) (q (q (w 0x20fa370c2d7025e 0x6dc5f04a4f9902 0x285c65084fb0a06 0xd1440387e914c6) (w 0xd240928c0f068e 0x2e645a646e18dc2 0x26141b24d7f909e 0x293442e4d918dc2)) (q (w 0x36463708d91149b 0x4ae4ab812b1299 0x1fbc3f987790ff2 0x26a46c84d9d8fd6) (w 0x283c4334d91825e 0x227448288d90f76 0x1eec0954d9f982e 0x2f64531889d11b2)))) (q (q (q (w 0x219a33cc47f0cf2 0x14ac33c884f17ee 0x367c526847f098a 0x4bc31a81311b22) (w 0x1b8c06946798dc2 0x29ec44a86d1138e 0x121a069c951111e 0x34c322836f166e)) (q (w 0xbec0928c0f18fe 0x34e526895119ba 0x2922243ca7d109d 0x29ec44a82bb0c06) (w 0x149c4ae81d90956 0x4fc0698acf0c22 0x1b8433c8487025e 0x31fc63184b68dc7))) (q (q (w 0x222453d8895189a 0x140c59b8b7b0f1a 0x4946cf863914c6 0x19e424386e316d6) (w 0x1b8417d813f1b3a 0x1b8e1b0898e8cf3 0x197632e836f1125 0x120c6698211102d)) (q (w 0xbe425580450c06 0x13dc32e86190952 0x2dac1678c1714c6 0xb3c18d8d8f0dc6) (w 0x1976370812f0cf2 0x207a33cc34f0fcd 0x20a460b8a631b32 0x4bc09588110cf2))))) (q (q (q (q (w 0x20343be88151036 0x2a4453c46e18cba 0x19e465c4a4988e2 0x29f632e86e114f7) (w 0x272c531885b19b5 0x14c453e88290c72 0x205440d86e11042 0x1b8a370c65d0efa)) (q (w 0xd1c3f346e38692 0x2084583885b9022 0x1b84167831b1b1e 0xbb232ec12f0cba) (w 0x31fc173812518e2 0x1fac3bc87f9181e 0x19740708b53069e 0x29f61a787fc8dc3))) (q (q (w 0xd8c6b746e18dc2 0xd946bf836512ae 0xd9632e80e10dc2 0x11fc6a78d871b39) (w 0x18d41b281050212 0x34c21b2c65d025e 0x1c9c0928c7f18d2 0x11c45af87eb1006)) (q (w 0x14c462a8cdd1642 0x4fc1a787fd0ffe 0xd9432e80e105f6 0x1c9e1a688be8dc3) (w 0xb5c3b6815306ce 0x1b8407c8109020a 0x4144c746e18cba 0x197409f848701a6)))) (q (q (q (w 0x3562069c6e106ca 0xd960708c170696 0x49421784fb149d 0x272c531834b181e) (w 0x1e9c46288f1122a 0x359442e436586ca 0x35ea1b2ccab06ca 0x298c0a983671a42)) (q (w 0x42407c88070eda 0xd9616b8365020a 0x367c6ce81051499 0x34e32e80d306ca) (w 0x4c409a89750799 0x335c18d8cc10c66 0x34c07b8103020e 0x2042069c65d025e))) (q (q (w 0x4ac3f38365869e 0x20343be88151036 0x4143f3448781a6 0x121c4148c17103e) (w 0x1f9a243c0d30cba 0x197406984870206 0xd3c507889a81a7 0x21943db88d51202)) (q (w 0x20140698913104e 0x34c48984e901a6 0xc12482ec890f 0x285c0db86cd0e12) (w 0xddc3648203053a 0x23544808ad706f2 0xd2c42342498f6e 0x1312124c3270492))))))) (q (q (q (q (q (q (w 0x13a6098847f00ba 0x24c42748b011239 0x92444d836f1b12 0x12344328633025e) (w 0x34c4138487100a 0x363c4ba88de8493 0x121e18d82cf0262 0x17b4274c3471009)) (q (w 0x34c1248487123a 0xd3c3f840d3825e 0x34c6ab80d30493 0x17b6651823c890f) (w 0x257441983631aad 0x1fc442888ab110e 0x34c40988ab090e 0xf3434580aa890f))) (q (q (w 0xd9c1c48c5d02fe 0x14ac3408d17148a 0xe741f184c5114a 0xbec098897308fe) (w 0x18cc3c98791114e 0x4142c182d7064e 0x328459489ca82ff 0x22d431c88a11066)) (q (w 0x341c27d85030696 0x18e40bf88ad0a62 0x4bc09f834f116a 0x12da0bfc791114e) (w 0x5fc3f84389831e 0xe761b187f082ff 0x160e443895d1066 0xcc4115824103f1)))) (q (q (q (w 0x3240668be30ee6 0x7fc25486d707be 0x38401784f703f6 0x22d44ab899305ca) (w 0x221c32282bf0b06 0x2144243848d02fe 0x1e44450812f027e 0x5fe06987931026)) (q (w 0x25d407b81070799 0x18cc0988d8f026a 0x9ca09ac31b059e 0x11c429884b7022e) (w 0x144c54c42739aae 0x197661a84ab090f 0x18cc32e848302ad 0xb3c18d810b05f2))) (q (q (w 0x55e13988ab0c32 0x341c4e58ca114ed 0xd7441942738c72 0x22d43f882730cbb) (w 0x4d4456853102ae 0x229c450879102fe 0x34e097813f01a6 0x225c1a58cc71085)) (q (w 0x23e409f88011932 0xbb20abc8230f5e 0x55c430417f81c2 0x210a0abc0d3115e) (w 0x3034400427386be 0x34c41188af02ae 0x55e3228b9a81a7 0x1572345c05302c5))))) (q (q (q (q (w 0x4a40b146c99372 0x85c03f46e181ee 0x4ce07a813280ff 0x212c28083631269) (w 0x6a436484928e13 0x40403f815f07a2 0x3840df815e8d93 0x227c14689570756)) (q (w 0x1d9c1a58c5d041e 0x212c38486c91a9e 0x2a0a146c1310c66 0x227a364c20302fe) (w 0x263e4c988bf8696 0x26e601d8d1d126a 0x1c41a58a0b18b9 0x1c2414689b90ece))) (q (q (w 0x22dc41586c91096 0x24a409981310c66 0x93c2e941338c66 0x83c0fc85850496) (w 0xa3631982d90456 0x57c0d48a13125d 0x1fc14687670252 0x287453c80e107a2)) (q (w 0x2c6203fc84b0e12 0xfa403f829d12ba 0x24243df82fb11de 0x2ffa03fc9211012) (w 0x22fc4a686c996ae 0x292424a853301ce 0x2024425870919c6 0x24243df88b708e2)))) (q (q (q (w 0x22dc4778a1b11ba 0x4cc03f805b1242 0x24a4415812f1012 0x23ba03fc0d3116e) (w 0x6a425c856107d6 0x4ce0b18167022e 0xec411e82811901 0xd74299884b053a)) (q (w 0x1efc52483d3195a 0x140453c890911ba 0x1cb2384ca19126a 0x199c65085af0c7a) (w 0x1c241ae884b0cd2 0x29e4018890911ba 0x286449a8a3d0a02 0x4cc02d880908e2))) (q (q (w 0x140451e8a7901c2 0x24842388a19126a 0x1fc434831b026a 0x24a445b812f1056) (w 0x1fe069891701a6 0x12ac1d985ff1485 0x154405584e7045a 0x13140d481bf0392)) (q (w 0x1f04098847f02be 0x4ce0828633116e 0x12a425583df1ad1 0xa3449a898f09ee) (w 0x1854680884b06c6 0x12343e088dd027e 0x1b5a0dfc105116e 0x6fa0e4c2c10586)))))) (q (q (q (q (q (w 0x4bc069807f07d2 0x1fc0978133037f 0x13dc4c7413381a6 0xfdc42583d10952) (w 0x23bc1f189351506 0x4140988cb11352 0x2024099805b037e 0x20ac45b807f025e)) (q (w 0x1fe069886901a6 0x199c097cc9b0d99 0xedc0d78b571942 0x212c31f829d18fe) (w 0xd1c1ae8935113e 0x242446e87bf06c2 0x20ac03f89291012 0x21aa03fc0d3116e))) (q (q (w 0x1e52069c37506de 0x8645e041338432 0x21e460b8882837f 0x20fc60b8848851b) (w 0xd841ae83b1053a 0x2f442248ae68e13 0x32f44df86830c82 0x22fe1ae82128e5b)) (q (w 0x31224c7c34701a5 0x26e618183050242 0xd84505cc171051 0x355a50dc81f141f) (w 0x2dc6c24a3d971a 0x25be168896e9487 0x2a22524cad717c9 0x26144414a4d8172)))) (q (q (q (w 0x2f746344a4f982e 0x14d44318a778c72 0x296433f8ce30a5e 0x215c43386390a02) (w 0x2a0e643878510a6 0x261603f8a4f130a 0x21e454ccc8710b9 0x33624c2c07f130a)) (q (w 0x29145454acf857a 0x2bf4547856107c6 0x19fc08685890b8a 0x18e42808a2f14b2) (w 0x13544528acf116a 0x22ac3c888a1114e 0x26f4111821d10aa 0x4fc4c2886d10a2))) (q (q (w 0x18e465e498580fe 0x1c263848984951f 0x21e460b834f1105 0x1c2403f80d306ea) (w 0x22ac51e89848e13 0xd3c6ab49858e12 0x21b41bf88871156 0x1c26384898500fe)) (q (w 0x20341a7812b1021 0x26163be88151036 0x207c50787091026 0x1c2440f8a0b0e12) (w 0x283e1ba8c868e13 0x2184457807f10fa 0x21f441183751492 0x1c2451ec8af00fe))))) (q (q (q (q (w 0x321c52488608e13 0x35f42574ae786ea 0x12344d9885e95fb 0x2c1c4274b19899e) (w 0xd3c1b18b191366 0x26ce1b08709091a 0x140c25b812518c5 0x14c46cd4b1994c6)) (q (w 0x21d443d884d1106 0x2ca609f878910de 0xdd42678c8710bd 0x1cb40db86a896d7) (w 0x1cb62b886a98446 0x24144d8893d0d06 0x18e43208643136a 0xaf44f18531197a))) (q (q (w 0x34cc49849b186ea 0xdd426789b116f7 0x2a3c43349b196d6 0x2dac29889b110ca) (w 0x26c6267848d1652 0x21aa099c2110265 0x133c43d8b07068e 0x2dae155840e9653)) (q (w 0x21041a288951236 0x2e6e1ba84cf15ae 0x1904321872d0605 0x268c4df8683120a) (w 0x26d462a893d1a66 0x2dec396c53106ea 0x26c459483751736 0x14c454749b1899e)))) (q (q (q (w 0x203c41388211052 0x1fc4d989b1136b 0x21424d8c709099e 0x26ce4368361159e) (w 0x2a3e03f89b11026 0x1c6c173803107b1 0x171c03289cf07f6 0x1234458845d18d2)) (q (w 0x22943c888a1114e 0x336c15e84fb0a06 0x1e4431c8d07070e 0x34cc09f88a70a62) (w 0xd1c4284acf916a 0x34cc1bf8887159e 0x22b454788b5159f 0x1fc4d8886d1026))) (q (q (w 0x22ba384c709099e 0x1c2443e882315ce 0x1fc3f6470980fe 0x1c9e3938d9c9363) (w 0x2e0a547c9b106ea 0x2ca61ba8ae795ae 0xc024d8ca8f1362 0x26c2547c04d009e)) (q (w 0x29dc4014b7b8e12 0x14bc29a87f719c6 0x18e42808a590cfe 0x1c245bd8caa94ef) (w 0x2e6e0d78d5096f7 0x1fc43848b7b0fcd 0x1c244004b7b8e12 0x1aa41814b7b96f6))))))))) (q (q (q (q (q (q (q (q (w 0x26fc34186410c86 0x14c42b8893d1346 0x1fcc3ff83750ae3 0x20143f387790ff2) (w 0x133c384807f0fda 0x1aa638487f116f6 0x200240ec5131039 0x21e2354c7090d52)) (q (w 0x1fb41b0807f149e 0xa3603f828d00fe 0x321c1d8829d1059 0x2614146837506c6) (w 0x2a641ba8a828e13 0x2616384828d06ea 0x1c244c28a0b103d 0x32f24c2c3610e13))) (q (q (w 0x155c1ba8a59184e 0xd1c1ae8c650766 0x2e540354a0b86ea 0x29841824a4f847a) (w 0x282a530c2bb0c16 0x2616384828d130a 0x282e10882190f31 0xa341ba8985117d)) (q (w 0x1c263848a1b0e12 0x22fe38489b10fcd 0x1ff445f8a77100d 0xdd438487790fe6) (w 0xd24069428d851a 0x22fe4eb83028e13 0x22ac6ab807f1365 0x14045fe49858fe2)))) (q (q (q (w 0xa344c288129363 0x26161b08b4c851b 0x2bba4a9c2df12a5 0xb8c39349b381ce) (w 0x1fc4d487ed06ea 0x1a02393c6a9051a 0x1c9c3f349d79872 0x1c9e14686a91352)) (q (w 0x185450dcd6b0955 0x220c3f6810514ef 0x2a6623f8a0f1507 0x32f2577c0e11291) (w 0x18e41ba8a631a42 0x20a45778a76969b 0x11fc3938a99101e 0x1c9e03f828d0d52))) (q (q (w 0x2a66435834f0fd9 0x1e2443788750256 0x1c9c53d807f141e 0x11bc2988b1894f7) (w 0x220c541887b18fe 0x123409f878910ea 0x1c9c53d89b5141e 0x1c9e14686a900fe)) (q (w 0xb4453081570fdd 0x1fac08586311aee 0x18c446341579352 0x12ac5eb8d2b0c9a) (w 0x11fc426810b13a2 0xdd40ab49a98c22 0x1aa4393807f1352 0x42c53b4157851a))))) (q (q (q (q (w 0x11fc441884d1353 0x185463084aa941f 0x219c31c810508fe 0x34e41d84a618fd6) (w 0x12ac27b837514c6 0x2984085847f0c32 0x1c9c354807f141e 0x2032507c157051a)) (q (w 0x55c50788291352 0x1c9c14686a908fe 0x2c1c1a4886a82af 0x1c9c03f887b109a) (w 0x15c442f49a982ae 0xdd43c2885310b2 0x26a40ab87270dc6 0x116c36a457180fe))) (q (q (w 0x2b8c2e5870f0ed6 0x1b8e58e886488b7 0x1c9c5e187270ae2 0x1fb44c78d328ae3) (w 0x263e441887b109a 0x263c3968b4d123d 0x24741ba8d328e5b 0x26d439688811262)) (q (w 0x1fc39381570ae2 0x15c616e8d8682af 0x1c9e24085871af9 0x1cb646c8639157d) (w 0x120c4c7c1bf05f1 0x160c42849a98c16 0x26d65c6834f0b07 0x185423f8c791169)))) (q (q (q (w 0x283e45a8639057a 0x283c42886191435 0x22d4082886d08fe 0x283c56788ac941f) (w 0xa3435489b5116a 0x1fc0ab881310da 0x1aa62bc84ac851b 0x55e0ab828d0fe1)) (q (w 0x28f2146c5311965 0xdd456b415782ae 0x11242238682936b 0x286e05d8560941f) (w 0x313a51ec1df0449 0x12046254a618506 0x5cc2af4a778c22 0xb5407b82f882e7))) (q (q (w 0xda41a6889e94f7 0xaf40ec884b190e 0x20ac45b807f110a 0x9dc0b74a8382ae) (w 0xec41d989bd016e 0x6dc15183b682df 0x26f610086ab0d9a 0x21a2567c0651891)) (q (w 0x20240ab8a8306c2 0x286c3664a8382ae 0x1d546418371075e 0x18ec31e842d02de) (w 0x29bc616866901de 0x33245168a390302 0x242446e87bf057a 0x2c6645b89350a02)))))) (q (q (q (q (q (w 0x2a5444f83471011 0x24d448b8b1910d2 0x1fc44289291506 0x16a44974b1982ae) (w 0x1b3431d863d0eaa 0x30b41b886670cd2 0x23743df8c7f190e 0x19925a6c9291212)) (q (w 0x18ec06785f70b16 0x7fc1038bef0dae 0x321c6168a3906e2 0x23743df82e718fe) (w 0x4fc27d8503057a 0x2d365a6848d1252 0xbc42a80cb02dd 0x32846a48c8282df))) (q (q (w 0x196457e4b7b985a 0x20aa5e0c6070cb6 0x22145418935169a 0x2c640ab88b700fe) (w 0x2d3614a8b7a9633 0xd1442585af1906 0x18fc31d863d113e 0x23743df86670cd2)) (q (w 0x1fc44289291212 0x2a0c49a8b1910d2 0x103a5bdc157116e 0xd7444f884b169a) (w 0x242446e87bf068e 0x2dec28184fb1012 0x1fc4428b1910d2 0x24a445b8a83126a)))) (q (q (q (w 0x35743ba407f82ae 0x1f42541c04d0f4e 0xf1c1e188c513f6 0x190c29786809633) (w 0x157c58b8b0c969b 0x1c6c1eb83f107da 0xa43558a570dbe 0x17d416082c313f6)) (q (w 0x1ad468586c0961b 0x1f140928c7f181e 0x28b44d980ed01de 0x1fc58c8a8317b2) (w 0x2c5c1a78892962f 0x2c645418bd90256 0x25945164b1780fe 0x259603f8b170ffa))) (q (q (w 0x1f5c095834f0f99 0xdd45864b1780fe 0x12c44aa8aa51aba 0x2c5c3e14b0d836a) (w 0x2c5e03f84ff161a 0x290c36f8b470299 0x3a458586ab0166 0xbb463b82c10586)) (q (w 0x2d1e1ba81b505ca 0x23c40958a7d1125 0x2a0c58c8965162e 0x19045cf496580fe) (w 0x2cc5854a7d8bde 0x2c141d983b7029e 0x27ec01988c1069e 0x225c17382ed0bea))))) (q (q (q (q (w 0x1ebc48780ed154e 0x25943ee88f9119a 0xb0c664496580fe 0x19c0ff8b3e9507) (w 0x2c5e01380ed00c6 0x28b259fcc170fc5 0x23643dd8b0d09fe 0x2c3659f8cfb01da)) (q (w 0x82c33f8beb1615 0x283437c8ca10b12 0x272c01988c114ae 0x13f428282ed13f6) (w 0x2a1c2fa82c10586 0x249c07682e70c72 0x1f7447c88cd0f5e 0x2c364b2807f161a))) (q (q (w 0x272c5a382651b29 0x4ac449812512aa 0x24540da83b70ffa 0x243c3d388c511e2) (w 0x1fc4b28b0d0fb2 0x13fc22c856092cb 0xace49f82b2961b 0x297c17384fd175d)) (q (w 0x16c259fcca1127f 0x328c0a64b478406 0x2e7e6508d4896f7 0x15840d984991149) (w 0x14d42e485c708b6 0x12542f786810cfe 0x2c843c888a1114e 0x26c4443449981da)))) (q (q (q (w 0x22ac55187ce9363 0x26c2551c96500fe 0x1f3c07682e9057e 0x2a8c45787f100fe) (w 0x1ba24d8c9651156 0x3b41018833069a 0x1fc40988ab0f9e 0x3242374c9651362)) (q (w 0x25c24d8c535030a 0x22bc3e788b501da 0x140424c497180fe 0x2d9224cc8b51162) (w 0xcc4bd871f04f2 0x126c1bd89b1141a 0x168c2d48af51a4a 0x1e4445088a7145e))) (q (q (w 0x22d407685010c72 0x22ac37489710932 0x259403f87cf115e 0x1c3a1bdc9651162) (w 0x285c4c244998b12 0x1ba60da87eb0937 0x28ea4b2c2ab104d 0x2984341497196ba)) (q (w 0x17bc53e830316be 0x13468949b18be2 0x29861a388069477 0x1fba53ecc170692) (w 0x22740da88110936 0x1fc1b78a7d0f9a 0x19d41d6848d06f6 0x2e243f1449b982e))))))) (q (q (q (q (q (q (w 0xeb433a807f182e 0x2a8e2c8870e94fb 0x126e24d895514f9 0x219c03f86e90f91) (w 0x12341bd8c170936 0xdec4068675075a 0x126c33a83ad091a 0x225c1a388008937)) (q (w 0x12341bd886106de 0x1ba61d686750936 0x292253ec1b10d99 0xdec24d88610dd2) (w 0x208c33a83ad091a 0x16ac401437b8936 0x1ba62688aae8937 0x29262c283e30971))) (q (q (w 0x24fa07ac0f50d41 0x61c67946a198d6 0x278249fcc0f0766 0x2bd65f58aa5174a) (w 0x2a925aec0331181 0x19c11e4ac39586 0x2e960f3822496cb 0x2ce25d7c1831511)) (q (w 0x6ac5db4b39969e 0x2f0e0c38a88976f 0x1f9c5f2c35d1015 0x303c5618bb697df) (w 0x193c18a4ac38766 0x16ec56d4bf78c9a 0x31d45db8bb497fb 0xaf45524bff9182)))) (q (q (q (w 0x29f60d58a7c981b 0x309e2df85b715d9 0x219442383451135 0x30e60258ca4986b) (w 0x1bec3aa80050419 0x8fc5a782270e02 0x31ac27e8c39047a 0x330c15583b714c6)) (q (w 0xddc1ba863917ba 0x2cdc1d8855506f2 0x83631c837b0556 0x20343f38cc317c9) (w 0x30d2106c20d0df7 0xec41b78be59986 0xd2c5e44c358556 0x13dc27e800117c2))) (q (q (w 0x298c6358beb0352 0x330c09f848d1636 0xde41bb863917ba 0x31365a78c8c9897) (w 0xaac61a8c4b0761 0x1b40a6420d841a 0x83610686fa986b 0x226237dc93f0d01)) (q (w 0x312e1b7893f868e 0x13f462584990cfd 0x298c60789cb0a0a 0x209446888631006) (w 0x2be2106c639041a 0x29b4058867b183a 0x87448f823d0d9e 0xc3c1db81170262))))) (q (q (q (q (w 0xb4418d86330622 0xddc1bc889d1106 0x1eec1b3836f06ea 0x1f8c1d889310556) (w 0x20a449682ab10ce 0x2ee459c4499841a 0x1eec5f58b0b0e06 0xdd41bb82ab120a)) (q (w 0x24b415584990762 0x22e2106c20d1052 0x1c043aa83c307f6 0x8f40278a4d1672) (w 0xedc5318c3909fa 0x272c59b85a30b52 0xdd431c837b0aaa 0x1266155837906ee))) (q (q (w 0x2a1c5f584fd1795 0x272c59b85a30b52 0xddc31c849901da 0xd2c3f3449986f2) (w 0x18e433285ab1016 0x126624c836f1022 0xec41d98b3d1799 0x18e45318bdd09fa)) (q (w 0x2e843be88151036 0xd2c42244998932 0x23f43d98cc70cf7 0x20941bd85551006) (w 0x226457a820d0932 0x23f43d9882506de 0x2a1e106849911a2 0x18e41bd85550df5)))) (q (q (q (w 0x126447e88250f66 0x2a1c5618a87041a 0x20943d988fd11a2 0x364a24cc20d0932) (w 0x24143dd8555198e 0x241446c8af5100e 0x17bc4b846fb8f76 0xdec37d8ba092e3)) (q (w 0x1bee4148ba3113a 0x19fc34085c916b5 0x19043218970950f 0x126437d892c92e3) (w 0x18cc187420d841a 0x6c415783b48933 0x2b0e1608bfe8df7 0x30524d8c9b1150d))) (q (q (w 0xdec2aa89b10356 0x2f7c18249b18df6 0x2b0c019849695eb 0x3b417389e10bea) (w 0x1a045a58a869587 0x178c2148464950f 0xaac11e4b4b8bba 0x2f2e025804f0efa)) (q (w 0xd245ffc34f0fd5 0xd3c3e14c15841a 0x312e16182e6983b 0x1aac3a183ff0b65) (w 0x171c11382070e02 0x17945a7823d047e 0x331c5268c390bc6 0x19e41558b7f076e)))))) (q (q (q (q (q (w 0x3054541865f0aaa 0x2f2c1bc837706ea 0x20c2113c37b041a 0xd844278cc706c6) (w 0x223c3c687ef1022 0x8341bd8555044e 0x2e84413422786de 0xec4155867887ff)) (q (w 0x1d0e319860c8cf3 0x19e610682270cf1 0x359a5ebc2cf17ad 0x18ac5084287850e) (w 0x1536315854c9423 0x1fea4b1c62f12c5 0x1a645e347fb8c5e 0x25de3078976978f))) (q (q (w 0x3d240ec5191039 0xdc42a40f58206 0x54e16c815290ab 0xe9260ac62f1a85) (w 0x17f44ec43a58c5e 0x25be309896e93b3 0x2be2370c31b0dc1 0x145c09b4af980a2)) (q (w 0x31863198d54826f 0x30a0cfc2d9033d 0x11fc0e340c38c32 0x18a63198628838f) (w 0x26a247dc1a311f5 0x110c52649a98c2a 0x1a1e2688686949b 0x22a2631c2d91a19)))) (q (q (q (w 0x112422d41a38346 0x22a631c897088b7 0x2c5a4b8c6271371 0x187c52449b98096) (w 0x27c630a89f09493 0x67a58bc20f16c1 0x18c4343419f8c66 0x2d8614a8b9e8d0f)) (q (w 0x2f0a4dec2091379 0x2e7e1d983b1016e 0x20445cf86450d01 0x2e8414d881b0efa) (w 0xdec2aa82270762 0xd3c62342278cf2 0x2f0e52685e28cf3 0x6340c489bf0609))) (q (q (w 0x172411188be8313 0x2cf42f88304917f 0x29342f24c478306 0xd14386884698cb) (w 0x68a2f3c5e71262 0x8b446f83ab0c2e 0x28040988c0512ea 0x186c1d682cf00fa)) (q (w 0x89c30e87e08347 0xc6c2f381a28c37 0xdc33a88651102 0x186c113861d0c4a) (w 0x187401b86e28347 0x2f920d1c1a3044e 0x18744988037064e 0x2c9c44d4227841a))))) (q (q (q (q (w 0x83430e82ab044e 0x89e106861d104e 0x179e009801d16dd 0x2c4c59c8703176d) (w 0xd24113461b85f6 0x186c033888c8dc7 0x18cc371878d111e 0xaac1b3837706de)) (q (w 0x161230dc2cf0346 0x19fc2e286e387d2 0xaac30d83b091bf 0x280658e82268c37) (w 0x22fc5d68c8d14f9 0x197c3f687f31362 0xed45bf8bcb044e 0x26c60d182ab0c3a))) (q (q (w 0x26c429083490001 0xdec38483b50352 0xaac30d8a010c3a 0x89c0d1813f091a) (w 0x197c4548a868c37 0x283c1bd8555044e 0x2d4c0d1861d0df6 0x89a37dc1a31622)) (q (w 0x2e4230dc61b0b72 0x2cda384c8890c8a 0xd3c40248a98be2 0x2ffc11349b1844e) (w 0x1fe45614a018c36 0x4fc2468b19069e 0xde411380ed1622 0x28060d18a0106ee)))) (q (q (q (w 0x2c6455288a91585 0x3b4588813f091a 0x2ffa454c1a30c3a 0x68c50086fb01da) (w 0x26c611389b10c36 0xdbc42788a91135 0x26c430d837906ee 0x280630d88649153)) (q (w 0x148469b83091789 0x280430e837b0fd6 0x197c0d1813f091a 0x22a44d8861b044e) (w 0xc26553889a844f 0x1bec11389b10346 0x68c454822701da 0x8fa30dc92b044f))) (q (q (w 0x27fc11c46fb9872 0x41c10c82f89153 0x4a447f86e0820f 0x10bc37646e19416) (w 0x134c37082f88ddb 0x186c30b89130216 0x4d2370c7e1059e 0x55c489807d099e)) (q (w 0x186c33a83ad0dc2 0x1e9203ec6330fc2 0x1aa209ac11301fe 0x1ee45208a0b0906) (w 0x2204312807f09a6 0x186433a83ad00fa 0x1f8430d89130216 0x24ac54d888080fb)))))))) (q (q (q (q (q (q (w 0x1f43f0831b104e 0x55e0848d7080fb 0x129a30dc061159d 0x196432d86e19afa) (w 0x27c400e48ff8c0e 0x35f42548109079e 0x1bec1db49b18902 0x2404155837706f2)) (q (w 0x19d41d6807f0aaa 0x209c43287e1006e 0x1141e546fb80fa 0x1bee37d892a808b) (w 0x226c109c34b0425 0x209c37d8805129a 0x12a237dc07d10ca 0x20124ffc3df0212))) (q (q (w 0x1bec10188470696 0x2ae403e8865104e 0x257c3cc407d904e 0x24aa37dc61513fe) (w 0xa6c5db407d80fa 0x282e23b84b69403 0x283e08980ff003d 0x129c41e80fd0795)) (q (w 0x20f641e8cca950f 0x275e32289d70ae9 0x146028804b07f1 0x319a543ca870955) (w 0x31dc54dcd0b01c6 0x2b3e5f58b0b1573 0x1832589c65b1af9 0x2b3c4324b278cb6)))) (q (q (q (w 0x24043db88d509d2 0x292a274c07d104e 0x2012567c5af0b4e 0x84e41384e90426) (w 0x298c650842f0a0d 0x2ae45db44e99396 0xd744328419181e 0x23545cc8847100a)) (q (w 0x1f441389010f6e 0x2cfa03ec2131136 0x84e07689c307aa 0x2cca20cc4fb159d) (w 0x272c531842f09ba 0x132c35684f49203 0x361c16f83cc9387 0x2cce1628a28879b))) (q (q (w 0x181c326864f0dc1 0xf362b883cc8dc3 0x1fa22b8c6ad1539 0x1faa356c347068a) (w 0x1aaa59fc6ad1b2e 0x14c43a84b538582 0x5400687a4975b 0x230410082e497cb)) (q (w 0x8241764bff929e 0x2ffc640c0ef18e3 0x1f430e820c9923 0x326e11388249933) (w 0x200c5cc834f1131 0x89c64d880314e6 0xd2444c4c9b9932 0x211458a8824994b))))) (q (q (q (q (w 0x89c1a4834d10c6 0x2f142908802869b 0x22641b783b30352 0x2262655c65f027e) (w 0xd346554cb9954e 0x18741bd8227091a 0x90c4e0434d80fa 0xd34106437b8596)) (q (w 0x2412106c07d0c3a 0x27821a6cb370c72 0x44084b5d96ba 0x27a660c1a91957) (w 0xd1c401409f8a0a 0xa9414e8824998f 0x332e1db86ad1993 0x7a62f481e9060d))) (q (q (w 0x17722f4c5af0cd1 0x16746144cd7850a 0x9a401680769853 0x273c361802d84d6) (w 0x9a628285e880ef 0x3284134834717c1 0x6c40d5837116ce 0x9a403b426b9996)) (q (w 0x277c13e8b671942 0x331c3f987790b56 0xc9c106826b068e 0x332c1d781b10356) (w 0x31cc0338b4a80ef 0x1de03b86ac84d7 0x1a422f4c0670fed 0x331e29586c38d4a)))) (q (q (q (w 0x1782665c61f18a5 0x2f222f0c2a50b56 0x110c47e85e1068a 0x254049808d0892) (w 0x236203840507fa 0x1da049cb7111f1 0x1c344954077811a 0xd7431f8847011b)) (q (w 0xd1603b88051136 0x31ac5e68be912f5 0xdcc202c09f16ce 0x223c444886b06e2) (w 0x101e03b878d1132 0x21bc3c4840510fd 0xdac1b6836910ea 0x18ec2124407880e))) (q (q (w 0x2d9c3338a6f0176 0x6d428085611656 0x109658d88108177 0xbec4ef81b11375) (w 0x223c3c68407041a 0x6144dd45e180ee 0x2d9440849bb80ee 0x178c3aa873b08ca)) (q (w 0x223c5b38c6b013e 0x9e42aa88991112 0x178404582850502 0x324a232c0771376) (w 0x119444b85e1998e 0x1dc32f8367075a 0x23d2232c4070c5e 0x2f9a4ddc44518a6)))))) (q (q (q (q (w 0x2d9c5b8c8d116c2 0x28ec1f98c3497d3 0x1400483c30d76 0x2c6c2ec86cb078a) (w 0xbec5f482af080a 0x2c6c40d40058966 0x14145c7800511fa 0x1631f86670cca)) (q (w 0x187c48d8b1b1041 0x2d9c47e8b708013 0x2f841ae8bc896e3 0xabc15285a317c3) (w 0x199c332850516e2 0x14004895116ce 0x70400040058c7e 0xeda004c3a5104a))) (q (q (w 0x147c4ca4005800a 0x1a5c00485cf0a22 0x2624688030c5e 0x31ac04f85ab17c1) (w 0x240e0cb670cca 0x834558813f0a8a 0x140d8863f059e 0x13dc0008824855f)) (q (w 0x14ac3678141143a 0x123409f891b0012 0x6c415781c10352 0xb3c1068ab1000a) (w 0x101449140058c7e 0x60447c88cd0f5e 0x18fc1b5836d000a 0x1dc1b3840708ca)))) (w 0x10144974005868a 0x83446e89090f7e 0x2644f836b06da 0x1603b820d000a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(2,75564542010265693304905753),(4,628929759656727763167214034969),(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(22,81002014753200038947930128),(27,974901),(34,887299847174111366),(40,5369307143),(46,1004372544281559102),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(56,9664798852),(57,10201727113),(59,56523960351335283803283481),(61,435807185773673309542933856309),(62,8523808833),(63,1144037463540572278),(65,130306759041187),(67,815240603533221972),(70,68727665000493),(73,123150604443673),(75,14942214005766452543494),(79,68727060734029),(83,122106009318114567425245218),(84,68727060832333),(85,95668115996806),(93,20771155038344247893413217198233821190),(94,4169401032363879833612),(97,619044376439724661944037318790),(105,837769594772398143),(106,66498742336049359281422377),(109,117658147291287),(110,1153061708111552695),(122,729669461565677620),(125,549474892626935839),(131,9002839869819446304901),(134,53332488216599),(146,69825498456095),(147,10256777044239291965458),(149,314466089307601593394048442374),(151,20771337609745775615846075549136060422),(153,819754649057902646),(154,7859128216003466666008),(155,77379554463064067738435732),(156,963857191877664914),(157,963870386419859607),(158,963870386419851410),(161,1512804170622910521365),(162,1771072099553774870551),(169,855784545454334101),(171,65289853400915678338359429),(173,9261256434031359631513),(181,1765480330611736622),(183,160626238498441842470970558828871288004614),(185,3579091732649990455313),(186,170161456479510378529542199666225619288070),(189,1053962173263577112),(191,9999654948),(192,68727664812117),(196,4686004453566807531547),(206,5071142201107727433211534411751570),(207,963871487609299096),(209,572019280787808280),(223,99516876472360),(225,869290396399902854),(226,20272937941219549022912573538493153303),(227,604179726793211598816805068946),(228,207993875831552096154192756740),(236,29140413947945),(241,10773146265066383122436),(244,445886603035172886),(262,69824693149721),(265,20770911632097239318721923148901720070),(271,106115355811898),(274,1324083581899038754),(275,69826572361793),(279,100067236438178),(292,139101107347520),(301,64987621946023566655037574),(308,68725181620269),(309,251436560258845715595640721898409037485287334098370566),(311,65289853292827638014066824),(312,4381530368342877992108847482962066),(313,1139533863174537260),(323,12215214247),(326,4685981954812607651913),(335,9224480056518225862803),(344,1582186420220897410657437207363590),(345,2271823009066154195719340926566406),(348,123615100264523036400721926),(358,572010484828954679),(368,5071211541165355067697820354396340),(373,32439150084116),(384,34088551759894),(388,837735507093266457),(390,855785096552431766),(394,128657491853468),(407,4501537039771236974642),(418,54708505564059086434590745),(422,138546988892239),(424,62128917061649),(434,139098757480488),(445,571991241496305699),(446,12953493548),(452,4353854987594686259231),(453,2555776748051376657561661292544006),(457,7121267469050499432582),(462,139101107232832),(465,1148522920890466438),(480,89070240825411),(484,222108463161378),(485,887298196832829572),(486,76473634848091743106588804),(487,950348591616016516),(491,1459208065542299652),(492,1459212463857246212),(496,16980123768),(498,21878079559),(499,21878194247),(500,1753287),(511,65978281500734),(514,20771479556897906320140000354254397446),(518,14942340130748496445506),(519,35738087776304),(520,923326993851793540),(523,9076640358562769715350),(524,1010196855010560369844457848877),(525,986377388634980484),(526,1058434982672908420),(528,128657491853447),(530,837731657460432928),(537,80999801004296306214174724),(540,134154177249421),(542,1148552060096667826),(544,139103926198485),(549,1135035763789889620),(550,109413689352324),(551,53332622811168),(552,121504357351508),(557,2251609938613435822092305500979206),(563,2576168112700792003365691481227330),(565,14027423888),(566,15034097808),(570,99517815881848),(574,15052948535398095282194),(579,9335106465120168443968),(581,981902380739747986),(588,855785096552530086),(589,85770296467501),(591,9224480056517957402771),(596,990910679573102740),(600,382835107532316680),(609,999917878962077846),(612,121504424001589),(628,314474552452529779289507774509),(643,262472305979671137239970709570),(669,12913153249393756520478),(670,12913288357932669026334),(671,12913288357382577635358),(675,102258138480660),(678,140754603040958),(679,1008928926708973726),(680,1144037465621479582),(681,1144036915530088606),(691,837735504945717289),(696,67103352950441142543147160),(698,69822948237334),(702,631424986976067847313338933289),(705,9334917294692149755945),(717,8744815141316914987162),(728,277331515939624790701357154348),(732,16980025384),(736,16980025456),(741,1648379043718709294),(742,1648386740300103726),(745,139654017663150),(752,2843688058981875652213267550052835622209986585),(755,5071211541165355067697819817230470),(756,85764658634761),(757,129756667682949),(758,3579091715055656681489),(781,1582208708279871308746537518120969),(788,7010591510956178702456),(814,864790644794064940),(816,6678496064539347533868),(828,16980074540),(829,102814874206252),(833,69826371108926),(834,46733808017428),(835,77078356066362032257179798),(836,9482702919763586662558),(837,7969822186296669536391),(841,1153061708313116862),(842,68727060791341),(848,20771479556897906689079389275692253188),(849,141300130111585),(851,163421384845592134983488684036),(852,9002984002601855787156),(853,14499438098204019703812),(854,12550840364),(855,222849155601905810708910620676),(856,14794586003383372529668),(857,14794766178158820032578),(858,14610172612439680614406),(859,15089733908562725355524),(860,2150158270771006118235230364327970),(863,3252489),(864,14647012061240264540164),(865,631425591586659707359870845118),(866,3219725),(868,106179065928800743338298495913529268371462),(869,14351918195407746891782),(870,14462598659850004201478),(871,544987237797502998),(872,14794640053176776130566),(873,224307486416930),(874,15089787958356128956422),(875,207993875130454222513822023684),(876,3252501),(878,3350805),(880,9335183038958687420629),(881,135255903879334),(882,4686022498755535527998),(883,3219739),(884,8302034750497363517593),(886,166075907675347485572060572633089832108050),(891,3350817),(893,8117540287060575985784),(894,3252517),(897,3252519),(899,3350823),(900,837769594772832323),(902,68727664943149),(903,33854018603825024037568558),(908,3286111874179291240596150509764612),(910,3219781),(911,3252549),(914,3252551),(915,117112149942379),(916,67706708659224587333378089),(918,1134976933005123634),(919,1067472971340554304),(920,32040187080481120138575906),(921,4501537023824492797987),(922,218260172464162),(923,729669461565677652),(927,3219805),(928,4353697344013394501654),(929,1126034061355573426),(932,1010196552889848981024607404078),(936,423386197889835033),(938,14499618272979467206722),(939,1139539363417989240),(940,89070240825416),(941,774708206148550700),(943,89070240825384),(944,38387896044061079367925786),(947,1144003375592931454),(950,89070912028804),(951,16979959920),(952,810737003167514676),(953,864780198695960640),(957,954852191243370580),(967,837765198806908986),(970,819744202422255670),(972,89070240825464),(976,128657693253756),(978,729666712316706840),(980,1134996176338190460),(1001,1008895386771816544),(1018,423386199433338905),(1021,1148520721598955670),(1035,604181237950387018668943917188),(1038,1139539363417989216),(1051,66498779234051551420006532),(1054,604181238061297200779406622854),(1066,34088551882774),(1069,12147179560),(1080,990909029164671124),(1083,108307264643080),(1093,1053966022695403578),(1096,8670793971243444109475),(1105,1130522268021661844),(1108,609122116668419374541611278372),(1117,129756667871396),(1119,38387748713306718195802153),(1120,14647012061241271173124),(1121,986391134744920196),(1123,1126035161068748978),(1125,8191345281055680061597),(1127,140203572158634),(1129,20771479616322655426023469252228661254),(1131,554626153516774707917492453380),(1133,1130524467246309524),(1135,74356833860430607252635710),(1145,105010944286761),(1147,1148552059492458659),(1149,7047484989208865742996),(1151,9261364524272049627323),(1152,38388006963247091221545009),(1153,65974254845997),(1155,144290690780524746841345679812003532783622),(1157,1148522920622030982),(1179,62126769553453),(1180,508942495980642349),(1181,423386197889835030),(1182,436896996973273119),(1183,99516339322938),(1184,8389492795),(1185,9408947492307116638386),(1186,2150158270771006118228631549427716),(1187,864796144299327633),(1188,3691421716),(1189,140204578537635),(1190,3959857188),(1191,14647012050793696116740),(1192,117655663714311),(1193,9224480056518225911955),(1194,53330676531225),(1195,3959857172),(1196,387348603703902224),(1197,193140408490553001469529890820),(1198,32439150157865),(1199,9003002018649833939091),(1200,15905824890),(1201,1148520721666203798),(1202,65978281500721),(1203,572010485164728352),(1204,139653010940059),(1205,1126034061691338930),(1206,70730204146705234585125013),(1207,1139545959749345461),(1208,14456936645536870513363243336462368772),(1209,9076770979996407218326),(1210,101167352012950),(1211,139103993102500),(1212,6862918458832794853396),(1213,2150158270771006118235229424582662),(1214,4686022498754260066359),(1215,837758600931737658),(1216,5152341173534742342002605238239382),(1217,954858789118541908),(1218,139098757431340),(1219,47834460618772),(1220,9003002020299303198868),(1221,9371783728247932821545),(1222,866596112242180292797012377630),(1223,73751264213560903794311208),(1224,30240126828564),(1225,8389361723),(1226,128657491853424),(1227,1153061709319864540),(1228,9445881522748867313884),(1229,9445872513900344090717),(1230,9076667381809868628118),(1231,563003285440167968),(1232,138551418126380),(1233,572024229395619902),(1234,68010047053911997807755400),(1235,1468220762422280200),(1236,7859263336088861835304),(1237,9445881521098324631742),(1238,9408979025751650787518),(1239,549474892626976794),(1240,4746628606161629969044627518537862),(1241,50583239565331),(1242,571992890495311913),(1243,8389361715),(1244,1724197950976484900374946167070729),(1245,963835197752254543),(1246,132042519677083008819631920249563324235782),(1247,69825297104947),(1248,571991241496346666),(1249,41543364890752995782598201984075350168),(1250,40136872591377),(1251,531476438915391510),(1252,1139531116543770772),(1253,8523849836),(1254,25692736069540179337207812),(1255,14352044320389790793794),(1256,972894631594500229),(1257,9003002020299303198916),(1258,69823350890544),(1259,534855084482293098060597125175),(1260,1062971022390223012),(1261,9003002018649834406093),(1262,172883715516376600335676513985399561199622),(1263,2555776747748960717202868393869318),(1264,46732801245209),(1265,64874877435911),(1266,68727060521005),(1267,508960089106333704),(1268,135255903486023),(1269,328785314464317460),(1270,531457195314110505),(1271,216197523877076997),(1272,117111747092643),(1273,1144016568389640212),(1274,16980598910),(1275,382835108740366361),(1276,328785314934104084),(1277,382851052867067929),(1278,90713266470932),(1279,990910679572750469),(1280,980482666146410127409010647046),(1281,436884899660742676),(1282,75319768064036),(1283,3579096243393221804052),(1284,7969961829224420925593),(1285,531476439183843350),(1286,14610298737421724516418),(1287,959366237305086064),(1288,140203504746662),(1289,508960090381426720),(1290,9076626847213796114495),(1291,35737148137504),(1292,139654956753022),(1293,436899744678412305),(1294,50583374045204),(1295,1004422576154566802),(1296,1582191373794443236556237485244420),(1297,9003002017000365596820),(1298,72241139578356694281363497),(1299,62126769414176),(1300,391847256133091353),(1301,91812442480648),(1302,50583239565332),(1303,563017030879158357),(1304,134153573269613),(1305,508960089106317320),(1306,4169401049958951755801),(1307,2555863408085367002833756348465158),(1308,3691421732),(1309,212949262803023434589264822288),(1310,1324083581899038757),(1311,9002984002600916377748),(1312,65289853400927223948673158),(1313,53332622581777),(1314,436889300727308305),(1315,531454996156563478),(1316,74357719304142844427124758),(1317,15053020595190753755202),(1318,29017208250474767954673670),(1319,79791760641907464358526992),(1320,238717171549937672),(1321,1148555360309231794),(1322,391843405828882440),(1323,14351864145614343290884),(1324,572025880072405054),(1325,531478088451285062),(1326,6899884019419941470371),(1327,68725651185684),(1328,138551015940220),(1329,8523849820),(1330,8634058123375895674992),(1331,9408979023553500029150),(1332,563000534513328169),(1333,508966138030923824),(1334,531472590490353686),(1335,68725651447876),(1336,9408965512754617630815),(1337,139098757922860),(1338,30240126902313),(1339,1139531116745236628),(1340,50583374045252),(1341,9002839869818506780819),(1342,118477608307068424572575750),(1343,508967237542289425),(1344,247722721268752392),(1345,5704687635),(1346,139654956302380),(1347,604181238061297200778131513478),(1348,237708063293524588112805756934),(1349,193137990638882247014325813254),(1350,135253219131503),(1351,4161200135),(1352,292183169190877664491053064261),(1353,172884214058017037191823295169664402341933),(1354,68725986992187),(1355,134706147934374),(1356,139100435202102),(1357,119988322805682997972639750),(1358,999917878962176150),(1359,1153061709118423230),(1360,14832083003),(1361,33854018572299826645975086),(1362,46732801359897),(1363,46733204037657),(1364,116556554731564),(1365,69827377856604),(1366,9408965512754416566462),(1367,8191327264457341984921),(1368,855784546460819582),(1369,855785096552530070),(1370,8670771450496058425507),(1371,32040186972370535933067268),(1372,14647012061240600240134),(1373,10404346509174205923358),(1374,81917307691044),(1375,67078128689202),(1376,508966136889843753),(1377,18777069638416842899610720161738465286),(1378,1582191373794258791633498526580740),(1379,128657491853432),(1380,235228555994759613457901862916),(1381,68725651447828),(1382,4169401049959085973529),(1383,123315045777652445849600045),(1384,1053962173263855674),(1385,328785314866995220),(1386,2576059158259343650326785458044932),(1387,35738289020969),(1388,130299711848496),(1389,1053962173263740972),(1390,2150098839976533167854894152990724),(1391,2251510887994791519974630409420804),(1392,508960088569258009),(1393,2292174757820739162940200003551238),(1394,9297974263098257735804),(1395,1139510215889633321),(1396,292766415063457833),(1397,1053962173263904832),(1398,1053962173263806516),(1399,9999671349),(1400,328789163828871193),(1401,436871705521192977),(1402,973056536625236998775969464324),(1403,139104127500408),(1404,324298208920715280),(1405,172882219932017626141809767078320173989894),(1406,73753109063630654812078228),(1407,123314344747336099095494722),(1408,572010484828979259),(1409,1053962173263822902),(1410,1008892082800304153),(1411,572010484829003835),(1412,1139541012483833908),(1413,119688341966159519812812806),(1414,508960089911697440),(1415,2693463351933144473625),(1416,1677885447),(1417,1130532163626246331),(1418,382835108404863001),(1419,139101375668387),(1420,116558433640501),(1421,62126769381408),(1422,16980025464),(1423,572022027821768727),(1424,53332421550100),(1425,4169292952571235082265),(1426,1135035763589218428),(1427,9076897082984795431090),(1428,9334867722652938068009),(1429,53330676416537),(1430,508960088569225241),(1431,128657491853352),(1432,572022031445876783),(1433,391847256401567769),(1434,572022030372134943),(1435,69827176611919),(1436,10846928736112460767240),(1437,237708063957665923211175526406),(1438,572024230804463647),(1439,12549783596),(1440,139101174399028),(1441,139100301033524),(1442,139104127500400),(1443,18611402986106112290205841887171256357),(1444,202684525636100104),(1445,101553938307238249435103248),(1446,572022030372397118),(1447,26391030816776),(1448,1139548708125802560),(1449,118779396986073865080848388),(1450,10883876259756947587076),(1451,35738087710761),(1452,35738087579673),(1453,2515256504055474295104290190131206),(1454,982950083412206698027672608774),(1455,46734747738132),(1456,20771013044145257318815120054573842438),(1457,1157564200911495232),(1458,328789163828887577),(1459,8389353557),(1460,68727463485525),(1461,508942495980642345),(1462,6510207008),(1463,619044377583409274917980520580),(1464,3671425657123832929814633876013062),(1465,819754096349077556),(1466,1787970838340345860),(1467,106179065888221067641339624942728562917380),(1468,1837510434241421316),(1469,3579091706258489786385),(1470,508936997617082376),(1471,7583948848),(1472,139100369027116),(1473,16980025388),(1474,1157564200911765600),(1475,292756517445337105),(1476,139100368863256),(1477,1837537924649664558),(1478,16980025408),(1479,2147688455),(1480,819722210310119483),(1481,328785315336847385),(1482,26391030841349),(1483,1771072098454263242773),(1484,571992890763747369),(1485,123616244075262640916799494),(1486,138551418126388),(1487,237713202408993703785947922438),(1488,62126769553449),(1489,572019279445581865),(1490,1324083582100373543),(1491,141304157175905),(1492,139098421821464),(1493,283744370790965268),(1494,4685909891718998056985),(1495,237708063293524584814203764742),(1496,118479416146543790589607942),(1497,864785694038827049),(1498,62126769307665),(1499,119686534126683053747281926),(1500,1134975278569955337),(1501,436879402505281544),(1502,247724370804678691),(1503,75565981279679744934830142),(1504,9261364524271848087700),(1505,2292184661037272306932420326916102),(1506,8117522257818525302908),(1507,140204712927437),(1508,425883413369146834369548369936),(1509,7583834119),(1510,20771479569277307081933198623699615750),(1511,7584186447),(1512,100063477383175),(1513,572024230268117079),(1514,6174711875),(1515,99517815881782),(1516,6510313551),(1517,563017031214661709),(1518,563017031214604365),(1519,14499438109751106387972),(1521,887309743919513732),(1522,89070643503128),(1523,12147621932),(1525,35736879570961),(1526,33853834064318994309169168),(1527,12147064872),(1528,1099008064605298861),(1529,4686022498755333808183),(1530,12953493616),(1531,139105066909852),(1532,1058448727910678691),(1533,12952436780),(1534,9335119983066211516460),(1535,119988322805685195720671236),(1536,262469585527588075253608267780),(1537,193138595802885435365712404486),(1538,9076622342513851834518),(1539,77380661308244186231382176),(1540,1013427026160492697),(1541,842259452181970968),(1542,46732935602201),(1543,69823350825001),(1544,4501537032622934777875),(1545,572025879401341013),(1546,1148552059492458679),(1547,69827377766485),(1548,819743653069250706),(1549,110621361583210181670862894),(1550,139100771516440),(1551,1157565307067269232),(1552,23576045938032255156076560),(1553,61026049794084),(1554,571992890495377430),(1555,1067472970535247924),(1556,131403183644839),(1557,53330676531231),(1558,53330676473887),(1559,5071142201107727433211534411808914),(1560,1058441031262027910),(1561,6862697755510334504992),(1563,9003002018649834152084),(1564,29017097570010325697363977),(1565,4169292959168036372505),(1566,4169292948172920094745),(1567,77380661420849021732085950),(1568,572017632325853267),(1569,508967237542551600),(1570,11990680904179520684036),(1571,4686004453566807547935),(1572,1582191373794258791636246970105860),(1573,3556933651),(1574,7971197443990832086991790133018630),(1575,2576170576490284032236265043787782),(1576,9003002018649968648388),(1578,64877494984711),(1579,609131789255712101706524459157),(1580,9002984002601856040981),(1581,508960090515644448),(1582,104465886896278),(1583,837760250198573100),(1584,9408668240540568068240),(1585,5152341163862155053838420426391715),(1586,2292179709277115165411320730419206),(1587,14647012061240600199174),(1588,2576145827663652890332513010057222),(1589,8389533803),(1590,140204578537530),(1591,21103644591356310488466182758950109190),(1592,29140078198789),(1593,20936923122511246352476432229346639878),(1594,12961311729172318836749695477174288388),(1595,14647012061240264695814),(1596,604180029024783564175887999026),(1597,2150175607069896720337866078683142),(1598,1004420376862843026),(1599,53330676359185),(1600,46732801318917),(1601,17614238560734473457059873699916021766),(1602,238718271330000935),(1603,4353724369459785146409),(1604,119688268377364150849486914),(1605,8389402715),(1606,118780098020886115820675078),(1607,105015575634082),(1608,119989023840511191697997830),(1610,99517815881786),(1611,292170473846228521325665894420),(1612,138546988621889),(1613,8523522113),(1614,14462814860124271362078),(1615,391847256133115929),(1616,8389484589),(1617,53332622319625),(1618,139100368535610),(1619,4381530368342877960579801465110664),(1620,20936923117559486195339417478492135430),(1621,66498742336049359281397818),(1622,35666890761363059643064389),(1623,8389492787),(1624,968391031162069145),(1625,508960090515800137),(1626,563009333223923732),(1627,819684822552518693),(1628,837731109046755353),(1629,283744370790965256),(1630,4686022500403527557175),(1631,9445881518899301408958),(1632,66498742336044959153995809),(1633,69827377897517),(1634,73752592523266994364391474),(1636,4362477613),(1637,544987237797503046),(1638,7822284272946888998961),(1639,1076475217490837552),(1640,9002839869819446263845),(1641,1107986675685277831),(1642,633902378359595186578265948374),(1643,508966135749017647),(1645,572025880072536158),(1646,963840147165290563),(1647,9445872506202085826686),(1648,436889300592893960),(1650,3579091715055656665105),(1651,73752334255331460054949938),(1652,7859123712404174839860),(1653,76473192162267170082291764),(1654,824257699868868660),(1655,9076667381809868628134),(1656,100617327509624),(1657,1947304460244021052212809321086982),(1658,508967238280421393),(1659,13540207406371123019780),(1660,14027366544),(1661,563003285439946777),(1662,7969822186296669536388),(1663,508960089106333764),(1665,980477830443131674390876635142),(1666,139104060211364),(1668,74356059205296692592320662),(1669,119988322805682997972582406),(1671,436900847076089929),(1672,68726725288013),(1674,73752592523266994365440157),(1675,572024230804963375),(1676,1648386740300128302),(1677,990909028023566469),(1679,116004651442196),(1681,163424407381511107640194809860),(1682,38387748713332559537995867),(1683,50583239335955),(1684,414377900465627161),(1686,69822948237350),(1687,1144019870683160640),(1688,4169459609948582846505),(1689,572025878663061566),(1690,123151745294385),(1691,98960409002033),(1693,237708063994631475549702389766),(1694,531472589483319315),(1695,8265096207109129740400),(1696,508967238280945737),(1698,2398315445104255746056),(1699,129756667871269),(1701,4353679326865300561939),(1702,117111142588453),(1705,436884901003075609),(1709,70730204146705235658973346),(1711,29140078370836),(1712,73751227320072757449007252),(1713,9002835366218879410324),(1717,14832099453),(1718,17614096554156082120614530692296097798),(1721,2150098845114467901217068145491972),(1722,25994598652619354292748296),(1724,62126769496111),(1726,128657491927237),(1728,1139528917520195737),(1729,1153061709319676109),(1733,4686004472810408919062),(1734,609131788111892360949530804372),(1735,65289927187904619238072468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40d48b71076d 0x1ecc246813f0a3e 0x70640188250846 0x1954009894b14c9) (w 0x22641b681c10ca6 0x7061a2800500ee 0x23f41b5836d0175 0x226449187b311a2)) (q (w 0x109205dc0770382 0x1e3405d8405030a 0x70603b8889111e 0x70413c8cc1076d) (w 0x1dc1a2848d027e 0x1432980771116 0x206c40a84048383 0x6a458d42af9796))) (q (q (w 0x199c27b82af0002 0xdac1b6848d027e 0x18dc03b81c1055f 0x70605d8345000a) (w 0x225c0da85011865 0xabc05d81c100ee 0x18dc03b83450176 0x83403b8009000a)) (q (w 0x2f7c0f485f6800b 0x10144314009991a 0x21643c2885300ef 0x141b88373181a) (w 0xcc350887e8177 0x297c28289e10d0a 0x21d4437878901da 0x2ee00280bb109a)))) (q (q (q (w 0x21920e0cb671289 0x1469b41e9800a 0xdac135880c855f 0x1e1417d820d0116) (w 0x27c63587550e76 0x145b3885910a6 0x31ac04f875514fa 0x171415783b716ce)) (q (w 0xd9c42f85450d2e 0x21642aa80bb0c5e 0x1443188530f0a 0x63c0c986ce84d7) (w 0xd161928962855f 0x1b3c42783a5822e 0xabc202853d06d6 0x31ac04f87550e96))) (q (q (w 0x4fc431826b16ce 0x155405d820d075a 0x14429878510b2 0xdb403b41e983d2) (w 0x7a432b884f06d6 0x14429878510b2 0x7a60c28baa80ef 0x2542135c1930711)) (q (w 0x111c4dd43898966 0x84c5b2820a880b 0xf5c04a828104f2 0x1c4c37f871b071a) (w 0xcc355800b14ae 0x7a45888b190d0a 0xb04161850513c2 0x4fc1738a5f057e))))) (q (q (q (q (w 0x2ec17d820d091a 0xc4203bc07701da 0x84e08b8095864a 0x197c1b383ad0bc1) (w 0x1dc43080bb0c5e 0x1a8469f40bb800a 0x14144f086850066 0x3b4246813f14be)) (q (w 0x33ec3d788cd11f2 0x2ee00280770176 0x18dc03b818110c1 0x225a203c0050176) (w 0x195c2038cfb154e 0x24ba03bc0770176 0x278434280330d42 0x24243df8a5f0a0a))) (q (q (w 0x21a410680ed11ba 0x161068077000a 0x1de32586571139 0x144968ca510c5) (w 0x26ac34c8a608177 0x101e002807706ce 0x31ca211c349123d 0xbec41482ab1772)) (q (w 0x20a2232c9050f76 0x101c21145e19636 0x6d42f04407800a 0x101c00289270847) (w 0x209a203c0bb0692 0x6d421246a1965a 0x227444a89ad112e 0x1403b8367080e)))) (q (q (q (w 0x2c6c40644078176 0x218437fc1b5084b 0x101c433885f135a 0x2ec002807706ce) (w 0x101e00289308177 0x28ec0338c4d13d5 0x2f1427b8d271696 0x29f436587391052)) (q (w 0x17840d481b1075e 0x24143dd848d027e 0x17144d58c1f11b2 0x18b449385450d2e) (w 0x1ce61b38005123e 0x1784445c0051259 0xdac1938739036a 0x1405d836906da))) (q (q (w 0x201c28f89268bc3 0x2c6c0d481b5178a 0x194c592888b1052 0x123409f85e10caa) (w 0x178605d8327000a 0x179a39cc6a11249 0x2c6c40749bb8036 0x16e2532c87d036a)) (q (w 0x51c24a45b99636 0x1aac1218b4f1576 0x9cc69386e713de 0x29f44118bc509ee) (w 0xebc46687af11f2 0x17042dc81a9036a 0xc9c002848d027e 0x27d44d6836d06d6)))))) (q (q (q (q (q (w 0x218a121c367041a 0x9ce43081b5084a 0x2ec1b389ad0486 0x2ee10685e113ea) (w 0x2ec42f83610ffd 0x298444e40bb8bc2 0x1444183690487 0xaac0a28b1a884b)) (q (w 0x45c18b8829043a 0x7ac1984145859e 0x14f432484e50bee 0x2d6c64687530596) (w 0x2ed2165c6cd0daa 0xdac16544e58362 0x8342328005041a 0x1446c89050f76))) (q (q (w 0x514367842309ca 0x1094317888b055e 0xd9c43384070c3e 0x51605d8471000a) (w 0x6430684eb0915 0xda41a4889a8597 0x10844dd44079102 0x2f1c2a68ac68847)) (q (w 0x2cac492862f197e 0x24ac203836712ca 0x35627b80d4880f 0x24ac20386990e71) (w 0x14ac3fa87ec880f 0xd844fa83670d22 0x1f9a212c62b041a 0x22232cb051636)))) (q (q (q (w 0x2d6c29e80eb09c6 0x138e08f861f08e2 0x256c2c685931a81 0x53463d80eb0012) (w 0x6d45868a031636 0x1b541e2875309c6 0x24c3fa8a6d0d9a 0x141068371023e)) (q (w 0x12cc4a882af08e2 0x2994004c61f09ca 0x101c21286990b82 0x15345e384228127) (w 0x184c4fa8699197e 0x1194167820d0c5e 0xd9c04983611006 0x1a4429587f48127))) (q (q (w 0x3ae10689f50d32 0x3ac432800910c5 0x2ec0a2809306ce 0x2c2433940098c56) (w 0x183c290869913ea 0x1fac3178699197e 0x24426820d06ce 0x9cc05d81450126)) (q (w 0x2605d81450126 0x3172049c0671071 0x117442b40bb822e 0x171453840eb8bca) (w 0x225c1b4887c828b 0xabe606800884e7 0x178a203c0051106 0x49c1eb814b07e2))))) (q (q (q (q (w 0x295c13c86df0e36 0x7a40198ac30d56 0xb0c4fd8b5f13c2 0xb9c2e285f50582) (w 0x26ac2a28c1f0d2e 0x1eec00480ed06ce 0x18bc17d88d9120a 0x12c2093c005123e)) (q (w 0xafc13c81e91952 0x6d41f8c2e7076e 0x3b41068127124e 0x1448287bb0012) (w 0xe94367412785f6 0xedc0da850909ba 0x1c543a2838d04f2 0x22743428b5f16ba))) (q (q (w 0x4fc1738a2d057e 0x1eec171820d075a 0x11c413582fb11b2 0x3b40028931006e) (w 0x49e20381270012 0x14093895700ed 0x21f203bc00901da 0x1dc4fa89ad055e)) (q (w 0xfc2093c367041a 0x24135c0ed041a 0x27d44d688f90f5e 0xbec1b3820d00ee) (w 0x2db41354127824e 0x49c1578009171e 0x24606826a824f 0x49e09388f50f56)))) (q (q (q (w 0x248c66b85a11a09 0x277c4f083d103f6 0x17d415e82bf13f6 0x3b43d788f905ce) (w 0x6d40d881ab0012 0x1dc1068127075e 0xafc1a78894824f 0x49c4d687ff05ce)) (q (w 0x27d400480ed06ce 0xd12093c20d00ee 0x220417183ad027e 0x3b40a48117181a) (w 0xabe00483090012 0x9ac22284471995 0xabc60680370712 0x2a62135c1270012))) (q (q (w 0x1dc17382bd057e 0x2f12157c00901da 0x20144928521069e 0x1dc002848d027e) (w 0x1de13581b50352 0x142426e82130d9d 0x1a145af8b5d0e8a 0xb9c15d8a2d1632)) (q (w 0x6d4157862f00ee 0x49c238838904d6 0xd9c24683ad027e 0x3b401b82e3000a) (w 0x286449a40098012 0x1de004820d000a 0x24d4404834f13e5 0x83400480ed000a))))))) (q (q (q (q (q (q (w 0x24106807710d2 0x27c5b38bcc800b 0x328414a8bec8013 0x1de5b382a504d2) (w 0xecc1d881ab0011 0x1449b88248013 0x1456b412797de 0x49c0028ba117ce)) (q (w 0x218c0028008824f 0x2642c878510a6 0xaac14b88fd176d 0x2d7452b86f90416) (w 0x1a1458c80770066 0x6ac0d889e11622 0xec416082c30766 0x4fc00480ed154a))) (q (q (w 0x260938005091a 0xa6c1d981ab1585 0x1eec002892d0762 0x2443388d9120a) (w 0x6641d44009824e 0x66649b886280ef 0x1fac0048005130a 0x152c4e14127824e)) (q (w 0xafc435420d890a 0x32e40934213857a 0x20c2135c009069e 0x9ac5538005126e) (w 0x49c004834f06c6 0x1fba157c80304d7 0xec415f82a50cf2 0xabc076800505ce)))) (q (q (q (w 0x16093800904d6 0x2262004c3a70a9d 0x13b42a941278696 0xabe1088b6e84d7) (w 0x15ea184c2071321 0x77c35343458106 0xb9c0718bfe8713 0xea62138506874b)) (q (w 0x32221d2c8c10749 0x15ea1f8ca0d0c7a 0x138435744079afa 0x287c2b6442583c2) (w 0xa541d8442782fa 0xda4514446586e2 0xf1c25c4485858a 0x33c2fb43c7878a))) (q (q (w 0x138e0c28cba8973 0x70e0ea81c300fd 0xc3a275c19110a9 0xaca276c1ef03e6) (w 0xec4332827504c2 0x98631f832b01f6 0x5da0bac63f02e9 0x18320bbc4830902)) (q (w 0x194c30645098caa 0x1e8431b86668a7b 0xb3c30c89430846 0x149428a84f70c5e) (w 0x334c10c82ae8a97 0x181c241811105f2 0x18bc30c82cf0a96 0x1a3c004868c855f))))) (q (q (q (q (w 0x18bc45d85990d4a 0x128421182af05ea 0x14942a5860708fe 0x1864293851b0a2a) (w 0x263178353059e 0x11a157c211079d 0x5dc0bc809b00e6 0x15342b2869682f3)) (q (w 0x73c03944a18b9e 0x4a0e7c17d008e 0x5e40e784390942 0x181c1a3831b0c5e) (w 0x2408884a90902 0x12861ef86190432 0x5e44858079039d 0x86425484d70942))) (q (q (w 0x11fc2418b6f07be 0xb3c08886190c0e 0xd1c18d80090c5e 0x250c2848d7c82f3) (w 0x18640bc81cf895e 0x2431782cf0222 0x1d6c1b38ad682f3 0x343bf8ab10f26)) (q (w 0xb3c33a8179002a 0x9620bcc35306ba 0x7e450885850516 0x11fc317822b07d2) (w 0xd1c0bc8211039e 0xb3c088861906ba 0x73a0bcc0090c5e 0x2410880450906)))) (q (q (q (w 0x334c088861905f2 0xa2e31782cf02f2 0x120c157c219055d 0xbe4669828b095e) (w 0xb3c317800902f2 0x1d6a004c1110c32 0x4cc3b9897f15d2 0xd7410c82111352)) (q (w 0x1864257848306a6 0x241a385790222 0x25fc4f2875a8267 0xf2c00a87bd0f6a) (w 0xb4c438836107be 0x4cc17c8a7b06ba 0x4ce30c83470222 0x58a145c0550d15))) (q (q (w 0x47c1e34163994e 0x18fc4bd838d078f 0x19a433384290c76 0x14fc30f86d10e2e) (w 0x2e3c368874f0ac2 0x6d42ae819316da 0x14fe6508c888943 0x12dc25a812315f1)) (q (w 0x3fc10887728a97 0xbb442845938082 0x9fc33f45b983f6 0x16e213fc3810656) (w 0x9521c0c0e10b26 0x7c4144c3370512 0x2c3a2c9c8cf0a9a 0x15ea2dcc8331766)))))) (q (q (q (q (q (w 0x121c2dd84af0702 0x183c303864d16a2 0x19a42818a0c8703 0x63434044879942) (w 0x30e20c6c383065a 0xb5c24c4383830a 0x178629884ba8933 0xec44e585d71201)) (q (w 0x1f430e8a590cfe 0x19261b785d78c72 0x25ea345c2cf1b1d 0x1fa368c2ad0532) (w 0x323c2a646df9a5e 0x196458946e79422 0x1c5e1a387f08e2b 0x12a238dc94d110d))) (q (q (w 0x8e239cc10f07be 0x19145f947458406 0x194156823c8e9f 0x92612488868ea7) (w 0x28f2445c2e5057e 0x180c21149018466 0xf2c1e784a6924b 0x108400e80130036)) (q (w 0x250e15285e4894f 0x166434786050b35 0xdc30f885e8b37 0x54406b8c1892a3) (w 0x32c0ef8ade81af 0x15d469689c10cfe 0x54613f802f06fe 0x16540f080cd15b9)))) (q (q (q (w 0xbc4e0832d0cfe 0x86445d496584fe 0x19142fb49a987be 0x25124ddc037057e) (w 0x12c24e0c1fd040a 0x2d9c50649c380ce 0x22d24f9cca104d2 0xb92501c887152a)) (q (w 0x20cc50cc5ab195e 0x22d4458871b0696 0x70654181c0943f 0x90455a857f0b3d) (w 0xf6c3b9833115d6 0x33426d873911b6 0x134c60484a90192 0x70445586d70a0e))) (q (q (w 0x168c4ab866701c2 0x22c433285a10b52 0xd2c44382bf0c7e 0x80c10381ff1066) (w 0x22843e78a1f03f6 0x13242aa8791114e 0x38c6254739916a 0xcc46b9832c943f)) (q (w 0x19942d4850709c2 0x18fc15f8c6b143e 0xd2c4438a2d9326 0x1e4445388a11066) (w 0x80c50c4a3d916a 0x299630a8bc094c3 0x12bc240872f1175 0x298451e4a718c2a))))) (q (q (q (q (w 0x22c439c88b50aaa 0x7fc16082e4947b 0x81c07482ec94fb 0x28f639c8a7d147a) (w 0x221c1a58b151065 0x1ce451e80ed12ae 0x20cc53088b08e73 0x162c2fb4a3d916a)) (q (w 0x1adc4a2847d1533 0x12ac26787cf143e 0x229c45084b308fe 0x11f624680370f22) (w 0x135c4a2872718f1 0x1c9e30a813f143e 0x33c2fb858b0e61 0x29c423e87270dae))) (q (q (w 0x38427b850309f6 0x7ec10381ff0cca 0xafc31f89571326 0x229c45088870e36) (w 0x22bc01b88b50f22 0x11f61a58615091a 0x11f4455834b1405 0x11f651e8739115e)) (q (w 0xb5416983df0ee5 0x12b42aa86df0a7a 0x149428a8aeb0c62 0x44430c84cf0956) (w 0x1a2a2c5c47d10a2 0x444267858b0636 0x14f22c5c47d10a2 0x1864284453d8c56)))) (q (q (q (w 0x149451145098c56 0x3352345c1110c32 0x2bac32985cf0d4a 0xbbc09946a58c56) (w 0x1a2c35285150a12 0x162c456861f00fe 0xbbe23e88510aaa 0x221c45d863f12c1)) (q (w 0x22d424e82f5068e 0x120435285250266 0x11fc456861f00fe 0xf6c25441338aaa) (w 0x1a94292813305eb 0x4442aa807f0902 0x22b430f847d10a2 0x1992099c2ef08fe))) (q (q (w 0x18fc45b86671526 0x3284443832302f2 0x2284157834705f2 0x182c08886190f26) (w 0x11fc456861f0906 0x4cc23e8851116a 0xf4425989a685df 0x1c9425584af09ae)) (q (w 0x18fc333853f09ee 0x22940338347110e 0x22d42aa88a71142 0x4cc3e781110c32) (w 0x1974177847d10a2 0x2142099c47d10a2 0xf5a177c47d06ba 0x16ac45845098062)))))))) (q (q (q (q (q (q (q (w 0xbbe45a82ef1066 0x28bc31f8347110d 0x4cc455847d10a2 0xec2099c2ef116a) (w 0xbbe58583b31402 0x8fc0c282811871 0x199223ec3b10472 0x156a20cc6670832)) (q (w 0x15641d4458b88be 0x199433485e50c7a 0x2a621d4c5ab18d6 0x10bc01b81c1091e) (w 0x7064ab82bf0cce 0x199c06884e10dd9 0xc1419680fb0cca 0x18fc1b482c50c42))) (q (q (w 0xda4616816e891f 0x1a744d5465d806e 0x24ea345c3910cae 0x46c0a481e9030e) (w 0x7a6322897c8237 0x27ba352c385117d 0x16ac56046df8542 0x18f427d86628ddb)) (q (w 0x1c6e1d48a168cc7 0x63c059802716ed 0x5240a783b3076e 0xb9c16082ed036a) (w 0xacc55c86b4831f 0x1b2663f86c88567 0xe94393c0e918e1 0xafc19843a58a7e)))) (q (q (q (w 0x11fc26784aa8a7f 0x1ce614285e28e63 0xbb245fcbff13e5 0x1a1607786850066) (w 0x316c27d819312f5 0x25f614d83af1426 0xdb41b5812f1325 0x140c3aa816a825f)) (q (w 0x198c63589cb0cd2 0x10340f283c882d7 0x140c27d8c6b0bee 0xafc4c9863f129a) (w 0xdb436449a7806e 0xafc5d08a8305ca 0x259632289649357 0x29320a8c64502a1))) (q (q (w 0x17742f28185050a 0x280623e83b693df 0xb9c07780e7117d 0x19940ff81c0917f) (w 0x1f02501c63f129a 0x89c3da405d80ba 0x5c00680150ef6 0x28f6319878a9447)) (q (w 0xd9c02c8a8d0cfd 0x1dcc03e86390c3a 0x3416b8317071e 0x1fec3e08017002a) (w 0x9ba538c05500ae 0x288c269876d039a 0x1f430e805300fe 0xb5c18b838f0ee6))))) (q (q (q (q (w 0x1f0400b8015001a 0x9be02a80570ff6 0x9bc20b83610649 0x15402b8317071e) (w 0x1db453887bd05ae 0x28f400b8015001a 0x28c05080990f1e 0x243b6426f8f16)) (q (w 0x1dcc1d580051306 0xc5c6698be50632 0x15400a8bd7180a 0x26402b8017001a) (w 0xc9c3c580a30142 0x290c15947fb84de 0x255459588d306d6 0x1241d282bf01f6))) (q (q (w 0x13ec33287970f46 0x1ed2159c63f0cce 0xd5c3c94a2398b6 0x1db41d2875b0566) (w 0x2f9426587d30a56 0x25cc658847f099a 0x5c0068055002a 0x1643cb87a30092)) (q (w 0x1fec3c3863f0f16 0x2a9c3c342b384de 0xacc3bd826f0ff6 0xe9600b8015001a) (w 0xd9c1cb805d0995 0xc74189830d0c16 0x15c02a83a50eee 0x1e1c01b878b00b2)))) (q (q (q (w 0x1514374405d8ff6 0x32643b381810f62 0x1743b980050eee 0x3400a82b30ef6) (w 0x18fc3c58059002e 0x1dfa02ec26f0f7a 0x12417380ef1406 0x9bc15f87970f46)) (q (w 0x57c0e6876c8567 0x15400a82e701c2 0xafc0298017001a 0x1e1c159898309a6) (w 0x15c3c58055180a 0x28c05087bd04de 0x33c54c42b38132 0x31fc3648b5712f6))) (q (q (w 0xdc3cb87a30092 0x1dfc15f80fb05ce 0x1994333842f09f6 0x5415987d3129a) (w 0x9bc31f8017001a 0x1e2c02a8c050f0e 0x300a159c7bd00ae 0x1dfc3cb87a30092)) (q (w 0xe96137801717ca 0x334c1d581790ed9 0xe943c38bd7062e 0xacc5f280051306) (w 0x3402a8015075a 0x28404c8057002e 0x9bc193878b0146 0x2f5c18c8cd282f3)))))) (q (q (q (q (q (w 0x334a159c78b001a 0x15c02a83170772 0xc660bc87930f16 0x135c2aa8a2d0f69) (w 0x25344ae8c7903fe 0xb9c07480ed1306 0x5c18e877f17ca 0x2643cb87a30092)) (q (w 0x18fc3c580a30142 0x182c2ff826f057e 0x634212894c874b 0x3a4071832b065a) (w 0x5c5f282e714c6 0xdc31f87970092 0x34cc3e943b9857e 0x5c006801503ae))) (q (q (w 0x199413186b8884b 0x9fc0f5859705d6 0x1e5c3d189bb0656 0x141415f80370c7e) (w 0x1dec2388b670cce 0x38469987b109a6 0xee4212815d02ca 0x5c0068055002a)) (q (w 0x1f043d6863f00a6 0xe941868367072e 0x1e2c02b80550632 0x1e4c159878700ba) (w 0x17613787bd02f2 0x17419283610ed9 0x5e600b800d002a 0x1db44ae83630eb5)))) (q (q (q (w 0x1540bc8c050f0e 0x174137878b00ae 0x1dfc00b8015001a 0x1dfc56b878282f3) (w 0xc341b3876d06c6 0x1e2c02b805502f2 0x54006877300ba 0x72c3b64179802e)) (q (w 0x98e1ad876c83d7 0x9be00b800d002a 0x1e2c319817900ba 0x1e0c49c87b480bb) (w 0x18c44b9417992fe 0x12da159c05900aa 0x72c19042eb8196 0xd7450b8782861b))) (q (q (w 0x2640d481db0efe 0x3400a87730142 0x3d43b641db802e 0x14c02a81db02be) (w 0xb8c00b8015001a 0xc7c0f5816483b7 0x34029805503b6 0x1e1a0b2c017002a)) (q (w 0x76e02e816515de 0x3417d830d0ed9 0x1740b28017002a 0x57a0edc1db0516) (w 0x5943c381db15de 0x59602e805300aa 0x76e3fa811f140d 0x11fc4b985f90955))))) (q (q (q (q (w 0x1c620f5c05900aa 0x1e1c4c8802703be 0xa0430a84ab010e 0x11bc2fa8479060e) (w 0x2c42ab84b71276 0x52c0a4876d1306 0x5408f811b03b6 0x28404c8017001a)) (q (w 0x13dc02e86210146 0xcec19f82568237 0x2efc65e83670f26 0x180430280170bde) (w 0x18840f4878f083e 0x28404c80a300ba 0x1db41ad87bc83b7 0x1dec00285010f26))) (q (q (w 0x3400a87d30566 0x184c3de428b802e 0xace07685010f0e 0x26415986151305) (w 0xace08d80a30142 0x1d9c34b859d1af9 0x11bc61784b70a62 0x260c25484ab0c16)) (q (w 0x5c00680150a02 0x13dc05180a10132 0xc661a787bc861b 0x1db438683570eb5) (w 0x1ed434d87bd0c7e 0x15d43c987670d22 0x3400a897f06d2 0xe961b3805d002e)))) (q (q (q (w 0x1dcc1ba86c30ecd 0xd9c15987bd061a 0x384050854f074a 0xa2c3d6811f0236) (w 0x1740b28be50c42 0x5c00680150fa6 0x3400a876c861b 0x10961a783b9802e)) (q (w 0x2842a783a5061a 0x17414587ad023e 0xc3600b816517ca 0x1db43c383610f79) (w 0xe963bd80ed0a02 0x38427b830d1312 0xa2c3d682b30236 0x543e9816517ca))) (q (q (w 0x27d2186c017001a 0x14043fa87bd0a62 0x3400a88db0ef6 0x141627b805d002e) (w 0x1f4c28083190ed9 0x3cc00b800d002a 0x53401286b10db6 0xb2416285570f1e)) (q (w 0x28a43a88c9f058e 0x28404c87970092 0x1eb402e811f0146 0x5c00680150fa6) (w 0x180c25583a481e7 0xacc28280f3061a 0xa2c3d6811b01c2 0x3400a87d309ee))))))) (q (q (q (q (q (q (w 0x3ce00b816517ca 0x1db43c983530f0d 0x540028a1d01da 0x5945f280f3001a) (w 0xd4c3b6411b802e 0x5c00680150517 0x116c2e387b48567 0x12dc2f7847717a6)) (q (w 0x12429883870ab6 0xaf418382810f2e 0x1743108c9f023e 0xc6633387bc861b) (w 0x149417a43a594ee 0x28441d284210eda 0x46c4c1805900ae 0x1d9c04c80a30142))) (q (q (w 0x3cc1598787061a 0x543e9816517ca 0x158208dc017001a 0x18ec1c58ae30366) (w 0x1a4434d87bd1326 0x12dc29585330a5a 0x18ac3da811b0bde 0xd9c3cb87a30092)) (q (w 0x47c15e83070502 0x1d9c02e8621193e 0x1e4c1598787061a 0x1f4c0b28be501e6) (w 0x46e00b800d002a 0x1e3c25084250f79 0x28404c836906e2 0x1b3217ac05d0146)))) (q (q (q (w 0xc0457a83b504ee 0x9429680b505ea 0x5240a6855d0ac2 0x46c0da893d12ce) (w 0x1e5c3d18049023e 0x2f9400680150fa6 0x174310801702ca 0xacc3c940b581e6)) (q (w 0x130c295855d036a 0x2f94079805900aa 0x5400b87d302ca 0x11bc694411b801a) (w 0x544b984c70ef6 0x16400b800d00aa 0x7a41a0878e84ef 0x1e1c13b862d0f82))) (q (q (w 0x6d43c9876d0236 0x1eb4261852b0aba 0x26402c8055016a 0x543e980a30142) (w 0x5c0b28be5001a 0x2d6079805d0c42 0x38402e89490f0d 0x9de043876c8237)) (q (w 0x5c0068015143a 0x347c3bd42f581c2 0x15400a897318ae 0xbec02c8017001a) (w 0x76a186c0e100ba 0x25a42a8849509ce 0x1db431680870f82 0x1eb4261852b061a))))) (q (q (q (q (w 0x154070811b05ea 0x3400a80a100b2 0x21e079801702ca 0x19643e082cd12fd) (w 0x5c00680150ca6 0x228c210411b80ba 0x1fd43c789830cb6 0x28404c8531059a)) (q (w 0x1eb408d805d0146 0x181c02a8601098e 0x27d418c411b80b2 0x21c05a86370236) (w 0x1f4c0b28be501e6 0x21e00b800d002a 0x135a05ac1b316f5 0x1ed2079c0870966))) (q (q (w 0x6cc3bf8959159a 0x5400b87d3035a 0xc1c140879d001a 0x3cc02e8621060a) (w 0x17208dc01717ca 0x2f9408d81411292 0x18c4265411b802e 0x46c15987868283)) (q (w 0x543e981b50f26 0x46e00b8be5001a 0x18c4265852b1445 0x543e9805900aa) (w 0x46c23f8017001a 0x136407987ad0f3a 0x123426c411b810e 0x11fc0a04165810e)))) (q (q (q (w 0x15429581651306 0x28c07987ad00b2 0x1e720a0c0a10132 0x1e720b2c14b00be) (w 0x59401280311aea 0xe1c17e80b50e32 0x1f4c0a08d170d02 0x5c5f2800d002a)) (q (w 0xb1c2f880f30c42 0x50602e811b0592 0x136423f86190c19 0xaf43c382bb010e) (w 0x195c07987ad0c5a 0x3400a81410ece 0x46c162878f002e 0x28404c80a300ba))) (q (q (w 0x25fc24787bc81e7 0x1e8c3b6834706c2 0x3400a87730f2e 0x46e02e82b3002e) (w 0x1dfa0a0c34f0ed9 0xd2c0b2c78303b2 0xb9432e878f0eda 0x1e8c024877305ce)) (q (w 0x28c05080990f2e 0x5c00680150fa6 0x17408d8787057a 0x1ed42e28c42835b) (w 0x14c43b3862b1492 0x32c18384b70462 0x1dfc0ff86d7019e 0x12417382e5005e)))))) (q (q (q (q (q (w 0x543e980570f2e 0x123409f8017001a 0x3cc26787ad0f3a 0x46c3c382bd010e) (w 0x572043c05d0c42 0x1543c380f5063e 0x46e0e58053002e 0x17417d83610641)) (q (w 0x3cc029805502ba 0xed414e877e83b7 0x2a0c4de82e48567 0x1e3c1a48787057a) (w 0xacc1b4837106e6 0x76c0d483630f06 0x2643cb87a30092 0x21c3bd80a30142))) (q (q (w 0x543e987730eda 0x1741378017001a 0x3d4577805c8143 0x1db4050801701e6) (w 0x2860068015002e 0x10b45068d0b0efd 0x2d9c33482e50c76 0x1e8c024818114de)) (q (w 0x1744d982bd0f2e 0x1f4c05087bd0a02 0x3cc3b681ad0236 0x5400680870ef6) (w 0xd740bc4087802e 0x3400a876d068e 0x1e4a050c05d002e 0x3400a80a10516)))) (q (q (q (w 0x1544d240a1802e 0xd5c042405380a6 0x1a7409b8c07084e 0x15d43c9876703a2) (w 0x14c5f2811f090a 0x17404c81eb0f5a 0x5c4bf876d0a36 0x14e043800d002a)) (q (w 0x168465f8615080d 0x19940fd8a110c56 0x1a743de863f129a 0x1e4c1b3876706b6) (w 0x47c2428c9f0aea 0x134c2668be50f5a 0x1e1c043805900ae 0x5c3b6805d0142))) (q (q (w 0x14a02ac00d002a 0x2843c3805515de 0x3400a897f00ba 0xd643de4053802e) (w 0x1dfc4ae8a030eb6 0x1e5c3d180490d0a 0x1dec4bf80a10f0e 0x5c00a800d00a6)) (q (w 0x1560c183b280a7 0x25344ab816f10aa 0x1e5c3d1804906d2 0x17431080a10f0e) (w 0x5c006801512fe 0x340298792801b 0x5623085e2801b 0xd2c02e82bd02c9))))) (q (q (q (q (w 0x2843c3800d0772 0x5e30e807c801b 0x2602006c00d0f71 0x18d4504813109a2) (w 0x3843d088168093 0x25e2029c00d083a 0x143bd80530282 0x14e3b8865f0ee6)) (q (w 0x9dc40b405784c6 0x1dcc002877b00b3 0x15e006805706aa 0x1554269881d094d) (w 0x1e5430a8c1480bb 0x3841e782e7057a 0x1074208841b15a2 0x1dec00681110ee2))) (q (q (w 0x1d9c3b687a5000a 0x3846a382ec810b 0x168453184f7102e 0x143bd83cb1396) (w 0x13dc02c4087801a 0x1dc4002877b14c6 0x18543d4800d010e 0x9da02cc0050ef6)) (q (w 0x110440b4087800a 0x1844029841d010e 0xeb402c80050ef6 0x184402b4053801a) (w 0x1dec22080050ef6 0x15e006841d000a 0x31b464a862b0bcd 0x3420e84110836)))) (q (q (q (w 0x28e46a6866880b3 0x13dc3ca80590ee2 0xf3c1e58817182a 0x1ea43b380050ef6) (w 0x104420d8ad100ae 0x21202cc00d083a 0x21609f80e112ae 0x14c0428615102d)) (q (w 0x3427b80050ef6 0x264c30a8058810b 0x1dec0298a5f01c2 0x162042c085000a) (w 0x1dc430c88171542 0x14c002877b010a 0x1dc40028277001a 0x15c3d44053810a))) (q (q (w 0x89c00f405380a6 0x184402e40578ef6 0x19d400b807f00ae 0xeb4208841b083a) (w 0x15e00680530f4a 0x1db43d08737102d 0x166006848d083a 0x1e545eb862f16dd)) (q (w 0x184402c405d801a 0x1fe02987a50cbe 0x21629a8b3d0ab9 0x2742043c5010cd1) (w 0x340554099899e 0x28e00683a28143 0x1042055c00d1215 0x341e740f3801a))))))))) (q (q (q (q (q (q (q (q (w 0x46e006841c81eb 0xf2a09bc00d0835 0x3441b4141801a 0x5e600688c282cb) (w 0xe4a0c1c00d1481 0x3461841ad801a 0x7ae0068be283b7 0x30a12dc00d04b5)) (q (w 0x3440b40c3801a 0x9be006883c84c7 0x2a1a13bc00d1361 0x34022428b801a) (w 0xabe00682ae808b 0x2652006c00d0385 0x25820e1c5230a26 0x11fc4b542b38c72))) (q (q (w 0x15602a816e85eb 0x5be1db820308f9 0x2d2a186c2a10e89 0x2b2419943198e76) (w 0xafc07780e715ba 0x183c2da89988667 0x2c401288d68717 0xa040c282c10586)) (q (w 0x76418682ed047e 0xe4e1018937142e 0xe4c42183631001 0x249c41189231a6a) (w 0x18cc16c860c8727 0x89408c8b548747 0x249a1d2cd2d0aea 0xed61c988af06b2)))) (q (q (q (w 0x210c4118a7510f9 0xe3c24c43b9876a 0xc3444b821d0797 0x210c457831d12ba) (w 0xe4c1dc89231046 0x30f44734393876a 0x208c10187dd1246 0xe4e1da88430726)) (q (w 0x289a1dac1eb0c19 0xd8449343b9960a 0x363a1e7c39310c2 0x22a456b4407899e) (w 0xb3c0834411853a 0xd9c0a941078636 0x1f4c10882f915ae 0x41c18d82cf1046))) (q (q (w 0x184c48780050fba 0x106e1c98861124e 0x106c53d81fb0821 0x184c167862f0636) (w 0x208c493839310c2 0x104648780050fba 0x225a20dc9391245 0xe4c430841b0692)) (q (w 0x1046208887d124e 0x184c16a848314a5 0xe4c43089270c96 0x9cc5d0441b8822) (w 0xabc17c831b04e7 0x208c49386130c1a 0x10761c988610216 0x218420e82cf04e5))))) (q (q (q (q (w 0x18ac49188230726 0x104420d89270c96 0x1f741dc892284e7 0x21841a483cf04e6) (w 0x2182139c9270726 0x1ca449383930692 0x9ce41182731252 0xe4c430835f124d)) (q (w 0x2182139c2731086 0x22bc493839306aa 0x2984491427384e6 0xe4e13988431046) (w 0x35f21dcc4bf07d1 0x3e425643cf887a 0x8de14082368823 0x71220dc3531001))) (q (q (w 0x15d44e58b6704d2 0x71631c82c506fe 0x1c6a20ec22b03f1 0x225a210c2a1000a) (w 0x16ac13983471282 0x9cc421839310c2 0x258a1c9c9231002 0x15418244258252)) (q (w 0xaf401b8a3905ce 0x280c07782e680ab 0xecc14b8bae884f 0xafc213443d8762) (w 0x12561ae8392884f 0x1ebc21344c39002 0x243c41188f9119a 0x130e261886104e6)))) (q (q (q (w 0x13661c9834b1001 0x130e2618505912e 0x319c68580ef0d81 0x27c6358d6c8a5b) (w 0x179e5418a3916ce 0x17dc12387350e15 0x141c27084df0a7e 0x199c33281ff0b52)) (q (w 0xe4c12e894d18d6 0x18fc15f8037091a 0x21845d0836b0986 0x23e44118801092a) (w 0x9cc26c8897119a 0x32c25b8918848f 0x1b5c398847b09ba 0x28b427b85070fba))) (q (q (w 0x19942d485a30cce 0x2534070802f03fe 0x23e446687af12ae 0xdc246839304ba) (w 0x9cc411863f0c2a 0x22ba139c5050986 0x9cc43082470836 0x640088114848f)) (q (w 0x45612389228023 0x13ec281812516c1 0x35f41c0412594c6 0x1582123c64f0c9a) (w 0x2442139c4550a06 0x1b42714381999a 0x25f45e680e90d7e 0xedc4aa818f07e2)))))) (q (q (q (q (q (w 0x140c0da8b6d171e 0x223a036c35109f6 0x31141ec418f8686 0x106e03383f88727) (w 0xc1c47e8c8516fd 0x45c0988875057a 0x23d423f8545153a 0x360447a447b806e)) (q (w 0x2cdc2f784b50ff2 0x111c2228037069a 0x12a408287f8892b 0x110c267855b09ee) (w 0x185425744c3888e 0x156c27b87f9020a 0x23d425a846f0886 0x111422380370986))) (q (q (w 0xb940ff83928987 0x11ec25a85f508f2 0x2424261811509a6 0x111c222848d092a) (w 0xf4445e83fd0f3e 0x177c47e4393806e 0x110c2fe857b0b42 0x291c43a43fd8892)) (q (w 0xff454e81170262 0xdc0fd82350466 0x2dfa1fec54509a2 0x1a2c45388fd0556) (w 0x24241fe894d111e 0x21d21a6c037069a 0x1a1c08b813110aa 0x26b45338367051e)))) (q (q (q (w 0x18c448489f50a8a 0x2cdc322818e87fb 0x23f41fe8227114e 0xba20c7c037069a) (w 0x17c42488c43046a 0x112459b855b11fa 0x10140c78115088e 0xf44030839311e2)) (q (w 0x106c3eb83f907e6 0xd3601b8443088a 0x176c2ad8b631335 0x183c4fa88fd1a62) (w 0xff622384490886 0xff4482850117b1 0x10140c78115069a 0x1841e8839311e2))) (q (q (w 0x106c3eb83f907e6 0x206c2228443006e 0xd3634f8114831f 0x4520e8c1d10229) (w 0x1a6408a43938d3a 0x101628c811487fb 0x45220dc4d30229 0x148408a44478aca)) (q (w 0x7360e681148893 0x45223dc51b0229 0x147c08a44918a3a 0x130e28b8114892b) (w 0x452269c5630229 0x150c08a44d98a8a 0x14162a4811489c7 0x452234c4690229))))) (q (q (q (q (w 0x133408a44d189a2 0x75e0eb8114899b 0x452286c50d0229 0x144408a450f8a1e) (w 0x145e2a081148a23 0x4520eac1d50229 0x15a408a45198ae6 0x14762b681148a37)) (q (w 0x45228fc56f0229 0x15542a741158ad6 0x15062aa85508a43 0x135a236c55508d9) (w 0x155429444d78aaa 0x13562aa84d48a53 0x7a2006c09d0019 0x18943a741e98c4a))) (q (q (w 0x151631185e08a87 0x1a920c4c6250311 0x61462345498c4a 0x636322818c8a9f) (w 0x152a13fc64504fd 0x18944eb454b8c4e 0x54631281508aa3 0x2dfa2aac4d9155d)) (q (w 0x229c1af883b054a 0x23840c7885906aa 0x31c28d456191fa 0x75c0b0451b8a3a) (w 0x11fc29e83ce8ac7 0x20ec2d08bf0879f 0xfcc3768bcf07a2 0x158448284450886)))) (q (q (q (w 0x23f40c788590c2e 0x20ca0c7c8e11036 0x1832221c7c7000a 0xc4a222c4f109e6) (w 0x53c08b80b71456 0x110a278c0630296 0x356a279c10306ba 0xd6410d4561803a)) (q (w 0x442dd88bb0082 0x183c20284af12da 0x19343278d7d0c0e 0x159420d86e08acb) (w 0x22ea2b2c60f080a 0x1fbc2dd82bf13fa 0x12bc070865117ee 0x35f430786070882))) (q (q (w 0x11061ad864d0c9e 0x6c00e801300ad 0x15ae2dd856995d6 0x1040098523095d) (w 0x15b6327864d0c0e 0x1dcc220835515d9 0x27d400d801d00ae 0x19343278d7d0ada)) (q (w 0x7a4426456f8c1e 0x55442f83130a62 0x7bc008815b099e 0xd642b2884f0436) (w 0x1804304844106b6 0x1b842b689f50ca2 0x15bc29184af05ee 0x19343278d7d0c0e))))))) (q (q (q (q (q (q (w 0x2e8443140118c1e 0x91c176884f06de 0x27d432882f70022 0x148c25780e103f6) (w 0x193c6be86070ade 0x3ca008c60f0c9a 0x20320aac21101fe 0x5540088811129a)) (q (w 0x15b42b78523095e 0x1944303860f03f6 0x46326864f1afa 0x35f4008866d0af5) (w 0x46327864d0c1e 0x20fa0adcc9b1719 0x56c44988ab1732 0x44328835f06aa))) (q (q (w 0x326c409415b93ea 0x207c1aa815b13ea 0x24420adc15b0022 0x224c0f7c81f1746) (w 0x444fa86511936 0x91c2c18812848f 0xd64220c15b0ca2 0x1ff455287c28acb)) (q (w 0x7e406f80f28adb 0xcac10e81690482 0xdfc6968117065a 0x135428f40df8aea) (w 0xe542c0804904d6 0x1824188831302c2 0x12618e86010c0e 0x1c40fc809d04b1)))) (q (q (q (w 0x147c26a81670456 0x4c4094826b0282 0x182418e8049025a 0x12406f87ec8093) (w 0x10d431b86070c12 0x1263f780e1086e 0x3406f81ad0fd9 0x18dc30386090092)) (q (w 0x15b43f780e10c3a 0x1934328866b06b6 0x444fa864b0c9e 0x16ec2bd83dd0882) (w 0x1fba006c5650c1e 0x194400682bf06b6 0x125c449400d8882 0x3417385f5057e))) (q (q (w 0x15ec1e880110ca2 0x2cba006c60f0b76 0x193c3268ad112ba 0x15ec2de8adb0ca2) (w 0x6c00e80130282 0x193c326860f001a 0x345a08440801b 0x1f4459400d82b6)) (q (w 0x1f41f088b28093 0x3600689f501bf 0x56e68481290c51 0x58600780190435) (w 0x194417282bf0fdd 0x2d041ad800d03f6 0x63c4ad424186aa 0xcb60c789de84d7))))) (q (q (q (q (w 0x28da1cac18f1441 0x63c46943e1831e 0x10de0c78ad4886b 0x2832220c18f0d69) (w 0x63c5624565831e 0x15be0c786ca8adb 0x1b3204bc18f012d 0x63c36a4573831e)) (q (w 0x177e0c78a4a8b07 0x1aca2f0c18f0ea9 0x63c4e745f9831e 0x10360c7840c8c47) (w 0x16c2283c18f0a0d 0x63c4bd45b1831e 0x18a60c78bb08c4f 0x2cea31ac18f1615))) (q (q (w 0x63c57d465d831e 0x19b60c78c008cd7 0x31d2343c18f1905 0x63c624468b831e) (w 0x1a760c78c888d33 0x2bfa34fc18f1799 0x63c68146a5831e 0xac60c782b08d63)) (q (w 0x4aa359c18f1511 0x63c545412b831e 0x1ae60c78cf28d6b 0x25c2360c18f1735) (w 0x63c62746c3831e 0x1b2e0c78d3a8d93 0x28ea366c18f1371 0x63c5a346d5831e)))) (q (q (q (w 0x1b860c78b9e8db7 0x186a374c18f176d 0x63c637461b831e 0x13a60c784e88e17) (w 0x2b3a386c18f1289 0x63c0ba4719831e 0x1c6e0c789c082eb 0xe0a130c18f04c1)) (q (w 0x63c3684383831e 0x1ca60c789f28da3 0x3082243c18f090d 0x63c0974737831e) (w 0x1cee0c78a00825f 0x7021d4c18f0751 0x63c24741c1831e 0x1d160c789a6891f))) (q (q (w 0x11f20b5c18f02d5 0x63c4d5447d831e 0xbbe0c782ee8e9f 0x5ba20cc18f0831) (w 0x63c45f416f831e 0x7160c781c48ea3 0x152210c18f0841 0x63c21e4055831e)) (q (w 0x109e0c78426887b 0x4922f3c18f0bcd 0x63c1f84125831e 0xfc64a68850831f) (w 0x30f4458475583f6 0x1dde452800d03f6 0x1dee2ba8b1f0c35 0x21b43bfc1291809)))))) (q (q (q (q (q (w 0x8e411f821d0ef6 0x1ddc3e788b11766 0x18043aa82151066 0x221c064800d03f6) (w 0x204c30e88a10ca2 0x15a445288b301e6 0x904326864f13ea 0xfc444340f3848e)) (q (w 0x21744a68892848f 0x194410c82471936 0x90400681fb0022 0x257441f424793ea) (w 0x326c42e8893103e 0x15a64ae881287e3 0xfc4443883310a2 0x91c0798211041e))) (q (q (w 0x444fa86510482 0x2c432e400d801a 0x10141c584228023 0x3ce006860f1b06) (w 0x2172120c5ab1555 0x257c0b1424792ae 0xea41db43f18e62 0x180638f85648753)) (q (w 0x16c23a1c2cf0e85 0x12e23aac42f0b12 0x12e6206870d0792 0xdc2b28c671182) (w 0x62c06686ae8eef 0x1b6c2c7853f0656 0x1a420c5c02f03fe 0x1dfa2c7c62d09b2)))) (q (q (q (w 0x5c52c46af8c66 0x1dfe000881e8ef7 0x1ff23c1c36d1855 0x8744f4478786ba) (w 0x1e3e24886728f17 0x29aa38cc7191a21 0x1e3a3c9c5ab0542 0xd4c3fe478f8b76)) (q (w 0x22ac1c083a88f2b 0x1e1c41f88c50f2a 0x24443fe8361122a 0x1e1e2d585dc8703) (w 0x253a3cac36900a9 0x9d40f086e9005e 0xecc4a68957143e 0x9d615f832b0762))) (q (q (w 0x33c55487450d65 0x1e9c46284411a16 0x17da195c38110ba 0x33c38387978da6) (w 0x1b5c59c863f18d6 0x231419580b11552 0x2d5c12383b70f4e 0xdb415f81d9081e)) (q (w 0x7fc10382ab0762 0x207c01b8911129a 0x1a2a123c38110ba 0x81c0ff82470362) (w 0x2d5c1d8894d06da 0x244440f82ab076e 0x224c42e87a7118a 0x13ec31342478702))))) (q (q (q (q (w 0xb6416d87668657 0xa5c1b883b08e0f 0x1e766168c7f0882 0x1e7e30884050ce5) (w 0x18ec21687510b61 0x199c5378669136e 0x2a0c64847a196ce 0x1eb601b8a468f47)) (q (w 0x1ebe10380e91321 0x52a24fc2d5093d 0x200a008c1490022 0x1ec63f887fd044e) (w 0xdbc3dac3490fdd 0xaa43f347b98762 0x1f9a3dcc7b90f7b 0xdbc3f7867902de))) (q (q (w 0xedc0db81b10762 0x1fc43dc87eb0f7a 0x6c453188068363 0x7ec0858d608f73) (w 0x194154823f0f86 0x1ec416787e717d6 0x2dc1d947bd8fe2 0x1ef43f6837513aa)) (q (w 0xdd42eb47bd8fe2 0x1db416b8a5c8f83 0xdbc4af89ff0fde 0x7ec10e87e90836) (w 0x31fc0b787c30d72 0x194154823f047a 0x1f043f687e717d6 0x1de43f987bd0fd6)))) (q (q (q (w 0x1ec43f880890116 0x1ee427b81b1100e 0x290a0d8c7b10c2a 0x14c42f682a98a62) (w 0x31a421583fa8bdb 0x172a35cc45d1966 0x17843b2842f0bca 0xf942ad87230e4a)) (q (w 0x190c32084b508b6 0x268c34182a90bde 0x22429884b319ba 0x1ec605c855a8113) (w 0x253c0ef81e704cd 0x1d7428583d50b66 0x188c2b285e50e8e 0xfec215870f0bf2))) (q (q (w 0x2241548ca3015e 0x156c2af81211a66 0x26fc181828308b6 0x1a0c320893b0246) (w 0x190c54784b319ba 0x22629886211346 0x186c03480030449 0x1aec382842b07f6)) (q (w 0x15bc04b854b0d92 0xa0c22d855b0112 0x17bc32186410606 0x1a0c4df81230242) (w 0x2a3c66e893b1346 0x2eb429884b30c42 0x24b41b088628007 0x17d417e84b68113)))))))) (q (q (q (q (q (q (w 0x19ac13682b0815f 0xa34634842f0862 0x8945d281df104a 0x11dc2598cdd06ea) (w 0x2d404b870515f2 0x2f4c1c2838718aa 0x2bc18384b70bde 0x47c31084bb0006)) (q (w 0x9b415a42258a62 0x172c11f85950b12 0x27ac35c802f0056 0x1da411280670d32) (w 0x15bc04b8bd30e22 0x17bc23c847715f2 0x12dc25d80b5060e 0x47c66e8c55015e))) (q (q (w 0xdd429884b30c42 0xae0018385070e 0x1ad4112c50b0ab9 0xaa4314873f04cf) (w 0xdd4298861b047e 0xac60018385070e 0xaa629882a919c9 0x2be42e584030561)) (q (w 0x17bc23c847717a6 0xbfc36784b70976 0x12cc66e802b0cbe 0x315415480970ed2) (w 0xe141c385310c42 0x1ad42af42b18006 0x14c462a82fd87de 0x7b42ca85ca8857)))) (q (q (q (w 0x12d42f785f317a6 0x337403086ab0856 0x315404b87690966 0x165413641ed8a62) (w 0x17bc0118bd30b96 0xad40f6854b00d6 0xc1c11d82390242 0x1aec38887690562)) (q (w 0xaa4314856f012e 0xac1c2838706ea 0x14c400180af18aa 0x2a0435540238c42) (w 0x7b611a82b5040a 0x151423c82ff149e 0xdd42988af90a96 0x15bc38886bb0c52))) (q (q (w 0x99a102c387070a 0x11dc5e985cb0806 0x1cfc29885ef08e2 0x8f211ac0970ed2) (w 0x48417f81ed05fa 0x81411a84b7096a 0xdd4314856f0e22 0x12cc66e8385070e)) (q (w 0x156a0f6c53118aa 0x2e411242058a16 0x1d942e58403040a 0xcc67083e50e4a) (w 0x896651873f0d56 0x100c3a480330d6d 0xf942e5858b19c2 0x2f4c11287230ec6))))) (q (q (q (q (w 0x12ec2f7847908ee 0xbfc11086cf096e 0xe140f685ed1946 0x3374015865f0006) (w 0x14c43108c550966 0x8962c485ca83db 0x1b242a5842f1a1d 0x1da41128bd30bde)) (q (w 0x7b41548023012e 0x33740018385070e 0x14c43108c550966 0x315435a8c5a8047) (w 0x1ad422741ed8a62 0x152c52d8c4118d2 0x12cc66e81ed15f2 0x812112c53118aa))) (q (q (w 0x10bc23b85f90e8e 0x179436784b70b12 0x118c17f85e30ab6 0x8c11285ed055a) (w 0xe141c383750a62 0x3374015865f0006 0x1572011c6210966 0xd0c408402b8f62)) (q (w 0xdd41bf82490046 0x2a442a540238006 0x81601584710926 0x1404665802b15f1) (w 0xc1c283870a62 0x47c5058626844b 0x156c2c486b508aa 0x1884555855d0056)))) (q (q (q (w 0xe141c383750a62 0xd043f542358006 0xdfc1ba884f10a2 0x87c44342498006) (w 0x87c19e8716843f 0xc1bf8375043f 0x11bc55185f684cf 0x13dc27d85030956)) (q (w 0x337433b8385046a 0xc0578c550966 0x1a62136c6210a62 0x156423c83fb0062) (w 0x53405a84b7060e 0x8d4033811f0296 0xe1c48a881f0fb2 0x31542598cdd0046))) (q (q (w 0x18842988003015e 0x1fd428087e2815f 0x29e41f5855a8553 0xe1c57c42b19996) (w 0x99c12442b5870a 0x2d415a84ba8493 0x1592133c531023e 0x17dc2c883e50e4a)) (q (w 0x4ce09987f0856b 0x172a17eca970955 0x13dc225828d0b0e 0x2644480814a851b) (w 0x135c14682fd01c2 0x1da45e985c504ce 0x11bc2f783e30e0a 0x12ec48a8097043a)))))) (q (q (q (w 0x1fd405a87ad096e 0x14c425987e3023e 0x8c0018385070e 0xbec15e862117a2) (w 0x302c3e140b58492 0x2bbc124428d8f9a 0x135c27b82fc87d7 0x8d410e846f07c6)) (q (w 0x99c3d684b70976 0x1cb400184b3023e 0xbec15e8bd10046 0x14c405a8cdb0b8a) (w 0xbf61f586210492 0x5cc0f644038faa 0x9b20b9c53108ba 0x12a41e881730c2a))) (q (w 0x100c11a84d709ee 0xdd425983eb05fa 0x1cb40018385070e 0xbec15e8bd10046) (w 0x2d4310853119b6 0x1738492 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,4686017983609290866743),(2,5704785945),(4,1148535015250239645),(5,14942159955973048942596),(6,2072827),(8,237703832053142423362898919430),(9,128657491853445),(10,508967235931734033),(11,8523800641),(13,128657491853459),(14,128657491853475),(15,89070240825456),(17,9334624524976672923703),(21,53332622934033),(22,81002014753200038947930128),(27,974901),(34,108312969625746),(36,12885942392),(40,5369307143),(41,729663412841750553),(42,2435262985793991778310),(43,9334782164709875376193),(44,73752334039135041998585980),(46,631424986902096203095028564022),(52,9740061028098951421956),(53,9740205143287027277828),(54,20771479608897131363897835415444717593),(56,9664798852),(57,10201727113),(59,7084410014100092207265),(61,435807185773673309542933856309),(62,8523808833),(63,9335011857087903858753),(65,130306759041187),(66,4686022498754461663263),(67,68726725288021),(68,86319985197108),(70,68727665000493),(73,774643327915204617),(74,609124534778335603160186552470),(75,1823983139865886726),(76,968391031967129733),(79,68727060734029),(80,11678236816),(81,140200551866512),(83,122106009318114567425245218),(84,68727060832333),(85,140200551833744),(87,35227625129033369765999340798305968183),(90,45943867176863511622639671),(93,104465886896151),(94,4169401032363879833612),(97,75566940483364826897465493),(105,837769594772398143),(106,64079931349030277797879849),(107,100066363891861),(109,117658147291287),(110,1153061708111552695),(111,16979583096),(117,6641336832673469333552),(121,633902378470275640024668455008),(122,116009349562500),(125,549474892626935839),(131,1098978926540300421),(134,53332488216599),(138,8191345279406278180960),(141,129203489095812),(146,314474552489315170598563192838),(147,95118292811834),(149,38386973738388089444147206),(151,2535563673063673692252786527436806),(153,9298023770805032714281),(154,7859128216003466666008),(155,120407396073604),(156,963857191877664914),(157,963870386419859607),(158,963870386419851410),(160,108312768168068),(161,1512804170622910521365),(162,9408965512751395758175),(168,2576029445582633020405649082851334),(169,855784545454334101),(170,7859236312840756437124),(171,65289853400915678338359429),(173,4989950664784240738847744404258936),(176,98967590576275),(177,534854781291855219797137703048),(178,8117526761969183522948),(181,37783101327076758844358702),(183,29016617986197853984595992),(185,64380908276701090896601143),(186,2535580997877363134599282192433158),(187,959382731590189211),(188,120409074065540),(189,1053962173263577112),(191,9999654948),(192,68727664812117),(193,7969952807730374017172),(196,571991241227755547),(197,11145198974757319800307329019610464809195076231174),(198,572022027821924383),(199,14610384314612012646466),(204,810683671215767597),(206,5071142201107727433211534411751570),(207,963871487609299096),(209,572019280787808280),(214,869295345343078544),(216,864776898885525521),(223,99516876472360),(224,20771662158007576691029376926524424196),(225,1139539363417989232),(226,38388006841625159854907437),(227,604179726793211598816805068946),(228,207993875831552096154192756740),(230,88521223381088),(231,631423777976452256893163159700),(232,106113677893728),(234,88520954880096),(235,106113677860960),(236,29140413947945),(237,129204227448978),(241,10773146265066383122436),(244,69825297080375),(245,108314177724548),(247,954832945628586043),(258,292183169190877664491254243374),(262,5172633493307874108342654270357656),(265,102266795630643),(271,12147228730),(274,314474553374898509822114201655),(275,69826572361793),(279,100067236438178),(282,172884214037717292800327616696924372393990),(283,2324505951910792298504),(288,572025879736844333),(289,138550612820026),(291,116560715481153),(292,4686017983609290809396),(301,7933059319582954913945),(304,2535578518672590958917716377993222),(305,73752592523240602864861316),(307,314472436869225424438912540697),(308,68725181620269),(309,21762362033678585266511876),(311,73752592536779443454517410),(312,4381530368342877992108847482962066),(313,563003284903239712),(314,302077319260012413655057637382),(315,579422437275589595830643007634),(319,572022027821924399),(323,12215214247),(324,105014904578210),(325,73752592536779443454361757),(326,83566776385560),(335,9224480056518225862803),(340,623967722560068754255553142839),(343,116010624786578),(344,36573585135081780534747209),(345,15905841277),(346,20273120534903090536797174876193964082),(348,123615100264523036400721926),(357,619044377583611965492944060579),(358,572010484828954679),(368,5071211541165355067697820354396340),(373,4353854987594685915155),(375,119688342123785504220643334),(378,1126034061691363506),(384,34088551759894),(388,247727119315140613),(390,508935897971236902),(394,128657491853468),(396,118478899781843057880989712),(405,20771337609745775542059099254297853958),(406,311979932621640291905047756806),(407,4501537039771236974642),(409,91300921781985941016854407817257768338208473791766534),(418,9002993000452778655907),(422,141304224292960),(424,62128917061649),(434,139098757480488),(445,571991241496305699),(446,12953493548),(448,14228562004),(449,3542058614219740479497),(452,163421384845601143832010866692),(453,1153061709319856348),(457,141304358510688),(458,163424709612943488351884935172),(462,139101107232832),(465,1126034061355573411),(466,21102833218212929555571108649533227012),(468,37783101205456477013540909),(474,75566940622992359539794052),(476,14967005383),(480,89070240825411),(483,531472589282271257),(484,222108463161378),(485,869297544769233062),(486,76473634848091743106588804),(487,9408938474112745513138),(491,1459208065542299652),(492,1459212463857246212),(496,311995044378870931555342336006),(498,21878079559),(499,21878194247),(500,1753287),(504,4949452702198146551691857894736008),(510,141304359002208),(511,65978281500734),(514,139103053717600),(515,64987621946024667106189460),(518,1824016129241743426),(519,35738087776304),(520,73752444949314404688797843),(523,9076640358562769715350),(524,15053106181177134825517),(525,119311307055200),(526,824256599753523363),(528,37783101124391132622823449),(529,75566940623005555088785586),(530,9408681751889541537939),(531,37782068106719706889920518),(537,80999801004296306214174724),(538,2535581007851886594640759165796358),(539,314456719431473752424658894852),(540,134154177249421),(542,237704134874942676425110585350),(544,1783450743219552262),(545,864785696656367660),(546,1108019663450030235),(547,141302211223648),(548,139103053258848),(550,109413689352324),(551,53332622811168),(552,121504357351508),(562,35737819275309),(563,2576168112700792003365691481227330),(564,114912723607648),(565,14027423888),(566,14026932321),(570,99517815881848),(573,121510330343520),(574,29016617963676006953000984),(578,391848905669009433),(579,119688268314308807794114605),(581,981902380739747986),(583,4612230990270546010167),(584,139103053652064),(586,121509793472608),(588,855786745887121574),(589,85770296467501),(591,9224480056517957427347),(592,171523084569998875114142967040228114767888),(595,73753109063630655013429452),(596,990910679573102740),(600,382835107532316680),(604,166077403320514067845426341063090956713988),(609,121510330736736),(612,121504424001589),(614,119311441764448),(616,119311441272928),(617,141302211256416),(618,119311374647393),(619,119311374155873),(620,140202699579488),(625,140202699612256),(626,62126769250321),(628,38388006891177951573327917),(629,427876053152079903),(630,9076653869361651818659),(632,609122116668419362445439696913),(633,7084364962158684577836),(642,140202699120736),(643,32040076413534074370097218),(644,1459208065542299669),(646,121510733455456),(647,139103053766752),(648,121510732996704),(651,122610245099616),(652,9445723876418527690848),(653,9445732885817342435424),(654,9445732885817342558304),(655,9445732885816805687392),(656,1004422578033639521),(660,9298154428528259072097),(662,119989023840511191429562374),(669,12913153249393756520478),(670,1148552061170368690),(671,549471593689333786),(672,1144036915529629793),(673,69826370822199),(675,102258138480660),(676,572019278774394921),(677,28412966863747366621921296),(678,140754603040958),(679,572022027553349663),(680,65289927304967415438729271),(681,1144036915530088606),(682,77076990962255236231798880),(688,8634058123377103962277),(689,65289115531148881464295520),(690,1783483732595408962),(691,837735504945717289),(692,864726316787081261),(693,9335119983066211680383),(694,163424709428498565612926271492),(695,1751925545827958790),(696,67103352950441142543147160),(697,1765436344710070278),(698,69822948237334),(702,631424986976067847313338933289),(705,1841997538375368710),(711,9445881521097653338208),(713,9445881513402413973669),(717,633902378359554652530070216858),(728,33853944816848729199362092),(732,475420963065122413234861973529),(736,16980025456),(741,1648379043718709294),(742,1648386740300103726),(745,139654017663150),(747,572025876582506558),(751,1837526928123854914),(752,1769972933713297474),(755,309519165111992942345123602438),(756,85764658634761),(757,129756667682949),(764,1806001730732261442),(768,1463728159052103746),(781,180759195041015678651917811721),(785,1751958535203815490),(787,262470491963644309505084358662),(788,14462819345579271913478),(794,14610393299268996825094),(804,572025876582506555),(814,29016581061176261829853190),(816,6678496064539347533868),(817,68726725288027),(821,21103786612795120378584834491535310854),(822,32039744327097051387052036),(828,16980074540),(829,102814874206252),(834,5704687621),(835,2150175605558333572413412574887942),(836,9482702919763586662558),(837,1338770269389075937576639440928772),(841,1153061708313116862),(842,68727060791341),(844,163424709428498568361369796612),(846,14610384323408709820482),(847,2535581002108972442637206718496774),(848,540494084201521177),(849,141300130111585),(850,15053020599040051159106),(851,163421384845592134983488684036),(852,9002984002601855787156),(853,14499438098204019703812),(854,12550840364),(855,824258248752439443),(856,119687235102965002542497798),(857,29015916919841163460083718),(858,19344510362924130062434310),(859,15089733908562725355524),(863,3252489),(864,15089873537195483340806),(865,1764733062343260568157081175195652),(866,3219725),(868,314473947251642101741538902022),(869,29016618026728600356716550),(870,210465826642909663278395498505),(871,544987237797502998),(872,2292174755704602402217194485432326),(873,224307486416930),(874,25993897577256564964868112),(875,207993875130454222513822023684),(876,3252501),(877,2271899778577406276412820123099173),(878,3350805),(879,508931499656159237),(880,29017724844893168734502918),(881,135255903879334),(882,4686022498755535527998),(883,9445881512850175213730),(884,14610114065644726198278),(886,563012081197359145),(891,3350817),(893,8117540287060575985784),(894,3252517),(895,6641336826624007897113),(897,3252519),(899,1144014922679615614),(900,837769594772832323),(901,2576128490155725788161253572739078),(902,262470491963644302907209203716),(906,138003005087931),(908,123315045723609250254045229),(909,2150158270166174178968100162125830),(910,3219781),(911,3252549),(914,3252551),(915,29140078239749),(916,1783494177620246573),(918,1134976933005123634),(919,1067472971340554304),(920,9003002018100078125204),(921,4501537023824492797987),(922,218260172464162),(923,1992455546986249306128),(924,508950742586228783),(925,3542067622519043817496),(927,3219805),(928,4353697344013394501654),(929,1126034061355573429),(930,37783101264012068329578549),(935,2292152471272369051474384377946118),(936,37782068106716408153743366),(937,508946892819054609),(938,33854018617337473126645804),(939,1139539363417989240),(940,89070240825416),(941,774708206148550700),(943,89070240825384),(944,38387896044061079367925786),(947,1144003375592931454),(950,89070912028804),(951,16979959920),(952,810737003167514676),(953,864780198695960640),(955,20272877093990133235998054566254919684),(957,572025878461554750),(959,66498742336049359281397844),(961,53330676506655),(963,563012083210649645),(965,135255902707751),(967,9445872513900344877152),(969,4612194978516494032937),(970,2435262984144724336646),(971,123314935137729196599951394),(972,89070240825464),(974,14610258191279639044102),(975,9445872513899808071776),(976,37783064348007572041015302),(977,14647097636781151330310),(978,729666712316706840),(980,1134996176338190460),(982,30240126844950),(983,247727119315181573),(986,139100368896058),(992,572025876582506551),(1066,34088551882774),(1069,12147179560),(1080,990909029164671124),(1083,108307264643080),(1093,1139516263136403492),(1096,8670793971243444109475),(1117,129756667871396),(1120,14647012061241271173124),(1123,1126035161068748978),(1125,8191345281055680061597),(1127,140203572158634),(1133,1130524467246309524),(1135,74356833860430607252635710),(1145,105010944286761),(1147,1148552059492458659),(1149,7047484989208865742996),(1151,9261364524272049627323),(1153,65974254845997),(1155,144290690780524746841345679812003532783622),(1170,75566866790984467414089906),(1179,62126769553453),(1180,508942495980642349),(1183,99516339322938),(1184,8389492795),(1185,508966136890007597),(1187,864796144299327633),(1188,3691421716),(1189,140204578537635),(1190,3959857188),(1191,14647012050793696116740),(1192,117659824758903),(1193,9224480056518225911955),(1194,53330676531225),(1195,3959857172),(1196,387348603703902224),(1198,32439150157865),(1199,9003002018649833939091),(1200,15905824890),(1201,1148520721666203798),(1202,21103887920845596092273190767329189894),(1207,1139545959749345461),(1210,101167352012950),(1211,139103993102500),(1218,139098757431340),(1219,47834460618772),(1220,9003002020299303198868),(1221,9371783728247932821545),(1222,866596112242180292797012377630),(1223,73751264213560903794311208),(1224,30240126828564),(1225,8389361723),(1226,128657491853424),(1227,1153061709319864540),(1228,9445881522748867313884),(1230,9076667381809868628118),(1231,563003285440167968),(1232,138551418126380),(1236,129756667748485),(1239,549474892626976794),(1241,50583239565331),(1242,571992890495311913),(1243,8389361715),(1245,572011034249224245),(1249,3136275284443231682585),(1250,40136872591377),(1251,531476438915391510),(1252,1139531116543770772),(1253,8523849836),(1254,25692736069540179337207812),(1256,972894631594500229),(1257,9003002020299303198916),(1258,69823350890544),(1260,1062971022390223012),(1261,9003002018649834406093),(1262,172883715516376600335676513985399561199622),(1264,46732801245209),(1265,64874877435911),(1266,68727060521005),(1267,508960089106333704),(1268,135255903486023),(1269,328785314464317460),(1270,531457195314110505),(1271,279807093417684152434171248646),(1272,117111747092643),(1274,16980598910),(1275,382835108740366361),(1276,328785314934104084),(1277,382851052867067929),(1279,990910679572750469),(1282,75319768064036),(1287,959366237305086064),(1288,140203504746662),(1289,508960090381426720),(1290,9076626847213796114495),(1291,35737148137504),(1292,563012079385419812),(1293,436899744678412305),(1294,50583374045204),(1295,3556974611),(1298,72241139578356694281363497),(1299,62126769414176),(1300,391847256133091353),(1301,91812442480648),(1303,563017030879158357),(1304,134153573269613),(1305,508960089106317320),(1306,4169401049958951755801),(1308,3691421732),(1311,9002984002600916377748),(1314,436889300727308305),(1316,74357719304142844427124758),(1318,29017208250474767954673670),(1320,238717171549937672),(1321,1148555360309231794),(1322,391843405828882440),(1323,14351864145614343290884),(1324,572025880072405054),(1328,563012079385419817),(1329,8523849820),(1330,1130524467044769940),(1332,563000534513328169),(1333,508966138030923824),(1334,531472590490353686),(1335,68725651447876),(1337,139098757922860),(1338,30240126902313),(1339,1139531116745236628),(1340,50583374045252),(1341,9002839869818506780819),(1342,3557105699),(1343,508967237542289425),(1345,5704687635),(1346,139654956302380),(1354,68725986992187),(1355,134706147934374),(1357,119988322805682997972639750),(1358,999917878962176150),(1359,1153061709118423230),(1360,14832083003),(1362,46732801359897),(1363,46733204037657),(1366,9408965512754416566462),(1369,855785096552530070),(1370,8670771450496058425507),(1371,32040186972370535933067268),(1372,14647012061240600240134),(1374,81917307691044),(1375,67078128689202),(1379,128657491853432),(1381,68725651447828),(1382,4169401049959085973529),(1385,328785314866995220),(1387,35738289020969),(1388,130299711848496),(1389,1053962173263740972),(1390,2150098839976533167854894152990724),(1392,508960088569258009),(1394,9297974263098257735804),(1395,1139510215889633321),(1396,292766415063457833),(1397,1053962173263904832),(1398,1053962173263806516),(1400,328789163828871193),(1401,436871705521192977),(1403,139104127500408),(1404,324298208920715280),(1406,73753109063630654812078228),(1408,572010484828979259),(1409,1053962173263822902),(1411,572010484829003835),(1412,1139541012483833908),(1416,1677885447),(1419,139101375668387),(1420,116558433640501),(1421,62126769381408),(1422,16980025464),(1424,53332421550100),(1425,4169292952571235082265),(1426,1135035763589218428),(1427,9076897082984795431090),(1428,9334867722652938068009),(1429,53330676416537),(1430,508960088569225241),(1431,128657491853352),(1432,572022031445876783),(1433,391847256401567769),(1434,572022030372134943),(1436,10846928736112460767240),(1438,572024230804463647),(1439,12549783596),(1441,139100301033524),(1442,139104127500400),(1444,202684525636100104),(1445,101553938307238249435103248),(1446,572022030372397118),(1447,26391030816776),(1449,118779396986073865080848388),(1451,35738087710761),(1452,35738087579673),(1455,46734747738132),(1458,328789163828887577),(1459,8389353557),(1460,68727463485525),(1461,508942495980642345),(1465,819754096349077556),(1466,1787970838340345860),(1468,1837510434241421316),(1470,508936997617082376),(1472,139100369027116),(1473,16980025388),(1474,1157564200911765600),(1475,292756517445337105),(1476,139100368863256),(1477,1837537924649664558),(1478,16980025408),(1479,2147688455),(1480,819722210310119483),(1481,328785315336847385),(1482,26391030841349),(1483,1771072098454263242773),(1484,571992890763747369),(1486,138551418126388),(1488,62126769553449),(1489,572019279445581865),(1491,141304157175905),(1492,139098421821464),(1497,864785694038827049),(1501,436879402505281544),(1502,247724370804678691),(1505,2292184661037272306932420326916102),(1506,8117522257818525302908),(1508,425883413369146834369548369936),(1509,7583834119),(1512,100063477383175),(1513,572024230268117079),(1514,6174711875),(1517,563017031214661709),(1518,563017031214604365),(1519,14499438109751106387972),(1525,35736879570961),(1527,12147064872),(1530,12953493616),(1532,1058448727910678691),(1533,12952436780),(1534,9335119983066211516460),(1535,119988322805685195720671236),(1542,46732935602201),(1543,69823350825001),(1544,4501537032622934777875),(1545,572025879401341013),(1547,69827377766485),(1549,110621361583210181670862894),(1550,139100771516440),(1553,61026049794084),(1554,571992890495377430),(1555,1067472970535247924),(1556,131403183644839),(1558,53330676473887),(1563,9003002018649834152084),(1565,4169292959168036372505),(1566,4169292948172920094745),(1567,77380661420849021732085950),(1569,508967237542551600),(1576,9003002018649968648388),(1578,64877494984711),(1580,9002984002601856040981),(1581,508960090515644448),(1582,104465886896278),(1583,837760250198573100),(1584,9408668240540568068240),(1585,5152341163862155053838420426391715),(1586,2292179709277115165411320730419206),(1587,14647012061240600199174),(1588,2576145827663652890332513010057222),(1589,8389533803),(1595,14647012061240264695814),(1596,604180029024783564175887999026),(1597,2150175607069896720337866078683142),(1598,1004420376862843026),(1599,53330676359185),(1600,46732801318917),(1603,4353724369459785146409),(1605,8389402715),(1611,292170473846228521325665894420),(1612,138546988621889),(1613,8523522113),(1614,14462814860124271362078),(1615,391847256133115929),(1616,8389484589),(1617,53332622319625),(1621,66498742336049359281397818),(1622,35666890761363059643064389),(1624,968391031162069145),(1625,508960090515800137),(1626,563009333223923732),(1627,819684822552518693),(1633,69827377897517),(1634,73752592523266994364391474),(1636,4362477613),(1637,544987237797503046),(1639,1076475217490837552),(1640,9002839869819446263845),(1645,572025880072536158),(1646,963840147165290563),(1647,9445872506202085826686),(1651,73752334255331460054949938),(1652,7859123712404174839860),(1653,76473192162267170082291764),(1654,824257699868868660),(1655,9076667381809868628134),(1656,100617327509624),(1658,508967238280421393),(1659,13540207406371123019780),(1660,14027366544),(1661,563003285439946777),(1662,7969822186296669536388),(1663,508960089106333764),(1668,74356059205296692592320662),(1669,119988322805682997972582406),(1674,73752592523266994365440157),(1675,572024230804963375),(1676,1648386740300128302),(1677,990909028023566469),(1681,163424407381511107640194809860),(1682,38387748713332559537995867),(1684,414377900465627161),(1686,69822948237350),(1688,4169459609948582846505),(1691,98960409002033),(1694,531472589483319315),(1698,2398315445104255746056),(1699,129756667871269),(1701,4353679326865300561939),(1705,436884901003075609),(1711,29140078370836),(1713,9002835366218879410324),(1717,14832099453),(1724,62126769496111),(1726,128657491927237),(1729,1153061709319676109),(1733,4686004472810408919062),(1734,609131788111892360949530804372),(1735,65289927187904619238072468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c415482b10449 0x99a0f6c0b50046 0x5cc0f687d9015e 0xc29880b519b6) (w 0xd0444940af8c42 0x140405ac8ab0ffa 0xc1bf8375046a 0xaf45e880230e5a)) (q (w 0x18842988cdb05f6 0x80c40f41738492 0x89405a41ed9472 0xc1bf837502e6) (w 0x5ce33b82b4816b 0x2f4c39186410bc1 0x2f4a0b9c17307ca 0x20a2112c641065e))) (q (q (w 0x189c11ac92d0ea6 0x1cb427f84f902e6 0x11c411285311996 0x245436782ff040a) (w 0xe141c38531016a 0x18845e880230006 0x2d612482fb057a 0x5ce01586b50ab9)) (q (w 0x2f4c2a58c5b0b95 0x142c364840b08ee 0x1ad439f8769089e 0xe140b98629012e) (w 0x8162988375070e 0xfec1e88a97095d 0x11bc2f78bd30b8a 0x8d410e82ff096e)))) (q (q (q (w 0x328c1f488ed08be 0x123439684b3040a 0x4fc0b984f70046 0x92417d82bd17a2) (w 0xdd41c383850c42 0x2bc08285310006 0x8160118807016a 0x1b7407880cf05d5)) (q (w 0x272c01785890bbe 0x12da112c2e505ce 0x8fa11ac4790242 0x13ec1124267804a) (w 0xbec5e881730a06 0xc1ba8387070a 0x2d4246820519b6 0x8c39680af027e))) (q (q (w 0x18842988249057a 0x1fbc19f87f08007 0x1fcc0a887c1015f 0x25243f482bd0ef2) (w 0x200c4038a611472 0xdd421e8c2482e7 0x19cc1a687f10362 0x80c55e41b18ef2)) (q (w 0x16ec18a87e914ee 0x10140d885b50b7a 0x18543fb8173001a 0x5ce09f80030836) (w 0xd0c3f4895d0fdd 0x68c3f881b186b2 0x2ba0d1c8030ffa 0x1d443f48c99084e))))) (q (q (q (q (w 0x1ff43bc87f3057a 0x5cc09f81a3100e 0x1fcc3e040af8fce 0x200c2d58bfa82e7) (w 0x2bc4e581730fe2 0x1fac1aa8173900e 0x10144af41a3815e 0x2ca40b942058836)) (q (w 0x68c3f880af0fd6 0x15d43da40af8fce 0x5ce05787c3023e 0x1f0c08f8575043d) (w 0x201c3f987c1015e 0x2c4135417382e6 0x5240198c9707da 0x3b453689910296))) (q (q (w 0x47c310847113f6 0x10b41ec4149857a 0x201c1fd86390cca 0x5340d880b90fee) (w 0x1c8434587e700c6 0x1eb43f981df0572 0x4407481490fe2 0x309442a8387070a)) (q (w 0x1f0c0018779023e 0x5260b987eb015e 0x18c0a680b7047d 0x1f0c3d687f30d32) (w 0x3a40a487e70fd6 0xe1c1c2801101c6 0x5cc3f58c2510aa 0x1de405787c3023e)))) (q (q (q (w 0x48c36540118006 0xd2c40140af90aa 0x22620a4c845016f 0x23443d981490f2a) (w 0xa8c14a844082e7 0x6c6235851e8347 0x2652112c1d91049 0x1da135c4910a1e)) (q (w 0x1de05580a3051e 0x1472136c4491005 0x163c346851b00ee 0x5ca03bc62d09a2) (w 0x2be00287b3015e 0x21140b4825f0651 0x384401836302fa 0x2fc15f8957129a))) (q (q (w 0x21fc1cf80ab1132 0xec40d4851f015e 0x246c54f83670766 0x143ef83ad00ee) (w 0x265a03bc26d125e 0x9b403b84e3168a 0x68c3584077925e 0x25343c18201129e)) (q (w 0x2a0c1a788990157 0x200c057ca731902 0x23443d98c9b00ee 0x23443d980ae80ef) (w 0x1dc64d8b851006 0x109c4124077801a 0x1dc49688d10f66 0x2bc0a48898815f)))))) (q (q (q (q (q (w 0x2fe28087a0815f 0x2bc0a4c7a30e51 0x23443d98077125a 0x2be24180f480ef) (w 0x5ba0b9ca7502e5 0x97e41282019992 0x35f40f5820f1121 0x257c2548989003e)) (q (w 0x106c23d810513fe 0x97c42288030c2a 0x4fc412817310fe 0x1ba20b9c0771222) (w 0x357c55c8147046e 0x332410183b715ae 0x5cc3ef88d10f66 0x200c33d8237904a))) (q (q (w 0x2344324892e84bf 0x120c16d81ce84db 0x3142147c61501fa 0xb640cf84cd079e) (w 0x8dc422419f8c2a 0xa3c0cf801f0bd6 0x1e5443f863304da 0x1ecc2d0825f1132)) (q (w 0x2444401847b11a2 0x5cc171832500ee 0x22620b9c941075a 0x1b5a0b9c17304be) (w 0x23443d98d5304ce 0xbb4664817300ee 0x80c17282c30582 0x2de05b889880ef)))) (q (q (q (w 0x67e03b8845129a 0x1dc42282bf016d 0x200c0c58126846f 0x1994333842f09f6) (w 0x1dc42288d10f66 0x8dc173819f02e6 0x49c31f80b6824f 0x1de4128077108a)) (q (w 0x211403b876f1259 0x1dc1a7892c816f 0x15203bc8991006 0xafc112412786ea) (w 0x4f203bc0b700ee 0x57c4af8731063a 0x26c062861502ce 0x7aa05bc4a919f2))) (q (q (w 0x139c29040438086 0x75c20d8166818b 0x4562a9811482e7 0x1b820cfc4d10aa9) (w 0x5c095868104fe 0x4ae15f836f0c8a 0x8de42e8c9b10d1 0x363212fc5e11939)) (q (w 0x363a133c31b059e 0x9b618d82cf09a2 0xa3e11c821d0d5d 0x8444258767053a) (w 0x185c08381fb042a 0x7e419b8c62852b 0xbe4319822b02a6 0x1d9c16786170636))))) (q (q (q (q (w 0x185c083829514f6 0xa56415831b075a 0x1d6a154cb83100d 0xac608382150422) (w 0x2acc1b38ba11089 0xc6c16782b10252 0x16ec2da801a8563 0x6c26a8490856b)) (q (w 0xad615a89990b26 0x122415a84d507f9 0x99c3a1849f0906 0x41c108805d0252) (w 0xb3c18d82f905f6 0x192c317861306be 0x332420787ee80bb 0x99e1b083491706))) (q (q (w 0x158a15ac44509e9 0x101424542fd8836 0x7d450884bf018a 0xa240fb801914a6) (w 0x173c467868d034e 0x193420f862b0a9a 0x144c4e940198ce2 0x310c0a2855a818b)) (q (w 0x16d45fe414588ba 0xbfe307860c834f 0xb3c17c84f30fd1 0x20b2194c4430636) (w 0xac4194432f8c2e 0x20cc221880b065e 0x192441842b1905a 0x21244258833106a)))) (q (q (q (w 0xcbe10886608653 0x20c219bcb811059 0x243f443858d5a 0xac441f882d1096) (w 0x20b41a387e88563 0xcdc15886750652 0xa1413d83b08563 0xcde2668c508653)) (q (w 0xe0c6988d1914d5 0x51c35f876b00d6 0x255c2208583040e 0x2e840c28b57129a) (w 0x202c5d98b1b0162 0xf3e3c088330562 0x210430a847b0e61 0x3845418d3d107e))) (q (q (w 0x1e046338d0b0fd2 0x6ea1f2c037106a 0x34c41f783e50de6 0xa0411c82850bc6) (w 0xbec3c083cf065a 0x2e8458d80b1030a 0xac440588331766 0xc621f2c8390f8e)) (q (w 0x287c59680670d56 0x8e45ca81ff07ca 0xf3c1968281050a 0x2ecc17d88350f02) (w 0x2c6c0588ba1030a 0xc6640582b11066 0x29ac2c48677014d 0x1ac00380cf1a62))))))) (q (q (q (q (q (q (w 0x51c0dd88c101e2 0x1b6463386ef004a 0x18d42b780970d7e 0x2c418c8227181e) (w 0x6145d988350f02 0xdc4058ba11636 0x1612003c8330562 0x12ac2e283e90c06)) (q (w 0x11ec20d85e30e62 0x87439b81b70172 0x20fc07086150fd2 0xbec1618a8305ce) (w 0xa045a78b1b030a 0x2e845d98007047a 0x1f1c41982b11016 0xbec41a87811a46))) (q (q (w 0x2e8411e8281169e 0x2ecc003823f040e 0x25e158880b1066 0x183c1fe84491331) (w 0xc665f5868a814f 0x2d3c1408207012e 0x614003823d047e 0x20d43c08b1b1742)) (q (w 0xac4419880b1766 0x351c4a64007908a 0x1994158c5a1012f 0xf966be83cf8c7e) (w 0xf94424869b1b05 0x20fc20a8413000e 0x20c41a087e887cb 0xf9600383e507d7)))) (q (q (q (w 0xf7c25181eb039d 0x38430a83cf18f2 0x18bc424863f05ce 0xed21f7c481057e) (w 0x18442898cc507be 0x2b6c240865507de 0x15321dac2bf0c5e 0xfbe00383970d36)) (q (w 0x11bc06e87450725 0xf3c1ef81eb118e 0xed432983ef1092 0x21143178007106a) (w 0xf94003883f07d6 0xf9627b8d1a876b 0x317408b89eb1071 0x299407e810f0eb6))) (q (q (w 0x196c32c8adb0a4a 0x1f1c40587e91062 0x149453280e1020a 0x196c32c8adb0fd2) (w 0x287c56e43ef9062 0x138420d853f0f8e 0x7fc2d4877709f6 0x250463c8c6b040e)) (q (w 0xafc598894d1326 0x1e04424880b07de 0x181c2fd8037106a 0x1fa21f7c00d0c6e) (w 0xb6c306440386b6 0x105620180068827 0x5cc41c80670f8d 0x7ec02080390476))))) (q (q (q (q (w 0xf7c6c582b31176 0x8ac08b880b0eb6 0xdc1878311043a 0x1834241846f000e) (w 0x107e30a82f51082 0x22ec0fd80930475 0x8ac159875b07be 0x1b4a049c483043a)) (q (w 0x25344ab81e50572 0x161c19d88311376 0x292405285d30b3a 0xc5c08b80db0272) (w 0xc7440587c70126 0x11bc2418841083e 0x20d43c0860d05ea 0x18544258007108e))) (q (q (w 0x264a049c84b07de 0x1d6c41883df19ce 0x182c16d82d905ae 0x36e30a88490576) (w 0x20fc06d86330125 0x24e1da84151092 0xfea06dca9b1299 0x211209cc42d0852)) (q (w 0x25944ab40938126 0x20d43c081e5929a 0xe3c41882bf006e 0x24c425800706ce) (w 0xd4c3f44093876a 0x24c416838f800e 0x25340ff81c08127 0x20c4405863f0cca)))) (q (q (q (w 0x1fa41ad83411092 0x1c04988350f02 0xe3c41680930d0a 0x24e685880a800f) (w 0x14ea0e0c00d05fd 0xe3e33e867f070e 0x20c21dac9491059 0x20bc41a8b3f091e)) (q (w 0xb8c4198847000e 0x10561648d4a87df 0x8ee012802f0475 0x107e31d863d0ac9) (w 0xfbe1718bfb07dd 0x20d43c085e71089 0xfbc4168007105e 0x18041eb43ef9016))) (q (q (w 0x5460a8894c87af 0x20b415e88350f02 0xed2214c007105e 0x1c41780e10216) (w 0x10c630a87310857 0x20b221ecba11015 0x20c4419879504ce 0xbfc4cc81650d36)) (q (w 0x20d43c0862b0aee 0x343088007105e 0x94c467444587be 0x99c41687951062) (w 0x35f44cc869b1066 0x120c240875b034e 0x1c41788350f02 0x10ac22283df0c22)))))) (q (q (q (q (q (w 0x20cc1ba843c84a7 0x29dc0d38673069a 0x94c42580230836 0x2104003882f0856) (w 0x184442388450862 0x28e44164023801a 0x22ec129c1fb065e 0x272425781a70906)) (q (w 0x20bc30880230856 0x94c4174023800e 0x9ec0b541a7800e 0x15ec2d08a6b0bb6) (w 0x106c241845d034e 0x10ac41a84a9095e 0x18540118849108a 0xc84247838482d7))) (q (q (w 0x1c41788351066 0x2dc28c41a7908e 0x2de0d383bd03ae 0x1c404d81d504e1) (w 0x2de00380b707e2 0x212c46781f51421 0x12743ad80b70006 0x20bc1f488410906)) (q (w 0x1854423842b000e 0xa1c50840b787be 0x106c001884b119e 0x20bc2bb80b70956) (w 0x10c41f48841000e 0x211c01188490856 0x3c205bc16b0c2a 0x25243a2802708f2)))) (q (q (q (w 0x20cc5fd86d91472 0x20c431f848f0d3a 0xfec31581cf02ca 0x106c001845d1096) (w 0x2dc6be84811312 0x18540b583d107be 0x210409f848d106a 0x20bc635842b0862)) (q (w 0x21244228847000e 0x17fc61b40238046 0xf8c67f8844816f 0x8c26b862d041a) (w 0x3c632a83d1000e 0xd9c41983930d21 0x1c4178a29090a 0x73c15d81651062))) (q (q (w 0x138c30a80230f8e 0x133442086550902 0x3c431586151312 0x3c61ef86151312) (w 0x1d6c16982e71059 0x18ac30682bb01b2 0x185432a80f101c2 0x20ba06cc48107be)) (q (w 0xe52078c0071452 0x27141fb81e700be 0x132c0b483e30ec2 0x45c141852b09ea) (w 0xc14696867f0d02 0x19144238621106a 0x20bc1bf80f11082 0x18240bc8831000e))))) (q (q (q (q (w 0x1174412405f8576 0xf8c1fb83f300ce 0x210426284cb099a 0x7a407881170a56) (w 0x1f1c162837f0aea 0x5a6003882f0046 0x5a441887150c19 0x364425805f0c2a)) (q (w 0x1f1c1e883df0902 0x18c4420405f8046 0x20bc162837f01e2 0x3c601187c7000e) (w 0x3c40b4c6791061 0x3c602f80d91096 0xfec2a784611791 0x18840338549029a))) (q (q (w 0x202c4238007105e 0x47c4e585a30b52 0x20bc26d86311082 0x212402f83d1000e) (w 0x35f406c884b01e2 0x17e42280230f8e 0xed206cc5c30af5 0x20ca078c0e10222)) (q (w 0x19e442483410f82 0x1c41788350fd2 0x2c6c55c86e8829b 0x1a441c9880b1066) (w 0x327c3d683670502 0x20bc08f88350f02 0x310a0b5c845000e 0x1714405884507c2)))) (q (q (q (w 0x14ac0c98a4902d6 0x327c3d684b7043a 0x47c42586210f02 0x211c003882f1082) (w 0x5ae4258657064e 0x69e2378603167e 0x43c07e88f70eb5 0x8c3e381a7095e)) (q (w 0x534425805f0c2a 0x73e16e860c834f 0x12bc08780fd0eb6 0x18540d3847f0c5a) (w 0x534425865700be 0x5361fe8d8281fb 0x15ea07ec0fd0fd1 0x12bc24182af12c2))) (q (q (w 0x212431f87e90222 0x3f4418805f0c2a 0x1fa423f8d14834f 0x20cc1b48a291082) (w 0x8c3e381a706aa 0x20c4162805f0c2a 0x69e003882f01fa 0x1fa41ad87951065)) (q (w 0x1c41788350f02 0x7541e7884883ab 0x20c402f81a7105a 0x2b642bd405f81fa) (w 0x16120d3c45d01fb 0x103c41741d58b3a 0xaac40541e7800e 0x20fa0f3c1e7108a)))))))) (q (q (q (q (q (q (q (w 0xf7c3ad41f587de 0x5a60f38168841b 0x2e2a129c10b0951 0x16a434342678b06) (w 0x163431e8845086a 0x13dc61686690cce 0x5a442488350f02 0x202a138c007105e)) (q (w 0x9cc0c78b3f1572 0x8c2c387c7036a 0x1e0441c827100be 0x20fc0f38831106a) (w 0x9c60b4884907de 0x20e4011847b0fd1 0x5a442481f504e2 0x1c078882e84e7))) (q (q (w 0xeb41398443107e 0x2cfc3e0816a81e3 0x1f1c41a846f0c06 0x1c41781691092) (w 0x9cc0f388311072 0x1f0429e884a84f7 0x17c0b48849106a 0x594003882f1072)) (q (w 0x185413d84af07be 0x20c4078827108f6 0x9cc221883f03ce 0x13342554169875a) (w 0x3c40b481e788fe 0x20fc30a827108f6 0x1fa41d682730886 0x252421483ea81e3)))) (q (q (q (w 0x20bc17180f11066 0x100c4194169800e 0x24c34e427181e2 0xaf417288350f02) (w 0x2124003882f18d6 0xf7c0b2409384e2 0x18540b582f510e2 0x8c3e3884b0c56)) (q (w 0x18fc41885ef0c6e 0x38c07081690126 0x21244a480230f8e 0x1c417883904e2) (w 0x327c26c88408127 0x15342e783670d1a 0x24c1c9805f0ca6 0x1c41780230f8e))) (q (q (w 0x18ac41c80f11066 0x832011c1691096 0x183445d88f705be 0x18dc2d0861513b2) (w 0x264c33386691062 0xb940fd802309ee 0x2124003882f057a 0x5a4425862b04e2)) (q (w 0x6842904007908a 0x11fc09e402389de 0xdf4419405f8906 0x7d4003882d01e2) (w 0x1c1388848800f 0x24e23f84d6800f 0x12a2078c4610bc9 0x30f2049c4af0126))))) (q (q (q (q (w 0x15a4443416583f6 0xd6c1b08851069e 0x217a0b5c00702d3 0x21e20d0c84d0492) (w 0x7e205ac90d016a 0x46c1f4822b03aa 0xabc2bd8d7d07be 0x180c23f84830902)) (q (w 0x5ac3f841d5859e 0xb920fac39d02d7 0x19945ff85f10412 0x13e42494209890e) (w 0x6bc0db8572841b 0x9c665888208493 0x9ce4a781230881 0x9ee1e1860107b1))) (q (q (w 0xc9e19f83591139 0x1faa197c359000d 0xcfc003438599d2 0xe5600287c8867f) (w 0xae68b802b0ae5 0x28e32b80a30d2d 0xa4058899f04f5 0x1c8c1f389c507f2)) (q (w 0xa622e85e10c4e 0x198a1cec50317b5 0x31921dac4fb1a4a 0xa941dec3b714d6) (w 0xdcc43184650b56 0x21443c288570332 0xea44314199827e 0x1f24002880d053a)))) (q (q (q (w 0x66642888530332 0x298c4aa84f703cd 0x1c6434343d986de 0xf8665084190c7a) (w 0x1a1f5c5090925 0xd8c003420f841e 0x14d4522858287df 0x10b401883d687e3)) (q (w 0x19a45378acb0c76 0x1f0a1ebcb670cce 0x1dc43143f395c2 0x30743e643f387e6) (w 0x2e84214c36f0807 0x10ae3e287e50fbe 0x6bc607832b14c5 0xedc2d485a3036e))) (q (q (w 0x1dd43e887e31396 0x1f7c21587c50556 0x1374283432b8cea 0x10c62da856a8857) (w 0x1f7c5d48429126d 0x98615182608853 0x10a43f18cc30fbd 0xdde1bb85d68547)) (q (w 0x5e00b86e10d01 0x5c1b7834b0f99 0x1dd43e883770f86 0x1f8c15180070c72) (w 0x1b041db40178852 0xddc31c81250832 0xa8e1958016824b 0x1a195c35d000d)))))) (q (q (q (q (q (w 0x185c2bd8215842a 0x5ea1bbc5a10b56 0x62a20cc50f0922 0x1844062418b8a06) (w 0x147c6678692818b 0x289c49b81a906ce 0x16f40034429854a 0x5ec2718429087b)) (q (w 0x106433985a10b76 0xa8c4fa87e50fbe 0xe2c3f244198f9e 0x106620c87cf0546) (w 0x106620c84490f85 0x1f12153c2a701e1 0xd64221c00712ba 0xd6620c83430f9a))) (q (q (w 0xd6220cc4690a31 0x1f3a1acc7c90c1e 0xff41a687e5002e 0x111616285f6802f) (w 0x5e00b8b8906b1 0x110a196c2810659 0x2e243e487c306c6 0x1ac414d844086b3)) (q (w 0x100a1b1c3510f06 0x2bc209435986b2 0x104e15187ce8807 0x8ee11d84150dad) (w 0x157a079c3fd01e5 0xd140034415931a 0x110e1c0885c868b 0x1422225c6410dc9)))) (q (q (q (w 0x2c841068cb30e3a 0x100430e80850056 0xae239852f0c86 0x13aa042c1410959) (w 0x1dc45841938326 0x2ffc20f420d90c6 0x99433244018b5e 0x9960338b93047a)) (q (w 0x24440028bf51161 0x18e0318b48883f 0x22644128ae910fd 0x1072227c8b1000e) (w 0x17414f801f05ee 0x18ac3098b45020e 0x318404e8259059e 0xe2c22782cf0636))) (q (q (w 0xd241fe800d0ce2 0x9aa04ec35506be 0xd7c04e89990032 0x24ba00cc61307fa) (w 0xd5445880191936 0x6620f87df1222 0x200a04eccc9076d 0x200a044c65f0112)) (q (w 0x9ae4968a95127e 0x23a217bc35d1005 0x188411a83e707f2 0x7ec38d8d6310fe) (w 0x40c05880b9047e 0x97c37788030376 0x2d9c39281850c46 0x1ca41348a171942))))) (q (q (q (q (w 0xbdc0038cc915ae 0x2fd44588c990c2e 0x1f7c41288d10f66 0x107c2e0826b125a) (w 0x8d649580b99222 0x1a12fc34b000d 0x85c003426986ae 0x9ae2df8006842f)) (q (w 0x95212cc25d04b1 0x97412b425584ba 0xade12e82b684af 0x1a10dc25d0435) (w 0x16dc003424d849a 0xd2e12e85c285ef 0x1a127c24f000d 0x92c003425184a2))) (q (q (w 0x1ee03d80068497 0x1a1abc25d1765 0x27c400341db83b6 0x20e041800686bb) (w 0x1a1afcb17000d 0x974614427784ee 0x107e55a8006883b 0x1a227c25d0b71)) (q (w 0x97414444558e5e 0x58612e81608513 0x1a22dc25d0ac1 0x97406c445f8bd6) (w 0xc9e193800681b3 0x1a0b5c25d02d5 0x123411a4007984e 0x118602987a484bb)))) (q (q (q (w 0x1d02231c01b0026 0x167a234c2c5021a 0x742314471849e 0x17dc2cb853e88c7) (w 0x238a23bc2bf006e 0x245223cc7d5000a 0xf82242c7e3000a 0xaf443f43e18d82)) (q (w 0x122605784ae890f 0x255c101833f113d 0x62c4a6448b85da 0xafc4a0863f1326) (w 0x2ffc200869c8317 0xd12104c2091942 0x8ec4a44345841e 0x128e4ae87e68803))) (q (q (w 0xcba214c4e30851 0x2ce2256c7ef0946 0x2e843ca8b570706 0x1c143a78b1b0556) (w 0x3bc0ff800b1006 0x1f9c4ab894d1506 0x1de425687f1000a 0x2b9a005c7ef0fe6)) (q (w 0x3dc3b6815306ce 0x184c5c6805d020e 0x143e18c9b1012 0x1f9c00587eb171a) (w 0x1fb449c880282a7 0x197c15487ef02a6 0x2e00587eb171a 0x2c53a83490fd5))))))) (q (q (q (q (q (q (w 0x54e00586790fce 0x12b64ac8acd0d69 0x18c440480110ffd 0x2a008c8050c56) (w 0x6dc39b44bb8692 0xb0414084bf835e 0xec41db830d02de 0x1f9c155867903b2)) (q (w 0x200c00284bb0fd6 0x1fc20a9c1530016 0x2e00581530686 0x27c635852d0ac9) (w 0x28ba0a9ca8316ce 0x54a25dc63b0b46 0x201c40187f30ef2 0x87a262c7e70016))) (q (q (w 0x279426287eb1932 0x135600588071006 0x1fbc262833d0fd5 0x2c403880313ca) (w 0x22c2e68cf489d7 0x61437a87690376 0xedc04385f9081a 0x2d9c04f8c6b0762)) (q (w 0x1fc2277c5ab054a 0x1fcc26a84ef09d6 0x1356401800b100e 0x279426a8005043d) (w 0x1fac00588071006 0x1ab43f544d5898a 0x13145fd44eb898a 0xdb42c144f389aa)))) (q (q (q (w 0x1f9c0568ba116ae 0x177c18d82cf18c2 0x2f745b38c6b0fda 0x1fcc3bc863f091e) (w 0x1fac00588071006 0x143e18805098a 0x1fba262c4f30fe2 0x135440484c509d6)) (q (w 0x326427987f0898b 0xea2005c00b098a 0x201c40184c5853a 0x135600587f30692) (w 0x8ac11c80c319a1 0xb3c325830f043a 0x201c40483670c66 0x13145cc8ad70fda))) (q (q (w 0x1ff430c87f31272 0x13543f7829d0016 0x44c02981348187 0x200a029c10b01fe) (w 0x30e3f387f10186 0x3fe6458c7f0c4d 0x8ac17c84a504dd 0xc3c10a88bb03aa)) (q (w 0xb3c4018ba106ce 0x16843f684f70c66 0x18fc4a0848f0cce 0x30c15486ad0fde) (w 0x1fc440287f30fce 0x30e00587fd0c32 0x1ba438185e91671 0x2d5c3f6831b0f86))))) (q (q (q (q (w 0xaac3bc8b1b081e 0x4d630e8b308227 0x1fc406181130fdd 0x9be3f388030d5a) (w 0x1f9a089c1130fcd 0xaa600587f3098a 0x201a008c0110fd9 0x44c3f782a90692)) (q (w 0x30c3f8880304de 0x19141b782748187 0x120418a41138256 0x8ac16c8a53083e) (w 0x1e5440487ed1296 0x18543f987791746 0x2c3fe895d06ba 0x4ae401894d03f6))) (q (q (w 0x9416181470dad 0x357c0ec8a17004b 0x1de40fd823f041e 0x30c3f5800b0fe6) (w 0x1f9c40182ab03ba 0x9411f41478fe2 0x80c6af81d9142e 0x1fdc0338400804b)) (q (w 0x874115823d0fda 0x51c012824d03f2 0x1fbc16e88030556 0x1de40ee87e70256) (w 0x1fac01b800b0fe6 0x27ba095c7f10186 0x2e8458d814794d6 0x117c2d088030556)))) (q (q (q (w 0x1de436b80c90eda 0x7fc00587fd0fe6 0x19459c41dd840e 0x6ec380826f8116) (w 0x1bcc34e81850d56 0x319c1db85f10586 0x2e84635894905ce 0x1fac3f98779100e)) (q (w 0x1fbc33c87f10186 0x7fc09581dd12ae 0x200c15587f7040e 0x7763f880c30fd6) (w 0x15b43f68633082d 0x27ac5c387ef022e 0x9d610e87f312ae 0x2c6c68582810dd1))) (q (q (w 0x8f413a80e31742 0x77409f8067064a 0x1fdc10387f30ef2 0x30c3f588030556) (w 0x18cc00841dd8fe2 0x7760ee87e68023 0x1684306845f015d 0x38433284f714ca)) (q (w 0xbb415d85f1136e 0x185433c880705ca 0x44095800b0ffa 0x1fac0ee894d0fde) (w 0x126c33241dd8186 0x202213ac2e50be2 0xfcc27282ef01e6 0x230436b813f1006)))))) (q (q (q (q (q (w 0xbfc24080af0042 0x2c3fe87f30ef2 0xb0415d82ed0022 0x201c32882e50586) (w 0x1fac4a687ef04ea 0x3cc10187e681e7 0x30c3f5812b03ba 0x29f401240c38fe2)) (q (w 0x8640aa4025853a 0x168427b88bb095e 0x19943338d7d062a 0x181c31b86550ca6) (w 0x3ce00587fd0c2a 0xc62095c2a50751 0x81c0ff8b5716b2 0x27944014155929a))) (q (q (w 0x287c393820883bb 0x9d6169860c8413 0x16ac1508a6b0fed 0x7e2154c7e71006) (w 0xcfc061424d849a 0x168c25c42ef8552 0x29f40c5802f073a 0x25344a082bf1916)) (q (w 0xbbc3f789570c7e 0x1f9c5fd87f30ef2 0x1d0a154c2a90186 0x1ffc3f6847f01e6) (w 0x187c31087eb1012 0x185440280370c3a 0x87a079c00b0ffa 0xeb43f58bfb03ba)))) (q (q (q (w 0x7643f341dd8186 0x233c12786e685df 0x79c26d83e9062a 0x28c427b850707b6) (w 0x264c63585a1085e 0xcfc3f788031282 0xb9407081fb05de 0x1fcc3f682bd1292)) (q (w 0xe4c00587fd0c2a 0x77407982a90186 0x1f9c530833e849f 0x138c6be83cf0fde) (w 0xe5c06e86911006 0x4400587fd049e 0x3cc15480c30726 0x35f4158401183ba))) (q (q (w 0x195432986650fde 0x77400886370cae 0x2ada008c00b0ffa 0x13742fb84b70196) (w 0x31ac0ff85070cda 0x79c40187e70ffe 0x384017842f09ee 0x25344a08993057e)) (q (w 0x1fcc3bc863f12ae 0xaa400587fd0c2a 0xdf2005c7ef01e6 0x20244e580c30936) (w 0x126c19f40dd8022 0x272c06e87eb0016 0x2e06180111012 0x2c403832f0185))))) (q (q (q (q (w 0x3761a6879e8023 0x42079c1f70511 0xd0c06140118946 0x1faa0eec00b100e) (w 0x7743f7801106aa 0x2e061800b100e 0x26c02f401183a2 0xd84005405f80e2)) (q (w 0x30e1f7800a80e3 0x285c232829d07c1 0x776195800a83a3 0xcaa0fbc347113d) (w 0xd4c45b8005098a 0x24d446e87e5125e 0x93e005882b00e2 0xa54144c353116d))) (q (q (w 0x7da127c24f0016 0x1c449a88dd091e 0x24cc12788850016 0x29aa0fbc00b0512) (w 0x137c3cb424f8b56 0x16a40ff85650d6e 0x25044a680db1326 0xcfc44f82bf0c7e)) (q (w 0x3a44978a6118d6 0xdc46e87bf143e 0x36e0fb88690916 0x9a2144c153125d) (w 0x21a4005892f14c2 0xd6c005429583ee 0x22dc14a89350553 0xa045a98248852b)))) (q (q (q (w 0x7645418c810472 0xa741018ba1076e 0x25340d7832c8563 0x11f45d08c7f0472) (w 0x80c09f87bf076e 0xa5414e81f710d2 0xfbc49a42ef925e 0x31ac09786b285ff)) (q (w 0xedc5d08935030a 0x97c44f8b5707de 0x2c46e87bf015a 0x7e2056c2ab027e) (w 0x17da114c2290496 0x4b462e424b8cda 0x2b411480a1062b 0x25340fd8ba106ce))) (q (q (w 0x2b60fb8869125e 0x32436b842705fd 0x81c0ff80ad0ece 0x23743df894d12ae) (w 0x21a4383813f0016 0x97c44f40ad83ee 0x2b600580ad0453 0x245c2d083df012d)) (q (w 0x23743df84271282 0x97c44f81f710d2 0x2c1f78935015a 0x25e14a888505de) (w 0x23743df81550451 0x2c056c1f710d2 0x21a41a7898a8453 0x286449a42ef83ee))))))))) (q (q (q (q (q (q (q (q (w 0x24bc114820305de 0x2c14a80970fca 0x2a04bc1f710d2 0x25c415422988f6) (w 0x1d9c20f8d7c812f 0x27fc2548989016e 0xa5630a841b08f6 0x29ac51985a904f5)) (q (w 0x8c411982951916 0x1b5c11d80c9043a 0x23743df8c6b0016 0x7ec53a813f006e) (w 0xaf417281ff040e 0x21a404b894901c2 0x24bc415848d03ee 0xa2448b423191de))) (q (q (w 0x20ac46e87bf0462 0x24d2118c1f710d2 0x29d4118823b950a 0x20ac04b81f710d2) (w 0x80c51c80968463 0xa260fb88691056 0x1d9422085cd14fd 0xbbe0fd857a852b)) (q (w 0xfbc45b80db1269 0x26440a187ac85ff 0xba20a1c1ff0442 0xdc0718119192e) (w 0x1e7417f4319857a 0x2c04b87bf0406 0x7dc43482310fca 0x50c18c894f05ca)))) (q (q (q (w 0xaf446e87bf0f5e 0x1f9404b81f710d2 0x22da0a1c82b0462 0x77c35380ad01b6) (w 0x79c490811f0f5a 0xbc070800b08f6 0x1efc1728949143e 0x1f9404b82bd11ba)) (q (w 0x245c30a81430462 0x8ec0fb88690512 0x21a415e8aa50512 0x8c43f2809703ee) (w 0x2b6134800a812f 0x2a06dc1050015 0x153c62d4105839a 0x20820a1c0370326))) (q (q (w 0x185c4c741df8006 0x8c64b1809683ef 0x20a211dc9e51049 0x2c5f78361024a) (w 0x2a134c77d102a 0x106c13480970012 0xa2611d881084d3 0xcac0fb8829084a)) (q (w 0x25c00583610206 0x9a440f8c9b059e 0x204411d837c83ef 0x204c1aa8829067a) (w 0x8ee11d885a84d3 0x1a4407b82cb0ebd 0xb3c317805d020e 0x24e41d8880f06ce))))) (q (q (q (q (w 0x143e288251992 0xff400686130966 0x12341348c9b012e 0x8ec41483491022) (w 0xd8454a882880bb 0x2fbc02e800b10b6 0x2794130840e80bb 0x363a07bc2c506d2)) (q (w 0x203c167831b03ee 0xd84081882901ee 0x20840058bef10b6 0x9a400287c500ba) (w 0x3dc407405d8efa 0x216c5f7877d0012 0xd4c40983611052 0x7de02e881f0016))) (q (q (w 0x4943e2826d101d 0x7dc04b83d901ee 0x2fbc30c877d102a 0x20a402e881f0222) (w 0xd4c409885b06c2 0x14dc27441f78016 0x25c583836f0ef6 0x205407b880f0012)) (q (w 0x2fbc02e881f0efa 0x204c1b0882910b6 0x7dc410800b06a6 0x1760948cfc8013) (w 0x2a0fbc62b012d 0x89c43f41118222 0x204a11dc86d10f2 0xdc5b942618266)))) (q (q (q (w 0x98613088b284d3 0x666426819910cd 0x97a136c26b0025 0x207a165c1a9013a) (w 0x98217fc879136a 0xd3c0e581cd0596 0x7363c988b08397 0xb2e14e83571161)) (q (w 0x22d218cc33902f9 0x7620e6c8a5039a 0x31f2195c8130576 0x97a0aec15d097a) (w 0xcae16888510656 0xa2a0aec15d02cd 0x2742145c47b0836 0x2984407432d8c16))) (q (q (w 0x1e4c431433990fe 0x1174476435790ae 0xd601a815e86b7 0xea64338a511051) (w 0x572195c3410655 0x275411d43cf8642 0x27521ecc2a5075a 0x49444143db854a)) (q (w 0xf6c1f0c78910de 0xf6603b83d90516 0x182c2ff83db812e 0xeb412f819905ba) (w 0xd3c16b82d10656 0x1bc2e880a087e7 0x1a3c1d6832102ba 0xb4419586090c0a)))))) (q (q (q (q (q (w 0x141408081cb066a 0x1be16b82df07e6 0x134c22380350631 0x1364282813d00de) (w 0x72c08082df05ae 0x30fc1a5403587e6 0xf401f857b174e 0xe41e7406f8102)) (q (w 0xf7421d857b0073 0x1bc18c84e70a52 0x182430285ff006a 0xeb412f834f05be) (w 0xcd416b82d10656 0xd608081cb07e6 0x15ec0118ba70b35 0x27441ef8039099e))) (q (q (w 0xb5c30586090bfe 0x149400982df05a2 0xcac1d6831909ce 0x72c1f98335069e) (w 0xb7401a828b0202 0xa2c03785ff0c16 0xd3c1f98335006a 0x18142ff832b075a)) (q (w 0x97c16e860b0c12 0xcd45d38690806b 0x1be30486050073 0x23243d58125123d) (w 0xf840018099012e 0x182c03780970092 0xb5c1d6825f006a 0x4f664d82fe8133)))) (q (q (q (w 0x26409e8039012d 0x97c16b86090c0a 0x2ab201cc3ad006a 0xd3c01c4099866a) (w 0x166405183da8073 0xfc03c80130af6 0x232c18c8081007a 0xd40e581010c0a)) (q (w 0x6642ff860b05ba 0xb441d6825f069e 0x26404b403f85ae 0xd4304860507b2) (w 0x6642ff860b05ba 0xb5c168825f069e 0x144424a8013075a 0x22aa01cc039007e))) (q (q (w 0x1e4442888b50ea2 0xb4415d83411142 0x1d4201fc25f0072 0x2442040c8150efa) (w 0x22d204cc81f14c2 0xd6a051c8510992 0x298a09ec5e30f0e 0x22d4037809707ca)) (q (w 0x182c16e828b0682 0xd401c803f0bfe 0x97a01ac34f0202 0xaec168877103b2) (w 0xb7401a82df0ebe 0xe612388aa806b 0x207a01fc4791149 0x129a037c813000a))))) (q (q (q (q (w 0x406202841b0c22 0x4ea0aec21303b1 0x35e0cb80d703ce 0x203204ac6330129) (w 0x20443be88150226 0x65e1bf8b328277 0x79a0e5c4851169 0x1542145c0e10452)) (q (w 0x130c4ed42ff86fe 0x15c427a43198c2a 0x5444ab432b8a2e 0x17fc51f4151857a) (w 0x55c0b381ad0076 0x6b201dc109063a 0x59e01d81d3065a 0x1e7c2dd85b50201))) (q (q (w 0xcb628a800a8203 0x2c9a19ac63917a5 0x2e4106434b85ae 0x1204327874286b7) (w 0x1d544e543cf8c32 0x247c001888287b3 0x106c18f818287b7 0xa1c2cf41838216)) (q (w 0xf7617b845e850f 0x358a1a9c3530015 0xf9630b83e1842a 0xf94081c1030015) (w 0x226c1b483fe87cb 0x24ac1f288810d5a 0x12aa1f2c37d1166 0xfce240841b0a1a)))) (q (q (q (w 0x1e1a08ac3fd0229 0x13e401543ff8b8e 0xb9410180ac8057 0x5a40054401857a) (w 0x10960188b7482d3 0x29bc63580a9031e 0x10bc283418f8a02 0x136404b44279282)) (q (w 0xa045b28b4a885f 0x2ae439e86e90652 0xaac5d08b1b1796 0x97c408432989ca) (w 0x151a223c36b0877 0xeb4037828b04be 0x204416b809488cb 0x203c08b813f05c6))) (q (q (w 0x137426f84b7023e 0x1bc30a84651042 0x19942d58367075a 0xdc194800b0cce) (w 0x2562048c8b0c7a 0xafc4ab89070661 0x4742208c77012a 0x111c2328821096e)) (q (w 0xeb4037877d0c2a 0x1384272800b0816 0x287c33384dd09be 0xdc19486650b56) (w 0x2562048c8b0c7a 0x315430a828b0f55 0x12d208ec0370f4e 0x176436a83fb15f2))))))) (q (q (q (q (q (q (w 0x6ac04a83b10536 0x9c019814f0296 0x252458882c10d4e 0x137c27282e705da) (w 0x16ac50f866709ba 0x18f401b83290cca 0x1cca013c4091916 0x1ba43458c771182)) (q (w 0xec41d9829b0356 0x3a426f84e50812 0x199c26e8027023a 0x14645863d006e) (w 0xafc55f4027812a 0x2222019c0370c7e 0x205204ac03304be 0x2344005809514c2))) (q (q (w 0x4761d6835a812b 0x24540f783491125 0x2c01283ee823f 0x23143d3811f10ba) (w 0x9442cf411f922a 0x47e08f881e829f 0x16ac0d5c25f0015 0x47c31c82470cca)) (q (w 0x7be2ab842a823f 0xeb403e811f06b5 0x2d5c3c180fe80fb 0xbb40e482e481ff) (w 0x1b14122802c823f 0x31fc5ab82490c4e 0xe2016c3b7035e 0xeb403e80970cae)))) (q (q (q (w 0x18ac479868e8393 0x9160e4807d012e 0xd6c12280c3174d 0xeb448988e3144a) (w 0x941b0885c84a3 0x9145d382510016 0x23143d383ad06b6 0x207c4718a251226)) (q (w 0x80c61d816e848b 0x2f0a0b7c4430556 0x21e434b8d790b8a 0x18ac3d3819f09b2) (w 0x1f640e4807d012e 0x207c0b781dc833f 0x9141d6891306b6 0xbac36b425191c6))) (q (q (w 0x264c4ab85a903de 0x11bc12f88931282 0x31ac0b7862b0c1a 0x6140cf890d14fa) (w 0x2c58d8ba106ce 0x1e9c462873b040e 0x724122835b0556 0x238c1d6807d012e)) (q (w 0x94442e881f1226 0x16a40f784b68537 0x25044c980cf0196 0xd417388930dae) (w 0x1cec103829b0576 0x94442e8a7d0016 0x1e9c3ec819f121a 0xd9c63582ab118a))))) (q (q (q (q (w 0x207c58d8ba1030a 0x91448983ad06b6 0x1cdc2478892806b 0x2d3c42e82810d5a) (w 0x19c5f58329047a 0x6140b782ab118a 0x32e4898b1b1742 0x67c01a825112a1)) (q (w 0x2c6c1b381850196 0xd6c40f82ab1742 0x238c1228913075a 0x245433c8246806b) (w 0xd6c471816f006a 0x207c1d68913048a 0x1364315857c806b 0xd6c40f803507d2))) (q (q (w 0x244c03e80970392 0x2a01ac245075a 0x29841ad407d868e 0x183c48a8913075a) (w 0x207c01a861710ba 0xd61d680390356 0x10d414b80bf1019 0x1b6a01cc1af0492)) (q (w 0x1e14172877d1796 0xecc1d885e10072 0x17c431d83c3085a 0x199c645808714de) (w 0xa742d840398a02 0x29bc2168bd50556 0x5140c740cb8a02 0x18bc40680cb023a)))) (q (q (q (w 0x2b2c0438c8b17aa 0x1404333863b0c6e 0x326c04b803906ce 0x286c2c1416f806a) (w 0x30b41b886870d82 0xe43c2816f109a 0x21c537842d0bbe 0x199c31d8bd51916)) (q (w 0x9220b7c0350a02 0x284c22e83af0e72 0x2fe2808bd5017e 0x23c04889e30719) (w 0x1c4c0b783d7017e 0x18ec21680390bc2 0x322c0438a6f136e 0x2f5454a8c9b0cce))) (q (q (w 0xd45b480350a02 0xe41a788668073 0x1694016408f8016 0x13e427f86a5005b) (w 0xa941d8836b0b06 0x189a048c78306a2 0xdac1a88783005a 0x2c82016c2a50762)) (q (w 0x1c7c016847307d6 0x1792016c09106c6 0x51401685ad08b2 0x18bc1b3880d0122) (w 0x24e4152884d0762 0x1e144298237023a 0xd401c8867001a 0x2a016c08f109e)))))) (q (q (q (q (q (w 0xb401c8867130a 0x23e1b48302805b 0x23643dd82b11051 0x2fe12f889c8123) (w 0xd6c04888290e9e 0xd4016800b075a 0x24601c88d90f76 0x6dc124827d0865)) (q (w 0x1b1c0d183b70762 0xb9416088c10d56 0x4741018364823b 0x2a0c640800b0156) (w 0x25741a788888157 0x2ae00580ab102a 0x12c0278d450ef9 0x6bc513835a8097))) (q (q (w 0xd41d6804b0156 0xb4048800b07de 0x13c3d68788805b 0x95c19d404b809a) (w 0x8e2908023014a 0x13615f803703c9 0x1f82027c3fd012d 0xd40028017005a)) (q (w 0x9ac17b8462814b 0x47627180968157 0x264a0a2c49d1175 0x14095416f884e) (w 0xca40b7843b012a 0x1404a802718d6 0x1282013c0770016 0x2cb4054870b00da)))) (q (q (q (w 0x9e403b84e518d6 0x25546458b2b171e 0x1b604a8027036a 0x1b400583ef1051) (w 0x5be5968ae1012b 0x2a0c7c06d1051 0x1684214419f869e 0x534053838b08c6)) (q (w 0xd423d813f07fa 0x25a053c16f000a 0x63c0cf80a70276 0x256171800b012a) (w 0x23640aa8025017d 0x2540058bcb00da 0x80c5cb4025800a 0x2c01283ef1abe))) (q (q (w 0x1dc04a82ab1636 0x1a82036c931004b 0x2ac22f4077804a 0x2560028035027e) (w 0x9e03b802700d9 0x9e01380251255 0x80c036caf111d5 0x209c01380c3053a)) (q (w 0x2bc2084025804a 0x17607c805c804f 0x1de04789e50711 0x1dc18280d1135d) (w 0x18fc1b482bd006e 0x6600c886280ef 0xb82053c41b04a5 0x2fe33986790922))))) (q (q (q (q (w 0x22aa068c4f70cd1 0x326c01a413b806a 0x55619789a0829b 0x812083c617020d) (w 0x185447f416f8c22 0x68e30b8274831f 0x254a0a7c659029d 0xe1c0c441c98cb6)) (q (w 0x79630f8d8a8313 0x23a080c00d0201 0x120c13b408f858a 0x816312854e83df) (w 0x11da11bc025089d 0x3c02e42458c8e 0x176012888a801f 0x14620eac5fd03a9))) (q (q (w 0x1e0c3584115822a 0x8060128200848f 0x1972128c625071d 0x195c04b4253895a) (w 0x97e317809684af 0x25a13ac653012d 0x1a6c04b42778caa 0x9f61cf809684f3)) (q (w 0x25a140c397012d 0x174404b42978722 0xa961d380968537 0x25a158c399012d) (w 0xe8404b42c58736 0xca62e7809685d7 0x25a198c393012d 0x1a3c04b433b8a0a)))) (q (q (q (w 0xd3e3488096868f 0x25a1b0c68d012d 0x19d42a040978d2e 0xd9633a83aa86c7) (w 0x2a0b8c1710015 0xd0400543898a4a 0xe2e293800a8683 0x2a087c10f0015)) (q (w 0x1254005407980f2 0xe3e224800a871b 0xfa2005c17d0015 0xd840bec585085e) (w 0xb0438643918652 0xe4e17682e501de 0xd8a1cbc5c5068d 0x25a0d2c4c7034a))) (q (q (w 0x12a21b1c25704fa 0xd1a1ccc0db0452 0xcb44c4439b84fa 0xe862868988873f) (w 0x8be175827d045d 0xb9c15f81ab110d 0x1cc2175c2ed0406 0x15fc20f43a781b6)) (q (w 0x1dcc0ed83ab88e2 0x236c4ff8d7d08aa 0xe641cf895f016e 0x22d453086150452) (w 0xbac070841b03ea 0x7d409988b285d7 0x80c06142eb85d6 0x54c45a888b073f)))))))) (q (q (q (q (q (q (w 0x22843c882eb0276 0x36c11484aa85d7 0xbac45843af8836 0x4cc1cf805c85d7) (w 0x17617587cf1166 0x1adc24b8b5f16f1 0x278455282070bea 0x22c21cfca1f01da)) (q (w 0x229417587cf046e 0x221c0b884f4846f 0x250408e82770a1a 0x115445a84811396) (w 0x168402e8237087a 0x22d44e5822e82e3 0x18cc4ba83130622 0x21b44438117087a))) (q (q (w 0x2a9c0a582030576 0x3b44f08aa5181a 0x229403381710276 0x168417183250f9e) (w 0x13c40de417185d6 0x1bcc4fc8ad30c66 0x319c1cf82bb10da 0x3b453e8aa5181a)) (q (w 0x1f3c45087910276 0xbac02e82e3064a 0x31ac369824a837b 0xf4445883fb08ae) (w 0xae414588bb115a 0x25344ab81fb040e 0x185445087910c7e 0x6ac44382bf14fa)))) (q (q (q (w 0x22940338037046e 0x1f3c02e8171037a 0x30c45a405d85d6 0x2a7202ec23700ba) (w 0x5c623f84cd085e 0xd3a0dec22d04a9 0x1d0a117c25f0502 0x118c57542378c2e)) (q (w 0xb1415880a08497 0x6c07a80848517 0x42c30c8013003a 0xd1a00dc50d0836) (w 0x97c1cd40f583ee 0xd600280348563 0x17440942a38546 0x25741e5889c80bb))) (q (q (w 0x219c1018239043a 0x20a418e82a106a6 0xefc14d82b68573 0x7640aa42b7868e) (w 0xb3c43382bb1052 0x41c3d44155835a 0xd9c68484ed0252 0xb3c319831d1602)) (q (w 0x42c17c8407123e 0x257443382cf0c32 0x35f20d6c829063a 0xa1c2c242c584ea) (w 0xbae0fb832904ea 0xc4e456802510bd 0x13dc1cdc10f1a35 0x219c427863f0cce))))) (q (q (q (q (w 0xeb400280250276 0x2541968d1a873f 0x1409d83b3821e 0xe7c16b83ad0332) (w 0xb743b8439f804a 0x123c43242dd85be 0x33b442642df90a6 0xe7c16e884f05be)) (q (w 0x346a1cfc02510ce 0x4ec16e810f0716 0xe7c01283ad000a 0xb641cd807e821f) (w 0x2b84426840505b6 0xeb4002813b1272 0x43c012884f073e 0xe7a03fc3ad041a))) (q (q (w 0x24aa03fc07f0186 0x43e43f88d1091e 0x1409d80531a35 0xb4c16a8461075a) (w 0x8a2029c07f027e 0xeb4002813b036a 0xb541d98460836b 0x4ec03f813f05a6)) (q (w 0x226203fc3ad000a 0x6d404e410f821e 0x2b92029c07f00a6 0x134448f407f85aa) (w 0x117c20181da813b 0x97c1a341b5841e 0x120457641db8502 0x10b4065868684bf)))) (q (q (q (w 0x6040438a6f0c76 0x1c32065cb670a02 0xc0422585390442 0xe1c59e8189032a) (w 0x6cc63d82528303 0x117450983d30ab6 0x47411742dd946a 0x6a406a89b28603)) (q (w 0x1b3422084b1129e 0x4fc579820703fe 0xbfa06ac0ed091a 0x31921cdc47f099e) (w 0x1541db837106e6 0x3bc4ab439f804a 0xda45d08a3900ee 0x62c635870c80ef))) (q (q (w 0x199c64583d88317 0x12621b4c639066a 0xd9c1cb43b384fa 0xac612b82b0872f) (w 0xe460fb82750721 0x1f8a1dfc2ab0e75 0xfa417543cb802e 0x83461d885687af)) (q (w 0x130c00d43d9804a 0xf961f287e08037 0x10bc0b880d70a39 0x6c46d40d7899a) (w 0x6e085841b04ea 0x5c60fb828b056d 0x7dc13a8329068d 0x3d614d80f48517)))))) (q (q (q (q (q (w 0x2e25781770015 0x28520bbc47f0dc5 0xca40a742b78252 0x43429989c6829f) (w 0x21c449284ae821b 0x21321a3c6111392 0xd8a1f5c7cb004a 0x1f821f7c521083a)) (q (w 0x255c146406d80da 0x362c48e43fd81c2 0x19142224403899e 0x18943148a58880f) (w 0x6960d284c08813 0xdbe427836f10a1 0x17fc05b804318a1 0x3e409482fc8087))) (q (q (w 0x3e60908272816f 0x1b22078c2ad01e1 0x31a44ee85dd0532 0x218a090c7911142) (w 0x39c17442738172 0xcb40bd42ad8586 0x1841fb42c38712 0x102e1be886685fb)) (q (w 0x4c40078975038d 0xbd2007c31d099e 0x4c630a84cd031e 0x63e332863f1021) (w 0x1c940d9874d0829 0x2b20d9c3e712b2 0x218c1a0884f13ca 0xb4412b82f4838f)))) (q (q (q (w 0xd4c0e344118c2a 0xa8453588ea882b 0x213220ec92b0b56 0x92a213c8510f82) (w 0x2ac3b8814f06ba 0x18342418481012a 0x213c21381f704ae 0x21340cc805305be)) (q (w 0xb7e09f861510a2 0x2b5a099cd530265 0x3dc42d40d381a6 0x774409880f0efa) (w 0x221c4f288b081ef 0x109c210810e884f 0xb7c0ee80f700fa 0x1e2c11e40f7882a))) (q (q (w 0x4f40338acd0b8a 0xad216fc2a111da 0x9dc08e850d0902 0x44466842b58c2a) (w 0x20a414e88ed15e2 0x22d402981dd0646 0x4fc07b8867173a 0x9d457640f78c2a)) (q (w 0x16041c8432384ee 0x18542bd8d7d05d6 0xd5e1ab880c882b 0x66424781ab109d) (w 0x21340ccc1c710a2 0x10861a981c790ca 0x84405782f10c19 0x123c3e642f18432))))) (w 0x1f7a214c7cf0d5a 0x1f8421487c5098a 0x10a624687cf0f96 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,572023679639806007),(2,5704785945),(3,1067472970534256684),(4,1482792),(5,4949452701290825006677484851331212),(6,2072827),(7,9002979499001087713433),(8,12953329760),(9,128657491853445),(10,508967235931734033),(11,139098422247448),(12,1139527261474258996),(13,9261224891238895829088),(14,128657491853475),(15,89070240825456),(17,340321251363332320408649928530042668458029),(18,4362510361),(19,604180029024720534124151070852),(20,1393950400152250771268359146093710458164068358),(21,38387859393790404322828294),(22,954862085170012225),(25,68723973513269),(26,14227611673),(27,974901),(28,7822230203913374277697),(29,65289853441460719838240901),(31,116561118691400),(33,8117540288163510411443),(34,108312969625746),(36,12885942392),(37,12214247431),(38,38385830022237822004854790),(39,141304223744096),(40,5369307143),(41,12013019161),(42,2435262985793991778310),(43,9334782164709875376193),(44,73752334039135041998585980),(46,12885426229),(47,7859263334987336851588),(49,202684525636165649),(52,9740061028098951421956),(53,9740205143287027277828),(54,684613117279543332),(55,116561117773849),(56,2072757),(57,10201727113),(59,2535581000597446228730548299669510),(60,9731940485),(61,435803255473469442647319289900),(62,1532085),(63,1135006623913246844),(64,4612068853536128344104),(65,130306758959148),(66,604180029024783584518598705284),(67,68726725288021),(68,16979460148),(70,68727665000493),(71,531460494117494822),(72,9298113875234784026689),(73,73752592523259294830985313),(74,981857840652451865),(75,9224480053219892379774),(76,954831846116859949),(78,9298136378389715222614),(79,68727060734029),(80,11678236816),(81,1135028615018610752),(82,1139527266038120513),(83,8117526766917120106592),(84,68727060832333),(85,1067472968655314988),(86,1581100),(87,117112149655684),(90,64685353588594872987426900),(91,64382421166454402459000928),(92,116560380239984),(93,104465886896151),(94,4169401032363879833612),(95,2854839792710608697068790641850921434328334380),(97,2072620),(98,1139531116745236676),(101,309514329408714489326117134342),(104,14832083052),(105,6863008520375485440041),(106,2074138099635954354773220134171492731576328198),(107,5192901039772852032227733207498848),(108,76171329700784084413087789),(109,14295441557),(110,9335178530960543588448),(111,16979583096),(117,6641336832673469333552),(120,508966136420048913),(121,105015374340141),(122,1153058956312436862),(123,9298118379930231668761),(124,1764733060227308270370662765346820),(125,549474892626935839),(126,9002893903664763240496),(127,2535563673064042631638959857672198),(128,9445872496306078031968),(129,12147957909),(130,10805780576),(131,100617461899397),(134,4353868501142683164703),(135,837769594638565441),(136,14295670933),(137,4685770268035720323078),(138,5131994389235585310901422943092832),(141,129203489095812),(142,122610244370528),(143,25389877420835515400241156),(144,17539435905922996435860211575527081782989952368656),(146,38388006895668355785924614),(147,4685770268035451887622),(149,4612194971369198854189),(151,2535563673063673692252786527436806),(152,8117535783462626541664),(153,76169410730434826720321561),(154,572023680713318447),(155,120407396073604),(156,59928551694344),(157,14228652116),(158,9297667980387156361261),(160,108312768168068),(161,38387564173814434376359967),(162,1062968823366967460),(163,279807092569133925043531874310),(164,4612068860683155251206),(166,14228119617),(167,1062978717226090540),(168,38385830008724824099487750),(169,37783101209960075835547654),(170,9298028308493279297660),(171,65289853400915678338359429),(173,4989950664784240738847744404258936),(174,837769589806178345),(176,98967120666669),(177,534854781291855219797137703048),(178,6087934491217239547929),(179,7969952812678310469765),(180,16979066925),(181,139101106339885),(183,1139527813981954144),(184,633900865099112577825688764461),(185,64382421166437909448949856),(186,2535580997877363134599282192433158),(187,1108016364512764070),(188,120409074065540),(189,1053962173263577112),(190,9076870063583101173856),(191,9999654948),(192,11602029752403206355003353316873123756249287016452),(193,7859182269645160915040),(196,69822679605275),(197,11419063250304088879971582570965448273875072761860),(198,572022027821924383),(199,102262970875944),(201,52230493741087),(203,572004985391734809),(204,623976792566015007190350749748),(206,5071142201107727433211534411751570),(207,2072763),(208,64684246774943251159588916),(209,1126035160867184803),(210,609132393755537921764811071585),(211,73751706858821741607198768),(213,1531948),(214,41875002498370596967950090443189346349),(216,77379443800609073168253024),(217,311990209524241791716048486425),(218,5071211541165428931240256458760236),(222,6863013048171214684205),(223,99516876472360),(224,139104731414706),(225,1139539363417989232),(226,38388006841625159854907437),(227,9297978767246231093300),(228,1108019663450103955),(229,1135023667216056444),(230,9298023757608678432809),(231,9224480056517621932195),(232,309514328707733705427297574918),(234,1062966624209264821),(235,106113677860960),(236,29140413947945),(237,9445858996500970266750),(238,1482796),(239,7895778487227327635496),(241,10773146265066383122436),(242,4686017983609291030550),(243,9003002018100078084192),(244,69825297080375),(245,108314177724548),(246,954809304182333485),(247,70730277987742870584631340),(250,16980115520),(251,2023550),(256,432381301912608809),(258,69822679621663),(260,309514329593181923465471664134),(262,12886376560),(263,11074297900),(265,102266795630643),(266,12148056108),(267,11074052140),(269,810738653508698157),(271,12147228730),(274,61576208334893),(275,69826572361793),(276,14832803936),(279,9445858987704877244542),(280,842274297670189182),(282,14228562032),(283,137453047832757),(285,954868686333665334),(288,572025879736844333),(289,138550612820026),(290,481930244065239066),(291,14610258191279907536902),(292,14462684238689358585862),(293,1053962173263904920),(294,6899884015571516547116),(295,4612194978516494057517),(296,866596415396039959632423862327),(297,18777089908446440994487208902094094342),(298,837765199679471661),(299,16845856894),(300,1053944579064422445),(301,7933059319582954913945),(302,12147621973),(303,8634035609228868485172),(304,138551350796352),(305,73752592523240602864861316),(306,37783433197298661401608217),(307,38085258972452033805811718),(308,100067638714487),(309,15906480172),(310,1067481769178079276),(311,10847014307804049907729),(312,7859204788742070648872),(313,116556353634356),(314,16846250110),(315,16846119038),(316,141304224292990),(317,3911115113777477492740),(318,105015911309438),(319,572022027821924399),(320,106115691372670),(323,9224444023324234137767),(324,102262970359848),(325,140753260494974),(326,83566776385560),(327,55315034657855527914381348),(330,8032146198092026954443742073044998),(331,106115691405438),(333,16040452222),(335,9224480056518225862803),(337,116558434132033),(338,105015642677374),(339,508966136420081681),(340,2072769),(342,46732801245203),(343,116010624786578),(344,1153052359041409150),(345,15905841277),(346,9076784489693428301920),(347,74355727132375417971957823),(348,76169447903176942664163373),(353,1053963823134998552),(354,1130523367533224062),(357,105556404969513),(358,572010484828954679),(366,10323037385189870194301251386220006280791828144134),(367,623996133313039448610598887449),(368,5071211541165355067697820354396340),(373,1062978717964746878),(375,134156257886245),(376,9224480056517823209637),(378,1126034061691363506),(379,15906725932),(382,328801260268756997),(383,7969961829219655180343),(384,77380476813767555505176672),(388,247727119315140613),(390,508935897971236902),(393,963875885453852697),(394,855784545454383257),(396,972894631594926176),(401,1130515668736655412),(403,106111194054700),(404,16040943742),(405,5071147160726861759037939098255456),(406,14832853205),(407,16980123692),(408,141300197212256),(409,91300921781985941016854407817257768338208473791766534),(410,572025879535558743),(411,9003002018100078477408),(412,819723855282479149),(413,122606217838688),(415,12953542700),(416,1581243),(418,1098998169000501292),(419,626473226376195468948147830932),(421,9076897082984795431095),(422,141304224292960),(423,9445859000900962992254),(424,62128917061649),(425,1581237),(427,810716658913411117),(428,16979787800),(429,116561118437488),(430,117111747010604),(431,139101375586348),(432,9445859000902036996222),(433,9076870063034755113086),(434,7084410014099555205247),(436,38388006963239394103279660),(439,7084387492799728574516),(443,882805041156464749),(445,571991241496305699),(446,12953493548),(448,14228562004),(449,3542058614219740479497),(450,959365687549272116),(452,14832804045),(453,16980353237),(454,14832738400),(455,16980353120),(456,1153050708364214368),(457,2150158272886626302564679173685254),(458,810731501515186228),(459,9445859000894519894079),(460,972894630654976096),(461,7933059302536899944503),(462,563017031214702669),(463,2292179709277779333778463365922822),(464,9002997515050206527584),(465,1126034061355573411),(466,21102833218212929555571108649533227012),(467,1098999269787607193),(468,9297969729255483219976),(469,75566571647560894301626412),(471,1098995421160874080),(473,842274297670320254),(474,4686036009554417557595),(476,14967005383),(478,2292179702326418900940055180935174),(479,4169396541959465893912),(480,89070240825411),(483,531472589282271257),(484,222108463161378),(485,83571205996568),(486,76473634848091743106588804),(487,1139531116543664309),(491,1062978719038488702),(492,7084360407974274170905),(493,76170222661910145186865249),(494,129206911541292),(496,9002835366218141171756),(498,99513855737880),(499,21878194247),(500,1753287),(501,819754098429009974),(503,334874074853987287076313231433277662568493),(504,8295819993983468025814271247327238),(505,9002997513396912554080),(510,684629060533714968),(511,4686036006805235433517),(512,106106563502121),(513,4401810292695246667744781695336470),(514,139103053717600),(515,4686004473359829000247),(516,118479416358230015506251782),(517,1135013217291370540),(518,1824016129241743426),(519,35738087776304),(520,968391030423855230),(521,105563317854232),(522,633896634781211746794218700896),(523,9076640358562769715350),(524,77379369995618929576386656),(525,119311307055200),(526,563015930628907049),(527,8670771446647633502252),(528,9298028307941643796532),(529,75566940623005555088785586),(530,1787970838340345877),(531,864793391425650733),(532,527420491890343577241516523544),(536,1139541012483932287),(539,314456719431473752424658894852),(540,134154177249421),(542,16980484140),(549,572022031446270014),(550,109413689352324),(552,121504357351508),(557,8634058123377103904813),(559,129756667355180),(563,2576168112700792003365691481227330),(564,4353868501140803870751),(565,14027423888),(566,14026932321),(568,9224444023324233981996),(570,99517815881848),(574,29016617963676006953000984),(579,100063074754611),(580,73752592523259295502073988),(583,4612230990270546010167),(591,9224480056517957427347),(595,73753109063630655013429452),(596,990910679573102740),(605,563012083009724501),(607,29318849445604010991304737),(609,121510330736736),(610,37783101205456477013516329),(612,121504424001589),(614,119311441764448),(619,119311374155873),(631,311998673001125789351220191256),(646,121510733455456),(647,139103053766752),(654,9445732885817342558304),(655,9445732885816805687392),(656,1004422578033639521),(671,549471593689333786),(673,69826370822199),(676,572019278774394921),(690,1783483732595408962),(691,837735504945717289),(697,1765436344710070278),(698,69822948237334),(705,1841997538375368710),(742,1648386740300103726),(747,572025876582506558),(751,1837526928123854914),(752,1769972933713297474),(755,309519165111992942345123602438),(764,1806001730732261442),(781,180759195041015678651917811721),(785,1751958535203815490),(787,262470491963644309505084358662),(788,14462819345579271913478),(804,572025876582506555),(817,68726725288027),(821,21103786612795120378584834491535310854),(834,5704687621),(835,2150175605558333572413412574887942),(836,9482702919763586662558),(842,68727060791341),(847,2535581002108972442637206718496774),(849,141300130111585),(852,9002984002601855787156),(853,14499438098204019703812),(854,12550840364),(855,824258248752439443),(859,15089733908562725355524),(863,3252489),(864,15089873537195483340806),(865,1764733062343260568157081175195652),(872,2292174755704602402217194485432326),(879,508931499656159237),(881,135255903879334),(886,563012081197359145),(891,3350817),(893,8117540287060575985784),(894,3252517),(895,6641336826624007897113),(897,3252519),(900,837769594772832323),(901,2576128490155725788161253572739078),(902,262470491963644302907209203716),(906,138003005087931),(909,2150158270166174178968100162125830),(914,3252551),(918,1134976933005123634),(922,218260172464162),(923,1992455546986249306128),(929,1126034061355573429),(936,37782068106716408153743366),(937,508946892819054609),(939,1139539363417989240),(940,89070240825416),(943,89070240825384),(952,810737003167514676),(953,864780198695960640),(959,66498742336049359281397844),(963,563012083210649645),(967,9445872513900344877152),(969,4612194978516494032937),(970,2435262984144724336646),(972,89070240825464),(975,9445872513899808071776),(980,1134996176338190460),(992,572025876582506551),(1080,990909029164671124),(1083,108307264643080),(1117,129756667871396),(1120,14647012061241271173124),(1123,1126035161068748978),(1133,1130524467246309524),(1135,74356833860430607252635710),(1149,7047484989208865742996),(1153,65974254845997),(1179,62126769553453),(1180,508942495980642349),(1184,8389492795),(1185,508966136890007597),(1187,864796144299327633),(1188,3691421716),(1190,3959857188),(1192,117659824758903),(1195,3959857172),(1198,32439150157865),(1199,9003002018649833939091),(1207,1139545959749345461),(1211,139103993102500),(1219,47834460618772),(1224,30240126828564),(1226,128657491853424),(1230,9076667381809868628118),(1236,129756667748485),(1249,3136275284443231682585),(1252,1139531116543770772),(1253,8523849836),(1254,25692736069540179337207812),(1256,972894631594500229),(1258,69823350890544),(1260,1062971022390223012),(1266,68727060521005),(1267,508960089106333704),(1268,135255903486023),(1269,328785314464317460),(1270,531457195314110505),(1275,382835108740366361),(1276,328785314934104084),(1279,990910679572750469),(1282,75319768064036),(1287,959366237305086064),(1289,508960090381426720),(1294,50583374045204),(1295,3556974611),(1301,91812442480648),(1303,563017030879158357),(1305,508960089106317320),(1306,4169401049958951755801),(1308,3691421732),(1314,436889300727308305),(1318,29017208250474767954673670),(1322,391843405828882440),(1323,14351864145614343290884),(1328,563012079385419817),(1329,8523849820),(1332,563000534513328169),(1333,508966138030923824),(1335,68725651447876),(1338,30240126902313),(1340,50583374045252),(1342,3557105699),(1345,5704687635),(1360,14832083003),(1362,46732801359897),(1363,46733204037657),(1369,855785096552530070),(1379,128657491853432),(1382,4169401049959085973529),(1385,328785314866995220),(1387,35738289020969),(1392,508960088569258009),(1396,292766415063457833),(1398,1053962173263806516),(1400,328789163828871193),(1403,139104127500408),(1406,73753109063630654812078228),(1409,1053962173263822902),(1412,1139541012483833908),(1420,116558433640501),(1421,62126769381408),(1422,16980025464),(1425,4169292952571235082265),(1426,1135035763589218428),(1431,128657491853352),(1432,572022031445876783),(1434,572022030372134943),(1436,10846928736112460767240),(1441,139100301033524),(1446,572022030372397118),(1447,26391030816776),(1451,35738087710761),(1455,46734747738132),(1459,8389353557),(1461,508942495980642345),(1470,508936997617082376),(1473,16980025388),(1477,1837537924649664558),(1480,819722210310119483),(1482,26391030841349),(1484,571992890763747369),(1488,62126769553449),(1491,141304157175905),(1501,436879402505281544),(1502,247724370804678691),(1506,8117522257818525302908),(1509,7583834119),(1514,6174711875),(1518,563017031214604365),(1519,14499438109751106387972),(1532,1058448727910678691),(1543,69823350825001),(1544,4501537032622934777875),(1545,572025879401341013),(1547,69827377766485),(1549,110621361583210181670862894),(1553,61026049794084),(1565,4169292959168036372505),(1566,4169292948172920094745),(1569,508967237542551600),(1580,9002984002601856040981),(1581,508960090515644448),(1582,104465886896278),(1583,837760250198573100),(1588,2576145827663652890332513010057222),(1589,8389533803),(1603,4353724369459785146409),(1605,8389402715),(1612,138546988621889),(1621,66498742336049359281397818),(1622,35666890761363059643064389),(1624,968391031162069145),(1626,563009333223923732),(1627,819684822552518693),(1633,69827377897517),(1634,73752592523266994364391474),(1636,4362477613),(1646,963840147165290563),(1647,9445872506202085826686),(1653,76473192162267170082291764),(1655,9076667381809868628134),(1656,100617327509624),(1659,13540207406371123019780),(1661,563003285439946777),(1662,7969822186296669536388),(1663,508960089106333764),(1668,74356059205296692592320662),(1669,119988322805682997972582406),(1677,990909028023566469),(1681,163424407381511107640194809860),(1684,414377900465627161),(1686,69822948237350),(1688,4169459609948582846505),(1691,98960409002033),(1705,436884901003075609),(1711,29140078370836),(1713,9002835366218879410324),(1717,14832099453),(1724,62126769496111),(1726,128657491927237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c2215c1dd038d 0x21b2216c7c11986 0x10b4217c87f0256 0x10b6210848d0856) (w 0x7340e88bcb0f65 0x736246842f0012 0xc0c183828501f1 0x199410e85f1172a)) (q (w 0x183445685c502ee 0x10445de878701e2 0x16ac4a0888705a2 0x18543c888b1114a) (w 0x3e6165862103ee 0x3e4262807d021d 0x6c217848d0012 0xbaa07cc48d039a))) (q (q (w 0x3440538d7d0aee 0xfcc2d5841107d2 0x226a053c10b0c2a 0x24ac3c980a716d6) (w 0x22cc44088eb104e 0x10a4216842b01f2 0x3e607b81c70842 0x11fc26786a904b5)) (q (w 0x42c30a8003123e 0x5cc0fd8a04821f 0x20a4085810f0306 0x32467b410f863e) (w 0x308c3d480610b9a 0xbe40fd8211047e 0x16842d289a900fe 0x11745de8c430bca)))) (q (q (q (w 0x1fe15087bb0c2a 0x1fc00d82f10305 0x24b4150810f03ee 0x220c30a840b063e) (w 0x219c47688290216 0xaac20782428037 0x35f203fc8b5125a 0x32630a857b05d6)) (q (w 0x1f8c414801b00fd 0x3e444188671262 0x12041a5401b81ee 0x4c4371407f8c2a) (w 0x215c1328793043a 0x213c27b85c505ae 0xa844f282410f0e 0x20343198639015a))) (q (q (w 0x22ea07bc7c910c6 0x1c5768323036a 0x3e630a832d0712 0x27aa049c6150125) (w 0x24c07083850176 0x215c51a83d101f2 0xc02049c7c90c66 0x122205dc33104ee)) (q (w 0x18544a085a108be 0x35f41ae83851542 0xcc414580bb15da 0x203419f884f0126) (w 0x24e07b828110c6 0x24c4f28341109d 0xd9c46f409390c6 0x1dc416c822b061e))))) (q (q (q (q (w 0x106c0eb80b70076 0xc74319863906ae 0x219430a800f12a2 0x203415080ea81ef) (w 0x35f41cc40eb8b56 0x106c19880bb0516 0xa0443180eb01f3 0x6c04980ad01ee)) (q (w 0x934057409390ce 0x15ec10e8715118e 0xf6403381fb047a 0x2540558d3710ae) (w 0x1924427807f101a 0x1f2402986330c2a 0x1bfc3e4409590a2 0x27a2075c851041a))) (q (q (w 0xf446be83f70652 0x7ec11e857b043a 0x203469b83d900ce 0x3ac15a88570156) (w 0x14c3198615012a 0x203204ac8510f92 0x123404a820d098a 0x92458d409590a2)) (q (w 0x168c1da85c90bc2 0x18e41ce8a6b1a62 0x2fe400e40eb8c3a 0x1dc4107822b06ba) (w 0x3ac20d8d6b12be 0x1fc003845f10ae 0x83469b8649109e 0x21943c286330c2a)))) (q (q (q (w 0x3ae4288095101a 0x213c2d485a301fd 0x34c42e282b114d6 0x21444338785174e) (w 0xd7457640f7841a 0x120c22f814f0ee2 0x95c03f860d000e 0x1e319861505ae)) (q (w 0x7bc3b8832908e1 0x168446d895f13fe 0x250455080db075e 0x3dc20d8007109e) (w 0x185407588571a6e 0x21444338095101a 0x832003c01b0126 0x21444068007098a))) (q (q (w 0x1e24688670126 0x4cc004409386a6 0x19246618898812b 0x3ae0ee807d084e) (w 0x35f4125826b1175 0x9d40ea88c681ef 0x8dc16284ae81ff 0x26c005410f8c2a)) (q (w 0x11c03980c10017 0x25a023c3df0c2a 0x8b418580a10676 0x1e406c83290b0a) (w 0xfa417c80470872 0x43c303861503ce 0x18cc15a81110452 0x2bc15783df059e)))))) (q (q (q (q (q (w 0x8a403e810f0906 0xb3c31982b50222 0x1ce0ee8095008f 0x1f7c3e7812b03b9) (w 0x1ce075848d00e6 0x1e605580ff01ed 0x23ac0ee8793008d 0x3ac03988271256)) (q (w 0x9dc240874280e7 0x107c07b40978c2a 0xa6c19482588157 0x8a40f3807d0dc6) (w 0x254060c6150222 0x8440fc80970156 0x256319822b059e 0x2543ef812b0f9d))) (q (q (w 0x84411580ab091a 0x30204ac2cf012e 0x22cc3f0892b15c2 0x8ac0fc80ab012a) (w 0xb3c31980730422 0x2652039c0eb012e 0x9d427b83890d2a 0x8440578237021e)) (q (w 0x42c0838d63042a 0x1854075809700e6 0x2560858d6280e7 0x2e82055cb990485) (w 0x358c10887a9056e 0x3ae08581070636 0x22d441480ab03b9 0x85416780788157)))) (q (q (q (w 0x1e630a8215012a 0x87402380c103f1 0x19c0fd823d05be 0xaac47687e315e2) (w 0x25c03c892d1052 0x18cc45a80ab059e 0x22d4496882901d6 0x1c167809300e6)) (q (w 0x1e30a801b0c66 0x226200dc2b31175 0x11e025887f02a2 0x762039c65b039d) (w 0x16ac03cc825090e 0xaf448140939396 0x1c04980ac812b 0x25e59188288127))) (q (q (w 0xeba055ca751049 0x18541078217015e 0xaf448180ac8183 0x1eec0a8832681d7) (w 0x20a207bc883000e 0x43e44180ff94ea 0x24e003809301ee 0x104c07bc02500b9)) (q (w 0x982088c0070126 0x31a2098c0930f82 0x21ec1b4833506a2 0x13dc2818379074e) (w 0x4943338c8b0bae 0x1854098878910da 0x49604986390222 0x2bc0f780830755))))) (q (q (q (q (w 0x8a41f9860b0c0e 0x106c30a80db075e 0x4c63e0805c8107 0x30400d83df0105) (w 0x1234095820c8037 0x6c098886d05c6 0x4440038093024a 0x1eec09388b48037)) (q (w 0x1c049801b1106 0x15dc23f83d68037 0x185425484ab1afa 0x1f8401288b28107) (w 0x30664582088127 0x3dc3e7848f0519 0xa2207bc007015a 0x1c1a08a390406))) (q (q (w 0x29d43e2412581ee 0x3dc092805d004a 0x2b404940f7800e 0x24e00380f7012a) (w 0xb8c1f580ad10d9 0x24e00380930672 0x24a04ac61d0091 0x19c40a40938cbe)) (q (w 0xf0c1e288b907ee 0x24e04980f78fa2 0x1f2442b8a3510c5 0xcbc0fa4125901a) (w 0xf4415081a68263 0x49442b8863101a 0x5a601281688267 0x32dc4078c3d10e5)))) (q (q (q (w 0x5a4099417390fe 0x60e08880c30c2a 0xf7c68d89770385 0x127c0d1801f141e) (w 0x246c318847f05ea 0x1c6a0d3c00d0c2a 0x46403180bd00ea 0x15d421b8b4d0896)) (q (w 0x11fc4b7888d06fe 0x206447286df0c62 0x841d240638f36 0x1d7c1bf827f06f6) (w 0x25bc0d182bb1022 0x18c423f82f5093e 0x1d600686151042 0x28d415083d101f9))) (q (q (w 0x14403a80bd88ba 0xc0d3806308ba 0x21fa028c61d0c2a 0x1444078873017a) (w 0x44406186150306 0xaec0ec813280a3 0xc3ed82f506aa 0x1443e584130f8a)) (q (w 0x444061800d0c2a 0x1041c5887080a3 0x5840f9821b008a 0xbd451c885e8083) (w 0x7ec00686150082 0x30f443f40418006 0x1f2c022c80f10e6 0x1440fd80c30082))))))) (q (q (q (q (q (q (w 0xb5417a40418222 0x18e30a875911ca 0x46c1318c3d0385 0xbd424f82f3037e) (w 0x7ec00686150c62 0x246a03ac2190422 0x18c03a8821187a 0x8440fd800d0006)) (q (w 0x7ec06180450432 0x1141aa8412808b 0x10608880510082 0x11624084cd0655) (w 0x2142028c2a90625 0x5aa031c84f0686 0x14c6be85b501ba 0x185417a8337008a))) (q (q (w 0x11600b8405001a 0x1d64128a7510c5 0x203403182a113a9 0x1d4028819702d2) (w 0x1440b9884c80a3 0x1c40618017008a 0x1060888041008b 0x209c10182a100d9)) (q (w 0x44406188651256 0xd5402440518082 0x106020811100a2 0x94028c0ad1169) (w 0x24b2036c0930fc6 0x1c476806d012e 0x832036c0930fc6 0x135c62c4075865e)))) (q (q (q (w 0xd7c2598a55015e 0xf445dd8b7d0366 0x49422e8067159a 0x18544268857101a) (w 0x10f45c1807508be 0x1d4012813080eb 0x25e1aa886280eb 0x1d443f80ab0111)) (q (w 0x20340b281328113 0x22403a861510ae 0x1d603a816900e2 0x22603a80710f91) (w 0xaf43e281d90185 0x1d603a87cb0112 0x2c2415a80531685 0x226006804f0f3e))) (q (q (w 0x7d2055c1f700e2 0x2ac05ec0250552 0x1040368075002e 0x22e467f88d0802f) (w 0x11400b83c3078a 0x10600b809311b2 0x13c06b83c71191 0x18840208075080a)) (q (w 0x235446c87d110de 0x5e30a8093002e 0x15ec62f81fb1299 0x10616d81eb05ae) (w 0x20a44768b231259 0x5ec03f87cc808b 0x168413582f71282 0x94056805c80db))))) (q (q (q (q (w 0x3a46914075800e 0x29f457882ed0526 0x20943d982650406 0xbec6618a1f11d2) (w 0x5c03a80450c72 0x2b42094093800e 0x35e53087de8157 0x24c3f187c50156)) (q (w 0xb6c0e04093800e 0x2e0c31980af0ee2 0xe8a055c43d08be 0x8ac107841f04be) (w 0x1854055835d05b2 0x19ca055cb83001a 0xe2c19780e98d46 0x3f6006843d0c2a))) (q (q (w 0x9407e80dd00b9 0x3f6006843d0156 0x218c1e882ef1879 0xd544068857024a) (w 0x75411b411186b2 0x354c4284119801a 0x18540888119101a 0x44600b835901fa)) (q (w 0x16ec40683cf165d 0x2cd4335411b8b6a 0x136c03f884f1662 0x1e144318b090542) (w 0x108a098c5a10c3a 0x46c09882cf079e 0x185408885bb0b6a 0x18cc1ac80fd001a)))) (q (q (q (w 0xdba088c0170126 0x21444318ba1033e 0x3408c80dd101a 0x8f407887368263) (w 0x7f415d827f031a 0x12040338c3d0382 0x218c58488570542 0xbec1d6835500c6)) (q (w 0x46c2d0861d0c66 0x704029885080c7 0x14e1258481079e 0x4c42dd85b500c6) (w 0x18cc1ac80fd0222 0xd6405e80170126 0x3dc04980df0126 0x83c20f801c80c7))) (q (q (w 0x1204057835d0456 0x27941a08810803b 0x116c06c4093904a 0x25741a0889881b3) (w 0x1c022809314c2 0x1c012805d00ea 0xff41618afc804b 0x74306827504ee)) (q (w 0x18cc30a845f0082 0x18cc0368063002e 0x943f18007002e 0x11406b87c4808b) (w 0x3dc00380250fc6 0x17146218856804b 0x25c40681db0542 0x2ac006835504f2)))))) (q (q (q (q (q (w 0xf441778c3a808b 0x494406885110c6 0x11430a811910ae 0x5c031802506b2) (w 0x16ec2da805280db 0xd64319804500da 0x11600b8063004a 0x14e2dd85b50845)) (q (w 0x2243cf82cf079e 0x343198615009e 0x18c0128359008a 0x941ac80bd002e) (w 0xaf419e8852802f 0x187443787090e5a 0x1c2456b86ac804b 0x11643783750c3a))) (q (q (w 0x20540228c8710a5 0x187401288a106ea 0x6e00d88d510de 0x96003835310a5) (w 0x119a022ccc31049 0x14c42d385af1916 0x2984468891b1396 0x185400b800f008a)) (q (w 0x2262022c6390c3a 0x7c4ae822b19de 0x18cc4e585ab104a 0x75c01d831d016e) (w 0x2b402280170836 0x76200fc01b004a 0x267408b81e50bea 0xc7431981ad113a)))) (q (q (q (w 0x20a430a800f123e 0x227201dc025002e 0x1ea41158cef12ba 0xec20d80b702ae) (w 0x55441481d3015a 0xc743198025003e 0x23200fc0170036 0x7c49880ad0c72)) (q (w 0x185408583e0803f 0x11642980068077 0xe9c66e870b0bad 0x2f2c3338c8b09ee) (w 0x272c2d485a306a2 0x25430a820d04c2 0x7c00b801b0076 0x741d740638c72))) (q (q (w 0x272c2d0845f0082 0xec022861500c6 0x2272020c0170036 0x236445a81130356) (w 0xec02280410f76 0x10600f801b002e 0x7ec108828f0781 0x24083829d1ac6)) (q (w 0x1c02288a10216 0x832031c0170c2a 0x1b603182e31986 0x303c11c84bf08f9) (w 0xa740ec83b70582 0x17403688290406 0xbec00f804100c6 0x6e00b813f0036))))) (q (q (q (q (w 0x1884444863f1721 0x235443788d90d5a 0x306a00fc007008a 0x28cc034808b0166) (w 0x178413d86bd0ec6 0x322c63580a9005e 0x4fc2468a391292 0x1472020c45d002e)) (q (w 0x2062034c11d0a1a 0x10640788150082 0x1b6019812f02e9 0x21ac44482ab0d0d) (w 0x31ac054806d1022 0x98402583511916 0x2b410681ab0426 0x4da03ac01f05c6))) (q (q (w 0x12040e4807313a2 0xc6458140738c2a 0xd140fd80af1472 0x117c0a78d7d0af6) (w 0x7dc20d80730c2a 0x3442534089802e 0x2242d0826b05ee 0x106c0fb861500e6)) (q (w 0x8a4041408d802e 0x84c17380e107e6 0x185403a841b011a 0x1d600f801b002e) (w 0x2e9c02a83971a61 0x20a4476833f116a 0x1eec00f81f704ae 0x6c496888311b2)))) (q (q (q (w 0x1e54028408380ea 0x227444187bb11b2 0x14600f80750106 0x20e13582f71649) (w 0x106c0fb80730112 0x9c3d44089802e 0x117c20a820f0af2 0xcc40eb80690106)) (q (w 0x22444e8795116a 0x236444180510836 0x5c30a80750f76 0x10200fc01f0036) (w 0x6c012807914c2 0x3fc0034027803e 0x2574414404191b2 0x1044414051913a))) (q (q (w 0x2342013c01f004e 0x228466488b9049e 0x4aa020c00711b2 0x29841308075902a) (w 0x104171848d041a 0x7c0138041021e 0x25040538888804f 0x11446c88d10b56)) (q (w 0x7c00d8017000e 0x130c20c4007804e 0x35f419d80d90142 0xa5c145834f01ea) (w 0x95c30a833103ae 0x5c0fb841b00e6 0x1d653080748083 0x174106810f091a)))))))) (q (q (q (q (q (q (q (w 0x7c00d82e30082 0x63a013c007004e 0x894020ca610b56 0x1c00f810f0426) (w 0x33c40ad4007804e 0xfbc0ce401f863a 0xecc4ce8129025a 0x7dc16b807f04ae)) (q (w 0x185400b800f063a 0x257444c40278502 0x9403cc041104a 0x6c00380ad004e) (w 0x94056802700a2 0xa0407c801b000e 0x96003801b002e 0x741ee826d08bd))) (q (q (w 0xb5c03f82570c1a 0x922013c1f70c2a 0x2c6c2f08d31050a 0x2044444888d1742) (w 0x20c15f806c8107 0x2f2c63580a91916 0x114013805d06a2 0x1c00b803b041a)) (q (w 0x34c2036c0250036 0x33c03582450b9a 0xbc3b58b39019a 0x1b0435f87031a16) (w 0x6dc5ab8247129a 0x22741558957076e 0x1b43dd88d91052 0x17417d813f041a)))) (q (q (q (w 0x114012801b004e 0x9e00380170076 0xebc1ef81eb0039 0x5c20d86150732) (w 0x1a00ec007004e 0x9e00e802500c6 0xd3c29083150045 0x95c17a8ba70516)) (q (w 0x185416b807f04fa 0x1c00d81f7002e 0x142003c01d004a 0x1c171820d0082) (w 0x1e00e8027004a 0x83403a82011051 0x1c02e82e3091a 0x1e012801d004e))) (q (q (w 0x133c31883cd0349 0xe6c42f401b802e 0xe426884f0006 0x1df440981131021) (w 0x49c443401d902a 0x8e3c6886b1112 0x6a012c0c3000d 0x18c423f807313a2)) (q (w 0x203a00dc017099e 0xd0c003402783be 0x213417f884e8077 0x203c17f88108083) (w 0xaec1aa804103b2 0x1854267847f05ea 0xec012800d002e 0x5740d04041800e))))) (q (q (q (q (w 0x94020802706aa 0x312020c03b000e 0xd3406e81010aee 0x3400b80410836) (w 0x3cc2cf4041800e 0x148c17083290516 0x3430a867319be 0x1160fb8025000e)) (q (w 0x16d41708513074d 0xd5401d80450b76 0x3400b861505ea 0x1c020827903ee) (w 0x337c1758cea8077 0xa842f285a10ce6 0x215c40683e908ba 0x940068615012e))) (q (q (w 0x10401d800704f2 0xbac291842280a3 0x18543398cdf008a 0x1160fb8007001a) (w 0x120428985771989 0x1142dd85b505c2 0x1854028821307d2 0xec1a18279001a)) (q (w 0xd54003804103ee 0x1a4080403b800e 0x9e401d841b03ae 0xee00380170082) (w 0x9400181d90039 0xaec00d80170076 0x1854003800d05ea 0x127c16980848007)))) (q (q (q (w 0xbd44e880030216 0x1854267863108fe 0xe003800d002e 0x9c4ae819f0045) (w 0xec01280070342 0xe00380710006 0x1c2028615074d 0x17c67e401d802e)) (q (w 0x27fc30a84ab02c6 0x106c202832101b6 0xec00e801702de 0x22001c0070006) (w 0xc0b5834901a6 0xe01d8025000e 0x1c30a838b074d 0x42468d401d802e))) (q (q (w 0x22343ca88728047 0x99a013c8571172 0x29ac2f185a5050a 0xec40d7802708ba) (w 0x67c1a88bcb076e 0xec0fa8cc9041a 0x9e0018007004a 0x4da01dc5b505d5)) (q (w 0xa7c0e081a31a36 0x3430a84810a26 0x322020c0170216 0xd1c24182af0b76) (w 0x42c0068615095e 0xec0fb80411afa 0xfa41c58041802e 0xc003801d004e)))))) (q (q (q (q (q (w 0x4040828068804f 0x9c20d8045809e 0xe00380170006 0x70416d8023026d) (w 0x185424085130746 0x9e319800d002e 0x1854267804305e9 0x10c40744043802e)) (q (w 0x257444a4051801a 0x45c0f2885f04e2 0x5c1f486331a12 0x34029405f88de) (w 0x19cc1dd805e80a7 0x1440e0834300a6 0x1854012800d0086 0x1c0018633004e))) (q (q (w 0x1dc40a08cc48087 0x182c16c82db0046 0x5c30a80430576 0x7643b840438006) (w 0x34c440640518ebe 0x10a02fc85110ae 0x5c2021c0070716 0x8bc290819b0136)) (q (w 0x185418e800f04f2 0x9c012800d002e 0x16945c5400f800e 0x2c6c14289430d82) (w 0x203402f845d1742 0x17e428878510ae 0xca40ac8d7d0951 0x8ac62e8177061e)))) (q (q (q (w 0x2222031c633002e 0x15ec0fd811f129a 0x18c057802107be 0x185424681c100a6) (w 0x5c06d819f027e 0x162010c633004e 0x8416c82db0046 0x33241d88bcb06ce)) (q (w 0x5c30a805f00ba 0x3c10680070cbe 0x8600180250086 0x11fc17a89d10899) (w 0x5c30a8cb1099e 0x95433782b080b3 0x167c2c281f1045a 0x14c21189d90652))) (q (q (w 0x18cc01286150382 0x1c291800d004e 0x167c0de858480bf 0x4c2da80698652) (w 0xb6416d82d700a2 0xfa4291805f0576 0x18cc01280430042 0x340018059004e)) (q (w 0x14c08c4013800e 0x9c3198615059e 0x4b408a4021800e 0x178c1b38453062e) (w 0x17141db81a90762 0xb6411583a302ee 0x8340b58cc900ae 0x4044ff834d009e))))) (q (q (q (q (w 0x4c202841b02de 0x18cc01380590042 0x3400b86150006 0x209a001c025000e) (w 0x226a009c0e11abe 0x10e48e8343059a 0x11fc00d82ff1135 0xc0038017099e)) (q (w 0x1c44080490086 0x5fc4e4401b8006 0x22ca021c0070aee 0x10c66f827915d2) (w 0x5e444d88270406 0x120428981c10046 0x21944408025002e 0x6c0fb8003000e))) (q (q (w 0x67c574889a8087 0x1d5c33982791166 0x209c00e83e90076 0x185400d804315ee) (w 0x22040128007001a 0x274423a401b8006 0x1854267847f05ea 0xc003800d002e)) (q (w 0x10401d8756803b 0xd54024801d07d2 0xe8200ec003000e 0x1241a681010026) (w 0xc43280250c2a 0x1c00e801b0836 0x6c20d8045002e 0x4e0038017003a)))) (q (q (q (w 0xc4423781170805 0x4240b38d1b095e 0x19cc1dd801f07be 0x2bdc0248017063a) (w 0x219401b8615004e 0x3400986330042 0x156a00dc003000e 0x2474298801b09ee)) (q (w 0x3402c892b08ba 0xc003801311d6 0x161415286888037 0x5c06d822b00c6) (w 0x6c007819f0ce6 0x2bdc006805907d2 0x70430a8003004e 0x3e0098633000e))) (q (q (w 0x185423680c70015 0x10fc0348ac68017 0xf7c0a2803d0016 0x120c00787990df6) (w 0x67c00b80db0382 0x16431983e90036 0x9c57b800d004a 0x2e00380030026)) (q (w 0x5c005802319e1 0x197c22880130006 0x2e0018007091a 0x40406e8049009d) (w 0x4c0138af70016 0x5c003800d0006 0x203456688628007 0x1f62003c7c910ae))))))) (q (q (q (q (q (q (w 0x219a005c1490182 0x9ca007c85d1826 0xe7401440138b56 0x215c141858910c6) (w 0x34b400784690a86 0x214c42684b30c3a 0xc42e85010f0a 0x3e42788670c72)) (q (w 0x22340a185490051 0x5e025886b1022 0x5c0a88c1710f1 0x18e41ce89cb0b46) (w 0x187402587090006 0xf8c11989e6802f 0x14ac19984cb05d2 0x191411081170896))) (q (q (w 0x50c1bf81e913da 0x23b444e8d2d0aea 0x5c48a88831052 0x84c384804b008e) (w 0x12cc30e8003001e 0x305c1ed401b8c62 0x186c1d4401d816a 0x3c29781e8803f)) (q (w 0x224a007c84d109e 0x86025887902a2 0xc010802b002d 0x5e30e804b0e12) (w 0x2d7c20387350ac9 0x112c110846f0666 0x19146968b310036 0xac1bf81e90286)))) (q (q (q (w 0x220c44e88ed1052 0x12c0238017122a 0x1874001800f0e12 0xc00e833f0966) (w 0x1e9c005885c801f 0x4c5174017918a 0x4e31c800310ba 0xc0098c170131)) (q (w 0xc340a1801e8027 0x20a443388d90542 0x80c15688ed125a 0x245444188671052) (w 0x3e00780030026 0x8d2009c0030702 0x305c009401b8b56 0x15cc1028c5a8027))) (q (q (w 0x1c941f38a4507e2 0x16b42b285df0bc2 0xac2f185e50b8e 0x97422e82a10a92) (w 0x220c1be88ed1052 0x4c48a87bb11b2 0x74259800f0006 0x244130400f8006)) (q (w 0x4ea00ec0030027 0x22d200fc003182e 0x4ec00f80219932 0xaa4007c003001e) (w 0x8e02e8850803f 0xc00f8025805a 0xb72007c00f00e2 0x1c3e483ed16fa))))) (q (q (q (q (w 0x214c001885d024a 0x215c431880d0f0a 0x2f7c1428302800f 0x88c14c86f11886) (w 0x291403082530372 0x22c0dc401f93ce 0x1cac39286f7052a 0x1c09f801f07ce)) (q (w 0x117425d855b030e 0xeb425988571426 0x14043c2885304d2 0x218c001885d101a) (w 0xa140f186c2800f 0x310c2e6808b1846 0x159436887630dfa 0x215c65683d30bc2))) (q (q (w 0x287453c810d0062 0x218c00384bb10be 0x14043c2885304d2 0x219c001885d101a) (w 0x15942128492800f 0x32d433184590bde 0x1e4c25d86ed145e 0x140400388630b56)) (q (w 0x21744338853101a 0x298405640078006 0xc003881f1222 0x1d44056401f801e) (w 0x7c280804b17aa 0x7e0078007057a 0x1c00f84011051 0x29a40564007801e)))) (q (q (q (w 0x220c426880f0a02 0xaa4001800710f2 0x6c043400786a6 0x1c00180248037) (w 0x32a012c1dd003f 0x1e34408889d1112 0x874047807d004f 0xee430640298c42)) (q (w 0x95c168858506c2 0x24e409e80270b8a 0xa41ad8ba71992 0xc09d800f03ee) (w 0x1c130801f0c2e 0x6c441400f804a 0x1c09d8025001e 0x7a003c01f0006))) (q (q (w 0x54a003c00700e2 0xc48988d50f6e 0x209c43289311256 0xdda00dc007001f) (w 0x11740338a2f10ee 0x23ac356889b0c7e 0xc48983e51256 0x6c20e8007104e)) (q (w 0x6e0038931104e 0x226c1548b6b1165 0x209c00d892b033e 0x1d42003c0071102) (w 0x6e55287d10eea 0x5200fc39510a1 0x1d8c34f86270b9a 0x31ac02a85e106e6)))))) (q (q (q (q (q (w 0x961ea82fc802b 0x64418282c90301 0x19431484090b06 0x94401285d507f2) (w 0x177c392874b07ce 0x31ac5b385650bc2 0x18e45ee85490cca 0xbc2ec823e804b)) (q (w 0xf54030898707f6 0x1d4c3148302804f 0x3042014c2c70442 0x9c01486b70792) (w 0x2d9c2f0840d0bbe 0x18e45ee866518d6 0x1e144298863004a 0x215c406800310ba))) (q (q (w 0x9a4003884d10ce 0x9e0f68878804b 0xa615e81d90101 0xa43c4886f0291) (w 0x48c04e815e8053 0x8140c48195022e 0x186c02d8193070e 0x24b4150830d0752)) (q (w 0x1f8c47688d90022 0x3844148203055a 0xaf410189f71322 0x9c01488831052) (w 0xc0038025015a 0x4ec64c8850804b 0x3bc18440278006 0x4144e184128057)))) (q (q (q (w 0x53402e40318352 0x960018025004e 0x219a013c2870721 0xde42688530332) (w 0xca413a82f7004d 0x43c0148098804f 0xa601b8003015a 0x5201dc86f02a5)) (q (w 0x20646bc809f16ce 0x4ec4098815101e 0x29341fa40158006 0xf141e188b90706) (w 0x179c58d8d7906e6 0x4ec02e80051742 0x12c00a803b0006 0x56001835b0276))) (q (q (w 0x4e43ae85890b65 0xe0c5268a570bc6 0x7fc1b8837301ce 0xb9c01583b7073e) (w 0x141558a3900aa 0x22d44768829057a 0x543dd88d91106 0xae001813b06b6)) (q (w 0xa40158015021d 0x560038025006e 0x204a012c0030701 0x77400a4029829a) (w 0x22840e288868057 0xd4c001807d029a 0x960158015004a 0xc01283530475))))) (q (q (q (q (w 0xd4c0104025802a 0x540018025122a 0x87c00287cc8043 0x2e40ee89e500fa) (w 0xc00a83530276 0x221c44484ee804b 0x16ac09d813f1282 0x2e4012835303ba)) (q (w 0x1f400180150042 0x24e41214021802a 0x220c0158353116a 0xc00a80b90042) (w 0xd6c1138022802b 0xaa400a40218276 0x860018021004b 0xd3c145811d05c1))) (q (q (w 0x13c0fb800d0c1e 0x34307878e8057 0x19cc28780be806f 0x34307843d004e) (w 0x2142013c04f03ee 0x147a01dc80d15ae 0xb84052811d020a 0xe3c33985b500ba)) (q (w 0x7dc006860f0006 0xec003804f006e 0xd9c4a3802708d6 0xdc012819f0056) (w 0x1c00a8021009e 0x24ac00ac01500e2 0x1240ec833e8043 0x21944408827057a)))) (q (q (q (w 0x7640264025802a 0x1edc012889b06fe 0x220441382bd11aa 0xcf4012c01510ca) (w 0x226a013c0150092 0x841be893113ca 0x5401380250092 0x8600a80490552)) (q (w 0x5443280eb1101 0x5240d5402586a6 0x1edc43280771136 0x24c4495888111aa) (w 0xc48980251166 0x250444d4027802a 0xf9401dc5ab00fa 0x14498892b004e))) (q (q (w 0xc48980251166 0xec4984025802a 0x4740d8402787ca 0x29457b8947020a) (w 0x1c433988b30056 0xc1c782a9033e 0xdc006860f002a 0x1c0128021009e)) (q (w 0x38c281818a800f 0xb9c531802f03fe 0x224c3ec82bf05ca 0x1e9c48a885d103e) (w 0x5648a8c8b118a 0x24b409a80d51051 0x3b415f8b3505d2 0x236443387e3113a))))))))) (q (q (q (q (q (q (w 0x72010cc170f76 0xc00a401d8682 0x187400e8021003a 0x1f145538810802b) (w 0x7615184c90002 0x219c4068d6b0001 0x861a080110006 0xc53184f70efd)) (q (w 0x2f1200ec003003a 0x52c4e68d2909ee 0x27dc10381ff15a6 0x3b415f882900ce) (w 0x24541e5889d11da 0x441a08021003a 0x54001800705f6 0xa445158416803b))) (q (q (w 0xc44f5807b022e 0x2294409832500ce 0x3b40a48957110e 0x214420988a10f22) (w 0x18cc00e813b116a 0x5400182a3000e 0xe341a08000802b 0x44001880d15da)) (q (w 0xafc1a08caa803b 0x132400880030036 0x1e4c1394011875a 0x7200dc003015a) (w 0x6c05d83310516 0x6e1408857101a 0x2c00b8cfb0ee9 0x6c0018b19015a)))) (q (q (q (w 0x2b400880988017 0x54001801b0016 0x2c8c056400b800e 0x219c496882911da) (w 0x1f12005c00b0fc6 0x45c118401180de 0x28c4f581a90002 0x7c01a80ed13f2)) (q (w 0x1dd40a940018276 0x2c6419280110002 0x54003803f06b6 0x2c09d801f0396) (w 0xae449640018006 0x218c4f2884e8017 0x1e4005401590ce 0x41a080ad002a))) (q (q (w 0x9bc0dd400b800e 0x188c20686ef0e0a 0x31ac5b3809f030a 0x215c00ac3b11636) (w 0x2034429813f05f6 0xd6c00180391a6e 0xc09d886710a2 0x3ec0b6853e802f)) (q (w 0x7840d588110c7e 0x1bac342820b1182 0x17e42b283930df2 0x6e54188150c46) (w 0x54c01981ab1111 0x20540a4401b8036 0x2d9c04f801b0402 0x2ce200dcbcb18d6))))) (q (q (q (q (w 0x1c040dd808b0162 0x61468586ab0de6 0x81c0ff8ba11506 0x20a415583bf076e) (w 0x17400d87bb11b2 0xbec00b801306b6 0xc005813b027e 0x2b4a000c0070002)) (q (w 0x13f4386812101ca 0x1b7c15383ff169e 0x279416582410b56 0x19c11a8bdd03ba) (w 0x1e4431c8029007e 0x4ec0e584131142 0xbec00182a306a6 0x2e30e8001000e))) (q (q (w 0x8b455988fb06c9 0x5343b986af0252 0x358c1a9807d0422 0x2c18d81070206) (w 0x416786170006 0xddc11a400b800e 0x14040438a6f07a2 0xc0e580138276)) (q (w 0xd8a00bc00106a6 0x1714443821d02fa 0xb2c3c389e5047a 0x18cc3e781dd00ce) (w 0xc0088235007e 0x1f4400a401b800e 0xfc00d80050556 0x72c0088017046a)))) (q (q (q (w 0xbec00183530276 0x2e0058001000e 0xc00083530025 0x7744f2821e8023) (w 0x4fc0088235077e 0x40c6b181fb0012 0x430b80070016 0x2e8411a40118006)) (q (w 0x1ea40948ab306ce 0x241088011116a 0x41c0818d6306a6 0x185c001800b0636) (w 0x60038001059e 0x29401180078552 0x2004c0030002 0x89c02e400b8186))) (q (q (w 0x46001835b0276 0x2b5c1b5836d0779 0x67c339884f0b42 0xe3c00c8227009e) (w 0x203442b802d053a 0x34307878510a2 0xb402e40138276 0x206200ac003000e)) (q (w 0x80449b8bcb028e 0x168402e8cc9076e 0xe3c008804f0ce6 0x183c009835b002a) (w 0x4fc0018001001a 0x1c400580070012 0x1e00780018002 0x67c00340098186)))))) (q (w 0x441388650ace 0x261a980078012 0x22cc00280271255 0x1c00189130012) (w 0x40038b1d0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h58 h64 h84 h94 h100 h116 h120 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373496 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3973 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z869,(R u37 Z1875 37),(R u121 Z2935 121)⟩,⟨⟨Z291,(R Z4047 u124 124),Z291,Z291⟩,(R u7 Z1146 7),(R u121 Z2096 121),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z477,(R Z4126 u124 124),Z477,Z477⟩,(R (R Z1362 u28 28) u155 155),Z2341,Z3500⟩,⟨(R u7 Z707 7),Z1568,(R u116 (R u115 Z2630 115) 116),Z3901⟩⟩,⟨⟨⟨Z35,(R Z3991 u84 84),Z35,Z35⟩,Z919,(R u101 (R Z1904 u69 69) 101),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z327 71),Z4065,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1195,Z2148,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z509,Z4146,Z509,Z509⟩,(R (R Z1442 u84 84) u124 124),Z2371,Z3641⟩,⟨(R u71 Z746 71),Z1594,Z2753,Z3918⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1023,Z1958,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z365 71),Z4083,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1244 57),Z2217,Z3359⟩,⟨Z547,(R u94 Z1529 94),Z2409,Z3742⟩,⟨Z788,Z1659,Z2799,Z3938⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,Z1080,Z2030,Z3166⟩,⟨⟨Z440,(R Z4103 u100 100),Z440,Z440⟩,Z1282,(R u37 Z2285 37),Z3425⟩,⟨Z595,(R u94 Z1545 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩,⟨(R u1 Z817 1),(R Z1760 u100 100),(R (R Z2883 u64 64) u184 184),(R Z3957 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3979 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,Z881,(R u37 Z1882 37),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),(R u121 Z2109 121),Z3246⟩,⟨⟨Z481,Z4130,Z481,Z481⟩,(R (R Z1366 u28 28) u155 155),(R Z2353 u14 14),Z3519⟩,⟨(R u7 Z716 7),Z1574,(R u37 Z2703 37),Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3997 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,(R u37 Z1908 37),(R Z3024 u51 51)⟩,⟨⟨(R u71 Z332 71),Z4069,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1199,Z2165,Z3318⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R (R Z1468 u30 30) u157 157),Z2376,Z3649⟩,⟨Z758,Z1600,Z2767,Z3922⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),(R u57 Z3124 57)⟩,⟨⟨Z387,Z4087,Z387,Z387⟩,(R u57 Z1251 57),Z2221,Z3380⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u94 Z1533 94),Z2418,Z3749⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),Z2815,Z3942⟩⟩,⟨⟨⟨Z162,Z4033,Z162,Z162⟩,(R (R Z1098 u30 30) u150 150),Z2052,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z454,(R (R Z4110 u100 100) u120 120),Z454,Z454⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3445⟩,⟨Z599,Z1554,Z2482,Z3824⟩,⟨(R u1 Z827 1),(R Z1813 u100 100),(R u57 Z2920 57),(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3983 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z899 114),(R u101 Z1890 101),(R u121 Z2978 121)⟩,⟨⟨(R u7 Z312 7),Z4055,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1182,Z2135,Z3260⟩,⟨⟨Z485,(R Z4136 u120 120),Z485,Z485⟩,Z1390,Z2359,Z3545⟩,⟨(R u7 Z723 7),Z1583,(R u37 Z2712 37),Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4001,(R u1 Z44 1),(R u1 Z44 1)⟩,Z971,(R u37 Z1914 37),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u7 Z339 7),(R Z4075 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1203,Z2169,Z3323⟩,⟨⟨Z529,(R Z4165 u124 124),Z529,Z529⟩,(R (R Z1472 u30 30) u157 157),Z2388,Z3665⟩,⟨Z775,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2776 u50 50),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4019,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z398 1),(R Z4095 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1268 121),Z2256,Z3386⟩,⟨Z573,(R u94 Z1537 94),Z2432,Z3756⟩,⟨Z800,Z1712,(R u115 Z2850 115),Z3946⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4037,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1125,(R u57 Z2067 57),(R u94 Z3204 94)⟩,⟨⟨(R Z462 u14 14),Z4114,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u94 Z1319 94),(R u101 Z2320 101),Z3470⟩,⟨Z635,Z1558,Z2486,Z3866⟩,⟨(R u65 Z843 65),Z1831,(R u57 Z2925 57),(R Z3965 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3987 u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u114 Z910 114),(R u101 Z1896 101),(R u121 Z2982 121)⟩,⟨⟨(R u71 Z319 71),(R Z4061 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1189,(R (R Z2142 u58 58) u170 170),Z3293⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,Z1421,Z2367,Z3613⟩,⟨(R u71 Z739 71),Z1588,(R u101 Z2729 101),Z3914⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4005 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z343 7),(R Z4079 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1233 u84 84) u120 120),(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨Z541,(R u94 Z1479 94),Z2398,Z3689⟩,⟨(R Z779 u14 14),(R u94 Z1633 94),Z2788,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1073 u69 69),Z2025,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z421 65),Z4099,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1276 121),(R (R Z2275 u100 100) u124 124),Z3415⟩,⟨Z582,(R u94 Z1541 94),Z2450,Z3773⟩,⟨Z804,(R Z1737 u50 50),Z2875,Z3951⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z3230⟩,⟨⟨Z470,Z4118,Z470,Z470⟩,Z1338,Z2330,Z3488⟩,⟨(R u94 Z686 94),Z1563,(R u116 (R u114 Z2583 114) 116),(R Z3897 u14 14)⟩,⟨(R Z859 u113 113),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2930 121),(R Z3969 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3976 u14 14) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,Z875,(R u37 Z1876 37),(R u121 Z2937 121)⟩,⟨⟨(R Z295 u69 69),Z4048,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z478,(R Z4127 u124 124),Z478,Z478⟩,(R (R Z1363 u28 28) u155 155),Z2343,Z3501⟩,⟨(R u7 Z710 7),Z1569,(R u115 Z2639 115),Z3902⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3992 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,Z1905,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z328 71),Z4066,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1196,Z2154,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z512,(R Z4149 u120 120),Z512,Z512⟩,(R (R Z1445 u84 84) u124 124),Z2372,Z3644⟩,⟨(R u71 Z748 71),Z1595,Z2755,Z3919⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u37 (R u7 Z1962 7) 37),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z366 71),Z4084,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1245 57),Z2218,Z3372⟩,⟨Z548,(R u94 Z1530 94),Z2411,Z3743⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),(R Z2803 u120 120),(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z158,(R Z4030 u120 120),Z158,Z158⟩,Z1083,Z2031,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z443,(R Z4105 u100 100),Z443,Z443⟩,Z1288,(R u37 Z2290 37),Z3427⟩,⟨Z596,(R u94 Z1546 94),Z2464,Z3820⟩,⟨(R u1 Z819 1),Z1765,(R (R (R Z2884 u52 52) u64 64) u184 184),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3980 u84 84),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z887 u50 50),(R u37 Z1885 37),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z305 7),Z4052,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),Z2112,Z3253⟩,⟨⟨Z482,Z4131,Z482,Z482⟩,Z1372,(R Z2354 u14 14),Z3521⟩,⟨(R u7 Z719 7),Z1577,(R u37 Z2706 37),Z3906⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u115 Z958 115),(R u37 Z1910 37),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4070,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1200,Z2166,Z3319⟩,⟨⟨Z523,(R (R Z4162 u120 120) u124 124),Z523,Z523⟩,(R (R Z1469 u30 30) u157 157),Z2382,Z3651⟩,⟨Z764,Z1603,Z2768,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1050,(R u101 (R u71 Z1988 71) 101),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),Z2222,Z3382⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u94 Z1534 94),Z2420,Z3752⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R Z2829 u51 51),Z3943⟩⟩,⟨⟨⟨Z163,Z4034,Z163,Z163⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2060 u100 100) u120 120),(R u94 Z3188 94)⟩,⟨⟨Z455,(R (R Z4111 u100 100) u124 124),Z455,Z455⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3446⟩,⟨Z618,Z1555,Z2483,Z3825⟩,⟨(R u1 Z830 1),Z1819,(R u57 Z2921 57),(R Z3962 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,(R u101 Z1891 101),(R u121 Z2979 121)⟩,⟨⟨(R u7 Z315 7),Z4056,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1183,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3261⟩,⟨⟨Z486,(R Z4137 u124 124),Z486,Z486⟩,Z1391,Z2361,Z3608⟩,⟨(R u7 Z725 7),Z1584,(R u37 Z2714 37),Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,Z973,(R u37 Z1915 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u7 Z340 7),(R Z4076 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1205,Z2170,Z3324⟩,⟨⟨Z535,(R Z4166 u124 124),Z535,Z535⟩,(R Z1473 u157 157),Z2389,Z3666⟩,⟨Z776,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2778 u50 50),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4020,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,Z2011,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z401 1),(R Z4096 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u121 Z1270 121),Z2262,Z3388⟩,⟨Z575,(R u94 Z1538 94),Z2434,Z3757⟩,⟨Z801,Z1723,(R Z2856 u120 120),Z3947⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4038 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1129,(R u57 Z2070 57),Z3205⟩,⟨⟨(R Z465 u14 14),Z4115,(R Z465 u14 14),(R Z465 u14 14)⟩,Z1322,(R u101 Z2322 101),Z3471⟩,⟨(R Z647 u69 69),Z1559,Z2487,Z3868⟩,⟨(R u65 Z845 65),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2926 57),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3988 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z911 u84 84),(R u101 Z1898 101),Z2999⟩,⟨⟨(R u71 Z320 71),(R Z4062 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3294⟩,⟨⟨Z499,(R Z4143 u120 120),Z499,Z499⟩,Z1423,Z2368,Z3632⟩,⟨(R u71 Z740 71),Z1589,(R u101 Z2736 101),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z344 7),(R Z4080 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1235,(R (R Z2195 u44 44) u171 171),Z3351⟩,⟨Z544,Z1499,Z2404,Z3690⟩,⟨(R Z780 u14 14),(R u94 Z1636 94),(R u114 Z2796 114),Z3935⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,(R Z1075 u69 69),Z2026,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z424 65),Z4100,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1277 121),Z2276,Z3417⟩,⟨Z588,(R u94 Z1542 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3774⟩,⟨Z808,(R u114 Z1755 114),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3952⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u7 Z1139 7),(R u57 Z2083 57),Z3231⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,Z1341,Z2332,Z3489⟩,⟨(R u94 Z690 94),Z1564,(R u114 (R Z2592 u113 113) 114),(R Z3898 u14 14)⟩,⟨Z864,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2931 121),(R Z3970 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3977 u14 14) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z876,(R u37 Z1879 37),(R u121 Z2938 121)⟩,⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1149 7),(R u121 Z2102 121),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,(R (R Z1364 u28 28) u155 155),Z2346,Z3505⟩,⟨(R u7 Z713 7),Z1571,(R u115 (R Z2646 u113 113) 115),Z3903⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3995 u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z940 u51 51),(R u37 Z1906 37),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z330 71),(R Z4067 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1197,Z2158,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z514,(R Z4150 u124 124),Z514,Z514⟩,(R (R Z1446 u84 84) u124 124),Z2373,Z3645⟩,⟨(R u71 Z749 71),Z1597,Z2757,Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4013 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2219,Z3373⟩,⟨Z551,(R u94 Z1531 94),Z2414,Z3745⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),Z2806,(R Z3940 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4031 u124 124),Z160,Z160⟩,Z1089,Z2033,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z444,(R Z4106 u100 100),Z444,Z444⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3430⟩,⟨Z597,(R u94 Z1550 94),Z2467,Z3821⟩,⟨(R u1 Z821 1),(R Z1788 u51 51),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3981 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z889 u50 50),(R u37 (R Z1888 u5 5) 37),(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u7 Z306 7),(R Z4053 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),Z2117,Z3258⟩,⟨⟨Z483,Z4132,Z483,Z483⟩,Z1388,Z2356,Z3524⟩,⟨(R u7 Z720 7),Z1579,(R u37 Z2708 37),Z3907⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3999,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u115 Z961 115),(R u37 Z1911 37),(R u121 Z3037 121)⟩,⟨⟨Z334,Z4071,Z334,Z334⟩,Z1201,Z2167,Z3321⟩,⟨⟨Z525,(R Z4163 u120 120),Z525,Z525⟩,(R (R Z1470 u30 30) u157 157),Z2383,Z3661⟩,⟨Z765,Z1606,Z2769,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4017,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121)⟩,⟨⟨(R u1 Z392 1),Z4089,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1254 57),Z2250,Z3384⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u94 Z1535 94),Z2427,Z3753⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R Z2832 u51 51),Z3944⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,(R (R Z1101 u30 30) u150 150),(R (R Z2062 u100 100) u120 120),(R u94 Z3193 94)⟩,⟨⟨Z456,(R Z4112 u100 100),Z456,Z456⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u101 Z2316 101),Z3449⟩,⟨(R (R Z621 u5 5) u14 14),Z1556,Z2484,Z3852⟩,⟨(R Z833 u145 145),Z1822,(R u57 Z2922 57),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3985 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u114 Z908 114),(R u101 Z1892 101),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u7 Z316 7),Z4057,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3262⟩,⟨⟨Z487,Z4138,Z487,Z487⟩,Z1392,Z2362,Z3609⟩,⟨(R Z728 u143 143),Z1585,(R u37 Z2716 37),Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4003,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R u101 Z1932 101),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z341 7),Z4077,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1206,(R (R Z2191 u44 44) u171 171),Z3325⟩,⟨⟨Z538,Z4167,Z538,Z538⟩,(R u94 Z1474 94),Z2392,Z3668⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2784 114),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4021,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1070 u69 69),Z2022,(R u121 Z3143 121)⟩,⟨⟨(R Z410 u137 137),(R Z4097 u124 124),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u121 Z1271 121),(R (R Z2270 u100 100) u124 124),Z3390⟩,⟨Z576,(R u94 Z1539 94),Z2435,Z3767⟩,⟨Z802,Z1727,Z2862,(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z263,Z4039,Z263,Z263⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z3211⟩,⟨⟨Z467,Z4116,Z467,Z467⟩,(R u94 Z1325 94),Z2325,Z3472⟩,⟨(R Z649 u69 69),Z1560,(R (R Z2511 u50 50) u51 51),Z3895⟩,⟨(R u65 Z849 65),(R (R Z1841 u52 52) u164 164),(R u57 Z2928 57),(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3989 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,Z917,(R u101 Z1899 101),(R u57 Z3000 57)⟩,⟨⟨(R u71 Z321 71),Z4063,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,Z2145,Z3300⟩,⟨⟨Z500,(R Z4144 u124 124),Z500,Z500⟩,Z1426,Z2369,Z3633⟩,⟨(R u71 Z742 71),Z1590,(R u101 Z2742 101),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨(R Z360 u136 136),Z4081,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u57 Z1239 57),Z2203,Z3352⟩,⟨Z545,(R u94 Z1527 94),Z2406,Z3691⟩,⟨(R Z782 u14 14),(R u94 Z1645 94),(R u114 Z2797 114),Z3936⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,Z1076,Z2028,Z3155⟩,⟨⟨(R u65 Z427 65),Z4101,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1279 121),(R u37 Z2278 37),Z3420⟩,⟨Z593,(R u94 Z1543 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3810⟩,⟨Z811,(R u114 Z1757 114),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3953⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u7 Z1143 7),Z2086,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z473,(R Z4124 u120 120),Z473,Z473⟩,Z1353,Z2335,Z3491⟩,⟨Z700,Z1565,(R u116 (R u115 Z2626 115) 116),(R Z3899 u84 84)⟩,⟨Z865,(R u37 Z1873 37),(R u121 Z2933 121),(R Z3971 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3978 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,Z878,(R u37 Z1880 37),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z303 7),Z4050,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1167 71),(R u121 Z2106 121),Z3240⟩,⟨⟨Z480,Z4129,Z480,Z480⟩,(R (R Z1365 u28 28) u155 155),(R Z2351 u14 14),Z3506⟩,⟨(R u7 Z714 7),Z1572,Z2700,Z3904⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3996 u84 84) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z943 u51 51),(R u37 Z1907 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z331 71),Z4068,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1198,Z2164,Z3317⟩,⟨⟨Z519,Z4151,Z519,Z519⟩,Z1447,Z2374,Z3647⟩,⟨(R u71 Z751 71),Z1598,Z2762,Z3921⟩⟩,⟨⟨⟨Z87,(R Z4014 u124 124),Z87,Z87⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z369 71),Z4086,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1250 57),Z2220,Z3375⟩,⟨Z557,(R u94 Z1532 94),Z2415,Z3746⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),Z2808,Z3941⟩⟩,⟨⟨⟨Z161,Z4032,Z161,Z161⟩,(R (R Z1097 u30 30) u150 150),Z2035,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z450,(R Z4107 u100 100),Z450,Z450⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2304 101),Z3443⟩,⟨Z598,Z1553,Z2468,Z3823⟩,⟨(R u1 Z823 1),(R Z1791 u51 51),(R u57 Z2919 57),(R (R Z3960 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3982 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z897 114),(R u101 Z1889 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u7 Z311 7),Z4054,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1175 71),Z2124,Z3259⟩,⟨⟨Z484,Z4133,Z484,Z484⟩,Z1389,Z2358,Z3525⟩,⟨(R u7 Z722 7),Z1580,(R u37 Z2710 37),Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z964 u84 84),(R u37 Z1913 37),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z336 7),Z4072,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1202,Z2168,Z3322⟩,⟨⟨Z526,(R Z4164 u120 120),Z526,Z526⟩,(R (R Z1471 u30 30) u157 157),Z2385,Z3663⟩,⟨Z768,Z1614,Z2773,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4018,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z396 1),Z4090,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 Z1265 121),Z2253,Z3385⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1536 94),Z2430,Z3754⟩,⟨Z799,(R u101 (R u65 Z1703 65) 101),(R u115 Z2843 115),Z3945⟩⟩,⟨⟨⟨Z178,Z4036,Z178,Z178⟩,(R (R Z1102 u30 30) u150 150),Z2064,(R u94 Z3200 94)⟩,⟨⟨Z460,(R Z4113 u100 100),Z460,Z460⟩,(R u94 Z1315 94),(R u101 Z2317 101),Z3469⟩,⟨Z631,Z1557,Z2485,Z3854⟩,⟨(R u65 Z840 65),Z1825,(R u57 Z2924 57),(R Z3964 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3986 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u114 Z909 114),(R u101 Z1895 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4058,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3263⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,Z1393,Z2366,Z3610⟩,⟨(R u71 Z736 71),Z1586,(R u37 Z2719 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4004,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1936 101),Z3105⟩,⟨⟨(R u7 Z342 7),Z4078,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨Z540,(R u94 Z1475 94),Z2394,Z3670⟩,⟨Z778,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u114 Z2786 114),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1072 u69 69),Z2023,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z415 65),(R Z4098 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1274 121),(R (R Z2274 u100 100) u124 124),Z3412⟩,⟨Z579,(R u94 Z1540 94),Z2439,Z3769⟩,⟨Z803,(R Z1735 u50 50),Z2863,Z3949⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4040,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1135 7),(R u57 Z2076 57),Z3226⟩,⟨⟨Z469,Z4117,Z469,Z469⟩,(R u94 Z1331 94),Z2329,Z3475⟩,⟨(R Z651 u69 69),Z1562,(R u116 (R u114 Z2579 114) 116),Z3896⟩,⟨(R u65 Z854 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z3968 u14 14) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3990 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z918,(R u101 Z1901 101),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z322 71),Z4064,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1194,Z2147,Z3306⟩,⟨⟨Z503,Z4145,Z503,Z503⟩,Z1432,Z2370,Z3635⟩,⟨(R u71 Z745 71),Z1592,(R Z2748 u113 113),Z3917⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z1957,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z364 71),Z4082,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1242 57),Z2207,Z3353⟩,⟨Z546,(R u94 Z1528 94),Z2408,Z3706⟩,⟨Z785,Z1657,(R u114 Z2798 114),Z3937⟩⟩,⟨⟨⟨Z156,Z4026,Z156,Z156⟩,Z1077,Z2029,Z3158⟩,⟨⟨Z436,Z4102,Z436,Z436⟩,(R u121 Z1280 121),(R u37 Z2281 37),Z3424⟩,⟨Z594,(R u94 Z1544 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3811⟩,⟨(R u1 Z814 1),(R u114 Z1758 114),(R (R Z2882 u52 52) u184 184),(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z290,(R Z4046 u120 120),Z290,Z290⟩,(R u7 Z1145 7),(R u121 Z2093 121),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z476,(R Z4125 u120 120),Z476,Z476⟩,Z1358,Z2340,Z3495⟩,⟨Z705,Z1566,(R u116 (R u115 Z2627 115) 116),(R Z3900 u84 84)⟩,⟨Z866,(R u37 Z1874 37),(R u121 Z2934 121),(R Z3972 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
