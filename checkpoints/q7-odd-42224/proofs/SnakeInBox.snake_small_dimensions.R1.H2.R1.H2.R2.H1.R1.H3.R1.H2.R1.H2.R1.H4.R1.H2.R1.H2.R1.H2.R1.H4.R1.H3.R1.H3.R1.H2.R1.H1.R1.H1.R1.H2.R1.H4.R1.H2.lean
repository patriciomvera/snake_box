import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2465584 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659287601196) (lf 155653) (lf 155653)) (lf 35737416605737) (lf 123709622509721) (lf 2056371)) (node (node (lf 5436219409) (lf 14227767375) (lf 5436219409) (lf 5436219409)) (lf 549473243359494186) (lf 105785658223678075989245982) (lf 2072813)) (node (lf 50579682598924) (lf 1859779) (lf 1908841) (lf 3211591)) (node (lf 30239724216359) (lf 1712209) (lf 139104127590605) (lf 16107044871))) (node (node (node (lf 37384200716293) (lf 125356540198966) (lf 37384200716293) (lf 37384200716293)) (lf 132503030833297) (lf 8255152219) (lf 7986798647)) (node (node (lf 14295474323) (lf 117661971955796) (lf 14295474323) (lf 14295474323)) (lf 138551351410844) (lf 436900847076114464) (lf 2089201)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 16175145189) (lf 3211615)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 140203907735783) (lf 116558433779736))) (node (node (node (lf 10268844169) (lf 138550948364346) (lf 10268844169) (lf 10268844169)) (lf 12550824083) (lf 68725718605853) (lf 2007273)) (node (node (lf 100615985504407) (lf 138553498501216) (lf 100615985504407) (lf 100615985504407)) (lf 69823216672799) (lf 15369789603) (lf 3326211)) (node (lf 53330676293657) (lf 1925325) (lf 4501501009324950700074) (lf 3187075)) (node (lf 10994736874783114616866) (lf 14832804051) (lf 508967238281003056) (lf 13892812828))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 9076653869361651925142) (lf 123709890928845) (lf 114248139091603012690067514)) (node (lf 48380189523976) (lf 35738289045536) (lf 61029808365607) (lf 3277079)) (node (lf 1368227) (lf 7315496973) (lf 62129722662957) (lf 1597447)) (node (lf 4228243495) (lf 8191327264458147414166) (lf 1007667) (lf 13892911144)))) (node (node (node (node (lf 286739) (lf 131952938975276) (lf 286739) (lf 286739)) (lf 62126769446957) (lf 15101272277) (lf 9224480056518695862450)) (node (node (lf 14027202705) (lf 15033172047) (lf 14027202705) (lf 14027202705)) (lf 12953542829) (lf 140202699579551) (lf 69826438225983)) (node (lf 2214846491) (lf 55531042021381) (lf 62129454227497) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 12396716465226540220432) (lf 1957999) (lf 17046683655))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 8855301943827497320592) (lf 4501428942933745877018) (lf 2023655)) (node (node (lf 14228357266) (lf 131955623329876) (lf 14228357266) (lf 14228357266)) (lf 35738356244511) (lf 15101305041) (lf 2072801)) (node (lf 1318945) (lf 15637995657) (lf 1974505) (lf 3309923)) (node (lf 57727112241161) (lf 14698602707) (lf 9372026984762365821102) (lf 126454038577176))) (node (node (node (lf 24740957888517) (lf 12885549120) (lf 24740957888517) (lf 24740957888517)) (lf 65425170161687) (lf 68725987057741) (lf 1777849)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372719) (lf 1876069) (lf 3227913)) (node (lf 106113677910169) (lf 1925315) (lf 16040943787) (lf 10201653272)) (node (lf 1417261) (lf 9003002018649834406084) (lf 16175194349) (lf 125354795368476))) (node (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 106115288719529) (lf 121510330736797) (lf 17114816699)) (node (lf 7969822190145161576584) (lf 12953575585) (lf 4353900032388126785574) (lf 3178785)) (node (lf 15235113123) (lf 14832738501) (lf 68726792429645) (lf 1105999)) (node (lf 16040468655) (lf 9076798001593970114710) (lf 549504032302579762) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 105565330604086) (lf 1335431) (lf 1335431)) (lf 62125695639569) (lf 14564368537) (lf 16980549861)) (node (node (lf 1269907) (lf 15435874383) (lf 1269907) (lf 1269907)) (lf 16980074669) (lf 1843297) (lf 572024230268092478)) (node (lf 2080595991) (lf 15369609413) (lf 15638257893) (lf 3342667)) (node (lf 100617059377319) (lf 15101206673) (lf 62129856897071) (lf 94568200896536))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 417827) (lf 14832853147) (lf 17114783959)) (node (node (lf 47830836387863) (lf 125358687682646) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956087) (lf 6913040483) (lf 1843393)) (node (lf 53330676293663) (lf 1044953874094915720) (lf 1925227) (lf 3309933)) (node (lf 468400752277372936) (lf 51133264076869) (lf 62129856946257) (lf 92369446043676))) (node (node (node (lf 9887797121270329483268) (lf 123158187999296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 531454995955236886) (lf 51132995575837) (lf 8389615723)) (node (node (lf 7896026205551422750854) (lf 139653412798566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200551866551) (lf 59380406698052) (lf 3162383)) (node (lf 123705863938201) (lf 6241787981) (lf 62129722712165) (lf 11275395112)) (node (lf 1417387) (lf 52232641372183) (lf 16174948529) (lf 139648446742556))) (node (node (node (lf 1140957193) (lf 15435874371) (lf 1140957193) (lf 1140957193)) (lf 12416639145) (lf 69825498701915) (lf 68727732019293)) (node (lf 10404369013426501148690) (lf 12953526433) (lf 131407143526599) (lf 3309867)) (node (lf 15369347241) (lf 663631) (lf 110016824881924623630434348) (lf 14362001415)) (node (lf 16040452263) (lf 53332287348761) (lf 2007251) (lf 139649252048936)))) (node (node (node (node (lf 106663500726406) (lf 13893025846) (lf 106663500726406) (lf 106663500726406)) (lf 106114751783081) (lf 1777817) (lf 8523800679)) (node (node (lf 14161207443) (lf 16912449615) (lf 14161207443) (lf 14161207443)) (lf 16980123805) (lf 53332555735073) (lf 17114718399)) (node (lf 6375596055) (lf 1630279) (lf 1908967) (lf 3342673)) (node (lf 127005338427555) (lf 5839167571) (lf 110620845065368920025317422) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 123157785346106) (lf 22541666230281) (lf 22541666230281)) (lf 12550856883) (lf 53332555817045) (lf 16577650871)) (node (node (lf 84023517438318590189256710) (lf 139652339056726) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705591) (lf 6913024035) (lf 3195139)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 7449960547) (lf 3342703)) (node (lf 8560118009301034123400) (lf 50583239802948) (lf 62129856716849) (lf 105563585773596))) (node (node (node (lf 9961593105864873607174) (lf 138551351017536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015777091735) (lf 105181121531399715726917660) (lf 8523833435)) (node (lf 48930482233353) (lf 1581121) (lf 9003074085041039229124) (lf 3293455)) (node (lf 8265006124671624773776) (lf 7315497029) (lf 59930565189677) (lf 12482723847)) (node (lf 4228259887) (lf 4353854988144777674774) (lf 974931) (lf 105564391079976))) (node (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (lf 12953526425) (lf 69825364451415) (lf 68727664902236)) (node (lf 1286173) (lf 811075) (lf 8781695141208057757862) (lf 3350935)) (node (lf 15302230184) (lf 1712335) (lf 130307900350637) (lf 15301640199)) (node (lf 35737416622125) (lf 14564384981) (lf 2023635) (lf 11543273516))))) (node (node (node (node (node (lf 286725) (lf 123156845821996) (lf 286725) (lf 286725)) (lf 26941055115281) (lf 1777879) (lf 1859795)) (node (node (lf 14026940553) (lf 14228774996) (lf 14026940553) (lf 14026940553)) (lf 549473243359494170) (lf 123710025195735) (lf 2072797)) (node (lf 1286299) (lf 1613893) (lf 62129454243941) (lf 3227975)) (node (lf 56628003282983) (lf 62128917192781) (lf 139104127590573) (lf 16107233392))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 6241869851) (lf 7986667575)) (node (node (lf 14295474329) (lf 123159530176596) (lf 14295474329) (lf 14295474329)) (lf 1564735) (lf 436900846807679008) (lf 2089185)) (node (lf 12819095703) (lf 14027382981) (lf 1908965) (lf 3277151)) (node (lf 8486322024707295297670) (lf 14430150867) (lf 132507192058031) (lf 117657945423896))) (node (node (node (lf 11342585993) (lf 139650460008506) (lf 11342585993) (lf 11342585993)) (lf 1499191) (lf 53332555767885) (lf 2007225)) (node (node (lf 118208171548823) (lf 139653010145376) (lf 118208171548823) (lf 118208171548823)) (lf 96114251527134608856825886) (lf 15772475619) (lf 3350935)) (node (lf 53330676293649) (lf 1794255) (lf 16040960235) (lf 3219847)) (node (lf 10994736881380318601250) (lf 14295916741) (lf 508967238280806448) (lf 116558702215196))) (node (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 9076626847213796245654) (lf 139103322218709) (lf 16980598971)) (node (lf 396334361072549896) (lf 4362469408) (lf 61029808136231) (lf 3195163)) (node (lf 1400995) (lf 14027432133) (lf 68727060930637) (lf 1105987)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 811091) (lf 116559507521576)))) (node (node (node (node (lf 548899) (lf 138550008840236) (lf 548899) (lf 548899)) (lf 62125695672337) (lf 15101272277) (lf 2072821)) (node (node (lf 7674638256168252833928) (lf 15034081376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953542813) (lf 8265145767599913156766) (lf 572024230805094494)) (node (lf 2214846487) (lf 11953868503918561476612) (lf 1621357445551800420) (lf 3244363)) (node (lf 88859811120685952352403462) (lf 15101206733) (lf 62129856929895) (lf 17046757502))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 1466419) (lf 14967087323) (lf 2023639)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 69823350956091) (lf 15101206689) (lf 2072769)) (node (lf 35736342749213) (lf 1044953874766020804) (lf 16175145129) (lf 3178857)) (node (lf 26391030841352) (lf 14430134419) (lf 9372022478413690945710) (lf 131951596797976))) (node (node (node (lf 42334217674757) (lf 13893107776) (lf 42334217674757) (lf 42334217674757)) (lf 279253416822489110) (lf 53332555702301) (lf 1108019664322756792)) (node (node (lf 118209782210711) (lf 139653278580836) (lf 118209782210711) (lf 118209782210711)) (lf 106115691372703) (lf 486445941139456068) (lf 3178765)) (node (lf 123705863954585) (lf 1925339) (lf 15772442795) (lf 10469212167)) (node (lf 26391299309580) (lf 1761367) (lf 16175194321) (lf 126454307012636))) (node (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 106115288719513) (lf 139103053717661) (lf 16846250171)) (node (lf 50029725442067) (lf 1581241) (lf 4353927054535982366758) (lf 3211559)) (node (lf 11611218083) (lf 15906480325) (lf 68726792429613) (lf 1695879)) (node (lf 11745452199) (lf 1777753) (lf 2023669) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 1843417) (lf 16980549845)) (node (node (lf 1466515) (lf 15436734566) (lf 1466515) (lf 1466515)) (lf 16980074653) (lf 53332690051105) (lf 572022031244836926)) (node (lf 4228112411) (lf 15369674949) (lf 128108608659625) (lf 3178833)) (node (lf 127005338443943) (lf 16174948497) (lf 69826572574767) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 417811) (lf 14967070875) (lf 17114783927)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956079) (lf 7181475939) (lf 1144052859925168320)) (node (lf 35736342732825) (lf 1044953874766020744) (lf 7449976939) (lf 3211631)) (node (lf 57177826205704) (lf 414379549934633028) (lf 62129856946225) (lf 94568469331996))) (node (node (node (lf 9887797121271134814221) (lf 125357211287616) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 531458844581478422) (lf 68725718556701) (lf 8389615707)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 140200551833775) (lf 59380608049220) (lf 3211535)) (node (lf 106113677861009) (lf 7315529805) (lf 68727060930667) (lf 11543085063)) (node (lf 1941677) (lf 4353854988144777773126) (lf 8892402629997261095088) (lf 94569274638376))) (node (node (node (lf 2214731789) (lf 15436636262) (lf 2214731789) (lf 2214731789)) (lf 12416639129) (lf 69825498701911) (lf 68727664902236)) (node (lf 102815008792731) (lf 565315) (lf 131407143297191) (lf 3178801)) (node (lf 11544101026) (lf 647239) (lf 132507057873125) (lf 14362402902)) (node (lf 16040583343) (lf 53332287332377) (lf 2007219) (lf 100067101294636)))) (node (node (node (node (lf 872488965) (lf 116560447045686) (lf 872488965) (lf 872488965)) (lf 132503030849705) (lf 1794139) (lf 8523800663)) (node (node (lf 14161240211) (lf 16913129596) (lf 14161240211) (lf 14161240211)) (lf 16979959965) (lf 53332287299617) (lf 17114587327)) (node (lf 6375858207) (lf 12027664488512300269574) (lf 15638257833) (lf 3227993)) (node (lf 127005875298467) (lf 6107603027) (lf 110621361578709332567638062) (lf 13087473688))) (node (node (node (lf 9739988966106397196292) (lf 125356808634426) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12282388643) (lf 68725987057755) (lf 2023657)) (node (node (lf 84023517546408279781031942) (lf 125359358771296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 69823216705583) (lf 106993846205060452603936802) (lf 3227907)) (node (lf 53330676293661) (lf 1695949) (lf 8255299691) (lf 3228023)) (node (lf 1400875) (lf 50583441154116) (lf 62129722499121) (lf 10469531676))) (node (node (node (lf 1187975) (lf 139650862661696) (lf 1187975) (lf 1187975)) (lf 101717107859607) (lf 123709890978005) (lf 8523833403)) (node (lf 17593863946248) (lf 35738356162593) (lf 1892455) (lf 3326223)) (node (lf 1335331) (lf 5167947789) (lf 68726792478765) (lf 12483354682)) (node (lf 7449485359) (lf 4353854987594686316566) (lf 974899) (lf 11274838056))) (node (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 12416524441) (lf 69825364418591) (lf 8389492828)) (node (lf 17594132414476) (lf 1614019) (lf 9076843046387410583718) (lf 3178821)) (node (lf 1368103) (lf 1695943) (lf 139104396091621) (lf 15301927012)) (node (lf 35737416622121) (lf 119311441764505) (lf 2023603) (lf 11543371820))))) (node (node (node (node (node (lf 548869) (lf 125355869110316) (lf 548869) (lf 548869)) (lf 62125695672361) (lf 14564384921) (lf 1859763)) (node (node (lf 11879587985) (lf 14362001487) (lf 11879587985) (lf 11879587985)) (lf 549471593488007194) (lf 140202833862871) (lf 2089087)) (node (lf 1810589) (lf 55531042086981) (lf 57731273498665) (lf 3342663)) (node (lf 56628540153895) (lf 62128917192721) (lf 130307497500845) (lf 16912449543))) (node (node (node (lf 73735) (lf 131953610063926) (lf 73735) (lf 73735)) (lf 132504104607913) (lf 8255168603) (lf 13798732086115580952630)) (node (node (lf 10470228114) (lf 125358553464916) (lf 10470228114) (lf 10470228114)) (lf 35738356244535) (lf 436899747296051232) (lf 2089153)) (node (lf 14966579351) (lf 15637995717) (lf 15638241449) (lf 3318163)) (node (lf 1384489) (lf 14698586323) (lf 140203773485287) (lf 123155503644696))) (node (node (node (lf 11342651529) (lf 12885450816) (lf 11342651529) (lf 11342651529)) (lf 34638307581975) (lf 68725987057749) (lf 1908953)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 96114251522628260181950494) (lf 15504007331) (lf 3178761)) (node (lf 87046200935750735069642768) (lf 1925327) (lf 15906726115) (lf 3277179)) (node (lf 129205167038635) (lf 14832836821) (lf 508967238012370992) (lf 117658213859356))) (node (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 9076653869361651826838) (lf 123709890928797) (lf 17114816747)) (node (lf 48380659310600) (lf 1581247) (lf 4353927054535982596166) (lf 3277083)) (node (lf 11476983971) (lf 14832771277) (lf 68727060930605) (lf 1597575)) (node (lf 7449600047) (lf 9076770979996205891734) (lf 811059) (lf 117659019165736)))) (node (node (node (node (lf 9518817198302440767492) (lf 139649520484396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 1777877) (lf 2007269)) (node (node (lf 1812127763) (lf 15301640271) (lf 1812127763) (lf 1812127763)) (lf 16980123835) (lf 9371954918371161129118) (lf 572024230805094462)) (node (lf 4228128799) (lf 11953940561512599404548) (lf 132506789404901) (lf 3260747)) (node (lf 100616656707747) (lf 16174948557) (lf 69826572574827) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 450611) (lf 14832853203) (lf 2023607)) (node (node (lf 30238247673875) (lf 139652204838996) (lf 30238247673875) (lf 30238247673875)) (lf 35738356211759) (lf 8302034753247350751392) (lf 1974497)) (node (lf 35736342749209) (lf 972891882010476680) (lf 16175145129) (lf 3228009)) (node (lf 57177826205734) (lf 14698569875) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 42334217805837) (lf 116561118134336) (lf 42334217805837) (lf 42334217805837)) (lf 531458844581576742) (lf 68725987057693) (lf 2056315)) (node (node (lf 6715326495144419672198) (lf 131956831289446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117047) (lf 59380608049250) (lf 3195149)) (node (lf 88521223381137) (lf 1053962173398220994) (lf 9224444023324234498218) (lf 10470088732)) (node (lf 59376849494058) (lf 48934106488855) (lf 16175194289) (lf 131951865233436))) (node (node (node (lf 927837191354318982) (lf 15301640259) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953526455) (lf 1826911) (lf 16846119099)) (node (lf 50031738724379) (lf 1581233) (lf 4353927053985891008550) (lf 3227943)) (node (lf 15369314467) (lf 15906611405) (lf 68726792233005) (lf 14227767303)) (node (lf 16040452267) (lf 53332287348821) (lf 2056437) (lf 131952670539816)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 91882494582086001678942224) (lf 15101272217) (lf 16443547861)) (node (node (lf 1728659) (lf 16107044943) (lf 1728659) (lf 1728659)) (lf 12953428125) (lf 53332689952801) (lf 17114816751)) (node (lf 6375596059) (lf 125908377247941) (lf 16175145191) (lf 3211601)) (node (lf 127005875314855) (lf 8855446076609906966672) (lf 69826438324327) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 9224371956933029675162) (lf 16577781975)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956063) (lf 6778806307) (lf 3162371)) (node (lf 53328528777241) (lf 1044953874766004360) (lf 8255283307) (lf 3285391)) (node (lf 12416524455) (lf 50583441154130) (lf 62129856913489) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 101717107957927) (lf 68725718491165) (lf 8389615675)) (node (node (lf 18143619768329) (lf 139654083887216) (lf 18143619768329) (lf 18143619768329)) (lf 140200551833759) (lf 15369789637) (lf 3244303)) (node (lf 123705863905425) (lf 5436448781) (lf 62129722712109) (lf 12214255623)) (node (lf 1433647) (lf 4353854988144777773078) (lf 1007735) (lf 100066832859176))) (node (node (node (lf 3288473613) (lf 16107044931) (lf 3288473613) (lf 3288473613)) (lf 106115288604825) (lf 53332690001951) (lf 8389607532)) (node (lf 120409073885339) (lf 581699) (lf 9076870068535266394310) (lf 3277119)) (node (lf 15302197410) (lf 778319) (lf 132507057873069) (lf 15033171975)) (node (lf 1450033) (lf 1549291054346977364) (lf 2056439) (lf 102266124582956)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 106114751766697) (lf 6376104027) (lf 8523800631)) (node (node (lf 10537345171) (lf 17046683727) (lf 10537345171) (lf 10537345171)) (lf 138551351525548) (lf 436900847076180048) (lf 9408965512754617893054)) (node (lf 12819112095) (lf 12027736546106338197510) (lf 15638257833) (lf 3277149)) (node (lf 127005875364007) (lf 5704933395) (lf 110621361574202983892762670) (lf 10201194520))) (node (node (node (lf 9740061023700435124228) (lf 126456320278586) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12282388627) (lf 53332555816989) (lf 2023641)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705567) (lf 15504023779) (lf 3252619)) (node (lf 35736342700049) (lf 1679555) (lf 7449960491) (lf 3252619)) (node (lf 58826892337187) (lf 119311307530437) (lf 62129454063665) (lf 13087506460))) (node (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 7010591510958326464662) (lf 139103053766869) (lf 8255266875)) (node (lf 396334361072549896) (lf 4362584112) (lf 61029942616163) (lf 3211543)) (node (lf 2886000675) (lf 7315628109) (lf 68727060930661) (lf 12885426183)) (node (lf 4228243499) (lf 119311441649815) (lf 1007715) (lf 13087604776))) (node (node (node (lf 3288604689) (lf 17046683715) (lf 3288604689) (lf 3288604689)) (lf 864792845495894168) (lf 105784551419033653416149022) (lf 2072827)) (node (lf 50579682598938) (lf 1630403) (lf 9076870068535266164902) (lf 3227973)) (node (lf 30239321546787) (lf 1827023) (lf 132507057823949) (lf 15435874311)) (node (lf 62125695688745) (lf 15101272279) (lf 2056419) (lf 13892943916))))) (node (node (node (node (node (lf 286727) (lf 126455380754476) (lf 286727) (lf 286727)) (lf 35737416605713) (lf 14564384921) (lf 1728691)) (node (node (lf 14027071633) (lf 14362992726) (lf 14027071633) (lf 14027071633)) (lf 9224227823600260169882) (lf 140202699612375) (lf 69826975096895)) (node (lf 1302559) (lf 46734412128261) (lf 62129454243881) (lf 3162443)) (node (lf 56628540203047) (lf 12396644407632502292496) (lf 9298240007368015970476) (lf 16912539772))) (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 132503030800529) (lf 6376087579) (lf 2089207)) (node (node (lf 14228324498) (lf 126458065109076) (lf 14228324498) (lf 14228324498)) (lf 35738356244527) (lf 15101321425) (lf 2072817)) (node (lf 14966841503) (lf 14564253833) (lf 15638241449) (lf 3342687)) (node (lf 57727649128487) (lf 14295916691) (lf 140203773452463) (lf 125354526933016))) (node (node (node (lf 756688309946753158) (lf 13087801408) (lf 756688309946753158) (lf 756688309946753158)) (lf 65425170161703) (lf 53332555767837) (lf 1908921)) (node (node (lf 100615985488019) (lf 131956697071716) (lf 100615985488019) (lf 100615985488019)) (lf 106115691405495) (lf 8634112179769926238370) (lf 3211529)) (node (lf 88521357631641) (lf 1794243) (lf 16846282987) (lf 10200743943)) (node (lf 1053937981860438178) (lf 14832804037) (lf 508966138500743216) (lf 123155772080156))) (node (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 9076653868811560468630) (lf 139103053717709) (lf 17114816731)) (node (lf 101715094462601) (lf 12953575609) (lf 4353927054535982596134) (lf 3326235)) (node (lf 15235080355) (lf 15906513101) (lf 62129722466349) (lf 1695751)) (node (lf 12819243183) (lf 9076798002144061472918) (lf 679987) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 14564368537) (lf 2007253)) (node (node (lf 1237139) (lf 15302516836) (lf 1237139) (lf 1237139)) (lf 12550774941) (lf 9371950412022486253726) (lf 572024230804963390)) (node (lf 6375612447) (lf 14295867589) (lf 15638257893) (lf 3293515)) (node (lf 127004935774371) (lf 16175079633) (lf 69826572574823) (lf 92369177608216))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 483379) (lf 16846135515) (lf 17114783975)) (node (node (lf 30238650343447) (lf 123159664394326) (lf 30238650343447) (lf 30238650343447)) (lf 35738356211743) (lf 1859683) (lf 1974465)) (node (lf 53328528793625) (lf 1044949476048404616) (lf 1908905) (lf 3195245)) (node (lf 57177356419080) (lf 1744981) (lf 62129856946281) (lf 139648178307096))) (node (node (node (lf 9887797112474236461060) (lf 117660629778496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 531458844581576726) (lf 68725718556749) (lf 8523849851)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911309487) (lf 57181383442500) (lf 3326221)) (node (lf 106113677893785) (lf 5436448837) (lf 1941613) (lf 11274616839)) (node (lf 59376849494028) (lf 52232641470487) (lf 16175177937) (lf 138548935098396))) (node (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 101717107875993) (lf 53332690034775) (lf 2072701)) (node (lf 10404368998033204142098) (lf 1581217) (lf 128108608413863) (lf 3195179)) (node (lf 15369347235) (lf 1695823) (lf 110016382146554406048989228) (lf 14228185172)) (node (lf 12819226791) (lf 48934106603545) (lf 2007267) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 12214460470) (lf 1597603) (lf 1597603)) (lf 97318524526761) (lf 15101272217) (lf 2023543)) (node (node (lf 10403111059) (lf 16107823216) (lf 10403111059) (lf 10403111059)) (lf 16980123821) (lf 53332555800609) (lf 17114718431)) (node (lf 4228112407) (lf 1026937276964839618) (lf 132506789404841) (lf 3244369)) (node (lf 100617059360931) (lf 1728595) (lf 69826438291503) (lf 105563317338136))) (node (node (node (lf 22541666164741) (lf 117660227125306) (lf 22541666164741) (lf 22541666164741)) (lf 3691405331) (lf 1810525) (lf 16577781943)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148527) (lf 7181492323) (lf 3187075)) (node (lf 35736342732817) (lf 876621) (lf 7315742763) (lf 3309935)) (node (lf 101716168335497) (lf 48384216547396) (lf 62129856913457) (lf 102265050841116))) (node (node (node (lf 385041) (lf 131954281152576) (lf 385041) (lf 385041)) (lf 105015777091751) (lf 105180088500219139439820828) (lf 8523833451)) (node (node (lf 48930482233367) (lf 139654889193596) (lf 48930482233367) (lf 48930482233367)) (lf 9371810785588751483038) (lf 15906676933) (lf 3260687)) (node (lf 123708011454617) (lf 6241755205) (lf 68726792478821) (lf 12214919222)) (node (lf 3288719399) (lf 4353827965996922093590) (lf 974947) (lf 102265856147496))) (node (node (node (lf 2214731785) (lf 16107724912) (lf 2214731785) (lf 2214731785)) (lf 12953526441) (lf 69825498701855) (lf 8389607516)) (node (lf 981871590655615122) (lf 680003) (lf 9076870068535266394278) (lf 3326271)) (node (lf 15302230178) (lf 909391) (lf 139104127639781) (lf 15033491552)) (node (lf 26941189365801) (lf 14564384981) (lf 2023651) (lf 105564659515436)))) (node (node (node (node (lf 4630618117) (lf 123157516910646) (lf 4630618117) (lf 4630618117)) (lf 97318390276241) (lf 6241869907) (lf 7986798679)) (node (node (lf 14295441555) (lf 17047347326) (lf 14295441555) (lf 14295441555)) (lf 138551351525532) (lf 436900847076180000) (lf 2089213)) (node (lf 10671579287) (lf 15503909063) (lf 16175145189) (lf 3342685)) (node (lf 6715398561535624495238) (lf 6107619411) (lf 132507192090855) (lf 13892780056))) (node (node (node (lf 92919001391241) (lf 131953878499386) (lf 92919001391241) (lf 92919001391241)) (lf 12550824099) (lf 68725718605909) (lf 2023609)) (node (node (lf 118207768879251) (lf 131956428636256) (lf 118207768879251) (lf 118207768879251)) (lf 69823216672815) (lf 15772459235) (lf 3285391)) (node (lf 53328528744465) (lf 1794253) (lf 7181459499) (lf 3277175)) (node (lf 10994520702001000833058) (lf 14564368595) (lf 508967238281003088) (lf 10469629980))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 9076653869361651925158) (lf 121510733455517) (lf 8255135803)) (node (lf 48380659310614) (lf 4362584096) (lf 57731273482311) (lf 3227927)) (node (lf 6644129827) (lf 6241755149) (lf 62129722662989) (lf 12886007872)) (node (lf 7449468971) (lf 9076798002144061571270) (lf 1007699) (lf 11274936360))) (node (node (node (lf 5436088337) (lf 17047249022) (lf 5436088337) (lf 5436088337)) (lf 1531963) (lf 105785658228184424664121374) (lf 16980484317)) (node (lf 414348759850500108) (lf 1728707) (lf 9076870067985174806694) (lf 3342661)) (node (lf 56627600613411) (lf 1958095) (lf 132507057823917) (lf 15436144742)) (node (lf 62126769446959) (lf 15101272279) (lf 2056403) (lf 116559775957036))))))
set_option maxRecDepth 524288 in
private def p2465584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162544c6330cd21a72543c0b304a11ae635c800c950b193c3394a8381920982540c453128529fe236868e94fb087c036473381de0a1202ac04100a91c2619c85990e121d0c3994a7b87c6180c27b4a7988da0f7a53bc6390196098253ac0c507c129ce471806d047200bc018825c91c720cc471447b88f611e448946e980b21b443a086e894e306142c784ea87cf0ae446a43e187c217e41f3499982f6093239ac63513311bd60bd8185136a201a161c2c30dea016236bc7350dad0cbe181838106320cba537c839108611cc41b405587260152536c6770c9e210a18bc2fb062d29ae21b8a4894d30c7c1ef4a67817e0f8a532c37f06f613f2531c9950ced2596130825f01822592530c2a30b121a32216c42d08560f7a1b4c04501d10d961b483650655297e2c488fe85930b2c164806c94bb00c401984fc925f088c49742d585a60b540364a5b87320ed252cc0c501d1295e2b2867a94ab0e641eb4a538ad615944634a518326169c27b4a4f897a13d2526c52109b1292e2ec83b49493193c33b48e38eb601b2417c669105e238a523c5d50ced29161818334948702ac23683e2948315240e34a3f8bd617bc0c985a309ed28f61138a3b808606e24cdc5eb0bde266a51cc39f08de0f4a51bc64f0d1d28ce4288857146e28ca35ac7410d6a003237ec73d0df928de3078963109928d60ca84f70d32097a519c60d10a528c602281b88d931cf43644a2f883214bc0228334926b09a449a4a2d87ca0f9c1d4848c945702cc06d4a2991a218844144a279172188c4144a2587fe0f8a511c6b30c16192a510c655143f113433b47118e220ce250ec399140d286e3258a198a521aca50bc509036528561f980e4942705ec1334a11845a0942506c3a31419283e2fc83c8823b098c13081ef023928361f1832707d1282e05988289413106429780450661281e22283b4940b02bc05686bc94070b8c09987d093fb14ac29289fd11a928060c6891093ff02cc311824e93fb157446549fb826a12924fcc55d0ce91b4e369805893ef12c427249f58282230a4f9c0a3115927c60ca825e93df1aa446149ed8192098a385c70b067127ae09982de93d3111c1da49e7818a0f924f2c52f13c7106432549e18926037a4efc17b03592776138826093b700d40d949d987e6050406f49d784020b8a4eac4cf0bc60eda4e9c20905c527460628260939f0a8c12f49cd82e220324e5c3030775272646a89c78fe2271610782e2938709c43f849c18532216a478c8f109b126fe18884d8937b063412f470d8e3a1afe19c86bf0e190ade0c082b7049926ee05580de937319e447ac5dd0999052e0a588f4936f031413149b5897a18d418f851109f526363148519131926ce2b288e69363009c0148250935f13344d6c5dd0ce926ae28289a9830a06b207bc609050e0e9408f80f6886310c407b46b780b21b4435b8713070d269e02c82c50deb1b5c39a86f4934b167c26184f48907120c1d483de934708b412749a1886e19da4cfc5470c11086e10d806c933b15cc25f84d89337065427d4999863e0f9a042c08503d201b24cbc673132b177c1da47078d6e1c1c19c49938b1e11cc34849918a3a0c824c7c64f0ce9263618f894d0c0613ea4c5c12108661232349c39907a91a4634985d50d2126262ed85e10d1d261e2ee84ce930b11144a045ed8bda17d4325498383e207a40dc49818c3a0ae4127497f872e0f8a4bec31309b125ee384833892f308d4152828292ef163c2e2497588e61a3a4b9c103050d25c6168826092df072c0e78537038525b62138423094125ae0b081b892d311142524967858e09824b2c19100d9258e22289618aba19ea4afc4b109d12576316864a92a300cc4a8495b897a13624acc07705c5255e148883892ab1834325495392660cc4199831107292546305893f0c95253e3348286929b0c7c31a83e49297193c4a4c56b0ce9251e0b28286928b0a8c14349438caa19da4a0c3b90bbe19da49fc6290c560c8249ec18d0476098a49dc01912730bec17e8330926b064449a82c9126f17ec132411d823a01b249ac2c904b924ce1bc837b066524c625884ce925f0864036492d837205840bb492b86660cc41b1831692531134080491989822462493c399076d2496199833106c60e52318c63107c5248e18f84fa8dbb1b74371c7430dc52486291864a8ddf1d0c377486390c6006248fc6ab0fdd247618984d90c060f2248dc76f110601b248cc09f00311056417875b0031055e20a815701d1089611281b8922f228c35188ac89c31384346491581560942489c05906721b4c3a187089223097c1318123019d243e15882dc921b1044325490b87460f92484c4470276127a483c3a70c11241625e851309ed240e239849e920304cc17148ff88da1a2a47ec3a50c1123ee1d183de91f3153c33a48f788a619da47ac15500d923ce11688ee8db70e5c2f446c580b200f436887410d89179631084e70bca0942361c7050117016436186da80ab015404548ef8c4223ba478c303076d23be0c2824c91db050416f48eb875a182235ec00d00b21ae43a186d28d77003435e86ba91d312c426648e78caa19d2472c059042a1b443a086f291c71994333834c91c3145c0ca81b886930d2400c48df830e1644273444b8706112c25248dd887a11bc24f48db86260f2246cc20905b9) (ReplayFast.packedGroup 6 0xcbc10287f70c5a25da4bdc4b10b1e1864575497792a21aac14d8af30f720e6409a897b109d0cbe555865b12a20fcc3558849108a1d7419785010a46214c0d68aa513aa0c1428c88550962163c30c8183099a1a2c2a88ab2865f08bc555865b12a20fcc3558849108a1d7419788530a122a9450b89d5006a0c0c1828977109e0e6430d8ad90bd20ed415d82bd096610e4489497788060cc419a831f070225dc42a432f8c5a25441f98aab0d562adc42783990c3611cc5778a15006a0f4c1db832f09452bce4a886ab053627a43dc4aef92a22aac239861b073208bc32d83f30d562bbc2f4885507a61a2c2578af18632162427a4ab78c5a2aac32d89510d562124422875d0d4e1a7c3548af112f61fdc50a8039157e2154283858f0c322a842e0868b0576155455b497b92a20fcc355829b0f72111c20180df13d225ec24f4af19556196c4a886a70d3e1aa4355862d15de2afc42a4aef8a0e163c30c85c5092a1a2a4fac69f0d52083c4fa8aed95d220e2575c70306361392574c14105c52b9e15982b50d8127d616e82e3055627d2572c65b055625d2571c0ab01c12b8612f826302462b7e04780ce95bb050409987c68197032c24683de93d30fcc4f44adb83de068256cc65b12e92b5e32d8aa095ab17f42ff8ad389f6096c1f24abf8a1e12f455f8403063e26d427a803104b606740cd894d0b520eac1a44ad189ea13ec0f885a8959f0c0c2674acd863e12f44da84f503e205840cf4ac7958e1e52565c43908861c42564c2ab05b92b1e355869f0d4e1e5c3d787ab158b0aac561c20f05b92b062c6870e92eb186c4ba4abf88062ae628c8a22954318642c7868c953f2a7c55087ad1572210255ec6c10e060c724afc621030a14144af4abb916e2786059839907e620544f083b49573216435288d70572187411a89ff11de260412688b711b6233a55bc56715652a8654f8aa10d5620aa55ac51909ed2ace238847712252a9601c813f01c924e607280df007224e2550ca9f15422a9415c8aaa9563104c20188ae955f1a9c45f4aa5846a1aac555861d13fe23bc4c08aa5108d2ab61ce83b495571aac554c69f10b52a9e00b80150e852a9642788db10a92a863558796953f2a7c3d68841054a0b7416f820f0282234c35688c0953f2a8454f879495432a841528a3d05ba083c353880895432a8414d82a513d60b741078aa38d4e1f32550c2a505361e3416f813b0d521e9254dc3e107ca1a5c54d473780b21cdc2cc4a9f8d521a7c3538839108620fc0a082b1153b083c1704a9b8c0613d254cc38312251b7607786dd01712a5e18f84f5152b180c1ef4a8b93fe093412788db106d28f610082dc940b0ae430e82351302253c1264991802e005420a497f802e005439e497b815611b44bf494f8302253a4a8c6ab0d5221424a7c17d127124fe314862b1165236e055817b131921fe30e824c90f718bc2d284f490ef113409d80fc90e707fc2a98912886b19b421a486f8c2a12fc304486b84720b444a74867848208fc1a342338c2a236a118c23104661aea431c4b50bd1217e3f4855d0fd9211e116824c89f313e42fb84fc902b188c51e47bd86f6254200cc78300311e6e3bb87bc8edf1e1c3cd47618e921d823a2c7570e891d0e3af87428e9b1dbc43147418ee61d0239fc77f0e7d1cf63a6873c8e771dec39d472f8f161cba396c7510e591dae1bd8990869b1dac1a646f980461be217ec03305f91f760f98a048ecb0dec49f432186f60c82392c76b0e490c761b9831c86370dcc18d431d85ea0c7218dc2f506350d363b2834c802f005c1a64015802a0d3200cc87700311ef643580188f3721ec00c47618f3600623a2c81500311d0e42380188e83219c00c473f90e6006239ec7bd00311cee43780188e5f21fc00c472d8fba0062392c85f00311be63b08018868f0d1c00c42fd85fa006217fc2ff00310cf619e801885f70bec00c430186020062006c6f900191bde37c86f68dcf1be437346cf8df21b3a19cc7250671016639280588c4b1cf431247298e7a1cb238dc73d0e351bb639e86ec8dbf1cf436f47038e7a1c0a387c74312f51ae63a186b88db31d0c39746cd8e861b32368c7410da119863a286608c4b1cec31246d58e7e189225dc72909750ce6387833880b31b6402c46d18da20162360c6d500b10036360800c940b1a642a185c90b51259613789649273009c502470986ee1c2248cc301123124ae49c892a94a3141447446c5804a1b1251ec3ef1515254617e895091bf188446f452d8a5a28f251fc62f14a128963158a24931b100c4c6499185fa26424c0c2351301062e014818a831300a40c444bb85f212ea2cdc3770b350e261b88388861b0bcc186459986ee16622cec3770b3912061ba848088fb0dd423e447f86ea11fa185c2f3061500f6012803c8077009401d431d80560c7218dc02b06350e1e1b883868177009c05d40b9804e02e228bc517147d2a261688a88810b0dfc042493f85fa24fa023c02d008d0e561bc8394819f00bc06740d1805e0342066c02f0199068601881a0833f00c40cf41a38062068a246c37d091916a61bf85a8898f0c04263448f86fa123a245c37d09150c8617e83208b570dfc2d54a4183da29024c5c37d13152a4e2c784b109cd2a460b8883a951f193c47b4a8d8c6a0c7c27a4a8b873202cc1ea46d78dae)) (q (ReplayFast.packedGroup 6 0x300c600846d0d212ffe4218519107a163c421883905460ac44078519107a18642808c03180211b45ff868a980720f4280831909ca148c258883a98030fac1f088fb018a20d41f9879497ff17742ea8bfe95ff140442188390eb220b4418883714de148c28c852f107620f43eb820f13260ad41598afe97ff139c0bd825f047a08ec20a4a99870a2a6257fc58f0c36171457f83850706244c5fec6590d152f9e421883f107218b4314862b17cd2fee05983f113fe179c1ea4bf99072189c3168843101e2fde15888ec97eb05045f9c3f117d12fc60ee89a697df0c641ec4bd3845a2f4a5f6c4bd17d713ec0b08b9897d302cc06f4be7901e20f441b82b113252f962b085c097c7028c3db4be1958e20e25efc14105c12f7629787d697b7148c41d4bd9881a20d2543ca87106d2f5e05989a297ab177c1db4bd3856223ba5e8c20f13552eee0598bba979f083c4874bcd82760b8a5e5c13501bd2f2625e84fa978f0abc5e2c13105bd2f0e074814d01512f060a08a1491f718ac1fc88fa977f03945dec01d076d23f630e8bba844f183c47e421b844e086a5ddc22d0562093a4b3c23912cd2ee607e81010226014436686d2939f05ec4e74bb786361c0c38546c389ce13940c186c2976b037c521849e97670c6427446c38d860c6a5d8c03701c92ebe11d823d05f52eb6291883b0a3220f45d5c4b10aba14042664ba98d4a1ac44218839088a2e9e327852310762e962ae867896cf15745b34ba39086193c158861d0d1d2e8628c883c973f186c5cec4730d152bc630d83d315e21a2a5cdc56b09992e6631484fb09ea1b9e0f8819e8a6f0a0c0468281050614dc07786e70e212e5e2b28674972b200c14a87c6961718ac5854b9381920eac4a6492787de249a5c8c4450ce52e3e1078900971b0fbc52d4b8b87e60e1409f896897130c7c27a84fb019607c41a585a8970f0ae456c4b8587e6281a5c1c235057223ba5c0c65516f92dfe2f884d896fb111433b4b5b91122d6a5bdc31f115d2d9e1078b670b812db65ac8b6c96f311b451b4b778216046424f410985520b7c084828296eb12cc2654b73916a26d446642b7846a0ada5b8c1ad02f6097a25ac70b096a1aea5b7c74b0f76244a399c5e7073a1cca5b6cb6b122604b415a82de96d707ec15982dc96d318dc262819b09ed2d9e5ac86750cf60b8c16e86510ca6113c09681e512252d9623684ac96c714cc4894b61846a23ba398c2b90d1915be2b783390e612d7e3c4887d12252d763c0887512252d6e3ba886912252d66106894e8e1b04bc05780e288af1c3422b411182220a0a5abc44f0ac619ca5aac37106ea12725a9c9b10ea92d4625a84cc969f27d45948912969b1fec3a987f912252d2e446886d0ef2244a4a7c13d05c5197e126894f049d19762ef865d0cbe0d5c3884b49825a0b7a58acb01162a157c3874b479136005c00a876e968b0a5c3ff4b43912e005c00a8018968302ac1304b3f840a083c3fb4b3d85820afc3694a138546284a560c5c715820e143694b1f82760b7a38ecb1f076a0d5c38e4b3b855628f259cc4b909d12cde013802501c52cd61b883770b892cce17f83010c112cc60fe81e103592cbe1b8837509452cb601b81b296570e0c221849c86af0ed41ab83b68e3b1afc38e845896530bdc17983b6964f18d42888acc964b04b415482de964707ec15382dc964304b408c80de963f0e6c20e83b48d731b4436986fb0d720e741da83b706ae0c3258ec10d021e1a3a58dc37706ea1a2a58cc2f705f217a257ec65b08ee2bf2560c5c70b820e0c5604b178cb60aec2c9868c962b2c0426983050e1d0cbe173832f0fdd2c4e20187e49623162427b4b0f81662762197c7d70f1e1aac19787d8953f0aac347497785562b5a197c6a90d3e1f9c4bb87f085cf2a7c19787ad10820b9c46986af10b2234c35086ad11ae25dc4604b0988262c32583c51912f7100c32542e78f5a0b9c46b86a50d46216456388c085cf21041738ac510b10b9e42087ad1156209c316826d0d62230417381fd042225ec46483f3045e226443c8785160d25ee46083f30d0a08bc44d889910f21e142848b090872275458088b7060a1c2c388840312f6022c4678107025e0c7c06f80ab14590b9e35888c1104e09b442087ad115618b417388c907e608bc44c88790f0a2a94583cb09161622da173c6b111820fcc413826d045e18b444c88790f0a1424583855f0aa22a9421c8b0905ce1c2c45b897b0806233c586c5190c952c2e291840312a92c2621c865b0732186c56c8473076a17a434582bd0576110c29c8912960f14240d6843913aa2c0426685c1060a1c2c25884b50b261bb40c54b058b1e18643454b03894616e43484b018aa212cc26642e7954a14240d68aff02f61c441738b01137510e61cd843907690b9e2f585f304c60b9c1334b01825e022c0f08593092b171424a869095ff16342a885c095fb0af43474a4d8622293257dc3110a22136257cc5070b1e170257bc4cd035a12bc0bd84f695e700d4072432f865e2bcc3d04af592021f0a579c6ab0d521a9c42688a311522b1e1078ae8865f2a7c1978ac6954f212c5534aef8a5220fa575c2ab05bd2ade313862d105127d6013802501c10cbe35586a90d3e1a9c19788d5107e215c45f8977855623b2197c6ab13ea2044197882a8197032c1f2432f8d56) (ReplayFast.packedGroup 6 0x140c5494c33975a20e45f083f507d618b4616c64b183718b405888411612148c297883d10761f5c2ae8c1a975b16b4058884117c20b641fa83eb0c5a12443598c2d175a192a618c519107620f4617c55d11d130b620a879507ea0fac31685f30be2183c41a83ed106e0314615c2610d3618c25f0c3f507d618b4058884110561abc41f8bab17c22554610c55d10752f86058884110561a94421864f0d6220e4357883f07ea0fac3168bab0c96183c5c88834975714645d5883c882b18b41fa8be1107e0fac0588841082a157441d8c018a46255220ac0b11082105433d471b85c6171c09e8386882b1c6c20a882a8e3702c442086a50e35105631683f517c2105441f4be187d61ab441c83f3106a183c417c5290c95105616c80b1108216b420a87b78d461c6e4c78842882b10dc1fa83eb0c5a02c442088330eb620e435983f107e6113441b88350f6e0e8c30783c90c960284192830f175e1054600882f0c12059c34d825e87eb09c413682730fae20ac3ca83f510861a843518be1107d0fd6058884104da20ac139879504e21f5c32386430c9e30ac41d86750cee153c38d88390d5a20fc10780b11082193c33b867505c60fd416e471b87e630844be883487eb2d643ac883115ce1c6c1ae80b11082193c416849701b20b6c41c81b30d5a20fc2a985af16da107421f868b0c360fd2615c0b11082193c3ac882d106219d433b855d0aae15a441f86ad107210ec5b64c298c9e309e4d08232984b163c345414f87d618b40588273018a09842f9864b0a3220f4294883f029e1aca611c53b0bd13086260875b089a11143db8835183f02841804c1b841e14042e0858f0d46210a60cc60f106a305e222867a975702c44208523175620ea0a7c0b11082053c41b861f182b1ac4352884314de163c5d3c64f0d152c0e2ee867695170104074414f880e09b431680b1108220cc35886a5107228b4421832901d2053c5d3844d0f6d1fd611d86370336099a2c1c50509622e6a24ac3e518420f7a058c0b10b061f5c138880f045a1a7c42186ab10560ac430e827b0f2a1254353883f0fea20ec2818a8b10791fd605885830fae09c4407869f10861a9c41f86ab105605c43fa8209121d160e24a80b10c7e191c353883f0d3e1aac35481a50a0e142441e883b0b062c0c55f8acc96071aac41586a7107e02c434f88430d5220e441b8a6f0eb220b44188691173e0ac415a82b30cae19644078a991829160e353883f092a141c41e8509107612f4058863f0c8e1a7c42186ab10561aa441c860b0b1216d427a8319063e20dc537861b182e160c26c8313106a0fb45fe4495983602c434f88430d4e20fc355882b0d5220e4581820f18321aac41586a7107e306c581820f0162191c34f86a9107212541398bdf0f29125641f820f10861d64418880f0c3a08b454e81310286307c611883d092a16244cc84f8984718741e5858f154217743614c1f863e23bc41e4b0381621a7c42186a7107e1aac41586a910721f5c13d82710f2a203c60f883507e60ac40a082e117b6084c5814c1f8d3e210c355882b016209c440782b104f618fc32486a7107e308c30e8c1e98470e8c1f288fb1843049404780cc983f0c6418f883d1827163c55085dd09c92c0e30e8759105a20c4581846d08ee11c460f84a51842163c2c6883d15660c7c2218c1298431a342df865706ba2aca60fc5b91532195c3464c198562203c1398c1898371a7c42188370d5229bc05886a7107e1aac41588390eb220b44188c1b04f609cc3eb880f041e0ac460f82e107da04ec5f18834983f0b8434889750262050c2c9858d0cb2244c5608a9906ba127260dc83f0f2a306c10787d704e2203c60ec22d056227fa60dc83918332ba43ca4c178fea082460a890f101d3056139879502820fc42514c1391f620d2516c3e107ca28b4303812714ed303612f82a30d212f9e20183208d971b44365804e95f3084c1714ab987ba13ea058caf915721aa4355882b0d4e1a7c421883f10722f9c058814108321e52058c4a3080620dc30d840d106a10643ca8383070a1d644168831181a1a4c0588c11063a163c4c98b9f0566302e32b8c0a98231c14381808b15ce164c3484c0f841e06b2606c403081a20dc41a861b17fb0e641e94be795f21aa434f840314dd2a4654887f497b70acc0ff82e095f31aa4355882b0d4e1a7c5f38843107e20e43ac8831144614045ed85230a3214bc41d883d0fae163c1078af908e62ff41c285c497fb18642c784b1056a1b0a57cc6ab10561a9c41f869f0d522f9c511852f0fae083c4218519107a163c291883b17b60acc15a850110721d644168831181a2ff454c855115f12ff630c8bfc981b1aac41586a7107e083c2e24bdd82860b8a5edc69f0d521aac41586a717ce288c5ed8bdc980b0e8c1e44bdb8d3e1aa4355882b0d4e2f9c5118bdb0d5620ac353883f0d3e1aa45f38a23108630142c78ba0981719644894c05908620e4348847708e6083c28087591062146441e8619096217141c286c295ff02ac1f04ab98d521aac41586a70d3e2f9c421883f07d6288c57f880f157220f42c7861d0a02148c297883b0fae2ffe258818509cd2ae634f86a90d561a9c1f58ab895ff1aa4355882b0d3e1a9c41f8be707d6288c57f8bff108620e428c8c04981308f4603c23b05f9301641e858f0c32))) (q (q (ReplayFast.packedGroup 6 0xac442186a3107229fc1f98c4d16723062626c0b304a2061418e8a5496731d64418814f101e1d6c15782ad1716022c382882d07ea20bc15888430d4620e40a083f30c4e20dc18d8403189a00dc4ec89390156091454d883d0a0e2ce2626c0e507e92a6e18f8a9a97170fd40a7880f0eb60ac442186a3107202c44208c4d171620fa626c14f101e1d6c15886a1108529b605980e28eb70fd43ad883f0d5a29b253fc5e717091d6e1fa820f0eb6210c3518bdf10711d6e3ad883514fe0c641fa814f101e02c4420864f154220f418f883707de18740598a549743141c0d8475b8eb629fc3b2882f05b20fd40a781a501a62a76307840d174129fe0a7880f153a210c30e80b11082193c62688370c56100c6318a7f07bd318e0a781a5189a20dc315882f07ea034c16c84030be22e8254ec3f50d461a8441c883f02822a72626cc4d1086189c0a7880f07ea02cc311882f01622104129817b030a20f427d84fd097a16242d0883b107e1574284820f0b8131360a781a507ea034c16c80b11082193c63086ad107e3134550883d0c5209f45844c618162210432789751071316e1d183f90c5612525d0c27d0c9520be4178ba095df10fc489482f905e2bba536c8ed107120be107814f101e148c4d5883a87eb053c40780b1108220bc41583f51086193c1588a6d0a52146441f8aa1107929b662d882f10560fd4421814f101e29b45e987d698bf0ac430e884698b720bc415814f101e0fd442182b10162210430e864f14da1f5c416883d0cea19dc3468a3706ba14cc20e8c5b097a20ec2ae8c5d96d61c2262dc14f101e0fd4421861d105e20ac15880b11082193c314868d0b122eb427b4c598c3a13ec5d6c17b108d0fd653687d7029e203c417882b0f2a02c44208759105a20c45d686a30d4220e441f83f5041e158c2a98c3d189d3066350883e975b1e5405888410d4620e41fa867a905f20bc5d4c6a5108520be0588841105e14045d6482f81622104327879504f21064357883f175225544174ba98d6220e4357883f0162210432786290c5620f441b8b1d8b1e2e7a536cb1d10721e54297827b083202c44208a6d1752210c3138c190c952ea65368c5901622a144204b638c562ea2536cc590f2a09ec20c80b1108229b405888410c4e1a8462a8b6298b32c7441c879501620fd44204b1d8d461ac44218b1d1055315e307890c984302c4420852b0a4a2d8e610883e963b053c40780b110821d64416883105620b7416f807d0c9e19dc4c7835d0c3a193c4238a370d1a2c740f1841d16c53156292895498a719dc33a835d08761c2a628c61d0c9e19dc2498a36989f0b741718bc7055a050c48943f5888a0fd441a4c4d81622104306882e97db18a42878bec989718a4287895497bb08345ee447588ea11bc4894c418266039260dc44514c5300e0fa82e296cf14245b347b7907e20f430c80b11082193c2c7868b180629e20a7c14f0c1e20d405888410f6e20fc35686a11072210c48ec44514911ede0588841029e183441d855d18321eda474c50311d11ede0588841029e183441d87b71071105628481ac829f053c41c86b10d5a20ac41f84150c8e306a20ac14f1072104c48e88350d46210c05888410d6220ac356883f082a1e543168759105a20c4325827118821f5a624c54f131d30b625e88f0923b053c41c840b0d5a20fc358882b0c5a30b40a78839081602c442086a310861ab441f86470c9e19dc4c784370a9e157448e883a988f0acc15a8912988b141c2c885c4988710ec61ec6530ced30ee2978c3097b3154c5ec4c3983fe21cc4898bd98ca219d24bdc5930b1a244a0a7c49112f60f2c20a8795016221043ac882d10622f643eb814f04da20ac61c883f0d4230ec4218a6f089210ec327861b0d16263c2998b6c987310543ca814f04da20ac0a08bd9187130ee05888410d4229b20a7c0b1108225ec61e8c3b106a053c50e4c3d8a0202c44208bad8a3220f42948523175a20fa61dc62d186310343254bd98c5a09c4297864b12f6053c0588841143a2f62548c5650aba2a42614c51b09f92f8e34c81f305ad25ee058884112f620fc35088430d5e20ac20a87950d5a20e441b862d080614a432582710fae193c5be883507461d6441688310cee10dc224843b046620ec5b68557131d25ee5f1897b10692f8e41b8be3105609b431683f90c9614040588841105609b45858c309753100c297864a92f718b441b8be3105609b40588841106e2ea44bd4be3882a1e5431680b110821d64416883117c630ec41d8c3d10721a8c1ff88430c9609c43eb8c29106a31063278c3f931e19dc5ab8553087e2db2614c3a3185130f65f18415187a1e5261dcbe3082a1e5461d8839187b100c0a0862d0c9609c461c4c3b816221043dbc55d0f6d2f8e20a879517c6210c3518839028214bc61cc9c50fad2f8e32380b105b216b43428c1b0d65105620c841497c303144f383e10c0e2eae34d8260882b10545d54bad985e20ea5d5c83f0c5a09cc5d5864a905f27e441d44158c5a09cc41743f5889a2f8a0a7c62d07d60fd45d6883f105e2eb441f86ad10721a845f082d9082a1e541fa83eb0c5a17cc2f8860f106a0fb441b80c5029e30ce1f1826303de049c16b4bad816221045d688390d46210c619860d107630de2ae898e986b142460749f78a0618642c789f69527) (ReplayFast.packedGroup 6 0x267e18f83df15a2129c1a088e1862e0caa2e6c7e30fce0fb43f2448f946621620f3c48f0959053e009817481bb03742f9851b0bde06544cd825f09ee07cc532803304c6048c036860b03ce053c16382a1043e28ea1eec03304c60f7419389110372004c10f817683cf09fc0ca80dd0be6097c28d85ef09ee098c09182e517c503760ca851b174603740f3825f0c0a08ec60a41e78a36192c0f3819503e613c427d80330832301c48844f1832a146c2788c3b12fe17340dc41e7832a146c27b8a5d0c0a106448840dd8a36192c0ca8a65001e004c11e826304be048c06e8c2909ee0c9c25e81b902ee079c53e40dd832a08f412f82a304c602f409180ab001e146c32583eb14ca1a6404c86ad0d5e1a9c10d88e1006a267c06e87a51882214206ec0dd0f5e2ea43d640dd826a03725d4c64f143d267e3c687c711da1ee204cc23d04be07cc34c8263013230ec4cf85a8974706545d189ed847a27b25d1c51b0c9630840ca8ba90372260c2e6819518762e8c27d4c3b8c0a130c12f86990b5130860ca851b185213dc1ee860504c5305617e84fa9753146c325819512fe2e8e1ee8c0704c525fe01681950a3613ec2fe8605098a2cca3e0c7c112fd026e11c8629097a143c30684fb15a213d40cd866b0a921824143809b05fd24de314851b1336192a12ec93704b92bb62ef868a89fb18d428e831f09f92a76331866d168d2a4632885570ce929be1db8a158bc6132a4bec43d08e2127a25ac4b30969099613a822304320b2403680c104c921ce062863907f6242a37dc55d137111062208c3c8d6b1ad437d830a906b04a4171482d8c26118c3adcacf07911b9e37686c08c23076c0eb84e68bcf12f430884d889c712f44da86e7151901ee03c807b0b8d0fd630a897c81631d6c3eb83f5029e203c27185e70c3a02c413b882b0562268c3dbc0d505bd02c63ad87d70a5e1d6c3eb80b110821edc416882b0d5e2a4441f482d8bce053c40782b1105a07d4487483187f2192a416c14f101e179c30e84e3006a1d6c3eb8bad03711ede0588841131e179a3acc565131d179e42185e70d4a20aa2f3c5e7106220b43ac80b11082053c407875b0f6e138c03c821511da0fd2379c2df042b0ab4157808b0da21bcc41a843b089230e43888215106f19442ad8674906b1b4437986770cf619443298873122615b410a47b787ea2ba42f3c6a31071138e2f384e310561edc0a7880f0d46243c42140e387e2038a2f3c3f50f6e138c576882a89c72ea43ad87d704ee02c442086b11072285441a875b0fae2a7461086b11072285405888410c9e1a141fa814f101e20dc53780b30c3a0f541ec8b9f0bce0c642c4825102f6138c27c883c906b2fe460d8834953b02c44c78840942b1d6c3eb827707ea0fcc1f8883517f220da3dbc7b7142a053c40780b110821d644168831153a20e435686b10d4620fc41588431746193c30e82b10b661a325d1c2130cf6113c21f8c38953b1edc1fa80b1108228ae22283f314c528961f78c148f6f20d451588390d46210c41c86b11056053c40783f5106a20e451287b7183a20da3dbc60f08161d6c3eb862b0746192c356851b0f6d28960a7880f0c3a20d441c875b0fae0fd4058884104ee20ac1588a9d106e0e8c4d180ab16f2289254ec61d17ad28ae3ad87d714562e8c4158bf90c1e30ec31486af107a2a7441f4bf98c1e18ac61d4ba394561244307875b0fae0fd45fc8c3a94571d6c3eb83f504ee20ac0a08a2b07d60392515c3f50eb61f5c13b882b029e203c0a08ba3145620da5d1c3f509221d6c3eb8277105602c44208bf9142a053c40783a318c202ac1f1846d18ca20fc3508ba298cf0ac451b4c658eb61f5c058884104ee20ac3ac882d1062084c0ff8c65188621ca632c6750cf62f643298449122531861fa875b0fae09dc415814101b5313610988738ac621ca50ac75b0fae053c4078c611072285413b8bc710552856626883718ca285441a4c658c561d6c3eb8c638c1e30ea50ac3f518c220e40978a1498c30fd4630812d0d6220aa630c14f101e0fd405780db07e931360a7880f045a053c40783f513fe0abc1608ba910553066390847e959b10ec224870e92d304fc07146bd830205f435e475b829e203c1fa875b105625a43588acd0d4a210c63082c1057e0f2c537883907e202cc31187591062306401c86c10e060c741ec4c19959a0fd43ad882b0d6220e41f8814f101e305605980e0971704940664acd906e25a441e86290eb620ac1fa814f034a034c05888410a320c7c35786b10d4a20fc56688391086316c41d864f106a15745c84b078c522c1a4b4c75b105625a428386af107d2a1e0598a1092d32e2c41a8a8712d220fc0a7880f030a18843ad882b07ea034c352884318b6163c18c84ea971725a441f814f101e1d6c41583f50162210435886a51072210c1f98a070b1e061431085e309cd2a1e0a7880f045a06143108a8707e92ce6181803506612a760a7880f0c4202c460a884094ff119411949698eb61abc415482f84a213a4055831907c91d6e16c81a507ea034c0a7880f105e1d6c15888430c4e25a454e883492d30fd40a7882f101e1d6c15888430d4620e40a080b110820fcc53f86230c42092441b883d08060c7c071803506660e044b44a7f8eb220c40a7880f0eb60abc1568b8b01161c14058884107ea)) (q (ReplayFast.packedGroup 6 0x234406887f10a0e2adc0c2822d0f5e01c4456878b0eca18ac45c889d0f1221f430b825101560f4446588d5035a06bc107803510b603a40a9895287a308b40c28251016e0fb428384b114fa13a446f81ad0b160f4410885b9093a022c56541578c4e18a446880d10fe2141c55b8185045a1ebc30b8251035a06bc055820f006a055c42d40d18c4e1ebc038878b0eca18ac316827b0a5e10640228333150e230c35886ad072212ac074808f01a224ac397806702e208a44b54a87883201141998a09060622b445c839909220fb454386a711ae2d8622283b2950f28241b1841904f60e54543808719b12a1e5048363008a106413d8395010e12a604780e880e3189c31488d1156e12a43f881850c5622e430b8071150d17d60b785f4939b148c4b9c31306560cc4041804680e3028c03845f581421cba254c6270952232c038862b117218a44688ab70c2e028c05087af0e5e02cc0b1816b101a268c65d82a30bea210c1528c3d10b517d62fa85fb12e514d615289a2895301c431380a102da1cba038c627156e1f442548071118614d45b0885b139a1aac46b49cd8c4e18a4468844d18d219ec4e688ca96c3189c55b862b11721f4425488c303ee1ebc04f872f00e214d409d82e3041205ac406453591aa0694461889d0f1221f461e885b02761a9c46b892905c60b7c03a821483ef02cc1f88bca80e3189c03888d7156e18a446887f1030a1f4425488c30c2e211c555813b054a02c414881b193ae203209cc205035901c63138ab70c52234431588b90fe2061411687d10952230c44e87890c2e17dc226853500e2211c12880b7036204e40c281f703ba06b44d581cd0a02232c2a783f483632adc31387f10c5223440c2861700e21f4425488c30a6a216c226862b1172203414481b1056e210a0d8c22d113a1e244238251016e04e64a182c280e3189c3e884a911861fc429a844d156e18a446881850272040403a80710362141c6444535889a189c55b862911a218ac45c8185045a22743c4887d0c2e04ec5e3882d108e0ab412880b50a6a083417145358dae022c372867b0cee110429a80f10e220d8407f482d854a2d82254c6270f161d94254882c9407153c33d44a9881617e418982330a4612a4195482d9406004c31388cb014a102c313878b0eca18a4468882d0fe209ec29780450d5a1aa44b5833311aa235c0fa83810a0615742e34cd980ba00fc06880e899af116c23080169407189c3e8872f1406232c66b8ab70c4e18a446884b108161e2c3b2862b117214bc358885b013e1ebc059813301b600d41998331071e0c0c46a8503099d335e31388cb0fe220b6313862911a22adc0c285050962102c3c587650bf220b446b81af18d2133c01a88d506060e3c1964a038c4e1cbc50186270e5e189c31488d1156e1fc40c2862b1172185c04f8a87950e1eba501c6271406027c3d74a038c4e1ab446a8171101a1ac442d820902da1cbc0508a0299a7227c00b80150e5d27362b289cc8a8316ec2a04c7187e631c442d814119a620a41f984910a5e278445c862b08062d8c51186a70be2235c2228bb499a70fcc138862d19a6216c0a080df01560b7c15189bd04c208f43974cd387e631c635589239836235a111c2c70472097a10cc51d0c6e065418f892309f6088c10c8cd29247065428e8c7112452ede2398471176d31c630285f7032a14746384bc98a262f225a2cb45115533560b887fe99a71814669491199722442669c2c914ee01b2668c23903220b3c12f4ccf847202c2666c4c50601332e04783009863183c6184cc984be181c1ef4cc78aba1332662c55d104215940b887f2906318ac4184a0180262802661c3ab01920fa2418c60f106130860ca862d184213dc2f7864a998302843b04cbf9522314a091c2630246097a65ec29b0fed32ee2b088e8997300bc0188262996f025c4354cb58cea177c1eb4a01847628024dec23b1379047e11d823d0e99025e04b811e98e331c412f81b900860b22659c19509ee097c131812317c532c60b88802995f163c2ae85030b81297e18f8a8d14be0f7a2cbc6190566165c3464cad85261e32655c293016132a63278aa08b630fb422284730c9e19cc24e85b1173d329e22983b4994b2abc4604ca38e260e22650c8d30d3e235264fc36b062d32762c484f8993722ac35388a8993330341048aab10b13036405869f101925fe239897f0b1e05ec6064c97909a08243ff4c958aca15744018c9382e222ea4bfc58f0c3629f2193c52f0c5a192c0ca81b9064e13e404c897e992308ec647c23d0edd323614580b09917322c35786ab11a5322e42b86a710b1322661e885b0d42215a643c6ad0d62215a642c8530d5e231a641c8cd19031abc42a4c7f87e6287263ec84f0d5e22d263dc31f066131e642686ab115531de2b4871098eb1d0c357801898e725444604c71805a00c40dc4c6f845e17a2636c28f0f2131ae147878c98d315744744b3d8c3a2cf436984770d1d31964b581a2950b15745424c618c322a4a063c0c70ec130f635286af11a930ee42886af117d30564268c078d5e22a25d1c64b08261aca53ec4b10a06139a532ca6514fa228c1f888a094fb0fcc1f788ae94cb1e843d283ed0f45238619d837906f623822a0ca990b72150208fc11f019d297618f894d15a20f7c061834b091928ce11d819b04c5) (ReplayFast.packedGroup 6 0x21435188d7121e209c4de82a305b903ce0918cd100d902162d6828b10b205ac4058209047e230404280f308322ba43d640f38516063c31484c50a3613dc57d823f002217b45118699147e01b40798163050d0216460818f0c52131428d84f709f616b4008801300ba05b418f8043116e25ac04283dd1222106451a8cd8922322dc3d6891113c2209a1eec8c110b2288c20c83dd0f5a2c3c4134ce98a322a32673c11701bd094e45487ab145622fa125c2530bb6092a55ac6291569339620b84ac94f327dc582831914f1338e47e8ce194861a3a0f4c1e90b51337e3168273136d337638a838699b71fa43f787ed18d21faa532c8cd17a620923fac335065a14640b247dd8fce083c45f46958c9e25d226bc22d13fd05fe41088c517a6214a06cc0d902e6231428388c682e7141428488cc81b31fa43f685030fd503561718131028605043cc87470f3a1ebc3c787a716d62dba067c6490a1e183425e827104da09cc0678031033603540b984d907ea0bec4518b9301b222ba06ac64904e209b413980cf10a222fc26a80d5115d05ce2bf8172819f143c31484bd09ee26d4306888b02fe17243ee854314ca1acc34a80cf0b0e05bc3cd823d11d60052067c4d70b0a0d9c0b9833500261fd4023805d019d29962a185c909ae1a7c2c085a900be0e54023833482ff143c31484bd09f62dec4da860d02fd035616c850f0c1a09f43f387a502f6035446083cb097a1a040bfc3f5114603665328399157d0356287820f097a0b8c324860d041e06ac16e803501aa03640bf833109b20c642a78c4519691356291840319b505fe29184c90b5a0b6418184d50626228c49388af080605fc28388bd19b726d4559825b13cd05fe09e812d041e22243ba81ad0366336c0f0803701b222f40bf86b899b7083c31583cb035a2dec0bd851909f5330e351880c988b175433a4c3b8f121a8c3ba4c3990b630be3518850985b20a4351881e98531e9435187ae9847232c35088c690ff0ae443f4c21881a08ca375c6eb0315303e34781e50d15299e1d58a668dc31b5c37080ba97f7232c158882097cf08e431c83a3121623ec065802f131619b4113828702d2332a5dbc001006e02ec06d4b898ad22dfe224867a96df193c548898f0cee2d7e2b48b5d8876244a598c52918612c862be8573168d1ba61358260828b1ba40a24b11931223ba2cfc28f016115d60bd8b108a9b2fdc41341c5838a15d42cf854c9613111c21ac39907da0ed207ac0f5086928763018b7e933f18d44cf4969807225a238ecb290e391cce1cd873285eb0bd450e487b8a3621ea06ec63701b9199633486650cce0f3257dc37b06fe13e256ac21318711ae659486b8933f0ff44cf454186e2150255fc5111859297e31a8a5e8e3b0dd438e4ab78c722e22559c637157d1cce2ef8732953b142459840998c6e026254dc27717f125ee1bb897a95330dc454c447586ea11d235ec0290d792a1e3118bfa946b18cc51a447b86ea11ea526c61b0d1528e61ba8ab2924b24cc492421984d2086250ec375176d28061f68a1c93db141c61746b585e61ad24f3c62f1535264644e8b5e92b322545ae49378f7e2dba065c6390195237e31c8ad4823b32e408e487b84e230823b5c01114011d960fe8c4489c7144427146bb84e224da06ec27101b919e631c89e68b7318a4614459b897a2bea2c5c57d149914ee3148b0889bf18e44f644dd8c72330a25ccc8718750f46261887a879b20cc4c8438f8cd62a72190c03317cd0b0e019876a830f00cc3b2416580660c82068c165034101c6313818710b601c4456862b1172034455b89e10d62230a101c507181d061e3138617156e034431588b9016618a44688187030a28420c3cab701a2189c03888ad0c5622e41f780b3073218a4468889d0c2e08b4128881501be0384590818700ee2ef436241578a46232a068c6270c52234455b80d10fe2061410181ab156e189c31488d101a21fc411688ef0586080c0ab85ad12b23222161c2030c4e1ebc0ab85ad0b1603443f8862911a210646448ab7030a01c4456878b0eca18ac45c889d0f120ab415786c10d9206ac1cc803500760ccc5de838f07da230a101c62702ae16b406887f10c5223446448ab7045a22743c4820303f6083404582af11dd080e55b86270c52234406887f1045a01c445688ef03b20f440ab85ad0c5622e41cc86170e72080c26e8c230b35080e55b86270c5622e430b822d0c52234403888ad02ae0e6410184b70bd2194435388d684072adc313862b1172185c116862911a203443f8818500e222b412880b711de0f4428288cb0b16055c1cc85eb0bee12e42f484ed079a23c40ec889d0f1215ec2bf88d7101a19541008203058512e6313862911a203443f88071115a0f4428288cb0b16055c31588b90732227443e86170bd617dc2ee84df0d5a230c1f68a3915961c441d9830306b2136433c857b11ad0f460ab85ad0c4e18a44688ab701a21fc40c28071115a08b431588b9073222743c4887d0c2e0f444778251035e076405b80b500f21b0404587390a7612e425b86bb0b3613ac1e68bbc8a7717a4273853b0b35162e294815687a3189c31488d1156e03444d487f082af189c31488d1156e03443f881850f5e2354283815704f20f420abc6270f5e10640ab43d1981e216a0abc62711aa18ec0ab88c30c52)))) (q (q (q (ReplayFast.packedGroup 6 0xe8c5248437184119961bf83f307d60b640d2861b01a6312c28784bd04fa263c2a783f511422e4c05345b9904e206c23587b4895b17544fc43dd86de2ada1bfc14105c60dfc0a088ed0d0e0d4624f835109450dfe106820f03f6050459b8b2f11da0ad434386d11946128a1bec8ab0f9e11a422f8b4686f702ac1bcc23904c50dbe262860307ee2534085c02f1995033629588cc80c30184445810b0d52226a034c51b0c5209ec48640618cca01a4449836f00c20dec1bf85b902f612b2034c0cd0cca212c085889b0c1601841bd83790a5e0df43cf814100d20fc4441840d06661d9c01a8a6d103101a63fa83dd0cca212c066837d0f3e1f8440c862d00c209c41e5806905460aac419823915bd1fd644b83dd132603323f0c47310291d9e138895c86fb0184297841919dd0336085889b0c16018444380cd04f62d8a066c8870c5601841bd837d0ece09c432480cc8ecf042c44d88870c162d8c030466582161aac44d44ad90320f7462f884a87bb042c1ee889a868b0a9416e434382862be2006c00d0e09042e085884b112e0d0c4498a4f111e1574352896a8687042c42586a5113e263c03086650686223a030c0610fc1042e44b810b106619541a289f9111d0d16256889300c21f841bd837f0a2612f427a862f068912b633284ad021633da256c4ad111d1c962118c4c8ccb31a444b44ad80c21f841a1c8970aca0d0a22ac43b1899042e085834486df01843f081950a362bea1a2c89f0c9e225c03087e10cea15742b2888f068705c43fe410b86f60df41bf8a89103211541a182df0216185c31188870d460eac44583e9028202fc3cf410b912e0dfc1be8a8910320d0c16f834510ba1d9c1b789a3021612b4351888b0c03112421d8ad4895b225c40c834504121ff403087e10cf615740b8888e86872064342834288ab225c1bf837d151220641a282090ffa01843f0816b0e490d1634282dd068701c4332433b8ac619ea197c563033f115433d406b830a2a4a030c89700c22064035889b0d561a7c4258bcf113d01ae03081a5033e01ac425833b00c22064352889f17063232035c66f00d6018440c88970b5a0b645e986b300e21994479406b80c2206444b86a90d461ac444d889f1096193c5e989f919e5018644b885d0ece0dec1b7837d00c223ec26e834311061e7c035889f065e222c35486b11136212c5b3888f131e159468187fc865f0cbc42586ab113601841a1879f06f60df447d8a2b11050cbe03083430f3e0dec1be88fb11061244035889f0676225c2d682d902821acc5758caa80d71a7c351889b1456222a030c88700d612b40d2889700c20de41978601111e0d142848519112620d402387f4906b12c456747c18bbe2c12300c491112e16b41bd80610a46011c4a9434599ea2382197c06b034a19243228cf5095a01ac3cf83450c5a069444b8883088a226c355884b041e276419780ab047209841518bde895b0d14445841311161ac44258897041e10dc1bc837d106a12b21a2c3450c02222c35487c08c030d1430087c1913633c4339460180d61e7c300889f08e60fc4355884b0282127a1a2c33b112e1f044478561068a1ff23e0c06b034a018449983eb081a296c441460186fa0dfc34f8a891136250c4194345912e157414d889a80d709cc31681a5112e0d1444f869f0d4a226c4258cf113f2223c527806b05462c3a035c06b06fa0dfc34e860104be05840d0434586760d1444d86ab10962c3c1558caa868b19bc342833b112e16b41bc837d068a1acc0a88a6b19c90d1619d86b111162474051888286870dec1be840714e90cee684889b1a1e212c352889f06760d0c1a287c10d622ea44454d118c5a105c1398c009a1f225c107833b06860d143e08d0911360de41be89010f3e0b8c094813b11161a8c6728a6b113d34362848d0b8aba26ba684c33b06860d143e088970d52222c355884b1a0f04ec4e24d0588e62422066c0cd07bd33ce4498a4f111d2b7e56f82609267148c499419f912614640cf40cd86f601a41be80cc99d70a340584c03852202c2527c50f149d2c3e561889799d62c3c3cf827b04e6341c44988190fc233cc42588970d422f4c44f40cd87c20eac0664b0f99e6212c44b86ad11160504587837906fe33ac3238c030ba533ce357889699d7225c67586af109533ae587889706f20dfc675852b0ba607d435386ad0d42226c445889f121e20643168cf299d7225c67587e1112e341440c86a1113e341c5e988929a0f225c28a819e9a0b18b444b86ad0d42222c44f8529123a30c4441466586fa0cec1bf866493a318e44e84d0382de1c92680c03b0d921b0267fca9509fd33f61008ae899f7050c0454cf9830a092a67bc8e71065067e1bd806b06fe18a427a8afb098a067a67ac061081a24ce023893299e72474631888299e30d0c1a2837d06760dfc32a864f079a2a2444f4cef808a24ca676c207122533ae353889a949f0dec1bf8629149d316625e8c58961f153c44b868111361a844b5466585460a94332869c92d7263c44f49118e1e07e410386d290ff08040e64237846e02b41284235846a21fa042c29301090f7634f889e810b05b44648085119e0a3c65d880a810b05ac145808504e209ec149880b10b2209c3d6820915d22304351890f11ad0216314851b18620a4c145885902d6202c10486291156) (ReplayFast.packedGroup 6 0x23343548c37119d0b9651588ce84b318640f688bd106a229c2ec82590c162e1446742598c3207b406787eb04e2186c5b188b283db07b430b80d30c32187430d80cf06aa1a1441941ed8c2e034c30c861d0c36033c1aa81ed063e1aea0f6c0cf106a07b4172860b04b10b9617887ed0fc61f9c3538a2b0fdd07b630b80d30c32187430d80cf06aa1a142d6825503d9096e0418089037107b62d68617106a1a140f685f30c16096c138851b032a288c172825e84b7033c12cc5d90fc61f9c5c287ee84af0fcc52541ed8a32033c17887e70b5a185c06986190c3a186c1aa86850c9609b43ec86b302822bac3eb866304720c7c12b8603098625341ef825b04b2262c27c828703da16a212bc31f047233a456884fb0a92096c12b828713161cd21aac0610fca0d5413886bb0a3606542f785f30c1a1dac0198ab504be048c0f9806d12a7010c0bb821f037124de069890c906b186430e861b019e183c1aa80d30c2e20d2499c51b106120d61d18835104623c618f8494906b20d43f5888384e2318a41ac51912650f763f588c504e231521aac7e511662074178c51b0ecd033e41a80cf06aa0bc41ee89370c3a220c30d8c7d04da20c4642850111e124de30d861d0c32185c42a8811109e215c1fc85151267223c41848f194d623820e2c4c30cd60712470c3f90746183c2eb875a911f0dbc44743dd85e220d430c83dd113623121eec0d3019e20d4178835507ba2384478890d863e316a478c60f04da2c1a470c61b106a0bc444bc4ad1161217628c8c3087bb226c42942f186aa322c30c861d0c360d5406783dd0d0a185c2d682f109221aa444b43dd90ba2152178c51918620bc4355826d104d0bc6408884f07460fe41ee42e985e20ba4130489f87ee08ca41ac0cf06aa186c30e86190c2e20d442a8811109e12f428783f91062223e18f890b04b613ea41ac0cf0c36186430b883504da223c58588b2911f143c61848358c32187430d80cf1046207428782eb1061033e30d861d0c32223c41a80cf1166208c136889f11bf2c2c462489f9136217635588ce819f20d4067885d0d62228a42ec0cf0d0a223c2d6861b1142187440d883504da124444940cf906a223c2d686850bb2185c42e860d097a143c06783f3113e2b4427a854311e1227e30d86ab0bb20c7c5c288b6819f217441a861b0c3a132435880ce90bb20d4447861b0c3a1a1430b885d0d56225c44d88b1104220cc45d489b8bae14246634897918222dc4198826912714642018b070bde17c455b485d906a17645c289e90d5621743e74835911e0d5430d861d0c321a142ec861710aa2044427884d1126214c4198851170a27a441a8859197a1ee2449c617112620cc42848938b5a1244559488f86aa223c42688570d4e21642ec86ad170a2142447c3550c32320c30b861d0c361aac34285d911061abc46988b5115220cc5c288be9117111452548879572098a441c6af104920d62eb883490bb034c14582e6906b158440cc50909991e7e25688be8d0f175c256875b074622d21aac68706aa186c30c879f112221c43be88b3117a206445388350d5a233240cc3ff07461ab446684ad171e231453f87ca8f3f1a1c1aa861b0c3a1e7c067881910ca1dc444288b10a3212f435688b5106a2284425cc4907e9206630e861b06aa1e7c06782d9034a1a14069861707fe20cc40c48358d0e175461f48338d5a095240cc27d1896208212ac51907fe09544188c4b0c9617bc2f8899e84ab0ffc5c988190a32190c12a4819863e14644c684fb005e333212ac31f11be2e4c018819b04aa2cca3fecb93063e12f44da8ad10062066c1a440cf915e207c45d8403019e312a3cfc68706aa186c30e8685095a263c5248a910ad21e7c457877510d2222440f8b7b16da100c20d843f01960e8c451479f8c361e7c35688b48f3f0ffc3568a490c3a185c412889510ea1e045b68b930a320c7c21f88a9121620c400c825b098a13ea343c3550c36187430c86850bae1a1c3c388c1116e233c413837d0d5a234c107831f158a02c438b85191192142450b8b39099d1c5e18f8c4b136a095c04d468786aa186434386a911791a1e1aa81a50c3618743438ab10d4e1c5c354881f155e1f743cf88bb16f6142428c89db06611e7e16c84d518951c5e1aa861b0e2d1a1e1aa861b0d0e1c5e35488ae8d0f0d5430e86870d52207a343c6a706060d5416c86850bae1aa45578ab3103222ea332caeb016116e6107841506ff273c561437d91820ffc45b435582820dfc1f9866506aa271464d43558cca0dfc1f983eb0922186c30e86190d0a1e7c21b835506fa16e41d188b708d61f121bec34b08ba0df22dcc5b9106611ac45b87fd119d0d564768687056a050430d861d05c60804107820d020212841aa83890e2e1c5436f86cd176e0142419c5b90f961f143fec31f01951e7e248837f07d619940a080d30f3e186c3328141074622dc35389c511691e7e307861b0c321a142eb8c2107920c0c57580b10f3e1ff445888b70d4e22d440cc509099d1ff6307894d063e2c1c62d825917cd1e7e2eb88cf118a133c35381728ccb0dfc1f983eb0282124430d861d0c321a143328a47089210ec2268aeb05c62d645b588ed0162080415182b50f3e2a445a687f5851e24da3cfc821118a22c4452831f17cd19961bf83f30c36186433288b3114e)) (q (ReplayFast.packedGroup 6 0xb7c1a182e3022e07643624afb8b5a124441a45818b022a9a57cc85313da2152544c8c50c422082525ca4b15112b7e428826d103d2afe2ea8abe959f17544638ab7157f26844704aaf895a2aba55cc8210c4622c255bc8cd0c3e22d2558c8bd0c3e22ba557c8b10c3e2312525c62114952a264118623116529fe4128623116929ce412862111991a1e34388b69497187c40e493787f2102c478c8af0c46207a343c61f119d03ce07980d30baa1a7c35286490c8e1a84351868704e223c4516893704a6292c536cc950ce9292e06988f101e61a84351869f0d4a28b432486470d0e09c449b8253034a28ac40d88810eda2184379c14106861bcc5744937904e130c46088ab0c42233c4ec80ab13cd23c607986a50d3e033c4788c8910b224dc256885291e303cc35186a10d3e23c446088bf149612b445d4a4b91e203cc35186870d4222fc34f88c1188a159465848f18d0e09c407986a10c92292c4128623116a0e8c31088cd01a6185c4784a4b926e292c3438271149d296e5c583de949f175457486750cee15742b1843b104222343bc886d178e2b5249bc93714971a1c13880f30c921a7c0698617104e130c31088cf074623c2523c2a505bd1a1e07986a30d421a9434f8687143f276c5164835906a287a516c0cf0bb230e442c8b851099276e4ed87e7143f1fbc51587e293b7175441a877510d2222445188c1117e1f7447b87c716b22b0c17186750cee2f645ab810d0aca10fc48988031646167a41ac0d30282266c4e282528d0f1a1c07986a50d3e21642ea80cf191227e4429864710691a1e07986a10d3e1a1c3f789db13d3217c62249db81e61a1c34f87ef126f191c38a468781e61a8c35086470d3e1a1c46088bf095a22ec38ac5d510691a1e07986a501a609f412189370d0d1b5654889128d0f03cc34f86a10282266c32480cf0baa2d6417182df0cee07ec1078437089210ec44a887518462a4435f870f12b21c5408d838909460fc436a85050d0d266e4e288d2926f03cc3508647019e05042ea82e3041e328441ac6750cee153c21b82498626287461040f3819e03cc406893711ae092435688d50aca3112124c0cf126e235c41a8248926f033c124827710b603cc40686a90d4e230c46a85f58282274a124c0cf01e620342ea87f10bea216c10082e30282230c35486ad11ae2e5c46a40f3819e03cc12488d7126e1ab446a8171095a232a49bc0cf11ae03cc41ac2711052188446886231172034c4618a2b121a22b2124c0cf01e609dc42d827110521aa44618141106a22b41f98248906b033c0798271105218844688623126e22e2124c0df04920b7a079c0f30beb033c13688290c4622e431088d10baa1aac61e88d713f2176e59388ca81e703cc2fe80d304fa090c067885b0fe2227443e87890baa191c33e88d70bb61ab446a8835041e12b43e888cb0bea22b45ac82e3158619d433b8bd916ae04b42a7843f1226136438581e10606080c49386248bb7033c33e88d710b6230c2ed88870fa1176e0678a2b115a1fc42fa88cb0bb6167a41ac0cf106a216a443c5d5143d1ff646584ad11a903ce067888711ae216c3f885d501e61f445c788d50d5a287c46140f3819e221c46b885b0fe21ff4468828f016203cc356899b11a903ce067864711ae216c3c588c30d6628ac2ed88ad01e6232a4cdc20f129e033c25688cb041e124430f88b9113a21f43c485d5133622b456182e30cee2f645ab810d087e244c3878cdd0ec9266e232889f8746227a079c57f07ea130460f406180c203ca10cc061043124be030892e92d7018466b426580c209924b2c0611459086e030821a802b018400a401780c2005a164c06105910b5603082d4920f01844b2488b80c229ca08ec0610239052e030814a80db018403647fd8c8e1924067888711ae034c13e87f1051e02c448386ad11aa12b446584bd019e17642ea86170ffa22e4445846507ea08cc2c28579074a334a483c647019e235c42d878b0c2e230c3598a2b115a176c46584bd0afe13640b7872f175e241a2edc141019e227443e87890baa176c17181fb041a042433a867715222d7a4aeca2b1159222e45683ef11f22afa443c0cf10b61f5c3f84835971e23523ebc0cf0d521a9c4618ac711a91526408862110a913c64088623109d130e4138623116d0f7628e831f13350c9e14c80a483db300c3f940cf8c3a033c0f6861b0806207212bc2910fe5033e0f683eb0c36186406788b307f20ffc45388bd1116233c30c80cf03da186c45983ff117a1aac42a86a70282233457589d301620a4440340cf83da104c067825703da100c0f683eb0c3617644578a07116d033e06781ed04e2146c30d861718620f72067c25703da0fac067861b0bb21f943f387ef07f2281c3f1425783da186c30b866f0c16095c3538327116a329464584c309bf0504332432783da100c19344c3832a09c426f887b0a3608e466884f1110d0c9e03086170c36182c12b82710d56065435388af109e0c9c0a08aeb13a602c4400823919a2087c65c812300d90f7620188a084af07b4067861b162507b6067861d03da1f5412b86a9104e263c66283558d5a209212bc61d106a07b440d85d9103e0fcc12b8a07104d095e30e883503da206c40f86ab1022050412b8aeb088e02c412cc2930f6907b606786190c2e07b41ee82590d5a) (ReplayFast.packedGroup 6 0x1aa42774af98f5e186c3d1483389de033430b82730f5e29b430d88330f45175e3d385b9895a1eaa277c0cd0c2e175c27786b30b7229b43eb8407018a25940198b310a522b3e32585f30be2337c13083e303de049c0d0806d14ff004c0208bc28b7313bc35985d70baa185c28a85b918ae29fc45688c316fa235a53fc6170bae13bc35985b914fe101c062831f12c929fe30d86170a2a315c45b88af1393247445045b98a2a03343d287af0f5a186c3d1883114fd13be2eb80cd0c2e1a9c2778a6d0fae101c0628a2312ca0ca407481290b7218644e4885a9573271446a45b98fd621544e288cc89df1a9c30585d70c2e2b3c2dc8407018a288c27789648b73175c30586a715722b3c33780cd0bb22be42dc8789113a216c3f888c316f6235446588b907da083c28482e3036604c40a18b85977a105456181e11a0116e630b861b0fca213c45a88b1158a333c2dc4af995f2186c42d87f111862354587c20f05c604ec57dc0a30fa12be63f288af109e22d410782e30276028c3e24acf819a1ebc30d8b070f4513be2778c0919bd2ae635385d71572312c20c80cd0f5e186c55987a295732c2c3ebc7d70c32186c4594a6d8f5e18643d445d7819a09cc3d787a50bae1eb45368a7f923a1e822ebc0cd04e61ebc30d87a30c321ea43cb878f0c8e19242eb86a70f56083c55987a70a12285c2678035060631ea536c0cd04e61ebc30d87a30c321ea432386490c2e223a27fc4ff058613da1fec3fd0a3a0c7c54a84fa949f18140ca8c0909f528b6168823904cd287e0ca8c0917910c5618a8971869a005400b82fa91f3175c663489b847225c241ac08f0149047e334811e82af3244413411f84721822067c5d50a2212f447c83f4819b0334352811e819b047c350811f0d4620d4066860f01a6033c12940f3895a2a22067c0cd0c1a033c0798a2b095a1c52079c0cd02ae183c30680f2906b047c44d81a5019a183c30580cf1132216445586a311821a845878ca0823f0334307860b019e235c45688f1023d190e3438aaf156d055e41a864304ee033430780cf0d4a055c4704643943e100c3214a1f819a183c30580cf143e1ab435088c312ba235a50fc8350a36190c066860f0c1a182c2f885ef0c2e267a08fc0cd0c1a182c08f499f863e33a41ef8697133e1aca0dbc1b70665226e44d80cd0c1e182c35086a3143d276e55c84ad14fd24ce4528a011161190e06686410c86183430585f30bde033c06985d5106a24cc3508a35098629fc4fc8ab892a72284311881a9267185c3c588b90c4620a43b5819509ee097c09181f312a601b241ac0cd0c1e183430580cf11361a9435086a3091e20d44f7879f0e29226e066860f0c1a182c06788d70fe2232c456889b11aa23c651586ad11851ff6017803104b9152629787f0823f033c3fe88d681e7229463488a6819b033c08f80cd0a9203cc379c8e1187115262a486a51451055e0678c71115903ce06780f302ae047c066851b0de62bec33788f10d4a28b2478c0cf0bb22e12379c93310621a9427840cd823e033c0668c2d0c421bcc47888d10d422332478c0cd01e6055c08f86170a3623c432546f395f6175406680cf01e6055c08f86f3122e19d42a78c2d0c42176430b85650aba1c5462a852507d60edc181895b126f05c4403471591961a8c45d46f3985a188430b8933126e1a8c325851b1179033657d811f02ae069406780d3092228ac06688ad110221843b6881b0d421bcc12940cd823e055c07980cf12661a8438a8a7f104a20c4310851b01991c5657d811f149e055c57d85250e29047e4ed86a302ae1a840698afb0baa2b3c1298a6d01a6055c4ed80f30d422bec3518acf04a628ac08f88a715f231a44524af9959e055c06989db15f628ac35086a304a631142b28cd4823f146c08f84ad1149047e25e811f1469276e57d815701e6033c2ec8af910b623844ed8b85970a22b23ebc7d711a12be657d8157019e17545d188ad1456230c35688d50cea15942ae8af919852e8e067815701e6185c5d188d50a5630c25d1c0cf0c2e055c0798afb05b219bc2d686b30816192c4fe8c4497172d8c45b4afb819e2b3c5bd80f302ae2bec352869f10b21a8465089ef113206945874afb819e31c44f74af982e2232a499c8290c42188c468893311712b3e079815713b7185c63148e18d621a9446147d78c3e22e20abc0f3019e185c3eb88e1075e27bc33781570d4a1a8435189db1871055e4f7866f187621f444e87f111861ac4356885b174623545b3815693df2b3c4f788d691c3033c30b8917166230c428085230a3223845df86a315622afc45d48e1819e32844708acf8d3e27a635188c08faf17644f483f3140e27a41d780cf0fae1a7c3508ca10d4a2bec42c47d7819e1fc446b87d7155527a607980cf17162edc28085230a3214a45df86a513d2322457c87d893d319bc2488835159e2ba410789e8977f033c3f888d51136232a5dbc66f092203cc0678617186222b435286a1106a21325c5c0cf0c2e2dec5988c3119421404291851911c21a7c35288590fde05044cd48e1819e1fc446b88cb11a22aac30f8b8f11721f4423588e096f722b434f88aa96db22f4310881e91e3100c20988f096bf281c42c4b4d914e187c45045a18b4213da59cc8cf0c42209a589c81b0c42229a587c5d902820fcc5e089d9177e))) (q (q (ReplayFast.packedGroup 6 0x33435280f30d561ac42878c4b04aa101c41887af0f5a1e8448e87a484ab312c110c41915f103ce13c826d0a59033e2898405063e01144da89e70662063c05f82fa8133026412a80cf04421a7c59c86a114e60334271827b0c2e292c2038c5501e5138e3c986210f510886067809904aa033430b851b04421e5c13d84f1080e20c434f8c4b0c9617bc2f886a1133d130e00a87608443095404c8221019d12b615681ff05b9088625686a10d3e033430b86a30986138c13d879d0f321d1c3c987ad0f4a08843d544e38806146c6318b070bde17c44cf44c3961606d44da44ad8c2e0334256827b0d3e130c20c86a118aa276a26ac14d00d912b63c986230f45115635086a3117d08862ea8221178e19d422a867684431754171813102860b7433a867717b20ab42b18b5c819f095404c8221019e101c26a84e31512189459c84ad0d4229ca312c69f04a9138e2ea86a30d3e2db459c864316fa2c4a26ac2550132088406785d50c2e1a7c350862509aa138c42988590c6327e442b4625863e146420384fb09f2180c2ebc69707bd138e12a8099019e1a84110869f0d0a135427187150d461e7a271c4d50d421a7c34285d509c6175c65088870cee1f3422285d9814622a22ebc17b186a12b43f745b981ce24aa271c69f119217542718b7d1149138e203851913ce02fc18f88fb0d2e1cec2628ce889ab058427140cf819e1a143518c2d0c4622ba067c5d50d3e130c0678b7d12a5033e52580cf0d42276a110c0cd0f2609f431086230f521e8c201869f18961a842eb40558442053402a425983ea0b720d0c19b09f5026612a81a1013209c430b8259080e0314297899b0ecd096634f86a101321a1406687ad18521eac12c8525095a1e9a12cc0cd04e21754418825881331a8c04c8ab1019a13542ec869f0d0e16e41f58411140e2d3216accb905aa241a2dcc0990d3e1a1c3508ab704e2185c62a8aae85a7011449540998132146c13882d3091f106417842d38bde17cc51a4099819a185c138876b01321e9c34f87ad0d4216e204cc19504e218345e489050d42026417e41a184aa1a8c12a8685019a123c31281a10f2e2154139869f10b22c2c4298c691911068631286170d3e24cc4f981a10be62afa0d0c631018a101c1398cdf1972098416982d514fe068255fc69f0c2e189449989f304e60314203864b17c20ca4074812905be0a8c60482608c6303142038273074621cc3188c09175527ce06685d50f1e1e943d487ad0f4e141455f8258926718944998273161524ce34f8625019a1e943d680cd0baa24cc1fc8258926703342ea82590c8717541d18c268c4b1a7c34386250d42190a312cab1019a13541398523019a13542ea861718ae2df45a644d58f46187c3d4448f8a32090c12a868509b6123c1e586250c2e135434f893304e6101c062864b133717cc2f88c2a926703342ea879d0f321e943d68cbf0f4d135612a848f0d42183426a8b06891f146412a89330d4203343cb82731336182c247499b8c2e278a499c2550d4209544f9860d0c1e24ca3cfc79f118124ce34f86850baa266c5d184ad126622ea5c2c04100d9266e06685d90fde23043c28899116e266c46488d316f6083c09881430a120fb45c281b293e7095434f89f2974722fc5be88a893e7185c4f985d704e6278a2ebc0cd0bae1eb24f9c9f304e6106462549f3819a17543d287ad019e09665be87a084ab095451485ab019a14b430b840704b209ec28d8c550c9620c42f785f10c1627cc356899e93e728a412c851b019a14b42d5840704f6185c32585ef1446172e28d8407063e011467485cb0665176e35688d484b32e8c51489f304b216ac35486ad11ae235425685da9747187451489f304b216ac35486ad104e20942568b27104128a651486190c3a208a4f9c85b0c3a204212cc0cd0a5a096446185191746182c4f94bbd853620325d1c259118603342968ba30d4e27ce46b85d5110e19dc3e8844513e52e8e12c80cd0a5a16ac20386170c961e2c35d82590fe223541078ba31196277e28489de97472c9c2d54a2785361fca35dc407063e263427d80bf01ce131449d42598c3a207c066852d04b21a9c4138a49088a113440d80a30f69096630e88250faa083c3598ac50162207c5e682588b57289c30e861b103914b63d7861d0f25095612a82710c2e14b42d584170d76031450985f31972337c0c8c19102960da2509c27116c51aee1388617082e315435687d70a36065417886bb18ae17bc2f9803309fe097c09181f300da16a412d85d386820c5c51745ab8a5a03345368af90a360ffc1ee87668a5b09c406686170a5a284c20380c518aa2594019852f10621d9c51185f30be2337c13083e303220654093848d00da086c1a583930b5628bc64f85d2942703342968403019a14b41388a6d0a3620c43d087af0f4a0bc430588df923a1eb2296c6170fae2be420c8517832a146c13882f10d76288c2f985170066048c296806c912f0b7450981aa906704ec57544ef82f60c6464e425589de1ab45d18833177a105c248861704aa27bc46a84ad1802232a12ac4ef174620cc5de86ad082e186430d889704aa233c46684ad11bd095641984ef17462ef420b86ad0c36225c30b8254912f1f5c45a88b71896225a5dec0cd0f5e29b43d6861b0f460ffc62587a7095a2ede35687aa9747) (ReplayFast.packedGroup 6 0x6c609481eb115a09cc4618419036222e41f6841903d622b41398129118618b428c8a230d4e248a21ac19d0b462ad20d8c09d139104a60f588ad0fe2216c13988c3113a1e2420c81290fa204ec0a683ed1172259456787bd0a522ae20a6c44702760b8c16f8909041a07ec08d808b0e4e2c241da839b090104a613987f11186053445c83ed086a111446b86a711aa083c09480e901560b8c2498692825304a414d81b0886b10d445c4a738a0214144aa88ca829b18b413980c501d2053455b811c94330a4c421431789ce1774582415982b203a20f5c41903d60c5c28bc62d0a2d0c5e0f5804503d609bc3168c6303d609bc316841918aa01740b28a1880bb09bc3168c55018a03a4297864b0be617c408e83e300ba021c2468a2f067e0c5a50cc52f1255086e295821a8f831f041ea414984de18e4062893d0291273e2c484fe8ffb027c3a1470987320fb41ea46e9808a149e18985270661086e10d81b889e309bc0628ab704c10de6017803100c601943fe837905ad07ae0f5885109e223043f3862d04e610643848c4b1176144c30788a30dd21dd444480d301f2252c401828f00fa20e2459c2e30f3f01cc0a245138a26192a384c1eb09e223043f3864f0c5a09cc20c88bd1436183430788bb11462b3c2828537096222bc401839918de20e414786e9951e1f1a278c1eb0fce2144337862d04e610643058ca50c96146429188bd11762b1465d8a73107107ae316827309e21ba40f584f110b2247442644f18c5a1064139860b0c9607ac278882b0cb6146431682730832182c3378c8b0c9621542c7852310a61c245cf884e8e13259418c89f689e307ac316841904e6182c3258519047218b4139860b0cde322c32588550f3e213c4bf852310a507ae316827303d613c4374cb310d6519064648ba90f9113c6316827303d6315c28c81eb09e2106432087e50e121fac316827318ae1a9c20c86410a461fa43f287ed04721ba2278c1eb0832190427882730c5a146462b46e98b1e29f44e7899289e31a9c5c2862d04e6315c29186a70dd2028c11c84f10f9a04ec148871593ae2022278c62d04e6083c27889930546097c0bd82028dd31a9c45988b1116a32ec589464184e6027c57c8b4c83d729fc3748715083209cc3208c4b14fe07ac45088a511561c245d487c3129628ca0f5c71514fe07aa38ac4190c821a1e18f89648c8329fc374841914fe2b3c31682731432288c4aa85ad03d6229c4508c9b114a12c42828ba917361c543e141eb8c5a09cc0f5891d07da19043434a1994fe2862567c62d04e603144b2803314322b3a53fc62d04e61064305864b14fe146431682730c161a9c3f6864b0fd62ce43f285230fd225fc11c8b0c96731fac13986a70fda1e7c586c977016129fe20c827314fe18b43058b0c94ff2db453f88a711662b941f684730162242414987ca94ff18b4139860b0d4e192c5c2829304721404353866f16722e8c3b688611102326c2c7820f0b8217144c98b9f070a0d4c53f4ba388e618b41f689090f9a148c4bf87c8970b02c45628ae511692db631682730c16192c062879f12ca02c419480e902522baa4b2c62d04e603144b24b5d822e0f524e4c637018a25943eb82fc93372dac4cd82df13920b8a5a6c639018a0e8c55b8c3304c12ce63e2813b13ae2c4e148880095f3198c30982390c7203141d1837919722ccc0b38abe8a430c4c290832a95b70a3c3e9479f8c7203143cf816106f12afe33186130c112af648e8858956f181c604867895632354557ccbb10192a2e04e879a951305b43a144d5828e135253fc6570cb2311a539c291100529b6147880c8f3f08e41bc8adb04c11a1e058891d0d0d1906320879e83d7247445b40d183d6034252ec2dd05be08340a24a4b975222aa51ac28f101528ce14787fe94530a4c4154a0780ee051203ec65b045e2bac5918109028a0aac03e82dc93e700b45c246e98dd21fba4edc473116d0dee4278473032a18dc4ed85df0cb60f541bd882a93b711cc0ca863712ea1a2c151858904be181427f49c9841a2b9a4cdc12b026e1b024a9c28f100524ce147883891f31c641c4489386e6221e2398bfc86e70dcc55e45d5814617523ebc63714651e7e45b88ab1a0a1f3a38ac7ff051e1c2657280b08dd324743f1464184720a4c14788b70c82202a34bcc0f0e121a2a343cae5116d190e04e876e8c8322ac100847305ba0a8c130862581561a4a30bc09d0e81175604e874c81eb0e9407a45378ad626ba296c65b045e0aac1414111822214da289c5150d65068626281a089e32f343e544c382d61d12177c16d0e89096612c81b884cb005c2614149829221ca12ac317065908860ca82650371052604f82fc81e7054c0a4806c819b31a43d540998132033430b86b10d4a03cc1108a6d0fae28a420380c512ca00cc17485f304a90ba637482e915160b2212ac4070d621a9406289650c960ca417780e88443033404c86a501e61abc35882550442101c28942558132095406686a501e61abc358861709e217bc2f8864114ba144e449852c89e3095406686a501e62c1a12ac2d904aa30f430d8c7c84ab1ac435285d50d56138c066825501e613c430785128bab230c30d88ae8a27138c289861b140222b2289c9c9117113c630b864b0a0213c430d88f9119513c647c88b089c7235c30d88b684ab)) (q (ReplayFast.packedGroup 6 0x14bc504833306c6145e1ca805f0112319412d44ef809a09ec3058b628927146c3148a2288e30c241db4429872e177c28943e1845a1b6c36e43c386ee0dd4348425788e60fb44844055831e13ea026c04d10a21f9c01a881f056221a402a88c10c9e2f4c633898f14921a34299835d083a2b0c62e41698562124a02ac04d10a21f9c01a881f056228f440186a7117e2b144ab404d84ae013402a80eb90b2193c05187b9089a0f82026c04d02d2095c01a881100aa03ac15c882b078618a446d87fc8787095c01a881102d2213c3ec8855030a19bc645885508e6145a075c84f0fb220442778629013e1d0c46d8ad91055013602a83a7074a0e5c12b8169109e11cc3ec803510220ebc23882b905820afc41580a307861ee43a1815b0b021a9c42b857710a614243ae884510920a443fb8b3f0ac2073c56084d311ea0134024843d085203ac35a45818cde21540c28517191511c601a825702d2213c23987d91022198c23845778a1e179c2bb85808cc7180c42386910b3305ec2c48ab482d3015412b87d9006a20441d1862b0d0e0a8c15c882b0cc6027c3a1823f0b32236c260816910aa214c143895f13160c6447d468784ae1f6401a841900aa18ac1d18811013e1d0c343882b0cb6144a343c3a311b623ac42a451399c2268a15bc6290a25095e12b8035056e23f4158803504ae0adc47e8b1f0d0e1f3a47ec82711df2ea43da46bb90f2193c58c468798a20b7a12bc03504ae01543ea82b101462c7c3d842578d0e015412b86bb01622b9456286a711691aee0518291056228f458f87b284af015401a86bb00ba028c3da813b13ae095a475cb11148633e236ec2b119c51a1e01a80550dba028c5e9868711d61a9c0588ac50f9923ae051862b07461f2c46d809f0e79236e26285989127148c1fa46dd81461ed409d86a7138a209235dc0a30b732c7c3da4599847e2afa125c94d063e092a15bc0a300ab015442682b715790f8633b8858856f015401a8811056e0ae4415884d07c2213c1498b090f710f8602a82b7054600d440882b910561f643af84190b9a166434485b910aa141c408818508da08b42758319122a0f822e6c66f1915166602a82b7054600d440882b910561f643af84190b3221542dcc6630c16146459386bb160e0c7c49580e70e6a25344c586070756251c17f4599830a145e28383178b1e0c5a15bc055056e216428b80550b32215c15b8419006a18ac42c864f0fb2204451b846d09de14542d1c9a3108e1a34055817b0b1229ea2ccc2b70a71145e34a884e856f01543ec80351022106415b846d08e6213c28b849310aa259440844719622215215bc055006a0adc4278811109a1f6447988550a3211c228bc6a710ad13be479885488e30fb427742b780aa00d440887d90c161d7c4798855175a1aea02ac03500aa1f541588b1f00aa1f8c28b80550f6200d420c82b708da11cc3f286a70c1611c428c8b27160e0c7c2dc873488e31fb43f5897719550b864bd8c0b0d190ade02a80350faa1f8c15b87eb0d4e0b8409881430b321fac3f6874f0fbe11c43f2888718220c72170c055056e1fac3f180350faa0b842ccc5cd08e323f446d8c5e85c31a9c3f687d50fd60ac43a788fd18be02ac0bd898d0fca02dc1708bdb0426224a15bc055006a1f5415886a7144e1fb20f5c399073a02e202ac0550d0e015401a81eb1752209a0f5c13b15d6275c0f64055883207ac02a8471056d124e55085e111dd11c623684730f8a0ac45e989650f950ade02a81eb0f860ac448e8a17147a1f3c058819985221eca02ac1eb05620adc02a88ab146e22ac1588a4909260b7a02ac2b703d611c4239891d116e0ac451e891d10161e1c2368419006a18ac29c88d317a6233c28a831f00aa1cd41ef80c30c0601b45cc819909f514e62d686b288e307ac15b84708a5b0904475447198ce0ac451e880b142e167a15bc66f056e0a4c0588ac519350ade539847308ee11c41ba81eb0562034c11682930162196c3468ac50b46260415b88ef0a7217a41ce86dd0a5914e629c85990e721f5c5754a7383d60ac41498a170161289e2c7869089df211c44384ef0d2107ae01a881b0f6a00d40f5829301622cec51346bb8c562c1c28c86ba942f196c34749c986322bfa4c4c65b1451259618f8735049702ac31a824b049e05ec2f089890d1a11b42c48cfe9247083409b82e08faf04c467d468785622c7a2d1c0270052092a28bc91d0fdd0036006831c886b193c5ab897a86530c2426741eb923a209a02ec2b10556203a01ac41903d600d402e826f0c5a315c62a85170a56232c46888d5013e1cbc0b58aae83632b34369414d979a1f4202ec1eb0c5a00d413988c310b61fc402e87d102762cc455c41298522210a02ec0a3006b00d4022841903d600d428b82730c5a31540d2805d02ca15244954035883207ac45680350b4604a43f888c310b609cc316889d0f1205343e885190c96288c2f7843513e6030404e87d70e5d00d609481eb0fe21064461885b115a22743c481b111720fb4343839903d61fc442d841904e618b44688a73006a0ca451189550d4e232c46b84b10d26210c147853710191a4e32a8c6e865314a429188d51196083c50b41b184e6259456783290f7904a620c81eb115a04a42d187f11186216c44e878903621a1e0a687d08b47230c1f686871171) (q (ReplayFast.packedGroup 6 0x19a26ec13d0da508d611a85750d190dee01386e084b318ac2018a1a84af0eac06483e281770be417984d110d9019e01a80670f2e214442683f30176306c42c41db8872244a05dc0670b9a076c151803500ce2144426879707e602ec22387b90c16095c3ec829310560ae4408825910a60dec2b08cbc86f709c4474837a84b318b413889bd1056196c2928c5504b22154190858f160a2e7c236884f09ba1d0a12cc4bd143e32ca12bc03500ce213442880bb088e1ee4337829305cd02ee033885103b600d4426879707e60ed45c68397109e18ac05d87d904ae182c5148b8d109e0ae45098810817700d43cb8851171a213c1f983b50bc60e5c55683bb0b5a1d744248aa509de096442987b9052620ac15c8b17057a204404586d30d821c1437f86e30dbe1ccc05d80e1006e0c3435c831b15662cac0ae84ed10a913be1f98aa50a122a741f9875d108a212421c83b5171a0e5c427862b08062c545da812f0da5095e12b87b883b7019c426866f03b6322a12cc62b04af04d42018bb483b7214412b87d903b6178411682591021076e12b87d910a200d43cb81db088e1ee4514865b15b209644278811133213ba12bc851006a1e5c0ed84470f72110c1f984390eba2114552898904ad13be32d8ad70d1a21542c484fc86f721545b1837a83b70fcc5c6884f0c56076a12cc9750d1a2a84427858910f6215212bc68d09de1a3a0edc3b5171a0e5c2ef884f0d1e2a84201846d14d22152033c03500ce076c3d088a3115623b415580b105660ad444088610eda2ba45d48a490f86112421d8a33106e33b20edc06704b2095c46081db0562207c15580b1047218b415186b5027a2d6417187e700f209c45a080da8d6b292422987c7087e263c1ae82ab01620acc15a8b5b106e254a0edc64f0d1a0b7c16e898f1492076c09e812d06ba14cc21f8b5a8d13193c34682df16d62d644c78a49025a1b4c1ae85330d0f10fc387425780ce0964515814115d602c447682a30562209c316823904ae1fbc13882610156276212bc2b5056228ac44c878507e61a1c3e7899b04ae2762343ca2b0282275c4058aeb0b3d0bde32782e3027a29245ab8bd915dd096601a88df0f49019e33780671936019c45180350f42050433282910526325c57a40678cde00d403387a5194a0964148829b10720aac17b42599006082412c866381620a4c2f3c9010f8d172e05589dc85ef2b7416f41a38a5e1d9a033c03505ee0fcc0a08aeb0162172c15882b505220a4c2f382e300ce27640728b2f00f22b9c36f81a31545179e15a82b102820fcc1a185f500ce27645978ae70f66095e36f81a384ae111c0d145cb91da0bda2b7c305077513be23b897a85ef00d427782b10f260aac058860b05220a4c3c8878d0276095c4eb82f70f4513be277803505360a443c688330f2913be01a879111b21a9c3d542f794261e3a0d1caad017505362ef86570e3903ae17b82f3076e2182033c0270eda27643a34035829a03ac03388d7006a230c277885b1052172c40689430cee19ec42186510ca6068c3f8856f06c20a3c3e8813b020115be5e3889d10fa1e242b745cb913a21f43c488370b96112421d85768ba309ec62a4577978e15da2e5c837113a21f43c486770cf6194c2b681a30fe20804627456f8926313a0d1c07104f627f462b406781d622b446185e707da22e41f58035029a235c461882910b62f1c222889d10fa1e2433b867b0ca2194c2e8880d0ade15a42ae8c4f11aa07d424985290fe209ec5b180450bde05ac0dc85cb0e5e068c04e80bf00be019c0ac456f8f1221f444e84450cee194c2e886510cf615bc1ac89408927083424945e781d6053446188d7183622b22b7cbc70ade313462745d1978e111433d88370ada15de4888c4e8a4f15ac33d44ef889a2bea249c1fb1321053607588c300e2053424981a504f6152462b44938a4e216c58787f0829b03ac0388035118613bc0a681a504f61a9c2a48a22829b216c46187f1029a0a6c3e88d070a4d05363f8885b11862034100814d0926149e35388d48927203442d882909262362277c8ad10b6101c45c8b090fa213bc5de40558a36131402a44ef905222b420388b916121f4424986a711b22352101c1850405124e1528a1881d713bc07584931182214401a881f009a09ec30780690aee22f445783cf8c9e0ac426189a3079e28da277c04d01d600d440f8851092609ec46088a30c9e106427784e1117a18a415b85ef0be2149c2c0c2b118be1a340bd89ce8a4f193c36e44ef8c9e0ac41cb8399115e18ac28944e18c9e130e11682b10bd2138462f425984122b22075c259098613bc07544c384b20134277827b0aee00d4261860f00d2059413d8411008a14bc2c083330ba206e40bd8c5e89870964307804d00d200d4277827b0aee059420886b30a56011419985270ba224b404f84c28aef15dc41844ef84b2184c0268035082209ec03486a709de160613d84110a2f01142978a0906660c3c28b425984b2213401a881b0562124c45585810d2a22822c0c03504b2206c249804d04f6101c3158c55114a18ac42688ab0c9e1b741f085f109620adc453425989262af42498035009a247412c44ed8d1213b212cc259104d15de29586b284b309ec022852f0562317c0bd825889df14bc3de44938832013413d80350d4e124c2778165008a) (ReplayFast.packedGroup 6 0x11b460e88b7036a0ff20dbc58913fe22dc18f8a9709fa129c0db445180de146c31484ed08261a34347858908da2a5c60e88b687af0d5c03784ed0b1e0d4c413837d8d2208b428184ed092211b460e837d116e304c4e4824e86ff0a3c3e7435780de13b4158882706a7104c0d1433b825a137217bc06f05ee09ec61b87ac85ef01bc2768c370f0a21e444c87ad082e08c44678cbb10160bdc14787cf06472a842ef86570cb20b7416f821303fe04ac489830508a20ee217bc06f09da105c15881a3104d08c6314851b0c95067635687ec83170a4c14887b10fa60546104890080df13b4354806e8233083c08c89010f9504661498119041e24040cc4119841e32ec48087c8821f2b1446340c798be060415882dd0d1e1a3410681190e6d01be27686ad00dd027656d87b081370e641f783d680bb0a3c02e406f80de1fbc4698ac3018e01bc3f7809d0f0a226427682a30d0a0aac05882b1104e1e1c469810f0136104c18c82b5056612445ac8b8f01161c9c38f818b02a222da0c5c39907de0f4c1ab847908b1043e44c88790f0a136c4648509056a0acc158820f16b22b9c36986ed162a105459686590736062c1188862818f01bc46987ef013a1eb403ecac30c520a8c15582b10162209c139823904be09840cd80bd0edd01be04e84ed00de1fb43c0889510ea01f4344868505560ac415982b5149202c4412844f087e031c306850f131e153c4ad8303124e22d41ff8150818f21d444a87810fda231c5ac86d480fb22543c087ed09da12443d58a8f018e01f435a8273104a043c633407d8fda231c4a5807c818f18a415182ab056202c4412823904e6097c130819b017a0062037c64f00de031c0ce898f0d1a16cc16e419d8fbe1f6c3a788ea82a31c5c01889b4818f01bc561864f0cee10fc22782ab01620ad41598b8f041e1d645ec82f705c604f43fa40a78c5223ea037c64f1636193c04e84ed00de1e3c053898f10be1ad413987d50d1a16cc48740a78c520a8c15582b101621f54139823904c2097c05e819b0e5901be561809d0c520a8c15582b1016201bc3a3875504e608e4130825f017a066c37c406f8562027431484ed00de1e4c20b8a8f0f6a05440ce860d0a1e031c2768491014e193c2768677086e12f4107864f05c601dc0d5898f02f6153c2d784fb12b61a2c1918b64833b3434410406f813a13b40378273151e1e3415580b10eb231b2063c4ed0922029c10782e300ee06ca037c2ab016208e4151862909221a1416c837904c2097c0ce819b018e0304036806f014d05a6227833a818f1a1416c837905460aac058823904c21244053806f018e01b2053ca8f014d027604e837f0fde1e1444c88d3119e05a4413827306a61eb222cc459171a11f21a9c20f05ba163c283820f0b8217141a984ed0922083c283858f05660ad435b437f813a193c1bf874f0fb61f7c3f687eb112e2a84475c64f056a23ac2ba8c4d131d225e327878f04e624543ea47fd8c9e2d5c158890f095a0b7c33b8bd9042604b4577437f813a0dfc3c0889510ea23345e9882504e61eac3fe84c90d1218b4276849105560acc15a80b104722924227843f112e083416d8ae7188e022c37e85950e4e193c345847d07de249c5d8830c912f292421f844f056a0acc47a82e3027a2b9c623808b096e1c9c32784ed09221a2c23e839907de17a4118803715c6225a47aca49089e165432782e3027a15d4623437f813a2424139837f0efa224443887a90d12083c475437f813a2424139820f15920dfc05846b78366171401c86b686ff0dfc56182b3056a23d43ac828f05ef083c3fc87530ff60bda1bfc5070b1e1d1c3ce837e813b027448887ef11a6233c0b488269223027432789110faa1fb43f5891585622a82488c09d14ca24264848bcf1045242610781690eaa205c4098ac305660ad417b8169102e1d542c7850706ff083c54784ed09220b8c053807f0b89043e5b582df021e297204ec4ed0c5a027447d8cda813b027431684ed06fe1df44488871119e23345b388fb11890dfe04e862d09da0dfc46988fb0ff923f614788088ffb193c43a88950f02036446389af0d12155c2b482b3056a2d6433b843f12b10dfe04e862d09da083c56480b10ffa23ec1078ac9016208e4316837f11911ff631684ed0ffa23ee2098c0091eb2e3c107874b0f7e1eec56188eb85660ad417b47fd8eb22e3c1078caf0f920a3c402409d8c5a13b43fe809d11d61e3a04ec7fd0c5a13b404e88eb0f59029e1078b6b15860b8c15a8144813b1ff431684ed014e1eac20b89550a022a3c3e687ab0c5a13b4248809d003208ec03e8201147a0a8c5b840a7841e2b2405887fd0c5a13b41d78ac30546029c475c417180121ee14787c4814f08e4130808f014d1ff666d862d0ffa234c46788c9158a02c4419c23906ff0dfc54947fd81b21ff44668d0b11891ff606c84ed09221ff44638a8f0a6e01f640487cd112a1e04147807d01611ff61078ac9016232bc4c78565100a2a3c399c28f0f911bfe03a88e48dc328541dc41e98c6e0de40ca84170d5a178428d82f10bde17cc0228ab5196606e40f480610112174a36dc5e1082e1ae629782d28323105c3168a13018a17cc0c882628d6b105c62545e18c5a105c62a45cd880229d22bac43f0ced0bbe1778171013a0a82277c63713e113b634283af05b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2641d186dc8987130c3d240cd8f1e1d9c178852b019a1ea2270c29315ca1e52132c79305621a5206ac0d504ca1eb215bcb1f0f19099635387ab158a1e5410786a90f4a2f3465640d589ba069404c806f0f421a1416c866f056e09f427887a517521e3413285190d6611443d180d5097a0fd42e48b69198103563d28ba90f1a2b943ca8c6d034a1a1410080d484cb13c43d28ba90f1a19bc04c806f0f42183c34282d909c2148c359850f08d2117c13284bf0ae60fd2287c89f049205942e7852089c31ea43d28ba90f1a1e9c28284b10b061e44535875b072e116427044f1813201bc3d08a6b09e2312412444fd8a9e0922278c7a7098730dc5db42b78cde137404c806f0f42183c34282d909e21e4c2618bd3056e1ea2278c66f09ba026403787a10c1e1a1416c862d14361ab43d58ac30c5a026403787a10d5a1eac26e860f0c960a8c15587950472097c0bd8c350a461e9a276c79109c30a3c3ca44dd813201bc20687a089871e4c3568bcf0f5512d645b80c50f59129e04c806e86b70d6c0804479860a157c370419985260662228c63708a1116604c869287fb10141fe42218c6e0882030c23900c10df6310837c86e70fb41b942d58c660b521e1cae90e350b861e182e087c302641f042e98132144a135c26b05d111461fb888e885318dc65944278c722b4a1fec63909e108861348220862f186418b43d78c32304a1e7c61b079d0be617c84b480c332e4030437d8a0a2ffa1b9c61b110d0b5613782d486af17ec527406b8c3201aa19dc0990a690c8e04c8a10805700ac1b942498a46092208fc633023d0bde04c89a285df026442342578c72095a02ac62900a90b5e3198a2c83e718cc44d41a18c6e0682034c60f00d106d60c38c30832315ec590414d8bc60ee209bc13705c502a60128a06814f18e44db406f89da1ab427686a9014e13b403781910c1a0d4c41382b10646234a053c0a701520644037864f029a06d4158822d13462f5c013893f0d76317c58d868d0ffa05ec2c48905119906d64128cc5131d053603781910c1a0d5a053c0a9032201bc27680a70f5a053446740a789da01bc0c880a9036a029c13d87ab0eb205c43c841b5919a1d6449b414d84f6029a054c4ed0d5a13b435480a881af23643c840a980de0644292860d09da02a40da862b07fe1d9c06b88d3104a193c36e83970985035e0c8860d00de149427683ff0ece18ac2c782f706f20ac42768491134610a4261869105be04cc06b814c836b02a403781910c1a13b40da88b50826068c5dd8824836b0f5c20981a3183a0bda054c06f06fa01bc0c885250c1a13b40da80a911a60b5c19d88b4815313b4037819109b6183429281b502ca07cc1d78ca90f5a25dc20b804501620ccc25580e9011e1dbc04280a883e707cc16c82b105de1e4a17bc827102e1d5440982f687af22dc3b8888510ca0bda1bec27b04e21eac3d6879306f30ac4654433b87321382191c8d902e2202a16bc8250bc21eaa0f9c60d06a506d631583ff0c95064627686a903221ab4276419180de13b40da85ef0be617ac2f881f311a6231c327819108260cec412832305ae233219dc2b117ae144c45a42d78c9e21d444a878105ae165c16f898f14922a4419d85690d0d0b5e32782ab016223dc0f4c94b036f23f43e641918c9e01bc2768685075e0b643d5841704f6064446681e907ae20920c8c06f0f5609ec27688c70d0a0ebc16c84db096206dc0c8882483e706d42f885eb0be617bc03784ed03e623243bc886d111a193c16b82f7118a0c8c410841307ad0c8e28d8271032a097c53084f685ef23ac65442d78c9e17c42f585ef00de13b434283af05b21e9c20b827b05ae23140f483d710410b5e3d3864f00de13b434282d717f62a8216bc4db04f61a141d782d903230de40c841f3836a17c42f585ef00de13b434283af05b20bdc1918c37119e146c0f98827082630744cf88b683e7146c2f585f30bde0b6413880dd032a097c09184f7054607cc16b88d914690c8e17b858f18d20c8c41382b106f90c8e17b85f10bd617cc037827109da104c44c88790f0a140c24883fd0646163c55086910bbe195c2368c1306321c741ef83ef116d0ff6151825f02f62a4a17bc5eb0bde01bc2768685075e0b6417b8c370f0e1eb4467827b03d2209c158851b04f6105c4d18c5f015605ec27b804501d2260c0a543d78dba160217bc06f09da0ebc26d8c690f0a21e444c87870f5a25dc13d8cbb0162202c14787cf06460ac441381918322059436d41b580de13b40da88d3118e193c17b83d7119a18a428d8353104a0ac45eb88b507fe2de42d143d78c9e13b425883d7104a0ac45eb88b50c560ffc1f043d780de0d5e1a984ec85ef231c03784ed0f56105c13d8231119a12c40db8353104906de27687ab082e193c2708399116a18ac1f041b580de13b40da80b10cb60aac0db88c90ef221b411782f715d604b409e82830d1a28dc213843485ef1e9c4bb841704f608c446241b78556196c03784ed036e30dc4bb88cf06a6114441341b780de13b40db87ad082e09ec4bb8231119d06de32d89f8836b01bc27681b511921de4436888d036e0d4c3fe8820836f193c03784ed0f4e105c13d8231118a2a8403784ed0d0a0d4c5fd41b580de13b417b8c3706ae0f5c46786290a360d4c413822d082614ec0db869109da) (ReplayFast.packedGroup 6 0x21461080a105fd059e03780d1029701bc060814b02ce23220a5c06f0c1e03041a9814b00fa104c3568825183a099445a414b80de183c060835300fa104c61b882104ca307445840c180de1ab40db814b036e01bc16c834f0fde0de4232824909ba119461085f90c0e1e1c147880b147a0a8c0604379841e01f448087ce8183183c20984650182040c050828702c62cca1a7c06f01a206da15bc7bb051e1fe20f4c54f086e09220dbc07d0d5a0adc46988750f0222543f688c70c9e06dc05882ab045e29245ac8b6b164a022c141898f1522108c63b41b7836e27ac0f441b790ea1e0444a894b036e263c5488196856f01f415b88990f0a23243f78509041e2b1448080b10f9e0a3c405856115862d645b582b501161c6426985c7069e0f0a15bc07d0c9e0adc0588ac513f21fa215bc2b7186e1fa215bcc370eb220145c7873280df026403788ab06f20ada0cbc569032d0de604c806f00fa124461b88a50c1a148c20e87e306a6206c1588c1d06f2228449f88a7063e316220ec64f10c2220404c807d131e1d645248bd90ac61ffc5c787c308ae0a3c20e8a9f016113760e9829c8987130c26b89eb0f89130e2dc881e80cf0264342806688f7083c2f34461887610c62b6855b0e21107e1fc8265103d102e5fb881c87c318ac48542358c3a08d21e7c09900cd0dfe4f5837e82cf102c03e816701620aac32d822f079e209c4ff88b7074618ac17443cf8816183c17886ad119e2a84469416788161e1c30783cf104e0ac411683e10f9e27fc45b86ad0746234c042816687c30ac44f543cf8816183c316823904e20bc435688cf11a632ec405828f0f9e27ac151825f06ab05ec630431594d61d6a0f6cb5916dd079e3278b1a833b19dc224843b08e6193c04c8b9f0d2e14cc4c7417f82fe311a0cdc28f0f8d05fe2ab89ae81af035c0bf4197920208342208c4682ff11642cf416788ca043e1e480a105f503de2398a3681af26bc5248557083e115a066c20d026d031e03b81aa80fb1a1416c80cd01ae0f8403e80c704f614940da86e8818f01f41f082d90d0a033404c803501ee031c08787d50fd60ac425e86a90fde193c17785990d19043e16c80990d0a00d435682d901321a1401a86a9021e052e06888d2821f083c068890f104d03de06680990d0a0b6401a86a9019a01f407b87ef018e2f4c41340f787c201f4068c98f14d613f2063c0990d0a0b646888034818317fc335866d062a0f2203ec07d019a026434282d9006a030435488c880fb030406683e100fa026434282d9006a1ab403486a9119e234c65d880b02d6027c3b7407d819a030406380990d0a0b6401a86a90d5a1fbc467807d11a5031e06080cd01321a1416c8035018e03440ce82d901321a1401a80f70d5a23cc41240f785620d52068c0cd0182031c65d80d10fde1f4c1488b0c81a332ec5e78ac503da209a063c0990d0a0b6401a862d04e61aa435687ef11a62b144198840818303341f080c1018e026434282d9006a1ab44638759100a027c0b5873a818f03341f080990d0a0b6401a80c10d5a01a40638c371199031e04c868505b200d435680d718d2031c4128265079e22d2063c0990d0a0b6401a860f06a5030606683e101321a1416c8035018e1fa406088c501a21ab446340d1841e0344487882081a318a41398ac305460aac058823904c2097c05e819b0e7503063f4877b0c1e0b6434280d709b605fc31682730d5a231c0878ac301621d641518239100a2744130825f018202f406880f70e76059c0cb8609029601b4335866d072225ac0f340c7819a0f8404c868505b200d421886ad018e217c4c740c781321a1416c80350c1e30dc44a8781119a031c41282730a7510c606683e101321a1416c80350d5a12c426d864f0d0a0b6430780d701b231a43f68bd30b062094404862d04e610c423089a10eb511862c188090f0221d425883970746116445a883f08c20a3c3e644618c9e02645288a91146e165c2b4892308f510c634282d90962136c04c803505460aac41f823904c2097c06080bd01a203dc3ad845b08c211942188019002e19ac14340f78c0617fc14780f687c30b6434280cd013200d403784c310360f84270809900de1a1416c803509ba1f8c35688a90eb2335226ec2b1013201bc35684dc87c3026403782d90d0a00d445283e109c31aa445544dd958622a21f0c09900de1a1416c83e10069031e32782b101322f3c54880c705ed130e04c806f0d0a0b6401a862d04e6130c47d88a489870264037868505b200d435488ab07c330dc15bc6ad1151035e20b80d5813200d2066c09900de1e8406a878f09ba03343d683e10f260ac415b86a70f5605c406b42b781aa1e3c26e80cd056e1eb404c806f0f421aa43d286a70f560f843c982b1013201bc3d08ae5163e1e543c6808519810ade06687ad09ba03543c7809900de1e841f087a7056e1ea448687a2856f026403787a107c21e4c15886a90f4a130c3d184e1056d130e1f08c5b06321a9c4fb87aa87c3183c0d140cd89ba03543c7809900de1e84307864f019a1e9c29287670f260ac413287a3079e0bbc34687a902f61624314890484cb18ac27840cd89ba035404c806f0f42183c066879309860f843d4862909e209943d143e181aa137404c806f0f42183c06684c30f26193c25882650f4618ac1f044f18c9e)) (q (ReplayFast.packedGroup 6 0x25c4f483f3012e011c01e89e113dd00f615782ad054a011c04b88990f0a27a40a0843917820b8c03c86d101161c4c393848109460d440df88d313a6083c01e41258282011c1078124837f16b41c4419d90720a9440f413d870a1292099c2a5104d00f602c86f10d821b240728125037e000c01e41258dae1c8c21c80e51652120425186c5003a0edc2ef85e30a81025e02380970f12227443e8a2b118604cc15382a9024904ce02380971086026443e889d0f1204cc1cc83ef056a04f446a8a6303ce114c3e88a6d03b2067209ec047012e23c2099c097008e0a8c4218a2b1186026444e87891172071c12186ad11aa07543f8813d138a20340998259851e1f420eac84304720ffc038827119a231541a983dd0a5e29dc12f88cb11a2222c0bd850309620e440218bb30665071e04b80471456230c43e889d0f1220a415682af024b07b42ed40978d46025c3348a2b111221a43ba8839054e0aa40f68454812f1a8c15b839907de0264515888910d21dd415a80970caa0a9c12c8454812f1a8c1558099056e0e641f782b514561dd443488890796090c151883904ca079c53181d508a61f1c04b87e7027a254a04bc63301a609c418a89bd03e61a7404b812510d6122c147834b038d0c5631980d304e226f40f98097194e21ac3e3828f14810ade3518a2b111221a43ba82b7054e0aa40f68264856f1a8c51582650b5a0aac05888af0eea2224319824305460adc3f387dd027a200c480819a827b159402389d710fe04b409e8bf0856f08e413889bd04c203243cd41e794c610fc0f3419d8aca067215ac11b16b90ace0868ce685571a8c15582af055a0994515888910d21dd45ec816903222b544a78b5a855728ac40f4265945611520dbc6530ca206da12ccbd914c615d422781b683db06440f3cbd902d206de4898ad5129d06760ee81cc833306445488913032f113c2b4867a8323194c2ba418b9636193c44c417f80f223920b3cbd50d19054613783688233003c3b040fb98d61e4207bc3f11205035e2398a86813b10344e6406f8792019e1878970809301d4080404780fa034c34282d900de011c30580490c56100c04e852f0ece19f4340868300ce09241d18c5b06320c7c06b81410cca0a4c052801304820244047860907c6131c1a5854b091a049c14340d78cde207c65288bb117a0ac428183d6813b012420180470c1601bc03e80d305b2019c0a5809d04fa316c4188683064a301204ec047009218ac16c806f00ce1a9c06b807d09be0e8c03e814105220a4c11c8abf06de03dc3e987b102a21fb2024c04700de01f408c81a502ce02740a0840b15ca0fc45fb80b1166e205c14882930fe6130c3da82b50566310448080790d8a1b4c00080490dc6237407880fa82cf0464023860b00de068c206816682971a0434182488233011c03e80d70d4e04643f287ed15ca062c058411980fa2e140a082910e2a083c48089d7033103de148829302321c5206bc0470cde01bc03e87e70d4e32943ee8ac50cc5017610487ec808f01bc03e80470a5e0174460817f0c1e10343b3854c80bb011c16c81b700ba035c44f810502e20a8206bc07d00de14bc206860f0ece107c0a08265104219944a587f3051e23ba02ec1b701a2011c29781b7081a183c3b386850b5601f4037809d01ee102c5fb86951752252c3da805d0fe502764578c1d103d011e0a5806f00fa034c16c809d01ae2304469817f008e2c2c44f810504fa0a7c15087cf047215fc44981d10bfa02944f580911289011e189840d0a46183403e80d3116e2b945fb80b1104e18b411c804702ca12f44ad858b03220e3c113417f894e22aa06bc1b701a20272023c3130a420cc41c98046813b052c037807d036e026404e88990f0a230446487ef11a605042948bf715d6209c058862d1662035c1e58451119e12c428289d710160a3c3e789eb12020ad4159820d0da6294426786c30db20d642ca857081af01f40a08aeb01621e1444c88b707e211cc16f82b50566275c405828f0f9e310401c808b09460d4447c409d8d0a01f403781b70c1e052c06982d902fe027412c827d0a32114204ec06f029601f40db817f075e035c0cb87e911da0aac04e419780fa05041d1860f081a065c32088ed055606720cbc07d0282193c4a48aeb01622ea40f3819711d9079e3fd828f0f7d065e15982b50c9e25245d482b7032e0a3c3a981ec832f1f2c25885050629035e03e87e710d2222445d88bd032e12c44c785050b0627ac2b4880301ae1f1a0bfc34f02fe1fa43f28ae5013b252c0588ba9013905fe03e834f028205fc458864115ca0676058828f13ae20120bfc07d0282193c04c894915d602c41bc83f103ce2ea459b8677089210ec15b8695033a136c0bf419d8c9e06720bfc64f12920dfc14787f9100e14145ac817e86ff1f2c3dd850517ba05fa1bcc801175221ea1a7c64f00fa1f9c45d8197147a27ac40187c7051e02c41178a4916b22dac5928283131e2a44211856916b5065e44488690eea01f4155894b0162200c147898f1522065c3e340f78d0a2fec07b88b0836f01bc0b3c68505b20f3a0a5c06f0d0a0b6429c40c1986e2292037c6a900dd02164f587cc80df0b64060814b02ce021403786ad11a502160b8829c80df059c16c806f0182052c3c3860f06a6209c158807d010a0dfc150408588ca) (ReplayFast.packedGroup 6 0x5c4148882b1916214c307809f0f2e025404c8aab12a210340d180cb1022215415c80d703ce213a077c743012a05dc3418c20811b21640ad81c90fb21d74424884501f2028c1478797105603bc5248a9111ce0d7404640ef8d5a2142046c0990c9e08bc0ef8afd08761afc19c87110dca1bc40e0808b050a00e409f80ef011a036a0efc2bb0502077c346439d8c5e16821c9cc890e8605ac3fb894b19150e3e1898603074a28742c58573154d0e264a883798de630dc42c40cb8962140c634875b10b2118c0658aa886df027c1acc3590fed0da634f86a90069032e23583c701961ee207bc0710c5218b431588551022213c05980f686b305bc3a1435387aa0f4c05b802a86a331844fb8aa1160a05ec18c82a308da332207bc58f0a0e06142f240d58d161a440ec8c0a8197214434280d50f2e04d421b80f7109e18ac1e083c5086e03e442880d3026a032c1a884a08197213c1c086850b5a1acc33f846708ba2a9c1a9852f0a32148c3ec885510a601ac4fb88110632032a1a9c32b06320c7c42a89f710a612fc1fa435188da20d41f1433b90b616b45d484b8864b011c35587f685b718bc5f5405d84020172125c2d1058e235c023885883f30554079803483cf0e8c1fb824a836f0abc5a4419f855a07e416e419d895a236415781b682031a7c02cc1010d461f9c0a087ef0d421fb402c80b10e9e1f6c3ef835882af113433d405982021fbc02c86a30fce0504121827f0e9e1f7c34281570d421fb414787b1089a0b7c574837902360da202cc1010fde016416c80d30faa09f435187e7028206745f987e4833b20c4350850116161fa442f89ae8203016434280711106021604281010162079c35186a1033e067440f419f854a0cec01380b3015e22dc45a888510ca0dba080c6a106a202140ab86a315ba067c0b881010f6a209c4128821025b11344b0410185be04b41f887c5116e040445a412d825a037c05988b6833f1a84342819e825b050406f80e5004e02cc3db88b5110a219416d40858d0a1a8435180850162079c096819d828202645a982df164a0a944098817104e0d4c412412d93de21a44448775033a22fc16f812d06dd0216069868500b21a8c1fc86a107460264038815703920a3c56e819f02e212540428319063e234c46788c90962140c27282e30b6623a2042c0d3092a0c7c04288ed064a113408089611041040622682e303b20d0c157810117b219ec22083610aba2d2a192c7c918d21f2a042c8250f9a1e0444a8085089a0ab415781010dfe0b8a0cfcadd13de207c43488890eea22fc0cf87c682ff074443540c9847a2a0a02cc03d11561f8c430876d1102055c0e4832504e20324450817f02820fc402c80b1137607ca0bfc03d0711016616f805902fd032601e87e310c21db444086a31146050435088a901920d661ac82de819309c4342807101620b440f989bd01921d32192c03d115600f440d88610eda22041c4814105be0b6c19243898d0a245a1bfc55d11490de60ff8213134d0dbe117865512860a0c16e87250ce9016615382a9045e195404c894305c6084c02c8bd90cea1bc4626839f08461a4c142815f03810da625085bb0cf50d66154835392861804171417f85520a9c171817f01c9067e4f582af05c61104626819f15a90d461478156869f044c43b43258d4222a218ac0ab05ed055e18a803d02ae1f4c19287fe862b0c5435087ed0d4617d43f3431582ae0c54192c2710c66318a18ac6a1007a22a435185f511450756385865318a5055e34f815703aa1fcc35085f5104907560ab814105be075440581570ff61fe43a986a110120b6e57482b5868608520eac15703aa17d435088d283ab050416f86a10bea2ba443a88950f02081c10a415782ae1a144f78685185a0754351880283ab1a8c0ea88d908a907563ba888910d204b415682db08aa06de2b2867b0cea06dc0e3c35f039d06fe65d88c882af115435189d3100500f602381c701a601c415a803d0be6182c46b81bf03aa20a43f8827102ae23440ca83dd15c1055e0e38047056a235401e860b11ae1834092cc69119500f602381c7024a071c02382b5007a07543f8403d808e071c01e81571172135c1a9882882af071c02382b511aa00f40ab8ac30fe107560e3804703aa23520abc315038e011c1ff81570ecd0c560e38047056a20a40df86a911ad06fe01e82f7015e071c02388d510fa22743c481be856f28ac46b4125824a230a15ac047038e00f435688ed11850aae47380b084cb2c2445b41c78d3e071a129c4430add07b6055833a83cf08b4117880e838f00f40e386a311da23020eac03d1585071e1d780d30d461a841298a2b0eea2224434803d05be0b740968096837f12b40f6412985a2097a092c03d11d9025e0b4819115a900f601e8047012e27bc2238b8d024900f601e80470fa2011c04b803d11ae27bc3538ca1028206fa092c047012e27bc01e88d70d4e328416c812515d20a940948c98824b0fcc0a08047007a21f444e878915d2076409241bf8536274c4064157834a152201ec69f0079049607280df056602640ab822f05c6274c03c86d301160dec092865d0dde00241ce81c10a7e17a20abc0470686269a01ec1bf012e00f40ab41bf812e27a40a0803d104e06fc35088d3008e01c404b82a305c6083c3f785cb01bd06fe1f989e8807b))) (q (q (ReplayFast.packedGroup 6 0xc43a180470e5e1a8c008800f0e861e0c14687490832016c019802d124a146429180950ef62f4402c428d808e01c4008800f00b20194031805b006600b4017803d12360c3c206832d12160e2c3b98bf50f3500c635282670f0600c414685190efd0a363c582bb0a461dea018c06504ce0d042d48033006213e404a878b0f060a343bd82bb80d60162146c05900ca099c1a085a9006600c427c8095030a1e2c3c1858f051a1874306831109b212bc273428d806600c4280850709f21dfa133c0590022003c1c682670806106420684130ee604643a689e10f350896008800f044a1a843a180470f150a163a68419007a0462112c52b006200b413b822484cf00cc0168529066501663ab862d00b21aac008800f0e86011c02c8011001e1a7c39740598f0e01643af82850ee60a343af8757005e00c412e82cd0f160a8c13386550022003c35889750f350a36136875680b3004400780470e5e0a3408c80590022046415d8777008e003c163c6a30e5d0aee008800f008e1cbc574820f0d421e0a146c78704ce004400780470e5e1a8c3cd806500c6016c008800f14422e0439e80a312350a1613387870caa1d5c0198011001e0a143a6828d0e8600f43a480470e5e2df43bb84850b990a3604c8757006600c4017826d04c6097430382a3059a0fa45bc878a850b00cc01783f91215099e3ab806500c6016c4718285005e00c416b878b0022003c11c8267058e011c3a142858c5a1d5a04ac095117a1ac41a640d9808a0314135893501e5025619d828d0f520b9404a88230c5a09cc1ae88cf01b223143068921051a10643d44095876e0b943f5833b119a0aec42a820f179a1f2c1428095114e0cec46682bb10aa2244438877d012d025619d88cd05ca1fac15d885507820cec46683c3119e0edc04a8437073d0f0e15d833b119a0b943f58855012a11ac1e0cd070f950ede04a8437107a0d744a188ce871f0a9456142e585ca233c1aec28d0f52124415342e5812a10dc19d88cd06ba0cec4668095086e05c41db428d85760a3442a42bb812a10dc35586a5119e292446840d9919a157406c4097978e025c1c742a781320aea06cc4c901b226ba0d8c2a9054e06c44a1426b880a296204ac26b012a0b921dbc96111890256453809909220aec4678445012a250c41e40958132124415d88cf114e111419d88cd012a0e7e147835d94ae201a04ac8a70f96026424882bb119e111419d88cd112221c43be88f70c9e234433d80950d4a2152172c26b114e1ea401e88550d560b9215dc6ab0d3e00d2135c26b107a0d7442a804711a20aec34f88ce85770aec051839e85770cec46687a9158e0aea1aec26b107a0cec46686ab119e195433a89f90a9e0924462428d86762334563835c84d70edc403828d119e0cec46683c10f5217d4135885505161f2a146c3c10f520edc403828d10aa05044eb835c87830edc403833b119a028c3e5826b119e124404c869f051a00d21dbc28f0f960edc14888cf089a1cfc19d88cd12c205bc46243b7851e1f2c19d88cd013e1ea41448855171e0d721cfca210f950e4e30a89191406136219dcc81008e0cea1c7cbd902d2064462743898ca610ec3394369888e27ea1aec04702022342015c02b07b10d3642a80470d46234219dc6a111a10af62228526857704043d441138cee118433a40ff822603fa142c293119d0a0e42c80f70aca263c42d428181320ea41ef8483090e00d205fc3ab017e0f92135c44d14ad093612686af04f222a4135862910b909ae2088783119a0a0c3158281018a2adc135428385061a9446a82d9116a1a5464542838d6222fa140c82511e61fb2126c27905b2301c3078c8b097209345b18c7c849b0b6434a8c8883cf01a4208860f0346145a05cc251049a045c05c41c1851202c209bcbd908820cbc4898ad5026d06262f58a0e83070d3400b801505f60bfc1e4417f8c361f020bac591030613aa0a7c65b0e6104ae13980c503e504a62c28579154d0416354869f0209046e0268104822b01344264105879e216a081c27d036903de42b8c8719121a8402683ce81df12e448e8c8881a318cc09440cb857a0a0c08a868e812b0cbc0468441027611341718ad50b76046c250408d88820b7416f812b15a901de02388ad007a1eba02ac4070c561742026c07710a6015404c808d013e028c3a1816f05421aa434f804d1555023602a8797011a1f6407b807710a6183c3af840d0296148c325885904fa034442d8095020a0294150829f012205fa04acc210492025417f81d3014a058c14e810310d5023603b88530c1e215c28f8c8b1912292421b838f184101de02a8099099205e40ba814f01961a1403b8035011a216461b8c86819701543ec80cb0a123222065c85b0d3e21646858c88811b12444a84077814a0a6c42c808d0c9e18c202ac055019605ac3fb816d10a6004c28d81c080ab032c0b6828103ce09c4408822d0132032c0b580ef0f2e004c3fb816d10a6056c0d2875d10920e4c65d885500aa0c7c42780b309ae0fc407080df04a2078415980770dce0622140c85310a21ab41c4885683cf032c0b580130fee05b442981b500aa070642a8cbb072503be05183690541032e3a180a10f72032c42c82a102e2214c07788570aba30dc33d885b089a30ba077c0a10f7216b464486850675032e3a1866f01de) (ReplayFast.packedGroup 6 0x71c359437f85b615944d785090fce0cf41c942bb85b6200c0ce88bf0aca1e9420688a3007a263c37942b1808a05b404f806c802300440cec5ad068d004640188bf00221e9416d8565111221a43ba898f05621f9c102819d0de50ac619e82ba8023034c16d8803117e15941bf888910d21dd400887e7040a07340e7898f03ba1bcc15782c70f3e275a008c2db100622fc2b2837f111221a43ba83e10562082415782ad00e2004445d8cbb00d2228c0e782e300e60662008c20905b609ec069856511121dd42928c5518ae0fac45180111166073a210c4c1012d0f86401885111c20b6c3ac88be879b09ec1cec41908810e4e4a586f284eb09d4518415982b2099c1ce437f90060dfc46c834686ff214440188e105b6263c2b283468693114c33d43478972115402388c2867b011c19388c2812b099c1a68094864f06940804301863e02fa17fc31f076e125217dc3c30c5a08ec304404f8076013c36686c6801f09d4007414f8132053a131c5f30bde0f040ca826f04c6097c0628699090d0b6e4f7804718e50b2615c8cea858f2b0c15782ad026d071e33a8655016219ec2108bd90f4a040410781c710060a3c23d41c790d2222448081c708ad0aee4708850849b18ac2018a7906ba12042f7845c83cf069413b827b10ae1eac023810111a905ce1d7840d115209dc5fc88b50c1e08c4358860f0796059420681e703461eac059882480f31fb444a878102e609343f68173096222543c08329030a08b404c825111e6045c4d581af03b201e4680424d830a12c404c832312be06b405980af06361c1430881af0072022a06cc24d0f55003e00780d8851b003c1c941f9801e07e2142c00f09a9043e007810e8437003c10d40cf801e033a079c00f01e5088600782208433003c10c4255801e24ba112c00f175d060e0078866823f003c17d4097801e0c02036c00f1275019600782fe80c7003c164405b801e241a02cc00f123100ce007806c80630dfc454402f8d5e1914231402d807a1d34017876f0c26034c016846b014900be01e874d081a003c01780470e5e00f43a6860f00e2034c17f8301067a0d1c1a482fd0306029421b84650f3605044a183cd023e037c3a2802301661d02017c00f008e1cbc01e874d0c1e01c406982ff06020cf41a3834905fa0fac0c180a5086e11943cd83f10e82250c24a811f079900b6007833d068e0d240168743007a1d342068182805b034c193402394b60f92008c453132d003e017852f001e00c4146805b005e08941ca8033005a1064199400f8022003c146879b005e008c352872f005a00c402d8225072a0164032806300661d8412a862b0e820ccc206809684ab0044007802f004609dc3b086a50e5e0894146879b00b20194031805b0576318c3a080978fc2246a011c02f044a0694008800f051a1e6c3a18023058e1d82017c28d00b600cc0168011001e09542068097008e1d0c017835d0d5e2492017c011001e025c0238743051a1e6c12a802f0e8211cc02c862305b61aac2c78ba70edd025e008800f0066095404b809d0e760a3402c872d0e5e0b6c35286a10e860a1410789ab06b9025e008800f0e5e095414686a50e86025c350864705090b6e008800f003231d435080470e5d00be019802f07f20f8212ac05b00ca018c48d8011001e0a343cd805905b61d0c35286af0e5e095420184190e821f843b0425580620a3402d8395006600b412a892485b7016c032806312360a340188033005a00440078047007a1cbc3b086a108320a141ca82558a46095204ac2db01290e761ce8094846b08d404a44d7934a0252213c4270129123e247809489a713bc04a423184620252263c6b50129131646d809489872fac04a44bd97da0252067c0cf01290d5e1ab80948943256c04a41a183420252110c2210129121e27f809480d301a404a44858e6a0252241cab501290bc6178809488a3114404a417389b605ca10cc219012907160e280948903297c04a44298852025206ec0dd01290c8626d832088cf2a3404a446395a20252230c9e70129117658380948883312c04a441f95e2025220ecb990129102e5c98094880f166c04a43ff96d202521fbcaf701290f461e8809487df2c9c04a43e9947e02521eec98d01290f664da809487af253404a4193832602521e7c4f30129063e0c78094863f0c7c04a43c78b4e02521e2c5a501290f0e2628094832b065404a43c18c5e02521dbc63501290e7e31480948717147404a435d8a3202521a6c51101290cee27c8094865b13dc04a42e589f60252166c4f50129099e25e809482cb136c0b241598a1a025208cc515012900c608c803106ce0dac019802d08260cb208cc03106ce0dac02c8033005a0044007879b02320cb420684030e9a27843b941198e9200c41b3836b006600b420c832c80630044007826700621d44146879b02321d0c16387490a5e008a04bc06300b600b4017841101460562011c27b0022003c3a1804700e21cbc3c180590ec61da40118c570d3e1d3404b8786858f0044007804702021cba142c05b006600b4008800f124a103414241198022003c146879b00621d44133805900b600cc01682c70ee614bc492840d08321d3408c86a50fc21e2a163c0310ea20a3413382bb80b600cc016852f08062492146c011001e1ac43a18047058d00c61338011001e)) (q (ReplayFast.packedGroup 6 0x1ab401ac6af0d4200d20e2c37506e20fac20884171102042e08580108237019c1ba83770132046c3528849038a141c3508894838b1a8444a820f166906763ce80dd00220674424803502021a845638894833b019c04c819b86ea0ddc0bbc6a502372e9c44e410b888a127206ec6a30d62037444e40f59a1a223206ec0471091029635482a681431a7c44e40679132019c047c6a9002101d632d8cea80cf226424880378d561a7c01ac067005a00dc008811b013200d402387af028221f43c4889d00ea20a457488ed011e235410782b4811f0a94058804710fa1e2444e80a1038a0854103880c80eb046c0238099006a1ebc01b802d002201d4033866f028201dc04781b50d66270c050c531008e275c40681c50162195411782e3128610ec22481090925023e03884d70d6501d61c58119069a1fc446a8d0d1195019e08d8099006a01dc01b860f00ce0fe403a82f101030c7c62d4075813200d408d8077006e020408c80671062114413e40678236011c01b80810232004404c803500ee1ebc03a814111720fc4669840d00ce0e345798334810300b433786b280eb004408d802d006e011c0388099006a1ebc0a0807700ea099c04088b907e2023c21b842f044e2fa44a18ccf1051023e04c8035023601dc1d28c2100e9020604c8035023601dc0238071074a00dc03a83f9011e308203ac099006a046c03b83a5006e01d41fc80810786042c1eb408f863e10b2040c3f9074a183c1ae845d063e109c17f40758236011c4658099006a01dc01680370f5e004445c807515222e241f8804700e2050443e878901322ba447681d90546020421b844d0fa2023c4738675016219342ef80f5044e11b411c8a0b07a9023e023841b074a183c2ae867111aa046404780a1030602c2050c22b148e0424414849306ae1fc2047c41b008e01c4304866d016208bc52381091052124c3f8827109a501d608d8047119600b401b8099006a1ebc03b8011078601d404785690aae23b4574804711720fc41d2860f028221f43c481d9010210dc22687d1081a043a040c4a5093e020423a408f808e239c33d80b1089a096203ac037078605da016c11b008e235c01b8099006a01dc00887af011e02841d1867d00ea00b41fc831f0816316a050c0470d4e23543d7814111720fc45f4882901ba271a047c11b008e026401a87af011e0042048c2cd08c6150c250408f808e235c35388d502820a6c64c82e280eb011c038860f0282131417d80b1148e20a201bc11b008e01c404c803500ee183c00887af028210340ce88d50d4e14a446b803711960c4c4ce80750afa173c669832b066a0e940b28c2108be10ac052808f141901d61248893086e17f430284c105be00b44a182a301420244058828703a20a8201bc11b008e026401a807700e2067446a86a711ae2cc41d7887d0f121ebc44e8011096207a42b4855700ea20a413887f10a0a05042678bdd15d223b40ea81b103f61bf44d3830b022e00dc06d40758ad6046c0238011013200d43d781410f122274121827d034a2ba447681b703b20a9447280b100ea066c49487d083d3046c0238099006a067446a86a711ae00443d781e915d2046c0238099006a01dc206860f0fe2068c414887d0f121ebc44e801111da085433d88e7040e11340588259101907a628289ae833b046c0238099006a01dc206860f00221ebc2d686b30cde052c4658ae91932083c3f881a3105223a40ff82130282157c2a885bb05361f444f582af132225b421e80fc833715ac53640cd9a1a235a008c011068d015e15c823480230334428801107c2015c16d410d84f2315a066c2db019a20e402bc65513f222ec02b867703d219d2066c19b103e0aec2d687dd0fce22243ba827f0c5a011c11187c715860b8c5c780cd021a1e944d3827303c20e4a0cdc88910d21dd415d87e705b60b1c3e38011071e24ca02bc2bb0fce004416d888910d21dd40ce88bf042e20e41a4885100ae0b1c0cd40578692214416d8099114600f43d282bb033a1f7445f821f1186085c41c87e7111221a440f8273025607cc45780ab032205a45ec870b0e221afc38387030dee1c8c38982c500ae0b8a162c34910a2067445f82bb15861f9a02bc399021a0b1423f805707b60e1c3b2831c872710541c94349842e20e41448010843f085c41c88a30022129c1a442179146085c46184a710a20b6c32a8011039223dc5ca421785b6228c32a88f7043e1e9410b8627033a22fc15d87e713f222ec1c7881f067b09cc1bf42178022072410b421f85b6228c32a88f70f8e004401e833c804718ac18f841d0026008a10bcb9510a100ce10f821700650f86144883885770f8415d86850de50f860ce88c3117e0b6c0088c3719250d261448850867b0a5442842bb8576026416c833d0f4a00d434282db07c222fc13d807118ae14042928d0b11750aee16d88a308aa0aec1a487c688ab0b6c1f08c95117d02f605e81f287c3026416c833d0f4a1a8401a42bb867a1e94008816b1515088e1478010844318b411141c7871601141104011868e071c008881f04e618b415d839391760dfe306841912410aee40182db0aca071c008881f04e618b404c8419135e140428485030c961f9c1318045044200d20e3c01110060aec16d819d117e159440f862d0f4a19bc1bf88bb0a46255456f826d007a) (ReplayFast.packedGroup 6 0xd743e989ed10090156686880a800302f405f88090292048c3ff87910002015440287f70d4a203413c8b0b0b62200202ac14900021fdc352880d0c9e048c3ff8445017e0472000c79100aa1f4c0a480bf1012011c03880010fe61e44139837f1a1a2012000c1490cde02fc16c81f310121e4402a87d3041e048c3ff84450ea6062c4028099045a0d0c20986c90dbe10642918a6307da200437a8251017202ac000846100762e820c5c79100aa1f4c0a480bf1a1a2022091c791017e2024091814990160c94606412381461ecc02a87d302461fdc35280dd17522032091c047101a341c05040558a5e032413d80bd0246202c02a81490fee003c3f986210d4a2034327818b0ffe20c43578801101211cc612418b8d4a20340a886af101105462228a848293202c02a827b017a011c40680710d42315c40489630ffd01564028123101602f40938055100201c423981650c7a081c02287ff066611141f683810939049e13d837e8247032405e8123100a0e7c1c5827b12aa01a43ff83eb1836202a091c0bd00d21ffc064880b088a048c40686a112c22022091c445008e193c3fb86af023b2e9440440d187320fb4239841e817b028406e80bc81931a7c192880c818b011c193880c814f03141fd88730c720e8c1f18c0913a2029c02f81ef024e27ca05fc6a10d5e02f640680470fed025e1f8817e810f0f0c04b406384d20b2c03182551475019616d8c18807f18b463140138026101413780130c72031449e803f0cf202fc032403f802618e413780c5127a0bf4533803f01a2052408e80870192004405e8047145e14bc3de869b0606235c4c288ac81a32adc009403f802603140a84011802618e4062826f03162adc008811d08ad004601f801101d103261fe8012817b004c1378639018a24f400787430026026431c80c504de08f41d580c9008a101402f869b07c5004e22e863304de117c12d80bd002608ec0c6845b0246034418188b1043622d4161869f116d034605e823b031a117413780d10c66048c4de800f07862f8c24340bd88ba003c13782d5017a185c34f829e85ab047c12d42c38a0612c42ae84ca84b7096c1618a0884b7117412d846505a9096e137846b032a096c517446b82ca2822232c23d04761d0222fc45d0c6609bc1bf445d801e213c02388b888b700fc3a0823b05a9071e32d8b9e801f18b40e3826f008a003c2978c6306fe10640b2892a88af011407a80e888ab22a445287c3025a22aa1d3c3a700c911460e482a0831f0f0c0c78066874305bc1d04431952a10b60338485085705ec05583228743027c00c40b5874202d41ea421781f61e5203fc07f0732085a03fc07f093d0ca60bd824517de0cea03fc07f09390886134819504410536184814d0651109e234845f19a5106e1f984450aba26545c8426b869a099c196405f84d6031402f811c882f01c407a8c54882b227c0b24413978e2f7415881fb055a0b721b1c33306c60cc21f0c3e116fd0aa61548bc486a318e41a8440f84ce015a204c9ad09a10e9606e8917008e2132119c04100c627420cec3a5033a08ca200c12f0601052e30680710c11044e089814b008e00f43378b7a87f3011c1078209020220321fac3af0209044e0268104806b00d408941b1806a06c206ac03501a904de01a8136811b00d404643e1806a10c20ccc035033102a601a80a883b700d40ed4395806a15da1bdc03506f50be601a82f8872700d43eb4145806a05121c8c03515950e3601a8b3c870f00d435e4377806a1b2a1bac035189d085601a8214822300d40884371806a2ee21a9c0350d850d2601a865e868f00d44894339806a115a185c03516290c0601a8b4e85ff00d419c42fb806a1afa16dc0350e1d0b1e01a8710811700d404542c5806a1b5a15dc0350da50ad601a86d0856300d436042a7806a24e213fc0351409096601a8c4c849300d44d34235806a1b12082c6ab020908ae13c8810819f0c7c067809484470e7c1ae864a843f0d3413383f480470d7401142178c460d4a017c6a5005d077e32d81de8197196c0654207881e0ac20bac50702e900b6337802c83f31014180405f80be07e20f9c4910d6507a62488394838b124424641558922122a008c1550021067622d80108317100400841778956004208dc39100210466232801082171ab400840f5882e004206ec6b1002102863518010810b10240084067876e0c7c17240378a9e239a01ac37506ee026406e8037113205dc06e8035112a019c3ce8011010a1f7c563884880cf019c050811b073e03d444a811918ae2204350889d008e2124358891d002103d605080850fbe046c0e2844101e902861398279102e2124023889d0142226435086a3112a004404287df041e0ddc1b885c31a0e0e3c2b287bf01620a3c3fd40a184f2212402380a0810b0214033402d8d3e1aac354802c810b0694337810b04f609dc138879d1092011c042889c8217046c085818b0f39066e209801083170374008819b11020fcc0c5419b87160e7c618418b81ba00442228b548217046c1cf837506e201a4440818b111a315426383eb0215062e33780990336062c44e419b823601a444080dd0022111435089611129046e04c8067033a046c3ef827b03d2223429281f3033621220f9c047038a01c44aa41e980ce0ddc1b881d5112a157428185be83ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc0a5807704fa2cc203ac03501a6061400b850102f6090c0d28509021a12f418c80750c3a011c1ec884f0166040c04d884c80eb216c03b827d03dd00d60c2839f002e14040bd810b006a183c03a80b5011e052c284810d04d6060c3d780a3031a02142a18cd30b0a0a820c1c08f008e062c42c414b8296235205ac0750216005c05a81f30cde043428481599942052e02380f6821b232c071c04710a502d603a80350c1e042c0c2801703e61a040c64075806a042c0c2839f002e140408687af0f561e6406e86ab0f5a193c5d48b97016a085a01ac10b0a0206140bd8035008e01d43d580f704f2322c25c839f0832192c2f7832d00ce162407188b480eb00d40c2839f0a0205ec0d285090296037403a87a704f21064355864b119217bc19680670b12038c4584075873e09ac306858900ea09e44f1407584860fbc3d180e308e61eb403a8a4c8297142401a80470c3a06140be8243034a214c422884d07de0414116884f10b20e643278a49089e10fc2f48bd905fe12ea01ac10b030a0e7c00b81a702f6090c0d2887d11aa1ebc45685091196009425e837f063209e442d803507da052a01ac9ef032200d2085c017034e060401485ad0d5e03dc353804711ae21f408582dd05c62f34152839303621f42071c64f173d02d64a1843b01c5003630e8373016a0032083c7290a15038e116864f0572250c47389810892044201ac3990c46069c16e816917b200d2027c29b0001005e05081070a0206141e0817b01c6099c17280170d3e0c640ac8685034e0d14058804f0a0206140bd8267065a16240d3802905c6126c24b8183115221845bd85c30cee2f642b1865306e9060e1f68b7307b2060a0b7c16f0001060e43288b703222f640b48374809f06140bd83d9034e0604014818317ba2f1c5e6808b1836218402787c283072dec45b814b8132295412282dc820f14040c283c102f6038c133832d034a090c172801705b21a7c3068589034e00a40da827d020e0b8c209872909920634285854f0cf612642e1410781462f343e7401781c61a9400b860d030a14041e0817b04ce0cb41e383c50b1205640d38181005206941ec884f02962a9c18884070a9e0d9c42280f70782090c0c18955066a028413e89f30b860e245ec81071531060e2068419033621344f0879682970cfc333866f0c1a099c34280a10332048c2a7858702de1d0c1d6814b03060aaa0ccc303062621341f6839916c1005e352869f10b1005600b801505f9038e0bd81850a02077428483c10d42038c45a8067063e100c30185d70675038e0ee85090d421a140d486a501ee028465080e30a1221d40d3818100520b741578bcd17ba1f340cc85d881c71eac0a080b301c507760ee869f119107760ee86a510a5077635080a1118e21b40d3818100522f745e38bcd071e022c3e481b18162013e00d803b851e000201ac2af048a01941ed402591720f64465401b906e006a002c00504022ba45ee82dd179a0774027400597ba080457482e30262009415886c905ba0aec37780050075006e01a865307c20dd2002c025000a000c00d896f106e06c2027c1cb039a006c1b0804e8523026432a8b1903610886201831f06ba0f5c21582e4837f1884417402b8c1e0b64206802b104e18b4136864b0446322c29181be805722dc06e80d7057e0b043f782d919160fc423980b30d0a138c0698221119232ec4b4802a844311cc5f7809c812f0f2c0b28295104e0b6435780dd0d4a322c46b84730442054c3d680b3012d054e297841914120114188833303d2054c2548cd8844314bc46482911156088420c82d284430a5441387ad04422e1c0584291852a0f2c14b82910f590a5e206852f14120114187833303d2054c04f8cd8852b14bc14a87cf0c5a03746188b0911550a5614a861f051602c416c80dd0d4a322c46b858f0cb62e7214ac38b06ae018c269422188e6088440a8826844318b4110823912fd0a46297860f081a07bc41881a3116e209c06e83f1016611cc0bf417182e20002144c1010f1d08961de8645073e099c01782cd044a151c437409184ce02420fac1f50b8507060e0800084df2a441a3425b8512000212ac56104a30a4400041c586960712126c7cd161222a211ec2950001081e3e4820704771aac3e7421b852e32ec0004207986e1a943e8419d852e00020c7cab11195055656c884e80df103403740578cb6015a090c433024205520c6c3130245062e133884a82870e8c1db82e8810b02140ce413d855e093a064c14302790316260823f0c1102fe1e082cc817b132c5ba84b10b39018e0ca838b00c501561c5818e8003032440580bd00021a9402a880d17521eca000c001017e202406280bc8293141c538405585d6015208ec2670985015602a87d30192202c352880d0c9e000404c80bf101202f408e87ff18fe20045858b63100a17c4126411d8a5e1a94406811d0fe602f441881491001015600080d3034a06343ff80550316061c04e4055817e015440441ef8c1e1034111418b831a062c3ff418d800202fc40480c9101602f463f841b10022c2c402418b8a4630c208ec0bf101202f4000811d018b1fdc0628ac70fa5047631680bf10120324405826d03161ffc6188c630239062e064880b017a28ac0004149970e323202ac0c900a9048e1a684a080ab0154402411d8a46) (ReplayFast.packedGroup 6 0xb8c1578137015206ca102c18f13de075468588d4831f03cc3d781d511aa063c33781d91a16232a0ecc07103aa0dfc13c81f2831f235c07980a50f5d046e51586f281e700f442d86ab056e238203dc13f00f6039202ac40500a9013e07984a8802300ec043400f801e00b400881d503e5003e038802d11ae004402788290fe2003c3d7826918c6257207ac28b010d0336038888280c3028c0434011811e235c06687af009e1fc44148271082e232c038801103aa31a40d3401180220f2c07a800f04e2075403482f1032a0e2c2f785f304be121c21482cf00c216a408d85d2819b013c3f8882904e201c406980dd10b6318c03b409f8bbe19d2027c87d013e063c0ec87af03aa00f446a820f009e033446b8ac703f315945cb86530ca2073c33d835f067103363d789d70282023a027c1d511aa021c02780cd1195013e043803d115a013c46b81f90076210c101c4fd11cd07e601e88ad084e12fc0bc889283cb021c066c04f01990766414802d03b2075446a41d991ae343446581d780e20cf20c7c09f010e216c11e89c111ae075446a856510b6239c646409f813e235c55581d511aa341c4f7409f9052075446a8071012a232c04f844d031e1bca04fc829012a232c0ea88d500e219ec04f818f971e0cf43d7409f83aa23542b2885b04b6250c058409583aa343446a40919196075446a85090ac204e40c780e1099a05ec2c484af090501b603685c103ae07641774087810e1f3c355869f0fa2011c3dc40878cde021c10b87c8810f02540438b0b0f89021e0ea87cd0122021c3e8858f0c9e2e7c1034087813e0254043409f813e0374048860d012a079410287c30a4610344b980c7830e0c843254091812a0e7c1bf878d0122027e3dc8047043a1f42048c60d04ce0d3404a8441013e0e7c0ea86a5018e1f0c0da82250121031e51580dc813f0e7c04a81e5098610640da878d0f8600f406386a50f7102560fc82790f7207543e681e50f6209cc3da820303f209e43dc80470fa21a7c10b87c90f9e191c05082730f6a07943dd874b019e1f1450087c3012a0c4c04f828d05fa10ec224816f106e0e520fcc21504da07e410ec0a10f1a1ee40f287b103aa2b1c3e6421783ca1ec40ea87cd1a1a1f3a10ac1f903ca1a9413e40c78f1a1ed43e881e503aa1f3410380c708360c7c25e87c8840f011c06e87b883f31f4402382eb0f7107960f2827b04ee1e343dc8327008e1f420f2c1f90f72011c0388c6303aa1f340f287c903f21ee410380470fa21f0c34f89630f9d081e0fc87b9008e02843e8420594561e320fcc1e503aa081c3e641e58c1a07943dc80470fa201c4193878d03cf09ec4f241e584761a943e8817103aa1d643e641e19192229448e88ca827b11fc1e940c78fc21f1205bc0b70279019643e878905b6124c032870105ba0b8c18e82ad07b60aec12280c6833f08044eb819f00370e4c00d41dd86e22c7a0e9c201000a06ca0e8c9d7020107263d6803d115506c641680b0835306140df41a7807e1fb2029c0530f1906861b5836d0791063e0e4818e833307241fc400187420002019c033000104a609480008317072459f4183839224b20bcc579000105d610e800082e70724114416b8b0a00020acc1c902f1052e0e980008217074400040ef83920a7201fc03f02960564306860f115203bc08587cd118e028415e8b8102cf167c0004159807e215c0a583270f56189c0f389e481df056401fc2d9007e059c03c87cc807f034c01f80ef0f9a03740b5829911a505ae14580b1170200fe16c803f0162322c61e80dd17520a2c3e6403f980e05ac41281e7007d05ae60381e702d601c4631416b980e0ae40b982f682cf1eac0078825051602c40b380d90d4a0f9a0b3c28b01620a644698b8101b903be3d5803d10ae322c5478c3c80f3215c06e8c8b175230f2024c0bf05b2011c01e814b0f5632840248078817f03bc64540878c4e0dfa03cc7ed05b2011c0a5807100f20dfc13980a11942209447b84470276194432982df179a250415682af041a0d6c4ac4079808e01c416c814b083201e41ae808702ce22d2043c31f03f20a041e88b4306c6021c00c80bf05ca06840f8882513e612242164079918e0b640a58079104a1a7c4698167116a04ac54080b082cf2c24050410b8092215a081c16508321ae2024c1a5007a1eac22988750f020284584813b0026209416f8bcd00920852036c1e303ca0bba02ac3b703f201141c5805500d903f60b5800081db229405187c8815b1a7c35580ac81c308145f240b583c20922056c7af008e1e5a04dc1850a0e04e2029c797008e1ebc02986a10f5501d615682af026d014e029878f0f2e2f34104817080a7341c3cb4035868e10f407680fc804b141c2c78385070611cc23b8353096e28e417a81748043026c03a82d9006a005c0d48185030205ec01486ab01ba008405a8a2507e62ca4070870d154a02ac12280ad070e0ad439583f3165210e41ee850b004a22dc21a8052816b0e7c28088a5115a31e4133826b00ce193c2c48b9f1141014e15a872b013210e4029830705c2142a029c09902cd008604d8075006a06a40c080290a12301c1f9843901ca038412980eb0e1a2a9409a80ad06020aec1c384b30d9a0c2426880210ab2014a04dc075030a021617581ee80eb00d40698185073e005c12181a500ea)) (q (ReplayFast.packedGroup 6 0x69a00cc01900ef02840064019848208fc08f82fd0032282439640198c0e08fc12085d50bf601dc0ea80191a1a1cec08f82fd14020dfc20c85230e820f94073833080ef08fc12082930edd01ae4128875033e234a02fc2010316215a026c1d5034d00865478858801b0754006804d007e13240ac800f001a0754023885700f206ca006c021075e003c0238105009a0084007807702a2003c03b8021009a011c0ea885904f2003465d839f00be1fbc20c835d044617bc2f8806b116e029c2c482cd06320dca035c31f07ae118c1ef80c30389017e65d84c9008e216413c82ed009f01141c58182801b003c026800d009e14bc023885904f205d402283550371013e023885904f205d41c58419008a09d407e8193009e1dba006c00f008e216413c80770042013404c808308320034316805f0c9611cc2f9897f04b602c432d8b09149a021c2c483ff0c8500363f7882700d6011c42c82790832088c2f785f1073e209c43c8785044222dc1cc847307da0dcc2388319001a056c20e4083801e011c42c81c1001e013403b863b0c8a1fbc023885904f2026432d835d0b1e0df44138b1d00bf22dc55b823300bd01de007804d186e003c02380dd10b1013620c8021075e003c02381d500ee0434291810503e601341bf84410c5a061c04187d9008a0ccc0bb84a91511020e0078047102200841d7810510b2193c041404d801e011c01083af020a216432785230c7e09cc13d88110fb223dc1418087009a02465c1840e810723dc5c1828300c901de06e800f0042020c03b8021075e02940f0407784f207541bf8b0b088218b40c386ab02a601dc45b88270fde11cc0c28507062d01de32785b1103a01dc3f24083808e322c48e84b880ef23dc5c18075991a021a032c087009b00ec415402180ee1044010807503aa013404182790d562324189837f0a46016444985f9030e0684195833100ca0372026c077009a0084007804701a6025404b8091008e025c0f7827910b202bc128835d073e14240548589031615841fb40af811e1044023882b0572196c0a181548153011c04b81ef04f221640538251029e20aa053c50901c1025e0f7827304550256010800f008e322c2c7800f008e0084069804d00ee025404c809710b2204413980a7109e023c65d81c704a220aa04bc09900ee008400782790436209c05380dd116e32ec12d81c7016102560358091808e075442b80d90592234a03bc021001e011c63c404d8042013405288aa809b003c023804d0d5600843f7806904f2008403a8097171501d6305860f1155008620c800f008e008403a8077109a003c0238091186e214a048c00f008e19bc141836e8107003c023804c80ef008406e4075808e12e2010c00f0cde07540f9802101622ea407a4021804201d40078047182a01dc1e680c080ef31a44d98171114901d600780210cde07540f982790fc601d4452844106fe18b45c1881a80eb003c02380211a1a3052032c08303d100860078ba900c1003e0078065115a008404881d511aa01c428188cb01e6049c3d7400f80ca22b401688d7001e1ebc03b811a801f02440ea88d500ea232c01688d7001e08b403288ad032e15740108501013221f420c804512562f6433a867b03220c6418f85dd0bbe111416d88b909a21bcc39083b1016e04f203ac065115a008407983cd0f5d019630783af004200b446b81d511aa01c4007887d0f12318c206827b04ee1ebc42d81f300ea021c08c806501fa06640fc4065874e043a010c02d11ae024428081d511aa01c4007824301321fc428480210a0e232c08e860d063e22e404a818d0a9e0bbc1918bd90cea045c05985df0ca61ebc05181d9010e1bcc1978064812b02440ea88d50fe2141c28488cb001e090c0388501023a0c7c45c8021005a235c1168099115a0254379820f007a0b8c2568137016e02a40d54095801e27840ec87ae8123063c456840d031e22b430781d511aa01c400782430122025416c80af034a083c13e864b13520d72057c0910f5e02bc04a8141031e22b405e87af001e090c0408bf3117102f609288d7012a0b6404887af017a044c46540bd801e02bc04887af03aa235404a84ad028202643c484b115d20d0c47680df036e022c1f887050e720c6c27484e5048a16cc05e80db003a08d206fc0910f5e0254057800f11da05040c788ad00e208b45f480df11720e8c12281be824b02bc04a82d903aa19bc0f94095831e22b430781d511aa01c442d8aab11ae02543f88277046231540924095831e22b405780911556235c3d78071001e08b40d280951196027418c81e5030a05941d1889f086e2c0c0df41e58c1e003c121809907de063445c854f07e202cc65a4091831e22b404880710ba21fc403080af03b202bc0ea88d51a0e2aaa048c0af03aa235446582070fe2025446b8aab1a0e232c0ea88d501220792103c18f115a01c4102c27b18c502be0ea88d5001e21f43c489ef0de602bc0468086826f1e2443e800f03aa2354046c4ad065e04dc157808c80eb01d44f540af8de6063c4f781d511aa21f407c80af108600ec10481f8815f063c45686f313de075446a800f10fa1e2432a82a50146250c17b87af015e25e416e88e7084609620d9c23d010d063e07987af031e075446a8071001e21f43c4820511960dfc4f786f304f61fc410782dd095a) (ReplayFast.packedGroup 6 0xb442c85650eb2305c379409181f21142043c147010d0236234808681171a140f940898d0a16a2007c2d1001d020e352800e80ff18cc007407d8cb60242012c619004901e6315822080e7091c1944041808224aa011c403004500561cf8014805f18f4017406f8c1e01ba035c619029101761f9836880b3067401340538cda14b2025c60d02450036095800c8093013c63c403f980e009a01ec6a5001900ee0ea803e804f013c426401b895a007c10488d9039e0b8c15780730036051200bc22d01320a9432a894312f2239c12784230ac60442002c45312820bcc0464001803e183403e8071004e079c00b8005010e000401d804b000a021c09d800101b627143f7403b80761d3c3ea87db011900ee0258001000a341c0434005803e01f40388027067a009c05180050002036c025803b0007013c04187850006209a00cc22d013226c40014005800a02c400c89b30001006606d802700321fbc0b686428033036c00280b1002e209c1528a3c800b02c401380db003e01f4038800500320cf44134019816200640258b81009d00660518026800b012c013800500322e04051804e8033036c00c4005854a2b0c000c1d5034e000400b88250362075402580db11a6009c002804f0146021c226867b0a9e0164449400583aa036c46981a7006e00fc0258005002207540244005800a074a000c1d50002005c4124001807a075406d88d30096000402781a7004e007c03e800f0486074c5c080b103aa033c45a803b049900f60ea804b034e00dc2648017104a041c2094017804e007c03e81d6800b111400f807d001e075402e894305ba00145ee89d7035604c400b80b480030d340ea80db11a6069c01f804b004e007c03e8071001e315c1398825000201740e98017000a06aa000c1d50002009e00f807d001e028400f80db0f5a07543d5806b004e26cc058402780f200f4027801f05b201f4007805300e218343348cc1018a0e8c1df864b02da05840b1802704f901e6035801f01b61eb403e800f0a0214940e9828880d7007c16c8053007602c400f803d009e036c3d686550cee10dc101403d803e036c3d682d9012a014c5c084ec804f32dc16b401f81b6011c0078101003e012c01e8027010e11344a18ac7016200dc03c806a807b012c0a0804703a2003a013c16700fe009c01e407f8096050400f8047001e01fc080403d8096011c00780890201009e00f8027007a0c4c027408983aa2b1c463407f9a1a02dc01bc1d50f01001e5488bc7000d009e013804b00fe00dc058806b808e003c0a0810113ae01c401e804f03aa06940698ae916b2310c0fd8015118e2a445c4803b12b201ac0434037804e012c03f814103aa1e0401e804f0c1e011c0078101016e231c01b812280ff05040ea8781008e003c08081a5007a013c069807f016e250c4638437082a027203fc141008e003c08089d70162004403cc047001e040404c8ae911da2d640fd806b04920b140c286e5188608dc078887680d70d3c476404b808e00a6050800e804f011c0078101041e2ba4050401f808e003c08081d50182234a00cc1710fdd00260ea8874800f2e2462180ae8007001c1528002800f075403c40038162075400181a713ae04ec043829300d5000e0588209179a021c1498209009e009c17182ad055e0d0c00d8bcd0116022404380b1008e003c313803d012a006400182ad055e0d0c1048bcd05c6022c15d80890dde25bc003804b003e0eec1dc849b073600a41ca400785761bbc4b780c306ee0cdc0e14003855a0abc15886df0dfa08b41048bcd0546003c3348099007a000c00480c3037605740de815f050e0c8c05c81eb07960fb42f481210766001c595869d00fe162453e830c818707340e5856706ed02261c88499005315542e1853d0399009e0ea887511b20a9405881d510ea08245e680870526020c43c400b804e00a41918754800f002c00384250cc20b1417d84430191013e023891703aa22a404480c30fc6013c06f87a1008e003c68380870c4e0dfc139881b071e059a06fc1d51152030c56387e2818702240b8804e8113011c5bd80890fc6011c0078627009e21843b68cfd0f420dfc139819f10350226023800f0c4e013c19381270f41013e06181d51152013c65d88a4809f036c06188a503aa22a42b08047001e189c16c88ab1a1a1f8c193838b0f4209ec20c804513ca17bc1f4804f081205cc0448a448187030c3d088a5008e003c0ea86271152037c07085010a0614243f1841904f602944f28045074a17bc13183e910361154142831501d103860ea88a501c2011c5bd40e1806226ba06fc1d501861e8445280db115600c406f80e101b626bc45540e1808e003c05081d51152036c4558d0d0fc609ec15186270a02140c20c89e50bda17bc2f982630d3a119c40d8121054a02c4085828681bf030c3d081d51152229406d88ab1a1a1f8c01889af0812140c29780450b1209ec1818a2f14120e041e781f50371036e02380d98d3e003a061c8a5008e003c06981d5064e22a41448d0d01832b1c4f740bd914a113453140b7845e2a445ee829105bd02be1ba81fb068d024e5d481b2802b183c04e8267031a05bc0b58179074e0bf400a8c21012610bc11340a98392216204ac095012f07543d540958f5a1594023800f0cf6111405040838aca305a03cca3d11b2))) (q (q (ReplayFast.packedGroup 6 0x1b418585dd0719006e0248003008e004c00280110a06007428480210036007e00f8029005a276c0134029805a1fba013c09904ee00b441388b7032a018c312825c803f041441382190fdd006e0098003008e00140088503003a14042b0824313c2002c12980eb003611b400f802d116d007e1cf831f080610c200ec3f318f1006e1f98099003600742da83850d161a4432b82bf0582076a00ec3f30872170c25185930b1a04fc200401b841616f42db84a3025e0352009c0130033000c023803d0041005e0028cbb0021004e01687ac8023000c008894b0009004600180471915003e002894b00050036552825308722c04180400987e614240a68aad04a60be440c400783aa234a001c083000e000c06c809080070084001801f015a0294001c0030076008400380030052007c0048071001a08140668792801b001c077800300520024010801f004e025413d800500e200440068239001e134c02d81650a5e106402040118ac2305c4134009800a008400f85610486002c05d801b0f5a0064307808a800f0364010801f000e1eb4001827b00e2318c0108007000a01c4001803b0f5a00a40138011002e140428181e7001217bc2f88b0900f222da008c027000e00a400187ad104e004c5848003000e1eb400983cb0022040c13d838b091e17bc2f98428802f1eb401d8785002e04ec2238b09179a0b7c45b81ff042611e41b88055061224c200bc7ad0a5e002613d8045083200240198087002203a40f680b08013011412181b9002205ec02982ee800f000c01d8021000600a4002800712c6009c09680cd0f261e6407d8008800f00140038503000600a44b18069004d002600b80b0800f342c002400381b2000c00f80208007001c01487ef03aa217c0ab8007000601843c740078042000c00380290f5a07544698d0700c1001e010800300520014003804f005200146868009006e0074058822f0caa250c224843b02122f74591826e803b00146868009005208e4007807f03aa1044139860f0c96097c280817b0a6e004409d844d135e15a42ab85371a1a310c33b82c7130e1b3c0d681af17ba2c7c0fd801d00a203fc4ac40079a1a002401b800703aa2092001c027000600a43f7844503aa217c33d4003800600840138029000a026403280a90f0a21e40ea827311a614241078073016206b4561834316460aa40bd82a30576097418580ab096a11bc384407383aa234c139807f049608e44ef825e80cb11142938d0d006e11144a180b1002204ec4c282e3060a0c240fd820d03b9000e014802703aa01940ea80290042001400188d3104a21d43c08006800700a4013802100062b0a003cbdd000d000e03981d500ca083c0018bcd002101ce0588b8100a501963f7885f182d013e00f8d0d012d00160278065119201dc5d4808310a6007c3d3807300ee0194464804f0ef200ec038827b18c6229405e83ed002600144104073809e019446480771752020c02780770fd2214c68381d5118d013e039808f009d01ce039808310a501ce039804f0052019403e88c8811f075403288c914a6263a03ec4450cf60754529404f80fa007c3d3806100fa01dc03288c9009e11140088943107501f60d9885280ef00a406e80e280e7007c07687a680cb1aac429801f014a1e9a02fc5450a86119a029c133108100be1668543005d010e198832b008607a2025c099016611cc1f8804b07aa1624576404b816611cc06b80730645008608a802d10b2017c3798a8f0042213c07b802d10b2017c02586f30eb212bc1cc845900c90086016885900be012c2fb809f10a61bcc327802101ee163c291819b12aa023c04c807700a609f447f825680a7017c02585f7013e214c379819b011e03dc3ec80210a0e014c533881108da061418b40778096027c210885280bf017c4278403011e027c429804b0bee03dc01688590c0612bc3ec80210a0e28ac3cb8053102208b40d4405f87da0e640168b5e809703dc04787d90042141c04f885303aa012c02f802d10b21d644d4881100a6046c3cb404b805a012a029c62d0679012e07b809f10a62164306804b1056148c03b80530606052c26c40778aa6239a029c0f70caa08bc0108099108a05a40c88b8105b601dc39086f30f2e163c065868b124e11f2025c09f10a6148c3068011015e0904128885908a601f402981290096136433583030c120e5c1dc40af813e0d64429407d951e01c2025c129137e2a9a010c09f10a600b442c80210882066c515839d0f2d008604f8853005a216407b80210f2e28ac047827d0c921bcc4c787590a9e012c181816f023e249c205884e8043027c429834d073e00b442c808f0fb203dc1398811015e1bcc010875900fa0192057c09f10a60e7c016885904ce183407b8445182e2e0433b8a570a9e20ac32685df00960c0c0b7811f076609041f686090756213a04fc3af013e02bc04787d901ee142422286fa815f03dc1d7810506f1028e284818506fa29442d981ac81431584537408f81ee028442983f510b2157460b808e813f041442c408f81ee0284429808f0c160de2047c19b0a5e028442981a31022027c047801100430ebc08280210de5023e07b808f10b21d64379409f9056027c25784b1073e015c379409f90560ebc07b810510b2157404f8458811701dc0ea81e7011601c2050c17101ee) (ReplayFast.packedGroup 5 0xe7c1ae8009004e09dc0da802f0c95000e0028014800300840008002802b00540014029843e000a013c2670005009604e8002803f2c2c001401d82f2000a00dc16d000500660b5800280271364001400f8626000a006c5230005002e306800280131854001400582e2000e001800b00660674002800f10f10016004800d000600cc0058b45001200340028013003600fc28481d5004e113401889b8801b000c019800b033a000c019803d001a00742068018803b000c0198005012e31a402040198032000c019800d0016004c0078785000e007c45b83f104b6007200fc00f000e000c019826d000a007c058865b06a100360018033001a006200ec019003a001428480030026009c09a8099016208bc072803903be2bf42258b01006900760018033004e004c136862d003a2ea463187ee8033002400c80270006002c0098ba90051006600c801d001e209a00cc025000600cc0058019033a009c0018013000a2ea405180068033000c019800b033a000c0098033004e00645d48040803301340018033003200b43f78a9b116d00b600981f7004d00960018033004e004c0128ba90d56209a012c0030066002c007819d000600cc01e80130f5a0d740258081116d007e001802d0065003e01380031752004a006c26d03dd002600f8003008e322c0028013075e007c0078003008e00842848027088e00ec1f989d5026a0bcc1848b8d154a2f2c4fa805d093e02ac5bb8025073e01140588009001a09b44b3404581322c5c13f8aad06f5002600183af000a004c01d83f3003e003c0138135088e25f44fa80b104aa002201dc003008e00843558044801b001400983f3075e007c007850913aa0c2418282f301321e14413822d001a07f4108803a804f002c0138002808b007c00180470042010601e87ac80770d2458082b303b5007e00f8012804f011c0134037874e01ba019c047004100b6005825a80530164455401b8006011c010800f0016024c0014019800630dc002400f8006011c010891f0006011c01082770032007445587ad07e6006c09a8447161222dc3158b630806003a013c1b30041007e2228a49000500760058003008e0674010401b8042002c0d94017971a22da007c5f11769002e007800b0027000c02380dd00410046233805f00ce07c4044400b8016000c00880470042001465d80848017012400d8011002600141f9800b002e32ec4ea82f3004d005e00980030036002c1f980470042005c00f400b87e6001400180110ac2090c05082f300160072013c561087204e45a880a70616078c375400d87e6275418481ad030205f4006812f054d007621c84cd00f6)) (q (ReplayFast.packedGroup 4 0x340ea804304ee318c1b28188800b00f406e8083000606cc00280070012007c45b800d0016031c008801900261fbc07a82e68027000c003801f116e1eb4006800b018e004445587e1104e18b423983f10ed6323c009401980060a8c4c94013800618b413080ab02fd0026001800704da09dc413809b0fdd001600181b305b2193c004816500222e5c0024011801a0754007840d004a010c00d833f0682023401b400985d6007a002c0bf007d000e00086ab0002002c1ae839f000a09b432580830336004400f8003088e292413240038022000c5254005802200f401380dd0032111c0028021104e1eb44f083f3076a22dc1cb8022800b001406e803d003a020a002c00b01ba004401e8027000a006422380210f5a0fcc5c68013116e00241d480228043005406e401981ba004400188ab002b2ea40414011800200441ae80dd010609b41cf8027003e005400c891d116e03d4058865b01a1004600080dd0002020c00a8019123a209c000839f06ba009c008401d8032000413b801f11be28ac55d88268033075400188ab0eb222a200ac1b30001004e013835d1396004a008c05700e9000e001803d0001002600c801d168d000e00086ab0002020c00487ad012e1d6400140098002020c001802918920004004835d03aa009c008802a8013) (q (ReplayFast.packedGroup 1 0x102001c2eb000a002c3d680031156111c00f80168007000c0058007001a002418c81b504da09dc041882700d61fba005c01500090026012840d001e) (ReplayFast.packedGroup 0 0x86ab01ba001400180d3002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465584 : (runProg 6 (evenMask 217) (s2465584,get4 s2465584 0) p2465584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2465584 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1193,Z2256,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z344 7),Z4114,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1469 u30 30) u157 157),Z2408,(R u128 (R u94 Z3199 94) 128)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u101 (R u65 Z1704 65) 101),Z2647,Z3644⟩,⟨Z922,Z2011,Z2796,Z3931⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z4044,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,Z1224,(R u37 Z2284 37),(R u57 Z3014 57)⟩,⟨⟨(R u74 Z473 74),Z4132,(R u74 Z473 74),(R u74 Z473 74)⟩,(R u94 (R Z1552 u90 90) 94),(R (R Z2459 u64 64) u176 176),(R u128 (R u124 Z3295 124) 128)⟩,⟨(R u71 Z746 71),Z1817,(R u100 Z2685 100),Z3752⟩,⟨Z966,(R u57 Z2080 57),Z2837,Z3951⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4063,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u121 Z1280 121),Z2339,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,Z1572,(R u121 Z2523 121),Z3327⟩,⟨Z777,(R u101 Z1892 101),(R Z2722 u181 181),Z3866⟩,⟨(R Z1046 u5 5),(R u74 Z2150 74),(R (R Z2881 u64 64) u184 184),Z3970⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1390,Z2366,Z3129⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2607,Z3427⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1915 37),Z2766,Z3912⟩,⟨(R u7 Z1146 7),Z2218,(R u57 Z2925 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1197,(R u100 Z2260 100),(R u121 Z2945 121)⟩,⟨⟨(R u71 Z370 71),Z4118,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1528 94),Z2427,Z3231⟩,⟨(R u7 Z707 7),Z1732,Z2660,Z3663⟩,⟨Z940,(R Z2034 u36 36),Z2806,Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1232,(R Z2299 u173 173),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4136,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1556,(R u128 Z2475 128),(R u128 (R u124 Z3302 124) 128)⟩,⟨Z758,(R u100 Z1854 100),(R u124 (R u100 Z2690 100) 124),Z3773⟩,⟨Z980,(R u121 Z2102 121),Z2856,Z3955⟩⟩,⟨⟨⟨Z264,Z4068,Z264,Z264⟩,Z1360,Z2343,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z535,Z4156,Z535,Z535⟩,Z1584,Z2541,Z3353⟩,⟨Z790,(R u101 Z1899 101),(R u101 Z2742 101),Z3896⟩,⟨Z1076,Z2164,(R u128 Z2887 128),Z3974⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1425,Z2373,(R u121 Z3144 121)⟩,⟨Z597,(R u128 Z1642 128),(R Z2618 u179 179),Z3469⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),Z2770,Z3919⟩,⟨(R u71 Z1165 71),Z2222,(R (R (R u57 Z2929 57) u58 58) u185 185),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,(R u124 Z2265 124),(R u121 Z2977 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4122,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u94 Z1535 94),Z2435,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z716 7),(R u100 Z1750 100),(R u100 Z2676 100),Z3670⟩,⟨Z948,(R u100 Z2055 100),Z2813,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨⟨Z500,Z4141,Z500,Z500⟩,Z1560,(R u57 Z2490 57),(R u128 (R u124 Z3309 124) 128)⟩,⟨Z768,(R u100 Z1868 100),Z2700,Z3816⟩,⟨(R (R Z995 u28 28) u148 148),Z2128,Z2862,Z3960⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1365 u28 28) u155 155),Z2347,(R u57 Z3110 57)⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,Z1592,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3382⟩,⟨Z797,(R u37 Z1907 37),Z2754,Z3900⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2188,(R u128 Z2905 128),Z3979⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4093,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u124 Z1429 124),Z2385,Z3166⟩,⟨(R Z625 u5 5),(R u128 Z1651 128),Z2632,Z3524⟩,⟨(R u82 Z903 82),(R u37 (R u7 Z1962 7) 37),Z2777,Z3923⟩,⟨(R u71 Z1174 71),Z2230,(R u121 Z2933 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4040,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1213,(R u124 (R u100 Z2269 100) 124),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z428 65),Z4128,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 Z1542 94),Z2450,(R u128 Z3246 128)⟩,⟨(R u7 Z723 7),Z1765,(R u124 (R u100 Z2681 100) 124),Z3696⟩,⟨Z956,(R u57 Z2067 57),Z2829,Z3946⟩⟩,⟨⟨⟨Z158,Z4058,Z158,Z158⟩,(R u121 Z1274 121),Z2330,(R u121 Z3041 121)⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1566,(R u57 Z2503 57),Z3319⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),(R u37 Z2712 37),Z3825⟩,⟨Z1021,(R (R (R Z2142 u10 10) u58 58) u170 170),Z2869,Z3965⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4077,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1373,Z2353,(R u57 Z3117 57)⟩,⟨Z564,Z1606,Z2588,Z3388⟩,⟨Z808,(R u37 Z1911 37),Z2760,Z3907⟩,⟨(R u7 Z1137 7),(R Z2195 u171 171),(R u57 Z2921 57),Z3984⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u124 Z1439 124),Z2394,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),Z2643,Z3613⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 (R u71 Z1988 71) 101),Z2786,Z3927⟩,⟨Z1184,(R u124 Z2252 124),(R u121 Z2937 121),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1194,(R u124 (R u100 Z2257 100) 124),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1470 u30 30) u157 157),Z2409,(R u128 (R u94 Z3200 94) 128)⟩,⟨(R u94 (R u74 Z684 74) 94),Z1712,Z2648,Z3645⟩,⟨Z924,Z2025,Z2797,Z3932⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1225,(R u37 Z2285 37),(R u57 Z3015 57)⟩,⟨⟨(R u74 Z479 74),Z4133,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1553,(R (R Z2460 u64 64) u176 176),(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u71 Z748 71),(R u100 Z1845 100),(R u124 (R u100 Z2687 100) 124),Z3754⟩,⟨Z969,(R u121 Z2093 121),Z2839,Z3952⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4064,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1341,Z2340,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z526,Z4152,Z526,Z526⟩,Z1577,(R u121 Z2525 121),Z3328⟩,⟨Z778,(R u101 Z1895 101),(R u101 Z2729 101),Z3868⟩,⟨(R Z1049 u5 5),(R u74 Z2152 74),(R (R Z2883 u64 64) u184 184),Z3971⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1391,Z2367,(R u121 Z3138 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2613,Z3443⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1932 101),Z2767,Z3913⟩,⟨(R u7 Z1148 7),Z2219,(R u57 Z2926 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4015,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1198,(R u124 Z2261 124),(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z386,Z4119,Z386,Z386⟩,(R u94 Z1529 94),Z2430,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z710 7),(R Z1734 u36 36),(R (R Z2668 u36 36) u60 60),Z3665⟩,⟨Z943,(R u100 Z2048 100),Z2807,Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1235,(R u101 Z2304 101),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z493,Z4138,Z493,Z493⟩,Z1557,(R u128 Z2481 128),(R u128 (R u124 Z3303 124) 128)⟩,⟨Z761,(R u100 Z1865 100),(R u124 Z2691 124),Z3793⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u121 Z2106 121),Z2858,Z3956⟩⟩,⟨⟨⟨Z266,Z4069,Z266,Z266⟩,(R (R Z1362 u28 28) u155 155),Z2344,(R u124 Z3102 124)⟩,⟨⟨Z538,Z4157,Z538,Z538⟩,Z1585,(R (R Z2562 u58 58) u178 178),Z3372⟩,⟨Z791,(R u101 Z1901 101),(R u101 Z2745 101),Z3897⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2170,(R u128 Z2893 128),Z3975⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1426,Z2374,(R u121 Z3149 121)⟩,⟨Z606,(R u128 (R u94 Z1645 94) 128),(R Z2619 u179 179),Z3500⟩,⟨(R u82 Z891 82),(R u101 Z1937 101),Z2771,Z3920⟩,⟨(R u71 Z1167 71),Z2223,(R u121 Z2930 121),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,(R u124 (R u100 Z2266 100) 124),(R u121 Z2978 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4123,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u94 Z1536 94),Z2439,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z719 7),(R u100 Z1752 100),Z2677,Z3689⟩,⟨Z950,(R u100 Z2056 100),Z2815,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨⟨Z503,Z4142,Z503,Z503⟩,Z1562,(R u57 Z2493 57),(R u128 Z3314 128)⟩,⟨Z770,(R u100 Z1869 100),(R u37 Z2703 37),Z3820⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R (R Z2138 u58 58) u170 170),Z2863,Z3961⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4073,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R Z1366 u28 28) u155 155),Z2348,(R u57 Z3111 57)⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1597,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3384⟩,⟨Z801,(R u37 Z1908 37),Z2755,Z3901⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2191 u171 171),Z2908,Z3980⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4094,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u124 Z1430 124),Z2388,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),Z2639,Z3545⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u37 (R u7 Z1971 7) 37),Z2780,Z3924⟩,⟨(R u71 Z1175 71),Z2236,(R u121 Z2934 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4041,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1215,Z2276,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z431 65),Z4129,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u94 Z1546 94),Z2453,(R u128 Z3247 128)⟩,⟨(R u7 Z725 7),(R Z1787 u36 36),(R u124 Z2682 124),Z3727⟩,⟨Z958,(R u57 Z2070 57),Z2830,Z3947⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4059,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u121 Z1276 121),Z2332,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,Z1568,Z2511,Z3321⟩,⟨Z774,(R u101 Z1889 101),(R u37 Z2714 37),Z3853⟩,⟨Z1023,(R (R (R Z2143 u10 10) u58 58) u170 170),Z2875,Z3966⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4078,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1375,Z2356,(R u57 Z3118 57)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1614,Z2594,Z3390⟩,⟨Z811,(R u37 Z1912 37),Z2762,Z3908⟩,⟨(R u7 Z1139 7),(R Z2196 u171 171),(R u57 Z2922 57),Z3985⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u124 Z1440 124),Z2401,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R u101 (R u65 Z1692 65) 101),Z2644,Z3632⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2790,Z3928⟩,⟨Z1187,Z2253,(R u121 Z2938 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4011,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1195,(R u100 Z2258 100),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1472 u30 30) u157 157),Z2414,Z3211⟩,⟨(R u94 (R u74 Z697 74) 94),Z1729,Z2651,Z3651⟩,⟨Z926,Z2031,Z2798,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1226,(R u37 Z2290 37),(R Z3024 u60 60)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4134,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1554,(R (R Z2461 u64 64) u176 176),(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u71 Z749 71),(R u100 Z1847 100),(R u124 Z2688 124),Z3756⟩,⟨Z970,(R u121 Z2096 121),Z2843,Z3953⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4065,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1358,Z2341,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z529,Z4153,Z529,Z529⟩,Z1579,(R u121 Z2529 121),Z3351⟩,⟨Z780,(R u101 Z1896 101),(R u101 Z2732 101),Z3870⟩,⟨Z1058,(R u74 Z2156 74),(R (R Z2884 u64 64) u184 184),Z3972⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1392,Z2368,(R u121 Z3142 121)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R u128 (R u94 Z1636 94) 128),(R Z2615 u179 179),Z3446⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z2768,Z3914⟩,⟨(R u7 Z1149 7),Z2220,(R u57 Z2927 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,(R u124 (R u100 Z2263 100) 124),(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u1 Z398 1),Z4120,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 Z1530 94),Z2432,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R Z1735 u36 36),Z2674,Z3666⟩,⟨Z945,(R u100 Z2049 100),Z2808,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2307 101),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,Z1558,Z2483,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z764,(R u100 Z1866 100),(R u100 Z2692 100),Z3795⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u121 Z2109 121),Z2859,Z3958⟩⟩,⟨⟨⟨Z267,Z4070,Z267,Z267⟩,(R (R Z1363 u28 28) u155 155),Z2345,Z3105⟩,⟨⟨Z540,Z4158,Z540,Z540⟩,Z1586,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3373⟩,⟨Z795,(R u101 (R Z1904 u69 69) 101),Z2748,Z3898⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2179,(R u128 Z2894 128),Z3976⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4091,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u124 Z1427 124),Z2382,(R u121 Z3150 121)⟩,⟨Z609,(R u128 (R u94 Z1647 94) 128),(R Z2620 u179 179),Z3501⟩,⟨(R u82 Z894 82),(R u101 Z1939 101),Z2773,Z3921⟩,⟨(R u71 Z1171 71),Z2224,(R u121 Z2931 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1205,(R u100 Z2267 100),(R u121 Z2980 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4124,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u94 Z1540 94),Z2444,(R u128 Z3239 128)⟩,⟨(R u7 Z720 7),Z1755,(R u124 Z2678 124),Z3690⟩,⟨Z952,Z2061,Z2817,Z3944⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u57 Z1248 57),Z2325,(R u121 Z3039 121)⟩,⟨⟨Z509,Z4143,Z509,Z509⟩,Z1563,(R u57 Z2497 57),Z3317⟩,⟨Z771,(R u100 Z1870 100),(R u37 Z2708 37),Z3823⟩,⟨(R u82 Z998 82),(R (R (R Z2140 u10 10) u58 58) u170 170),Z2865,Z3963⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,Z1369,Z2349,(R u57 Z3112 57)⟩,⟨⟨Z551,Z4164,Z551,Z551⟩,Z1598,(R u82 Z2577 82),Z3385⟩,⟨Z802,(R u37 Z1909 37),Z2757,Z3905⟩,⟨Z1129,(R Z2193 u171 171),(R u57 Z2919 57),Z3982⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4095,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1437,Z2389,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),Z2641,Z3610⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R u7 Z1973 7) 37),Z2783,Z3925⟩,⟨Z1182,(R (R Z2244 u36 36) u60 60),(R u121 Z2935 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1219,(R u37 Z2278 37),(R u57 Z3012 57)⟩,⟨⟨(R u74 Z467 74),Z4130,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u94 (R Z1548 u90 90) 94),(R (R Z2456 u64 64) u176 176),Z3263⟩,⟨(R u71 Z739 71),(R Z1788 u36 36),(R u100 Z2683 100),Z3746⟩,⟨Z961,(R u57 Z2074 57),Z2832,Z3949⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4060,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 Z1277 121),Z2333,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z522,Z4148,Z522,Z522⟩,Z1569,(R u121 Z2516 121),Z3322⟩,⟨Z775,(R u101 Z1890 101),(R u37 Z2716 37),Z3854⟩,⟨Z1030,Z2145,Z2878,Z3967⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1388,Z2361,(R u57 Z3123 57)⟩,⟨(R (R Z568 u10 10) u140 140),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2595,Z3424⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),Z2764,Z3909⟩,⟨(R u7 Z1143 7),Z2205,(R u57 Z2923 57),Z3986⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4101,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1441 u90 90),Z2404,(R u128 (R u94 Z3188 94) 128)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u101 (R u65 Z1698 65) 101),Z2645,Z3635⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),Z2791,Z3929⟩,⟨Z1189,(R u100 Z2254 100),(R u121 Z2939 121),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4012,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1196,(R u124 Z2259 124),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z369 71),Z4117,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1499,Z2420,Z3230⟩,⟨Z705,Z1730,Z2654,Z3661⟩,⟨Z935,(R Z2033 u36 36),Z2803,Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1227,(R u37 Z2291 37),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z4135,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,Z1555,(R u128 Z2469 128),(R u128 (R u124 Z3301 124) 128)⟩,⟨(R u71 Z751 71),(R u100 Z1853 100),(R u100 Z2689 100),Z3757⟩,⟨Z977,(R u121 Z2100 121),Z2850,Z3954⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4066,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1359,Z2342,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,Z1580,Z2537,Z3352⟩,⟨Z785,(R u101 Z1898 101),(R u101 Z2740 101),Z3895⟩,⟨(R Z1072 u69 69),(R u74 Z2161 74),(R (R Z2885 u64 64) u184 184),Z3973⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1393,Z2372,(R u121 Z3143 121)⟩,⟨Z580,(R u128 Z1639 128),(R Z2616 u179 179),Z3449⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),Z2769,Z3918⟩,⟨(R u71 Z1163 71),Z2221,(R u57 Z2928 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,(R u100 Z2264 100),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4121,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u94 Z1534 94),Z2434,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R u100 Z1749 100),(R u124 Z2675 124),Z3668⟩,⟨Z947,(R u100 Z2054 100),Z2811,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2310 101),(R u121 Z3036 121)⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,Z1559,Z2488,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z765,(R u100 Z1867 100),(R u124 (R u100 Z2693 100) 124),Z3811⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2117,Z2860,Z3959⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4071,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1364 u28 28) u155 155),Z2346,(R u57 Z3106 57)⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,Z1590,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3380⟩,⟨Z796,(R u37 Z1906 37),Z2753,Z3899⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2183,(R u128 Z2899 128),Z3978⟩⟩,⟨⟨⟨Z334,Z4092,Z334,Z334⟩,Z1428,Z2383,Z3158⟩,⟨(R Z621 u5 5),(R u128 (R u94 Z1648 94) 128),Z2630,Z3519⟩,⟨(R u82 Z897 82),Z1958,Z2776,Z3922⟩,⟨(R u71 Z1172 71),Z2227,(R u121 Z2932 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4039,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1209,(R u124 Z2268 124),Z2999⟩,⟨⟨(R u65 Z424 65),Z4125,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1541 94),Z2448,(R u128 Z3245 128)⟩,⟨(R u7 Z722 7),(R Z1763 u66 66),Z2680,Z3691⟩,⟨Z954,Z2064,Z2824,Z3945⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,(R u57 Z1251 57),Z2329,(R u121 Z3040 121)⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,Z1564,(R u57 Z2499 57),Z3318⟩,⟨Z772,(R u37 Z1876 37),(R u37 Z2710 37),Z3824⟩,⟨Z1004,(R (R (R Z2141 u10 10) u58 58) u170 170),Z2866,Z3964⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4075,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1372,Z2351,(R u57 Z3116 57)⟩,⟨⟨Z553,Z4167,Z553,Z553⟩,Z1603,(R u82 Z2586 82),Z3386⟩,⟨Z803,(R u37 Z1910 37),Z2758,Z3906⟩,⟨(R u7 Z1135 7),(R Z2194 u171 171),(R u57 Z2920 57),Z3983⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4096,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u124 Z1438 124),Z2392,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2642,Z3612⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 (R u7 Z1974 7) 37),Z2784,Z3926⟩,⟨Z1183,(R u100 Z2251 100),(R u121 Z2936 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4043,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1220,(R u37 Z2281 37),(R u57 Z3013 57)⟩,⟨⟨(R u74 Z470 74),Z4131,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u94 (R Z1549 u90 90) 94),(R (R Z2458 u64 64) u176 176),(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u71 Z742 71),(R u100 Z1799 100),(R u124 Z2684 124),Z3749⟩,⟨Z964,(R u57 Z2076 57),Z2833,Z3950⟩⟩,⟨⟨⟨Z184,Z4061,Z184,Z184⟩,(R u121 Z1279 121),Z2335,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z523,Z4149,Z523,Z523⟩,Z1571,(R u121 Z2519 121),Z3324⟩,⟨Z776,(R u101 Z1891 101),(R u37 Z2719 37),Z3855⟩,⟨(R Z1044 u5 5),(R u74 Z2147 74),(R (R Z2880 u64 64) u184 184),Z3969⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1389,Z2362,(R u57 Z3124 57)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2597,Z3425⟩,⟨(R u1 Z830 1),(R u37 Z1914 37),Z2765,Z3910⟩,⟨(R u7 Z1145 7),Z2217,(R u57 Z2924 57),Z3988⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1447,Z2406,(R u128 Z3198 128)⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 (R u65 Z1703 65) 101),Z2646,Z3641⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z2792,Z3930⟩,⟨Z1191,(R u124 Z2255 124),(R u121 Z2940 121),Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465584 ok2465584)
