import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2479010 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 109961632350236) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 1008921229187940496) (lf 1925227)) (node (node (lf 1946361877) (lf 116561655005256) (lf 1946361877) (lf 1946361877)) (lf 132503030800529) (lf 5973401625) (lf 508967238281003088)) (node (lf 102815008776339) (lf 103916399599773) (lf 139103053717709) (lf 8389615675)) (node (lf 11476983971) (lf 1026932878649892996) (lf 486445941139210276) (lf 3211553))) (node (node (node (lf 92918464454789) (lf 123156577386536) (lf 92918464454789) (lf 92918464454789)) (lf 97318390292645) (lf 51132995510293) (lf 68726792478765)) (node (node (lf 100615582834835) (lf 125358687682646) (lf 100615582834835) (lf 100615582834835)) (lf 409620) (lf 119311441666201) (lf 1007715)) (node (lf 121506840682645) (lf 140200686117051) (lf 140202833862875) (lf 8389607532)) (node (lf 125905692565637) (lf 128107132035271) (lf 531485236149411938) (lf 3195229))) (node (node (node (lf 112710479126669) (lf 138550008840236) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 9003002018649834406084) (lf 139104396091621)) (node (node (lf 48380659310612) (lf 139653412798566) (lf 48380659310612) (lf 48380659310612)) (lf 135801968320663) (lf 14967070931) (lf 2056419)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 436900847076180000) (lf 69826438225983)) (node (lf 1035923583082487970) (lf 1925325) (lf 7047274597) (lf 1490998))) (node (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 62126769446953) (lf 135804116066455) (lf 132507192090855)) (node (lf 119307817394313) (lf 549473243359494186) (lf 68725718556701) (lf 8523800679)) (node (lf 123708011454623) (lf 55531042054213) (lf 15504023779) (lf 17114734817)) (node (lf 101716705222821) (lf 15906611405) (lf 62129453998121) (lf 102264782405656)))) (node (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 129204361715875) (lf 1728595) (lf 7449960491)) (node (node (lf 1243039678521868309) (lf 126457259802696) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1466419) (lf 5973385289) (lf 16175194349)) (node (lf 981871590655615122) (lf 139101174472877) (lf 9298167940976811344076) (lf 17114833147)) (node (lf 8338730055520019054755) (lf 14362935495) (lf 134706081112293) (lf 3244331))) (node (node (node (lf 110512261111941) (lf 138549740404776) (lf 110512261111941) (lf 110512261111941)) (lf 95119232770189) (lf 414379549934518292) (lf 68727060930605)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 123709622395033) (lf 811059)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 122610245099679) (lf 16980599021)) (node (lf 1026915284114751620) (lf 128106595147913) (lf 131407277777063) (lf 3318163))) (node (node (node (lf 918820095555379332) (lf 109963377180726) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 9003002017000365523092) (lf 139104396091565)) (node (lf 119307280507029) (lf 9076626847213796245654) (lf 16846119067) (lf 1859763)) (node (lf 8191210140627843104918) (lf 35738289045536) (lf 15101321437) (lf 572024230268092478)) (node (lf 3221561380) (lf 5436448837) (lf 62129454243913) (lf 1736788))) (node (node (node (lf 14027202705) (lf 131953878499386) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 9076770979996205891734) (lf 132507192058031)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 123709890978005) (lf 7986798647)) (node (lf 106113677893777) (lf 117111747322053) (lf 15504007331) (lf 16980517057)) (node (lf 128104447385737) (lf 1712209) (lf 128108608659625) (lf 117657945423896)))) (node (node (node (node (lf 10000375941) (lf 139648446742556) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430763) (lf 14698586323) (lf 16846282987)) (node (node (lf 86321931657349) (lf 117661971955796) (lf 86321931657349) (lf 86321931657349)) (lf 12550856883) (lf 53332287234073) (lf 16175177937)) (node (lf 18143888236565) (lf 1564735) (lf 9298154428528259072156) (lf 17114816747)) (node (lf 6778363941) (lf 468422745127460932) (lf 9003074085041039229124) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 105564659515436) (lf 110512261243017) (lf 110512261243017)) (lf 130304812884133) (lf 121510330785989) (lf 68726792233005)) (node (node (lf 819742003801809042) (lf 138553498501216) (lf 819742003801809042) (lf 819742003801809042)) (lf 105015777091763) (lf 1794139) (lf 2056437)) (node (lf 8117414155484147122316) (lf 140200551866551) (lf 1144037465621479582) (lf 139105067180221)) (node (lf 127004935774371) (lf 8560262142083443769540) (lf 9076870068535266394310) (lf 3285391))) (node (node (node (lf 1433745) (lf 125356540198966) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 531476438982516818) (lf 130307497500845)) (node (lf 101715094462601) (lf 106115288719513) (lf 68725987057755) (lf 16980549845)) (node (lf 53330676293661) (lf 12953575601) (lf 15101305041) (lf 17114718431)) (node (lf 57177826205732) (lf 7315497029) (lf 7584161893) (lf 1884262))) (node (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (lf 106114751766697) (lf 53332287348821) (lf 140203773452463)) (node (lf 7969822190145161560200) (lf 9224227824150620029098) (lf 121510733455517) (lf 16577781975)) (node (lf 123705863905425) (lf 117111478853765) (lf 59930162520133) (lf 139654890127552)) (node (lf 8560118005452542083208) (lf 114912724066449) (lf 132506789388489) (lf 131951596797976)))) (node (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 26941055131685) (lf 14698569875) (lf 1941613)) (node (node (lf 702645114753925252) (lf 131955623329876) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824083) (lf 119311441764553) (lf 1007735)) (node (lf 86322065875085) (lf 69823216705591) (lf 69825498701911) (lf 16846119099)) (node (lf 125905692565667) (lf 114912455614661) (lf 9003074083391570215076) (lf 3244363))) (node (node (node (lf 1155085) (lf 123156845821996) (lf 1155085) (lf 1155085)) (lf 8707709976289488486564) (lf 121510599237781) (lf 132507057873069)) (node (node (lf 2147688468) (lf 138553766936676) (lf 2147688468) (lf 2147688468)) (lf 105015642841239) (lf 14967087323) (lf 2056439)) (node (lf 12819112095) (lf 140200551833759) (lf 53332690051105) (lf 16980353213)) (node (lf 100617059360931) (lf 8560262142083443769480) (lf 9076870068535266164902) (lf 1245208))) (node (node (node (lf 10805715085) (lf 139650191573046) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 122610110881991) (lf 1957999)) (node (lf 101715094446217) (lf 105565532897432) (lf 53332555767837) (lf 1040503)) (node (lf 106113677910173) (lf 12953526433) (lf 1859683) (lf 9408965512754617893054)) (node (lf 97318121824393) (lf 15906513101) (lf 7047258153) (lf 85772107743256))) (node (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 53332287348809) (lf 1144046262788341934)) (node (lf 120407194837147) (lf 9224227823600260169882) (lf 123709890928797) (lf 2056315)) (node (lf 11208532131) (lf 125907840311429) (lf 59930162274341) (lf 3187075)) (node (lf 163834346553387) (lf 123709085524113) (lf 1080992019110461640) (lf 94568469331996))))) (node (node (node (node (node (lf 1335429) (lf 116558702215196) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 1080978823225868432) (lf 7449976939)) (node (node (lf 46731190542357) (lf 117661166649416) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607889) (lf 53332287332425) (lf 508967238281003056)) (node (lf 120407194820755) (lf 139100906021037) (lf 121510330736797) (lf 8523833451)) (node (lf 12013854883) (lf 1026937276696404100) (lf 130307766132963) (lf 3277089))) (node (node (node (lf 110510650499205) (lf 125355600674856) (lf 110510650499205) (lf 110510650499205)) (lf 103915728511147) (lf 414379549934633028) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 3355738132) (lf 123709622493385) (lf 1007699)) (node (lf 103914654638221) (lf 106115691372719) (lf 140202833862871) (lf 8389607516)) (node (lf 774711505958748292) (lf 114912455614601) (lf 64878166204514) (lf 3277149))) (node (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (lf 11879702699) (lf 8117540287063797563540) (lf 132507057823949)) (node (node (lf 88520954929301) (lf 138554572243056) (lf 88520954929301) (lf 88520954929301)) (lf 7010591510958326464662) (lf 16846151899) (lf 2056403)) (node (lf 12819095703) (lf 1581121) (lf 436900846807679008) (lf 572024230805094494)) (node (lf 1035927981531660455) (lf 1925339) (lf 57731273498697) (lf 1523770))) (node (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 1369155862660481064) (lf 9076798002144061571270) (lf 140203907735787)) (node (lf 119309428072601) (lf 549473243359494170) (lf 68725718491165) (lf 8523800663)) (node (lf 88521223381137) (lf 1459212463857270853) (lf 15772459235) (lf 17114734785)) (node (lf 97318121808009) (lf 14832738445) (lf 7047028777) (lf 105563317338136)))) (node (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 129205167055019) (lf 5839167571) (lf 16040960235)) (node (node (lf 86321931657363) (lf 131954818023496) (lf 86321931657363) (lf 86321931657363)) (lf 450611) (lf 48933972287513) (lf 16175194345)) (node (lf 981886983952629915) (lf 139101174472861) (lf 8265136760400524181660) (lf 16980599019)) (node (lf 1351717) (lf 15436677319) (lf 130307766132933) (lf 3260721))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 130303739125901) (lf 121510599237843) (lf 62129722466349)) (node (node (lf 100615985488019) (lf 125359358771296) (lf 100615985488019) (lf 100615985488019)) (lf 64875347238962) (lf 1008925627905638600) (lf 679987)) (node (lf 8117288054694580748428) (lf 140200686117023) (lf 140202699579551) (lf 16980599005)) (node (lf 1026915284316102788) (lf 128107132035269) (lf 128108608413863) (lf 3244397))) (node (node (node (lf 918828891648401540) (lf 116560447045686) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 9003002018649834291348) (lf 132507057627309)) (node (lf 88520954929289) (lf 9076653869361651826838) (lf 9224371956933029675162) (lf 1728691)) (node (lf 1318945) (lf 4362469408) (lf 15101321377) (lf 572022031244836926)) (node (lf 57177826205732) (lf 6241787981) (lf 62129454243881) (lf 1753174))) (node (node (node (lf 7674638256168252833928) (lf 138550948364346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 9076798002144061472918) (lf 140203773485287)) (node (lf 7969822190145161576596) (lf 138001528610971) (lf 139103322218715) (lf 17114783975)) (node (lf 123705863938193) (lf 125907840344261) (lf 15772442787) (lf 16980385985)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 132506789404873) (lf 123155503644696)))) (node (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (lf 1053944578930204834) (lf 14295916691) (lf 16040943787)) (node (node (lf 117108525703317) (lf 123159530176596) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 6510288921) (lf 16175177905)) (node (lf 88521223397525) (lf 35738356244535) (lf 9298167940976408625308) (lf 17114816731)) (node (lf 1315106069726691365) (lf 57180510822468) (lf 9003074085041039229092) (lf 3227973))) (node (node (node (lf 756688309946753156) (lf 109962706092076) (lf 756688309946753156) (lf 756688309946753156)) (lf 130303739076749) (lf 121510330785941) (lf 110016382146554406048989228)) (node (node (lf 963857191877664914) (lf 139653010145376) (lf 963857191877664914) (lf 963857191877664914)) (lf 105015777091751) (lf 6376104027) (lf 2007267)) (node (lf 8117414157133615890572) (lf 140200551866543) (lf 1144037465621446814) (lf 16980549869)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 64877092331602) (lf 139104127393965)) (node (lf 119307280507017) (lf 101717107875993) (lf 68725718605909) (lf 16443547861)) (node (lf 53330676293657) (lf 12953575585) (lf 15101272273) (lf 17114718399)) (node (lf 97318121824421) (lf 7315628109) (lf 62129454227529) (lf 1966192))) (node (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 48934106603593) (lf 1144046262788374758)) (node (lf 1269787) (lf 9224227824150620029082) (lf 139103053766813) (lf 16577781943)) (node (lf 123708011454617) (lf 125907571875973) (lf 59930162520101) (lf 139654889996480)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 132506789388457) (lf 138548666662936)))) (node (node (node (node (lf 13221798021) (lf 109962437656616) (lf 13221798021) (lf 13221798021)) (lf 59926672416805) (lf 981902380739747986) (lf 62129722712165)) (node (node (lf 954846693886673028) (lf 138552693194836) (lf 954846693886673028) (lf 954846693886673028)) (lf 837769598262853778) (lf 119311441764505) (lf 974947)) (node (lf 103914386186389) (lf 106115691405495) (lf 69825364451415) (lf 9372081034554964132026)) (node (lf 95119098552453) (lf 119310502125765) (lf 9003074085041038983332) (lf 3260747))) (node (node (node (lf 86321394720901) (lf 125355869110316) (lf 86321394720901) (lf 86321394720901)) (lf 8707655931444491223180) (lf 119311307415701) (lf 139104127639781)) (node (node (lf 48380659310612) (lf 139653278580836) (lf 48380659310612) (lf 48380659310612)) (lf 100617327796375) (lf 14832853203) (lf 2023651)) (node (lf 14966595743) (lf 7084410014100092207262) (lf 53332689952801) (lf 139104664527069)) (node (lf 127005338427555) (lf 8560262142083443753096) (lf 9076870067985174806694) (lf 1277980))) (node (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 35737416605737) (lf 119311441649815) (lf 62129856929895)) (node (lf 119307280490633) (lf 101717040758936) (lf 68725987057741) (lf 974951)) (node (lf 123705863954589) (lf 12953460897) (lf 6913040483) (lf 17114833137)) (node (lf 128104984289447) (lf 14832738501) (lf 57731139051561) (lf 92369177608216))) (node (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 6510288983) (lf 1144045712696983726)) (node (lf 102814874558611) (lf 106115557187757) (lf 139103322218701) (lf 8523849851)) (node (lf 11476967587) (lf 125908377182341) (lf 486445941139456068) (lf 3285391)) (node (lf 96218878664867) (lf 132505178546321) (lf 1080992019110461608) (lf 100066027552796))))) (node (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 1080987069898653840) (lf 7315742819)) (node (node (lf 5704458261) (lf 123158724870216) (lf 5704458261) (lf 5704458261)) (lf 7084346957107568115856) (lf 6510288981) (lf 508967238012370992)) (node (lf 120409073868947) (lf 139100906021021) (lf 139103053717661) (lf 8523833435)) (node (lf 15235080355) (lf 1026937276964839556) (lf 128108474425541) (lf 3326241))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 97318390292621) (lf 414379549934632980) (lf 62129722662957)) (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (lf 3355738132) (lf 123709622493337) (lf 1007667)) (node (lf 121506840682637) (lf 106115691372703) (lf 123710025162911) (lf 68727664902236)) (node (lf 1026915284316102818) (lf 128107668906183) (lf 64878568865895) (lf 3211615))) (node (node (node (lf 112710479093893) (lf 102266795671606) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 9003002018649834406036) (lf 132507057823917)) (node (node (lf 84122774184073) (lf 139654083887216) (lf 84122774184073) (lf 84122774184073)) (lf 9076653869361651925158) (lf 14967070875) (lf 2056371)) (node (lf 14966579351) (lf 4362584112) (lf 436899747296051232) (lf 572024230805094462)) (node (lf 1035927981531652258) (lf 15705260236) (lf 57731273498665) (lf 1572928))) (node (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 8191327264458147414166) (lf 132507192090799)) (node (lf 119309428007049) (lf 549473243359428634) (lf 105180088500219139439820828) (lf 8523800631)) (node (lf 106113677893785) (lf 1459221259950293061) (lf 15369789603) (lf 17114603713)) (node (lf 128104984289445) (lf 15906480269) (lf 132506789404901) (lf 109961363914776)))) (node (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 6107603027) (lf 15906726115)) (node (node (lf 117108257235091) (lf 138551887888456) (lf 117108257235091) (lf 117108257235091)) (lf 483379) (lf 5973385241) (lf 16175194289)) (node (lf 981886983952621714) (lf 139100905906333) (lf 9298167940976811344028) (lf 16980599003)) (node (lf 3020234789) (lf 15436792007) (lf 128108474179749) (lf 3326257))) (node (node (node (lf 110511187435657) (lf 100067101294636) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577765) (lf 119311307530437) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 7919296562) (lf 1008925627905540248) (lf 549504032302579762)) (node (lf 8117414157133615939732) (lf 105015911309487) (lf 1144037465621479638) (lf 16980598973)) (node (lf 96218610196643) (lf 128107668906181) (lf 127008828350631) (lf 3309933))) (node (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226795) (lf 1761367) (lf 139104127590605)) (node (lf 101715631349911) (lf 9076653868811560468630) (lf 1810525) (lf 9224480056518695862450)) (node (lf 35736342732825) (lf 12953575613) (lf 123709890961617) (lf 17114816735)) (node (lf 6979657764) (lf 7315529805) (lf 7047274569) (lf 1835104))) (node (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 9076798001593970114710) (lf 131407411994799)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 123709890977949) (lf 17114783959)) (node (lf 123708011454621) (lf 112713432342661) (lf 1053968771944571042) (lf 16175079617)) (node (lf 8560118009301034123428) (lf 62128917192777) (lf 132506789404841) (lf 125354526933016)))) (node (node (node (node (lf 13221601413) (lf 100066832859176) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 14698602707) (lf 15772442795)) (node (node (lf 117108257235077) (lf 125358553464916) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 5973286937) (lf 16175145169)) (node (lf 88521223397517) (lf 69823350956091) (lf 1826911) (lf 17114816699)) (node (lf 95119098552483) (lf 57180510879817) (lf 8707908163813707907236) (lf 3162443))) (node (node (node (lf 900803498022609028) (lf 116559775957036) (lf 900803498022609028) (lf 900803498022609028)) (lf 130304812884109) (lf 121510599237829) (lf 132507057873125)) (node (node (lf 963870386419851410) (lf 126459138850916) (lf 963870386419851410) (lf 963870386419851410)) (lf 105015777091735) (lf 6241869907) (lf 2007251)) (node (lf 10805829787) (lf 140200551866527) (lf 1144036915530088606) (lf 16980549821)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 11678236816) (lf 131953610063926) (lf 11678236816) (lf 11678236816)) (lf 16040583343) (lf 64877494992983) (lf 9298240007368016167116)) (node (lf 119309428007063) (lf 106115288604825) (lf 68725718605853) (lf 138554908639444)) (node (lf 1297089471455658008) (lf 12953559217) (lf 15101272225) (lf 17114587327)) (node (lf 92919941079177) (lf 14027432133) (lf 62129454227497) (lf 2064508))) (node (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 5973401685) (lf 1080995317913796782)) (node (lf 87421711769747) (lf 9224227824150619963546) (lf 123709890928845) (lf 16577650871)) (node (lf 123708011454609) (lf 125908377247941) (lf 55531981545509) (lf 139654084690112)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 128108474212521) (lf 139648178307096)))) (node (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 216197523944275980) (lf 1744981) (lf 68727060930667)) (node (node (lf 954848892909928580) (lf 139652204838996) (lf 954848892909928580) (lf 954848892909928580)) (lf 3422855189) (lf 123709622509769) (lf 974931)) (node (lf 121506572230805) (lf 106115691405487) (lf 1576312652513886294) (lf 2072701)) (node (lf 125905692598437) (lf 128106595147973) (lf 1892455) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 126455380754476) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488486540) (lf 134704738771093) (lf 130307900350637)) (node (node (lf 5905784852) (lf 131956831289446) (lf 5905784852) (lf 5905784852)) (lf 105015642742935) (lf 16846135515) (lf 2023635)) (node (lf 10671579287) (lf 9371810785588751483038) (lf 53332555735073) (lf 9335178535360133824700)) (node (lf 127005875298467) (lf 181426532859980) (lf 1908841) (lf 1376296))) (node (node (node (lf 14026940557) (lf 109963645616186) (lf 14026940557) (lf 14026940557)) (lf 62125695672361) (lf 135804653068487) (lf 69826572574823)) (node (lf 119309428007061) (lf 105565532782744) (lf 68725987057693) (lf 974935)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 7181475939) (lf 17114833121)) (node (lf 101716168335497) (lf 15906480325) (lf 7584161865) (lf 94568200896536))) (node (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 53332287348761) (lf 1974385)) (node (lf 120407060603027) (lf 106115557187741) (lf 123709890863261) (lf 8389615723)) (node (lf 12013838499) (lf 1026937276964864197) (lf 486445941139456036) (lf 3227925)) (node (lf 102816082665643) (lf 132506252353681) (lf 1080992019110232232) (lf 102265050841116))))) (node (node (node (node (node (lf 10872832132) (lf 123155772080156) (lf 10872832132) (lf 10872832132)) (lf 102816082649251) (lf 1080987069898621072) (lf 7315742763)) (node (node (lf 5704491029) (lf 125357748158536) (lf 5704491029) (lf 5704491029)) (lf 8855234388183685070992) (lf 53332287332377) (lf 508966138500743216)) (node (lf 837756402579759250) (lf 106115557073053) (lf 139103053652125) (lf 8523833403)) (node (lf 15235113123) (lf 127008023060679) (lf 125909316706469) (lf 3227941))) (node (node (node (lf 110511187370117) (lf 131952670539816) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577771) (lf 396363501956268052) (lf 68727060930637)) (node (node (lf 118208171548823) (lf 138552827412566) (lf 118208171548823) (lf 118208171548823)) (lf 294932) (lf 119311307448473) (lf 811091)) (node (lf 121506572181645) (lf 140200686117047) (lf 140202699612375) (lf 8389492828)) (node (lf 1026913085091496068) (lf 119310502125705) (lf 131407277777095) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 9002984002601856041108) (lf 139104396091597)) (node (node (lf 101715094462613) (lf 139654889193596) (lf 101715094462613) (lf 101715094462613)) (lf 9076653869361651925142) (lf 14698569883) (lf 1859795)) (node (lf 14966841503) (lf 4362584096) (lf 123710025212113) (lf 572024230804963390)) (node (lf 1384489) (lf 1679437) (lf 7584161895) (lf 1638472))) (node (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 9076798002144061571222) (lf 140203907735783)) (node (lf 6789122479188201341064) (lf 549471593488007194) (lf 105181121531399715726917660) (lf 7986798679)) (node (lf 123705863938201) (lf 1459221260487196741) (lf 15772475619) (lf 16980517089)) (node (lf 128105521160357) (lf 8707854109071898083468) (lf 128108608659657) (lf 116558433779736)))) (node (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 14430150867) (lf 15906726059)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 6510288969) (lf 16175177961)) (node (lf 1286173) (lf 1135011022429847708) (lf 9298167940976811278492) (lf 16980598971)) (node (lf 6778331173) (lf 1646665) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 110512261177481) (lf 102266124582956) (lf 110512261177481) (lf 110512261177481)) (lf 103915460010125) (lf 119311307530389) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (lf 7919353911) (lf 1008925627771322520) (lf 2023669)) (node (lf 8117414157133615939724) (lf 105015911309471) (lf 1008928926708973726) (lf 139105067180253)) (node (lf 100616656707747) (lf 128107668971721) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 1302673) (lf 123157516910646) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 531476438982516818) (lf 139104127590573)) (node (lf 119307817394327) (lf 106115288719529) (lf 53332555817045) (lf 16980549861)) (node (lf 53328528777241) (lf 12953575609) (lf 15101305049) (lf 17114783935)) (node (lf 6979715113) (lf 6241755205) (lf 7047274537) (lf 1867876))) (node (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 1777753) (lf 140203773485231)) (node (lf 7969822190145161576584) (lf 7010609527555859234970) (lf 139103053766869) (lf 17114783927)) (node (lf 106113677861009) (lf 125908377215173) (lf 1876069) (lf 139654890127584)) (node (lf 8560081976655523119240) (lf 123709085556937) (lf 128108608430249) (lf 126454038577176)))) (node (node (node (node (lf 11074183301) (lf 102265856147496) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 14430134419) (lf 9224444023324234498218)) (node (node (lf 117108525670533) (lf 126458065109076) (lf 117108525670533) (lf 117108525670533)) (lf 12550824099) (lf 123709622509781) (lf 8892402629997261095088)) (node (lf 121506840682651) (lf 69823350956087) (lf 69825498701915) (lf 16846250171)) (node (lf 125905424130211) (lf 468422745127460932) (lf 9003056068993060733092) (lf 3195211))) (node (node (node (lf 900812294115631236) (lf 117659287601196) (lf 900812294115631236) (lf 900812294115631236)) (lf 6936768500368374268044) (lf 134705007239381) (lf 139104396091627)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 105015642841255) (lf 4501428942933745877018) (lf 2007219)) (node (lf 10805829783) (lf 140200551833775) (lf 1843297) (lf 16980484285)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 9731940489) (lf 138550679928886) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 119311441748167) (lf 8855504637150434525356)) (node (lf 101715631349909) (lf 105565532897448) (lf 68725987057749) (lf 2023543)) (node (lf 88521357631641) (lf 12953526449) (lf 8302034753247350751392) (lf 140204578824383)) (node (lf 128104447402149) (lf 14832771277) (lf 7047258185) (lf 2080894))) (node (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 48934106603545) (lf 1144046262788374702)) (node (lf 102815008792731) (lf 9224218816401005428890) (lf 139103322218709) (lf 7986815065)) (node (lf 8265006124671624773776) (lf 117111747289221) (lf 59930430971941) (lf 138554573062336)) (node (lf 1400875) (lf 132506252353737) (lf 132506789159081) (lf 92369446043676)))) (node (node (node (node (lf 84122371432581) (lf 117659019165736) (lf 84122371432581) (lf 84122371432581)) (lf 486415151055273996) (lf 46734814781461) (lf 68726792478821)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 409636) (lf 123709622509721) (lf 974899)) (node (lf 121506572230797) (lf 106115691405471) (lf 123710025195735) (lf 68727664902236)) (node (lf 125905424130181) (lf 110514274869385) (lf 531485236149411938) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 131952938975276) (lf 95118293082253) (lf 95118293082253)) (lf 8707709974640019669132) (lf 121510330671253) (lf 139104127639725)) (node (node (lf 5905842201) (lf 138553901154406) (lf 5905842201) (lf 5905842201)) (lf 135802505322663) (lf 14832853147) (lf 2023603)) (node (lf 12819095707) (lf 9371810785588483047582) (lf 436900847076180048) (lf 2089087)) (node (lf 127005875364007) (lf 1794253) (lf 62129454243941) (lf 1409068))) (node (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 122609976533143) (lf 1648379043718709350)) (node (lf 101715631349897) (lf 1531963) (lf 68725718556749) (lf 974903)) (node (lf 123705863954585) (lf 1613893) (lf 7181492323) (lf 17114833089)) (node (lf 128104447402121) (lf 13758931085) (lf 7584161833) (lf 100065759117336))) (node (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 5973401673) (lf 62129856946225)) (node (lf 120409073885339) (lf 139101174472891) (lf 139103322218653) (lf 8389615707)) (node (lf 15235063971) (lf 954875284611965060) (lf 468429893160960036) (lf 3326229)) (node (lf 129204361732267) (lf 1080987069898653896) (lf 1080992018976014504) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p2479010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1648669050228c60528054932f201c3b68996942f052c1a34a03836e1fec3b0876d1022265e3ff82af862e0aba2a5c6bd0d8e104c2088007078a06c433085b288bb1584369836f0b22190c31a8907078a07862088440830711bc40385bd1016171c2e0880d10120fdc0c18805071a11d41d8836f1005060e40385c7101a0fdc2e088090b9e1fdc37b846f0b7a28c4401848d0fb200c41dd836b06e6060c35a86c7082a105c1e280070c6a065c2c941838b7a201c1fb803107760dcc1b583b903c2060c35786cf101e117428a852308be20442a586fb01de1db416987ff0ff60c5c3a3445d87ee119c053845d0aae285c230c4cd0e4511760188171019a265a0f0c6bb0aca158c00383c50146147c23341838b7a201c1fb803107760dcc1b583b90306118400380a31406147c22e83c50c6a164c2a580ef01d2078403886970c221b32519c26d00a9280e1fb855708ce1d843b6814b0dea20443ff87fb13030c5c1a34461832e164c31a83c50a3e155c349815f02e226040f74183900e0fdc01883bb06e60dac1dc8a31099a280c30c86410b1e203c28884b9097a12fc5198007146e118436681830d2607ba51bc4670dda204451ac6fb0e3d28ce05184670d7e1bd403e87fb00fe23e2501c4cd100e0fdc01883bb06e60dac51885930316065c00380a31466203c28884b9097e280c233807f0d7e01f2519c767100d28c620786d306de11044838a2f8c6a28b62b18590945706dc2db4a29812a111a513c02706e20eda511c8f7144528961af895094470da42204283850609bc02a4a2180ca092402a47b58e3e1a8c37f86fd08461e561de83650f2a1ed43c847798ef21e541de4a1f81520e1c2344a1d8cba14643a44a1b8ab615f250cc38d0bde0e2250bc7670ec2203c37d8810942b1bec39047538d121d4c33b4a138c1619dc12a824f05e128461c3899d0d8e16da507c141098a14c2506c40b08a1122e042848b14170a8435584268e9707b40f782d30012015c01a47498e961a643a44a098d3e1a943a34a078d6e1ac401f89f8940b05940b38874940727fc1524a0184e22742155c6e506320aaa4e5c4a9139527fe352872293fb14ac02a49fb8a4a01524fcc9e313ef01544fac0f7065e0bca4f1c1fd13c5274e0fe89d293e7133422449f184a207ca4f7c36f0b2127b632e868093d71b0439e49e981f6254a4f3c20105dd27963cb83bc93c70cb417849e1845604ba4efc6ef058d277607b814893b70ccc19a805493b31c3c38a876e93af0a3415249d5852624d208dc9b302360bcc4e9c0f700a927460ca81ea939f080417b49cd81261414368840f0889272e0b380e8939303fc1e24991852203dc197899092ff0c744bf49c78a321d1a4d7c2f305ee04e44d749c584ca015208dc08b000e0a5c10382f102360be24e1c331058d181e0d9832d058507e610e821f0c0e07e24e0c6c7088926fe385870d078925be2fa896e937b0ca41958054937707cc0bc81f49373135c2a249b786360b1a4dac1b300a926ce14c89b1852e001a4d7c24d00a926b60cb81f0935723cc40a49a98c9e164a4d3c6db0dba20941c3881e934b19042c949a38dde0ce416349a1836e07c24cbc05504da07cc0fa8253132d267e38a82f8933b0e1c378846893371bec317872092df129c1b786d312de065c003808d0826111a4b7c6d312dd26660d78006932f0fdc34b858f077526563808722932716bc3ac4991858e263e35c82f2931b1b4c1b78596931706bc14982c8931306bc0f5498791e6212a4c2c6df1201260e479884e930306b402a497f863e01524bec1b312e725cc191897b8d7e0b2a4bcc1af05260b0a4bbc24712eb04e402a497386460b0a4b8c26b036607ca4b7c36f12ca165a4b6c26b00a925ae0fa81f302f206a24b4c4110889259e1dc83b707aa0e124b2c6d30d8e15944aa844692c71bb42334961870e16da4afc95f04e209d443d495f906209fc41f495d894e0234076495b86d616624acc3f70771255e2ad85c10afd2556046800692a3102c4a84953882601f24a8c475084d253e3ae8874929b12a40b980ee9297206c44385f3111525260a08108885b1b1c2168596928f13e4222494589ee11124a1c317068925062078468927f13640a88540927b03cc171493b88261b3249cc5610bd216ca058c13d00ea02c249bc14d069524d614a80069267103c23349318a0a1cf2497c4fd09da0f12496c481110524ae2078462925302342098444924f0a7c0c581f4924b05c402a49238b9e2222490c6e90b421aa4156491f807e090248ec18b053d246e0c6829e923300fc035491783220a7a48ac1810389244e35085a08e4b186439249118ab61682487c6e9055524360c7829e92170a341504909848208f40bd8214920f13a4482c4f50789240e188890185160aaa47fc151068d23f6146829e91f7105423648f985160a8247bc4ef11eb14041e248f385160a8a478c1910af923be07388ed80fe0a82475c6190e4123a612c834491cf1c0439048e5810e0a82471c30105d208f2470c7110e260f1246fc16b02b6015246ec5ed036e07ca46dc85d10ca217c46cc3610845235e27985070789235646a847b091e220a46ac89f08fe2212469c47b09261fa2468c89108f6224a467c36f0881233646688b50b8e22da466c5d10b8222f2465c8510ba22152464c25f0689) (ReplayFast.packedGroup 6 0x4ca3c9c7b30f252c460db8b0f806207ca586c6eb0cce16c2585c6eb0ad21b324bec2cf12f92c26234846b082a14c2583c3e300912c160438acb95960a82581c6d10a0a2c062248443081e12b257fc70115fb1374391479f8f3e0ef257dc18f0baa074257cc6190e4d2bde30c873c95eb0a2c1564af38d7a1102578c50508892bbe16381dd05992bb6207849908892bae27784ca92eb0b24163825112e92ba635786b5074f119c1d3846c95cf1c5c0d54ae58d96111a571c0810181112e04280c08887110c35a844a95c3024456fc08b000d11ce205847306c2109a56ec031076d2b6e26b842495b30e1c4b785b10ace0f12568cad115af1a8c2124ad585160a7a569c18f11e52b46214871f06be2b3e30c8598959b0a8c565c6ab08490c7e18f80f705dd2b260b4897e958f09dc562c26700a91cc6248873094fb01fc53e4abd84be0d2a189c7090e160c4c44e88f7137e1c3c436837515792b0e12d834a95830d7c1c94abf8102242a55ec6c30d6229cc2244abb91da112255cc08105452ade0c788fc956b1b0c358844101ba1122559c14102192ac6023823e955f06dc1624aad82a20d2a555c40b08492aa61ef8598954f096c0e84aa58bca164a551c3ed0a892a8605682c8953f1b7c42c47998f320ef254ec6c30d722a6e054846895330d842e985809527121c0a980ba94d701d45354a91810e13645414a8b8afe1a9c2134a8389060d84214495b81520b1a4a8c31105891cc60a780c08aeb0d7c21443138e1226fc387886d0d821ac44a883130aea21fc185873111fa062c541895b11752a1e0b281329507062c0c8818f108620ac023827104811cc6387870910da0a3439889be8aeb1c244df870f10da15d432686531176210c53ac19111f915d6189857512a1245e36d88c0880f1b0435884068aeb1c3c384886d0e16235c14689bf11fa0a840c5807f0aea210c1868047048204cc12c8a808aeb062c36086b11236064441588bb080f17d42c943138e121c2c4a888d70aea22a4387886d051a10744df86f90d8a1ae4447840711820e2c2e6891714ea21fc47e82a1031601fc0428a870fea210c48d8a831056231412f834506220c4c42c8a7981520b4c16349178e1226fc3268a8b0ab622ea203c7090e1e21b414689bf080e1cc632686531176245c42144078e12223c24489510d621c2c46b873110fe0c2c3b488c50bba1c3c436828d137e1b043b588b307da29e41c8835f06c222ec2cc84070316107c1514a758e121c2c46b830b0ed62a440ac8a93141e29d40964a9780fe2a560c582a295271b0c35c846308da029c2574a918e1e1c3438486c30d7214c4231846d095e032406780a3021a04b253cc70907221b04358835f06c229e2398c70f0e1221b438588d7051a26fc37c86c10d6223f4150818b00fe1cc454388431236064441588bb151f17a42c94a87861a2a1a546c18b11f92a2e38489bf0c32193445d858d86c215ea203c86d0bd220ac5308843008e101c1f3835f0b1a109c120807f06b604ca203c40700a201a448449518e122044387870910da021c48545758e1e1c24436828d0aea1cae47288108aeb1ca4387870910da0a34395807f08161b7437c86c10d621ab4151895103160d7c2ba4a85810a0a8a395c72b0e5a1ca4387870910da0a344df86f9150a0a7c541818b10862a1e0238131047e03cc0fb82e6950b0a345438a8510fd2a2612c835c950b1b0435882a1010a1fd40b28a84950f1b0435883430eea0a8404287f502ce2a1614f813303160f7c02385991086064445d4a838d821ac448d829f1056062c0c888bb0be6164a398c7090e16235c4df86470e620f9432988c50266210c12f8a8182960d2a53fc191054929f6384870f121621b2065c0cb03d529ee050800694f3164445d45758aea166445d4a23937e1c2c36186b1144529de0d782c494eb1c3c4368a73851a23b2538c3750b311e6e3d1877b877a1dec3cd4a6f808e0902536c24b03020852535c13d021929a624a80bc94cf0dcc2cb4a658d4215f2531c303040a08fa530c28d1235297e22e819f03e2164c2cb83dd001e0dfa492c15f1249297605482c914b703ac077800b13a929662f08a5787da0e5252ac0a90591294e2b086f1070e179c2db4a518c52239a527c5e903d9293637986f5112e11d44514a4b8afa1a843904a498b8a072a4cbc4ef132d291e04282a683570a4418d82f2834b069400181aa948b0f8430783c4948701bc25f81089483188c3904a3f833e07c251ec13b1477019402a4a39834206640034a3786ea11024cbc4110891152e2b0836f0bce165a22ec6d3033e0dec2cb4183900e16f4237818308ba20141c386f10a9620341fb83b1077225bc4cb83c5140719842b385b0932f0da41b58803101212342ec87d900621fda4b7c51f0def1054231454b8de20e1c23785bd0ba2177c40487f70ac216dc0d881b50a96200c24687d900620ee41db83f906e601540038525082e118a2a5c40f12561b4c1b784410a8e0ec222ec1830b7a120423a87d91006117440685d10bbe20243fb85610da60dbc4b7819f0b2d117623a880309021f640c186f708de201c2de83f708ba20242ec87f700620eec1b483710a96265c35985670ad2241c003808d0889265e23a8803100e0fdc23784810fb200c41dd837114061d8440889970ff61bcc16989d50b66)) (q (ReplayFast.packedGroup 6 0x4a403584bf07ae142254fc547099a2e7c487c71d083a1434183805102d209dc01f8127025212fc28483c107c2238c4844901924e1efc38e841d0f8a2d8c286892701a20c1c480890f153e099c5ce4ba7972a01525cec4cd132a1c7420e850d00aa1f0c5cac0f705ea08041128ae102512e4e4ca8844953f1c7420e87c5124e0344480890f0a1a0c1c5b1871d083a279c500c4cd1699243e480871d083a14341838b6304ee00b401f806b06ba0f5c3b78509097612fc25c812901ba031c4b18b8b024d24061888901099a2a7a480c71d083a14341838b6300a209dc016803f00d60f5c28484bf0252022c0488007120201fc38e841d0a1a049c2428b8b109e208414588f30316063c11b88ab121e060452988ac92030b540ca89bb140208dc2f7891481a3133420e871d0eda14340688b9d04f20c1c5ca8901174a1c7420e850d060e09e42a384cd024e2e645c94ba582d200bc5d1c2db06b924062668901173f25fc5a6c9950f85240618884cd0eda03445ce871d083a143418382790a8e05a401f87631202049c09484bf169a238a5cec547105a1f7404288f30316109421486a306be1c7c30c8579107617c42ca4b958eda034438e841d0a1a133413c8307172a2a7c5ce82db06ba04940908b9e974318641204b9f84f2107438e8b990e3a1074286830704f2151c2668b9b0d1e09040c58995159a02143f04b9d8e3a10742868b9504f217dc5cdc71d083a14341838547099a26540938b990fc2211404288f3084a10a40c586a306be1c7c30c85790b2a21925ccc50d060e2e1c08b815900aa07f417ac2f50d8a0bba093c4cd00fe049c566842503161a8c3928240972f062c4794b9584f205a448c4a9f862225fc4de890184de1eae36c8a9e8a8f121424687ea84df2654480884481a31c7420e876d0a1a13345b18547005a00c401387ab172a20b441c8813090a265441782fd13662e0428483c107c60344141826f01ee0c7c09482f3041e05ec03f86c10d6223cc5688571831e20ea068c71d083a143426688390dbe265441782fd004e26cc5c0850907c60f841ed828b005a2d8c1c7835d0ae21d8c06880d9106e04a450780f701f62ba402a8007040e2cbc178883b0d82144a5cac76d0a8e00b43d5871d083a2d8c28684cd04f20c1c4f38b938ec62dc64ca8b708a8f151c4168b918dbe2bd22b8c67d08161d8c42186fb0ae1151e3b6871d083a2d8c13c850d060e24643d589e7016e1d8c2a384cd132a2e3e57a884493cf14345c3808b023a024400389b313cd2e1e2868b83170e2d361f085088f5702dc38e841d062225fc3d58b8f0bd62d325c7c4cd132a21144338b8d8516243a3d5c41d0f552e2e2428475113d1eae26689950f5515c638f86ad0c0a15c25c4c863108a2cbc4324b878a1a2e0c28483e302522e164e9823c970712fc5c08129008626ca5c0c4bd097e0bca5bfc6dd0dbe21323d5c9bd0e3a151c3d5897f10c621b428c886092330fec48c4b7d83162cd25bdc03f02512dc639186fb10d91eae1888b1512fe21b2288c06b07c600fc2884793899a2c822b8c40b16e21ab41e885710c660d943c987aa96f311d45824b77831e286a5bac08711f12dce145890c96e3102c23a842296df188c3934b6d8e2e0f125b5c043023e26cc17b4b2f890a0a2c5974b698d461c7a597c727168215e414f441f8d4e107c2bf4b258146119a57cc61914bb13343934927899a2c9457c8b2f124e2cac43f4927899a2cac49349fb899a2caa493c927099a1fd44478a5d10b22ccc168882b09121c7420e8b63099a09fc39189950d4621b4212831b010e27ec1ae4b67858e0b1405289b494bb12241458b4106be0d8445d872712360a7c30c882b031617cc2ca49fb85fa20422a3c6d70db21b7436f866d0fea22a442c85eb16c612845a683870152151c1688a5d08d600b40df89fa924f13344ff87230e4e1bec31787f5117617c448d882b05aa00c413f892696cb06cc1624b6382ca05cc2864b61802e0272597caf9099a2cbc59588c4863f0bf418f4b2f899a2cba5afc5c70bba22225aec6590e892d3625086f1070e2d742848ad9897612e42314917836e294c3f6466d8db2245a2a3c4a90de20e1c4b78b5d07722b641e2854707f219b45a6846a96bb0f6c1eb83b096b70c94191805496b306440c6882296af13f41e249239246178c2e688249247248c40d4b55810e2aaa5a9ca610fc125b613e896c96970cdc19c8054969302a40774af995f213345a4876516952d36053805496931d8457c4b31805601aa57cc4cd166212145998b49169a1d8c40c85f3166a2d040c5835f15f216525a8cb330f792d3e4ca87e0969b2d24266876310ee064459a4b4b965e21ea5a4c4cd16892d1e14882fd05e52d163938b438c521f4a5a0c7230b371a8c21145958b361acc2ca4b3f8816114a59ec62f0c5222da59dc3ed0d0d2ce60da86710b652cde0cf8006966b27fc14f4b3393fe246a598cb3110e9144e2f885908a1b144c1df850c96631d8c5984a3f805228fa598c4cd115e2cbe3148726965b1a7c1504b2b8df61c8a594c56116192c9e50688a4964b13342468b23810a2b2a590c9ff05412c7e309820e963b06541008236963708040c44b198d5e1acc0da86690b652c5e01781f294571abc3598a2a962b1bec3a34b13807e2c4a503c6b10d6e27e45038b1382c6) (ReplayFast.packedGroup 6 0x112a487c29108971c5c10282f0823f046c06884cd023e0c042c6411f89da133408f8619148a28d443f83311696216c01f828d123a08da110c18b0475047e266894d0b19046e068811f0896046c13b826704e2133402a8b5b0442056433e8307083a1c7454f876f08d61bbc05282cb058e1b14365829313aa0704021809101ce03ac0948027028212ac3ac85af08d9088613382770e3a107402a8b5b060e133414889f9063e2e0436086b10df22914110850907b616643e786230e3d09be3ed818f0fd9046e08f83070e3a107406884cd023609bc4878a9f06ba2d8c2354a9f85a211aa502c28d0f2b0214150446b8e562d3a225c11f01a21334235844b04f21e52225c0d1023e0c1c225826f88de12145c5854704de02a450282d106ba03bc4f3c02d16b5112e23583070e3a1074266890f0896279c37d899510d2205c38f8619153e2d8c168835c953f218c38e841d099a1f840428acd15b610a40c5818f0812102c1af8a6f10ca218428485950dea12e42f885e5071612bc23149e78e3a10742668a9f16c6279a54fc35d05a2279e4f387630e561fc24f3c72b0fe9112e18384cd083a1c74167835d02962d8c4ca844b0fc1243e4878b5a88d71c7420e830706360a445c0850907c60f841ed84cd023609e4138826704ee22bc413805513f212140ac80f7063e1b043588129044201fc2cc8acd0243063c45b411b8e3a1074183831b05222e0428483e1099a29bc0c5812106ba0b3c1688547023601fc566411b82420c1c28483e307c208f4537817b07ae2e6408d846b034d047e08f885b137b13344ca411f8e3a1074068811f1379272e1008006823f0c04148871506620bc417989f9170208045228117023a047c07d8509000e0f6c1eb846b0442018400e446b88d609024dec9fb10fd16364ca885a8a2319142ca446b801a1442068c92701a21efa113c7651656210a092c10905e5034626680d1172211aa068c12501a213342c68b9110922e4c38e841d16c6133411387fb1373021c590422785f6089c17d89b8844f24bc38b8205044e253411b86190c7218f40c58855153221424dcc26704ee01544bf8b94929b24bc1028717044e08f22c6c12501a213344378489160a1ffc4978167132a216c18082050e2e089c4a6823f0c3218e431e871f10f621dc35085dd0b192536180848903162b3403f812901f628e443b85d706c2107e20f8422844f0c045b54125824a089a481c5150a7d089e49387be824305a40908b98824b13344ca81250f85060e3ac86590d01049606887c50e3a107428684cd0306049454f827704ce09e4183826f00aa056407b82f5044e2764110822505e604a436486b700fe2b44214836114d21fb2092c26f0e3a10745b1827704ce14341838125174d060e068826f0f8a060c38e841d0a1a0c1c0938125173205a401f835d170604a416d850901f62c741f08a6f06cb066c00341838f8a03440c1826f8912121444241838e3a10742868307024e2d8c09289e7170600fc284812907ae03ec288801f07c2001c100823c824b243c4bf411b8252090407d8a3881a3249c266838f0f8a0344092811b030609bc41f87dd091a02144a6892f0c02109421486a3081a1c7c311836484df1334137894d091a1f7c1458902929b2c143dd4903891a23943ec426f899a09bc235c72b0fbd09be137846b120309dc133830700aa25fc07b82f5040a24ba395c085164109be183816d04de0b6c481835c8683014402783408e4b1c9411e426f899a107438e826f0eca1cac4ca87e110d221b404286fb159a10a438f818b06be186431188650bea1652395c48d169d09be276816d04de0c1c4bf892f040a1c5c17a82f1023e26cc0cd823684df0fe401785108237060c08d8af51059046e08d81838eca1eaa08dc11b04ee09bc26680d104ce26e43b289bd051611d44a6872b11ca015440284a90a6e14940c18805014e24024dcc26f099a2c143fd828b0eca2cac395490192021192137c46b0236099c13b826f060e1c7420e8b63174d09be266831112fe09ba08dc11b099a1d944dc89bd965621624dcc28b13f61caa4a6c8e5101924061c3880b0f6b19742d2411b823611ae3b287b482371c7420e8b6309da24042a8894d060e0d7416a80d10235119623286bd08d5046e49789b90e2e024408d49b9895224bc102871705ea0bc408f80f701f626cc11b800d1472006c4e583b3077602d41c385fa929b00b428849018e3a10741f589bd12fe1ed62668b708f2b265443447918de20e1c23543eb89522d8c1fc802d00d600fc01e834f129a03c4036809c824b249c3e280d1071e13344808547024a20b441f87dd010a23cc21284290d46103438f85790c3a0d963138794824b151c26681250d3a1b7c3ef80850849049638e841d0a1a2a7c5ce836502b22b1438e841d0a1a0d94090812502962a7c5ce838f153e13342a389950e3a1074286830717321f84434884510c62cbc04289b9159a0fac0c58ba10f690d9654f8b9d099a151c4ca871d083a1434183838f170e099c5c7822793b2015407b82f505e6088411382250d921adc4d98129003201fc2cc8acd084a10a4351840d0e3e15e41e888b706ca18743bcc7790f212e1e54f8b9d099a151c4ca871d083a1434183835d024e0b6c5cd8b870bea2e225cec71d083a1434183854702d209dc01f8ba5024e))) (q (q (ReplayFast.packedGroup 6 0x1f259cc97f00aa03dc17a4b2f852e0bda58fc6b10d86111a551c0f101ce126c05a4a638d6e1b2c22449f98fee063c40445b58b6a1aec2dc4105820a001a4f2c63907891ede10283c48f670c044fc47a9891e2a8a3c7c70d14c51e363c7878c8f0b1e3c3c2477f8f1e1dfa1dec7a907791e1e3d987868efb1ecc3be47a18f6e27923cec7b70f410ef63ce83bc940f0c045034b1985a62d9a4fcc29113f12aae23a8aaa94231bc45084aeb86362d1a56ec6eb1671298e2088aea944f129c5134a438c7e298a4f1c5c11435181e14889e285570a44303428f851e0aaa4b8c2cf12e127f62f68b18824f0cc4093454b8da6152a4cbc6d1132d2456125891491a32e2c46849e1849e2c7a4e9c11d148526ae1f486848cdf1974488446b90ce173442e406f937201bc3dd42ef8de20e1c2d842e7870e2b720ffc4d70e45049e37787150eb101be17387c5060e1074068812705de01bc1ae82cf08d61d9433786fb0f860a344858721053e01fc0428619031609bc099812d14de08e401f804303fd19be4368a050fe901be1838323064a2d6c01f812f026601bc04d810d0006005c1e1866e88d70bbc093846a924f0214596446b924e218c26b846a924f265448584d7010a1faa177c2e7024e1f14068841d06360bba484c6bb0d5e1662173c12705ce2e443ef8a0510891d4e0da825685cf049c3e2830701a21074173835d05b6249c5b4819b032a08a400380fb05e919be10a82368cab00840f542e7860e2dac4bf41278f8a0c1c068871d024e0b441ae8311064e0c6c191832516b600fc589812f0116024408683bf078613242638909000e275430c875305ce1db432a8a390aca08dc0c0866f0cda239c436886910ce1bec4c1c65d0e8919be37985b30b121b32173c7c5024e0c1c168835d16b600fc191831b01a204bc1928b13011604341e189090c320c9c38e876f0d2219143d78b3111ce26aa093c7c5024e1d943e087ab15e907fe59781ff00a908862ec85df116d049e3e28307024e0d7406882e713a6260c3e6822109ae12145c9878b13c22194337807f0116024406e80c715b62aac0038a390812218411c896303f627f2337c133025a011c02188e1165e01540ff8239147203f41e285630cde185a4c1c9830f992cbe07c80f5078a001c51c8acd840608e24c1c2e7130507fe0ff81fb078a03f400349e189ae2cba4e9c6190832239c431441989ae2d32110c04f007e2c4c097807f0116037406380f3021a131c262896317160884431886109ae2aaa173c7c5060e049c06882e708321c544e989e1026524f626b871e85cf049c068871d05ce1dba093c7c5060e0344188893d024e1f0a49ec28d0e02242c03f893d025926ae40b886510ba063c2ec83610b01260e26b8b7091c7242c3e142279216218a093c30712fe00fc5898127025e01fc04580910316238c30c8b95159a260c3b6803f024e26ac01f81270316089c15188550d5228e42ef857d10a126ae0c589aa9307062c4c14acd89ae12145664b95963a001a4bbc06512ed2e3e16e82c4971315940c44b878d5215f254fc0ad058d0bbe1488301129a249c5b4804704520f1407f82ee924f2a7c4f08926970b02142708b209707242c42d4b6b807e049c5b4c133025e005c07d809a9327264c16642218e020a341104b638afa2d3e35482a2937313844dc4ad189ae2da456d49e18602011c4f049278602249c099812f046e03fc07d860f01360f1400583d900d52a7e180823914de090410082050086001c1e289b301f61c641794a458c3208fa48cc4d7165509a613d826900a90b9e48c841884430b9c390829f03ee186411049d38602022c04880071366272e10082f088330c0420c89cb148a011c021822913a529161808b85025d272e180803f162608f4045809113952786021822b13a726cc17a82f101fe2db2493c301025e274c11b49198602192c31c83c501fe278417a44198602090401f84188f631c5c17844198602090411c8a6f008607f410082051366015400383c501ee022c04f841900f91ebe01689188f2f080c0c4478b89ae26523c1c6510c7a0f1232fc5150e8d153e1de865f0f2e1edc3d7450d89520fdc2ab4227860200fc589812700fe2e5a093c301025e0ba411b411b8f161ec43c140d1924e034408d8831024e153c3fc4127899a29142668227099a143454f835706aa107438e81270ede1bbc4ca882f052227645c082c505e2142412281810782083a093c35706aa0a0c0528991024d2a7e2668a45099a143420e871d16c60b441ae82fd024d291639587dc8a1b0c6c093c995105d046e08d850d024d24be23a848d0fd1240637a80af058d16361f083e3047914364fd871d083a14342668765137220422a7c0870f25049e08d84cd13721ffa08fc18b046d046e068811b023e26f409343eb81521192093c12712021f0a093c307099a049c4ca87c3121e24ba093c4cd132a0c6c18384ed099a2d6c01f81270fc212340428acd031609045228236824f0c6c5ad803f060e05b4276841d0e3a0b441f5885d0a9e1224093812914d603aa08fc0d1023624bc54f811b023e091c49780d1099a2b4413d803f10f6163414883010e2e081419882f710fe03ec51a86190c4608fc51c887695a303442668055065e1632562c6c70d86185a08fc11b125e034408f8a9f937a216c4a6c2910602) (ReplayFast.packedGroup 6 0x2043f34cff8df62bf2550c295154133f60cf8cfb832e001a4bdc8bb111e2a4444e42c392f60b0a67cc6e30a32167c3508742947704d451d45b98de217bc1c385b899ef1c641e24cf5849a09440c44c1f8e261bb460f4aa987ca2aa2679c82d031a2052678c6fd0c3e1c82677c62f03222e1a676c1910ba22e1a675c3ed0a7d33a63618448818302040a784930181339e0408b2c85970b5413e826b16b6015405282ca99cb02844ae4ce381521bd424d894099c3137466fc0811641327656a884489ab135464e4cdd832218bc66dc29f19b31a943904c478de6311a66bc4dd166933563118a1499a732fc2be4bd997b2110a668c625105d333e2428b0589b22c124d0c2d3134130fe1c38c3e999b02540034ccb85a602940774cc985a6237209bc0f1026e03b2505c3610912282a663c1b70de60b4c1624cc58912109a661c6d70dba1b7c36c8861108a21b424f81b705a602a42918cc185921b2c4b14cbf8d52243265ec29f0d5215fa65dc5e5197111ce04384729973158465bc6cf0b2132d628386470e7932ce12082370c720852656c169195932c6330856705dd32be33085670b6532b60ac8054965317945944c97992e1c82622c387188927be36989ee995730a42274ca98dfa18843904ca7905e18bc4324ca58542324c3914751870e1d42651c0930885328635e8446993f134464ec6ff0e45326e391872107a613443cc4c998a722c5264bc6a10af5325604082a6992701fc2668444970f2e1c14f4b778c462dda5a7c361169d32460c78580991f098457d41cb831e072a646c18b054d322e0c58c8980fe0a9a30ec61d0dfa1c82643c00b002e07c263fc3ed18fd32161f685c913d9320e3078214990328e44174c7f8b920e5263ec0a9153611943658755058d31ee23382c904a2051c19e466f8b7e1b843374c798b7e19ba63bc2930de606f41664c7587da150a489c913130531ce0c681d098e311942348b090d96051c4804c5f98be1642637c40f088131b6353859e98d7159c3664c69812a111c00780ec98cf13bc2224c6586e228a2631c6ab08a11cc6040873097cb063c5f24c6188a21a8c4e34c5f80360dfa62ec3ed0bc21a125e6c25d17992d3e0428b4e98b718ec6094c598ac216da62bc6cb088926962f989a498ab129c2234c5385f20bc417e810898a303bc07681630139313e1258c4e93970a5c4e546e5853203ec17942af8dca0aba627c181041d28ce1408a32936f0a444db4b4f831e2d3c0c7857e989b0fdc1dd4c4b894a1b2c35b84f901261112624cb1f07b62eca623c2d116b60b1416381bf1461311637a80a91281310e106818898831b4c1b78c3d0b2d30fe291892a987b1acc363844698771b8c28c8742987318a43904c3790720c1c4034c35815a105c4ce4adb890e2b6a619c643186318d41e2472b89ae1caa617c6b50b2130b62708b2a985722141c3889e98531a9c2d147ad84f201ba319c6f30ad206f42d943bd8c660ef43d64c27892a22023cdc35d12022b1a272c79b09c9277e19389de984b137c313871e98470ab43e04c218ac2179c2c94c1f882a1b3260eca611081306e2b285989833011c1f34c07980e1f2260bc08105413056486889484df09bc14f4bc7978e304e32683c4978f2f1c45b4c018c923002608c6dd1419303e41f86411075303612e82611061301e60387c29817063c5b14c09831e0a9a603ca050f713016485807f025a03cc601c28d05c52ff613083448f472ff43d148b38ebe1dac459494f929e21fa1e4c3cb079210a2600c64f116d2ffe130834897fb10941e784268f471dec3d184e697f709640e54517899e21fc3ad887a899f1d7c3b488c4896f193c367873c881b10342678517096d27ae4f5859897f30d7c00e4bf7862a1d1a5fac31517b52fce32e86e10e852fc61f485428c37186c2ae857c97df0b241a782cc97db1a1429d87488a270dac2894beb86d6179c2c84be98e1618ec39e4571831a15c25f3c18d054d2f962ad85c50af92f8e3838315138d2f86305867497bf09440e04bdd8e0e271a5edc70713052f661af857e97af0c2c0994bd586c215fa5e9c5610d0e18642c88bd186be0e424e3c6e3138d260e3708982979f156c2d14a8b86c22a2a5e6c5e103a12f2e26c8540979320fc5e3c64707892f16329863f07892f0e3128a988ea3119423487510d8e16c25e0c467082a0f125dfc6c708c52ef612d83448923124452c47a78f4e14725ddc5970b260f741bf4bb98dd619ac2d84bb7827a01d405a49338dae24cc5bf4bb5860200fc11b4bb38d621b0c22241dd81d20774075491f8602247a5d8c66b0ace185a4e0c6b313812ebe3aa8556975b00ac02a4ba986360bec1688bab06ba099c56380a517512eae13882d506b92ea614882c3058e1ae437982f1040207025d3c2010f620f12225c29908960f125d2c3f900d52e8638c84ca973f1fd424a888e973b0bec1748351047924b65ce892d0fc92e7623f84950fd12e6e5cc87eb092a22125ccc493091e1f925cbc46508ce1bc41c54b958da6158c366499f85220cc44cf4b93805a0fec03548cf8da6233a575c0ff0e322baa5c5cb710b1a08f41ef844896e30f841ee844896d703dc19782f496d30a441988b678e2a0bc2010c02100d52d3617d826704ee2ce24c7c6bf131d2d1e36985988203208c3118826813f0a64209809f0202)) (q (ReplayFast.packedGroup 6 0x10bc21e86cd02fe08fc30c8ddf1b9937163688dc49b8f0cfc1808b1d04e625dc1238dc713b5377e09083111b9e0d1440c4dcf8622063c6e741218242209a6e7cbfd10ed37361888ddf066237344118827090e20926e6cdcd1b9e37966eb887a9b9f373c266813300fe2ff447988549bc723cc4294dcd9b9a20a26efcddb1bbe37866f088b713c622f26f0cde117fa21e26f0cd271bc5377e46188b9090e22fa5dac71f0d421bec2be88ba96ef0c0400189cf04020cfc6e88977176a08dc6d6818b15932b240a583111bbe0cc45bb8ddd95aa20525bbcb7717ff2b5442a4b779bba37845ff8b769bbf052c1888ddb1bc2377c4628de397fa21fa6f0c87d17fe230a6efcddb0fa6349c6eecbff10f1376e4118829104e34644124dd989f2155a6ebcb7710f137564628dd510f52dde5bb88769b9b21f446182611b99375615788549ba7209c4158d27104937460cc8783047d373e1a28727105209844614dcd905222e452488be9b970a5c100830105e20bdc09f833f0006273c1348dac94e306643288a709b9319f42ed85d31045276e1008003139e0c040978b2f0a060f1219fc2010006273c1808297008e00fc1e2897f13b615ac5978717027e1ecc19f8cf504aa08cc30b4bb58402000c4e78301052e065458e8bb5008e0f142b58b2f19ea371e09f80549b8b000c4e783010e1e14146e1cbc50e79370642882af10ed36f61238dbc8b7f16fc6e088b50b9622da6e0c5c50baa22f22dfc823104e16fc4124dbf84020c0414b8cf5046e36f65a6833e823b110408e84468bc32cbc1e245db8bb617542f088868bb722dc2ed888a9b77188c2c041bb82f206040dd8bb5167136e61b88097088d36de34c87209b6b04b409880590095273e18080ff0e3226cc4e74b6786422d9a6d9c31d05e936c61ea84429b5f0dec5314dad93ca08f26d5c619142936a626b8b209b4f06441534da58a32113a601c7071805368e021824084170c7410582f08f2701fc3c94b2f8e2e2cba6d0c6350b25367e0fe82369b3b1c6407f82f28f63183c3d84d9b82d200ec0994d99827e04326cbc63707892c9629184171649365645d831710a1364e31684db0e4d36460a182c50312093419e4d8f85a20b1a58dc2970ad2065458d4d8d989233da4f2c64b13c9362e10286390cc2185a5d0c0ff174130be3638c2e9b131b4c61e85909acf27bc1b784a71879356e16a802b01cd2e9e3598ba6943f1bd450f4945881e2512621c56b188531863718c6098db1b9c6364d33833e34ca4b0c2cf12c12e9e3638d5a95cf0b3c5734b778b962dda3a8c6eb0ea12ce617e8b3894bf0a5c5d34a3f947e297a50fc4a1143d34de3698d369ac70b3c6b149eb8d9e27aa566c63d159919561398654945b1b4c5164d558d7e359a696c5f51a59251636889449a831bbc6a04a9b8dea2a6a552c5611549269636789a498870a5c621440d8e0a10325f5c56117d5144e3218512982311d46084bc9978a2f22550c6f5154132ee37a8d54996317ac6584be98c8232ea4a7c6cf17d122ce459894e981f30046074bb18e222ec25dcc5671771027e046809e99ef1c5c67b4acd83322b325d2c03f174931362548c4c9b0f06040e04d85899a108a6c1c1fd05e1170e2ad85c317a9360635786bb177535fe09b80b49afb017c01b4d7b840a0bda019c063006535e61b784469aef0fb41c84d7587aa100a629c55b0b8615f209ec2f9027a314a6b9c147098214c26b8c5c918db31b42294d6f8d761abc2c94d338bea0dcc6998d290b2935b60db86f318b1345613e8d149ad7193c1204d6586360a44162465583361952690c6f500e925862f786f3036e0e1c4b085b704fa09ac6b243a588da0e942334961836e17bc6908960947f17d451f4d218d921aec0db85ef1a4128b61b785f5145931662f48c589ad30c445ee4d678d960aec2364d658d9235826b1c971036609ac6b1800d03d9358e028803512e135865ad890100a9357e681803503e1357614881b3065a0b126adc441088a006403680069ab301d41634d578b9233e632e8cf89aab105c056846c9aa70c0407d81309aa3170c5e74c9b99e2326a630c51918c1353e351844e82870b240a182c49a9b00641bf4d4b801e07aa6a4c6250322121a6a3c805060e20da69bc45d06f634dc2b18d458a0613c41e24d43888e11141ed83809a8306cc19b82c49a7f1b9c69ec6a10b4534ee0f6800d03e534e60cd81f494ef0a4c53b4d3788ba025c69ac6c7089130a661484529a6700a41b983b49a2318a450a407580ea3442690c2c503e600bc5ad4ae785220c6c17e82c7058a06cc0d78d2104e209f402a8b39027a2b9c1074d318c461a0a697c65d187534b60148d2b833e07d2694c3d90809349e37d89829a4b21cc12f8836907b21e412f883c9a4721dc12f883a9a430bf4656835c8f1b1e343cf4d1f870e0eda68ec35d04ae32b268dc31917b5346631184878ab616fc2be447d8df630ec33f871e88ef0a545ad8d1900a911c62388477112611f44484477890e11dc44f44718fce1fac23887e89a3302ac1634d17806207d268ac02f03e9344e04880450255344609e80b2928b125c4a24d0f852606f41644d0d806e03ba685c0eb001603ba684c5ab0715341e00181c098570a4c0034b4f98561fac44988211156176c5a74d05800200140d34d0383da01840f84d01810e) (q (ReplayFast.packedGroup 6 0x2ce14b8201037a1bcc1808b690176271400189cf067e374411e8dad016606ec1c485ff0c66284c1d6825518ee0b1405482dc837702cc100833f0602000c4e78569037a27146d68dd10de617fc2db40b38602000c4e78201052e15a40de89c5067e36b411e86f316d202ec0e5871d00d2374436a80b3070e16ec50983ad0d86095450f8b8e816706ec1d08297040215a4379830116d601a419f8003139e001420d86cd01660cb417580550262058c04d40b38de606f40028c77058a033405943a18402000c4e783010b1a045c2f041bb84020cfc180823d0de606f42b481cb0e3a01a400189cf074216340dd83c50e2e182c3d986330b7611c41d48ba488e30c0400189cf04020cfc6e889c51b5a0e842c683c5047a182c2ff863287430c0400189cf04020a5c2b481bd138a0cfc6d6823d0de62dac5b480691ba20014097813301360c7c19682eb00aa284c31985bb08e20b2405480c507420e22238c0d90bfe0e861d0806a863f1bcc0de8c77018e0b1205dc069067e080400189cf060200145a680bb063e0c6c5d48a5f01361634099431f88e2080419f830100d2072c5a682370176062c1a1831e88e30a5c100833f0602000c4e78dd1039627145a68dad08e202ec180807f02661334392447186022d9c35086fb118a22ec41585d50bb50c7e03789868377163428440bb8602000c4e78201169a271419f8dad1ba201a411e861903760a5c18f8b670396052c0b68165195a14c418e825713960bd432c86c30d721be405d8075059a11c205dc44d08fa224c3f58b4f010a118c23780ba88fb08f430c893d0f9111c62388ba315a211f449e889495a324f440e447d95a21fc43fa87e90fce175426b847d1a612b46568889d18762242568c08515a12e8e45588211126213c3f5808515a529165fe831113961be439049db84020cfc180823d0006273c1e28a5f176236f242cc5d50c46299221ec3e1025d0eb638b87150ced0926124867686932fb41a441cb8006273c0e583ad178a279446143ad83960c0400189cf04020cfc6e8823f047a06541d68829118609a407b8b6b05ea29144bb807f02510eb63878dcb0fa5072e1808003139e080419f83ad039608f21d6c43d0bbe09641d6855d8316074221ec3ad032a1ef21d6c3010006273c100833f047e072e5e287d480d30c0400189cf04020cfc6e88dc500d2271421e89db039622e42ec8cbf0bb5072e1808003139e080419f8dd100d2271421e829713b636b41d68569039606240c5823d0c320884188859d10b222dc58d873f0df61b645da8b150e8a176c64884b30aba0f3c2a74b1b862223145b4898510a921661808201067e276c11e8619142a01a44e2833f087a0a5c18082010006273c6e883ad0ad2072c0c4818b13b636b411e861904420c4442c8bfd0f8921665b3831b12fe21640b48bb5163623ca5bbcad30e3e2c6e03f84cd0265276e14b820100d215a40e58189075a0cfc1808003139e374412c8b4d045a25dc4ed813f04d22c6c1888b77026613342818ba317620f125d1c34510fe21dc43d8b8b8c4628d25bbc5691916062258dc3ad04022d3412c83111b8a0d1443e41cb875a0c4403489c5067e10f41808003139e08046e88179037a08dc12c81cb130a21420e5c5d903950eb603489c5067e10f46e283010006273c1008dd11396297c35886c30df20eb40bc81bd047e18645b8807f0e42291645c8ad310ad0eb614b83010006273c100833f1ba201a42b481890316297c28189cb0d861ac44e283ad19122e2a1d6c30105ea03dc13483ad1443322409943ad8d721b0c3588a21022616cc5d98449075a17fa19fc003139e0c04023833f14bd27160d88b1a887b0c0400189cf040237446e282971052271421e80f705ea25dc4ed49c59b8a20a41808201047a08dc30c818b138a285441549c596d2377221ec30104b22d34134881902022854415871505e20476188834480d337141008003139e0c0403489cb14be0bd436086b10e2a011c53880f7023a10bc411882b138a10f441449c58602000c4e7806914be011c10082f501ee10bc08e89cb0d621b045388dc5046e36b43a7c18b1bb510f61348cd5104d10be58e82731389047614b830100d2272c35886c10006273c52f8a711b8a011c10082f501ee10bc03f8093038e044c08e843d05ba1c5437c86b90e9e22ec6e082c502f2276652287208e9f0c0403489cb0d621b0400189cf14be29c46e2820105ea03dc217807f1811176e11e82370c32062c2be443d93961ae41008297117210f445f411d84020c0417a80f7158e04745d1443d831e071c16e88f310ae0b145f28179148910be02385030d861ac4180813316e211245c5814b047e0d7c1b48259169a09a40c585db085e22e44ab88be885f10bc4ab8dbb117910be1a58876823b080418082f501ee000c4e78a5f008e272c35c86c30d620a5c563823d046e36b44ec83dd02f20474166849700e901a66e282010006273c180833f1ba22ddc4ed82eb027e01a43a78dcb0d761dc43b7831b09f236fc099818b085d01a619f8dc516ee371c1808003139e08046e8829700d208f411b8dad0c32062c6e6831b16ce1dbc27c8133085f01fc6f188f310ae215468c885080d3371c1808003139e080419f8dd11b8a0a5c12c8977048e2d344ed82eb027e372c02a80690eee1dc427c8baf0266) (ReplayFast.packedGroup 6 0x1a6d6c6c7086216626d1c7951135365630c85929abf1b040ce85930c3236da698c69915f9348627c8d1f881e2c7249dc9d5127534762b0864513dd236634e84d711b100a6014836d1a3d322e38a8297161512fe0948133097e04325f6c18f17cb188c2be4bb5941e119a5d7c651175d008e011836d07e20eea5d8c37708852ebe0d083790b292e965c083c497470d7c2214a4f99fa293a549c0851525002e0cd81ef001e002c2214b8f8bd22daa5c6c441003211125bbc96d06a202bc1614b6b8ac233f451f8d5e93632bdc2bd407180e226c25b3c90b102d130e26186cc96731a7c59c8444969f159c38b8d8a967301fc1514b2f86b20d4c1634b1d8932233a58dc18f0d3e2a12568c5d50af92b261b9800694f30f0c2778a0c94bf1114524c01913a9291660788410c8a230a510c6991481286e1b78442942714143e44a0d9136351440749db882e11c24ecc315068d273e14882c8930f0c0c39e495b8dea0a4453c49438e022902479c27100dd16061af858089c7189c271872691d30c444e548598252002401b4771858a3484161474f85a205941ae472b8a322832392c043012204ca2f0c6a317e5121e0a78ae288fb1bd44ad447181f61b9415a807c887b066c6d1442f831e292a1d6c33b0eb10b760c781cc84431bd449541c38286357402a41bb89ae1c9a08fc1010175047611088268177072c1808201023a2da419f80bb16d6070c1e08673023e0b740dd831113961be400189cf1ba210bc21e8461075910f61008301067e072c08e8b6b0176070c0dd831113961be4180818b13b10eb612c871d1bb637941a5814b14410e8644a80850fd90b761808201067e02ec08e8b6b038606ec18889cb0df21ae41e08b690ce6047c21781cb0e3a01a400189cf1ba20a5c11b858d031605e46ed82c5059a095c02a82dd02662c4c46f8201047a18641d08871127a21d21d0c3a1040208f430c8a44874322643f8872b115d0b760018005018e026a0e1c2690c9608f20ddc301067e080408e8b6b085e2da405d83c10396000c4e78dd10ce6047c18081c30376186411e8259068a21e443f8d2710f5070e180818b024208dc0e18bfd090d06ee38e8de11bb5047e18d811e823b02ec1e081cb0602000c4e78201067e374414b811d169a2d9c11e82370b1a192c0c58673023e25fc0b4813300fe23cc42a847d10a1047e1008301067e2d3411b8179017608f41ec858d00d2000c0028d1d04ae2ce4656806b0266036404d411d8176072c1808003139e080419f8dd1023e0b740dd8977023a0654217823f01ee10f208ec2dd06020cfc00189cf040237440e580bb023e206418081bb04b204720ddc201163a08f411b864b02fe06ec41342dd823e02ec0e5871d0602000c4e78201067e37444e582f50e2a03dc2178819102a20ac18b81c3047a08dc325874e838709a46e9411f84020c0408f82dd0386272c17a871501ee09a46ea42dd8176072c1808003139e080419f8dd1047a08dc325818b0741070e08f81c701760c0400189cf04020cfc6e88259038608fc32588b7117a048452441c384b20c441808003139e080419f8dd103160d1443b8a4910f1047e1808003139e080419f8dd1052e047c243818f1b8222ec38a82f106222ff208fc1cb06020cfc00189cf0402374433e83a08177072c1808003139e080419f8dd1078a297c597831101ee02ec11f823d031609645a68269023e070c16e8bfd1bad0b7645e8a49116d070e05d82010602000c4e783c5165e03dc05989da823f08041808003139e0f1459780f7067e02ec11e8269085e15ac52f81cb1ba20b7441340bb86020cfc1008003139e0f1459780f7085e072c6e8811f075a11c44118819169a02ec11b81c3104911c6180833f0402000c4e783c5165e03dc2178639023e0eb42f08dd1090e11c22f0c3010006273c100833f1ba216fc2ea80bb10ed121e180818b046e2d340c7887688e30eb408f83010006273c0e58201067e374423881011bad11c61d68003139e1864180833f0402297c18881cb1ba22d3405d831b08e225fa23ecd1910a511c62388851171a22d2238c169090e176c42986a116ed0eb608f8003139e0f1431c861906020cfc1008b2f01ee10bc6e888b710f62d3405d82370b7e22f40c58a1a823f000c4e783c50c721864180833f04022cbc07b842f14be0d0c08f8827075a0c0400189cf04020cfc6e8831103962c6c080873f1bc10eb600189cf078a18e4180833f04022cbc07b842f023e3744090411f8006273c1e2863906020cfc1008b2f01ee10bc52f856b1ba2072c08f82dd820206ee41188250376070e0c58d1883770c441008297031233d40e18b691ba5047e08083430006273c1e286390c320c0419f8201165e03dc2178a5f03961c746e881bb159225dc08f41bb8602373c6e64101816602ec1808003139e080419f8dd102020b740c5818f10ee06ec1888d950e2a272a16ec3010402000c4e7833f1ba2072c059810105ba0e8656a885510a2188c42c872085bb0cfc1008003139e0c046e58dad0e2e09a41e280f70c960bd411f89770316322409441018176271405983010006273c100833f1ba2072c40c88150202372c6d6871504b2250c415410185162714100829702022854415871505e20c4448e81bb91d208da059c30104022dac059826916d202ec0e5871d0ee1))))) (q (q (q (ReplayFast.packedGroup 6 0x2da445b85d711152da62ee85d1110d2c0620e88f7141926c636e86db1baa00cc05b869b0d3e1b5c5bf889f1146229c45281b702a61c243688b690712220c62c85dd0f522284150834b099a01fc0408d2516022014186835f13612da636881530dba1b6c45180330d3617bc596807f010220142828b691142174455e8837061a1cf430c86530c7e15ec1e2835f132d2da62b0836f13de265c62d4b1b9bd6165a4f0c30505e5093e6e582cc844f1b6436e88a9081e1b5c33685610da61eac01981b70bd211744ea86cd0626231c2d98611015a357c0038cfd0312165c1278deb0e320842019c6d91746089c41587650db2089c4158ba31636278440e8033104628843b1882693c3089c41089e1163500ce1138ba30db220ac36d88250dba207c36f88150ec6209c2b08821163633843fb80b70dae1b4c20780331b72205c58d82271036208424980b70d3e0fb42ee82a100fe265459cc4cd17a22c0258dc2270db220ac5d1875f1051297e55f87c2844f2e8c113876514bd2ae636e87ca94bf297c11386d90d3e22ec0c78b1b167213e455c881096371b6452f88bb1636227259cc6d90dba22a424b85d9031e1a7c151869b00fe2f6256dc4971bd631ba493c9271121297e5d182270eca089c36c8a5f15b61b6467388110db21b7445484970d621b0c4a38aeb80fe2cb252fc22714be1b6434f8dd7150b1b6436e88a90cda15843d586d70da6103c24b86cd052a0a4c003837b1bc62e3252fc22717461d945d1822714be1b6434f88c711761b740c788a915d62a1444e4aeb89ee1b4420784971671297e3b286dd0db21b5c3d5866d1152231c2b083130d9e297c56dc9271139297e27b840f092e1b3452f8c6e844f249c11349e1810a1a7456d4863831a2f32113c0b71baa089c38a8c071baa089c38a87090db61a7c4f08b6915d62fb460a8ce110c530564fc829e97db3754113870913c21c544358abf101d2da66fe88be95d7375411389e10e2a1c245758b69100e218e55f886295d722c4060880e93c327846ea82270d3e30546fc86c30d622e8c5f68dcf15d61d8c45b4c178bc617644434bed9bd21b742ef8bed1bea228260ac9e11baa089c3848df693c3375411387130e221c5438486db1bd6278445f89f310cd27866ea82270e221c4c6f587150e121b0c35886c113c22da44f9886296d3378438887131bd61c545d18aeb13e61d8c43449f38d861ac4485899500fe27ca575c49314b21f1a4f0cdeb021e21ac1e28a0d0892025c047800714e23072113cdd50d3e089c44989e1182e200a4f0c69f182a2e8c36d88970dbe212c3b1889909261b7444880b713c2296444049e18ac20c9c2f38a53070e0bbc0de8bb9180e0bf43728aeb16d2001c1e28baf13c1380e1c385e70ac2105420b8007078a0dcc5f583d90b2e00341da4dfd915a33844054903948222aa113c2271baa240c6f4cba30d3e1d8c090829e937b1b743b188a49207240c11385df17da1f3a113c9031baa1b7c36e86db17461b5c3698de9137a22b444f884f100e158420780811b72089a4dec6df0db6338440587fb0ac21d8c4068de1137937a636989031baa1b7c36e86db016e1b5c6f488ad113e213c2b0840f00661b346dc82950526380c4314de99206375436d8ba31bd237f4705c763117937f636986df0dba1b6c5d180b70d321b5c2b08de11bfe103c3b186cd10aa0a54149800706f6025c6fe87229bd3240c24986d30dba1b6c6f488a3081e29646fa88889bd3240c249810f1baa1b7c2b08de1137a296442449bd89261b4c36f86dd0dae382c2078a590d9a36e46f489bd10b9382e52c8882920737544818e0b1bed383634f829e920737545d1869f1206382c60b880e9c171d7c5d14e0986de15842f38be913de229462d840f09de2c72703c9970789240e36986df0dba1b6c05b86d7021e1d7c4588857117e229c19385610066103c366888d0ec60a5414988c3000e0fb41bd809708921334506866b0eb2124c4814e03800e26541bd80971bfb13345804bed8d362fb26e8cb8d000d30fe2b286cc97472e8c61f8927103930fe6f38dd5174630fc3b08826987f2e8c6f38dd50dba207c24b875d1052103c34c8a411c0a208a5d1c6dd0db6379c6ea86d7174611bc24684951bfa21e44398871187e21ba5d1cde71baa37f45d149c38522270a5d1cdd10dba21cc29186db10f21b5c24b892b070e21bc2f18a6900fe02043ff84f917460e4a6fec9271bce37546fd8dfd0ec2380a702c6d31b7d380e36e869f114a226420784971b7e0a7c36981209bfb37ec6f38dfd1ba938066e288369bff0e244518b29114937f63ae8761118537ee13085df039d37e648688aa9bef1a7c48688b89beb12646df4df386e2110a6f3c7cd1bde1f126dcc7151bcd00ce20786d306de179c24c8387076e0ec46dc80329be3054c05f4def82a6124c05f4ded889237ae1ba83c49bd31b4c424880105260a54003837b012e11226f3c2910d99379658e8de38f26111a6f0c6990bce158447589ee9bbf0c3425b4af7861a2bda6eec73d096e186459d88329bb7178c2ef888a9baf1e5444e4dd58db21f5a6e9c69f1b45374649388709b9f1a7c4864dcd924e22026e3c4cd025523066e388c09b970c441a34d95831636526e3c6e7115137160c68aa69b83199c2d94dbf8d321a7c6524b5996b215c44094dbd86f6) (ReplayFast.packedGroup 6 0x169a4d6ca3311b925be0db88c100aa1b244a3c671120925162828ca284f709ec3d7c1630f5d240e048800691b306f42db48c196962c6245ec1af135922ce0cf803b003922b6028817691572e546f5448389062362429c01f01e11eae01687aa907300b402a47ab82c603c22d3c26118b9116601282d3036e0b0c16488b1190e25dc07342d98bd228fa15ac0251a1603b44bb801703d501de301854e8067230437086e31145002e22c800b0eca002c22c80330db201da113c2cf036e2a844b085e9171e33f46b18d030d6e358203bc7ab059e19b40db86dd11522a841a185370d321db44598b77118a231c5278a411175002e00584590cda1d8400584590cda1b6c3ae88bf00ee22d451088bc80ef002c36d86df10a6116433689030a4600cc05b869f0dae01dc3ca889680ef125c20786d31256119c1c580ad06de34842fa8b1d088e13d42748099078a158c22e400b8d3e002c03b86df0f2a212a03bc00b0f5602dc16c845900661a6436b86df16fe148c3ae84971266215c4958387044e01dc2f485610da62dac0028028844f1b7c5bf85230dae125c49589330d3206c42d585ad005201de4288a410ec22152014c40f0da61174003807700da1b3460f8c490e220f12005c5a7044e002c01981b708b21a7c36b88ad0a46127415a86671b4600a434f88390f2a226241cc0330bd20e8434f8dcd0bba0a7c6db818b0c322b042ca42b58dae00cc22c869f12721d846e98029856a00a21d0c48d184d0ad634c869f054229040428898805302dc1d082a080171b7411385a708b200cc34c88390d6a1b4c005887310fa21dc291849712c622ac520866710f5002e41c86d30d6a1ac435982270b4e00cc0db84590d3e1b5c4a28523092e00a44b1892b015a02bc4a3866716d225bc0058a210569002e333845900661a7c1508081101236dc0058b3d107525be22c80330d3e22e41508081101e0a7c00581911081251e36b8033044e06dc2d388390d661b4c4a284590a461ac434f85b30ec21d642de8311128e25bc45b82b599de0a8441f8081056a20324b7c5a7044e20e43588033036e1acc369894508b21d8436b85230eb20c444a38699148220e43588459044e00cc0db85a70d661b4c4a285230dae1d64188869f054202044048345056a348a4a3c6d70066116434f88c30542020440788c9056a21024a2c6dd00661a6436b88a711422414333892794822292482c5bb143216ca41cc2270b4e20e2455c6dd10e606dc34c86d71272241443b85ed115520e601981b708b220e424b840f1b7e249a457c40f115e201a493c4590d3e0a84207849700fe02044a3880e920b125c2d986330ace241c5d348398dba20e445348f5948222942f686670b6920e636e8839114228843b088a4915f1c4c48242278b4e1b6434f88c71bae1b6436e88a9006606dc22c80b70dae125c20788af111e2e7c47a85e90ac22a1436982270b6618445cb851f120b241456d48f58d3e22ec2eb829f11ea36da457c4970bde0e1c50885b712de159c2b483c509ea2e9a2d3c4590eba169a24ec49d0bde0e1c5df85b6915b1b7449347578cd6159c2dd45a78db21a7c6eb86d90dba22a422c8aeb12890ad629184971256103c01481b7172e02b4057800b0eb20cdc5a582b511be09cc32a8dd9000e018c4e8400b89f219c42d3805511be09cc6ec800b00c6001c0ca81ee88b31a7c3ca87c91baa1a6422c88af0db61d5c45a875f117e29047054757915e1b6c22c8dd51c1622bc36d8dd508b222b4249875f117e240c3ab88890da602dc34c869f16be0fb4150807f16721c8a4d8c63b0b31240e36d86dd114522be36f88af08b2375448189b10f812bde34c869f053e365439049b180661a6434f86d7036e0c9c16782c3058a02bc4b682a1053e1c8c03f818b099a07ac531800f13a9240e6ea84590ebe1f52458c1b71a762752457c4591baa00cc34c86d70dba2dfc0db8327059e0b1435b86c50d96201c4de88a10ebe2904453445988b21f12455ca4110f522166f589f288b31b6c22c87d08eaf1b4c207849906de379222cc6df0f8237543ab8667006617b44588459016e1a6434f86d7036e00a42d985b517361acc3648561115e221445585d7053e1c8447ac579072522be20786d702a636fc22d824e8eaf1b7c3e084591162375401980b70d321b5c0148b9b0eae1b4c6f88903115d1d5e05b86d7006637544588029173606dc20784590d3237c44578a41115617a42b08c59100e16cc36287571b7e116c1664029836e103c24c8c35070e17bc23185b71772149c2b4800700520f12458c4590dba375401986990dae2dfc44f81b719c2201441c88a11482229459685ed0cce01fc65785b50b660e2435986c71a8a0e6e222839b089120e636b8de10712316222cc4590f89201e2f4856108ba2e8a22cc6db1baa201c22c875b117d11666ea86df08b21d6c42b44598066375441c840f0bda199c36b81b7195e16cc2da86b30d821d6c4588153165a01fc0408b01068e111418884590eb120e636e875b114d201e36d89b1100e37bc4564807881e1b7c6ea8033016e1a6c34f86d71bde213c45888af036e1c2436888f5110a1774150807f0102201c14f850516060d7c5ec88ab032215ec57b883897b317a42b08d371747275436648f5881e12641c385ef133a118c2db8bb90a4e15a447a8ba696d3)) (q (ReplayFast.packedGroup 6 0x2124247869f0eb606c442a885111960fb4293884b06c20e42293c49b081e1b444e687fb02a20a8464987a885cf12841c380310bde0b9c5dc83b907aa0f1429386f683631d6c42a85610bd21b3c3a8882d04be06c4424848f0bba0fb45e940239baa1d7c58e8dd50dae2ae405480230672060c16981b715420b2436486b70d960a4c50f82d90e9a1ddc3ab887110ea001c4378877090a00941b089ad1aee21ea3abc1b705a6375419b833106720c443ab8007004a26b43e947778b7a37045b4475791921d5c47e834503160964003802503d51d5e41780550caa001a3a6c0a9093631a400342d98d6e1b240db82d913a9060e13787bc80472c7455c80a904de375456d875b1032209c4108023104617440c1881b091e0fb41c8835f06c2207424d8b0a830702a463b8adb04de375436b89a70942287c6718c350f221b2c40e80070a2a14ac1668485004e06fc02a8b9b127e1fda011c26f1baa1d6c0548adb104e1c2434f86d70ac21b3c3a6881d090a008c40d85dd07da0a8414f839103160d7c21085990a7e186428a818280471284011469d806217bc54689a08d371b74137881f036e0b4c6ea869b0dae2b6c1628a770142029436486b7000e25bc16c8655114220dc2e8862511e109be34e8dd50eca1ddc36f869f04de1d5c427885713a2212c52c8b7f0936241a3abc26f0eee1a746ea86990dae0c9c16887570152363c63b89730d921adc365829514a61d8c50f8ddb11ca226c44c889f14822252472c6990d3e0a84043891b039e09641ae8c3703fe2104183880e913f1a6434f889b000e22641508c3900fe20d407381a10e42003c56747579baa1a74193826f05a21ddc1a186dd0dae229c3ab86c50e2a1c443898d8f188e0b141e280a114d605bc0de800711ca22441bb889e91cb1b7434f80d111ca344c402489f8dba375438a89f310c11d5e36e8777114e227c34c875703fe22423abc6dd0eee229c34c869f0d3a37544de8a411142158444f832704de1b5c6f08389054201fc61c8837053e1c8c0c584cd09ba1d5c4028d47127605943a7812d01f22b1a529c0a90936296a3a6c49b0e9909be3bb81c700161a7c3f98b5f04de221600587eb0d32294c0058dd50e2a1f84389871111092d7e0058dd50d3a1ddc3f987eb0d321d8c3f88a410fda2914529c1ff0fcd29162b0800b0dbe1f7c36e87e90d321a7c36b840f0da61b3414a82930542001c03f837b08c211224c9c0190b2d1dde6ea875f0d3b002c3bb8ab90d3a127c3dc469d8d3a1f124b1c9d110951a763e687770d3a2c7455c849b14a61f2234ecb950d9e15842b78dd50e121c7455c877708de1a7434f8963093612845af82a1053e246c0c58993148a1664552835f113220fc2118087099a377c40649938d3e0a7c0c587cd0d9e1f1c1f68b7717a216624b1c6cf0ac23754384877700161a7c3f5829f1236062c3ee864f1842166455284af086a1fc425b8261061a2ab43ec47779baa1b7c36e869f0dae2c743bb8ba310e6211c2918b250152258c23286cb0d86103c20a8b9f132621c4492833906622d2c086875d10fa034447282a10aae1ffc03f805d02552e8e36f8b1d0eee2e8c3e04907881e3812083cc8b0d9a1d64625866b020e0f1448384ca97471b5c6ea8ab90a4602a44b184650d961b0c3b0899306222ff43e94b9f8ce20cdc3ac493b9bd60f143288b468eaf1b4c2b087570c7a06f45a3837b1276001a585c709081e1b442238095011a001c4ea8b0a9737024444947778eee2e5634f8b6b853e063c3e74a59921a21423bbc6990eee2dac43a8a5903fe21f252cc77715722dac43a8dd5163a1b7c423802310de1b6428b848514b12dde30c864f181a1a1a5b5c7770f9a2dac529c9d10fa9008e0548387143e30d42f38a530f222ee420a81bf037a14ac003805500460f125b5c7cd0d9e3754384871d0ac215bc34e869f090a37ec1508087053e246c0c58a45154a1664406883f06be0c346c284b696bf1d6c6ed4b398122007c449c16301d11dde58e8dd50dbe1b7436b877710e6211c3a688708eef2c746ea86df0d321a7c36b87771672212c44980a916ee226c5af86b5143e119c440852b0bc6123c5b588990cce179414f891b0e42062c41a86190a2209a41af891f0d2d2d7e36f884b0ac237545af888116d62bdc2f2889896ef224c3678b5f11022dac3ad889896d7123c52c4b5f870e287c2f38a53177206f47014b39963a1b7c36b8dd50e9a1b4c2078b391b7e215a59cc6df0dae37543a6884f139a1fec596875b10a92cb61308aac8e9b103c51486d30ac202a423389d50e9a1b32514c6d314511dde6ea86dd0db622443bb8dff1c1237844534777963a19f43bb85df04c21b7444f86d31baa1c245968aad1c1a20140c68505106e0c346ee4b2d8dba0dbc4a28aad10092c7600587b892e70b444d481bf12e509ee13d87b296071224150872308420e4a575c2d3036e11644ea82c895b70b4c0db82c294530dec5144ac9836e0b2a542c1b7059607ca527c37b03422d1a4d4c16f02ba015248fc3e9072d100605489b6875b00b40784273812609cc20085031b6109ce027802b02c609cc22f81dc84e709cc0f7891f0b5e0eb23a8c6cf033a26a20d8c5e909420e1c0188a530ea20edc0d880a3159128fe24d89cc943303ac07880a7175928460b1805493a31a640ff45a78cb2) (ReplayFast.packedGroup 6 0x153e40e8817093614ee5f1881e8a4f087407087c901261414022821f08e2120e53087c2843f1bcc362870d044e1a6c535812c808b1414368809301c604cc01c80450e7a11c430c825b031a087a022c505012604cc385870d008a2ad46f583df070111c628286d10e7a1dd430c867d0c9219046078c170ae2334a10ec0e105221c3c4fa821d03ee035210ec70f103a126c36885050a661cf43ba86370c8e0f1407f878e83ef1c3c12d818d06960d14153814b062201fc17881f7043a00e4509813281ab1c3c06a881d10261b4428284578e7a107e324877481ab1c3c14886f301aa089c20f80a90192115c255441f878e2b84148869a81ab0a4438789f501ba038c06a8281083e115e3688505025a1cf43ba80ff0c6e19f45e4441f8e1e220402a8835162613cc28383c50f6e159c6c5863f0c2e169c44c40e181c2103437b87d6881b0c34182821910560b864218a6110d908661be881710260a34383831511fa0b8410c834486fb1f0c18a826f977a1efa070c7d70dee038413786cf06771fac3de426f8de6107425580a90d6e09bc237840d06750d26298846c86771b3c35b86b301520cec08f81a506f90cee35886b701520d24073852706750d2635a86b10d6e11c400386cf0d621adc359841d067600ec17381330316069426684f30a0e1cec1e28d8b040a243c5b4823d0c2e0c4412c86590692222c20f88b681c3107425580a901c2103606e808b0122001c1e3c6f31a1d038637b853b01c6107425580a90de6120c0708569052606f463b831105ca1b3422b85bb0cb21d143528707102e1d5c34f42e5800a1c2c3868d9904e50386241853b01c6107425580a90de616740708001052a105c083807d01e603f407a840d078a0f1c283813307be0f9402380410e7a068c02a86c10df21dd42cc81bf0cfa0b3418887450a9e182417287eb102d0386241853b01c6107425586f30f7a213c41086c90512001c20e87eb053e062c070869d0ee9213e0228006904310743f6c7570fd7305c5b586a9051a2174432818f17a91d5e2b086cd082a316c39e87750a0e1a72022c70d0e160f1428380450265120e38e853b01c6107425580a90de611bc148870f0eae120c2b481cb06fa1b340d28457005217943ba441f86c2107c541477797d21dd23abc29113b5120e38782910f7a120c003833b007604cc2668acb053a1f1c3a5c5e30399120e3878291083a0a7c0c58007067600ec17381330ac21334241453b8a761bde48c87d48daf007c003453b883a12ac054869b05121b1414887bd0f8e11bc20e85e30eea32d434e869f0e0e0c543a383470a760e5234fc90d10c91a765f4864106fe006c552469b8de6089c16482c701ce06fc0de869b067a013c09f88588d370cbc02a8527803e015c29380068d33246440e45b98a9e1d0a175c0f70de60a443d9805505d606fc1624227819e089a2dac1070789149e07d8128893b0a4405089e881c301141bc801d0b3203841f0813289071bcc366833b0812007c01d8bf908450df60de818918ee310c174827285cf058c173433b850227da173c01f007604cc00e850706f90a0637981bf065a0b32139c8d7025909be071822782c625d20d8c417015a01f45078cba83070a5420b80ad176a01f2083c70b18d500a62b488d880472c242328141027604a2005c00b0db61f42005c6df1baa008c0c1876110aa1d940c186df001621446ea80230eba120a005c6df03061b5c6ea8b7f00161f7c137881505ce21242ee8023093e148c34c869f0ac217a456e89250eba215c014884b09120a8439184cd0842247c2ab40298ac217a456e8b7f0dae127c5928523081e1b4c4998029014e065c645859706760dd447081068307008c6ea86d7030606dc0d88523044e02a4169849f1981089e6ea80230ec2002c3f8800b04e61fb41138a210fe509ce00586d7030606dc01181b11baa148c24e87e50bba1a6434f875d0fe609cc58187e684e706dc49c866b0da622ba0d8c0231baa1b743b088a51baa008c36e800b0fd2060c0db86d703620cc4661869d0712316445082271442229a113cdd50eba008e6ea86df044e09cc011876310a9008e36f82270502214401184839442215a139c6df044e09cc140885088bf03ec03e42738dbe089c011884f0dae37545bf800b0fbe09bc40a82e71092215c34c869f0bae120c5208cef10962154416849b081e199c2f682751b7e0a7c69887210d661ac44fe818b0ff6186458685b304e61a5a140c6df044e008c427826f102a215c2b085e90dbe2bdc3698962844f149c0118dd500161a640c181b705020c9c16782c30152089c3f987ed0ec629043f84281830606dc29380230dae0a0405482d315b62a8416486b70d960a4c16c8a1f0e9a1d5c43a887d10ee21bc24188708503060c0db85270046375400586990d3e1b5c3f9869b0fda29043f886670bda32bc2dc85b50c6616cc3f286c10d92175c677845f16961f74198833705020a7c3908215031618643a5823a88bf1d6422f82cc8d37008c00587f30fd6221452289d10fcd149e36e826f103e06dc01188a700161fa46ea86990dae06c419888610d3a0e2462c88f5114106c600586dd0fd209bc40f82d31baa1b5c34d8adb114a02944b7802b1359008e36f80231baa06c43af88468363008c36f884f0dbe1b5c6ea8b7f00161f7c137881505ce))) (q (q (ReplayFast.packedGroup 6 0x11602287cc8d2307dc43f4045808a1f5a346c8e110fd011602285718f9611bc29dc51908a912fe0fc87c886772014667889083031414368870f060a1cf43ba8649196a18dc0c0831113922782137c53b102d086618a87c283ef0c1438789e111c20bc407f86af041a0f1465a877481c70c14071418198c205fe5de883681cb03ec5bd805481c707dc41a40dd862209ba022c0390dea126c250838b008a037435b86c50d960a4c148846d0432236418680e305860704029853109e6115a071c30d0a2a0c440a387470a621c1c279885f096e0cea06ec045007212841c5849b0dea0b2416382510622070406e88d901c6207466787f681c71c3c00282e30606060206ec7bd0dea01141648039058e09440e0818502f2361c25089230716037410c833d081a051c23686b50d860b9206ec6f5044e0b240c282c704a212841c5849b01761c3c18289f505ee0154507846d0d6a037406d811913a61cf43ba86930d2201aa06ec30501ce015c0e68133097e15c2022c03909420e2c24d86f501ba038c02286cb052a0a4c148846d04322364507830d10ea04a2022c7bd01ba00e4250838b0362126c072817f11b21c3c0c083030f76054456180451069060637a88e106220cbc171820111960bda0bfc0e501c60374237803909420e2c24d86f511ca103410c868d02fe1acc35a86cf08da1454507812d04e6133439d82030c2e19643a48743062a1a8c46d417f8dea1a340bf82cd02f206040c282e48d1b1b0c38588f085cb1b3420a8bc50e7a08e446b87750d1a185a0bfc1b10dea0c4415982e905ca05fc47a833d028e04fc23682730d8e1e5a47ac24d048e33d411c86c70c1a23c62368a0f04e508ce3278c1a82ff06640bf817b04661b3439e8409099a235c46d86170e0e2d72472c38b0dea02ec387830511c20acc3c786b50d9e11b40d28a0f188609ca470c2cd03020bc23c7c3050e1e27d437a82b3065a01544708c4304e6235c07f878f02652386182870f034a05fc0bd86cd082a12fc099894f0f1f01041e244bf8e1e000c28388d706fe1e3a072c0dd0072128424d80e5097e236646c88ff062a011442f48d9808a200a25fc38b03621bd438784bf06060b8c18882cd0382014c12582f91197283c47d8108897f1c3c43f831105cf23fc3dd40e581ba00e4250838b03620394071849b0dea12fc387830505ce27d435a846d141e14c4457c4f3025912fe07180dd0dea103425f821910eb010c00344bf85d212fc166805303810ba625f813f02510b9e1c581b10dea1c3c18289f510fe0cb443a8007060a1c3c1c5805505ce00ec094801d141e03fc174837908da0f14363863b0b26185c34585fc90eb21d4003487f859a0bc412581c090eb0c143878013003604a40998a0f01fe0ba4283846d078a1b1c3c781a50c7e08f413487748f1f18ec2c886170d161dd222cc51918210b8e1a2834704b605443fc403988de00e416982e310fe21d422c87ff0f1e213a44fc4d916a9213e43985191043353c427478f85a606dc37980a909361284164887110de0b6426c8087150621da22cc2e310ea21fc01c82d308b221cc3c7885b0e0e213a3c7c03905a606dc3798291139e050c06989ad0ee9116616981b70de602a424d84a115422b6c16483c710e221bc00382d90122009422c887701ce17b44bb887b03d6062c0cd8bc310610b8e3c787cc82230a34383831513b2242c08882e28f1f00e43eb878f104222163e5885997c61f0a427c519036e1bcc4e387430622196416286c91209208637981b705a60a444e782c501a60c441a2825903d6062c14f86a5138e1f2a3dbc2d3036e1bcc01885ef134207cc0c58259053e0d1414489508f1f0b4c0db86f301522a8456d82c9078e0c443c4c289068e0a840a5807f0eef039c012800680731f1401c87cc8d3f1f24667872b10091a6e3e489190e56229a01cc039094e1a6c3e4469d8e56207a34dc46f0c1312840fccb3f0f9500e601c81f90fae16d63dd85a799fe1f522a7cccf0a4f246440741f983f200e429383030f7a1efc12d834b02a21eea0fcc03903f2149e02287d70f92126c238c471090705444ec87c288e320145f187fc83f300e4379829103f1087625b877707b61a720fcc70f008a1f2424d86d10712038439e87750c321a3c34486490c8216c42ac81f916b2208c40d85d70af907e63df8c170ae22a9a070c6d109de140421585b4808b333c3dd403981c2011423880390fae0c042ce848309360874414881f10261bec5958a151952146426884db03f10876180859d0f7e096c48d834b0d4a1f54595821d1429120e40e889b106a1bec5958a1515860876654862909a2136c10e44718fae1f2424d821f843e2cac21bc7c3062a32644ec421f914e2f8c43540398522011407086f30b3a00e4415881d1052126c10f86fb1656285440f80691876134426d85191026180c0fcc6290b7100e614882df021e1bcc05b87c90126087c03487bf04b606341a582a7029604cc01c81f90f120b863be808880d3024c24e80691626281c3d986c30e2e1c64224800706ee0f1210fc4370a0613c42158cf718d60f1210ec5390b7101160708045061a0c1410e854f1055087617087c90936120c06ac83717c620ba022c0e1043a20ac447889d0bc6024c28280d510da2984022821f08e103564158dc501a9087610e80e10a4e) (ReplayFast.packedGroup 6 0x3407441d18dea00e40c180a90b3a2c241c583a901d2052c0bb89d900a2048c148893a82471bd4090800702f2093a090c6f50b3a000c0e0824e81bf17ec14280390b3a1cec091802713aa048401680df03a21bd40c180a9044608d2142c0390b3a1cec091802713aa048406f81d1065e08d62ce86f50152246411a805300721cec0168027059a07046c38185050a0e7c15982e912c61f3a174c5950b2e1e0c2948ae885670acc1728b590b890b96367859685672104158c82914c221aa142c59d0e7602a437a8a9b153a119435a8409082a283c21185c516b20a14414818f11710a1618682e48447246402986f50b3a0c4415882b3028e04fc233846515d21b1c2048415000e0e8c0c48423050a080c33d8bc1008e0ba41868223105222e40c78776850b0a141088b590c261dda11ac05305220cbc16681c1039607dc42088290393096c0c681c8824300e42ce873b0246009c06f81d10dea060c0548b0910721ebc1d189d5000e06e4166824704aa33d42ac86c70aca0e9c5ac8a0f0a6212e4095812d046a1a5c09085bf0cba167a091c1d10072167439d86f5030602a420e80e90296055c0b180550246001c4ea81b9059a33d4363856508ce145429883bf070a2fc41dd41238dea01540a5891913b2150c48882cd048a092c091881710d6173c56187b50b4620bc2ad8043061a300412041238296048c4118043060208da411c91f1046258e2e08bce923f173c5618bcf1075048e1b98595077600741ec8123022a33dc4d7491193b20a4437b88170b9e2b0c3da882f10d2010c18682691167192412045438296372a0e8c0390b3a1cec37a81830152062c2a180270f5e22b41d189d5000e05e41668311065e051c23384150316246447e881710d6173c5de87b503a220bc5e2886904b2066434b88650cb22442456c0a90dea2a6c23286cb000e35cc0bc82cc8f5f009c05486f500722c2441c83a313aa001c0dc82cd0622091c12a832d0eef246447e881710d6173c5de87b5105e21a432486968a87167439d86f5030602a4074814b02ae058c02a89d90dea24643bb86f50036004c1dd83e90a86151428a84cd08ce1b1c35a86c3082a1ebc0d287b310d6043418681308f5f16441ec8c311a51171647e87af102e171443244238b2e164c1af836b0f06108c0258dc68bf700e42ce873b0dea02a42fd83a915362a7458484650d96014c28a8a0f1ae60b346c382f90b7a1ed42d186a10ab61d1c18a88690be221923d7c8fd039a205a2fdc0390b3a1cec37a8183015203a40a5815702c601542fd877793aa001c0dc824e8bf701540a585bd179e1bd4584839d0bf60074021877710462b0c41d47778b7a17c43da87ae8bf716740098777034a17ec48c821704d219f445c8c0f061a276411e81fd10c91dde0c585bd0be206843bb87af904e2b0c41f47778cba167c3a4c6a9053d1cee05486f507162a6c58484650d96014c02781571ae603a41668d07006d00e601c87d68c8317346144539918a11ae6a48842867b04e4456833c85571c1c3a2403980721f32113c373116634cc5198d2c807300e43e241b180620b4c5ee8749143a2c5442d865910f621f415583050bee01144c88a3300aa1ebc4b583fb0c821a5a022c02501222544073815700a900e60d8846f135a00e405488d6807311ac0d88045007211bc1c58227095625bc28c89bd114e024c595853913b20d1c4308311093a0b4c4a88979120e055c3bb422792c6089c28a891e88d71cec23549c9939214643e549c993921d1c18a845510c12726351870708a22182235c1b108d626b625387c888d706c4022846b135a26f628c89630f9526b623585190a2a00e41c580450f96089e16986f508da262c3658ae1044d11ae0d8804508d6258c237896e934f1734655499994120a824b7c4550f95258e24d880302a227641a3885f0622256a235c039071606c402282d308de247c25586d1012614144a8896308d60a544a980f5120e0c443a3870718c22182235c2d30126254423580e70296055c4ec890710c20c44630446b85a60094003897913160c4435e874708921c1c1af885d08d60e4a4b1c2ab060a264402a49518056058c073491f85a61bd424d898b15c2089c148891f10bd18260ab8a10836311bc30481b0924b11644514907936a0b0a0d8c41d095602a437a8039008a11bc49281b100fe241c148865f062a24ee66787fc920f107401c804505a606c403f84ab01521bd423782c70622197e1c5865f084a0a841a385391411197e20486a30cbe11b20d8c039008a249420e84ab01521bd41c582d308de06c4365829505260a442368515120e136400387fd004a0c5449c41b1808a0b4c20e84ab01521bd416382c9035e0c4401c838b0362001c0128939942e039a499cccf1015249620e84ab01520b4c492808b012230ac37a89990591249620e84ab01520e2c11382950526001c169802501ce052c0b1815700aa06cc6e582c2923f1c1c5fb49078a82052c3bb422781521bd416982c9044e06c40d7877691ff2c5447dc539068d23d614889cf17be0b1a478c29105e20b14472c24b1b0d1a4638782910d21011602287cc91b7200c2b8ccff113501163eb80450ae1235e29d87ca808b126c3e487d70dee01143e248cb89b22de243fc157025121d6367873d0c821dd2022c7cd0fae011439dc0a90ae1)) (q (ReplayFast.packedGroup 6 0x103c03584cd088a1b4c21b82e280d72cac3ea4023807227343e4801f11b200e400e80230d6e1b143658a9b0fa20e1c20687eb00d60df2011c01f11b21bd401c8183015200740e487d10f7e0c340c0821d133a0e1c3c880231ae6010c63b8006843b1fac367875683031b0c385870d08ce283c298815704e5007e00e801f0072169c1ce80df82a2333c1a383110fa21f243e586f3052202a41668941081e16b4127401f873a007c3dd406b843a1dd200fc291003a00e4035801f00be1f2a035c7cb052200e437a80a903061f4414081c900d6246459584cd01be110c4a0840f06be0e1c22286d3140e20ec5ac8c1702ef32fc2bf40df906a02cc1808b13000e01540218157026501ae1488281108202cc180800700862ce402a80f710fd007e3e5830505221c3c4fa871d0dea02a40c180df139a2c24140838700aa058c0748057003e04a40038a0f18ee072c23386b50f1d007600e87cc80cb1bd40548c7100be03b417c838a803b1f140358065003a00e40c0807f012a0acc0bb826e85671bd4054840f13aa31ec163418180d6019400e859d0072060410f82b30d6e017a0c0c06b00ca10742ce80390da20acc172406b80ca01ac049801d00720cfc0e8809305221bd4054840f058e119c188851503010cfe035807f00ca024c04a808d003a061419f839d88f614ea19fc70f103e2014003815117ce20dc18188e9068d061614886f50152103c4e78007030a093a19dc36f0be20ec2111ccff1009074646b847b0b4e2012035c01d052200e402f8121003a00e4148805f11ad0196035822300c901ae03281d1103a173c2ce80e500d6200a0e8c0390b3a00740e888d103f1074614886f5015231c447a89cf058e0e2c002800303720cbc02a883918a1019601c801d00ca0744148805f11a21a6a032c01d00ca07463e4859d007212140e8833b0e561f2a19dc0a90e76017c07682f9804e2752032c06501cb333c3e4406580720074148870f0e3a019440e8803060a038c4fa8607039601540b180e501e1019601c801d0522017c242869d090a0a4402f870f0e3a173c395833b00ca03ac07880a11c021ecc0e586d680bf1bd405480ed01d6017c4ba401d803a1f12174c6d10a0a0c345d9873c856702a415940698be2359a00ec069003a088e03f822316cd007600e877285c721ac55b88b8803b01a400e803905c602a4172c26f0b9e1f242388dc501a90b8e034801d0b3a00e4171881d0da20acc13742e380d200742ce80390b9e37143e486d101aa11c4159c6f51282103c1c58467088a111c25c839f0a6204ec07440d58da2273428280d517660c3422b406980d21ef2142c4dd1641093e38786d10d9908d63698d7880d301a4111c07f02ef173c05dc2a10d52168a035c09315c202ec6e2883480d301a4054817680d301a403585b483032c541a38151101d01ae01c85cf1b8a01ac0bbc8d7024311ec3e5406b8e1e167437a87bf0606181c0bb8311065e2c241c58839142e03a2034c01d0b3a01ac0908181129a1f24180822313f601a2111c301021e226c506806883030c443ea88ff165504862e78dc50f7d01ae01c830500d611ec06f88d100ca235424e89450a0a03a41b88369026600b4003833f0095037e37a873b01be0482035c30505221c3c4fa803900d6038c05d860700aa058c07480e581ca1b5a035c291139a060200ec01d00fe01ac5c18819090a088c03f859d0122022c00380bb17ce20c2035c01d00d6036603f88e281af2f9c41740c78d4a1be435182a3084a063c26684b710c901ae242801d018e01fc2ce829100d6246466788290fee0c1438780910116001c05d81f7046a0c443a388fb159501ae242801d01ae0364063807f0b3a00e4667872b049e201429386f500d605dc5f387f880d7333c293870f0dea173c242807f083a1674188832f065a0b8c32f83030f6a0154406826907f601ac008809d00e6119c28a8531141212e415184b713f1093e242872b12320a4400e80c70b3a02440458285049e2b8405d81f702ff0c440bf428580fe2b8405d8be71081093e37a859d02420c445de800701761efa11ac6a50d460a8c2128b59099a21d200ec01d0f89088e58287fe803b121400e41778e1e0c0c091c2910d190486182869081bf0cbc19680551072224a00ec72b003a1f2a032c14b02c62b0c4ec883710c21c3c3d9401d81521bd42ce80df1232333c0e88121003a203c3fb8291065e014c38782cd0382168c47086a90606246c3fc401d803a048c05486f50072060c48c8ccf03a2048440787f70f6a203411180e9029605dc561806500b21fe418188b28447333c48c880f0b3a02a437a803916120e2c3d7839f004e27e4003856505c9048e2ce80a90dea00e4584838b0306062c3d780e9029605dc02880670776006c4ea81228243333c2e787f6803b02a437a859d00720074029812107160ea40748139027604d423386cb0d860b346c382f903a3107446c412181521bd420e803915362a7423286cb141e35cc1668d8705f2236200ec1210dea00e40c180a90b3a2c241c5839d075203a40a5817700ca016400e80070b7a107448c8ccf101e1fdc3da88d9101a2b0c2f887f910120804181855b0bb5048637a8039030602a42ce81d100a6088c1c583a901d2052c09c813b08ce1b2c09082cd02f2001a111c6f5030602a423288ad0276) (q (ReplayFast.packedGroup 6 0x6c65b681b088f3108415340ab815603d403e445f871a117a238c02b01e10bae58982eb0259117e2fb895888af127c1f5444f88ea10de4d385cd0e821692092cc4f07861c5c09244238de62aba1cfc73f068610741cf4015802a0dfa20fc417015a119a206c5070819106e3d18ad6881b193439e439f873e1f121dcc18f031a0ef21dbc63f040a08e21d4c5630b250e9e28383a38ca61cf21cfc7cd003a1f2454987b886fb124c2a387e6867f1b0c38c87171bd90cf604a8964863f197448942f98c8e365a173c56313610b96368841118cd036606c880485c721544268d5710910ace102823c81670484059401d95ea007209cc305027109961328d9e84e70234666426f8a3211e467541c985e2072417b42338a3211ec2a0421f93f611120e8c3730b2900e632e8038839304fc08441b1853203ec6bd83c4830b173c2d2401d803a1f02090c08b0241060600a838082430a64090417f862e1f02090c0a3024104e607f88ae826f0c5c18a88448243105c22f41019a86006c22340d5832232f2063c19506c902762e188ba803b00743eb40658d9e08ca01cc5a10d422fca00ec01d0f99008e2f08450803b0074169803900460194063887d013a33fc3ff409d90f21bec00e82d3007202741c688730a3211ec0d889a701420294437891910e20484139409d8dea05fa032c01d00720724011806503a2008c032838d003a0b4c01c809d08f6234446a88a7012600c40c286fb030204dc4508121124d027601180650072027435786bd01aa024c22284cd12de146459588a681ab008c032869a813b008c032801d05a600e434d809d014a040401580d482030274052809305a603c40b180d580aa35744e4409d81260b4c07680eb12a200944ea897480cb007416980390dea02a403280d502fe262c1c58031043e153c46d4023803a0b4c01c8023013a031e063887308f6213a04ec01d05a600e443c809d071a21cc28c847b134e21bc08087ff04de1abc35e88cb10e23194159803105a603bc4ae800712f20c4409c8a1d024221ea137c2d30a3211ec4d3886f113e21c413782b38142029422881210d4609ce5f9887a84df00c4169824d931603b410fc95d1999040628c847b020106c6169851908f6269c437803101de058c0ab8907062206c2080cc1108a221c420486d10201027643c82d300721bd4054806501aa05fc1c587ff006203bc0a5809d0d6a1b4423388710a2a12145e5409d8dea00e404e896310ed008e10f8022844f17a467e89a0843f00e400e81c9818e1f2c23d8519007200741698821018f06dc37982d301522a8456d898b056a001a011c0230d9e1b440e480c7043b225466788088393008c36886af003a00e40bf88d111ad05fe169806501160722090c0310241008e1ce8022824317dc5198a2702fd008e090802283ef00c40c2c36f0bea0eda090c6f50f9504060498af080470404011812081af17dc06b41218fa204842e087cb0a3232aa0bfc9bb000d008e00e82d3004602a40bf80310202262c0c280c792c6031a011c01d02fe00c4080856f05a600e40c081c903ee024c282894500461eac09b80f1088a2ecc4e0837106d201543658411000e06cc6ae8b19078a36444bb824d04aa062c4b586170b7a18642c0894483ef0e343e5851917c607dc608885e83ef0b4c01881810ade0a446ae870f060a27d402a87ab0122259c05985f71822226444b81cb9a9220d2080c01d007204040bf81cb071a1f3c033c03105a617d445e83b9076e0dcc00389d5014203bc0338974839700c41698039015201944c5809d101206146678894830b02a4207895d0e9902761698031015203bc0e5833d12ee0274696895d0309072e1698031015203bc16382c30d9627540d98467147a34b204ec5f505a600c405480ef05221c3c4ad897512ee019c69681f5077602742c380730d9905fe00e82d300720e2c06a87cb0a3223544b74101803a00e4080817f0f9d072616980a900ca262c481417f85a600c40c085f5117a001c0bf8091071a04dc11341818142022c076417f95c20192080c01d05a600e41c580d50202228445a88870a3211ec4d34101807200743ba82d30716035444283050be60b4c1488d5d0e1e27d402a8a330056058c4dd81f501de067c53d40e38ac6185a06fc4d90a7d0376204844e81b3202c4068d571001035e1fd83b881ab02a463840b3823e001a00ec7cd003a1f12011c093083e0ba200fc4c7083500763de801f003a169c37b87bb01261f2200ec01d01b2007a00ec023003e007401c80b301260e7406f88048167008c00f801d0166234434f40c79266225a059c291018e035407180b315c1035638e80c701aa0c14468870f00fe102c21284cd10ea022c048829100fe3024003810110760c7c1888bbc81ab0a4457081cb02fe0c7a063c925112d008e00f801d0072113437a802301260254046840f13aa001c06382e706220c5418f8866818f093c2b480df1015008e05486f5003e01fc00e803900462364048808b13aa001c3e88c7706221f2424288d91216035c18680c70e8e145423387910d6a1b0c3f64023803a008c226803901be1eea011c29101521c7400f80910116001c0e580dd03ed007e3de801f0906007c3dd8023043e007c01180390302072406a418191a212fa011c01f0072008c37b81810f91060e24787c68303) (ReplayFast.packedGroup 6 0x14a42f884a90df605fc2b7839f08ea02cc09b886101521bd4390827b10ea2caa059c7770be2285459584d309be02ca1cfc31502361ee41b680d50db214a43bb85f109521bec0bf856f1656134c26f8a1502aa02cc09b839f10c102ce18b84a90df605fc3e583f3105a02cc3fd43f38db215bc1cfc0a90dea0ef413dc6190c02180c3a1851508ce2f041b58c2e82ab1b6459f411b942a2cac2698c2d02360db429b880b0f7a1e140aa8ac282371f541cf827b038e0db429b817f185a046a1cfc7d504f60db429b8c2d1656134c26f8347195205543d08780856700944ea427b8db214a41b687b9062a0c5c18886d90f821f0c14882d312b616fc21187cb0f8e113c3e840d58f92035413d898481ab1f0406a8269873e0db206ac7cf07e609ec1b6853701aa09a415987d484d32adc22f886a81ab0fcc3dc86d90a5209ec1b6853704d20acc4078829068a096406a85c10bae22fc3db888c81ab20a416981670db214a423c832d065e01541fe802b166200fc01d884112d617dc06a44799052256c45384750ea10ace0bf899b02370d141a3826302360552134cbbd08be203c42081670602047c5708483000e010c094813301fe03dc27e89e504d20acc1e2445f8bb211e459543f3985a1f5213dc7c906da09ec1cfc17f0ece1f4a13dc36d04f601ae266806a86db1b6439f8343003a0e7c3f3427b8f9e150424e87c9062e0c4436c852904f604dc42b899b105a30b43fd8167023e0c042ed87170e320db213dc6d90a5218543ea83150f860c4439f829108be30b41f985c10bb2209440987f7169e059c1808d9d04f614341e286c3008e287c09780f70a690fce61683110522117c59588790f7e243c23c87f702ce047c6ce836d878a011c1f9813306da2b7a23cc18f08f205da43cc7bf06021eea30ac99b0fa916fe148845e893b1b643f385290fe60c5c3ef83150fc20c444cd87dd185a1f6430a811f0602011c1f9836d000e03ec24e45418f9e0c5c3e087c9062a1ee42a087c282ef063c0bb45418faa1b640bf85370df633c4595854109a61e843d288790b7e16e243cc6d906222f3c148887881ab266c446836101a921e62e085d90bae2224663881a90ef180c1de487589a6137c1de48678882214e1b483c4909f104c003483d84be209a03bca1516560f4c2598076904728545958ca910430f4c272480b8c6218843cf48078c8616423f7c7190d991fb638c8dea8abf157c2cf464b8c9611123f5c0970265192e5c6808f000d0fce1f9864b18311ed62b18da08f6706041c083dd04750cf61b785f5131a0cf462047af8e1e261a3d5c0951be51e8e1bd809508851e462b085e5154a1644014878f8036001a22fc4a905a600c44ad842308bd1dde2f8802706e631323abc0a513b91d460058b3e8dd31b0c38b87191bd6110232ac09510a518561488301129a36741e245e1811e025c00345a58a0613c40d84587801e03c22bfc5cd0b82221a27fc8a701521fca0bfc54702fd070e04280bc830f18540c3856c803f01ec00f417f8db205fc4c281c30f8113ee18687be85d717a42f041c38cfa05fc1cf858703860d1c0a588c90a521efc3dd84ff061a1f0c3838c04838719f4294858702fe23241cf87b90afe0b4c1a18345068e13ec0a587510b4a13fc3df811f0fa21bcc0db82eb0386195456f45a58dd21c3c14882d30ff2169440589c50c0e0cbc02a86f3036e195453d82c88ea305fc39d46e9860a0c0c3fc457f82fe15fa2c3c67d0b0e021c47141858dd206123a0c6f30e811cae369872a8e0b1bcc38241c38522070a3a6c6ef118101960cc806488031bd4200467b8da619ea20dc6fb0835176e18085da8e830b3c54240398dc200e239dc6e1063d1cae37988068e4b103c3a647058bd22baa381c6e71ae11b9637a8c7c89070c0424146d78de62b22055c29501550e9e18683a6876f0c0c1db46a3894e319206bc02f01ad1a7e3738d5083630c040d8469d89323112216c6d30859100616884008d371ad46d646918bca3472346c16f1ab519ee2b28a70883f1bd420f437d8a6e0df2173c6cf05cd0a0614882808cbf1bbc4e140298de600a2323c41d14f117ee1c78dc883030f7c0c044fb8bba171c2de870f04b217ec1818647096e067427d84eb076e0f12323c2d30b7a23345888b688bf70964169883d162220ca2f0c5610ea1161e294817f0f72153c169870f05be0d1412c825f010e0a9c150818b0d4a260c3df83030c0e161c3e8832f036e015401581ea8bb71b944e585c58e4a001a2d2c29105a6108c2e2870f101619bc2d245878b0e1ee22e2c4ff09f613ac3fc890f07891036367840c8b4b202425b87f882ff05fc18a87c30f720c54188854f0b0f256c2d284750f9502be05780548a531f543e985290a8e0c5c2c087c1062a0c4450a86230b8a161c3f0886710ca0b4c16c84228b0f0c4418a8a150c4617142c385a48b8b2cac269861d0df630941cf853717e61e843d285bf8a3a16d6226847503f116b637982c48a531bec3a285290e4116963dc81f912b61f0a2c3c475083a0a44526858705a6256c16281b71145161e24487ef125e245c3f2441b8e061c14351841a8b03153c3e9457f97fa1ef22a7cdfb0f79151e0428543891a02f22a0c4df0c5a1c7a29fc6f514a90bae18082ea8a5319fc1a2449d85ea07f446f812e890703ec09684ed09fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a402b80631661285e4d480ee942715a437982930d99284603f8996849b09341c58ce2941f0c1446a4a098c4a33b2503c97f05e5280e1218a3a93fb21fc0158b5a93f3097463949f785aa27d61a8896d13d3029416149e586ba0bcc07b896c840f0b4c21141f185a606dc0f84155852e081c0aa49e184fa2cc20e4c0050402047c0e449dd8de60b324edc40f0de21b323c2ca631b361e124eccb7510a923a64ea80a905a2342a3e8c30511d10fee24c846286931bd454d80a9093e0d22140c5f707f60a022cec65d0e05061e2ce81868b5b16b43e845db8bb61f420d2c1a50fa1224e44987d083e307c43e8487f90fe1f424e8c59d17c10e962ce83a4939f33243e849cd94061f423c8c7910fa1108e21187d0939335b43e842eb85d61f4206cc59d01b123c62ce88f081c303843e84227844e1f42091c59d02451a7634e87d0878f0f1c3e84107820e1f4236bc6d70fa10b6616c87d0916322c43e8466d8b3a19b2019c59d0065271656d87d092e725cc3e8472b8e561f42014c0290fa11d063a087d08e0b1c143e84905920a1f42472c59d11c91a4634887d093872e3c3e8496192c21f424decb4f0fa126c650f87d085df0bbc3e849ad99721f424d5cc770fa1268665887d0933b2a943e8499197d21f424c4cb290fa1261e62387d092ef30d43e8496f97d61f424b3cc210fa118ce31987d092bb2ee43e847538ea61f42491c59d1245256651587d08a97152c3e8494d933a1f420dfc1bf0fa106d60da87d08b5f16bc3e845ab8b561f420dec1bd0fa10e1e1c387d08cd319a43e845a98b521f42338c6710fa119ae33587d08cc319843e845698ad21f420dbc1b70fa11bae37587d08de31bc43e845ed8bda1f422f4c5e90fa117be2f787d08de71bcc3e845e78bce1f422f5c5eb0fa124562ce8914838316740e046758b3a19d20e2c59d038916ee2dd87d08b6716cc3e845b78b6e1f422d8c5b10fa119ce2ce8672919b167446646678cce1f4233cc59d0cf115b62ce856c8acf159c3e845618ac21f421c6c59d071917e62ce85f8871716741c548dd91ba1f422f2c5e50fa117f62ce85fc8167151c059445188fe11424a4c4e116f1251e04a8bb0928b1384565493b806202a4470897d135124ce23d8da492630b441ae892f84b2073a493c3090e1e2ea430389a8886b10d421f80f0924b06842cc492186360a44178491f861a235248bc19116c5244e26b8b6e9223188c481c4dd0e4d23fe0cb898891f726a4067897c83ef129c0fb48f5861212da474c0ff1b69238e01882d503e923862508b48916b0a5c18d88b50355237e36887ae845f08bc00981a891b70bf418d874e91b300946954457835e115a3c0ccad0f0207f408a823c91af103c24d844491ab1b4449848d18dfe134438f48c18c3228d245fc4e1171522f62708aaa8fd7010c3f548b5859e06bc3b848b386021e0409748af929e0dec703453d81262f5a1e5c6290c3a1c8439386870dfe14f41e548ad8f06306a451c645061d227e1888984867f1b4c19f4897831a18a466d41f1806217bc0f844b58e420f4c2728573096a1ab2449c561151d0936018849b05a61bd4054824c83a317d40e84889898a2aca442c00b051a1c1c356487f8bda22c42114877882e028c23448759a16343241ec6af15e520b61cf829e904b0cf42fa845d19f506960d281791209204e62d880b86de32342cc48078af61fe635482a08fef0b941e247ed96e20f12011c6e300451f7620484528f6f1c5c3f647b1862a01da33fc11f0fb901de37d86d9162a1d141a28a150cfe01da2d6c2910b591e3635886b7063a360a32dc9ab0769157e32d855e8f0b25fc3d84781860232b40fe8db28eef34d45a34757942a1fca3a8c5d11b7518de10682f08c5f188c2e88a4a8c2b0efc1e186568b9719742e589208c2718bc52546019afe03b22edc1b5128d096e12d883c8b8b1c8c3938701194d14a620884f10a5116fe05580068a83255c43245298e26132a286c17902fa0b1226fc17113520072269c6dd0b9a168a24ecb910f81083e107899e890710441e243a98c7a0ea223cc295153d117e6f5880688af065c0f643cb87961392227c62f0322314a1f9c13100b204b21d2c46d074a0e2a1dec19115310e7e145828d10890db662d8bc70c6e22da140c02f076909ee2e385a084d323e442b4263898a25220d8c6ef14ed05fe3098c4e82cf1e341314155835a0622090cd53008e06c200ac3df0029046e62f8592816709a43ea8c2d02360e7c08d80b30f720db41888315062e048423a84891066200442e8849129a0c04148827b17022d5a090c317023602cc36c85290f7203541b68b2b099a134c26f8a1502aa059c09b882d0ff6048442641678c321b6437d8315062205fc2b78167105e21841de849f01521bd430187430a2a107c1f5846714720e2c35a8aa482cf1b6437d817f0ade0a443e580a90dea0b340b38d090502115a0b3c29101521bd4166849f0c3215bc140841f07d62e5c0b3838b082a30bc3fc8b4f037a001c1bc83c48503145443b874282cf059c054849f0eae0fac2ab838b07fa0a0402a427b9066200444181218602047c0b381210b8902ce1b686d90f7214a4059827a873f2cac26f84d30df61b640bf80d50ade1d1443b8a1484f71b6459584cd162a0d1c28a814b0a1902ce616831502361ee41b680d50db2) (ReplayFast.packedGroup 6 0x1dac189804103ce071c030818b0e1e0c6423d851905c50c6647e886085c70c4c3708aa700c21cbc37c86b90d821b3c3a38bf3062214343c7859109860074593428785a20b246c78323084d01064df83190b561cbc030818b0e1e1b141bc88fd054e021414387e10a0e261c02082e28b571c3c22dc39f0016308a213c17903810f7e00080050345079e4df831903cd0e964e481b715420e2218cc30b00c2062c397870f053e0a3414382a683cf0c64030818b0e5e1c3c0f3837991fa217a0f3caa70ed60c4c030819f032e001c0c5872f0e1e1be435c86c30d8a1b04213808503ce32dc1ef83db11fa0b8e03f8287150e1f820f3c18b0bd217d42f981e706f232745ff8bf31a36145417187df01460e92213caa70ed6121403083130e1e1be435c86c50d821b3c22d86ab051a0e7c21382cf06be16442f485f303ae21a455582c488b72a5403043798bd2075c16482c501420c444c187f0863301840c5870f11fa205a124c5dd103509165ad8d8e80c31c3438583c50d821b3c326859906d60d7c397870f00c20a84355828d10be331442e40618d9e1b04326859907b62aa418c872f0e1a1c3c35c86c500fe0184146839f050e0c2c098813314d62cba030c07f0d821b3c326859907b60f541b58aa906321cbc18986d90e121c343878061134a224c1c58245061604c40998cad02b21dac53581650a6212bc4be8465055a0b8a122c287049224ec12283418d721b1451540618e5a0182122c28f0ff6021c425406180fe1f8c36086cf0c9a164c2cc837906d60c6439783130db21c24386870b0e1e1be435c86c30d8a1da43b585fd053e01841228c07130e308a143c85f010e1ff2122c051048a137c65682499a02200c3ca87d8848b301c12282d118450916027835d06220d044e38245103e21845308836848b14fc2d5834880c30d6c1ab83510492301c122806101e212ac23e82ad19e5091601b828701e2039c12284ab08b616ea3f1c6c10d9e19342c9859906f20dac55483190e5e1c24385870f0d721b143b48309048208fc1388ac704ee0d6c1ab824914da17f401b8c070b76050c1c4839f014e23ba18cc72f0e1a1c2c38786c10d9e0c6424583c5103221c442d864d15520a342cc83db14c220c4150807f010e1ffc1868a6f156204c4501813289171cbc189840781661f2218cc84709161b044d2872f06261c34385870f0df21ae436783c510e221ec3268599080e224c1bc886f063212244c183110b3a29dc4398479000d122e36089a50e5e0c4c386870b0e1e1be43678847078a21c43268599080e224c1af886f06320b4c24587e2908f1b044d2872f06261c34385870f0d9e02cc1e2885f113219345fa88928633216c43d88470632260a04cc10f01312aae18889828e5f1c3c3e1828d0e161c346f586c30d821b3c485829f00fe062c224872f0b312a9e385870d1825130e26187690bf9130e387885f051a1c2c38683c50c9a1b04367836b123a1662260c4c10985131e26384c90d991e86264810c8abf1e942af87a08b8b135c2e249a1893e0faa1d8c3f70946147c1c389a110a60ec252dc17301d527be2f3856113dd294e1c383fa886f1b8421b49a78dc2269a3d6c3430f5923ce1a188f288a31b9c22847d1877e1f4222fc3bf08bd032e16a80ca91bb0b5446e41f7894e07da29ec1650a791b8e371853a877b18941de4a238bee296a238c2d508e127862508a52927705bc4f047cd85a224ea3d5c4a31445137e02884de8edf129c3d5401d8ed2007229bc5370edd1dce29b8772895714dc25544af8a6e12ba287c5370a1d142e29b850a8a1314dc28444ad8a6e12b23bac5370ee9101629b840487ff14dc1ff45318a6e14c2297c5370a5d14ce29b85328a5b14dc29645578aae1f320b8c1710f9905d60ba87cc82b7056c3e6415f82be1f320b0c1610f99147e28f87cc89db13b43e644eb89d61f32274c4e90f9905ce0b987cc892f125c3e645558aaa1f3224fc49f0f9912a625487cc8aa315443e6454d8a9a1f321fac3f50f990ff61fe87cc8aa7154c3e643f987f21f321fbc3f70f99149629287cc8a4314843e645238a461f322a4c5490f9913d627a87cc89fb13f43e643ef87de1f323b0c7610f9913e627c87cc82d705ac3e6476d8eda1f32252c4a50f9913de27b87cc8ecf1d9c3e6475d8eba1f323b2c7650f9905b60b687cc8ed71dac3e644a389461f3200ec75b0ece0072552c63b13dd2a7e367864d12dd2a7637883870b6d064e0c9829e94b709fc52d4377812e1b0c67b850306ee112254dc56310150076005801d1bce1ee24fec36f094e25922eac6af194110be31185d5085d26be28a8148819726a40d980cb12f923764fe88dc87e70fcc4d7812c95330b4c549c0a10cbd2a3e2fb8d16847729b411d4a858de63592533c5f514cd11c60b78470824b04944904a8382de261a53cc5ef00621d0219ec5c91a7d07de1b786d3067a07dc0cb819f071a001c207808d088d29c62b2800694b70b54587442d8da60dbc620842d089129662b086cc91672d34563822501ee22ca52ac0a510e9294e1c38876949b1b1c2cc494d89322532522c07f08de0b9251ec63b1459288601580ee88671ce41ae442b85aa1b2c35e842b08662884078802b14572d6c58c4a218d7a1b2c4d4816f06462c62412c4a71049287e16a81af14ee0b2c1918b5b1376)) (q (ReplayFast.packedGroup 6 0x9401580db00aa2dc41c08449000e0b2e16980ab00fa040c28742ab869a0d5406f80e905a60aac0f6845703ea23640d9802b01a6036c02a8b190d7a36046b78737000e16fc0f7809f11450aae06f82d3069a11f447d80e90be60aac16582c7058607bc48481df0ed6039c21d84aa85970aac2f980df05a60d3423e835511f611bc07480a1014a034c06481eb11fe06cc16082cb1102226425588910eca057619e815d11390b2e25286d3059610d42cc843708661b042b185370cea1d6221bc4b90a5d0b2e325800685771b6c27f864111190ace3538452855717cc06f82d3069a11f41aa80e90c321cdc2c4858303de029406980c903d606cc16089d10556129429b82b30d861c4438987ec85671b343ac84110a5d0aae44d88811132224419e872083df11f423789df0a6e129444e889b1102226444886fb02bb10dc4c140df81d20b4c36486b70d7e1b1414a829105260acc0ae81eb03ea032c0d982bb056e0d7407780e7149207bc2fa85f30b3218644e8873701be11cc3908701199a217a06fc7370c3211bc06f849f0eca01fc1528a15128a2b8440842a59186231c446859d114d037e39b807f08de14dc3ac85151b52230c4468ae107da037c40741ef81d20c4c1488293059601fc14481ef1b520a942fb8769117222345708a91101d0a9607485f90a6e0c24185846b01d20a94117866f032220fa117c2ab101107be074829105260b2c336829503de11cc18487690bf211ac2538899045e2252239cccd11350c4e3b684a90bf107be5708007012a07bc44e42cb81d21d8c3b2875f0bf21f3425382b910be2b844018aff11350ae603f8da915c2229c465880e82bb0acc14982910d7e1adc14486c901d20b4c4b682cb02ba02940ed80e7057229242cb827300fe09c413f8343062611cc44a87650ebe171445c44739a9220d43b2875f1226210215cc96d02ba0acc16980a501ce01fc35f82cb03b609c413f86b70d9203a44ea80190b2e11ac37082b888d7231423588ba857309fc144834305720c4e4af8a7f116d0ae611787ce85571f3425488cb114108be63c80e8834b172423f870481d30b4c0db86d701d207ac012802b020f27544c340e98dae0b4c074802b03d222c44c340e981d201443a085bd044e062c36b88dd036e1bcc169822f040e14fc1888327057206542b481a50cb219dc30586110556041c18943d593ae2192189c00b0e8216f411386d711ba20641ea883b08e633541898a4088e70fd4463442b93ae21b2083c2070de61b44083842b069a1cf2155c81914f20f5400582ab08e60fd63a28a650e0e334215cc1b705a608bc29f8207064e002c37982c901420c44074816f00a21d042de822703161b5c46e881914f21e3c00380170026066c01080f107d20ae432c867707820f0c1ff8a6b094a153409583f50d021ab4155c8bb05562192356c00b08e618943a28707105d11ce447889d1786210a1fac88b116e229444c847310190ae60b782d301e21b5c46e81b70de629e448282b907fe154a1decbe5118e13fc44d886b0e0e102c14686ac85731b1c35983d707ea1124255422f81d205bc1698295052608bc05483bc845f0a4c14a80e902de0b4c11782b9077b176c073422f852a0a4c3c780e902de089c36b88dd14f20b4c4e2835d045e2cc41de80f10bb7005c00343bd8192154c25583ff07ae298a074c7410b7a089c36b88dd10321bcc53c82d3130e2d6c36486b70d960a5414989c50f1e029405480550bb603a41ea835d0f1e0a240c58a9701e2001c0cd88ef0a6e0c3c252883b077a20cc42e8a5111190ef61de882d1b76231a41dc8b910ca20ec59e88e6877b335442083bd113523be3b5843314c612aa1eac6d711ba1f4a074c0a9044e29e40b98165018623ec22380e912f62042074c7c908b220144418a911141018e22183d51aea0e0402780630da603c4074892911ae0b4405a430d861a13dc4cb83810aaa1faa413ca11054d10b62fa842c8c971b4c0cf837b0eed05de427864a82bf05c40af8054823b22dc413811d02ed224e270880c8fb3129427b892887370b5443d40dd81ba0e6a33fc7e10fb219fc2f0487b84fe0d72438c19f14cd216e2f485e5104d1b7e28c847b0dbe318c156484790b620c63b488688047146423d80228f4f00c425380f08ef71dec3d3482d86be0d8444e84a509f2328a40cc2cf036e2a1202ec05d00ae0ed23ffc031111d1fee18d81ab0e9e1dc2302c5f51319180e30286030e591f8e37a8b5b16ca35821ddc5f707ee0eea3cac8e10152137c4ba40ab8142022c4a880ab00a91d1e04384288e0b197463642278e0a0284113472d8b9a167a0b5c16b00a913ae4bf82f0895f1bd427584b9082a2b6423680a9095d1c7e23f8519134d05d623d889082c305840ba80548df3188c38f86a115a117ae0c88c9483df33fc401402f805e07ba1f9c71901fe0fca2d5c5610cc21ed451786350e2e185c4de83df02f61e3a261c04f14a9122e05482d102e603bc474802d16b611f21fdc4c50a610ec636987b516350de620884e9119d079e1b78d1f145e079a1b1c40f0de20e1c1fd85eb07610c4e380886c85c71bc42078a52850f1de41b141e789ea13a41e240618aea32da020c04109161c3c42d8a8d00c1010639780410e1e301a020c06103161c3c416804103ce071c03086b90d8a0b4414380a90142) (ReplayFast.packedGroup 6 0x5cc25280f08577028404681de8573262c2ed81de842b25f450b41df85a625f44d480e681bf004416981d500562d6c16140d981b22042033c5c7063d00e601884a901dd00ce2e38cf90555004607480df007200cc0d989a9042a0e3406581af0022019c0ef88a8842b0b4c0548a210fc5077e03f82d313be1d943af86e50142229c0038da9012a2242033c011007200cc0d980cb00fe26a40d780df042a0aec0508067000e223c04a87650ebe22046d4888c80cf00e401981b30196037c4d48011042a0aec06282d3014a25b40fa85bd057a0d7402a82c1014203a4226838d035e019c54781df0eca1d7c139800701220ae428741df889a0e34003809503bd0aee16989df0ffe03ba10ac0e902bb11fc06bc5cd013f1b6c614401181d21b6c01c80330366032c1698011013e0294062896d03ea16f40ae80330366027c01c80cb014206bc0038095007200cc0d980cb013e031416980a512da07d42de89a9057a0d7402a82c1014203a4008844d071a1cfc0d780d71102001c0338a8f03bf006415d40d78db611d4614409f80221cfc0748039006606cc06589a9035e037c16980ef1a1600c401581df16b62c6404f8007011a022c4408d8110020854465876c813f00cc0d989a905a600e407781d900562d6c1ae803100221cfc07480cb035e037c23f803b0e3e1db404f859d04e62262008c73f002200e401981b3019626a40d780df01d20b4c06d80ef1996028405482bd058225b402a838d1106001c1ae88e301ae019c04a80190b7a0aee1d982cb07f1036e169803100561f8c4414011807200cc0d980cb00fe26a40d780df05a60e3c00880ef1a1600ac0ef8b5b0fc62c6400386bb0d5e02345dd889114162282008c0e90b9a0e3c36d8039006606cc065807f135206bc16980b70142029405482bd018a25b402a800715c20d740fa80950032004440288910042122434a85f9114a251432e82bb0b421cd439b85590b31032e4d482d308e228c407540338072037c07482d3016e27dc0f6853f019607ac2de8031004a00ac3a68b5b16320b0c35d80a1014a031402a80db00660cf40038155031221840fd8837133622842f98a5111490cf607480df05a614fc4fb81ed0b7a07ac018802500561d345ad8b190d760b0c05080cb06ba031435780a500aa02dc01c80db00661af40e3833d000e05540c4885d03f620cc4cd8a5112950cf637d871d01d211fc38f87230eda133404f859d088a2262019c0331152223c0aec47f1851036e1a180db1152223c463847f0ed631fc28b40db8d5e1af41ae802309fe220c18587690ed610cc39b80d90bf2123c222890911220d7c26c87468047036c44687690ed6008c44540db88fe00ec38f876d054900ee38f876a807323ec23780e905a600ec01c849f0eca1db425484a50ed6036c1ae831116b60c6c01581eb03ea06bc15e85bd01ce01fc15281db15c207bc440815d113107be45e88110e7620320edc8a511522f6c43040db80721dac25284a90eda1d9424f88fb08de037c07482d312da09f44fb8351014a2c640ed81d901ce07bc35d86af01b6264c6c040db81d2036c01e403991f6037c1698039067a25b413e89f7014a1f8c0d781d901ce09cc255433d867a03a401c838b007623ec06f82d306ba2d6c1928327005614dc0f581f5035e0af415f85f901ce0104367834d000e01cc36685830b0a27ac04684ab095e0d221a6c019002200841ff83d907ae27aa19ec039007603a447d80df05a609fc1cd87630ed22d6c192802b03d607d40d782bd057e17cc34a80e7166200444aa838b09561b54003807319760d241e1856d098100e6169803904fe2a3a01cc0e90f9a0e34253803111f611bc06f82d3067a09644b6826b04fa27dc1a880a50e9a2c640d781db01ce1aec357807f00722294454889115c2171c32e88050cb613642ba403980fe029407482d30072171c4668899144a165a01cc2ab0072011456f433d894e1f34018803b01d223ec1a182d306ba238c0f5831116b60c9c18d82bd0bea06bc3468537007a0aac50e8bdd108d0aae44e8ae1067900f645282ab115100ee07488fb01be0b4c1aa834d08fa00f401884a70952238c1d78a8f0bea07ac2de81af05961d344ef875f1662028401d850f097222944508913114d00ee01d8006897312e4287c899112a200c488889a8973232c407880d12262022165c53706160b2c454889d067b232c40842cb80722294155c66f114100e628c80391132232c406403d81be0b4c1a6847d08de00f420e84ab0eca088e3b6876b013f0b4c23e80e90db60a9404f8a151656138406d88a50c52351a06dc0e90db62cfa04fcb3f115100f606f82d3069a11f41aa80e911f611bc05b82ab013e028405280d303d607d40d981af062617e402a87630ed21a545988007007600f415d80db0446221c447899b1065088e34f871f1175036e11188a8813f0aac06f82d3069a11f407480db013e12ac11dc76d0ed607ba04fc2d3069a25e413984a5069a0b4c16180df058e1af435789df12f225f41aa80e911f611bc073868d004a001c04f84330ed21124466835f0726085644588870cde223a04fc055013e0b4c055830f047611241c087b30782085211dc2d3015601541658b07078208ea06dc34d01be0b4c16386bd0d5e25e44be82ab08fa0d54074873703de1db434784ab03ea))) (q (q (ReplayFast.packedGroup 6 0xcc16981e512da07cc00880e900c2065c1aa82d3006607944b68011004205cc07882150142013420e806116c2236c0cb819500fe07cc0c580e90bee03241ea843511490326026840b00660b4c0f2896d03e617dc008817301e20854050841d16c2236c0cb819500fe16f407486db031602dc3b5876507aa156c29c83bd110a21a2030c01100420b4c0b980f1002e29ec10a402180660b4c0f2896d03e616f402680e908de018401082950142077c16189df00fe022c188831b0192049c254876b054a07bc0ed4127819200cc169806100420284161831b0622077c03f829513be013420e80e9095e076c50e82aa819300cc026841d144612ac3b6406180660b4c0f2896d03e6013420e801101d2065c0308a2309560c4a030c011032e065447d803305a607944b681f30b7a0134074818b0bf212a402e8311064e0c6c22781db0a722f7450e886880bb29dc1ae86ef0a6e0174064845900c1032621a88a0804323ec01982d303ca25b40f985bd009a107407480110316001c0cf819b00422d6c189835d095617dc02e80c90616018411784590869032629b86ef1aca171441d8d49108101863af82ff06162044043842a80bb20fc45288b70c26116426788c28043067c01083af09560ff42fc403380ba00440d98033035e02842ed80ca80bb00440e981b3135200cc15e80e901520e340528055035e02843c782c1009a1074030805d01921d943b581ca81930b4c20e801103a606bc3c781b300aa03a41c6806113520d740648007033e233416540c98022074c16981b313520d740d780e90ebe03242978109024e0d9418741279752267c0bf812681930f0c38980070cea1d640cd8263041e0c3a02ec2d3009a107400881d3006602a415e81af01421e3c0d980a500aa03a41c68061019226a41ae82c103ae2b9c18581cb0eca12ac1da805d07e208ec1e187130cea1d644448437025508ee08685090255072e00885370aa6001c010c013004101860e5876c806706bc02681df00fe00cc570806083970a04255406186360c44008818b01d208ec0e5876900c1072e07483110476019c0e582bb1185019e36d806685771bec59589831125072e18d823b0eda2464008818b039508ee18d83270022062c21541cb93ae21aa030c6db13ae019c434403383be0b4c03089df006501860088017035e24d2019c1df036626a416980ef08de013403082d308fa06bc20e80e903962b84402822300661da440642238a4e20420e5c01103a60b4c0d989a903960d72030cd8f0d760b4c23e801103be06cc4d481d306ba03bc237801700fe075c0268061039700e4111406189b2072c29b83090e6e01844b541cb8ed21f5c0d8c4d91656232c453404d85a601344b889a9069206c40e58007052a02840ef80ef00fe022c401823b0022062c18d89d710bd08ee16989df01d211f444882bb007208ea15dc89d006622643b48570839701340d889711352004407482d3033e006c00b801303be032c05280a912da01541c680210aa612ac140834c83630d244b889a9002203a4169824d057606c43c781cb033e005c009819b03be0c7c052896d00aa07cc01082bd05820d443b183ff077e0f041eb852f0cea1d643588ce886a30d4445488a1106e266c6a488a706d31da4452435182ba20cc443888f0047266c011434980220b4c0bc89f51375079619289e883970aec00341b181d209341c682bb12e226a416984a7144e332c003896d13750136074801105a616f40f283490f9a17dc2fa838d069a072c2538ce5009a0ecc1f481b106a20da4003847100fe00440c580e9032a0eac188831b07f2113c257862507ea210a257c0110316275c43443f58db619741fa444f917622dc5ed886487f3278c45d89ed116d0eae0b782d306ba29dc29b873910790da65ad8405000e0f5c41e8a76836303a43e6838d094e0ecc1698ce507f22d6c2a8883d03610856169821486a30b4c19386ef036329dc003404d85a6339425385f50bee1f3400881d703ca0d7c3c789d507560da40bd819506a2013419381b0809b0b4c67287cd01d200440c5804d02de26a41a08b5b12fa095c32c8673078604f44ab88bb11422194219c70718750136074801103160b4c3d3807f0126013449d8b5b06ba14dc17f8432886b352441b443393ae15021a8c0e905a605cc18f8ccb086a024c2ab804d0eca14d449d83c316b60154339825683970b4c074801106921f342fb85f5069a075c4488899112a0d440e543d98a6a155a1a8c011031603a416989e31a32189444d8835124e065442f80070ebe028444e8d690585072e16980e900220d243e685f70bea0d340b980390142001c0ca81ca869b0e3400d80170336072c253876f063e11c41d983d70809072e44c81cb11290d2600881d701d21f1c1a4834d07b2067c00b85f903be1d8c054889d06a222421ecc01103ae03a4169800702fa065c29f85f911221d8c44e83518e3e1db21a6c0e905a60a540508aa10586277c44883110636227442f871f0e0e1db44c1889886931f1c15d834906a2001c0748011032a065c2fc867d0ec60d321a8c34901d20e2c67187c70f960aec1a88007002203a40cb83558eda17e21a8c71f01d10d263e3801105a6005c18f80e90022067c2fc87630cfa066c1a4834d9176210c267844f118d0d26074838b19c60cf638f87ca863f) (ReplayFast.packedGroup 6 0x110c2078413095a14f40b2812d0012001c025804f00b6015c08688db03b20d3c551400982ca04b430a8785001229ac07382d105aa0e7c5ac829e8163182c307838f0e521da43af850506be06041c08133026214f40008159195a0d4c1ad8171021a082c49087d30d7e1b2c09f80b107da11bc256846d07161d4c0f0c5fb072106460478097000e024c3e2875f03be1efc0c88a7303c6235430c87690fa617740f041e38e1e078a0f0c3ed00fe1b441c786870d02097432c88f90f820a4c0f08c850ad206f437985bb0712103c4ed824f03c7010443241e1905629f445a886c832301fc0f08a750322175c5b186251061078603f870f003a283c3e986190ba6245a0efc76b0f89076e20784ac83b31c5c14b8636829f053c3d440b58826103c05a41d7898a050429741d58da6293455d41d38c46174464b41cb8eaa155a0d8c15f0aad06be207849708890656251837881ab151c06a417d881e126c5cb417182820fea0a3c565052e1b320a1c0b1172d04fe35b8c56826b1bf437f87988257157c28e40db8082036a093c83911c1042e490829106b632b412587fa80bb06dc2f7805c820728bc1e24101852630fa079c505061614f4049874f00b622bc02540ef8e021b4c390861911fa242c4ca818b00fe13343bb40e98e2e18ec50740df8aca181206dc6cf14b1034e27781e0819702a424d8ce30dea103c1c58c6908ce275423e853f0f2a09440a388388193129452d40bb892e2502055c3091ad502763b8898e80c3006c6a5405d859e0c945ad896d162d011613a8a8e80730e242dd4033894a1f6427b878f088500961ee873c80430b4c3e580a90dea262c02e805f062201842508021071606dc55087890a7d00863e58061004a017c14a82d3154206cc019807f036e02a437a80ab08da1454250831100ba266401040258f9602a437a82d31316001c3e580a900c2126c01c805d05a600940648045013a02ea064c7cb004a018424d805f00ba0b4c05b81b3066e091c0f5819f01aa1f5a05dc05d1b96017a055c7cb00c2126c36584170dea0b4c054898b000e14fc0d98045004a00e402f831100ba0d1c04ec14b02a2039c401807f01661f5c485865f0ff90186030805f02960c441a3805c80c3017c3e580a905a603bc68580310056275429f81b3036e02ac02a403980be1f2c37a80a905a6127c03089d50a7e06cc0db809d12ea015401c80ab828e0e2c1f5409d805605c407740618f96127c02f86f501520b4c68582b502e20adc4ba405f8f961bd405482d308fa1b2c02f849f13aa119c685852502e2241a02fc0610f9602a402f89c480c302743e3848f00c102763e580a9138a093416982c3036611f435b86c90062238430489d510e20872030c05d0f9602a44e2824d05a60b0c0d9847d05121b244ad86f508f2262c3e3838b1aaa14540308007008a0394401406180c201140034061927e1ff400388090f1600940cf82a1101e01fc4d280e70fa6052c63a405f8016258a02ec00d0f8900ce169805f093e02a420b80ab00fa32ec09f84c507f6197c0854021852a00843a687d68043008401587d7006601fc026c6db017500ce050829505a61bbc16383111271008e0128d388043003416985bd0b8e17342e0888b10de221c00880210046001c0cf88d904b228cc05280331502039a019c0190d261652011c5cd0b8e222c2e0888705a616f4010800d10de0a5405080330046223c54989a310ba28cc54681f4806717342e0888701420a542de85c71116008436d82d3011a254c0738135146607d40f9818b036623f402a885d1532137a010c011001a21bc16980250056001c14a80a10e9a223c01081d505860c44011808d12a603cc09f8055065a300c42e4021805600940088007052a1d34447800d10de008c050829500560b4c046895300422bbc48386bb02060ec2010c02b05a6008409f89b503d9008e05988808043028414a802505a628cc0ec8143027e1af46c0808d00f900461698293035e065c5c48457048628cc13a80a502860b0c357832f0f6a0842006c0e900220084018800d032e15fc16980e9004200c406f80a9018a00440f1802b16b600340be8195032e07540f280551a8207a450f86bd01a61abc080802302f6095c32c818b0066036c2e188a0806711d463640239122225444e802310690036008802101be02840068006804300441698033004202a437a8aa1057100860088021042a028402e85db00ba008410a80a100222cdc01082d301e205940268061006603a4008818b0192288c3b1809d115220143b481b081930084238834105a603c40b2814b0196004410a80a100ba1e3c0268061090a03a41c6803303ca25b40f985f907660fa420283bf0782001c084819b01921d7c2a284d909ae203a064c323090a19cc12b82130522281c2a282ff09b2088a02ec061004203a41c6803305a607944b681f3009a1074008800302f605f40cb80c90bee017406584710646350412b867307820e1420283b280bb00cc16981e512da07cc06485f70022065c0ca804d00c2008410a80a10b7a1074074818b01862d8402e88db06220c9c227853907ea116445240c98022065c0bd804d00c21214010803305a607944b681f30b7a03a436d818b0bf21a2c06480f100fe2cfc4508a8b110503264d4835304ad0276064871f0139032622c888e80c3)) (q (ReplayFast.packedGroup 6 0x53a1fbc6d3119e10dc363841307ed12be03f8081080a06ba236c46d0f7511e6502881681ab03543e4415f82be127c50c447197ce205a236ca5f0f7111ae3e485470f7111765c8885484d70b54135835c830b215c0c2882888b7063422ccad50f810ede5c8885684cb066c132437986f20eda227c2870af5112e05080ec887b103c24c8234886f0dbc0ca8246886b1d843eb443394121f4a215ccdd0fa9108e40d8d57103d105e26684dd0886024e04987ba82ef05dc3dd427d84fa1eea109c0410425102e369836f104a02342098c5481bf27242f485610e56117406f430d861a0b92202c4f90f7500ae0af80f101d600ac518430981021eea0fdc1b903f62e2205ac3091ab100de01b804f016905b60b687ba87fb2adc3e143fb8622349a1fcc0d90da6306c10082970f6e13ac13b823887ef0ed4003439787da123c1cb43f5842226721f8c40f12990676138819c87d70d5c43a43e582e60b2a1f1c2cb05222a0a1c6c14b017d091e0cc824686771b4410741e789460fdc36985f106de0cec0ca81e7145e0f141c6864312dd079e36981e686cb0d9400343e19936364c09a43df8422061c2c88d89002e25920f9c0211099072e27c815b039507ae0f581f287bb1ee43e087c5001a1ef202fc7b90f82017c3de42038ad6080c30b43d78be61ed21eac2bf07890ef64278d42876f0fcc09042178692164a0cec19d0f7d082e10587be8047008c3df4009842e00220dac1b50f7d011602287be815702ac3df43a387461efa1daca4f0f7d0c3618687be824304843df41c983921efa1d9c91f0f7d0ebe10b83de8757249c3df43a98f5a1efa1d3c6910f7d0e963f587be873f237c3df405980b21efa1c2cdc30f7d082610487be84cb09943df43798b4a1efa1b3c3a90f7d0d9621e87be82ff085c0bf43558f5e1efa175c2eb0f7d031e06387be86a30e9c3df434f876e1efa174c2e90f7d019603287be823f047c3df434d975e1efa1a4c7830f7d0d0656687be865b272c3df431f8cf61efa189ccb30f7d0c3e51c87be86131e6c3df430788961efa181cbab0f7d0c0656387be85f72e743df42d98b1a1efa165cba90f7d01be03787be858f243c3df42c394861efa160c6070f7d00fe01f87be845708ac3df422984521efa0fdc1fb0f7d089611287be84cf099c3df4205840a1efa101c2030f7d08b611687be857f18fc3df42bd8c7a1efa021c0430f7d080610087be84e309c43df41a3842e068a025c217009508fe11f87be847b08f43df4047808e1efa15dc6510f7d0ae632987be847308e43df424184821efa15bc217061d0ad631c87be855719243df42a58c9e1efa118c2310f7d0a0618187be8337066c3df41a183421efa13ac2750f7d09de13b87be84fb0c1c3df427986021efa131c31b11e1095e4ec8898841315ac3cb41ad91e61efa0c4c56b035a08240c44251893609420fec1fd0f7d094620789291ba1093e3bf8088846f08dc3df40cb8042207440f881b081e02a434e81a918d2032c4ea89de849b229c3b5887284971b4c36386a313f9091e45687be8487229c4468d1f113508ee30c864f0d0609743df422f909e088e14a86cc843b23d43df403b85fe00ea0f0c5211741017602e81e081a71b4406942158946233a109c4b70f7d037e2078413109e0e2467e80de842319143df420f89ee1cf20cec5f5033a238a105c0d1127a22cc30c878100dd06660cc87be83eb08d450d841107c20f120f7c19d0f7d07ae4dd81c483d306fc02a41e38c521a0a0f0c2d90845076e2ee8b3a835302a435786b705a2363c4ef89e70f29061e28887be829f24943df4125874a06dc4e1410584f21efa06cc2fb0f7d016617d878c80af0c243df403d94be1eea01dc76b059e1d7c0068291063620643878769124206ac02b8771007a06a462783c1078618ec4a78563099a142c02c8a2d01b200ec3fa84cf029e223a01dc7c700761f2a01ec00d0e1e015c490875f10321da43b58187119a016401e81050f7e11ac67c87f1101a17ac45b41058ed20b3c18d870f0ebe2064466876b1242061c02c803d00ae09c41ae814b03b633e43e94059801a0b3c18d82910e1e06ac3b881b300ae22d46b086f5120209f423c835d0212049402c8105098e066c399824083b700343fa881109262b8a0dac2fb061221aa0d4c8f504e2067405583e305220c6c1db8ba483231de41b34171892e24aa0b5c02119c6207a0adc15b02d503b60758d7d01d9047636886c30e161c3442984488217065c06f41018cba10ca079c62b0d01002600487c880b7298442f4057859e042c18d829113c90026004830b0f8900d622481db088500263e2875f03be1b44282838f03221da400488d50d861ae438780410e1a2ecc224846f06be060409981310a7a0564656816906b20d6c0b88a6b095a1e842368001000a0e2c01a81a900b6015c08e405b836a07aa02bc3ed03c100261c7875f0a0a1ca402b8009129e22bc6da805b1bd6163c20887d101fa001c0f18a3f0a7a012c028821101e60e7c5db868d0f7e0a7c48d8cf3103e1b7c41540f38da203cc1498101057e2e220f1c6d10a0a0e3c02b8009115e36d44a7805b1bd603f400382e50fa2104439484ad08b6076637a81008163246c3de405b8a0a253c70340578da214141ee83e516e2110c29e81da80130e3c3b486150da2141432b80b10892) (q (ReplayFast.packedGroup 6 0x1b4c21b41d1833207ea02ec2cf00b9072614b81c8802317cc00841cb8952122a0aec5631549056e36986e881c71c2c071414d8ac610ea09cc56f06d904ce020821c82570b440f241218da21f6208fc6f113c104260cf81d081d312543e340e38c76038a05fc24b081501c601089c9089a0e22027c08d089500f608487d50472013c084803d119202fa027c547007a0c44027814b029a047c03880e904321f5a074cdef0eb901c63e4872f0f760c14074840d078a04e46ce809700e1047e08487d4817f047c3ea404f809e02fa08fc5470f9202dc39780128213013c6f8804f0a8e1f2401e86d302ba013c2a3810902b604ac0f0829f031600f43e483710bba047c090834915820752090c5470409047e0ad87bb0a8e1f241b884b10266000c0e5861d02420784476811f0f85081612f83cb1579078630e86a513fe1c8431384e4839700f402785470f921b4c0aec15d0179056e0278153810202f2099c5470f9212c40848371001600f4369810f02661f4c0ae8b2105420a9c352818b0e4213ac1e9860309c904ce087841109621b4c30e81530c4e139459589ff02661f5a0a9c4110da6285439087d70d4a04ce2908529157603f46de41218a1e265208fc41113660fcc0f0851104f104263e385470f920dc401e86d30946233c50d86c700fe202c05cc2a10c323362027c03d0a8e1f242378495092612043e381e70fa6013c08480b90c5229743e48d1f0f9504260ca86d309ee233c50d86c700fe204a05cc4930a8e1f2401e84950f8e079c3e9846f0902013c12f824309f2072a01ec03d0f9e048450487d31bde054a01ec1090f76151c3e480b70f9e37bc27c80b9051a00f427d801306ee1c341e282b9008e23b4099855505d102e608487bb0a8e1f243e781211bde13e405c886b04f2047c2f08317000e010c1d2836302b60b041328366817302e43e141098f9e02046d3810882a71d9c3ea41098102242c3e1803d0173151c3e480b70e1e004a027c6d3032a0d241fb84f909ea1eec1e28081153500f609087d480271ee401e8013009e02fc52280b8809f054c3ae403d802613bc3dc803d05561f4c1528411077e1b443eb804f1bde12743378a13021202fc05e814d00fe0c343dd410989de1044368846f092a12043e38b8d0f9625dc003404f802613bc3dc803d054a1f3a01ec3b3073e00f2009c01306a211b2009c3510da20a041bc83c5057e0e7c10787bb02a2081415f828106960d1c12c831100260bd4183804f02110de6368850107450d4636883b306a20f52186c2e509460c321bbc70b057e2354059c7c9009202cc1b2c75d0fad0d8e3588376862f0a641bc42d98da60f0422f42ad8bca158c33085b280bf017c3ea404980be1f540248239803a1f4a024c7c90a8e12743dc800b090a153c59f8020802708f416c82390026012202fc00b0f9202cc3eb84d7090a151c3c58723193e06ec5a086a50dfa0f4415687b90f86308c59f829f0662008402f854f07710c2667087e6853b0f1c003402384ea17b401141cb926e1eea0aec7d3016e079c257892d0396002c3e587c708a60574355891d07e9072e05b87d303ce12bc49683890102151c0e589890fae208c59584b3062d072e05b81e7095e24b400581cb0b9a30a43e541cb83ce1f1a090c547001637bc0908481092a1f1c0e586230fa6258c14e41cb9bde048424a87c70902151c18487d31482285435287c90f961f5c0e5839886131c8437d8434853b1f241b187ca8243048415083870611048667885470d4a0a344ff8721099a18b414e82a7010213942588721148204842ec81cc82430a9c04087bb00fe18643e98cdd0f7a1f0c13a811f04f204841b2429d853a02f21c3c00b19e2043c2a3829f070e1bec37f87d70a261c9c27283cf03a612d2289c623096b1d843e9445588a61f2a1c3ccf1096a1c8a1b3c82916e6215a095c6ff0a8e327c52087cf02561c8c25983170dfe29043e7812b01790c5e00587c908aa1b4c25787ca825737ec24a87c7090211bc64f86ff0962151c3918721099a186431483f7103a22442fa81ef0b2a0dac1e283670256144c1c38985062e25743eb45178a461f5a289c81d1122212c1c389c88a2334443eb450f9042239a284c89f06050026040808500121eea105c3430df633fc10543d98eba0f62105c20b0f75069e0d3823719060902274c411094a13a422244f39b3a1eea278c1330f7510ee15e83b4883f02b420784c7098201f421d841e86db0db461988c289d723ac4ce44df89e61eea26cc2910fdd133e37d8c3a899713c43dd410386de1ad4289841102051056379838713c226c435a841518661e4225cc017034505be379800d097226a40b781bf130e1b2436585bb0b6e28a433485fe89730254168865501e2261c00786b715c9050e28f8143099512de36984f5146d123655f885c873312bc1504373932a217a095c6b50d5e1204249846f02561f5c1cc83730a460e2c231439989021f2a095c5c70db61bec50a8bf31656189c259812a86e712343e481cb8926072c1b8c4cd09f2337c3dd41cb88de1ad435784930a461b4c23381cb00da110c1af81d30f9d072e249852308de1ad43578463070e1b4c2e383730db6124c23786b10d5e1adc35986a50d420a8414f859f00fe02040c5865908861eec3ac8371000e0e6467a81ca86e729043e7414f86e6) (ReplayFast.packedGroup 6 0x113e20e87270e42136c26886a10dfa113a170c1c705c2187c31684ff155a140e64f816689ff0b8420e84fd891e0f843be8393011215e415342e1920610743938cf10e421a9415084db11a20b843cc413583a61f3c311891316de1c8426d84dd0d4a04d417082a089f721e4049813f02c513e625380310bee2a3c672841708fb26ec3c7419b82c6066c4d942f385e61ef219cc7a910350bce19c82f30f890cc61b887d285e71f3c1b88c8f0fa508de19882f282c7058c11b433986720eb601e87c486730ce43de42f381fe0bca14cc33b0126129c1d686b70d960a643518006875b058c1d682c286730ce43ea40398d8e103c01c433989f2074c3e7841d049f17640c78a4b0c3e18b448682a7193e27fc3cf84dd049d0cde2ac855b06ce1b320b1c1630585049e0548d0b13aa11f419c8337024d13e63e2804903a513ae01f8b92886f017c3e241d3874a074a206c7cf0ba21f4a199c40d07890706052812b03820a4c6c741d386ca1f1401e87b90faa0ccc25287cf086e074c5208b6f06be1a9426688ed08850cce23584eb0666113423ac02109390cce3e485470f721f2424e802108ea1b740fc42c390f20ccc161805486730ce448044ed92861f82275c7c50a9e10da00dc01b00a910de21a87d286770ba40e4423786660b0c19d84f082c30b3c006831b01b2139404e8160844b0cc42d64117882e1c9a089c331058d006e174832d03fa0b0c17a8299022e0454089800714c6006c11b420182ca09f41ae830101ee0bd41008225086e04a2272c271059e0d7224ac0f7095d0b8e1fc86d1081e2bb417180970e1a284c00342978c1a182c17741c9852e0722115c0ff004a04bc4bf822b05e9033e06789728877059427880e70252137c535443187ee011c27841e38b8e19740f1439d82d20d721aaca0701ee015219ac16900a90cce174833506a90b0e174833305850d5643c80f705e50cee01f805485db029419742b588620dec4ea88aa845f158c0cc83b5045e0c3a0cdc043012e1b2c35b819b04ea090411b8b71056a0bb41e284cb02610be604b8b0109e10246021809109e10bc60068829047227e20bec7f3114e13fc0be42c383fa0bc211cc5dd111a177c41485d11172171c11c87f3007a21f402e83b6847300c411383b6813b0a440d9809d1ab904466c684f1025a04fc0e48043087500ce01987d481a70a44103403385f200cc11c83430cfa0f7a019c03d0f7203543b384f7094a1f4c3e78a0900660b0c088870f01a50b0e25284f70da20c5436184948067035401e87b90242129427b8007012a251c22180330fee060419d82c30222107a17cc0d505f2128c3b384f70f561f4c1ce803d0f7204843b7800709ca034e368828106aa0e14196861908220b94069831100fe0d7c27588f9054221443528983142513ae2e88806873b1d9c3e9839d09cb28243e7439d81aa1eac27b84a300260c54088c1110f850c563688093083e0b941c242f985f200f43dc42f981aa0c543e78343094e0be40a886d9073a26043e0840f12c626c21cec7cb060b1b641ce42f98e1e1b441fc809308d20c1417c873c862b1f3c06a84e50f860c54368811107f2024c5ee8ab715da207a272c49d10b2008217cc2f907bd0cee38582bf067510fe21f8d4c891312242a8869689131d9c57c87d48743145c18b817086570e8424487e486530cac1948054896b0d8c1a883c485372d4c3ed400380060a6a225c8cb10c105d6242817487e3121c3dc42e387e2112c1714383859e09fc43f4025807e04ba00cc181026200641c183810da20092258c03f09e1070e0e187c8895f04bc11282f4892b129404984050889122e04988d68903025c427446d811e025c0034469899625a20e4c8790402072407f82f688bf0ba419883b288a711a4225c145079d10ee07d8006803f1b3400f82f2804f009c04880f0886f02440458006865f0cbc07b8148821f043c28542b7821e0ada094c1290f7504be09787ba826304c43dd412d825a1eea20fc4fb0f75103627e87ba881713b43dd415782ae1eea0acc1590f7500fe01f87ba8087010c3dd409181221eea04bc0970f75044e08987ba82d305a43dd416382c61eea0b2c1650f750fe628287ba860b0c143dd42fd85fa1eea185c30b0f75022e04587ba811f023c3dd4047808e1eea1fbc5030f750fce28387ba81ff03fc3dd4117822e1eea08cc1190f7503e607c87ba81ef03dc3dd40f581ea1eea08ac1150f7503f607e87ba81f703ec3dd43df8e7e1dd21eac73f0a6d0f4e39f877287a31cfc38d43cf8e7e14c21e5c73f0a590f0639f8532877f1cfc33c43b98e7e19da1d9c7590fad0e963b287d6874719ac3eb433386661f5a19ac3350fad0cae19587d686530ca43eb4337866e1f5a19cc3390fad0e7e29587d6873319c43eb432186421f5a193c3270fad0e5e33187d6870f199c3eb433186621f5a1bbc7630fad0dc63ad87d686db1d7c3eb43678dd61f5a1b1c7130fad0d4638887d6862f1bb43eb430d8dde1f5a174c7150fad0ae638487d683270a2c0c942ab8da6202a13dc295083d032e16880ca84f31b643a1404f8002013a081c6c70205099636983de824b01c409242438dce1cb210ec5e50b55086636d827a842f17741cb420f83320fe2015c2d3005508160cc821680671b4401941fb8dba24ca0f2c6fb0e89078600688b483ab))))) (q (q (q (ReplayFast.packedGroup 6 0x2d413e80d502ca0b441d58769023a2264063885f0e0e260c18881f106b900163dc849d016a09f400d800302ca0b4400682cb0302024c1ea810506ba0c8c5ad8325007e13c409484cb021a000400281a6846f035411b87b9023a1f2211bc49d03021ee405a827d0036000c0b282d1001a024c1f183d5020a0d741918b5b064a00fc2788129099629ac08683c71a0a0c4a0c0c0d50f91047636883f9016a09f40b2809309e204740c0899708921b0c1c2411d81260fe4253811d062906b61f6848f072904d6265844881ab000c20e80d50f8a06b409a87d503f31da43e941358006107411b849d04a6000c36c87cf003612143de81f90cde258409a87c684a71f3c2e882dc83e31f3c12c8afa835b07c400d40f784fa1adc358805906a9020e13e84950601006e00d87c904a608040db80030f9e020c3118a350bb232442108c0a8107094c0db808302da02d407b83a90fa503de00181b7010605b405a827d003603543e78623146a13340d6806f128609dc180881701ee25fc25741ad836e020c0b680b50359020e00d87c904ea1ee4041854284eb09d43e7825302e602d404383fd15a60b2c3e04275852e094c13a8200852f094c1438b7505010a1e006876b10510a063b5885684eb000c45f87ce84a7000c00d823781aa1f12011c7170045006e00d87cf03d3176416e40f593ba03d40f44045811a028406440238d621b0c38c88668037008c11b87cf008a006a11bc0230f9e01140db4207942a000a0dbc76b0fa9031635b813f149231ba022ccd50005008e3de8023008a000c15787c0808b08043e24023840e129405a87d304ea0b4c01185f700620114672847d0775008e1038021089a0b4c05a84a50fa609d41c482370bda1bcc4e781b70046256401488b1059203141de423780421f3c34f87c6840f08041d687b884031db43e941f19232000a0e9cad908a6118a0cdc05503fa0bd205ac7cf141202d20c7c2ef052e2a7412983b8828b12644bb82e28263027409d40b5800602d44cd87ce816b1f4c05a801a82270b440b2876910d60bf418d8bfb06b902d63b487d48037000c01987c48033023c00340038032000c0a28ce103a5000e00c87cf028a04c400181d302260ddc20680b5031e291c47e862f031e0ddc434889917f6006a05ac37704fa02dc3e9849d061a0c9c0cd82e9052206ac16181690169066e4a1849304fa205c1c684e48227051400c87cf0262000c089842f03b6000a08ac11505e9044e05b81db038e063c16d88fd148e0d6413e837710d22264174833b052206ac11b811301f60f140cd800683b71ef4167849c8337025c2184019828a04c400181d30f9e00640cd818f19ae063c47e81db0fc20ddc3f889130df21d443f384cd06be006c33f8a6304ee0b0a0edc27d031e176447e816503e2244c31186f90ea2186c468857d099a136c35482a300fe13c4143803f03b60ca454441f186ee21a4190820083371ee43e7801900060b440c78458803300640a2800303a61f3c26e8b6f02c505fe57f87c280330514098800303a61f3c0bf819b06ee1f4c00c87e70fb609c4276801b84fa0c8400d835c80331f4c311894302ca1f4c13e81f10032205c190829906ba206c12c81da8033059413e801883e3207442f832106050066181809300320ca421883ff007e24ea0cdc19b0f71006e190827d02b205a400d41eb82d20b0a0eec07f121619fa0cdc00305aa1ef20bfc7cf028a000c0e9891302c70ddc3e94157808e0f9a0a2c7d506da000a09dc159066904c63e7800306ee10ca063c81d001a212a030c52f02fe117a02fc2fd06420ba418682cf1aba06ac14880f706aa25b41ce401981261e9a009c9f103d5000e00187cf08660dc4001842b0f9d000e02f83310f8a017c17981d30f9e2e4400180190572004c024401982a201241a5834704b20c4400c82810f86242c03f80c7026223dc3e082d3040e06dc531806113a904c61b386d105720f0c15f85670746080c1d9873904a2145429781f3120a04ec0a2847b036e077463a84a71091031e00585d1179d00662e8800b02a20d1c02486d105720de400c80c7121601fc1e284ef05ca265c39e88d708de0d7c30c81f3056615ea063c2b906221b442e887c3065a23dc12881f308f61274148809f040d006602482b906f2002c0a885d1068e0c441a582590da20afc39e84cd0f5200643e188fd031612743e38bcf03e100661e1834f060e031a001c7c500be0bcc3e785d100060ae409840038f9e107c15c871d03a6012436883f906f2024c245873d0c320afc5c3818b1c0e0d7c2bd85590ab60d9c00182d3036e07c44828019070206041cc82f914760182098c01308d5000e368841f05720fe439e82bf0c320de43e7809302620f1420882e5132e0d7c2bd8337094e00641c080fd000504c60498131078903e60ab80f9025904c607f81630262010c4d9413586c2085a02fc7c5007a1f543e282f303a61f3c09a805f05c21ee40cd84dd120627fc2bb829e83371f4c2eb8275033615dc56a829f11fa27fc26683e105a613e43e343e190920f84422419b81262e4447387270e421334352829f0316134443c819a87c3129c27d42e180be1ee4170844f0c5a187c1f081510696071c28143e1889e1074044c00b07c21df4044818b0ae612743e385a303e1022604482a689a3211442e82d30089) (ReplayFast.packedGroup 6 0xd7c1c9402983220cc40ea8275056604d2011c7b9007a1f140118b99093a1bcc092841d0682018c014800510522234431814794c2230c435831f05b201dc10e83c4800b28543de87c70c4218c464f8005072500a601487d482230a54207827b015a32ec088807c8053049424e8063004633840df861903e209d41598a35099a1f4c04b8147095a0e241e289690822023c2208007053200a20a3c097093a1bcc0928341081e051c13d82f4812f093c04b8034828f186447386f305ea051c17c87c6837f3384011849d024a0d041aa81bf095a0e2419182b50826023c10f42b593aa0ad406ac6f30682001c0e881bd01a90c8e379812506820c7c16c89cd06260f140478468837f127401181be85f3124440b42b58332001a13dc125000e132c047827b006908e613d82e2837f0d04092835513aa276c03183d5063e0dac11e818b05f223f440b81398e96217202eca8d0585008e0c886190eae127401181910c3200f402e86f3068228544148a6110d601dc06ec139003708e400d402389260cc419a81910016127437981250682008c1918275056606640d0884f056a229c1e280070a32136414a886b0d9a2afc0df84bd08da037202ec05d142a21f20aec145066a0cc41a3815d0729006e12e801a874f1fcc01e887d073b0ddc46143958316209c1e243938bc60e4a0f4c1e90fa50e3615d82b3078900ce2528093080a0cb4019438596862852124c2490fa5051e38c81468493376c12443839b560aea1c0c46d00690ad60c8833104ea0acc0cc81358342213c0a28125078a001c0ca8cff011e04d20dfc6f3068216dc2d881bf0c220ee2001c2b500050dee5388002845f08bc00142d985b2000a1bcc4b7000505360a6800283cf079c00141038206000a0ecc1d90005053e0a78002827304e400140e381c6000a1bacdaf00050ab6156800286e31054001407180e2000a107c20f00050dbe1eb800286d70fd400140df81be000a05fc0bf00050996132800286c310f400141d583aa000a0e8c1d1000506860d0800283df07bc001405d80ba000a1acca3d000506760ce80028497092c001430f861e000a11dc23b00050a96152800285d70bac0014355876a000a102c205000506660cc800283eb07d40014215842a000a099c1330005084e1098002846b08d40014147828e000a008c0110005042e0858002815702ac00140db81b6000a0c8c9ef00050016002819081df03bc00140418082000a1a9c85b000506560ca8002869f0ec4001434d885a000a10ec21d0005089e113800282bb057400141f783ee000a1a4ca2f0005064e0028192868f2a7c00143418ac2000a19fc9ad00050cde4b38002866b179c00143318a96000a196ca1b00050c8e1d380028643115c001431f8bca000a123c24700050c564ce800286271e440014307867e000a084c10900050be63db800285eb0d2400142ab8556000a08dc11b00050bce3d1800282b7056c001406980d2000a173c2e700050196032800285df28a400142e58d36000a171cdeb00050b8668f800285bb0d3400142d38682000a165c31f00050b2661780028587320400142c19322000a15fc94f00050af662d8002830f061c00142bb968e000a15cc63500050ace15e8002855f18ec00142a38b2e000a14cc58b0005065e0cb8002833f067c00142978be2000a13ac2bb00050966326800284a70dd4001424f86f6000a11ec591000508de2c980028467166400142118b2a000a103c565000507f62b1800283e3084400141e98be6000a0d3c6cf000506061b58002828b0dbc00141418bea000a092c6d30005045600185e50da60dbc4f784a7145e07d2088c141079d03d620b88c081ab08241dc85ba816b000c37985610da6179416c83a704220e241da879113aa273404680a112a6131c1e2403580061b4c01a404380061b4c0d7827d02da04b42788075008600fc5ad89ab000e0a5407a407780061b4c20884d880c7000c02e82cf024900ce0018173094a1b4c049827d080a04b404889290222222403185568047000c2b089ef0bce0e9c0c7401b800615742a540058ade000e011801b0006001467f8032804703543e487c5093a01dc00d80030f9e02d40068115028a008c1d583fd0f86007440f87071a5e1f4a011c1450f9e003400d8003000a02d43e5871f19fe20a444683fd094e0364165814b1352069c01182c0828b000c36c80d50f9e113424d8ce308020e2c1fe838f0195045603b849d055202dc3e780b507c60ff41ee40d3801a0b4424d869d0152013c1e38724811333fc4534077803601dc24987b880ef1ee400d8487000b001400d8003030200140a28005022a12743e781e9007a1ee404485c100ed02263e7801b01aa00f412787b909fa02243de40778f9e006c06a803d049e000c3d8807706221ef406987c283d300143e241a7803608cc0014181803a0f7a0a2c207022b000c019887c800b03543e480030f9e04540fc866f00061b64002801b092614ec08a849d0006001400d84930ed210340fc87cb028a04c652b87c6823b207c01d8860822b1f543e781e900061b643e78963000a127405b80b50f7a045450080030036124c05a827d07aa0e0c05e8b5b06a601fc2584115859e09f418d813109c9008e2668022821b09f40ac8169060225fc02a81fd022a08f2002c237093a00143dc82a90006)) (q (ReplayFast.packedGroup 6 0x26e0878c06810730b403140479136011c3b680e0808f03b417e831b02da031416383c501be011c04184f1025e090400b80fb0135046e485886a822b0024235410f81da0bf418d80c5058e0f1406f818107de055a07cc4190fa903d6184889a81db0a4418d82fd09e5009606c808306ba25fc01f82fb0049008e004831f020a07c401140e793721f22071c8970fa5038640e88971131037e2058332814f127c05383ea81bb0344037808384ee25fc04140d591ce217a067c009019d034e18e826a819f101c3e240c584ea0acc1e282fd08160112061c4bb021d02d602081a70e7a069c0048341067e0f6c08d40ab854608dc1af8619090a135c2cd893c81430604108408f82ca09f40048091011e01fc045890b000e0cec42f408f82ca09f409684f103ae011c01f8329011e0e8c1cc83c501f20152047c367096a0eca03bc6290375018e00487c8809301243e240158452038a007c041034e1cf40048341046600541ed837f087e02ac007835706b60c0405380e680bb2a3442f404f899a03441b9404581fe08ac0b4815912fe066a01cc341066a063a011c187002a090200dc5a704f90026011801b00820024092849d0de602d4061804f00ee011427b84a502421d9c17982490ed61f4c3e2825b000e0a4c0de8a13007219641a5814b068a1a1418883e9059a02941ec404f801204941a0849b081e276c17789d4808b1274011804f011e01141b6801a809f006c24e804101861bcc02e80030582013c3e983f9099a01dc05a87c5165a054419c404f893a006c02080c30de601740018501009e0a241e2891d05cd013e03b812500121274069838905a202d400d80c30de6017407080db057a013c0b7840905ca001c0c581bd1aca07ec18c405d893a002402e82930141017600d849d0de6030c0928023016a01dc02080c50712017406d806305fe1024004838903f605ac530886080bb0af402e83de818b00240928341093603144ed40c38de601040048125082213bc50980db01430a54050800680c7010439e82bf00c5028604a8374806f0bcc09284450c0200dc076407782ba006a014cb911029008e00d80230f8a0bac00e85808047006c152849d0de601040928341005204ca00dc01b093a008c03b80b50f8a1604047c0b506ce00241a08387063e18cc2d8808f07120cc425c8114811f002424d813880ef008c00d849d00ee01163e980b5008901de1b3812506820e1c18f82d903e20dac31985b1096a0d54117808f000d01860a6835504ea0f12011c01b074a006c24e80b500460184158801b093a008c0308377016a0352030c327024a002406982d106ce0d04148807705d208944db80a1014a018409e40238faa127400d83270186002409280d307c60e24011816f0f860a343808ca50d960372011c32701860ddc05a824900120f8c067802302fe09f449840c380120b442538191066206640d0822d0462213c1ae8235018625ca06ac7d3112e294440b401b893a006c3ea80d5070a002425280b50de604941a0831f03ce04e41c485b10d12017206ac385016a049406a80f501be04e618f834105b202d43798009024a02a4207846705de2754260834f078a068c0de82ac81eb02d400481250936037e50a83890c32017206ac009028a129c07a8190816b002405f807080371f54004849d0036037c05a87d301aa36ac0c840b5801212943798125016a0dac054840f0332119c2a4825081bf006c1e940d580e201162a787c480371f5424e801b008636ac37d86d9024a0024069800d0de606441c48045112e01744528a150a3218843188c9f0b71017618a83af062501161a0881f099e196468883530b61006e6d5849d0012049406980b503220e241a0835507c60b444ea83d5008a017406a40098012006c3dc803d06da1f12031c2590789006e3dc803d0f8a00241d28125093a018c06f8009001620a40c6813900360e9a09cc39d179a2232005c49300161ef40c68b33053e1d2c26686ab0f8e0b8422a40df807a1f1400483a5024a127400480df04ea0acc0a38139073a22341e28731042e10441b1864706be284c1c041398012338409c8483093a1bcc092834114261b3414a83c5000e132c04b4147856609d4379812506820cc40cc81a1109e0f140038363044504e61b183c481bf049403180230de610741a0819106aa037c1ce888d042e0d7c11987310332001c236884f052a112436683511419037e1a0835503221bcc09289d501ba1b341a8836305d20b8c11989f3031604e2011c6f3024a0d04414802306aa275406e86cd06a20d8c17482e313e6205a06ec411109e0b2c0de819904120f12011c61904ea0acc47383c500ee205a004c49d00461ee406e803d0082037c3e28147055e09643b486f306820574124800902a706340e64009807a206c1e2800900ee2d9a0a3c19101d2054c09ac041024a0fe4185873c81bb00f40ef83410de6037400e813307bd03761528041024a00a62778501000608cc11783c480471ee4011849d024a00f4014813510fa018c4148147111a06440ca80dc828f049401e887d00c620a40c686f306822f340a34135807a010c3e2408f8de604941a08191047a08e41c440439a220802014c7d5007a008c24e87c51b5600a407481530682049401480e906aa018c202804300fe023c4858007041e066442e88170466) (ReplayFast.packedGroup 6 0x2c37d84610df6128c0a28215065a1b1c2098099002e23ac15d401380261f52011c4a7028a008a009c01300160394125814509ba1c9c30c8b7d0575008e14b82648027004c00580230fe6234c2434023801633843dc40138026002c06087f28027004c06f800a8027002c1b0800f80fe0a12005c7d50016004c00780230eda038a016c25d03c5003e000800b0026008c2e7816d0686003c3e4892f00dd008e1d2804300021db43e984a902da0d0c0ce827d001e207403780dd04ce09dc1808817074a1c0468d8a15102a18641688b5b02560294472842701d608fc5f98119135d004e3ea800b0046071c0098897031a1db43f88a4701c2128c2028c890659004e0b68013005a00561a18014805b1db400988990136000442585cb0749008e005802300860e92011c49d02da0d0c0118013004b1f6c40e80dd08f1005606e8c06802704940a284a3080a075422184810881002e000800b0026009400a802d001a0b4441485cf031a2984435811305fa0f5418682e904c500b60058013004a0edc00ac41d09ae0054599800d0d320ddc031402785a21bd405488e1094200b44748244804b1274000827d001606740b282d1004a0f54186832706ba099c0e08300804b0b4413e8165020a0d742758b5a80270004009889b03ee00bc41488c30b9e27e4007c16504fa003a009c0250026009c17e805b028a129c01784171689009e000803105a2004c0e3816500b203840928145094e024c58f85d5065a11a401380eb01e2098c1fb8a6b005a012c0944059808a016c017c297005d0116168837702ca100418d80ed07960d7417682828063116c009c16500260aa416880c7024a0514253809318aa175401380eb01e21b2c42780a5005a20e40dc8b5b0589004e00982fd00621f4c314805d008900c614b8031017e212c42f828f06ed004e00980590fa5017605f80d480b3011405f87c8808b18a440e8145094e045a009c165052e004c018c81d005f04940a284a7012601a41a481f48027000414b82d500620e6c13f8012804b059413e87c9001f04940a284a70126092c11a843108d2104c187838c8017003c07c800a804709f40a0827103de0b3c0f68d1503662d6c09d84e4802b000436d81ff0d4a308a007c00f0016127400f80150fa9007e18d82fd00be0b3c04e813b10f60f5200ac4d716a1003e005800f0faa0bf410580c4801f1f54005800f05b60d0c06880dd002a0bd4086401585fa01140868024801f09c40f78015003e1ac40e4800e803f00040a082fd01561b04364803901fe007a005c00b0f91007e17b8a07122a00ba007c00103de09c40a08059001e03da00ac1ef028209d4050400f838a00ba005c01f093a1f540078207002a05145a884cd05c2002c011807f01720aaa00ac145024a091c07680ef0f85003e0a28015001e002c5a884cd08da008e18d812508920c1c35e80228017002c14d402380020bf40d580750245005600a802300af01fc05e81dc804705140928023099a0fdc2658b2b061a00e41e282b306a208bc119403983fa0f12011c12508921b1c2088061109d007e24e87d5028a03bc00f805f0f85007e0858141028a049450a8b2b0c32133408482c900321122004c10b028a0494004401591a611b41b0400f85c21e4c1b04009869a11240cf884e80030004011800901661f12000c49d022a00e400480230552000400f800f00ba005414680b0802b021c238400f802a007c0d386f306820a943b58133099a003c2428087084a10a4204835f01b608cc14a818b13ae0b0a007c133099a015c3b5836d054a1da400488811132217c137828d11220a7c0c5800e802b1dac00a801f05520024027cccf00b9007e02081a70de600241a0829108020c6c17f801e8003008c3b4849d022a00e402780010492054c3de4001893a0454011804f02ca1dac185813300020fcc18782a5093a0b440d380090682003c11984ab06fe35342c3404f8ed2013c3e9804900721ef2027c33506160b440d38341054a0eac19f8337029e041c0cc878f007e00b4045843a802b0d1c0d386f300120d04152876b0266053c06189d501b50006185821307e6137c15280b50de600240008295078a0dfc06d82e700f201ec0398bef165e04a42d480148093177c4fc4023809e127408a80090046012421a87d30f8a00e42a7404f8046033a01cc0710062089a011c02300721f5400487c9010e36a41d240398046045424e800d0012020c44d8829010e2f9c1f1811a8047008c1d28115093a003401c802306ee0024027806305e2230a031c0e109ae2d12027c49d064e0594168800d0de6002413e835d04ee0c044c3812b09861b14255839f076616bc6aa4023822a127401187d50086013a02ec05b018d013e004808f0f91008e3ea8039022a008c48c849d05520024063891b01f60a34200885e8047059424e800907c609f41ea83a900ba008a01cc115093a00e43ea83a506ee0b440b28063009e1f4c03b808f868603440b2827d0122043a027c00d0686002407083e3009e023a031c4a1024d00e63ea811502ca127416880390952009c3b680630fa63444087c2d106861bcc037826704ee261c23b8c2a8073045448c86d9093a0b440068009068203ec1b881a90152047c01c80e1029e0a7207dc009060a224207ac2dd0789037e66780f4818b0d0c14881eb01b9))) (q (q (ReplayFast.packedGroup 6 0x2654473861d0966189c3bd401984fa03b416383c501ea0b2c00c8430802b05b438e81c7002a011c603401b800200342e781530002127400280090716004c3b688a50dea007c0b6801b04ce09dc18080af0a4a02ec1978c06803f1fc40408a68803700241a1816d04fa01bc00f8898801b0014012800d04020024019847f0ed62232006c005004a006c1008d11000205cc3b582010062000432e8009001a206c23f8702801b0024006847f0f8d0036000800d0df61974004898317e60c4428d830304fa187427187990f0e064c381884880370094002801b004e0024226892d00671dac00080090b3a2232013c01b1a221ef40008009004a1134496801b000a1dac32e80270e062232013c001004a006c00480050cba1bec5f9851b004e187427187990f0e064c01980010012113449681610b3a12343f2403380021f7c42480810ff2090a013c0010cba1b6c0f2831104e205b413e81db06b900960008005003619f40128173004e207c0f98d1b10c200cc1c2876b114d00ce06c8508804f009c3de800d00723444019828116ea1dac44d40398002344401980090716338c3b588571052000416a849f081e0bbc0928173051623e4033829f00fe0c440c58a1909d206bc22380c904d60b8c27b80a3056e07f40aa8006806700040b9876b1052003416a88571a3621ac47c82fd01a601fc0af4027800205cc3b5802700630a1c41488571a3606d42844027804e00a600086fb17e6135430e84e30ef5009e000876b02e609f4013882906060c4403340278cfa00cc13e817300120d0c013881d00de09dc0538300804f00041fd8302804b1f2c000801b0cba001401280270f72020415086a90431009e004876b0052009c6888828805300042e3865d007e34443f9889b010a106c0148b2304f212cc28e84e70f3a1e92013c76b024a125c2078405088a2e3403f80271a22242c43582fd02b623e40f08856804b000400d800500120e2c3b58025007220a43ed8b8500621f2201cc025000a1dac01c87d50df600ea01fc0e906561f9a01dcd0111f21c8c27087e710962afc0254039804a00143b5801b0faa00040028009071600c600086fb081e125c092865d04f21c8c28a84cd08ca06bc5c6806d0131009600080050ed6006c32e867d068605b401888290df609e428a8025006b09f40b68009092e103c202801f06f2155c13b84028063000413e816d0ed60024138801f00621fcc44d80e9010a106c4c1831109ca09a2018c00104fa05b437d89830622139424e401f80020e2c0928497081e10141bc8b8d004e0b4c1e2851f02e2088435c814280371f4c002876c8017065c1a74005800a004c00085c7035900160b18001000a006c242800a803707e437b80058f92001424e801b000200241c58ce3001a007c211804907560cf400088830202217200fc00100120e2c671801f0e3e0da200fc0090ed2222a00dc00500122e6400081f90017171c52b8012800b1f24002867d07a9001624e800500160004004838b19c6004c38f8089000200241c58ce30e3e05ac4528a6110c20bf4022401380121f1a005c00100120e2c671800b19fe223438f88a680170004004838b19c60b4405b8165012609f41ea810506ba2d6c192803f078213c42668b2b111a1c7c0be400580160004009800912462e6400281531051002e3e980090016127400f806b001212b400d8b99020a049404b802705960b4c1e2805708d1009e0928176803f000400d800903e20e2c20786f5004e007c1fb84cb03a600e421c83550222001a013c6f5081e07c40828125040e0a4c1078026803f002404b8019003d009e0cc81d905a6074412083d1027600fc26484c116b601540578148803f000437a840f0716025c01a800704a6275408880ad197600e4262807c8027007c00987c8803f0004004849d001a2e6400bc5c70261004e2d38001093a002400682cf0fa607a413f87c70e3e0c8400f87cb0f860494146890b053e01fc0c5836f002613344ca8a0c8027103c09280971576094c4ea8007015a0f1407e807c801733fc44687310fe5002600b800b06da004c004849d001a0aa400580310086009c024804f103a0b7c20088cb0239009e00583ab004e00ec043890b0895009e00582a5034e009c05486f5165e1b240a789d48087000401886db02ca009c0ba84be80770004448810110bd00c6005838f083a0514253803100760124000800d0db6032c080881680770004168800d00820bfc0d58263124220f42ea88e50256274a018c00b049605140d382a500ca053c427827318a9004e00987d280530f240794009801600243b540178ed6002a004c00b06da1ee4004837d0385002600581450012004c01480170fa600c446983f0806300042e3865d06160fe409a82bf04b208ec70383c500fe03b45b34017828a01040d3840f05c20d8437a84ef0a0200e41e286cd05ce005c4ea40298026002422e80010052172c3e040138ed2002a004c00b0026127401d80090002234c370853b0fd22afc430400982160fe4236800880270d6447b82e080171f5402180310016039c125814500b2004c68881d507062cac0d084cd109e085202cc0130016016c02e805900261db202ec0130016072c3b6825680b7079c3e940318062039c005405991322524452404b82c2217a018c0310087004c1d240318026) (ReplayFast.packedGroup 5 0x95402880530a1a0b3420180cd07b1005600181c7001a153c00a87d50002133400185cf0db634f439140158026000400487d30006173c09284e9001a129449482f31766110c4e0800705c6371415c8125040a1a2c101400f800a0b5c00a400380260004004812509d21294001876709ee1f4c00581af13820d9415e865d001e17f440d881f046e090c0c58748801f0004009800909ee049427484a508860b8c3b387d306ca111409f82bd02420bcc0038041001a065c0c4802b077e2b14101820d04be04dc1a240038f7a004c000800f0b8e1b6c004812509d212940fb8b910f8e005c27a8019078a215c010847f034a1f741a8830d0006111a00cc0130002002426681f70f8e0e2c4fd872307421a8426981f2802f000400981f70f8e002409284e9094a24a417981af0886111409f800703e60d7c1718409032e11fc1c8845103120fa428a81b0801f1ef400980090fa6049427484a503d2003c0c58197033e213c2228447099a0b8c56a8b3510ae00ac1368665091100560098009094a049449481af006d003e3e981e90026002409284e9094a0dbc1a782e3187900260008009001e173c0068261039d003e3de8001002600240fb8183002600040fb80168017004c253832c80131f4c00e87d50026003c004800b038e153c006400b8016002400085c7003200040098015071605ac24e401580260d8405f881e8013004c004800f801e024a004c00908de1f4c0c18235052e040a004c009002a001400085cf1b8a1f1200ac0010db600242e7801b1a7a2bf2004c009001711ec247800b10360d8440f400b8002004c24781f70f8d0026006801f00122bf455686a5053e086c4814009802a1ef400980010fa600bc0f4800b0f8e1734004400b8002004c017838b024a0c5c207849b05de21dc234837b0016001a00fc00d003613740a88c9f15fa0d2c2a286fd12060f340b3401b802a00043e9801b0f96035c00987d300461f1a00dc0010026008c1c581f1024a0c5c207849b05de21dc2348447000e0b8c1cb835104050056009812519fe2cac266848b0dc61f2a009c7b9007a003600287c4801300643e54005801200141d240098002001400685cf002a004c00d89f90002006c32e81c70db600241c583430ed622340c283e510d61c1c0d28743049a14544d04013800200540068005040200b400082010b9e349c188801f002600a423f8018803f00040b985cf04fa24c424e4015800a00540db401b8ed61db44614015800200342e78009002a11344968019813e000200ac001001200340e386fb000a006c33e8d2717e617f4188849d0052344428a867d02da005401a801910c2)) (q (ReplayFast.packedGroup 2 0x171c02640078f7a004c3e98003011a01fc20e800708e600441344007802607a4001808d012a0dec03f812505421a9439082a70c32062c11b40038002004c00484a5024a13a400181c7002a01043b3812109ee002c17981af0886111409f89c1001e0d942fe800704a60b8c35e82bd046e05ec0bc8617077e) (q (ReplayFast.packedGroup 1 0x3421a8003080d00160018005086d001e3e48003800601fc00380010b9e0132003c001000601fc00480070ece002c3e940078002001c001807f0017) (ReplayFast.packedGroup 0 0xd0006153c00380010db616d423a801280071f4c00e87d3000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479010 : (runProg 6 (evenMask 217) (s2479010,get4 s2479010 0) p2479010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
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
  intro h3 h26 h28 h30 h58 h60 h64 h90 h128 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479010 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3968,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,(R Z2059 u103 103),Z2700⟩,⟨⟨(R u26 Z452 26),Z4105,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1227,(R u60 Z2233 60),(R (R Z2880 u64 64) u184 184)⟩,⟨Z637,Z1534,Z2372,(R u57 Z3112 57)⟩,⟨(R u65 Z849 65),(R Z1761 u97 97),(R (R Z2567 u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨Z179,Z3992,Z179,Z179⟩,Z1103,Z2135,Z2762⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2258,(R u57 Z2923 57)⟩,⟨Z691,Z1583,Z2411,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z909,Z1850,(R (R Z2616 u19 19) u179 179),Z3743⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,Z1128,Z2164,Z2790⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u140 140),Z4161,(R (R (R Z572 u4 4) u28 28) u140 140),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,Z1387,(R u101 Z2313 101),(R u121 Z2939 121)⟩,⟨(R u71 Z746 71),Z1605,(R (R Z2458 u64 64) u176 176),Z3231⟩,⟨(R Z966 u67 67),(R u101 Z1892 101),(R u60 Z2649 60),(R u3 Z3905 3)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1200,Z2216,Z2833⟩,⟨Z590,(R (R Z1469 u30 30) u157 157),Z2348,(R u57 Z3010 57)⟩,⟨Z794,Z1726,(R u121 Z2516 121),(R u128 Z3298 128)⟩,⟨Z1007,(R u101 Z1939 101),Z2666,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1062,Z2064,(R u37 Z2716 37)⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z4109,(R (R Z462 u2 2) u9 9),(R (R Z462 u2 2) u9 9)⟩,Z1235,(R u60 Z2237 60),(R u128 Z2887 128)⟩,⟨(R Z647 u69 69),Z1541,Z2376,(R u121 Z3132 121)⟩,⟨Z859,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2578,Z3521⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,Z1108,(R (R Z2143 u58 58) u170 170),Z2768⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,Z1341,Z2267,(R u57 Z2927 57)⟩,⟨Z699,Z1588,Z2421,(R u128 Z3186 128)⟩,⟨(R Z915 u90 90),Z1854,Z2627,Z3756⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4038,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),Z2168,Z2794⟩,⟨Z576,Z1391,(R u101 Z2322 101),(R u121 Z2943 121)⟩,⟨Z754,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u128 Z2464 128),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u37 Z1906 37),Z2653,(R u3 Z3921 3)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4061,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,Z2220,Z2839⟩,⟨Z594,Z1487,Z2356,(R u57 Z3014 57)⟩,⟨Z798,Z1749,(R u121 Z2529 121),(R u128 Z3305 128)⟩,⟨Z1012,Z2011,Z2677,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3979,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1073 u69 69),(R u121 Z2096 121),(R u101 Z2740 101)⟩,⟨⟨Z477,Z4132,Z477,Z477⟩,(R u121 Z1274 121),Z2241,(R u128 Z2899 128)⟩,⟨Z653,Z1553,Z2380,(R u121 Z3142 121)⟩,⟨(R u26 Z882 26),(R (R Z1839 u35 35) u164 164),Z2588,Z3632⟩⟩,⟨⟨⟨Z187,Z4002,Z187,Z187⟩,Z1120,Z2148,Z2773⟩,⟨⟨(R Z540 u67 67),Z4151,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1368,Z2276,(R u121 Z2931 121)⟩,⟨Z703,Z1592,(R Z2432 u103 103),Z3193⟩,⟨Z947,Z1865,Z2641,Z3823⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R (R Z2193 u11 11) u171 171),Z2798⟩,⟨Z580,Z1426,Z2332,(R u121 Z2978 121)⟩,⟨Z774,(R u128 Z1641 128),(R u128 Z2475 128),(R u128 Z3245 128)⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u37 Z1911 37),(R u60 Z2658 60),(R u3 Z3929 3)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4070,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1219,Z2224,Z2850⟩,⟨Z598,Z1495,Z2362,(R u121 Z3039 121)⟩,⟨Z802,Z1753,Z2547,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z1020,Z2050,Z2685,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1077,(R u121 Z2109 121),Z2753⟩,⟨⟨(R Z487 u90 90),Z4136,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1280 121),Z2251,(R u57 Z2919 57)⟩,⟨Z683,Z1566,Z2388,(R u121 Z3150 121)⟩,⟨Z897,Z1845,Z2592,Z3665⟩⟩,⟨⟨⟨Z247,Z4010,Z247,Z247⟩,Z1124,Z2156,Z2783⟩,⟨⟨(R (R (R (R Z567 u4 4) u11 11) u28 28) u140 140),Z4156,(R (R (R (R Z567 u4 4) u11 11) u28 28) u140 140),(R (R (R (R Z567 u4 4) u11 11) u28 28) u140 140)⟩,Z1379,(R u101 Z2304 101),(R u121 Z2935 121)⟩,⟨(R u71 Z739 71),Z1598,Z2439,(R u128 Z3200 128)⟩,⟨Z954,Z1869,Z2645,(R u3 Z3895 3)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4049,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2201,Z2806⟩,⟨Z586,(R (R Z1443 u90 90) u124 124),Z2342,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z787,(R u128 Z1651 128),Z2488,Z3263⟩,⟨Z1002,(R u101 Z1934 101),(R u60 Z2662 60),Z3939⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4074,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1223,Z2228,(R Z2857 u103 103)⟩,⟨Z629,Z1499,Z2368,Z3105⟩,⟨(R u65 Z840 65),Z1757,Z2560,Z3318⟩,⟨(R (R (R Z1049 u5 5) u17 17) u23 23),Z2055,(R Z2694 u124 124),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3971,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1056,(R Z2060 u103 103),(R u37 Z2703 37)⟩,⟨⟨Z453,Z4106,Z453,Z453⟩,Z1228,Z2234,(R (R Z2881 u64 64) u184 184)⟩,⟨Z638,Z1535,Z2373,(R u57 Z3116 57)⟩,⟨(R u65 Z851 65),(R Z1762 u97 97),Z2568,Z3472⟩⟩,⟨⟨⟨Z180,Z3993,Z180,Z180⟩,Z1104,(R (R Z2138 u58 58) u170 170),Z2764⟩,⟨⟨Z523,Z4142,Z523,Z523⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2260,(R u57 Z2924 57)⟩,⟨Z692,Z1584,Z2414,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z911 u90 90),Z1851,(R (R (R Z2618 u19 19) u35 35) u179 179),Z3746⟩⟩,⟨⟨⟨Z290,Z4016,Z290,Z290⟩,(R u71 Z1158 71),Z2165,Z2791⟩,⟨⟨Z573,Z4163,Z573,Z573⟩,Z1388,(R u101 Z2316 101),(R u121 Z2940 121)⟩,⟨(R u71 Z748 71),Z1606,(R (R Z2460 u64 64) u176 176),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z968 u67 67),(R u101 Z1901 101),Z2650,(R u3 Z3907 3)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1205 u8 8) u23 23),Z2217,Z2834⟩,⟨Z591,(R (R Z1470 u30 30) u157 157),Z2349,(R u57 Z3011 57)⟩,⟨Z795,(R (R Z1734 u2 2) u33 33),(R u121 Z2519 121),(R u128 Z3299 128)⟩,⟨Z1008,(R u101 Z1940 101),(R u60 Z2667 60),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1064,(R u57 Z2067 57),(R u101 Z2729 101)⟩,⟨⟨Z467,Z4110,Z467,Z467⟩,(R u57 (R u26 Z1239 26) 57),Z2238,(R u128 Z2890 128)⟩,⟨(R Z649 u69 69),Z1542,Z2377,(R u121 Z3136 121)⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2579,Z3548⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1112,Z2144,Z2769⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,(R (R (R Z1364 u11 11) u28 28) u155 155),(R Z2270 u124 124),(R u57 Z2928 57)⟩,⟨Z700,Z1589,Z2427,(R u128 Z3187 128)⟩,⟨(R Z916 u90 90),Z1856,Z2630,Z3813⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4041,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),Z2169,Z2795⟩,⟨Z577,Z1392,Z2325,(R u121 Z2944 121)⟩,⟨Z758,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u128 Z2471 128),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),(R u37 Z1907 37),Z2654,(R u3 Z3923 3)⟩⟩,⟨⟨⟨Z386,Z4063,Z386,Z386⟩,Z1213,Z2221,Z2843⟩,⟨Z595,Z1489,Z2358,(R u121 Z3036 121)⟩,⟨Z799,Z1750,(R u121 Z2532 121),(R u128 Z3306 128)⟩,⟨Z1017,Z2025,Z2679,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3980,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1074 u69 69),(R u121 Z2100 121),(R u101 Z2742 101)⟩,⟨⟨Z479,Z4133,Z479,Z479⟩,(R u121 Z1276 121),(R u60 Z2242 60),(R u128 Z2900 128)⟩,⟨Z679,Z1554,Z2381,(R u121 Z3143 121)⟩,⟨(R (R Z887 u2 2) u17 17),(R (R (R Z1842 u4 4) u35 35) u164 164),Z2589,Z3635⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4005,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1121,Z2150,Z2776⟩,⟨⟨(R Z541 u67 67),Z4152,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1372,(R u37 Z2278 37),(R u121 Z2932 121)⟩,⟨Z704,Z1594,(R Z2433 u103 103),(R u128 Z3195 128)⟩,⟨Z948,Z1866,Z2642,Z3854⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4045,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R (R (R Z2194 u11 11) u35 35) u171 171),Z2799⟩,⟨Z581,Z1428,Z2335,(R u121 Z2980 121)⟩,⟨Z777,(R u128 Z1642 128),(R u128 Z2478 128),(R u128 Z3246 128)⟩,⟨Z997,(R u37 Z1913 37),Z2659,(R u3 Z3931 3)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4071,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1220,Z2225,(R Z2853 u103 103)⟩,⟨Z599,Z1496,Z2365,(R u121 Z3040 121)⟩,⟨Z803,Z1754,Z2548,(R u128 (R Z3313 u124 124) 128)⟩,⟨Z1021,Z2051,Z2686,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1089,(R Z2112 u97 97),Z2754⟩,⟨⟨(R Z490 u90 90),Z4138,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1282 u90 90),Z2253,(R u57 Z2920 57)⟩,⟨Z684,Z1580,Z2394,Z3155⟩,⟨Z902,Z1846,Z2593,Z3666⟩⟩,⟨⟨⟨Z284,Z4011,Z284,Z284⟩,Z1125,Z2158,Z2784⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u140 140),Z4157,(R (R (R Z569 u11 11) u28 28) u140 140),(R (R (R Z569 u11 11) u28 28) u140 140)⟩,Z1381,(R u101 Z2307 101),(R u121 Z2936 121)⟩,⟨(R u71 Z740 71),Z1600,Z2444,Z3201⟩,⟨Z956,Z1870,Z2646,(R u3 Z3897 3)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4050,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1193,Z2205,Z2807⟩,⟨Z587,(R (R Z1444 u90 90) u124 124),Z2343,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z788,(R u128 Z1652 128),(R u57 Z2490 57),(R u128 Z3292 128)⟩,⟨Z1003,(R u101 Z1936 101),Z2663,Z3940⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4075,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1224,(R u60 Z2229 60),(R Z2858 u103 103)⟩,⟨Z631,Z1528,Z2369,(R u57 Z3106 57)⟩,⟨(R u65 Z843 65),Z1758,(R (R Z2562 u58 58) u178 178),Z3324⟩,⟨Z1050,Z2056,(R Z2695 u124 124),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1058,(R Z2061 u103 103),(R u37 Z2706 37)⟩,⟨⟨(R u26 Z456 26),Z4107,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1229,(R u60 Z2235 60),(R (R Z2884 u64 64) u184 184)⟩,⟨Z644,Z1536,Z2374,(R u57 Z3117 57)⟩,⟨(R u65 Z853 65),(R Z1763 u97 97),Z2570,Z3475⟩⟩,⟨⟨⟨Z181,Z3994,Z181,Z181⟩,Z1105,(R (R Z2140 u58 58) u170 170),Z2766⟩,⟨⟨Z525,Z4143,Z525,Z525⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2262,(R u57 Z2925 57)⟩,⟨Z693,Z1585,Z2415,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z912 u90 90),Z1852,(R (R (R Z2619 u19 19) u35 35) u179 179),Z3752⟩⟩,⟨⟨⟨Z291,Z4034,Z291,Z291⟩,(R u71 Z1161 71),Z2166,Z2792⟩,⟨⟨Z574,Z4164,Z574,Z574⟩,Z1389,(R u101 Z2317 101),(R u121 Z2941 121)⟩,⟨(R u71 Z749 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2461 u64 64) u176 176),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z969 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2651,(R u3 Z3909 3)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,Z2218,Z2836⟩,⟨Z592,(R (R Z1471 u30 30) u157 157),Z2351,(R u57 Z3012 57)⟩,⟨Z796,(R (R Z1735 u2 2) u33 33),(R u121 Z2523 121),(R u128 Z3300 128)⟩,⟨Z1009,(R u101 Z1941 101),Z2674,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,(R u57 Z2070 57),(R u101 Z2732 101)⟩,⟨⟨Z470,Z4112,Z470,Z470⟩,(R u57 (R u26 Z1242 26) 57),(R u60 Z2239 60),(R u128 Z2894 128)⟩,⟨(R Z651 u69 69),Z1546,Z2378,(R u121 Z3137 121)⟩,⟨(R u26 Z875 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2583,Z3551⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,Z1115,Z2145,Z2770⟩,⟨⟨Z535,Z4148,Z535,Z535⟩,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R Z2274 u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z701,Z1590,(R Z2429 u103 103),(R u128 Z3188 128)⟩,⟨Z944,Z1858,Z2636,Z3816⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1169 71),Z2170,Z2796⟩,⟨Z578,Z1393,Z2329,(R u121 Z2945 121)⟩,⟨Z770,(R u128 Z1636 128),Z2472,(R u128 Z3240 128)⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),(R u37 Z1908 37),(R u60 Z2655 60),(R u3 Z3925 3)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4064,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1215,Z2222,Z2845⟩,⟨Z596,Z1490,Z2359,(R u121 Z3037 121)⟩,⟨Z800,Z1751,(R Z2537 u97 97),(R u128 Z3310 128)⟩,⟨Z1018,Z2028,Z2680,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u101 Z2745 101)⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,(R u121 Z1277 121),(R u60 Z2243 60),(R u128 Z2902 128)⟩,⟨Z680,Z1557,Z2382,(R u121 Z3144 121)⟩,⟨Z891,(R (R (R Z1843 u4 4) u35 35) u164 164),Z2590,Z3661⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4008,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1122,Z2154,Z2780⟩,⟨⟨(R Z545 u67 67),Z4153,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1373,(R u37 Z2281 37),(R u121 Z2933 121)⟩,⟨(R u71 Z733 71),Z1595,(R Z2434 u103 103),(R u128 Z3197 128)⟩,⟨Z950,Z1867,Z2643,Z3866⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4046,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1175 71),(R (R (R Z2195 u11 11) u35 35) u171 171),Z2800⟩,⟨Z582,Z1437,Z2339,(R (R Z2998 u90 90) u124 124)⟩,⟨(R (R Z780 u8 8) u15 15),(R u128 Z1647 128),(R u128 Z2480 128),(R u128 Z3247 128)⟩,⟨Z999,(R u101 Z1932 101),Z2660,(R u3 Z3935 3)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1221,(R u60 Z2226 60),(R Z2855 u103 103)⟩,⟨Z626,Z1497,Z2366,(R u121 Z3041 121)⟩,⟨Z804,Z1755,Z2551,(R u128 (R Z3315 u124 124) 128)⟩,⟨Z1022,Z2052,Z2689,Z3959⟩⟩⟩,⟨⟨⟨⟨Z87,Z3990,Z87,Z87⟩,(R (R Z1097 u30 30) u150 150),Z2117,Z2755⟩,⟨⟨(R Z491 u90 90),Z4139,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u26 Z1296 26),Z2254,(R u57 Z2921 57)⟩,⟨Z685,Z1581,(R (R Z2404 u15 15) u39 39),Z3158⟩,⟨Z903,Z1847,Z2594,Z3668⟩⟩,⟨⟨⟨Z285,Z4012,Z285,Z285⟩,Z1126,Z2159,Z2786⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z4158,(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140)⟩,Z1384,(R u101 Z2310 101),(R u121 Z2937 121)⟩,⟨(R u71 Z742 71),Z1603,Z2450,Z3209⟩,⟨Z958,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2647,(R u3 Z3899 3)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4053,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1195,Z2213,Z2811⟩,⟨Z588,(R (R Z1446 u90 90) u124 124),Z2345,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z790,Z1653,(R u57 Z2493 57),(R u128 Z3293 128)⟩,⟨Z1004,(R u101 Z1937 101),(R u60 Z2664 60),Z3941⟩⟩,⟨⟨⟨Z436,Z4077,Z436,Z436⟩,Z1225,Z2230,Z2859⟩,⟨Z632,Z1529,Z2370,(R u57 Z3110 57)⟩,⟨(R u65 Z845 65),(R Z1759 u97 97),(R (R Z2563 u58 58) u178 178),Z3415⟩,⟨Z1051,Z2057,(R Z2698 u124 124),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3973,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1060,(R Z2062 u103 103),(R u37 Z2710 37)⟩,⟨⟨(R u26 Z459 26),Z4108,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1231,Z2236,(R (R Z2885 u64 64) u184 184)⟩,⟨(R Z646 u69 69),Z1540,Z2375,(R u57 Z3118 57)⟩,⟨(R u65 Z856 65),Z1799,Z2577,Z3491⟩⟩,⟨⟨⟨Z182,Z3995,Z182,Z182⟩,Z1106,(R (R Z2141 u58 58) u170 170),Z2767⟩,⟨⟨Z526,Z4145,Z526,Z526⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2264,(R u57 Z2926 57)⟩,⟨Z696,Z1586,Z2420,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z914 u90 90),Z1853,Z2626,Z3754⟩⟩,⟨⟨⟨Z293,Z4035,Z293,Z293⟩,(R u71 Z1163 71),Z2167,Z2793⟩,⟨⟨Z575,Z4167,Z575,Z575⟩,Z1390,(R u101 Z2320 101),(R u121 Z2942 121)⟩,⟨(R u71 Z751 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2463,(R (R Z3234 u64 64) u191 191)⟩,⟨Z970,Z1905,(R u60 Z2652 60),(R u3 Z3915 3)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,Z2219,Z2837⟩,⟨Z593,(R (R Z1472 u30 30) u157 157),Z2353,(R u57 Z3013 57)⟩,⟨Z797,(R (R Z1737 u2 2) u33 33),(R u121 Z2525 121),(R u128 Z3304 128)⟩,⟨Z1011,Z1957,Z2676,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3978,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),(R u121 Z2093 121),(R u101 Z2736 101)⟩,⟨⟨Z473,Z4113,Z473,Z473⟩,(R u57 Z1248 57),(R u60 Z2240 60),(R u128 Z2896 128)⟩,⟨Z652,(R Z1551 u90 90),Z2379,(R u121 Z3138 121)⟩,⟨(R u26 Z879 26),Z1818,Z2586,Z3613⟩⟩,⟨⟨⟨Z186,Z4001,Z186,Z186⟩,Z1119,Z2147,Z2771⟩,⟨⟨Z538,Z4149,Z538,Z538⟩,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R Z2275 u124 124),(R u121 Z2930 121)⟩,⟨Z702,Z1591,(R Z2430 u103 103),Z3192⟩,⟨Z945,Z1861,Z2639,Z3820⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4043,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R (R Z2191 u35 35) u171 171),Z2797⟩,⟨Z579,Z1425,Z2330,(R u121 Z2977 121)⟩,⟨Z771,(R u128 Z1639 128),(R u128 Z2473 128),(R u128 Z3244 128)⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),(R u37 Z1910 37),(R u60 Z2656 60),(R u3 Z3927 3)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4067,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1217,Z2223,Z2847⟩,⟨Z597,Z1494,Z2361,(R u121 Z3038 121)⟩,⟨Z801,Z1752,Z2541,(R u128 (R Z3311 u124 124) 128)⟩,⟨Z1019,Z2048,Z2683,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u121 Z2106 121),Z2748⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,(R u121 Z1279 121),Z2250,Z2908⟩,⟨Z682,Z1560,Z2385,(R u121 Z3149 121)⟩,⟨Z894,(R (R Z1844 u4 4) u164 164),Z2591,Z3663⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4009,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1123,Z2155,Z2781⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,Z1378,(R Z2299 u173 173),(R u121 Z2934 121)⟩,⟨(R u71 Z736 71),Z1597,Z2435,(R u128 Z3199 128)⟩,⟨Z952,Z1868,Z2644,Z3868⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4048,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,Z2198,Z2802⟩,⟨Z584,(R (R Z1442 u90 90) u124 124),Z2341,Z2999⟩,⟨Z785,(R u128 Z1650 128),Z2483,Z3252⟩,⟨Z1000,(R u101 Z1933 101),(R u60 Z2661 60),(R u3 Z3937 3)⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4073,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1222,Z2227,(R Z2856 u103 103)⟩,⟨Z628,Z1498,Z2367,(R u60 Z3060 60)⟩,⟨Z808,Z1756,Z2554,(R u128 (R Z3316 u124 124) 128)⟩,⟨Z1023,Z2054,Z2692,Z3960⟩⟩⟩,⟨⟨⟨⟨Z178,Z3991,Z178,Z178⟩,(R (R Z1102 u30 30) u150 150),Z2126,Z2758⟩,⟨⟨Z520,Z4140,Z520,Z520⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2256,(R u57 Z2922 57)⟩,⟨Z687,Z1582,Z2409,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z906,Z1848,(R (R Z2615 u35 35) u179 179),Z3670⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,Z1127,Z2161,Z2788⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z4160,(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,Z1385,(R u101 Z2311 101),(R u121 Z2938 121)⟩,⟨(R u71 Z745 71),Z1604,(R (R Z2456 u64 64) u176 176),Z3211⟩,⟨Z961,(R u101 Z1891 101),Z2648,(R u3 Z3901 3)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1197,Z2214,(R (R Z2829 u23 23) u39 39)⟩,⟨Z589,Z1447,Z2346,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z791,Z1712,(R u57 Z2499 57),(R u128 Z3294 128)⟩,⟨Z1006,(R u101 Z1938 101),(R u60 Z2665 60),Z3943⟩⟩,⟨⟨⟨Z440,Z4078,Z440,Z440⟩,Z1226,(R u60 Z2231 60),Z2863⟩,⟨Z635,Z1530,Z2371,(R u57 Z3111 57)⟩,⟨(R u65 Z847 65),(R Z1760 u97 97),(R (R Z2565 u58 58) u178 178),Z3420⟩,⟨Z1053,(R Z2058 u103 103),(R Z2699 u124 124),Z3965⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479010 ok2479010)
