import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2446642 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517749035156) (lf 7181475939) (lf 3293467)) (node (lf 15944596496403) (lf 125907840311429) (lf 136905372803301) (lf 3359067)) (node (lf 11476983971) (lf 62128917192781) (lf 1957999) (lf 12080021511)) (node (lf 10994736881380318601250) (lf 16846135515) (lf 8389615707) (lf 116559775957036))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 1482925) (lf 107598382910851810972958756) (lf 3457325)) (node (lf 116558702747780) (lf 99135164195684672269221896) (lf 16040960235) (lf 3506533)) (node (lf 55528894341157) (lf 1728595) (lf 140203773485287) (lf 13422362648)) (node (lf 3288719399) (lf 68725718556701) (lf 1711436586065690716) (lf 125356405981236))) (node (node (node (lf 92368641532036) (lf 138554572243056) (lf 92368641532036) (lf 92368641532036)) (lf 17114325167) (lf 65427854647335) (lf 3350935)) (node (lf 14631256219) (lf 1794255) (lf 68727060930661) (lf 3408241)) (node (lf 125906229436549) (lf 990910679573217476) (lf 1085498367919390896) (lf 13087506460)) (node (lf 62125695688745) (lf 9298154428528259072156) (lf 115457101795695841518534718) (lf 139650460008506))) (node (node (lf 13825851536) (lf 46734412161093) (lf 62129454243881) (lf 3195211)) (node (lf 53328528793629) (lf 15906480325) (lf 139104396091621) (lf 3391869)) (node (lf 2751782949) (lf 14564368585) (lf 2056371) (lf 109962437656616)) (node (lf 132503030800529) (lf 53332555735073) (lf 3490053) (lf 13422420040)))) (node (node (node (node (lf 13020446852) (lf 2031823) (lf 13020446852) (lf 13020446852)) (lf 1564839) (lf 15504023779) (lf 3359011)) (node (lf 15944596496389) (lf 8412634141899923931268) (lf 136904835899561) (lf 3342687)) (node (lf 29139809902627) (lf 62128917192721) (lf 69826572574823) (lf 15033171975)) (node (lf 1053944578930204834) (lf 1810525) (lf 8255266875) (lf 131952938975276))) (node (node (node (lf 7231862348606289805445) (lf 138553498501216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 2072749) (lf 130307766132963) (lf 3391797)) (node (lf 5972893717) (lf 128106595131529) (lf 16040943843) (lf 3424615)) (node (lf 95119098552483) (lf 1745107) (lf 8855513644349823500462) (lf 15033171992)) (node (lf 4228243495) (lf 139103053766869) (lf 208915598770268) (lf 138550545711156))) (node (node (node (lf 24740957921293) (lf 139654889193596) (lf 24740957921293) (lf 24740957921293)) (lf 1564849) (lf 108203214755541699262988326) (lf 3342661)) (node (lf 10478164982626875818004) (lf 1925339) (lf 68727060930605) (lf 3506545)) (node (lf 56627600613411) (lf 1777875) (lf 974947) (lf 123155772080156)) (node (lf 62125695639569) (lf 53332690034719) (lf 140204511576254) (lf 1695939))) (node (node (lf 3288473613) (lf 55530236715013) (lf 57731139051561) (lf 3244369)) (node (lf 53328528744465) (lf 1695823) (lf 139104396091565) (lf 3506557)) (node (lf 128104447402149) (lf 16711885001) (lf 137454121795762) (lf 123156577386536)) (node (lf 3959857203) (lf 12986944728738332016672) (lf 3178765) (lf 125357748158536)))) (node (node (node (node (lf 4630618117) (lf 17047347326) (lf 4630618117) (lf 4630618117)) (lf 11585104751532957909034) (lf 15504007331) (lf 3227943)) (node (lf 46730922074117) (lf 12027628456416746422278) (lf 132506789159081) (lf 3473761)) (node (lf 55528894275619) (lf 114912724066449) (lf 110620845065368920025317422) (lf 17046683655)) (node (lf 59926403964941) (lf 68725718605853) (lf 16980599003) (lf 102266661453876))) (node (node (node (lf 40133852209157) (lf 16644866148) (lf 40133852209157) (lf 40133852209157)) (lf 1564735) (lf 1062977070778040516) (lf 3522869)) (node (lf 32437673631771) (lf 8560262142083443769480) (lf 9224444023324234498218) (lf 3359083)) (node (lf 99517413531813) (lf 46734814781461) (lf 1974385) (lf 2031640)) (node (lf 11745452199) (lf 123709890928797) (lf 139105000063196) (lf 13893058618))) (node (node (lf 9887797121270329483268) (lf 581699) (lf 1044962122311188646) (lf 3342663)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 59930162339885) (lf 3424627)) (node (lf 11745435815) (lf 1827015) (lf 1007699) (lf 16644276252)) (node (lf 16174686383) (lf 15101321435) (lf 3187075) (lf 15301640259))) (node (node (lf 10805715085) (lf 97926681079912863791333380) (lf 128108608659657) (lf 3227987)) (node (lf 15100813457) (lf 909391) (lf 130307497500845) (lf 3408255)) (node (lf 1044928033423917192) (lf 136904298930377) (lf 2040040) (lf 16644374568)) (node (lf 3959840787) (lf 123709890961569) (lf 3244303) (lf 138551887888456)))) (node (node (node (node (lf 10000343173) (lf 131955623329876) (lf 10000343173) (lf 10000343173)) (lf 1532085) (lf 59930162520101) (lf 3195179)) (node (lf 99516339626117) (lf 1646665) (lf 9150634525732254580904) (lf 3375461)) (node (lf 29139809902597) (lf 123709085524113) (lf 132507192090799) (lf 12080021528)) (node (lf 15906218155) (lf 68725987057741) (lf 17114816699) (lf 12080242740))) (node (node (node (lf 92918464454789) (lf 16644882534) (lf 92918464454789) (lf 92918464454789)) (lf 1432213954964602910) (lf 1062977070777794724) (lf 3522875)) (node (lf 10404368998033204142098) (lf 1695949) (lf 62129722712109) (lf 3211631)) (node (lf 125906229469349) (lf 12544182333624451366932) (lf 13577312604388730732592) (lf 94568469331996)) (node (lf 8781505959783715651750) (lf 139103053717661) (lf 14093884496544902529086) (lf 126456320278586))) (node (node (lf 918828892453707908) (lf 1630403) (lf 62129454243941) (lf 3457353)) (node (lf 6375596059) (lf 14027432133) (lf 139104396091627) (lf 3449251)) (node (lf 15503515811) (lf 53332287332377) (lf 679987) (lf 98967321215016)) (node (lf 16174686381) (lf 1144037465621479630) (lf 3326211) (lf 2031811))) (node (node (lf 14027071633) (lf 125908377215173) (lf 132506789404841) (lf 3424597)) (node (lf 87650737709102135901454371) (lf 1958095) (lf 8855504637150434525356) (lf 3539327)) (node (lf 32438747504683) (lf 6376087579) (lf 16712007896) (lf 102266124582956)) (node (lf 1466531) (lf 1013431976446263456) (lf 3490073) (lf 15033172047))))) (node (node (node (node (node (lf 1335429) (lf 16107044943) (lf 1335429) (lf 1335429)) (lf 12819259559) (lf 6778806307) (lf 3490077)) (node (lf 29138736029715) (lf 125908377182341) (lf 132506789388489) (lf 3211615)) (node (lf 8338730055520019054755) (lf 62128917192777) (lf 62129856929895) (lf 13422362631)) (node (lf 129204227498147) (lf 16846151899) (lf 8389615675) (lf 123156845821996))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 1482909) (lf 13134550210374361710628) (lf 3522861)) (node (lf 116560313417877) (lf 99135754527523827993837576) (lf 15906726115) (lf 3539301)) (node (lf 55528357404677) (lf 6107603027) (lf 131407411994799) (lf 647192)) (node (lf 4228259887) (lf 68725718491165) (lf 208915598884972) (lf 126455917625396))) (node (node (node (lf 109960827576452) (lf 139654083887216) (lf 109960827576452) (lf 109960827576452)) (lf 12819325103) (lf 108203214782563847118798918) (lf 3547567)) (node (lf 1286173) (lf 1925327) (lf 62129722662989) (lf 3441009)) (node (lf 6641602578041397330052) (lf 990910679573217428) (lf 1085498367650955440) (lf 109961632350236)) (node (lf 26941055115281) (lf 9298167940976408625308) (lf 140204578824415) (lf 13422362691))) (node (node (lf 1187857) (lf 55530505183301) (lf 57731273269289) (lf 3244363)) (node (lf 53328528793625) (lf 15906611405) (lf 132507057823949) (lf 3416479)) (node (lf 57727649128487) (lf 16711885013) (lf 1859795) (lf 11274936360)) (node (lf 16174686353) (lf 12986944728738600517712) (lf 3514795) (lf 13893173320)))) (node (node (node (node (lf 1089541) (lf 16912449615) (lf 1089541) (lf 1089541)) (lf 12752142502) (lf 15772459235) (lf 3522851)) (node (lf 29139004497941) (lf 8412670170696942895236) (lf 128108474212521) (lf 3375457)) (node (lf 55528088969251) (lf 101553310987325458780586000) (lf 62129856897071) (lf 15301640199)) (node (lf 1053944579064422562) (lf 53332555817045) (lf 8255135803) (lf 16644407340))) (node (node (node (lf 319495) (lf 139653010145376) (lf 319495) (lf 319495)) (lf 2072733) (lf 128108474425541) (lf 3424565)) (node (lf 2214797321) (lf 8560262142083443769540) (lf 16846282987) (lf 3457383)) (node (lf 99517145063587) (lf 14698586323) (lf 9372026984762365821102) (lf 15301640216)) (node (lf 7449600047) (lf 121510733455517) (lf 139105067180253) (lf 139650057355316))) (node (node (lf 24740957888517) (lf 1564833) (lf 128108608413863) (lf 3211591)) (node (lf 10478164982626875817996) (lf 1053962173398220994) (lf 62129722466349) (lf 3539313)) (node (lf 10846892702916925472774) (lf 14967054535) (lf 974931) (lf 125354795368476)) (node (lf 11215841098488869093392) (lf 69825498701855) (lf 140203706269886) (lf 14228676692))) (node (node (lf 5435957261) (lf 55531042086981) (lf 62129453998121) (lf 3260753)) (node (lf 10625473221738958618640) (lf 663631) (lf 132507057627309) (lf 3539325)) (node (lf 128104447402121) (lf 123709622493385) (lf 8523800679) (lf 125355600674856)) (node (lf 3557187619) (lf 12986944727638820388896) (lf 3244301) (lf 126457259802696)))) (node (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 11585104751532957909018) (lf 15772442787) (lf 3408169)) (node (lf 46732801155093) (lf 12027736546106338197510) (lf 136904835670185) (lf 3490145)) (node (lf 29140078370853) (lf 132506252353741) (lf 110621361574202983892762670) (lf 10469212184)) (node (lf 11068532859376786292772) (lf 53332555767885) (lf 16980598971) (lf 12080144436))) (node (node (node (lf 40134925950981) (lf 138553766936676) (lf 40134925950981) (lf 40134925950981)) (lf 69823216705583) (lf 1062977070778040484) (lf 3359035)) (node (lf 32437539397651) (lf 8560262142083443753096) (lf 1941613) (lf 3391851)) (node (lf 95119098552453) (lf 51132995510293) (lf 13577312605488510992464) (lf 16912449560)) (node (lf 16040452267) (lf 139103322218701) (lf 2089087) (lf 116560715481146))) (node (node (lf 95117487743109) (lf 680003) (lf 1071984270166769830) (lf 3375433)) (node (lf 2214846491) (lf 5436448781) (lf 68726792233005) (lf 3539315)) (node (lf 127005338443943) (lf 122060287918278) (lf 1007667) (lf 138548935098396)) (node (lf 11879686313) (lf 140202833862875) (lf 3195139) (lf 16107044931))) (node (node (lf 10805715081) (lf 117111747322053) (lf 128108608659625) (lf 3342675)) (node (lf 123156108116112) (lf 1712335) (lf 139104127393965) (lf 3441023)) (node (lf 1044931881915957384) (lf 1117015867454554312) (lf 2040024) (lf 138549740404776)) (node (lf 1482931) (lf 123709890896033) (lf 3293455) (lf 139651399532616)))) (node (node (node (node (lf 11074084997) (lf 16644735060) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 59930162274341) (lf 3244331)) (node (lf 117108525670533) (lf 40136939708425) (lf 1925227) (lf 3391845)) (node (lf 55528894308389) (lf 132505178546321) (lf 140203907735783) (lf 12482723864)) (node (lf 15906250925) (lf 53332555702301) (lf 16846250171) (lf 13893009460))) (node (node (node (lf 110510650499205) (lf 138553901154406) (lf 110510650499205) (lf 110510650499205)) (lf 1564859) (lf 1892455) (lf 3211583)) (node (lf 10404369013426501148690) (lf 1679555) (lf 68726792478821) (lf 3285391)) (node (lf 125905424130181) (lf 12544200348022960848916) (lf 132507192107241) (lf 98966515908636)) (node (lf 1450033) (lf 8265136760400524181660) (lf 14093884496544902398014) (lf 131953878499386))) (node (node (lf 385055) (lf 1728707) (lf 57731273498697) (lf 3490121)) (node (lf 6375858207) (lf 14832771277) (lf 132507057873069) (lf 3187075)) (node (lf 15503581351) (lf 48933972287513) (lf 13651140118577370775602) (lf 102265856147496)) (node (lf 132503030833297) (lf 1843297) (lf 3350935) (lf 16912449603))) (node (node (lf 14027202705) (lf 117111478853765) (lf 136904835915977) (lf 3473749)) (node (lf 11208532131) (lf 1712209) (lf 9298240007368015970476) (lf 196615)) (node (lf 32438613270563) (lf 104576584825608357357961242) (lf 2056315) (lf 13087637548)) (node (lf 1482805) (lf 1013430876934635680) (lf 3522841) (lf 15034081376))))) (node (node (node (node (node (lf 1597573) (lf 16107823216) (lf 1597573) (lf 1597573)) (lf 1564851) (lf 7181492323) (lf 3522845)) (node (lf 46730922074131) (lf 8412670172896167502018) (lf 132506789388457) (lf 3244383)) (node (lf 1351717) (lf 53331750363153) (lf 69826572574827) (lf 1695751)) (node (lf 1053937981860438178) (lf 14967070875) (lf 8523833435) (lf 125355869110316))) (node (node (node (lf 13221666949) (lf 131956428636256) (lf 13221666949) (lf 13221666949)) (lf 2072757) (lf 13134568224772871192612) (lf 3178801)) (node (lf 2214797333) (lf 99135754527527676485877768) (lf 16846266603) (lf 3359079)) (node (lf 55528894275589) (lf 5704933395) (lf 140203773452463) (lf 1695768)) (node (lf 7449485359) (lf 123709890978005) (lf 208915598884956) (lf 131953475846196))) (node (node (node (lf 109962438189188) (lf 16913465468) (lf 109962438189188) (lf 109962438189188)) (lf 17114325179) (lf 108203214782563847118798886) (lf 3178821)) (node (lf 15944730714125) (lf 1794243) (lf 62129722662957) (lf 3457393)) (node (lf 8412526040113556504708) (lf 972894631594852500) (lf 1085497268139327664) (lf 13892812828)) (node (lf 62125695672361) (lf 1826911) (lf 140204511707358) (lf 13423370312))) (node (node (lf 1140957193) (lf 55531042054213) (lf 62129454227529) (lf 3293515)) (node (lf 53328528777241) (lf 15906480269) (lf 132507057823917) (lf 3441021)) (node (lf 89464347790445215167578120) (lf 15101272265) (lf 1859763) (lf 13892911144)) (node (lf 8855234388183685070992) (lf 12986944728738600517664) (lf 3522821) (lf 116561655005256)))) (node (node (node (node (lf 872488965) (lf 16913129596) (lf 872488965) (lf 872488965)) (lf 3557105689) (lf 15369789603) (lf 3178789)) (node (lf 46731190542357) (lf 8412670172895966150788) (lf 136905372803273) (lf 3408225)) (node (lf 29140078338083) (lf 101553901283135817486237712) (lf 69826572574767) (lf 16107044871)) (node (lf 1417261) (lf 68725718605909) (lf 17114833147) (lf 138550008840236))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 16979959965) (lf 130307497681061) (lf 3473717)) (node (lf 10330573015638421438472) (lf 7969930299079227113608) (lf 16040943787) (lf 3506535)) (node (lf 125905424130211) (lf 1794259) (lf 9372026984762097385646) (lf 15435874328)) (node (lf 11879702695) (lf 123709890928845) (lf 16980599021) (lf 13087752250))) (node (node (lf 42334217805837) (lf 12752126112) (lf 1071984270166999238) (lf 3227975)) (node (lf 10478164982626875768844) (lf 1679437) (lf 68726792429645) (lf 3359091)) (node (lf 11342766243) (lf 1827033) (lf 974899) (lf 126454307012636)) (node (lf 11879702697) (lf 12913153249393756454942) (lf 1148555359906676926) (lf 15033172035))) (node (node (lf 5436219409) (lf 55531042021381) (lf 132506789404901) (lf 3293521)) (node (lf 10805813393) (lf 647239) (lf 139104127590605) (lf 3359103)) (node (lf 792726454291169416) (lf 136904298930389) (lf 205617131085926) (lf 126455112319016)) (node (lf 3557187603) (lf 123710025212065) (lf 3162383) (lf 131954818023496)))) (node (node (node (node (lf 78582687194285503361908741) (lf 125358553464916) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11585104749883086422042) (lf 8634112179769926238370) (lf 3424553)) (node (lf 46732801187861) (lf 15503794375) (lf 9150666052579048063176) (lf 3514795)) (node (lf 24741763391493) (lf 132505178579089) (lf 132507192090855) (lf 11274616856)) (node (lf 11068532857727317475340) (lf 68725987057749) (lf 17114816747) (lf 13087703092))) (node (node (node (lf 40133852274697) (lf 139653278580836) (lf 40133852274697) (lf 40133852274697)) (lf 69823216705567) (lf 1044961022799544484) (lf 3391803)) (node (lf 50031738724379) (lf 745549) (lf 62129722712165) (lf 3457387)) (node (lf 125905692598437) (lf 12544200349672429731908) (lf 13577312605488510992432) (lf 17046683672)) (node (lf 16040452263) (lf 139103053717709) (lf 69826438225983) (lf 123157785346106))) (node (node (lf 112709673787525) (lf 811075) (lf 1071983720075411622) (lf 3408201)) (node (lf 6375612447) (lf 7315497029) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 15503532199) (lf 1777753) (lf 811091) (lf 139648446742556)) (node (lf 97318390276241) (lf 17114603743) (lf 3227907) (lf 16107724912))) (node (node (lf 11879456905) (lf 125907840344261) (lf 136905372803303) (lf 3375445)) (node (lf 1335331) (lf 1695943) (lf 9298240007368016167116) (lf 3473791)) (node (lf 1044931881915941000) (lf 6376104027) (lf 16712007896) (lf 139649252048936)) (node (lf 12148170915) (lf 1013431976714764496) (lf 3326223) (lf 14227767375)))) (node (node (node (node (lf 13221568645) (lf 138552693194836) (lf 13221568645) (lf 13221568645)) (lf 1532061) (lf 13134568226422340206660) (lf 3309867)) (node (lf 117110136283269) (lf 44535120453641) (lf 7449960491) (lf 3424613)) (node (lf 55528088969221) (lf 132506252353681) (lf 132507192058031) (lf 548888)) (node (lf 15906218149) (lf 68725987057693) (lf 9372081034554964132026) (lf 116560312827956))) (node (node (node (lf 110512261111941) (lf 139653412798566) (lf 110512261111941) (lf 110512261111941)) (lf 1564847) (lf 65428391780423) (lf 3309887)) (node (lf 12483526811) (lf 1794253) (lf 59930565189677) (lf 3342703)) (node (lf 125906229502117) (lf 12544200349672429617172) (lf 1085498367919587536) (lf 102265050841116)) (node (lf 26941189365801) (lf 9298167940976811344028) (lf 14093884496544365527102) (lf 16644522042))) (node (node (lf 9961593105864873607174) (lf 1859779) (lf 57731273498665) (lf 3539273)) (node (lf 1318945) (lf 15906513101) (lf 139104127639781) (lf 3219847)) (node (lf 1035923583082487970) (lf 53332287234073) (lf 2056419) (lf 11274838056)) (node (lf 11879653521) (lf 53332690051153) (lf 3449251) (lf 16913031292))) (node (node (lf 7674638256168252833928) (lf 125907571875973) (lf 136904835915945) (lf 3490133)) (node (lf 12013838499) (lf 53331750395977) (lf 9298226494919463764140) (lf 10469212167)) (node (lf 58827831877675) (lf 14967087323) (lf 8523849851) (lf 109962706092076)) (node (lf 3557072917) (lf 1859683) (lf 3244315) (lf 15301640271))))) (node (node (node (node (node (lf 1597603) (lf 2031695) (lf 1597603) (lf 1597603)) (lf 1466535) (lf 6913024035) (lf 3211553)) (node (lf 46732801122323) (lf 7822338331541218279556) (lf 136904835899593) (lf 3318163)) (node (lf 24741763391523) (lf 62127843385361) (lf 62129856929839) (lf 14227767303)) (node (lf 1053944579064430763) (lf 9224371956933029675162) (lf 8523833403) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 16644833376) (lf 13221798021) (lf 13221798021)) (lf 1417373) (lf 13134568226422339960868) (lf 3375413)) (node (lf 1677893641) (lf 99135754527527676485861384) (lf 15906726059) (lf 3408231)) (node (lf 88255274378863047984037892) (lf 12470404363979179180050) (lf 9372026984762366017742) (lf 14227767320)) (node (lf 7449468971) (lf 139103322218715) (lf 1711436586065690716) (lf 16644472884))) (node (node (node (lf 1155085) (lf 17047683198) (lf 1155085) (lf 1155085)) (lf 17114325167) (lf 108202919607636519910162470) (lf 3227973)) (node (lf 10477894764999764770828) (lf 1925315) (lf 68727060930637) (lf 3482023)) (node (lf 1368103) (lf 990909030104334484) (lf 1007735) (lf 116558702215196)) (node (lf 62125695672337) (lf 69825498701915) (lf 140204511707326) (lf 1695811))) (node (node (lf 2214731789) (lf 46734143692805) (lf 62129454227497) (lf 3342667)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 139104396091597) (lf 3473789)) (node (lf 92919941079177) (lf 16711950553) (lf 1728691) (lf 116559507521576)) (node (lf 1466419) (lf 12986944728738600452128) (lf 3547567) (lf 123158724870216)))) (node (node (node (node (lf 1409392645) (lf 17046683727) (lf 1409392645) (lf 1409392645)) (lf 1531963) (lf 15772475619) (lf 3211559)) (node (lf 29138736029701) (lf 1630279) (lf 136905372803241) (lf 3440993)) (node (lf 55528357404707) (lf 123709085556937) (lf 69826438324327) (lf 2031623)) (node (lf 26941055131685) (lf 51133398294557) (lf 16980599019) (lf 139649520484396))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 1135009372759752860) (lf 130307766132901) (lf 3506485)) (node (lf 1269787) (lf 8560226109437932765320) (lf 16846250155) (lf 3539303)) (node (lf 125906229436579) (lf 1744981) (lf 9372022478413690945710) (lf 16107044888)) (node (lf 16040468655) (lf 139103322218709) (lf 16980484317) (lf 109963645616186))) (node (node (lf 9887797112474236461060) (lf 565315) (lf 1071984270166999206) (lf 3260743)) (node (lf 10805813397) (lf 5436448837) (lf 68726792429613) (lf 3391859)) (node (lf 127004935774371) (lf 1777863) (lf 1007715) (lf 131951865233436)) (node (lf 132503030849705) (lf 12913288357382577569822) (lf 3162371) (lf 15033983072))) (node (node (lf 9731940489) (lf 97926090784102505085681668) (lf 136904835916005) (lf 3342673)) (node (lf 15100813469) (lf 778319) (lf 139104127590573) (lf 3383707)) (node (lf 1044931881915957412) (lf 136903762026697) (lf 16712007896) (lf 131952670539816)) (node (lf 3959840803) (lf 123709890961617) (lf 3211535) (lf 16644636744)))) (node (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (lf 9224227823600260169882) (lf 1876069) (lf 3522857)) (node (lf 46732801122309) (lf 1035941177416278210) (lf 8855486620552901755048) (lf 3539297)) (node (lf 55528357437477) (lf 132506252353737) (lf 140203907735787) (lf 11543085080)) (node (lf 11068532859376786243596) (lf 53332555767837) (lf 17114816731) (lf 109963242962996))) (node (node (node (lf 40134926082057) (lf 131956831289446) (lf 40134926082057) (lf 40134926082057)) (lf 1432179320012783646) (lf 1062975421309026468) (lf 3440955)) (node (lf 50029859659795) (lf 12175328519692063703106) (lf 68727060930667) (lf 3309933)) (node (lf 99517145063557) (lf 12544200349672429731860) (lf 13577312605488242360368) (lf 92369446043676)) (node (lf 16040583343) (lf 121510330736797) (lf 14093884496544902529118) (lf 125356808634426))) (node (node (lf 112711552868493) (lf 1614019) (lf 1908841) (lf 3424585)) (node (lf 4228112411) (lf 5167947789) (lf 132507057873125) (lf 3277175)) (node (lf 11745419427) (lf 53332287332425) (lf 811059) (lf 94569274638376)) (node (lf 132503030833321) (lf 17114587355) (lf 3252619) (lf 2031683))) (node (node (lf 14026940553) (lf 112713432342661) (lf 132506789404873) (lf 3391829)) (node (lf 2617548835) (lf 1827023) (lf 9298240007368016167084) (lf 3506559)) (node (lf 1400875) (lf 6241869907) (lf 16712007896) (lf 98967589650476)) (node (lf 1532083) (lf 1013431976714698912) (lf 3473689) (lf 14228774996)))) (node (node (node (node (lf 10000375941) (lf 139652204838996) (lf 10000375941) (lf 10000375941)) (lf 2072763) (lf 13134568226422340206628) (lf 3326251)) (node (lf 98966516703364) (lf 99135754527527676485877828) (lf 109412288176133265261609002) (lf 3457381)) (node (lf 29140078338053) (lf 8855446076609906966728) (lf 140203907735727) (lf 1597464)) (node (lf 8707655931444491223180) (lf 68725718556749) (lf 2072701) (lf 123157382692916))) (node (node (node (lf 110512261177481) (lf 16644964464) (lf 110512261177481) (lf 110512261177481)) (lf 2089151) (lf 61029808136231) (lf 3326271)) (node (lf 14631010459) (lf 1925325) (lf 68726792478765) (lf 3375473)) (node (lf 125905692565637) (lf 119311307415701) (lf 1085498367919587504) (lf 10469531676)) (node (lf 62125695688749) (lf 9298167940976811278492) (lf 14093884494345342271550) (lf 138550948364346))) (node (node (lf 1433745) (lf 1613893) (lf 62129454243913) (lf 3162443)) (node (lf 18144022470681) (lf 14832738501) (lf 139104127639725) (lf 3375485)) (node (lf 1384489) (lf 15101272277) (lf 2056403) (lf 13087604776)) (node (lf 16174686377) (lf 53332690051105) (lf 3482023) (lf 17047249022))) (node (node (lf 1220629) (lf 125908377247941) (lf 128108608430249) (lf 3539285)) (node (lf 15235063971) (lf 62127843418185) (lf 9298240007367613317292) (lf 11274616839)) (node (lf 10994736874783114616866) (lf 14832853203) (lf 8389615723) (lf 13892943916)) (node (lf 1387137825643986964) (lf 6913040483) (lf 3277083) (lf 15302516836))))))
set_option maxRecDepth 524288 in
private def p2446642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52000c5d9000125d64b9897491fb001447e492f875a24ba4b4c49112d125661958958829700ac0a5432784a60c9a186c2eb061909c612782708a230bc4288451385e2144a1e7c2ef079d0f3617783cc84df093c1374293805a0a4a148c02d05210c2e175830a92db0be44b6428784ae0a1a18fc2f3063d14a617c852887b30bdc1ec428584ae0a12144c25705110a2e12b828a8a4f0be4293452b85f214aa296c2f90a59105612e84148a5f0be4297429784b20a5a4b5c1b312d52686284899f87fe11124cec94d0b49266e14a844c82a7054c0dc45d38ba600024ccc03902d9265e13282a28c730f142e646338c8618e2306c6ef0c65173e2068102824f000409385cf0db61832366c6ef0d9926560c1810293270f141a94991895617240a8898f8ac2082a4c6c13302d925264a485a493171c5408d872a93130cc419a49878a42171a4c2c57d0b4925fe275854092eb25d44bf428d84ae0a32352c6ef0d490f0606183c086631554198842293070be417a845293030544105497f8a86151417184a1059525f61bf837d06a525ee16f82db055525e611e806092ef0484089876a92eb095c12c82aa9157077445544ab8b96172417c85610956082c0aa852892e70be41798542915f08fc126467d8cfa22bc2d44971899e1324417496f860614e21e1c40908990ef61e182bd077923c601e88f092db1024205852e92d712b40c2496983c2259e01f817292cb07a40ff49638dca16824b0c6db0b9e0002323c6d50c8d257e1dc8329068d25762c1895b873a1692333c667056d25661d4838685530074154804292af00bc082816c92ab154c2ab85a712a71a7c20f4951916210724a7c395066d25362a8833691ef099447b494b8b4e252646c8336928f0d9c2b94941891e12244a08842928b168c4a1c8870a7125062608834927f122421a48518396214402e49378d3e1072493c0e507d522e62d0869f91721a7a42dc35d124d17e645785f88bf713042d145e78bce17ea3efc36d0ae50cfe2c688471022163c3ef85df103e216c2af8937067e24f61b18342867f0cfc2b945ef8bde017249dc933083d24e61068734926f16343ef88110bbe207c423858f10b6157c1b18340926b0ffc221493390be07fa498c231049924be2af83fb05b20d022b7c47b0add24b624989169257055410545df844a177a494c3690ae5185636c8614924f0c0c1f546638cc60ada492c69b0c2523de1ff841c8bbf16342c987c10f5607a442389250fe61cd410680930eea15c4244883504ca23dc34f85df0c5a07fc090890a91ef122441a822911ed24962c685710926248e39a8921841a1dd248fc26508ca109a48ec09512370e5c48a48f78f1e048422b88f7084613141ff884308ea20f248cc4230aaa0ce248bc3690add24561ab82650679244e2448570922315742458432921f11cc219490d81260ce2485c2290f1d24260ef8544920f12442a24905829a082a481c1b10202062a480c6950bf118ae13e84348bbb18ac31685dd0bbe1b9434f88ff8b4e153c20f48fd91da04ec0b88433086a0b8400e828691f711ac18182a491f3102414a847108a123de22b841d084e0ffc090811b0f0e11f43ab48f5883e153c2d148f3890215c2478c13b02e123be13f834091db04ec141843491d70f441968352839f073c03048e989ae239e205843091cb08fc226855d0b8d197e28d88b483a3078c0e880608ba3174432f82b691c70c2429c48e18afa168a46fc1e903fe21b42d145bf828e055441c83ff0ad611122dec5bf0a8e16f246ec5870421236e2a685530b75236637286798db219e246bc1d311a1235628485328cc3103421946038cc20ada2f1c5e30c05234e1ea85c891a304a40b648cf8dda1b7a466c24100c1232e1ca83ea91930ffc459487990f207fa463c4e1086523161c485b091870b8416f85b0918316342d8464f8d76193a45fc599042d22f62be84cf0b4522ee2c185a48c43065c31085a291731b1c37348b784f210d245ac23f0b8d22ce42f842291631a7c363867a915f1a5437448ad839a05440b946058bce1812310c6e70d8e1882455c1cd00c122a629c8427114f1b0434dc6e30d3522960ba817301f60512451c39d019922861d085a691130a54228467787d6222433b489f83a6077c3c4489d826a05b230cc6dd0c311f2e3e580088d3b1b6434e47ad8f5a002244dc1df0a8515e62448578913316dc376868a912f142c281889580ba0adc2f786dd0cc1224e1b1857291230ec41a1488f875e0d0a446c46f0ae11a4e34a869291170f94370c6e111131b8c346488790d21b02442c5350b6e220e37686be8d531b6435446ed8dde1bb2352c6a508892206194856890ff0d8c2ba487d865615a2318c5e70c6121ee194835290f321ac317487787421692366c6cd0ab521d608284328beb19442edc05d0bb617d2439c39d07c921c6076806090df03c4030486d90aa1b92435c5e30cf921a637186e090cf1a64432c6ef0d49218e247857090c30334064804b016602c42f5c00100ba174c36e85ee8baf03340648051016617ac2eac0010bae175242fc62d10bb1b1c34f485b87520ed416548598dc619da42bc001056e175436a866290ab177431548538b06168a314c6e30c5121462f686db0c49213e3d787b70f66099419a42c7858e0022426c30107360faa425c2790681) (ReplayFast.packedGroup 6 0x135415b86b68173085410880d70171280e11182210e711a0626385a0827b050409e812f0d01280617582ef07c5042e201810a93ff140c22149fd881a09724fdc40d086d0f864eb83e10986180a4fcc1f3047e082a4fbc4c3096a106c3338001064a021419c49f5901a001c00286b493e713842d844f389d213cc4f8c805000e001400449ef828e1112085c10b083d27b606180a081cf039c1f545078ba617542f785070cc527ae1c583e485a30bac1788536859f0b44167833c93d3096c12e856893cf0c041c983e293a7174c307438f864602d41c789d306f527864e983cc93bf094c127833893a70c8c1ba833693a30c8c1c583c706f5273612982550d99269e2c383cb13a525de085840306621b32464c587046614342dc43e193ae109c1358602831f0f843b9818f0ee1011e066833d008e097c01446878eca1a1a0c7c75b031e08943ac47d987961b6a0c7c767031e1c52343c005000e1a1a0c7c1e9012615c422b82290eae063c3b788f3091a11d43b589770ec21db42efc265119207fa0c7c573031e0d9c3b4458984ca27340ff418f83d215cc114875706d21d841aa80930eba1bfc3b183030bbe06ec0df824d045608c411f87370eea0e5c07283eb0b121a2c0ff860d031e23722efc1e90ae215cc114875706d21d84181853106aa115c04987d90d9618c40ff8977111a1db44d385df0ee9269e2848997124b08ac39b47d98a7214dc25984c50b621dac19f888d0a121db21f0c9a7103a1ccc4228925108208343d487d90ae223cc2b98457091a11d441983550fe220ec4f18265006e0ffc21186a30d42179c32d886b054e0cf41b3882907c202b248bc48d122d24964ef881d0ae2115c2b981f30e6627844e88849047e093410581ad028e0884111878d06d21fc401b8925106622340ae8003025e0284100492593c6131448f892502c927860e289e093a31f642b983550ae2115c4e88833111a088c243883b0ea61fc428489e5132f03941cb8303132d27464f189d113cb0d9c41449d186aa115c1b487f1006e099418182a70caa216434d89d093c7045c4f0c2210f19277e399820d0f512776235896e934f269c398822513b708343d349d98a1215ac2db49d7896a100420f49d586460e2c19b49d3846a16ea442c4610a1222124e2c141025e1ac24d3c9a70e4e0894106879c934f269c10689c48ba317442f449d186b61f724e7c3690fd91bbe00286ee939b18bc435890c899712e426549c5934e271411287a5045223cc11587770ae615c43d0873b022e0d5422b848d08ea02343cb87a304ca0ffc21186a110d60cf41cb83670f3d272e34d8654939319ec42e8422938f1a8c21149c5934e08942b9822b0e7602341aa836706d21e7c3cb80e5072e270e01b830307d61a5c4e0c5e7015926fe1b487ae937b13b426e87c58f361f124d7c9af040126ee08b841e9373128429449b7914e14d24dac3d906a5265e4cb853693670d640468397066d26c6204846f086526be00180a0935b161c4ac49ab890e245a4d4c44d08a206d429549a78e36268c0f482290e2e15cc2b8811306ce0da422b87290e4226a4395826511521cbc23a872d07fe108c4d386a2915307142628303115126a62b8845704521c5c0898481111a1cbc39681c5060626a439a85df8bbe08fc2d885c7049a13740d7c1af0a5126a60f485090a6e1b2c4d3c63103fe02541158712934b099421149a3844a1c62182c30505fa1f3a4cbc6c90d260faa4acc56b0a1216e246fc6570d8522fe1ff84488fbb11a413289188fb302343eac2230ea5132e26587ce8dc7001437147cf878e0f2c44a41c382f6101c2f64049838601240cb47c9864a0cda3e2c007000a1aaa2c4c62f0bc6189c30680c9019a02c405a8049009a176c430866702f61624108409981321ac23cac4c5123d1dee23d89168bef19642fb475f88d2265a3a0c4750ae11c7e1b487f08ddf001c34a46e3800e1ac22f5c1790bd51b76133833c8db70bb42fa82508db310d421982e1050d1b5e3b1875d0bd51b5620585688da707dc12288be83d707ac0f685d48da30b8c17083468d9f1dac260876e8d8f157c1a246c58ace0d1a165c58311bd0a5e2c8895885270bd414b425185da0942148c2ed052109461288292852309441484007800e0b2a002c005059500263ea80088d771f3c00446b58fba0022359c71f00111ac63ec80088d571e5400446958e820022343c75f00111a063bd80088cdb1f1400446418f920022162c2c50011096612c800884b7096c00442bb8576002212bc2570011097612e800880031904000463f8c8218fa30fc6410c3d0ade34382b680bb1a1c02e46018d0e1802335c6870cd9193635d866a864f1b5419346118daa1842321c6d50c99180e36e86028ba71b742e945e58db6179207cc64301f1005632180148c2f190c30b46238c86188a332c6d90cc9195e36c86568c171b8c30545f38dc617ca31ac6e30c69176634a85d88cb71a5432d46098d8e1822339c6c70d8919c636386aa8cb31b1c32c449f8dde127a1bdc6ef06f517b637785ec8adb1b5c2b6455b8da6156a332c6d10ab5182e367855a893f1ac424f46098d6a127a2f9c6b3093d0dee340837a864f19c419345f18ce60c9a15bc665056d03e630580f88bdb182407c405d8be601722f2c5ed00b917862f8805c802b179400a45d98bc2)) (q (ReplayFast.packedGroup 6 0xe844a4463d89822ad4350869d0c0321ac372894c83db13043dd8ab4834714242b5857d01ca0e742d286df0dd61bb4318860512b216dc0ff80c90346036c1e381ed017608dc300863c957b156455d4a9f953e259235ac20b03f21ad255dca9f03fd21e643c89b2957308fc105824d02a221c255bc2410a3e171a55ac4c115670ffc22c841e956312cc2a24aad898215f455649a18ad62682557c14d0d692ab62d08aa58ad62a92555c2f905ee1712554c0dd015917e62fc80ac954f12842974aa58a121b7c4328aa387fe11642224aa1807e05d2447c35f111d112e2258292851b00741464a9f8c5e215443586e513392a760fc8258953708343b4407582de01d40b84a99812a022c393495b8afa256a229c155069e114a3a2c409027604b412c84508ddf1d143774a9788fa15d254ac32906be0ebc51d44dd9012137427686e289cf202427384d90dc525364a685a093ef0ce42aa841c8837106c4fb8323067128162008a04952714242224a8d8e7a1ef24a9c95311791eb61c887ac8c8b2584322826e8a4b149412085c6951306940d0844494ef04442ea4a198236109a4e5c515081e266a4e4c1df02dd26fe28a840f089d24f62a885a691bf0ca449e484f81ba09323dfc4b70f9d1eee34f88e087cb0d641ca83e48f6b14e446f82a68f5f10744e5829e8f5b16042d247918afa168444388d48eb711bc2ba473d8e362a4c42787910e7a23cc3db857108ea1ee41ff848d0f5e218c3ad84570ae627243df83630f662a241ca89150cf621745168a188e7b15cc4df884f0f221eec3d6875b151a1de40e282230e7a29dc2b884570ae627243df8a950f660db43da8303073a250a54aca770ae2115c4e487bf0742250c1818a93928e1ed2546c84f04421e4253bc84f14ee1e42545c1c512851eb6427879114ae1ee42b884930f5e244c3db89c90f7e130422b88930f6623dc350886b04ca15cc3d68a92909f213c44987b2909f213c3db89131515250e4a185a8909f15cc4df89c90f7e2a343dd84c10ae60d5413283670e361ed4049884f0aa2287a427c26508ca0a642608417065e0e54427867b0cf22174372841d0a9e1682546c71b151a15c2549c35513921efc19e839515252a362478a8c95270d9c3da4a91847e2a3e1a685c8951b08343ad4a8b8eb6083438d4a898126023451c8790950f118428585369507124c541457f896e15fc2d14a8584f210e2541c36f0ae92a0628685051129222e44585a48dc31b842d24a7f803a009c0b84a7d891204d40b74a7b8606117c46a4a7981ca21ca53bc9c90f7e132450cc2210ef1114e23e84528f5b1eb403f8a1a94232864153497786060e542be85a10dca1b9c37486790ce61a4c2998a1307d6143428280a501c625da053c4c104ca119450f80a7142129d62608465128929ce37085a894e3168437083e2926b11642b585091269268622c89a094df1a7c2d44a6d8a1228da2adc55b0d9a18c433a86df03fe0cec20d85a694d70c0c1f449b193620a1e1438430809f17942f4804e94d30d3c2284a67853e110c432865294cb0ca41a044c386060ffc261826311aa229c20e4a638f9e1b6c131829e94c300bc1524a5f8de21bdc37a869b0cb619cc21182a70a6e041401781bb02d92976207856894b716142db4a598aaa1092143c027050d295e23e857094ab0c0c235853694a7131429a456f86de15ba4e4c71b11261ecc4e4875b041a294a4e4c57109121edc24987af04ca11f43dc83ff08ae251c3da8a55044a1e4411582290e7a1de41cb81211392245252ac09314a708943c84a5186c2212a527c02504b91eb609b812b0f59293620484509497159c1a14a498b1e15a2523c3610689231e24288c6948b124c2ba4a4386c621ea520c54b064a11242e9864b052128fe1328469122a22c42134185836204040c241cf83c2073a51ec1470462278e0f9820a8e3f251c38f85728beb17d414849c3888a15544d9471f9052278c1cb80e5011a270c38f8772938721041ac849309121fc441983030cee28f238fc9e3072e0394046871f10820d644e149e3872e023422b886308ea1234240877310761fc441983ff122a099433d820d10ba1ea44f18422947b245438f4a3b86820d0c4bfc0250511182e25e860a862b07e412b41db83b60c544bf47d98afa0e543ec4a3984461cf251bc8e1146b221c29a4a33945a133c518c85d0dce168a517c5a3110e14ca4bbc357067a2754130889486630d5c1ca85a50dca1a7433c86df04ca11a448a8a2b14160cd426684bb0ab2152c19283310cce25dc08e8000941b02341d08a0d10ed28b626789ba945709942348a29883a155419a4a0b86460e3450585a4944f13240e289449107070446488830a6d226644c83e2944b089c3a44a238e76089c3bb4a21928e208a50fc359072a287650685a0943707cc1004a198cb219ea50bc8770dc223ea50ac1f50d61284e1ac830901d2232a06fc0b101be032247dc35b0606039446548978a7214d41848301112d1f66181846b0b421b9437386e90cae19cc34988fb0a7214cc1f181c1039214243ec4a11872a0c0c2d082a70cae1b92507c359129d283637286790679282e37286790669282619283388c1710044dd41f183e20c9430548778b0621da503c5170b2a1712502c6630806175235bc41102b2113a26ac69b10b209b408e891881af) (ReplayFast.packedGroup 6 0x19ec33c865910ba19cc34788d50a6e06ec0d087b50ffa1f1c07180e501d217943a586250456072c26488328f8f232c1f58833072e1f2a3dac3ff04ca0a9c4ab842288371b0436188590d36195c20d81fc8d5b0f7c05646a580de1efc3e3891308be0c0c1ae82990d5a1ffc45586a48d5b10ec14c829308be0c0c52787b48d4b0f6c2d98b010a1215ac40a809310ce15442aa84450d5a1aa434986f30b7208c412680dd11961a943e84867941e26cc3e8c8330f9708ac3a547c780de117c284856b03460c0c1ae829907b616cc33a867b0cf2219437686730d1e2a8c22288d50a6e0ff42a784b3037616e411889050416158458087c7102a093406e88cb07d6231441947c7891223f412b84308d4b0e5c4d983eb0aaa1a9434541a3922601bc583845f0a1215ac0d1814706060d7414c83db0b661f1c419822b16021d2c40a80e5072e0fac345868d10ca21644e147c7960e068c0aa806f05320a4c0a387bf0f6b1194181835d05320f6c2d9856b0a122c0c55186a70d5a219442c869b0cb61a4c35f88d508361ed40728b01103a08ac3a347b594d60f14521870b903a1c16114878088370ffc232809304ca277c53382a7123200b417680310222106a320cad300c10ba61818817102a117c52741a3834615f4037829902a20c0c1ae83db0b66287c5838b010ad6142452788150ffe1f4438587fd072a2b244bb8899096e131c264878500c2018c3e7823304361cf20d1c7bf00de05341ae8489143e2c1c43f81a305d21c143e387f712ee190425984c902761dfc21c81d30f69068e284848910fe15f40a6815106060d7445681a303d228bc25987cb09122aec4338874834714242448151115a21fc0a6835d0e7a087434a87cb04ae09740458997086a04140d148ad82762b12441c8ad02a20734441801b02dd2c1e52b806f05320f6c2d98b01102e2c1c489882c960f0c0c1ae80a70cee20ec115874c960713141f088a711a9293e284857d098228ba4d8c39d0dc20faa4d4c87f069e102422689a9057e12844d84a1f88ae15c2441c05f008622b2433c06110ce04ec12e486793a609720b8c075008605c23dfc7bf0f4201bc3c9875906060d7414c83db0b662c043ce80a70cee24ec3d4424383ee0544121820a8f7f1e4c48987588f6b00740ba47938ae2219c3c987bf0ae51e4e433820d00de00dc1ae846f0ae61e8c3c987b5110607dc39e4793839207043c947d98682293c1a147938afa1c043c98799060615ac28488930f3a0e543ec8899096e131c3e7488390ce0834037846b06060d743da873d0476082c0a387bf08de1e8c2b5850914aa1afc36086c91126219442c86930f3a11144658555014a253a3dfc20d00de1e840538aca8f6b11ac01b835d0f7e1e8c44687a109821ed23dfc7010f261e64235803706060d742b5850914aa220c35f86c30d92224c37686570d261e7457a82a704c2284c3df87d890cf083403787a9143e1e8c44687a10ae611ac01b835d160e219c3dac30316061ed2583c4c50cd92c163618657054e2c0e1328acb86c61e7250fc8930f3a1424235835d10ce265c49dc22b0e75219e0e2866d84521dda037c06f125207c231ec20b0ace0d4a0f8c761041a1e5a037c3db0b6624b43cb806f0fe207c458087e487c304842628ab283e308ac3a1857109121fa423e87eb07fe14242b5857306aa115c3e187030fc2024c1cb81f104520f843be8147024213145518867083d0f862b884890fd211f43f583ff08ae082c0f382290efa0484262893a83e30ffc2b5823104761cf42c389ad0de21bd442c869b03e219c419e89d5126a09b4148864b0ba604441f0406f94ae24b42d983db16021f9404983590f861c0c0af87eb0c7a1fa4244866d099201bc3be814d03a629f2336c3950afa1f8c50f85a104be1b7c376895904622414336813b086a15941058151158b01844e9c1dd007205d231ec509072a15f422c84c1155a18f456581a101ee0494562814b064a274a580c87f06520d8c244847d052625fe52189b5057a0df446f897f068101be25984c109921fa43be848903a604d453e8175086610e40a8801d0086102c0378aff833e086c0c54acd81d22a02564c57d12b21bc44348ac894bf0ffc37a8a5f0ce22b32053c35d0afa029a33bc0e5072e19dc57ec08d1235233e46789ac95f722c448f48bf88b622fa57cc45b07fe2692229c4530ae92bde131826910ad2bd62be85b6951f218c5474a1184ca0c0c508891495e700740b64af18a622a3a577c4c5024224cc5594aed8e3e2072547c23f0ae62bb411f8adb0ac22a3a576c4ab15d70d342b94ae9833e08ba514c5a70dca19e434e8a2895cf04840ff41fd88ca099433c869d03fa27da572c5470b4507f60fe891e95c708a438b4ae191261c9a12dc25b0ace080212dc12b026e096a56fc3b707560012537c3450686097c1c48a6f08390a261a2834305be0a2256ec30306ba29ce072839d14e60faa56dc151048e082a56cc4c114622ad256bc16f003605ca56ac4a90ad12b4e0ea8039026605d2482c1f912092af655e8948955f0d640f48aba8d6b2abc35a4abb81260e5455d4ad1841605cc567c03f12f12b360a38aa2959713041ca8535110e1682564c57d072a1692563c03d027605d2562c39503fa16a446c894e95870b842a24ac1898228da33ec08d074219f419b4abf811a))) (q (q (ReplayFast.packedGroup 6 0x97c21b420f9012122c030820783ba2a82010c18f006a276c3b88183106214c42d982050312053401081cb82761ac2010c03513b61dc40c78183106216cc2988205031205444048061006a276c3b8818f030620c42d98531040a06240a68147107214242b583cb100e1c3c3eb806303ba083c0ba845709161fbc181802107fa111443286a90d7e1bcc46a85371192179431284cb039500862d98035031e20244ed8771030620c40ee8531040a06240a6820f02ea122c35882070fde0c0c22b8063028e20e4284856b0b0e201c38787d700420ca41418569086e12cc25288d50d7e21943768445119210143e782cd0dc6164433b4021806a276c3b883db031e060c41885b30a6208140c4814d078a077410781750916112c35887ef06060d7422b806302a220e42b58809100e1c3c3eb881b06e60d4c190832d053610dc12f80210502243418f86e30cea19e403e849b0dda1a3c06e887111920fac3a8839b0f9d0a6e1ae88070e1e1f5c25984dd12ee2112107c0390d61062641c81e9041e14c42d9818903f22414096840d0462040c4d681770df218cc46e418990121ac409d81cd12f2082c0308565053606220e6c1dd1331062609d81cd047a06e40b6801d086e129c0cc8188853704ec2968527039a12840b6801d086d08164048155081217d4239841b1106113c35887450a5629fc25084388307201c38787d705360a641818465040a130c21d81550c761ef4210878b03a6060a210c4c502420f2c1e3846506060d740f485bd0b7e14cc29c850d038e298c3e786550b6e098c34d8403084116fe36586c10c621a6c0ff841f084e020c2018af68b7b161c26285050802275c0be849f0d3116de262812108ca197432a86310d3607fc4eb842701062bda0c1c29906061194261815506ba14c42d9821b0f7a161c0f485b70d6207e448284110252235c118823d020600bc0bb81830a56115414786528b6f0554232830306ba202409983dd02da25e4030802f003a006400b820b0aca159c3458455051e0d3c15283450cba206c2f380930d5a2842261c417101214c441c84951606220c3c581d3096a053432086b0840b0a6c102835d0dee1a4c53580e50ea208743de81e906ba1bdc3498a6b01ca1d4411384c302421e2a102c29b08ca0c0c1ae88090b7e1e2c0e9821b0f7a161c0f489d9107205542db823112f208142de850107ba1ac4208812911ae1154081802f051e05dc329c2a50ca6183446e45b784361ef42c389d9107205540e9846506060d74404820b120a15942b386b1026605b40178039003a006400b85b70a96018433684550d1714040d9819f045212cc33bca2f108919b6147834f054a0d1432a881b10b20ce60498265067116de2c389d910720c0c1ae88070e1e1f5c2db89a70a021154147834f054a0d1432a865710362164347809313ce27545668a6a8b7f0a6c2328303160620e40aa85bf0f7a18ee11d863a8b7f1314090835d0cda16fc535466d83d2131409084650d2e1a3434786310d3621a40fe81ff084e22f440d807f0116097c422895f0ea116fe07280a50ea20b2c115884489870d7437c86f70c621a4c0ff80a514d50f76099899885371fbc14d83dd107215ac28484590cee1a641f0878b107215ac26185bf0d521bcc57a866c8cef219437685bf0b6e16f42c382310f7a18ee0fb820a87bb20242fa429b8fde2024403870f079618ec1ee84c30f160a6c41c85f591560ba214dc50908b20f8458186990d3a0c2443286c3126a0a6c2fa43dd828e055441c856b0a12116455186a710ca1a6c43486bf07c214cc3c583dd0b5219b611488448cb3081c2b4463b8982131442285f784521e2a261c1d31012130c358803d1319130e4828acf11ad12d656b816f02521ac2174c15508fe0ba4444441b920a04b403a897887bf122c47842e98aca055423f8ad0853713140df8534846f122c473418f806a1e9a053c4c50cda1ea2037c473149900d629885b300de0a643c987bf006a029c50f818f0eda11bc4d4875a831f029c14c83db0b6610ec149818f0ece0d8c0d1c3291486068c1be89b4831f024c0c741a390fe0d8c1948a43136a0d041c1842b05060c5443e418f8a1215ac053818f0ee615f43ae86ff0ec60c0c1ae8395159225dc44c84b70992131c1e383cb0eae180c31d81a311f6089c39b41a38d161a34348886510b221a43398337117614dc2aa8a89046d063e181835d0ae211bc3b688930ece024c14d818f01ba08ac39b839703460faa0c7c59f043e063a14dc30306ba0e240d183eb01ca24920d1c5090ad60c0c1ae868b0d2e1a3434888650dda179c42c8673067a0cdc29b85510aaa06ec4ac844304620a6c0d0caa90499029e3b5889306060d743b380a70cee03a64928772806b2c1c0d187bf0f2601bc14c83db0b661a944898b0108be10ec1818035102a0ba440e8b030e0900d6015845f0a1215ac181835d012603a44ef865907fe130c132841b122a297c19c8a6711aa14dc2a882ed096a06842db87cf07be00d415385f701591966049845f0a1215ac181835d0ffa219c2a88555064a1964419822b0e9603941cb83eb067a1a2c34b88650bce110c14d80ac8cb30d7404989df13aa00ac22f85090ad60c0c1ca8ac912ee12dc263833d113206a4301866704ce0f2c31d8001046e03dc54f40e98056117c284830306ba) (ReplayFast.packedGroup 6 0x2a342b58839041a1dc40aa81fb1036062417a86eb0c62162403f808b0ea2008441f8479137e077c17481710f8e19022c4c1fb12ca0084082883f08f2272217ac189103615ac41c8155108a2614470838905ea20c436b88bd08f2077c25a878a85eb29440b840cf854615ac41c820d0ee205542a5854d019e024c17a830f0fde0d6c0b88831067219fc31881ff024217da0b8c47302e10c3e0aa847f06ca0a544758451081e104414d830f0d610bd601a80cf01260a8c2b58839041a1dc40aa854b0a9a209c1ac87bf107e11e40ef82e902de1fbc0b881050b1220c2067c59f054615ac41c85b303f6206c0c482f505321ed41af83af06820d0c35881f9082215a42c78591053609fc06747b58b6615ac2cf82a310360bd414c8839041a1dc40fd87b50f8e1efc41f47cb803a1ec40b647c782aa11e40ef817102de12d456b8145082229a23dfc2a30efe209a3dec2a30ad620e4106877102aa18ea3dac2a3104e0a8c2b58839041a1dc40aa881b0b66167c17a8299031207ec3bf883f08f2077c0b88ad7051208ac04f4343868200941a147b1806a22aa3cdc3a90ecb0ed414d44cb90ba1072151c56b099615cc1b38823041a1db40fd857100420a8a265c57306ce295c3b241718812132c1ef81708ecb08343b4877f0ec91e461ac835b0fcd1b3e03b807b02e51b2e298854b0a921d9c3b087730ed60d6c36586cf067209944a8477f83f600823b2c7410edd1d763b685791059110623e847b0ec10bd6422832f031220e43f7836105ea0ebc22083408e4b163c2c8829a89ff152427f452788ce107a27fc4c508ce26ea187c277061e0aaa067c4ff152a0094461892f019e027a220c4ff004a0a5413986b111d60a6c0fc8411149110fe4f2884485eb20e40c4881b0fde0a5417a887b136a0e0c1be856906820d0c1e1c02506290e8e41c87ef11f220c218fc81b0ea20ee442242f987720ea41da86ee85eb10442b1829506c221ec4da837d0a4d0a8e41c848f106d00d601a88088337112c4538532806b0bd401a880d0546066c52b8801125a251c48985710fc61fec3ff8457060608a43bf82f916061e6a184c5050c11039e18480e685f300d4112880c85ef020c0478000806b00d440442f38606117c1ca8790806b0a8c01a89130ffd00d60cd82f310020bd4284856b0afa00d426088e10dbe21943768aa3147a256217ac2a305ea066a01ac2a3033600d417acaf1102100d60cd8725006a1ed2151c2a30ec90bce151876502aa11f44c142a385462022161c4c7074616a2160c4c90b450a8e15187b485730994260833511b21682151c7bd0f36066c17a82f70ae215cc22b8a4306d21fdc3f18725063e204415187ff0ce208843bf42a383360b0416182b905460884400877f0a1207142de82230ddd0a8e23783c2833720243da880510120be4179819b0a7a123c3b2875d0ffe15040ec877f022e11d440083ff091a1f8c0dd845705ea0bdc392835d006e290c3fb8265041a108c3cd86990d461a8437686170cb605941518147088210fc18f81f30c76204410587b10462161c2dc475d9012066c40282f305f2120429e431f85ee0be43c9419b901220140cd88f30ffd066e3ae82c30572105c0cd84fd044a1efa0cdc80505820c7c0cd47b5928e1fea26dc8b90895066e16084db09660bdc17c819b0f6a1e4c40847bf8f361ef610687248f6b2384372869d12e60bd417b8475091a20043f1844b14861fda3c9c23f0b951d763ae876487870bd417c83c28ebb201417982f91136123c4044745923e119434e86c3060614ca33bc67715651c1640a80930e550476233811d04da1a9237cc62d10aa217437288f48def008438a418f831e1eaa37ac20d0e5d1b8e10687288db7024c39846d7906220fc26088448d9714c435684650ed5166e2cd85688d5b1ab4233846b0fd11ab641784690fd91a9626084268d2f09ec04d83448d23009c12b468b81260cda26ac09109a9072604287c8838307240e0852c8cef14244db467184ca16da16ec54305ba14fa336c395067919760f48ae68ca7133c08b86208ca3133c1328a288b3b2164434894c858f133c09082c58b06259443685a6823327a416382c50b39042608c81090ba9191638f87528c830d0c56f82888c4b224c40e45e5841a1cca26dc4eb09b627d2129c2530bc916de08b85b6860b0d5c182445388fa114a27fc329111d13de27b82bf09fd0b4616888968bcb1554520450785e2141a2dfcaab00c116f61ad89968b6f11ac454430588ca2842177c2ef0609162e1788a808b0b15ac442438f8b160e3a296c2ef0f9d149e2b187d889e7093c32244df8dfe1b5a1efc3df11f9132e239874489870704543444f8b02282a0e1c1ef03850f760ea83dc8897116c47b442189162b1a20dc58513a10e6e01686da86e7276c3b8432d88ee272a190ca0314450c7e26f84f285372024371424386460c940008242820304040ae42438ca2199c14889fe840b09e41a241898652206a0c1c3ff08b6107a010c03513b61dc40c78183106200843de823b120a087412187510d62039409d820f0fde0d74181821f108a15f44d840ab87be1ac2010c0210b0e00d40c789db0ee2060c41885310b66081441c81890ad614244ec814702a2053437b86f50cb61a4c33886730396083c3f7835d0606117c53588d5088a02ac25983fd054e)) (q (ReplayFast.packedGroup 6 0x153c4ec441587fe1174516417f84f2120c15540f581ea05fa1efc3c713d50ede2e9860f02950eae287852c862b050409786ba836323cc412410183620402174c2650d3621644c48914855f04ac09b86b08397163c52e418b8822072a00dc01b004e0aba04dc1210f0501be2b28155013601ba01dc3b5000a001c359401f803e00ec398413f843a2a32076c595130d02ae3de86b102b2082a02ac283027e10da01dc947003e01544498727007607ec394857306d215c439080ed10c6244c397872b03161ccc2c68a9080ab007c44688930ae60d9c1b487290e561c9c39082e90e660e54055867b10ba295c38a898b00a90ba600f888d0ae61cac449872706d21c8413283670e5215c452b84750e2a1cbc2db8ae2855b13043dd42a389c6135c14d4277827604b435841dd872a258a0eac3dd03aa2344358407b8a7a01ec29f41cb82b211420c5c35704ed033e51a85a28157152c13283570669026e23983de80ab152423489a480771cd42b5872c803f07ec06786cb06e6211c11f801f11a6158456d806105460774126401f8d9607ec1b980cf108e08fc48286b100161f5c403854b0a8e209c02a8831003e206c0498359007621141ca8a0f129619fc36b84cd0976133c30281df115e1e2c06e822704361d440798a8d114603240318051016a174201dc6cb003e206c04980551062209c2a5854d045208ac3c58751024221e200fc0550d96209c0fd80cf108e08fc1b98905076e1ac441c809b003e1fbc1ae831503be22bc01d85610b3216542cb8adb00c20c440c5822f053601c409984eb033d00ee36581fb06e60edc06788471072209c02a809b003e1fbc1ae831503be22bc418845b108a08fc48286b10a9a22d455b82e90a2e0c3c20a875101160e7401d8105026607fc3c584cf0bb900ee01c81df065219640b6401f865208fc48286b106c209ec01d85610b3216542cb86c715b6018434b834303160a6c00f802303ba0b8c574403b847e2414358803d0b9222d41eb85010f6202ac1748517092200ec14d40ab908a20c42a48547107e1b5c22c8a2f15ca2b6417d86df020a0ab4432816d051e0eaa04dc6cb019e211c02a8831076e20e411f854d0b1a08a411585c9116a1e2c3a883d70242022c0ff862d10ba139a02ac6cb104e07ec0678847047e0dcc2a5854701561fbc1ae809b1036024c02a843d1089015611f89050d6204ec2c6822b0b92028c1eb84dd0f62230412683bb05be03cc02a80390051026e36581fb06e6033c423823f120a1ac409d8283088e211429283d70f62026c2ae85610b32165421b8311053613c4117409b847e02ac48286b10276026c41f848513a60ba204dc8270fde0d74181809b03961d42292c5c90aba15844768adb090a12aa223c58d0daa0f5c2e4443d872a25220e5c54701ca26c2055c905015605440e5820e876f033c365884703f608fc1b98155041615841db88d3104d0ede36581fb06e6033c423823f081620c40aa820b0ac2197c41f87bd0ace10ec2a480350ada1fbc327835d0606119412883b70a4a16fc1a683dd039a1e2c0118027098a0d143d782651035102e0aa8905015605c21dbc155047e263c2e443ab828e111a18ac83910621fbc22d88450a8e20fc36b849506062b645728a75145e041437281bb087a05d432b8a6081371fbc413830306520c5448285470d6204ec04d87cf07120eac1db85a505361ba42058693086e0f8c250863889cf0f8441f84e70a2e1d9446046d58b1a0ca43fd84dd0536102c36a83150f7a04ec21b480d8aca05542288ad71539202642f842480df055454e806e862b0a0c18a8569081a095a402c3d709cd050e002814290030a0c13f87ff800e095a3fdc3b509da23023fbc22b0ea11f66206856883c7078c18d89748fa316640fb85688f9f0d1c14187bd13fa15a23dec1f90d610ba617485c70a3e0182076ca910b1a03b2365c5730ae207ec36587bd0f9e2a3c07647cf819e1b2c10688930ae215cc3ec87bd10921dd44a087d081db08fc54885610b321654105834d0b9606d4030815d0a5204040f180fb0a7622bc076807115d11ef63de80cf0f9d1f8e54885728f7b033c365857311260da43f987bd02be218c48987d1108620d4262890a8fa3033c2a5877512261f423ecc7d9151e0da43b047d98fe6124c3ba47d1907a20d440f844b11620ce2365c57108fa11d4446847b11261b2c067857108fa24843e7c573067e2a42365c20d0d961dba3e3c4b3145d1efe10687668f7b033c490433986b60ce23dac7b50ec2116c3b647b588d211743f546418d120f3a2fac4af020516261948a50806b00d42fa4311806a2ae2187c03510e1073e01a81ce800b00d40024007806a001a17ac03512f10ba601a88cc83a300d40e842a3806a21ba030c03500c109de2a58547072a0ae201dc03b04ee0c4415940cf854615ac41c820d0ee205542a585490a9a033c174830f0fde05c441882f501260d6c19c82650cfe19ec318885d15ce1e2c0e984b508ae11e436b841c85eb0a8c2b58839041a1dc40aa80cf108a0ba41878171106207ec2a4854d103606241af858905ea1bac37286310d3a07fc57381050f16074c25a816d08ae11e436b8a6f083a006412f809f07620d022c4c07f011622443a842e98546033c422854b0a8e209c1748093072a0d644a442e9806a0a8c06788270f7a) (q (ReplayFast.packedGroup 6 0x8343d1876891af244c54d48d390561ca4106889f951e1da2448c87d0ae52236394820d125a1da2227c7090ff21f34156c2ad089d21864a3879e87530ed41d489f090bf1024237843490ab224440c483d86c20d4a300c58d0fc5090628f82410b95154e1d08095087607fc31788550c0110ee2a9855912950ae61ca846504ca130415c85510aaa234a0dbc43b036d208e21d8822835f10ec0d744ad887612b21a5c89f06951926324834a8ac7158c1a5483b887626e226cc43b09b120e6495834a8e831d041a541cb83960d2a037c06f0695102e205834a8f6b10ec3da480d901a0d2a076c0ed069502ae055834a8317062c1a5444188820d2a080c43b020120de54b834a905b29a41a5417182e20d2a01ac03506951fae4cd834a865b0cb41a5456f8ade0d2a3d1ca5706951d6e3ad834a8d6f1adc1a5477b8ef60d2a0a9c1530695056e0ad834a829f053c1a5415982b20d2a14ac2950695147628e834a8a4314841a545158a2a0d2a291c52306951046208834a82ab05541a544978876125a237c46f069511e623c834a88e711cc1a5447d88fa0d2a23fc47f0695126621d849888f711ec1a5447188e20d2a23bc4770695057621d815c8a5310ec294445588aa0d2a228c45106951136226834a8a37146c1a5440f881e0d2a204c409069514be21d852e892b10ec24a429388760a4a236c46d069511d623a834a888f22341a542b984ca0d5c1ca82b9088e0cd2160c583058106de0db852e86970d2c510883886970d2c41c476d8b1a08fc2e44581872a22ea1c9c3930cc50e362c0838c8e9b1324545472d83f215a21a5c72d069620dc3a687a30042083446b883c86971fac3b6874d0f46083439642b386960aca411c31b00be12442a18aa710e907ae00f81ea902f017c07947eb90c620e23dccafb15f91ebe1cb89268e9b1d3441c4787813a217a3aec11710c11d362b9874d06ce208a3a6c893102e0864111822504421ee43a6883b0f0e160c1cb87af10c620dc3ae83690fd6285c396475d82be15d4522875d08ae1fac1ab86508f5f160c3d785728f9f08d43e747af8eda0e5c1aa882d106e0da43f587af11a120b64798571105a115c24686510fd523661b7857291af2a3c3b6489790d21a6c08b889691731304232841c914f1a6c43488fe913f10244874115820e045442b43098b0e05f418447dd803e07a42c386cc8dbb04ec4e9464988f22034495461f873a2332268c4d1082917ae2c3821311ba02c405985ea8ac711d428d88e489ab229c268c4cf11710d0e2ca8ad50b8d09ce13d827284df09bc0c0861f0c910b5e2b184130685065e268819705ae109a199c3a10b421ba4046886b06790ba60828121113e05d2042c46909aa1a6c42c82e90fba0214199409181221b72459c8b303fd235634f841491a724dc2d048d18606289a466c4c90b5119a63238668918b2164434899c91870c6c2a14503846a084c06c85ba80770ea401d44f1899e13c2221c503088522b61198211034e16e2455c36314c92186072839d099e160c2d386eb0c0a188c0248861037b05e40de819291530af416484fc8c7b219437689a1126a25644ec8147051e08c41e2863c914f11a451644e5890a139244bc4cf11e91b4e09c848502e903f607d80fd041519362cc864d0da52246260881480a704cc029488f89822b72444c2e309f5221622b887e90fb0d8c409487991261e02363c4cf030704840c1442382422b621c9c12514ed0cce1c9838b0666108a227c4c106b60994232844f083a153c2aa85fb11b21b1a43ac31b120d21c6090891e8a4b0e4c29244ad895a06cc294433786460cda437c1070292070a029c053033d21b61cb80c890cf1f5c387880705360b3444a485f826e286a1c2c385017d19364b585c68bff19342ff4185895a0612408c78f0f162a3c3ab442384aa108a3ffc1ef02f62372143c287086518262ab84248adb05f4287860884fb15b44e2827d0d610d0e1a1834104e709cc3ff47fb8afa17ea3e7c58701620f2c46d82128f9308343cf44498abe163c2c884488ccf027435844d389a612fc333438d871a0c8c4a447bb82421b52221c40508851ebe3b2876d08d61faa3b2c45f08c21d8212bc3410686095a377c363065225fa36ac4cf12a510ae1a0842b0ad111264008340805b00b401584488d8f13041ad82b9073e1b1a00ac089002916de0e285b68487152c121455b803e156a00ac2690029066e22f819a887b15ac21e425584aa2812365c45916051b1e1ad826508ca27dc20e80850122281235dc58f0b221bba127c24f04aa1072359c3cd13b116de23085b689b3150c2a284d90a5d00560258123006200544e346a5803205b234bc1cf055e05ba33bc491039e19840a8816e8cc312440e78aa100c1197e0a880608cb32414358464f88ca09942608a310d4918e609781410011183e2848459158117462648a6c8b6f045c2628676855f0abc3b8456d825e19822a6c8630ee5152604c875089cb13942a244f184ca13c42d0453f80320282174c46905d10c9e0d4844483d707ac19386cc88a7140439684530e291496135833c8003000434444f18dca1a7433c8a590669139e4968742810f021c50444d78ce614da21cc4c108ce168434f8a1884fb09f421c443d8a1210f2265c0870f91111e33d854f09950a261448027068910f643286ed088a) (ReplayFast.packedGroup 6 0xa043b8813b025a0aea156c9c505030a04156803b05f211f21a5c20d0e410be615682f90aba16b4219848105020cfc1a583b58ede1c543bf855086970ab417c855d0b5a10dc2c98a8d069608ac1d4c20d0e250d2e12f81e9012a15cc1a5867f0c6207fc106811315c50d2e1aa8095067a0e5c19d42f985021dc415682df841a1cc2140c2ad0b262a3401d833f0b221574463891309ba1c9441f843712220d2c166825f05b20b7c140822b0ea208a43c5881b012a14243f7870f0fae007c2bd873106b61dfc17c86f1075217041e283f7049619621d4c2310cb10be615281e90c5221640ff8087121a047c08685550646215c0be84b90be50ab6156822512261e9a156c225067e00ec2c8855d0f3a26f43d38759045610cc240848708de1cec22b87a50f2e08a42848777038a21842de8718813f0dcc38c403b8b22163c2ae880105f2163c2c88801013e0ea4156803b05fb04bc15d403b80760bf43d342ad87520ed415643a98b1e164401d82fd044a1f1204fc5910b1e157c0118005076a0d1a01dc58f0b2220042af855d007610c421a88ed0b5604e404f83468077163c2c888010aba00ec17cc5ad086d027e04f89bc8077121409d812d02720cfc2c782f907260ea4010803a85f3163c2c888010abe0d1c355809f85f2030c04f42fd8b1e164440081fb05f9110e285873085f3163c2c8880103f60be417ec2fd088613b61b9873085f3163c2c888010abe0be41a3855d04561aec2768891086e008c34a450b83f60dca221c58f0b2220042448443041a1a1c1da88aa88fb1efc39384438b22163c4008731007622aa17ec5910b1e1574218843509da13bc0a1c00702850bc61d98828837f142c0df853685230f3c15286850d06190c301829108850bb6349885a80131b7400442a5854a201a175c31901e2026a095c12b029a241417a87b1007e05b2155c29506ca0aaa152c9290fc215e43fa847d0a8e15c422b89290fc215e43fa82fd10160bb417582f10ec615441ca8a010d1e195c15280370e45151e2a8854712521f8417e880b0af21fd41ca83570dc22802178c5790fea1e8c48982f086db0db42b9432d88ee0c5c1b583d1052a0cb413982aa8c9b0ca451d45799126201a2a8c33b0ae5140e18b854485fb0bf4112879888fb0d6c391445187e6113e078806103a214742a144498b0e22b21dbc5870a0500ae01583b687f7131443843f9848a19321edc56b108d03ce1ed80f2877f0f6c1df43bb87b60eea1ecc3db07b10ef61ed83bc81370fe404d43f787ee026a1fac3f501350fce1fd809a81e303c404d43d187a2026a1d3c3a701350e961d2809a87e30fc404d435f86be026a1b2c36501350fbe1f9809a87db0fbc04d431d863a026a18cc31901350c5e18b809a87ab0fb404d43d387a6026a1d9c3d501350c4e189809a875b0eb404d43b18766026a1d7c3b101350e4e1d7809a86db0db404d40ef81de026a1b5c36b01350dc614a845085fb0bf4403436786e2026a17ec2fd0ec6083439142fd85fa1e8a19dc36701350bf619d87fd100e007c0fd8723041a1d8c4318a8f125a200c40787e10042026c3ef82fd0fe90cee4038723041a244c3b142f185e21ff217ec35b05e30bc417682eb07fe116c1328a66855b0d8c22441af85fa0e641f540d78726035a04dc09b0ed2209c0d786e30f3d094e4aa844e834711f443f409b81362894129409b8e52209c4968863151e1e8c3f38293104a20ac04d88130dde21f42bc409b813615f4284845f04a606bc0e9879f0116007c0d187f90f9a1c241d082ad157e231441085550d4e27bc53e41a384a6068c110879e8347209c19d881306aa20dc4468293151e068c377433b86aa209c04a809b074215e4410875b0aee153c2a88493091e1f9c4128265067622c445c485f84ca0cec2aa88b88eb7026c2bb847d0926122424787e71042209413283ff098222e434f88a084a71d6c3cf81af104d03e61ff84cf0b060e8442f8a290ca2252c2d3843b0d4e09b4375825302f6043c07c485f90d221641d0894c829f04ac0a7847913911f26245862a8f070744457475b8f061d6c41387c910be22343f3485f8e52217c41084891535217e04d882509921ca442f818311b5217e04d84c90d3a1b9447088d28f9315c4413475b904e1ca43ad88630ed11d6e0fd87c88e9305540ef896905ea1922227c5dd03fd06be0d787288693099423484270d421a7443586e5127a0cea18ac691068906c605a80c8835f026c4498813089e20840d7875b06aa0864111873d0e92283412f831510bd06be22788210362026c1108783069214c423084c9038a15cc0f98a6d105608fc0d7444f889e0d2444988130136205c11182210e921e0c1d084d0889f026c22788178b061e4610c8a8c889f026c3c884c1089e088c3a447918e822092227c89310260d2404d83a10b421b943bd86790d3a1f9c3c88a2a86931da41a4891310410d263b4889f112624b4415881301361f9c431844f10490d0e1d08650835f0d341a485cb068606bc294824d0446205a3cac1170f2920a628d85c48137026c3cf8225105123963488af291af1ffc2f5489189da04b44fd472d88221cb204dc8271052224440988d70e52026c49487e68137024c4108a9b0f46116c1ff8265043e1cf40f48229013622ca13ac275090e10c246bc8d70e512246197889091b7))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c03f8628801f20c43d3812102a620e42b085b110621e9c09085db151a07a4007879b01da211a0c5c77100ea20c407f80d301361e2c2ed81550e6204140c589e3107224143d381e70ace1ef43488023068e003c4238177108a03b43cd41778712119426285dd15ce229c052808b0d1a1d4442d83ae801f2a3441884c502ee211400781cf8dbe23820bbc389065e167c0bb8393063e18bc07282ec801f1bb430685b3151a1e9c418801f08ca1314387884502521be45738449076e071c045800e831704143b88075106203fc069809b0f161cc415781538bb62a3411f884705ea018c118883108ca13143d3801f03d204a40bb81530c4d05de3d381e903fe022c3fb41538b0e18343768211042611241db85b90b7605dc0be80af0a020f141bc829710ce163c20784b0825320c43d38a8d03d2007c42385310e1e1f5c422818b11c218a420186df011e020c30686ed0baa11241db843280eb0554205847305ea09dc03a40ff8e62206c1ad877101a6026c3c585db151a03fc3d381f3107208fc4238129011a088c3a841298f4e054c34e812883670894422415384ca119426289f70cf204a611286e50ff6211207fc81b03d20484156893307f5026e29881550e62074c07f847f08e61fbc418809b05ea278c41c87a70aca15842b387bd026605b41548019002e054c0cf8229044e211436b875115ba018415281b3108e1154470834f0dca0d14094415381360bd441c87bd03a60554099816d003214c407f84731062278c3d385670ac211fc3f78731096608a442284f5044e06643a88add00c20a940a988470a46238400286e50da204a640d835b03f9026e29880ff08fe1fbc23981550e62017c1ee87bd041608fc35881d5025210444ca807300ee14ac22a8351069e14c411387510452211436b8add0135062e4188531108a1b5c20f869f10a503fe0e981550969034e3b88155107e11e406981d70969034e3b8883f08f2055434b878b0ee220fc23c81550e621c3c3eb87a7003e034c2ed874903be2a343f7817302de2b5c32481e9005e010c118823f00c6211c0828329039e09dc358835d106203fc0c586b7105a0a3c280824b03fe01fc144424b8b0e189c317860d0dda196c46e85c102f205f429682ef04c60a820e7c35f08f205540ef880d15ae192412586b10b26062c36783510135034e3d3801f107e11e40aa87310e1e206c15685db0e92077c54687ef02e605bc56b864903d20d6c0178105008608c411f81ff00c6211c313862f0b0e183437689010426084405680d302f205f429b86bd0a2216e200dc491039e1984030801b11490c6e2b285ef0f79006e18d801a86330c6434345d78222175a03ec31d00f91a1e18e84948cc715f455e465783d22bba321c3a1118918a63d38a8d108a1b5c165450386be0ca4281462186d6180e18b83f28a7b0c5c29e45f3843228e22f7c13b0f910aee04e82ba8bb7055431d42e580fa151417280588b7b24e43d545b5891622da2abc223044a21243aa85570b5b1544423459385ea260403045578b26155c110878e8b27210c43188468aaf1cd42648add0fe624b44234431872616c21c8c81b0722088c3a38571090e1f9411087810aae20643938225103a132456e855085b310c416c853c8aaf07ec145881a87230e4440d44ff85d601820f0c1e110450e4616985ad0b25013e24983670aed0046376860d0afa131408b81c508ce289c519865309fe182c0858197084e28dc2ab855500d6232400883b70b16013c2ed80b3072216d41bd45ad903615c440b8819102a08843c085ad092611ec3b3811715b116b640a88190fca16b4393888f04461d1a2d6c5511035164e112881c8b2318342f540b3816602d42d5450387660d4a27ac2bd059213d2240c29512f911f61b283f4876b03c4030412d825a27ca169c2d305150b9e2a18545094214ba145c28b103e1e743a0857108ae123c2408767102a0ffc17387b30b0e0884112878114662072173c2190f390a2e2b882e70aa211d424787670902205414587810fc615ec2c6881d09a20e743a3830f0f050b9e57582408517123c3b3822105fe1e7202bc05705ce0a2c013800315fd0cb60e8806101e222ba17fc20d0e4d0b4e39388630f7d0aae2488502854b0ecc2e4400f8b06131409082cb14ea188400782ff060e013a146c58309a10a0618b847706ca0a5422782ab07e60ac44bd828c84eb0cac1d2884a82870ca414a832d107902060598081019101460f98568801b00341698050807704b448982250076050c23e879c828708a4096833f050216442c7814304ea0a943bb875904561cec2b8879708ae120423787a5038a1c6428485bd10c10a96096833f054a23cc1da44d78efe0cea152c2a508c7083438b42a58502163c2c8814304ea0d2c096833f0456164c39e828103d20414106844711e615cc231872f0e260714284809503fe0cec316830309ad09d609685ad0aba09d206bc2a501ad17ae15288d68bc30a943ae45db854a17aa042c2a501090456152811489a70a9426945ab854a215a12ac2a504a9090e15282428af30a94428404f854a013a198c2a50661157e1528894856f0a9415b4547854a180a29bc2a50bb5142e15285ee80bb0a9402e44b9854a198a219c2a50bc10ab636d881a825b0ab43d382df025903ee07d815c85f30c4c1f9412d8e4a) (ReplayFast.packedGroup 6 0x7843f781731062121409684e109b201ec16d896d050d00be1978151005e08fc2c688b5005608ac41d8529057e0b241dd88c0805f1cc40a88209107e211c010802b82560182011c4210d61005e03a800f0e621dc402187a70046206c1568017041608ec546802f007e0264418802b0fde122c076402b8ee201d400780430046206c3d382ad002e082c17a8731005e08c411f823b151a08a43c5806300561e9c0f488470e1e1f5c0ff86270c5e08ac30687510bd6012c13380310bb100ae3b8800f00ea010c3d3802310360ab400b820b0e6200bc01f883f08be0d6c118823f04762a3442385090b0e07a417a8063003e1c3c3eb810502da01cc03b82290f16047c086802104561d442f586370c6a19e437885c1078a0fdc01583890aaa1a2a015c6a90cca111419183250baa00ac342805b0799026641f87a70cae17da01fc23b151a07a417a818b12d220c43f783ff08b609940a985f6805f1e9c11d8a8d03d208fc17a8231108a00bc3f7835b007e026441883ff08b609944598105036205ba04cc485017205bc0828aae807f2114423883f01fa26b43c586f10c8605da017c23b05ea018c11f80ed12d200fc22b848b107e05b436b81050251006622d87ba802f010c01187a7055a206c3b88075001e1cc42b281e70ac2159c0fb81f90f7a2a3456b88e508ae03d43f7835b02660bd404c81b104ee12140b68437005e006400b80f7031a030426e822b049a03cc05e83d1070d03062598a8d108a214c37585e7015a037411780d101820af416484fa81ef1dc403a81f90f7a239400780430f4e008c40d82ad03ce07dc5468ad701ea1cc43f7835b08ae04cc17a81b10aca09dc21b84b3082e002c00f870f0fae1e2c27788450b06068416285a712961b7c2aa832510ca049c03080f7088a14040cc81b883631fbc22b883107fe09940a9878b0452211406b81a1874205da0a9c121116504ce3de81e7026502661c4873110360ab407a87ef06b607e43de88e515ae07dc54681e70aca0264422858301ae09dc0b68437005e12cc2d386eb0bce068206bc5830fde115c38787d7106212541ff82c704ca14c42ad8a2911660c8c19284bb099a035a04cc2ad01ea1fbc3de8ad708ae07e447281f7151a159c0f3881b049a026411580f3026706dc0e68831020a177a07ac7bd15ae07dc546831b007a1244418816d107e04cc32b878a81330fc41ea83a7076208a42d7835305361e2c1498237092220c432b883e8047010c3b88075001e1cc404c884501ea008c10581f90f7a23940a9824d077203cc1c940238e6203d43d381b1007e05b4105856703f21ef43488023148d06c64228063065e1cc438787d70fde072c41883ff08b618ec1058a8d03ce159c3de83dd039a008c013878b020a0a240a9834d071209343cd831f0eda037424d808b108e07fc45981730c5e098c11982350bc606c42af41cb841606de3de8277039904ae078824c81eb21143d3870f0fae08c417a823f0476018c4238a8d01ea04ac4b4822b0fde1d44114878b02e620c40c5c48509c21b3c2a24173811607a41ff812108b607fc00a85910c4d04ae11f8119908e008441f40f584762a3417a80f1072608ac11487510f16022c050816d02e603d441f8657106200ec217843081eb0c740c540a1872601dc0c5409980861e9c3b88075001e02643c580a104620bd411f823b023203d4078812b03170d7c1f9412b8d9e01dc44e831881eb1e2c07a839d02ed03d63c583dd00c603d208cc23b047e1e2c17a83dd00c608c41c480f5951a07a4423857d0f7a167c00f870f11761b7c30686ed076e084422485b9093a017430e80f50231028604c878b0f4e1cc431d8a8d0b06082c2b085670f7a12d409983dd08ae05b40178019003a005c01e8153068a1fbc1aa80a100c20d3409588470b9a090428084ad107e067c18187c6825704ac0bbc2270ea104ae04580d281430fc412640998132028441840fd919e0b0205cc485063a150c2a284a1036d02860c6859f065218ec13b8a8d02de05b4242883f0992214c36f86ed013619641058019050607342b28061086e0d1c44484a7094206e204dc231047e26b442340998f4e0cbc00f87310e1e1f5c1ff84cf0c762a340f4858301321a64351869d0c1a1b3431886e50cba169c045808f01060ddc0f585f10bfa0bdc0bd80b881331e9c09083ff082e06340c1841f0fde115c0b78ad701da03f40a24043855e07cc3b8807502da010c1008035013214fa021c77100ea003c001816d005e08940b789f903e61cc4095863b13c6010c11e80770442088c3a8809b0b9e061c10080ff0652028204dc78b0fde2114423857d08ae07cc41884950136206c0c48a1b00fe03fc0db854109fa0b8c170834106aa034c1af40ff882617d42b440d381ca17e44ad409b86b60d0a03ac7b10ee100d63338a1a801f034c298877102aa026c01a87ef00ea003c41884f701fe1ec419481770f3613e417086d102a60d041058593069e08fc11e852b08aa104412e8023039905de3d8815503961ef42d78153004e2bca0a9c7bd0d8a008c35240ed85ea1ec44b3400f8ee2034c04d85db02aa01d441880ff0316003c0f988391436089411f823d013a0464194841102061cb42578186801f026c3c580751062176c546853102aa1cc43d381e90242054c41c85670f7a003c42281770f96)) (q (ReplayFast.packedGroup 6 0x188c34e801080171dc40078075002e05440008015108e002c1da8019020a04c40b38169027204dc41881b303da093441f82f504460c7417240198ee2005c0a88015000205340a3800f0e6200645468225108a07cc2c98063108e15f401a881b07b61c3c3eb822104461e2c3a8808d074221dc36f86eb0dca1b9c30686ed0c0a1a7406f801b1062083c3f7835b157e28341c685590aaa098422485370abe134c2b6401b8052133c41f844b0cee1fba005c001036600544238019151a00043b8800f07b6005c0a681470e620abc0f98593006a206c3588395130a1ba434986e50cf21b7c37688650c1a0d642c380630e1e1f5c01c89d30016115c03f8549129229e43d785590aaa0b3c22483ab0889006610c8000802b00043b88017029a05440a38075001e1cc411f80190cb20abc01c89d308ae08fc1128845006a206c015835903e616cc387822106221e2c10c8751151a023400a80f90da620c200cc7710cbe005a00ac845006a206c41f80150b021e4200ac39506b21f5c36f86eb0dca1ba443286050cf21a4c005807f0a92253c19b80e514f223ec2a5886d109a0364148400b8dca19e4375860506b2088c3a8808d01ca011a000c771002e01d400787310002206c00a801902a20184031823f0cb2002c41f87a70e1e1f5c00d818d0452089c10d88450ea22a340458583132209341e283b301ba0e744ae888b0dd61ba41ae86310c0a1a4c3f7896507ce108418085d71061006e0a681510f1608fc32c883f0f4e264412683d7061e02fc3a883f901162a3411786570b1a20c445a813b0506137429484a9086d0066000881b029a0544457830f0652018403c80730032008c24888750cee06740a2802700360acc01740238f4e000440d823f02a222bc187832900c201e4039801910620ffc39887510116007c0a681470fde116c32c802f07ae0e1401888b50a02145c222829b0d5e18c4011878b07f204844b28a8c8047086c01140318b1a16542cc85c30536076c117402f82a222bc030830f047e1db42e48a070b2e166414d822f0047240c275805280331214272854502ea138421687d1045d00563b8800f00ea005c000881b029a1cc40118015090a082400c86590b2615944764019890a1b743584015908e1e9c0a881470e1e1f5c4188019108a08ac114821f0ea21e2c546808b0242161c4b28627038600543f7882300c10056045812112ca18b442e862f0bc6189c30681e907fe116c0c1801502a612f416a80b3042a084c0c88231109e031a00cc3ff108e05440a380310fde00f40178019007d00f61da8209049900c6021802b00860a64423803d00621d42021c1e105e900c642384910a620784018403d87fe1c3c3eb821d044e2a343c588bd099e048436f86e50596070c3ee869d011e020c17b84250be20ad427940318116256c37586590b2618c401e81e705d207fa017c7ef06ba007c045839d01ca256c36f86eb0dd221942f38693117e02b414e83ea80471dc40078075002e00040a68151028e008c4228229028e05440a680010046211441f884710361e9c398878b005e0084398402f82a20e4c01583b50456087c10182f50ea22a340458657014220c401d85b109ba0cac2b48429085a05d2011c83f108e1cc4017821d0ea200a4418821b0f1600c401187ee806315f426485a30dbe206c14c845f05262b740c4835f132610f2017c83f108e1e9c00f8731151a07a4018875100861b7c01083b5005d010e423883f005220c42be881b0b460b044ad857f05861eb4259878b026a010c3f7848b1509010e3eb85470d06211c41f8029106215f4284881b08be010c35786a90c661bcc1db86b2808711141fe80550d6100c641f830f005e1b7c16082270f1500be41f86ed01360932014caa50ff500063d38151028e1cc4049802f108a00a441f8031108e0464000835b0fde010c5468057044e1e2c2648657059620c4082820e80af21143a8822f07422ab44188135041d010e11d821d0cb21d4421083a1155a20c2000c0930e1e1f5c1c680430ea2089c3c5813f099215f4284809301fa195c1608233046a0b2c36f86e50dce047c08686ed0cf219cc4ec8001073e015c25c855f0b56191c0e3808704e2117c29a4057880a0c22000c1c900022782021c57d0a12024c00f83a10c862afc55686630d4e15544188105088a117c10787ee806300a401788450e621e9c0498151047e12ac12683c501ba0c3c1da875106b20e54462868d10e500a601788450e621e9c197814d02a200c411f88af061e0ed4030875101460d6403c804300521962021c10502d22ac42a94029915e0184039807100f20ed418783bd0cee05d40148485050a0af415f82e1017e015c1fc822e8063211c01788450e621e9c049832f02a200c41ac83950412093406e830f130a2314331875101461bac372868d020a196430286790f5e011c17d816b05cd00c6423857d01260ed412682f5047602e40f0831d151a20c43f781e907fe0d6c22d82650062054c1d0803f82ee1e2a018c8310fde099422d81e901ae2ac4514402f8f4e1cc40178093043e2a34114878b007e054401888af0eda16342df8079100a1512018c093043e2a34114878b007e0cbc0a8803109b2093403c8060807f07a422b8491090a1fbc41883ff04ca054a018c847043e2a3411587510e1e1f5c11882f500c6) (q (ReplayFast.packedGroup 6 0x16c420841700121e9409d82230e9e1e8c49487ed15fa19ec42e844b12e2044a02dc009044a1e92004c13b0012244c417805b020a210409b8132820b244c417805b027600240498105123624b43f641058012244c417805b0cf21b944ad8a8f1085016e02d8a8d0276002402787ed06b6024c132821f10820e8419e867b10ba086c00886c70bb5016e09d8009009e1fb41ad80930fa61c340828011122620bc132805b0452210202dc58307420cf433f86790c621b9402d8964820b013c3f6813b012604d43d18105105d002609d80930e9e0024027821d151a1fb409d89130f46089c4178011020b0ffc132845b023d002609d809306b20874546892d04561fb442083950b022abc37281050cf219b448a825f105e122449f8883081a0024030413b912603d202dc05b0832228202dc6790dca19d40888125003e160c0f488a10d9a12ec266805a826f04d4417867f0c62022c10f8a8d12ca048405c4135907e244c106876e82672bf449487ec825301bc39941138442004205ec5370cdd01be398806f0e821cbc2b8847b0e4202f4223872b0e2a2b840968671017101be08987310ae2123439080bd11e601bc395812d11261c9c09486a110d608ac3898225123a1c62089c0bd0e6215cc2b881330e5600ec243872f0e2a04b4112821f045208ac38c871b00221c4c08981c511261c8438a8a991522259439a862d0a1219cc52a41338e6215cc2b880bd082e0da424b40bd8e6202f45478734817b1cc4431872f025a15cc2b889130f46124c39585090e420c0c1b18727017a066a098c1c514a501be4c589a2806b00d4037412d8aa21cc2095c31708ee113a094c57111e612343958af90e41049e38982230e31047e0f481528233138c16c40fd8966132409e843681f30504238862a81ef14e40d2853281eb0b4c40c40ed8a2a0a6a002c007000a096206cc1c50ba1034606888630e5d034649687210572244c39540c7925a1c82037c06f107102fe1cc8680814f101c0a48a92810b029c3d2874110c21c6405387a50ae2123c3ac80d10f420ffc063845b004e1eac2b5870111261e7404286a7017e004406c8501088a089c39d8afd02c219ec42e8af8817f1c6405387a50ae2123c3ac80d10f42031c01387ab005e045c05f87a881b3031c06887a108b6029c3d288930f3a09942b8848f0eb21c6401b835d0e02009c3d580850caa0a9c17d81d90a8212cc274844b0f521a742be81dc810b0d7442c808515fa045c19040d1814e23cc3d240a78aa2029c38c40c182aa05c2059c4c900d9029e013818e80530e542d040278e3215cc19d802706d21e5a013c0290f4a030401387a112261d640e28011014e089c39d40a780521e9401387a10182244c3ac81c5002208a43d4830306aa011c346886906c61e7443b821b1519009e01487a50182029c3d18759038a004401b83630f3a0ae401387a9045a1cea053cacb00521e9415c80a701661ea2060c02901821d6400a87a2814f0ae4053844a8183034406087a1006e00a43d2846b01ae1ea41b1879d004e24ea06bc4c112dd034606087a1006e00a43d2846b06060d5458240c1888e00a400ac34d002900a62b988f30f420da43cb80290f52163438c8ab701820cb2014cacb0e3208fc1b487970e8223cc3d0833b10c60e543ac81d1049a00a402f8ab701e615ec06184d1064100a63ac824d061e00a439d40c792521e5a060c7a90e020d745478759006e224c3ce82290022045c04286550ebe0a3c2b180bf95f202ce350886b15fa24ea018c21b002100be2be8357072a045c278402986ae00dc01840138982160c0af83ff08b200a42fd86df0dce21943768673002614242b585b9119200b411a802e8027160c0598ad908b213041ff85fb0dca1a7420e8013049e1b7c432841701361c443d5801f03d2044436680a3103e0db438884c108b217ec372869d049e0ffc20e86df10ca2b6400980a3103e2a0c3f98add0e6902ce0af802900db089c008402988b20ffc2608583016614243dd80fd0daa183c0148a2f0e0206a411a810f00da00f601e814a8167160c21187aa81371d442a8809b044a1d4c3a888930e961d1c15c84e681371d44059809a817b131405cc229002102ce2a880210e25028e1ff826504d6090a050c36d0e8d026e547875481330edc464802f0a121e8a043c35f10f501de03b83ea80f70f1c52d407786ea0fa203ac5370c8101ce1c5833480b70c9419185aa80af06ac19340558b0e084c3ff80b280a7071c4714047873a249a021c27b013a0d1201fc36b04e900f63088432805f14d4017853280730ca418a403582aa11fc076402f80da15e2011c147133e055200dc35f14c900660f98880802f103c2cd40118f1600443c4801710c61d5a00bc01700461d5c00887890f161c5c017801b06b2245c479877d0f0a00dc00c803181ca023457e89c10cfd008e3c5801110c61e22008c01100461df2008c0110f1a006c3c580310f0a0ae443c40318f1600c44898756806300443c6801b0e2e005c0178a030432285c3bc4017802e1c5a017c78111261e2a013c397011a0c12008c011044a1dda011c9290f15004600884630ead00463c5871702be004200dc78b0ae60cec3c5401984461ce200bc20d0eed005611f85c90b9615842ca8529036a082a008c81110c615cc26b8788801f1fec36f86eb0dca) (ReplayFast.packedGroup 6 0x443f641a18e1e0044386419f87a600020cec73100221cba0cdc7d700221f4a0bac313158500760ba8201003a2852066c08d01ca03320ccc3d700010646122800082ff00fc1b58279062e120c194817f11d20614002418f803e160c0f489cc82f70bc40004163822e100c0bd81ef021617b40b18192831b08340b4418b938a286a078c2df02d101f6078807c83131ab400887ef08d220c20c3c4350402097c03f866c80830c5c095829506ca0ac41f980410902078a0c2c3ad11dd060e1d980008297052c0b4417d802215142a084990a3905de1e8847c82e705ec0be85aa82e30044005416f83be0aaa0b6c22502d204b40a5c011041a052c221416b880212f420f4169810a1e9a0a9c771026b004408240dd81ba216a050c77101421d9c09a88d90ec104d63b881130022041411287730992088c014855115ba1c52071c503000103061948361040902ce0da89e281431dc42a880a10ec224a43b840a18ee2004411287730226041426483570606088c0148a730e2901b6284819a805f01b4014401387de150a000c0130b5a054c3ba8735005e04140b587f306060d740008849026a1eac388881f072a024c15c88c5071a20d434686c1008e232c50983e3018200a4071845f01660f3c07b80a08027211c0a987750346211c43f816b0fe6211c00088490b5a054c3ba8735005e041409a8489128220d456e801302d105ae4238153125a1dd20b4c7c1004f087401440018e6a04d43d5822b0052022c05c8169106a054c09a80010eea1e8c00881050f56195c013416982a61dd4489884682cf071426489dc82c30c0c3a64155874202541294153826a16f20a6c36b0256180a077c0ef005104d639a85ad0246211c09a88350022210c0898571090e1fcc11288490283132456e41358246211c08985570eea15c409a8225109104d600888430c3e223c37287f30d3a105423d4123844600a208fc1f50fb100a6014875081af107c20e8123021e13ca050c5370d11026e0a082fc806b00d4060402980521d4c04d8737044a0ea4042402981421d2c22380110e9e026c39b811f010a044c0e284c90aa21184050874b0ae2121c3a1896f0d8221a440b889300521d1a050c0110e9e026c39b811f010a044c0508117156a1a7437282c10be5028604d8737023e0214089811700221d3c23381c50e7e1bf42b8847b0e861c4c01b80a102ca051c10c89f90e7a003c3aa40a181361cdc008874f08ce047c0428113038a184c30a869b0d861e5406b80a0823f026c1d487368137244c008809b0e9d0406008873081f7107c293807188ca1d82017c011108d009e10f87c080231544013853111e61cac44980f50e3a1bec03880110afa00bc43183310e29009e013874100e203ec00885510afa00bc1ca8101010a044c26784da82030e5404989150cf21b944c240fb805e154400880710a6223cc07d889301ea0834042810104461d2a080c35d011a04d207dc8f3023d02f626782650126048405e83390ab215544048ae6817b0484267867f0cf618c442e860915cd02ee0898100802315442b880710a62224c07a8395002223cc41a8735005e123c3ba820d010a044c2678117147e02341118754805f245c01788f30fd100be017872110c607c2017c0710a621c8400887f30aa200bc05e839d01ca15f42d286eb0dca1ba444986050cf21a4c07a8359011a14940e483e50f5e0f7c43680cd079601ac18685ff017502f61ce80e50e06257436f86eb0dca1ba430686ed0c0a19e4349889301ea0d644d9808d0a4a1ebc2ac854b01be0334035830d089202f2038c573067601c447980fb023f218c3b540fb80e2224c08f88f30a6203d4395822b0e9603ec080411f80e223cc4194101841a0212038c02700e21534038814d020202e4049874107fe048448b857110c6115c3b0826515f2047c350873d10d6087457e8736829b01c4431871480e301c40944101844a021207dc571044a1c7a038c20d00e2021411287d480e3083404280c3112615c414582250c89009e44982d2802300443f1857b0b1a218c013811311e6245c3a087e90ec21fc426885510fe20e74017c2230e85009e3f1858d002216cc0138071122e1fc2008c5510fc6163400880270e8223cc43182990202224c16980fb005d04063998011004e15c444982d304461912008c86303f61f8c2c6801081f71ed42b983550226205c1ca84d10ca21d82017c8630202009c11189f903e61d04449802f0a3e057407d89ae820304043008832820316cc038c1fb0b3e218c49180118ae211d42b881d1115e00bc28f853b00c20c3c0388010805f2bac3c94011847e1f8c2b08599041600bc08080fb0021052e431800a820b04143b740a384da028a0a4c2e105c60d020a2c225108104fe0c688a8827b06340c24059831a016209dc18d03c904de0c681868023067c008402f831a08ba00ac819108204cc00a8843005e20fc09b8639143504de4d587ed06ae04143b7807f04461d3c3978135806e034a017c83f105e04d40178112826b15d44e7857d020a1dbc3e9870d066100be417857d072a04143b7802f12e21fb42d088d508f5005640c8841026620fc2b8857306aa205c1ca8221002204d44178015088d04d622b81050ede1344328847b0fd904ce2a8883e820b002441f405b840e164a004c72f0012244c41740098aa2)))) (q (q (ReplayFast.packedGroup 6 0x1de03b80830163224c4224077815e01dc1c8808301532114399871f0ae1013603b80a90b3e013441f808f91260052026c0090152133c0ce81a10336028c08b8023007206e40f58a8d0b06023c057839d01ca169c4aa86df0dd61b9430686050c461a74040804902c626ec2f08555011203142ea8179086602c410980cb01b601341bd8254815f048c03b408f804606e4051808f031102a603b80a5814a052c0a240a5908a004442040a380ee02840118077039a0692041c22500ef008c01c800902d201dc0518083014a07bc26281c508ce0834399839d031a250c39383030ade1c82052c1d900ed028e0e580090072008c0b4807700520b7c0f784c5038a119c2f28583128a0834181877b0e41023e0e881f0810703c403bc00902d2048401c80a300ee035c0a98773098a0e7430f87150dd6039404586310c0a0b140ff80c9151a079c05780dc80ef028c00481690242008c01c80d70dfe1dc40a98773098a009c546885305961b94374869d0d261c545578083014a023c05487670ade1d8407d8303035e01dc12a40d780461e8c00540a3801205a409080230072052c08284c50052002c3d187150ae211043dc88930ecd008e0048039004607b40a880a302be035c0ea81fd0e6621142b88573092e1c7c1b7839083fb235430f41d58246008a06bc1d50029028e0828123014207f40728459098a0ffc10c8a8d001615c42b9892d06aa081c101861f073a223c2c18a7315b21b7c37586e50e060c0408788650c0a19e434e8081083a028c06b42038e3e20740e68202840f1f6c44787c283fb1cc4399892d0e420ae4449839082a307b40118039001200444228171024605443c841ed844a008a0eac83f0ae215cc1b78496804700e40048169004607b40ea82df03de0f8434e86e5041a187c39941d585be07bc26283e10d3a1b9410681d50e6507be00886f483db008c0ecc169012708340374023801205a401c802302a613141f0869d0dca024c3b9861f03ab214c0e5c0271519024e0b480090046054c38a81cb0051008e0048169003e00e40ea8093001604d422c83e10d321a7443286e50c3e1ccc0458657151a18ec0f68022812705a40058135098a0f8434e86e5004e2a3442986570e66024c31241d582d200240148171020a01bc0e5c21f0116065632b8a8c82a30e7414640c5832a031410a40a3814626ca01cc039067e086a01cc151007106ae04683a106b6099450e402b839600aa0c8c1b103aa076205ec3ad05f100e600480bd03221dc442281ef03560864546858300720ffc22e8a32807307344f181590cce286c1af8038835706441b981aa83df06440d581bb82260dca0d5c73103230db405ec0bd001215443b8884510360e842768731011a064408b84cf06921fbc0e6821913c62a342c184d102b6060c1b284fe8323154408984ec831b06740aac11b08ce13040aa40bd824605a4221836d024605a42218169005e0024008812d031a1dcc3b38105012602f43b0802706ce2a342bb8657088106360c6812c827b11ec2bb40dd835607ac0c8813d042d01c6004818900e20412004c20f042220cc06e81bb073a20c400880090e5624b407287e915ba216c4b8868d10d222ec0f741f188ee07c416e81fc83df00c43db4151841207341da8151131e086a0ddc551106103be18b847703de004c22840dd840e083c07780dd10621cac010800881bb03bc107802f042220cc10387a1039a20c4395892d0022002444987e912e21e8c40a870506ba0c0c22f83950b3a089c34680dc81df083c1088833005e088c2be80ef106224b400880090fd21e8c4b8822108be1b7c53686ed037624c44ac42238446083e103820f0f41089e1088833049a009c0dd87b70b062512111c0ef04110886108883312e2238210ec4a309421faa093c573069a049a10dc183024d084610888310aa20044417820700421caa108c33f024e2bac418420f8ed60834395419f833e049a079c3c501e508263d881fa840f20c42a88123044a20cc008882f0226081c3b5861f0dce19cc0b389290fd1081e11288330246004408989710aa21cac008882f15ba24b43f4413d827a082a102c1b103b507f60dc81d303f207f2101c7870d6908060c181da83fb06e40ec41fb839a09320f0c4d10015074e0e98060823f124418b889a8027004c00cc15f02e1004e0b6801100320b241be838106fe04041b981f3024e044c09f811f0ad2102421481e113c605740e881b5002609320f0c2f5047a092418e81e10a85049e0e681da8033004422182e302da0a6c00c83c1024e004409183728033128c2528011088600640b441f98aba06dc0d880050899052e1128531029606720fbc479121107c623b88c2810f0f1404341ef88ee14f20f6c5010a1207ae0d5819103b1052619481490c9903ce28081d68187030c07941e581860efa02cc0c300b100a6115802883c716cc1ec41e18b6614ba0eec5b30a5500062e2800083b7172400041d98b8e00020ebc5cb00010756290800083a7091c00041cd847e00020e5c51f0001070e28b80008373146c00041b78b2e00020d8c595000106ae2cc800081b3118406c40cd872e03320a1c143050104c62338130814f15ac0534073864601ca0d4c20d020903e620480f881230d6c048406580220a8a006c065001906960f988388013004400441a38fde) (ReplayFast.packedGroup 6 0xcbc00c8031801e00f4034870b00d200f4007881b0226021400f800d01ea0044383800910aa01b43b3804f00621f943d9846503d2214c36f86e70c1a1bb4339809880db00f4034881b0e4e003c05d4069801e01b4038812d005e02e40344071801e01b40898085001a00242be8089026a130401780950742228436f86e50cf21a7442f808b009e01c419d863c811701b40448135001e003401783a10012044c0428095098215f445086e50cf21a7442f80830ec10226007807380da044c0428009041a0634017406d80161cc4007815f037501a638f843f0aed015e007802e807b003c01e8055822605a201ec03d02be0db4221403d86da002a016ca4b07862992014c97d0037078c1a94019801a00640a980a10ded006600b800d001e002c0898135003200843934019801e044c006802101a1005e007800b0226003409a803d001a003c089802c801f003c2a88019001a15f400b80090052119c4688055001a00a400b80090032006c38187c30145015600b800d003215f4004802908ce006c0108a2706061c8200cc00f0aa2003c4498019002e00a4004801b072219c4034403d80421cca016c02100dd00a6007800d002e002401480a100aa15f43d183ff08b215ac04588650dda00b44d0895913b2015c06d8ad90c1e043c0e3803c80ab003c2a8800f112600a400d839100aa01a611287f080ab005c01480a1001e0c0c3d18009002e1314036800c8053003c00d800d0012005c0b480290afa01a41b6812115b201c402a87a30ecd01c63d1876080d3003c004800d005215f40b48121002e2b6400d84c5009211941818a2f0042114a024c0210e4100a6007889300521544007402982d2006c01480490fe100a60b4800f0036003400b8009005201a418186cb0f461d9c1fd88b1123901a63b087e50f46025410f81948093002400b800d06061b2c00d800f00d2048426287db103a09941fd874506ae1a8434e850d0a0a196c43586930d860a7c0398053009101a6298800908b21e8c038400f801a005c00487d70e1e0204005800f151a0176034821902d10156090864e809309441cd864b0796279c2a3401b8036003400b80550036020c044801b80360a640048017098a00343eb870f010215f42fd86eb0dca1b9c311869d0ce60124197800b022e0714233800f021604c432981930c16109c0cb850d009609ba024c081001a15f400b8009003617ec37386730dca1a7437586230dbe1c3c3eb8299098a206c0058117038a119c0078a270092047408581310326065c0b5850d0302186c30e85d50cd6017415b80b708360c2a040c845044a0076078800a8037003400b8009003615f400e8081009e0d9c05285b702790296050816902422b6409e40a3801e1e42045c009002e003426281ce803b020400b800d001200740408089811224b40504089802e003449686f68103005c006801b00121f5c387800b001e072a00dc01b0102020e1b38572810300a442240778fd608741b881b503b90156004801d8b6e1dea00dc1230033005c00680210251005e0408133011200e404080110116206c00c801b01420624004811700ee020c0d181a1033600342be84cf06be0ca400e8389074a0eb426a85a712aa0a6c20086df0dca183434e842704be098c13483450cce07d400b8a8d00aa08c40ac89e2803b0d7c0a4864d05f20c4c1da81d102f9006e00881df08f2053c333801b003a004c1f681f6803b0044333825b068e1a4400e401b84b60d14144801c803301dc01c80110116206c0448081001a15f4004801901421264268838906be006c32681d102e9022e04481a30202003403b857d0012133c0d5808281130204008808b10360dac044812b029a03bc05e83a501d9022603b80810022022c40d803901120284006857d001213441c48621076a074418b836b07ea0ca400d83d104ae09cc16b85190a821294028408b8102004400680770afa002404183a103c2050a044c08102da047c0b78013027e1284139801a810300e40cd81a1033a02240828083010202240a28038811306740d0819b007201dc041817101031e44004800d117a1bac31184cf022e0124372869d0c0a1b7c376860d073a03940b187cf0102178404485d3037a142a041c123007101de052803880d30b7c0054039807205a4026c0110352067201cc0f10145008e0db819903b50036011811302d2020c026807700720024011820d0146223c0058069001a00c4546400d873a13042d486eb0c62002c04580e50c0a228c06486df003e063c4b2808101be02d40928111143e0032034c6ff125a1c0a006c39d098216a437386730dd6179c36f8865111e03944b085e900d211042bb835514e60034056406987fe0b4454480690af1028e09a800a8107020c0048077004605a4398819d005e0554570408380ee00e4026839d0012008c04187270df61c54398819d150613042d485730ae21c8437386e906aa115c18186730d26039c1f180f712860fac06a8578810701dc01c80090e2a1cc40ce82b9018d01de04180770161020e02680770152207203bc023017101360178023814601340e2800908ce131408b8023007201dc057839d0c3e225c4aa89430dbe1bac37286c106021834311869d0262064c127852713ae042c0d3854f0aaa144c35c86bd0c32151c31f8181016a084c1bd83c90471)) (q (ReplayFast.packedGroup 6 0x3c1ad801107210016000800b0afa000c0048113000a0a4c00a883f099207140438584801f002410c8a8d000e002c39887d70e1e0034089800f143601fc008881b000215f455f8a0d10ee0e342aa832504ce098436f817310de16ac28784bf093d0046004800f1436002c0af800302260014194835f0cce0274062804f008a074402c807c800f00143f740038012000c2b882250246001c00c8732800f0024001812300e202842b8845702260e7400381610012000c1128011011d001e00480130006048c1ce8219151a160c2b9835500e202842b88457039a044c00287210346039426481c5111603cc0674003801206cc00080130012048c00287ef02261cc40a0883f0016057c0e689e3001e008c50d81d100ca0934061807900be15040ae81c30006001c04c805713d9004e0048017002615c41128733001a0066449871f0721004e0008017001201c4050801100260056000859f0012044c06c8014802f00240d980090e62048c00287ef06ba002c01b800f143601fc069400f81120022006c123001300742a8801d0ae2003c0068893001200ec5768732801300740048126801f000400e8085001a0e740048071000a15cc44983551532013400780170df61c8439383030c860e3434686c101ce232c1f184c301c201d200bc005003a01c40068085112615cc1aa8a99009a0834007c7150ec21d9c47d86430d190036006855100390036006800f003a02141068128801f007403880e8801b0074042802f007201c40028573004e224c1aa873d05821b9c339800d02ce0d2a006c00109921d9416086e70ce6014c37486930dca19e42c187150ec21d9c1818395155e29c40df88cb0122132c08680d509bd002600e8551000200e400c830308be0034004801b0251002600085090afa0022006c0010072006422f83030a12005c00e8085003e02e400d871d0df61ccc393857d001e0d5c1ca82f301a2226425b871507960f1c0e085470972295430386bf0d821b2442c88690d26132c4ad88cb001a0424075803304ce025c03385d88037008401c401980720014024401780020074009c0050526290c194836310fe006c0148383005a022a007c0010afa02fc26386e70ce629ea006c0010a12219437680a700f616aa004c4c9145d0016494801d044a0034041884500020014298801d001200341b2818305d6074c10081d7036202cc2944009803a0014089800101b2002a002c005003a003400a8069062e07442a2801302ee0192002c001001a0dac01e832900e60e24002801d0086002400780a1002e142423080b7022623340e28a34802f030441f400586d60ca4062803f01c6060c175800503a60812006c929108a003414c801d002e006439880010226002c40d8025039a278c0448a1b13da000c0ae805f035a030c1264025800202341ac839d01b2256c32186eb0dca1a343028679008e033419e82cf009601ac030401983e600d402a805a802f00f4194807301760d84021800900a20e040f282bb05c6026c04c400f80aa02ba006c92902460072000c0ad003a089400687ef0002211400e800b02be003c40d87d70e1e048c089805d151a00640e6806d002e278c0c8883f028e056c14d83b5059a07ec09d80630e62160c1d084c90b4e1b9433c86eb0c2e181436f846b038a02341ad803701be02444a581c9071e05940b98555020e0454283849e803321142be805d151a00740898123001e206c1d0800d0fde002c3eb870f0e6202341ad8019107e13240e2846b11c219f4199859d0876289c067838d0dbe152c13086f1060e162c30683b68033007400680a30112007400780a91436031c012806e801b007405a8077003a029400685310032024a006c01d016a0294000800b02be010441f4001908a00343f7801d0016048c0898031000220fc30f888702cd00c600e81f30226048c007881b06ae002c054895b00621b9433c8089017901de0e680aa801b007405a8299001a05643584061861a19a4030406d814605ec05481b9016207e2018c00f10360e5422b80a302c220fa000c00f015206e405180b103f20254000819900c900660548030801f01b400c800f0885006600c806d813e21fa018c0a500ed006600c81f3022602a4194803100da056408180ff009e086402f8136801327f400440c78db20022062c185001103060bf8008817b061c00440bb81820022032c065001102de07e8008816b03e4004403b80760022058c119001100fe01f8008815f16d400440ad888e002204dc09b001102a62048008814b11c400440a388da002204fc46f001102664fd8008812b0a1c004409384fa0022045c42b001102264e2800880e71624004400d801a0e8a038c913001101be21a800880db04bc004406989060022030c00d04e1015e13f800880ab04e4004403d84f2002201ac48b001100c6004866703150066007809e802f06dc0cf400f806a0022006c4170013003c00b80091036044c042803105fe0062004c055001e044c0b48093001a01a44428009001e044c0b480550236015c0188061033a1ccc260857d073a094c03f803c80d31cc4030c00f022605a410680559126002a01ec3630652237c1a2838904be10e200bc031007a005c007805502260214106806f0e6600f6007807300790156398803d001e083402a404f85ea01840ab89e2807b) (q (ReplayFast.packedGroup 1 0x15440404001800600240f98005039a082c0038001030608040eb81b1036a14a2003c003039a060c0eb81d10055001600185510012001c0068731000a) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446642 : (runProg 6 (evenMask 217) (s2446642,get4 s2446642 0) p2446642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h28 h58 h60 h64 h75 h91 h94 h96 h107 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2446642 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1338 u92 92) u122 122),(R u57 Z2493 57),Z3447⟩,⟨Z441,Z1757,Z2684,Z3733⟩,⟨(R u65 Z849 65),Z2025,Z2806,Z3903⟩,⟨(R Z1049 u5 5),(R u101 Z2310 101),(R u57 Z3111 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4147,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 (R u94 Z1537 94) 96),Z2564,Z3531⟩,⟨(R (R Z488 u73 73) u76 76),Z1840,(R u101 Z2729 101),Z3782⟩,⟨Z882,Z2064,Z2843,(R Z3948 u76 76)⟩,⟨(R u7 Z1135 7),Z2348,(R (R Z3179 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4163,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u96 Z1588 96),Z2614,Z3613⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u101 Z1895 101),Z2764,Z3827⟩,⟨Z910,(R Z2164 u122 122),(R Z2909 u128 128),Z3967⟩,⟨Z1189,Z2380,Z3237,Z4064⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1723,Z2654,Z3663⟩,⟨Z762,(R u101 Z1937 101),Z2790,Z3874⟩,⟨(R u28 Z972 28),(R u107 Z2251 107),(R u121 Z2941 121),Z3987⟩,⟨Z1227,Z2450,Z3336,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z4127 u60 60),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u91 (R u75 Z1384 75) 91),(R u121 Z2516 121),Z3477⟩,⟨Z451,Z1761,Z2688,Z3757⟩,⟨Z866,Z2031,Z2811,Z3925⟩,⟨(R Z1074 u69 69),Z2329,(R u57 Z3123 57),Z4013⟩⟩,⟨⟨⟨Z87,Z4151,Z87,Z87⟩,(R u96 (R u94 Z1541 94) 96),Z2568,Z3564⟩,⟨(R u28 Z562 28),Z1860,(R u101 Z2738 101),Z3787⟩,⟨Z891,(R u121 (R u107 Z2093 107) 121),Z2855,(R Z3953 u76 76)⟩,⟨(R u7 Z1146 7),Z2361,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨Z261,Z4167,Z261,Z261⟩,(R u96 (R u94 Z1634 94) 96),Z2618,Z3641⟩,⟨(R Z675 u30 30),(R u101 Z1901 101),Z2768,Z3831⟩,⟨Z921,(R u107 (R u75 Z2200 75) 107),(R u57 Z2920 57),Z3973⟩,⟨Z1201,Z2386,(R (R Z3260 u123 123) u128 128),Z4084⟩⟩,⟨⟨(R u7 Z337 7),Z1728,Z2663,Z3691⟩,⟨Z776,Z1958,Z2794,Z3878⟩,⟨Z1000,(R u107 Z2257 107),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3992⟩,⟨(R u57 Z1242 57),(R Z2460 u64 64),Z3372,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4131,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1469 u30 30),(R u121 Z2529 121),Z3501⟩,⟨Z455,(R Z1787 u43 43),Z2692,Z3761⟩,⟨Z873,Z2050,Z2829,Z3937⟩,⟨Z1086,Z2339,(R u121 Z3137 121),Z4018⟩⟩,⟨⟨⟨Z156,(R Z4155 u60 60),Z156,Z156⟩,Z1553,(R Z2588 u122 122),Z3570⟩,⟨Z602,Z1869,Z2748,Z3801⟩,⟨Z901,Z2126,Z2859,(R (R Z3957 u60 60) u76 76)⟩,⟨(R u71 Z1167 71),Z2368,(R (R Z3205 u122 122) u128 128),Z4055⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3651⟩,⟨Z700,(R u37 Z1907 37),Z2772,Z3837⟩,⟨(R u91 Z948 91),(R u107 (R u75 Z2214 75) 107),(R u57 Z2924 57),(R Z3977 u60 60)⟩,⟨(R u96 Z1217 96),(R u107 Z2409 107),Z3318,Z4091⟩⟩,⟨⟨(R u71 Z362 71),Z1735,Z2676,Z3701⟩,⟨(R u96 Z804 96),(R u37 (R u7 Z1974 7) 37),Z2798,Z3882⟩,⟨(R Z1020 u92 92),Z2266,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z3996 u60 60)⟩,⟨(R u57 Z1254 57),Z2474,Z3385,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4136,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 (R u94 Z1527 94) 96),Z2548,Z3519⟩,⟨Z483,Z1818,Z2697,Z3775⟩,⟨Z878,Z2055,Z2836,(R Z3942 u76 76)⟩,⟨(R u94 Z1111 94),Z2343,(R u121 Z3144 121),Z4023⟩⟩,⟨⟨⟨Z179,(R Z4159 u60 60),Z179,Z179⟩,(R (R Z1578 u27 27) u32 32),(R Z2593 u122 122),Z3596⟩,⟨(R Z621 u5 5),(R u101 Z1889 101),Z2757,Z3820⟩,⟨Z905,(R Z2141 u58 58),(R Z2885 u64 64),Z3961⟩,⟨Z1177,Z2374,(R Z3233 u64 64),Z4060⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1698 65) 101),Z2648,Z3656⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),Z2781,Z3861⟩,⟨(R u91 Z958 91),Z2236,(R u57 Z2928 57),Z3981⟩,⟨(R u96 Z1223 96),(R Z2432 u79 79),Z3327,(R Z4098 u60 60)⟩⟩,⟨⟨(R u71 Z369 71),Z1752,Z2680,Z3710⟩,⟨Z833,(R u101 (R u71 Z2000 71) 101),Z2802,Z3886⟩,⟨Z1025,(R u37 Z2291 37),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4001⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2486 u128 128),Z3437,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z1378 91),(R u57 Z2497 57),Z3456⟩,⟨Z443,Z1758,Z2685,Z3752⟩,⟨Z859,Z2028,Z2807,Z3915⟩,⟨Z1056,(R u101 Z2316 101),(R u57 Z3112 57),Z4010⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4148,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 (R u94 Z1538 94) 96),(R Z2565 u58 58),Z3534⟩,⟨(R (R Z489 u73 73) u76 76),Z1842,(R u101 Z2732 101),Z3783⟩,⟨Z883,(R u57 Z2070 57),Z2845,(R Z3949 u76 76)⟩,⟨(R u7 Z1137 7),Z2349,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4029⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4164,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u91 Z1590 91),Z2615,Z3620⟩,⟨Z652,(R u101 Z1896 101),Z2765,Z3828⟩,⟨Z911,(R Z2166 u122 122),(R Z2910 u128 128),Z3968⟩,⟨Z1194,Z2381,Z3251,Z4079⟩⟩,⟨⟨Z334,Z1724,Z2657,Z3665⟩,⟨Z765,(R u101 Z1939 101),Z2791,Z3875⟩,⟨Z977,(R u107 Z2252 107),(R u121 Z2942 121),Z3988⟩,⟨(R u96 Z1228 96),(R Z2456 u64 64),Z3337,Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u121 Z2519 121),Z3486⟩,⟨Z452,Z1762,Z2689,Z3758⟩,⟨Z868,Z2033,Z2813,Z3927⟩,⟨(R Z1075 u69 69),Z2330,(R u57 Z3124 57),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4152,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 (R u94 Z1542 94) 96),Z2570,Z3566⟩,⟨(R u28 Z563 28),Z1865,(R u101 Z2740 101),Z3789⟩,⟨Z892,(R u121 Z2096 121),Z2856,(R Z3954 u76 76)⟩,⟨(R u7 Z1149 7),Z2362,Z3192,Z4033⟩⟩,⟨⟨Z264,(R u96 (R u94 Z1635 94) 96),Z2630,Z3644⟩,⟨(R Z676 u30 30),(R u101 (R Z1904 u69 69) 101),Z2769,Z3832⟩,⟨(R Z938 u27 27),(R u107 Z2201 107),(R u57 Z2921 57),Z3974⟩,⟨(R Z1203 u32 32),Z2392,(R (R Z3262 u123 123) u128 128),Z4086⟩⟩,⟨⟨(R u7 Z338 7),Z1729,Z2666,Z3692⟩,⟨(R Z779 u32 32),(R u37 (R u7 Z1962 7) 37),Z2795,Z3879⟩,⟨Z1006,Z2260,(R u57 Z3010 57),Z3993⟩,⟨(R u57 Z1244 57),(R Z2461 u64 64),Z3375,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1470 u30 30),(R u121 Z2532 121),Z3509⟩,⟨Z456,(R Z1791 u43 43),Z2693,Z3762⟩,⟨Z875,Z2051,Z2832,(R Z3939 u76 76)⟩,⟨(R Z1098 u30 30),Z2340,(R u121 Z3138 121),Z4020⟩⟩,⟨⟨⟨Z157,Z4156,Z157,Z157⟩,Z1568,(R Z2589 u122 122),Z3589⟩,⟨Z605,Z1870,Z2753,Z3803⟩,⟨Z902,Z2135,(R Z2880 u64 64),(R Z3958 u76 76)⟩,⟨(R u71 Z1171 71),Z2369,Z3211,Z4056⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z3652⟩,⟨(R u7 Z707 7),(R u37 Z1909 37),Z2773,Z3841⟩,⟨Z950,(R (R u107 Z2217 107) u123 123),(R u57 Z2925 57),Z3978⟩,⟨(R u96 Z1219 96),Z2411,Z3319,Z4095⟩⟩,⟨⟨(R u71 Z365 71),Z1749,Z2677,Z3706⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 (R u71 Z1988 71) 101),Z2799,Z3883⟩,⟨(R Z1021 u92 92),(R Z2275 u76 76),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3997⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2476,Z3388,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4137 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 (R u94 Z1528 94) 96),Z2560,Z3521⟩,⟨Z484,Z1822,Z2700,Z3776⟩,⟨Z879,Z2056,Z2837,(R Z3944 u76 76)⟩,⟨(R u94 Z1117 94),Z2344,(R u121 Z3149 121),Z4024⟩⟩,⟨⟨⟨Z180,Z4160,Z180,Z180⟩,(R u96 (R u91 Z1580 91) 96),Z2594,Z3608⟩,⟨(R Z625 u5 5),(R u101 Z1890 101),Z2758,Z3823⟩,⟨Z906,(R Z2142 u58 58),Z2886,Z3962⟩,⟨Z1182,Z2377,(R Z3234 u64 64),Z4061⟩⟩,⟨⟨(R u7 Z314 7),(R u101 (R u65 Z1703 65) 101),Z2650,Z3658⟩,⟨(R u7 Z725 7),(R u101 Z1933 101),Z2783,Z3866⟩,⟨(R u91 Z961 91),Z2238,(R (R u57 Z2929 57) u58 58),Z3983⟩,⟨Z1224,Z2435,Z3328,Z4099⟩⟩,⟨⟨(R u71 Z370 71),Z1753,Z2681,Z3712⟩,⟨(R u65 Z840 65),Z2011,Z2803,(R Z3895 u76 76)⟩,⟨Z1028,Z2299,Z3105,Z4004⟩,⟨Z1288,(R Z2487 u128 128),Z3439,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4125,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 (R u75 Z1379 75) 91),(R u57 Z2499 57),Z3458⟩,⟨Z444,Z1759,Z2686,Z3753⟩,⟨Z864,Z2029,Z2808,Z3918⟩,⟨(R Z1072 u69 69),(R u101 Z2317 101),(R u57 Z3117 57),Z4011⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4149,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 (R u94 Z1539 94) 96),(R Z2566 u58 58),Z3545⟩,⟨(R u28 Z558 28),Z1843,(R u101 Z2734 101),Z3784⟩,⟨Z884,(R u57 Z2074 57),Z2850,(R Z3950 u76 76)⟩,⟨(R u7 Z1139 7),Z2356,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4030⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R Z4165 u60 60),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R u91 Z1592 91),Z2616,Z3632⟩,⟨Z657,(R u101 Z1898 101),Z2766,Z3829⟩,⟨Z915,(R Z2167 u122 122),(R Z2911 u128 128),Z3970⟩,⟨Z1195,Z2382,(R (R Z3258 u123 123) u128 128),Z4080⟩⟩,⟨⟨(R u7 Z335 7),Z1726,Z2659,Z3668⟩,⟨Z771,(R u101 Z1941 101),Z2792,Z3876⟩,⟨Z993,(R u107 Z2254 107),(R u121 Z2943 121),Z3989⟩,⟨Z1231,(R Z2458 u64 64),Z3338,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4129,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1408 28),(R u121 Z2523 121),Z3488⟩,⟨Z453,Z1763,Z2690,Z3759⟩,⟨Z869,Z2034,Z2815,Z3931⟩,⟨Z1076,Z2335,(R u121 Z3132 121),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 Z1546 94),Z2574,Z3568⟩,⟨(R Z568 u11 11),Z1866,(R u101 Z2742 101),Z3791⟩,⟨Z894,(R u121 (R u107 Z2102 107) 121),Z2857,(R Z3955 u76 76)⟩,⟨(R u71 Z1161 71),Z2366,(R u94 Z3193 94),Z4052⟩⟩,⟨⟨Z267,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2641 u123 123),Z3645⟩,⟨(R Z678 u30 30),Z1905,Z2770,Z3833⟩,⟨(R u91 Z945 91),(R u107 (R u75 Z2203 75) 107),(R u57 Z2922 57),Z3975⟩,⟨(R u96 Z1213 96),(R Z2404 u43 43),(R Z3263 u123 123),Z4089⟩⟩,⟨⟨(R u7 Z344 7),Z1732,Z2674,Z3694⟩,⟨(R u96 Z798 96),(R u37 (R u7 Z1971 7) 37),Z2796,Z3880⟩,⟨(R Z1017 u92 92),Z2261,(R (R (R Z3024 u27 27) u43 43) u60 60),Z3994⟩,⟨(R u57 Z1245 57),Z2465,Z3382,Z4110⟩⟩⟩,⟨⟨⟨⟨Z61,Z4134,Z61,Z61⟩,(R Z1472 u30 30),Z2537,Z3510⟩,⟨Z459,(R u107 Z1799 107),Z2694,Z3763⟩,⟨Z876,Z2053,Z2833,(R Z3940 u76 76)⟩,⟨(R Z1101 u30 30),Z2341,(R u121 Z3142 121),Z4021⟩⟩,⟨⟨⟨Z159,Z4157,Z159,Z159⟩,Z1569,(R Z2591 u122 122),Z3591⟩,⟨Z609,(R u37 Z1875 37),Z2754,Z3806⟩,⟨Z903,(R Z2138 u58 58),(R Z2881 u64 64),(R Z3959 u76 76)⟩,⟨(R u71 Z1174 71),Z2372,Z3231,Z4058⟩⟩,⟨⟨Z286,(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z3653⟩,⟨(R u7 Z714 7),(R u37 Z1911 37),Z2776,Z3854⟩,⟨(R u91 Z952 91),Z2223,(R u57 Z2926 57),Z3979⟩,⟨Z1220,(R u107 Z2414 107),Z3321,Z4096⟩⟩,⟨⟨(R u71 Z366 71),Z1750,Z2678,Z3707⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z2800,Z3884⟩,⟨(R Z1022 u92 92),(R u37 Z2278 37),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3998⟩,⟨(R u121 Z1270 121),(R Z2482 u128 128),Z3390,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 (R u94 Z1529 94) 96),(R Z2562 u58 58),Z3524⟩,⟨Z486,Z1825,(R u37 Z2716 37),Z3778⟩,⟨Z880,Z2057,Z2839,(R Z3946 u76 76)⟩,⟨(R u94 Z1120 94),Z2345,Z3155,Z4025⟩⟩,⟨⟨⟨Z183,Z4161,Z183,Z183⟩,(R u96 (R u91 Z1584 91) 96),Z2611,Z3611⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u101 Z1891 101),Z2760,Z3825⟩,⟨Z908,(R Z2143 u58 58),(R Z2906 u128 128),Z3964⟩,⟨Z1183,Z2378,(R Z3235 u64 64),(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1704 65) 101),Z2651,Z3660⟩,⟨Z758,(R u101 Z1934 101),Z2784,Z3868⟩,⟨(R Z966 u67 67),Z2241,(R u121 Z2939 121),Z3985⟩,⟨(R u96 Z1225 96),Z2437,Z3333,Z4100⟩⟩,⟨⟨Z386,Z1754,Z2682,Z3713⟩,⟨(R u65 Z845 65),Z2022,Z2804,Z3897⟩,⟨Z1032,(R u101 Z2304 101),(R u57 Z3106 57),Z4005⟩,⟨(R u28 Z1302 28),Z2488,Z3445,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R Z4126 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u91 (R u75 Z1381 75) 91),(R u57 Z2503 57),Z3470⟩,⟨Z450,Z1760,Z2687,Z3756⟩,⟨Z865,Z2030,Z2810,Z3921⟩,⟨(R Z1073 u69 69),Z2325,(R u57 Z3118 57),Z4012⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4150 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 (R u94 Z1540 94) 96),(R Z2567 u58 58),Z3563⟩,⟨(R u28 Z560 28),Z1844,(R u101 Z2736 101),Z3786⟩,⟨Z887,(R Z2086 u43 43),Z2853,(R Z3951 u76 76)⟩,⟨(R u7 Z1145 7),Z2358,(R (R Z3183 u30 30) u58 58),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z247,(R Z4166 u60 60),Z247,Z247⟩,(R u91 Z1597 91),Z2617,Z3635⟩,⟨(R Z673 u30 30),(R u101 Z1899 101),Z2767,Z3830⟩,⟨Z917,(R Z2168 u122 122),(R u57 Z2919 57),Z3971⟩,⟨Z1198,Z2385,(R (R Z3259 u123 123) u128 128),Z4082⟩⟩,⟨⟨(R u7 Z336 7),Z1727,Z2660,Z3670⟩,⟨Z773,Z1957,Z2793,Z3877⟩,⟨Z999,(R u107 Z2255 107),(R u121 Z2944 121),Z3990⟩,⟨Z1235,(R Z2459 u64 64),Z3339,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1447,(R u121 Z2525 121),Z3500⟩,⟨Z454,Z1765,Z2691,Z3760⟩,⟨Z871,Z2048,Z2817,(R Z3933 u60 60)⟩,⟨Z1077,Z2336,(R u121 Z3136 121),Z4016⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,(R u94 Z1551 94),Z2580,Z3569⟩,⟨Z599,Z1867,(R u101 Z2746 101),Z3792⟩,⟨Z899,Z2117,Z2858,(R Z3956 u76 76)⟩,⟨(R u71 Z1165 71),Z2367,(R u94 Z3204 94),Z4053⟩⟩,⟨⟨(R Z269 u5 5),(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3647⟩,⟨(R u94 Z690 94),(R u37 Z1906 37),Z2771,Z3835⟩,⟨Z947,(R u107 (R u75 Z2205 75) 107),(R u57 Z2923 57),Z3976⟩,⟨Z1215,(R Z2408 u43 43),Z3317,Z4090⟩⟩,⟨⟨(R u71 Z361 71),Z1734,Z2675,Z3696⟩,⟨(R u96 Z800 96),(R u37 (R u7 Z1973 7) 37),Z2797,Z3881⟩,⟨(R Z1018 u92 92),Z2263,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3995⟩,⟨(R u57 Z1253 57),Z2472,Z3384,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4135,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1499,Z2541,Z3515⟩,⟨Z460,(R Z1814 u67 67),Z2696,Z3764⟩,⟨Z877,Z2054,Z2834,(R Z3941 u76 76)⟩,⟨(R Z1102 u30 30),Z2342,(R u121 Z3143 121),Z4022⟩⟩,⟨⟨⟨Z161,Z4158,Z161,Z161⟩,(R (R Z1574 u27 27) u32 32),(R Z2592 u122 122),Z3593⟩,⟨Z612,(R u37 (R Z1888 u5 5) 37),Z2755,Z3816⟩,⟨Z904,(R Z2140 u58 58),(R Z2884 u64 64),Z3960⟩,⟨(R u71 Z1175 71),Z2373,(R Z3232 u64 64),Z4059⟩⟩,⟨⟨Z289,(R u101 (R u65 Z1692 65) 101),Z2647,Z3654⟩,⟨(R u7 Z719 7),(R u37 Z1912 37),Z2780,Z3855⟩,⟨(R u91 Z954 91),Z2234,(R u57 Z2927 57),Z3980⟩,⟨Z1221,(R u107 Z2420 107),Z3322,(R Z4097 u60 60)⟩⟩,⟨⟨(R u71 Z367 71),Z1751,Z2679,Z3708⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z2801,Z3885⟩,⟨Z1023,(R u37 Z2281 37),(R (R (R Z3103 u92 92) u123 123) u128 128),Z3999⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2485 u128 128),Z3436,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4139,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 (R u94 Z1530 94) 96),(R Z2563 u58 58),Z3525⟩,⟨(R (R Z487 u73 73) u76 76),Z1839,Z2722,Z3780⟩,⟨Z881,Z2058,Z2841,(R Z3947 u76 76)⟩,⟨Z1125,Z2346,Z3158,Z4027⟩⟩,⟨⟨⟨Z186,(R Z4162 u60 60),Z186,Z186⟩,(R u96 (R u91 Z1586 91) 96),Z2613,Z3612⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u101 Z1892 101),Z2762,Z3826⟩,⟨Z909,Z2158,(R Z2907 u128 128),Z3966⟩,⟨Z1186,Z2379,(R Z3236 u64 64),Z4063⟩⟩,⟨⟨(R u71 Z321 71),Z1712,Z2653,Z3661⟩,⟨Z759,(R u101 Z1936 101),Z2788,Z3873⟩,⟨Z970,(R u107 Z2250 107),(R u121 Z2940 121),Z3986⟩,⟨(R u96 Z1226 96),Z2439,Z3335,Z4102⟩⟩,⟨⟨Z440,Z1755,Z2683,Z3715⟩,⟨(R u65 Z847 65),Z2023,Z2805,Z3899⟩,⟨(R Z1046 u5 5),(R u101 Z2307 101),(R u57 Z3110 57),Z4007⟩,⟨(R (R Z1313 u30 30) u58 58),(R u57 Z2490 57),Z3446,Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446642 ok2446642)
