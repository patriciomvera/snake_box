import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (lf 106114751733905) (lf 123709890928797) (lf 9445881521099733975230)) (node (node (lf 14026940553) (lf 15033172040) (lf 14026940553) (lf 14026940553)) (lf 1581121) (lf 108203214782563847118798886) (lf 3522861)) (node (lf 4228128799) (lf 6241787981) (lf 139104396091621) (lf 3424613)) (node (lf 89464347790445215167578120) (lf 12618104422856248672278) (lf 13651140118577370775602) (lf 14228185172))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 532521) (lf 105785658223678075989245982) (lf 1157564759124213952)) (node (node (lf 1745043) (lf 16107823216) (lf 1745043) (lf 1745043)) (lf 1728707) (lf 62129454243881) (lf 3162439)) (node (lf 14966841503) (lf 663631) (lf 69826572574827) (lf 3408241)) (node (lf 26941055131685) (lf 123159866687700) (lf 2023655) (lf 102264782405656))) (node (node (node (lf 92369178402950) (lf 13893107776) (lf 92369178402950) (lf 92369178402950)) (lf 2072763) (lf 1585320401457250336) (lf 3178761)) (node (node (lf 14429708439) (lf 138552827412566) (lf 14429708439) (lf 14429708439)) (lf 56630687899719) (lf 7449960547) (lf 3260753)) (node (lf 123708011454623) (lf 101553901350691461298487312) (lf 9372022478413690945710) (lf 3375485)) (node (lf 7449468971) (lf 14967070931) (lf 17114816747) (lf 94568469331996))) (node (node (node (lf 1695889) (lf 14362894422) (lf 1695889) (lf 1695889)) (lf 69823216705583) (lf 7181492323) (lf 3408153)) (node (node (lf 17044376608787) (lf 139654889193596) (lf 17044376608787) (lf 17044376608787)) (lf 745551) (lf 59930565189677) (lf 3359067)) (node (lf 55528357437477) (lf 14698602707) (lf 1153054011731837136) (lf 10470088732)) (node (lf 35737416622125) (lf 68725987057741) (lf 2089087) (lf 94569274638376)))) (node (node (node (node (lf 1335431) (lf 11543314476) (lf 1335431) (lf 1335431)) (lf 7084346957107568115856) (lf 139103053652125) (lf 141304359002353)) (node (node (lf 7674638256168252833928) (lf 16912449608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953575601) (lf 131407143297191) (lf 3277119)) (node (lf 4228112407) (lf 7315497029) (lf 139104396091565) (lf 3359079)) (node (lf 11342758024) (lf 122610110881991) (lf 16779231442) (lf 15301640199))) (node (node (node (lf 1630343) (lf 116560715481146) (lf 1630343) (lf 1630343)) (lf 11584834533905444192282) (lf 140202833862871) (lf 3227907)) (node (node (lf 1745053) (lf 17047347326) (lf 1745053) (lf 1745053)) (lf 46734143692805) (lf 7584161893) (lf 3408201)) (node (lf 35736342749213) (lf 1712335) (lf 69826438324271) (lf 3359091)) (node (lf 59926672416805) (lf 6376104027) (lf 8523849851) (lf 10201137176))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953428125) (lf 141302345490653) (lf 3326221)) (node (node (lf 1677910025) (lf 131956428636256) (lf 1677910025) (lf 1677910025)) (lf 1035941177349128326) (lf 16040960235) (lf 3375445)) (node (lf 123708011454617) (lf 1008921229322190992) (lf 62129856716849) (lf 3473789)) (node (lf 11879702699) (lf 16846119067) (lf 2072701) (lf 13087506460))) (node (node (node (lf 1695903) (lf 15435874371) (lf 1695903) (lf 1695903)) (lf 140200686117051) (lf 59930162274341) (lf 3277083)) (node (lf 50031738724379) (lf 1695949) (lf 68727060930637) (lf 3211615)) (node (lf 10846892702916925472774) (lf 1744981) (lf 1153054011731607728) (lf 11543830572)) (node (lf 35737416605713) (lf 51132995575837) (lf 14093884496544902529118) (lf 13087604776)))) (node (node (node (node (lf 106663500726406) (lf 117659287601196) (lf 106663500726406) (lf 106663500726406)) (lf 3959840787) (lf 69825498701915) (lf 141304358904001)) (node (node (lf 10109185075051814371347) (lf 14362001487) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 17248559281) (lf 135255433986214) (lf 3440961)) (node (lf 10805829783) (lf 14832771277) (lf 139104127393965) (lf 3506535)) (node (lf 32438747504683) (lf 9076798002144061571222) (lf 974935) (lf 16107233392))) (node (node (node (lf 40134926016521) (lf 126456320278586) (lf 40134926016521) (lf 40134926016521)) (lf 11585104749883086422042) (lf 140202699579551) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 126458065109076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 55531042021381) (lf 7047258153) (lf 3195211)) (node (lf 35736342732817) (lf 1712209) (lf 132507192090855) (lf 3408249)) (node (lf 11068532859376786292772) (lf 8255168603) (lf 8523833451) (lf 117657945423896))) (node (node (node (lf 385041) (lf 139650862661696) (lf 385041) (lf 385041)) (lf 2072733) (lf 8302034753247350751392) (lf 3260687)) (node (node (lf 14563877015) (lf 131956697071716) (lf 14563877015) (lf 14563877015)) (lf 44535120453641) (lf 16040943787) (lf 3490133)) (node (lf 1335331) (lf 5704933395) (lf 13577312605488510795824) (lf 3383707)) (node (lf 11745452199) (lf 68725987057755) (lf 1711436586065690716) (lf 116558702215196))) (node (node (node (lf 5435957261) (lf 16912449603) (lf 5435957261) (lf 5435957261)) (lf 140200686117039) (lf 13134568226422339960868) (lf 3522845)) (node (lf 981871590655615122) (lf 1794255) (lf 68726792429613) (lf 3342687)) (node (lf 15503532199) (lf 186922681647172) (lf 974931) (lf 12886007872)) (node (lf 97318524526761) (lf 105181121517887267174711324) (lf 14093884494345342271550) (lf 116559507521576)))) (node (node (node (node (lf 9592613182895642705925) (lf 131952938975276) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 16510337174) (lf 69825364451415) (lf 141304224555201)) (node (node (lf 10537345171) (lf 15302516836) (lf 10537345171) (lf 10537345171)) (lf 680003) (lf 57731273498697) (lf 3178821)) (node (lf 12819095707) (lf 15906611405) (lf 9298226494919463764140) (lf 3244399)) (node (lf 837765199746654370) (lf 123709622509781) (lf 17114783975) (lf 17046757502))) (node (node (node (lf 79791760605864921497911300) (lf 12885450816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1581243) (lf 1843297) (lf 3514795)) (node (node (lf 10671562903) (lf 123159664394326) (lf 10671562903) (lf 10671562903)) (lf 116561924366530) (lf 62129453998121) (lf 3457357)) (node (lf 53330676293649) (lf 53331750363153) (lf 140203907735727) (lf 3506553)) (node (lf 1433647) (lf 14967087323) (lf 8255135803) (lf 131951596797976))) (node (node (node (lf 9961593105864873607174) (lf 1695939) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356244511) (lf 9445746396616225063072) (lf 3424531)) (node (node (lf 10805780617) (lf 138553901154406) (lf 10805780617) (lf 10805780617)) (lf 12101532526851584983048) (lf 62129722712165) (lf 3424599)) (node (lf 11476983971) (lf 102157552558725185994768402) (lf 141303419363505) (lf 3506559)) (node (lf 16040452263) (lf 68725718605853) (lf 17249050861) (lf 126454307012636))) (node (node (node (lf 5436219409) (lf 647240) (lf 5436219409) (lf 5436219409)) (lf 17114325179) (lf 1876164) (lf 3309863)) (node (lf 1279072873654468620) (lf 1925339) (lf 139104396091627) (lf 3490145)) (node (lf 8486285992611741450374) (lf 990910679573217476) (lf 1007667) (lf 1695751)) (node (lf 106114751766697) (lf 139103053766869) (lf 140204578693311) (lf 126455112319016))))) (node (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (lf 132504104607913) (lf 139103322218701) (lf 9445881521099197104318)) (node (node (lf 11879587985) (lf 15301640264) (lf 11879587985) (lf 11879587985)) (lf 4362592305) (lf 108203214755541699262988326) (lf 3309873)) (node (lf 6375612447) (lf 7315529805) (lf 132507057823949) (lf 3457381)) (node (lf 97318121824393) (lf 12618104419007622332438) (lf 2056439) (lf 14362001415))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 532505) (lf 123710025195735) (lf 3162371)) (node (node (lf 1286297) (lf 16912449615) (lf 1286297) (lf 1286297)) (lf 1613893) (lf 7047274569) (lf 3227975)) (node (lf 8191210140627843104918) (lf 647239) (lf 69826572574823) (lf 3441009)) (node (lf 26941055131661) (lf 119311374647448) (lf 2023639) (lf 105563317338136))) (node (node (node (lf 24740957921293) (lf 116561118134336) (lf 24740957921293) (lf 24740957921293)) (lf 1581229) (lf 1585320401323032608) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 139652339056726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 98530627489893313900199942) (lf 8255299691) (lf 3342673)) (node (lf 123705863938193) (lf 132506252353741) (lf 1974385) (lf 3391869)) (node (lf 4228243495) (lf 16846151899) (lf 17114816731) (lf 102265050841116))) (node (node (node (lf 1302663) (lf 15033983072) (lf 1302663) (lf 1302663)) (lf 69823216705567) (lf 6913024035) (lf 3490073)) (node (lf 32437673631771) (lf 876623) (lf 68726792478765) (lf 3195229)) (node (lf 55528357404677) (lf 14430134419) (lf 1153054011731837104) (lf 11274616839)) (node (lf 62125695688749) (lf 53332555702301) (lf 69827243663455) (lf 102265856147496)))) (node (node (node (node (lf 1335443) (lf 11543371820) (lf 1335443) (lf 1335443)) (lf 8855234388183685070992) (lf 9298154428528259072156) (lf 141304359002337)) (node (node (lf 1204243) (lf 17046683720) (lf 1204243) (lf 1204243)) (lf 12953575585) (lf 135255904018630) (lf 3350935)) (node (lf 6375596055) (lf 7315628109) (lf 132507057627309) (lf 3408231)) (node (lf 96768366002312) (lf 122609976631495) (lf 2023543) (lf 15301927012))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 11585104751532957909034) (lf 123710025162911) (lf 3252619)) (node (node (lf 116558702772370) (lf 117661971955796) (lf 116558702772370) (lf 116558702772370)) (lf 55530236715013) (lf 62129454227529) (lf 3457353)) (node (lf 53330676293663) (lf 1695943) (lf 69826438291503) (lf 3391859)) (node (lf 59926672416781) (lf 6241869907) (lf 8389615723) (lf 10201194520))) (node (node (node (lf 94568470151309) (lf 126456722931776) (lf 94568470151309) (lf 94568470151309)) (lf 16980123805) (lf 123710025212065) (lf 3162383)) (node (node (lf 1261025489527685128) (lf 138553498501216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8486466157489704943750) (lf 16846266603) (lf 3391829)) (node (lf 123708011454609) (lf 1728595) (lf 13577312605488510992464) (lf 3506557)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 1711436586065690716) (lf 10469572636))) (node (node (node (lf 1695919) (lf 15436636262) (lf 1695919) (lf 1695919)) (lf 12953575599) (lf 13134568226422340206660) (lf 3326235)) (node (lf 50031738707987) (lf 1679555) (lf 68727060930605) (lf 3244383)) (node (lf 11342766243) (lf 51132995625029) (lf 1153054011597390000) (lf 12482723847)) (node (lf 62126769446957) (lf 68725718556701) (lf 14093884496544902529086) (lf 11274879016)))) (node (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (lf 12819161239) (lf 53332690034719) (lf 141304358772929)) (node (node (lf 1237139) (lf 14362992726) (lf 1237139) (lf 1237139)) (lf 1153027620231053472) (lf 1108016365720617126) (lf 3506497)) (node (lf 12819112095) (lf 15906513101) (lf 9298240007368016167084) (lf 3359083)) (node (lf 32438613270563) (lf 9076770979996205891734) (lf 8523800679) (lf 16912449543))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 12819325099) (lf 8265145767599913156766) (lf 3391749)) (node (node (lf 10256777031044682629126) (lf 131955623329876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 97926090784102505085681668) (lf 57731139051561) (lf 3244363)) (node (lf 53328528777233) (lf 53331750395977) (lf 140203907735787) (lf 3424633)) (node (lf 11068532859376786292748) (lf 6376087579) (lf 8523833435) (lf 123155503644696))) (node (node (node (lf 647185) (lf 589891) (lf 647185) (lf 647185)) (lf 1135012671697289372) (lf 9445746397716005191840) (lf 3293455)) (node (node (lf 88520954929289) (lf 138553766936676) (lf 88520954929289) (lf 88520954929289)) (lf 57729796874309) (lf 16846250155) (lf 3539285)) (node (lf 2617548835) (lf 6107619411) (lf 13577312605488242360368) (lf 3408255)) (node (lf 12819226795) (lf 53332555816989) (lf 1711436586065690716) (lf 117658213859356))) (node (node (node (lf 3288473609) (lf 16913031292) (lf 3288473609) (lf 3288473609)) (lf 140200686117023) (lf 15839568068) (lf 3162407)) (node (lf 1286173) (lf 1925327) (lf 59930162339885) (lf 3375457)) (node (lf 11745419427) (lf 186923151433796) (lf 974899) (lf 1597575)) (node (lf 106114751783081) (lf 123709890978005) (lf 115457101795695841518534718) (lf 117659019165736)))) (node (node (node (node (lf 73735) (lf 138550008840236) (lf 73735) (lf 73735)) (lf 16510140566) (lf 69825364418591) (lf 141303419248833)) (node (node (lf 1253523) (lf 15435874383) (lf 1253523) (lf 1253523)) (lf 811075) (lf 57731273498665) (lf 3195205)) (node (lf 14966579355) (lf 14832738445) (lf 9298240007367613317292) (lf 3285391)) (node (lf 1053937981860438178) (lf 119311441764505) (lf 17114783959) (lf 85772107743256))) (node (node (node (lf 92919001391241) (lf 13087801408) (lf 92919001391241) (lf 92919001391241)) (lf 12953542813) (lf 53332555735073) (lf 3522821)) (node (node (lf 14429659287) (lf 125358687682646) (lf 14429659287) (lf 14429659287)) (lf 125358017388738) (lf 7047028777) (lf 3178833)) (node (lf 123705863954589) (lf 62128917192721) (lf 140203773485287) (lf 3539321)) (node (lf 3288719399) (lf 14832853203) (lf 17114833147) (lf 138548666662936))) (node (node (node (lf 1187975) (lf 14227767363) (lf 1187975) (lf 1187975)) (lf 69823350956091) (lf 6913040483) (lf 3522835)) (node (node (lf 14563942553) (lf 139653412798566) (lf 14563942553) (lf 14563942553)) (lf 12101532530700077023240) (lf 68727060930667) (lf 3473751)) (node (lf 11409866915) (lf 14430150867) (lf 132507191877809) (lf 10200743943)) (node (lf 16040583343) (lf 53332555767885) (lf 17249050845) (lf 131951865233436))) (node (node (node (lf 82209907429036952849055752) (lf 1695816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 17114325167) (lf 15839568068) (lf 3326247)) (node (lf 1279072873855819788) (lf 1053962173398220994) (lf 132507057873069) (lf 3514795)) (node (lf 1384489) (lf 1761367) (lf 811091) (lf 1105999)) (node (lf 97318390276241) (lf 139103053766813) (lf 140203773386943) (lf 131952670539816))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030800529) (lf 123709890863261) (lf 9445881518900173848766)) (node (node (lf 14027071633) (lf 15435874376) (lf 14027071633) (lf 14027071633)) (lf 4362592289) (lf 108203214782563847118569510) (lf 3359035)) (node (lf 2080595991) (lf 5436448781) (lf 132507057823917) (lf 3506533)) (node (lf 96768366002312) (lf 12618104422856248573974) (lf 2023635) (lf 14362402902))) (node (node (node (lf 1237127) (lf 12482838586) (lf 1237127) (lf 1237127)) (lf 335897) (lf 140202833862875) (lf 3187075)) (node (node (lf 14295474329) (lf 16913129596) (lf 14295474329) (lf 14295474329)) (lf 55530505183301) (lf 7047274537) (lf 3342663)) (node (lf 1318945) (lf 778319) (lf 69826572574767) (lf 3457393)) (node (lf 59926403964965) (lf 123159866671256) (lf 25233899624) (lf 10201096216))) (node (node (node (lf 24740957888517) (lf 117660629778496) (lf 24740957888517) (lf 24740957888517)) (lf 1581213) (lf 123710025212121) (lf 3293449)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 98531217785703672605851654) (lf 7449960491) (lf 3195219)) (node (lf 106113677861009) (lf 123709085556881) (lf 62129856946257) (lf 3416479)) (node (lf 7449468967) (lf 14967070875) (lf 17114816699) (lf 105563585773596))) (node (node (node (lf 1433735) (lf 15301640259) (lf 1433735) (lf 1433735)) (lf 11732417495893935505438) (lf 1876069) (lf 3522841)) (node (lf 32437539397651) (lf 876635) (lf 68727060930661) (lf 3244381)) (node (lf 1368103) (lf 14698569875) (lf 1085498367919390896) (lf 11275395112)) (node (lf 26941055115281) (lf 68725987057693) (lf 69827243663423) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 13892943916) (lf 1597587) (lf 1597587)) (lf 8855301943827497320592) (lf 1826911) (lf 141304359002305)) (node (node (lf 1812127763) (lf 14227767375) (lf 1812127763) (lf 1812127763)) (lf 17248559295) (lf 135255904018598) (lf 3375425)) (node (lf 6375858207) (lf 100344827939109294114897932) (lf 139104127590605) (lf 3424615)) (node (lf 11812544648) (lf 9076798002144061571270) (lf 1040503) (lf 15435874311))) (node (node (node (lf 40133852209157) (lf 123157785346106) (lf 40133852209157) (lf 40133852209157)) (lf 11585104751532957909018) (lf 140202833862815) (lf 3285391)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 55531042086981) (lf 62129454227497) (lf 3490121)) (node (lf 18143888220177) (lf 1827023) (lf 110621361578709332567638062) (lf 3252619)) (node (lf 59926403915789) (lf 8255152219) (lf 8389615707) (lf 13892780056))) (node (node (node (lf 112161730035853) (lf 131954281152576) (lf 112161730035853) (lf 112161730035853)) (lf 1417373) (lf 123710025113761) (lf 3211535)) (node (node (lf 10805780631) (lf 139653010145376) (lf 10805780631) (lf 10805780631)) (lf 44535120453701) (lf 15906726059) (lf 3424597)) (node (lf 7084274890716363292816) (lf 5839167571) (lf 13577312605488510992432) (lf 3539325)) (node (lf 12819243183) (lf 1810525) (lf 208915598884972) (lf 10469629980))) (node (node (node (lf 927837191354318982) (lf 16107044931) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953575583) (lf 13134568226422340206628) (lf 3391773)) (node (lf 10404369013426501148690) (lf 1794253) (lf 62129722466349) (lf 3277151)) (node (lf 127004935774371) (lf 1531274456545771588) (lf 1007735) (lf 12483354682)) (node (lf 62125695672337) (lf 68725718491165) (lf 14093884496544902398014) (lf 11274936360)))) (node (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (lf 12752044182) (lf 69825498701911) (lf 141304224686305)) (node (node (lf 1728659) (lf 15034081376) (lf 1728659) (lf 1728659)) (lf 565315) (lf 62129454243941) (lf 3522881)) (node (lf 14966595743) (lf 14832738501) (lf 8855504637150434525356) (lf 3441003)) (node (lf 58827831877675) (lf 9076798002144061472918) (lf 8523800663) (lf 16912539772))) (node (node (node (lf 79790579942186610048679940) (lf 138550948364346) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16845889723) (lf 9371954918371161129118) (lf 3416479)) (node (node (lf 10268893331) (lf 138552693194836) (lf 10268893331) (lf 10268893331)) (lf 97926681115943859833552900) (lf 7584161865) (lf 3260747)) (node (lf 53330676293661) (lf 62128917192781) (lf 140203907735783) (lf 3449251)) (node (lf 11068532859376786243596) (lf 6107586587) (lf 8523833403) (lf 125354526933016))) (node (node (node (lf 647199) (lf 1597512) (lf 647199) (lf 647199)) (lf 1564735) (lf 9445746397716005126304) (lf 3326223)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 57729796874249) (lf 1126030764565946538) (lf 3359063)) (node (lf 2886000675) (lf 5839151123) (lf 13577312604388730732592) (lf 3441023)) (node (lf 16040452267) (lf 68725718605909) (lf 208915598770268) (lf 123155772080156))) (node (node (node (lf 5435957257) (lf 17046683715) (lf 5435957257) (lf 5435957257)) (lf 12819325103) (lf 1933541) (lf 3211559)) (node (lf 1279039888305635340) (lf 1794243) (lf 68726792233005) (lf 3408225)) (node (lf 15503515811) (lf 14832836821) (lf 1007715) (lf 589831)) (node (lf 132503030849705) (lf 139103322218715) (lf 141304358985919) (lf 123156577386536)))) (node (node (node (node (lf 188423) (lf 139649520484396) (lf 188423) (lf 188423)) (lf 135252682260630) (lf 105784551419033653416149022) (lf 1157564759124345056)) (node (node (lf 14295441555) (lf 15436734566) (lf 14295441555) (lf 14295441555)) (lf 1614019) (lf 7584161895) (lf 3227973)) (node (lf 12819095703) (lf 8707854109071898083468) (lf 1957999) (lf 3309935)) (node (lf 1053944579064430763) (lf 123709622509721) (lf 2089207) (lf 92369177608216))) (node (node (node (lf 83572548509830) (lf 12885491776) (lf 83572548509830) (lf 83572548509830)) (lf 1532077) (lf 1585320401457348688) (lf 3547567)) (node (node (lf 10671546515) (lf 126458199326806) (lf 10671546515) (lf 10671546515)) (lf 125358554259650) (lf 1925227) (lf 3211601)) (node (lf 106113677910169) (lf 101553310987325458780586000) (lf 8855513644349823500462) (lf 3187075)) (node (lf 4228259887) (lf 16846135515) (lf 16980599019) (lf 139648178307096))) (node (node (node (lf 1302673) (lf 14228676692) (lf 1302673) (lf 1302673)) (lf 69823350956079) (lf 7181475939) (lf 3277079)) (node (node (lf 14563877001) (lf 138554572243056) (lf 14563877001) (lf 14563877001)) (lf 12101532530700077006856) (lf 62129722712109) (lf 3490135)) (node (lf 55528357404707) (lf 14698586323) (lf 141303419347121) (lf 10201653272)) (node (lf 1450033) (lf 68725987057749) (lf 16980484317) (lf 138548935098396))) (node (node (node (lf 10805715081) (lf 14227767368) (lf 10805715081) (lf 10805715081)) (lf 17114325151) (lf 1892455) (lf 3408169)) (node (lf 14832345243) (lf 1679437) (lf 139104127639781) (lf 3375461)) (node (lf 22542605918217) (lf 52232641372183) (lf 811059) (lf 1695879)) (node (lf 132503030833321) (lf 123709890928845) (lf 9445881521099734106334) (lf 138549740404776))))) (node (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (lf 132504104607889) (lf 139103053717709) (lf 9408965512754617893054)) (node (node (lf 14027202705) (lf 16107044936) (lf 14027202705) (lf 14027202705)) (lf 1441187619047604256) (lf 108203214782563297027211302) (lf 3391803)) (node (lf 6375596059) (lf 6241755205) (lf 139104396091597) (lf 3539301)) (node (lf 11812544678) (lf 119311441748167) (lf 2056403) (lf 15033491552))) (node (node (node (lf 1368199) (lf 13893058618) (lf 1368199) (lf 1368199)) (lf 1531963) (lf 123710025195679) (lf 3195139)) (node (node (lf 1745049) (lf 17046683727) (lf 1745049) (lf 1745049)) (lf 55531042054213) (lf 57731273269289) (lf 3375433)) (node (lf 18144022470681) (lf 909391) (lf 69826438324327) (lf 3482023)) (node (lf 26941055082509) (lf 1794139) (lf 2056315) (lf 13087473688))) (node (node (node (lf 42334217805837) (lf 123158187999296) (lf 42334217805837) (lf 42334217805837)) (lf 2072769) (lf 123710025212113) (lf 3326217)) (node (node (lf 2214797335) (lf 126458870415456) (lf 2214797335) (lf 2214797335)) (lf 963883583311200390) (lf 109412288176133265261609002) (lf 3227987)) (node (lf 123705863905425) (lf 132506252353681) (lf 62129856913489) (lf 3441021)) (node (lf 7449600047) (lf 14698569883) (lf 9372081034554964132026) (lf 10469531676))) (node (node (node (lf 1433759) (lf 15302418532) (lf 1433759) (lf 1433759)) (lf 12953575611) (lf 57731139018789) (lf 3195163)) (node (lf 50029725442067) (lf 12175328519692063703106) (lf 62129722662957) (lf 3277149)) (node (lf 56628003282983) (lf 8043744303020015894674) (lf 9445818464107209818288) (lf 11543085063)) (node (lf 62125695672361) (lf 68725718556749) (lf 69826438225983) (lf 11274838056)))) (node (node (node (node (lf 1597603) (lf 116559775957036) (lf 1597603) (lf 1597603)) (lf 3959840803) (lf 53332690034775) (lf 141304358904033)) (node (node (lf 3422773267) (lf 14228774996) (lf 3422773267) (lf 3422773267)) (lf 141300197744817) (lf 130857387475110) (lf 3408193)) (node (lf 10805829787) (lf 14027432133) (lf 130307497500845) (lf 3457383)) (node (lf 1400875) (lf 8191327264458147414166) (lf 974951) (lf 15436144742))) (node (node (node (lf 40134925950981) (lf 125356808634426) (lf 40134925950981) (lf 40134925950981)) (lf 11585104751532957843482) (lf 140202699612375) (lf 3326211)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 55530505150469) (lf 7047258185) (lf 3162443)) (node (lf 53328528777241) (lf 1958095) (lf 110621361574202983892762670) (lf 3375481)) (node (lf 11068262641749675245580) (lf 6376087635) (lf 8389615675) (lf 116558433779736))) (node (node (node (lf 253969) (lf 138551351017536) (lf 253969) (lf 253969)) (lf 2072749) (lf 9445746397716005191888) (lf 3244303)) (node (node (lf 10268893321) (lf 126459138850916) (lf 10268893321) (lf 10268893321)) (lf 40136939708425) (lf 16846282987) (lf 3473749)) (node (lf 8265006124671624773776) (lf 6107603027) (lf 111225344864161882050265136) (lf 3359103)) (node (lf 16040468655) (lf 53332555817045) (lf 208915598884956) (lf 13892812828))) (node (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 17114341567) (lf 13134550210374361710628) (lf 3440925)) (node (lf 837756402579759250) (lf 1925325) (lf 68726792429645) (lf 3318163)) (node (lf 11745435815) (lf 186923151433810) (lf 974947) (lf 12885426183)) (node (lf 91882494582086001678942224) (lf 105181121531399715726917660) (lf 14093884496544365527102) (lf 13892911144)))) (node (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (lf 16510337190) (lf 69825498701855) (lf 141304224686273)) (node (node (lf 10403111059) (lf 15301640271) (lf 10403111059) (lf 10403111059)) (lf 581699) (lf 7047274597) (lf 3547567)) (node (lf 10671579287) (lf 15906480325) (lf 9298240007368015970476) (lf 3211631)) (node (lf 102816082649251) (lf 9076798001593970114710) (lf 7986798679) (lf 17046683655))) (node (node (node (lf 79791760533807327459983364) (lf 139650460008506) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1126004372998013082) (lf 9371950412022486253726) (lf 3449251)) (node (node (lf 118207768879251) (lf 139652204838996) (lf 118207768879251) (lf 118207768879251)) (lf 125908377247941) (lf 7584161833) (lf 3342667)) (node (lf 53330676293657) (lf 62128917192777) (lf 132507192058031) (lf 3473785)) (node (lf 11879686315) (lf 104576584825608357357961242) (lf 8255266875) (lf 126454038577176))) (node (node (node (lf 647215) (lf 1597519) (lf 647215) (lf 647215)) (lf 35738356244527) (lf 9445746397715736690848) (lf 3490065)) (node (node (lf 119307280507017) (lf 131956831289446) (lf 119307280507017) (lf 119307280507017)) (lf 12101532530700077023300) (lf 1941613) (lf 3408215)) (node (lf 3422871587) (lf 6107586579) (lf 132507192107185) (lf 3473791)) (node (lf 12819226791) (lf 51133398294557) (lf 16980599021) (lf 125354795368476))) (node (node (node (lf 5436088337) (lf 17047249022) (lf 5436088337) (lf 5436088337)) (lf 12819325087) (lf 15839568068) (lf 3227943)) (node (lf 1279072873855819802) (lf 1925315) (lf 132507057873125) (lf 3440993)) (node (lf 15503581351) (lf 14564368581) (lf 1007699) (lf 1105992)) (node (lf 132504104607919) (lf 123709890977949) (lf 141304358756543) (lf 125355600674856)))) (node (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 135252682260630) (lf 105785658228184424664121374) (lf 1157564759124345024)) (node (node (lf 1286291) (lf 16107044943) (lf 1286291) (lf 1286291)) (lf 1630403) (lf 62129454243913) (lf 3293509)) (node (lf 14966579351) (lf 1695823) (lf 62129856929895) (lf 3375473)) (node (lf 1417261) (lf 123709622493337) (lf 16577781975) (lf 94568200896536))) (node (node (node (lf 92368641532038) (lf 12885549120) (lf 92368641532038) (lf 92368641532038)) (lf 1532061) (lf 1585320401457348640) (lf 3383707)) (node (node (lf 14429642899) (lf 131955757547606) (lf 14429642899) (lf 14429642899)) (lf 1630279) (lf 7449976939) (lf 3244369)) (node (lf 123705863954585) (lf 101553901283135817486237712) (lf 9372026984762365821102) (lf 3219847)) (node (lf 7449485359) (lf 14832853147) (lf 16980599003) (lf 92369446043676))) (node (node (node (lf 1433745) (lf 14362001475) (lf 1433745) (lf 1433745)) (lf 69823350956063) (lf 6778806307) (lf 3326231)) (node (node (lf 972865490711134344) (lf 139654083887216) (lf 972865490711134344) (lf 972865490711134344)) (lf 647245) (lf 68726792478821) (lf 3539287)) (node (lf 24741763391493) (lf 14295916691) (lf 132507057660081) (lf 10469212167)) (node (lf 26941189365801) (lf 53332555767837) (lf 1153060609606910172) (lf 139648446742556))) (node (node (node (lf 11879456905) (lf 14362001480) (lf 11879456905) (lf 11879456905)) (lf 9371810785588751483038) (lf 108203214782563847118798918) (lf 3457325)) (node (lf 1810589) (lf 5436448837) (lf 139104127639725) (lf 3391845)) (node (lf 3288670217) (lf 12618104422856248672326) (lf 679987) (lf 14227767303)) (node (lf 132504104607917) (lf 139103322218709) (lf 9445881521099734106302) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235e254849711ad 0x235c467849d11a1 0xcd41f1844291af 0xfec20482fa91c7) (w 0x1026153836c87f7 0x1faa472c1710315 0x125c258888502e2 0x23a63a2873091cf)) (q (w 0x18c431748eb8e86 0x16bc2e6462f800a 0x23be26b847491db 0xb9c314872d0d65) (w 0x16742fe48f1800a 0x23d6280847491e7 0xbea47bc4971106 0x1b2a47cc3f50806))) (q (q (w 0x23dc44248fb8e8a 0xbea47bc8f30a6a 0x1a5247ec3f9080e 0x1c9c38146958c7a) (w 0x14315862891ff 0x189c39f864c8c53 0x38c315c00500b2 0x3ec07b804501ca)) (q (w 0x15dc2bf822a9203 0x3ec1b782870346 0x1a1433686cb0d22 0x1ccc31f86350c6e) (w 0x4d42d2872f0e62 0x21f41e688850b1e 0x2094127880911fa 0x2204123883d0482)))) (q (q (q (w 0x21ec1fd87cb11f2 0x2042b541a390aa 0x68a1fdc205031a 0x68e29982550a6a) (w 0x1bf431bc7510e11 0x23e603e818c8e13 0x1ea447ec03b0319 0x1b411082230fd6)) (q (w 0x155c123883d04fa 0x14e430081a30bbe 0x23dc479877710f6 0xfec3f541a38b3a) (w 0x1d0c2e684d70442 0x163c2d287310c6a 0x21ec3bb827d00da 0x20f413c88250b5e))) (q (q (w 0x1d143a143fb84de 0x1b42481c68f11ef 0xfec30049058c72 0x14d444285390b3a) (w 0x68e0d1888911e6 0x11d21fdc03b0315 0xf9421f49078a0a 0x16431886549213)) (q (w 0x192c39e86408c63 0xdba320c0590072 0x160232ac34d07d6 0x1294442490b8e52) (w 0x243e18b82b8921b 0x11d2488c3eb0b9d 0x21540538479121e 0x221424b8883121f))))) (q (q (q (q (w 0x68e47985350346 0x1ca4489c7510e81 0xe3248ac5810b9e 0x1cd436c491786b6) (w 0x5c424846d98eaa 0x246e20a843e9233 0x120448ec6370e5d 0x248639a8732923f)) (q (w 0x10fa3a7c7510e9d 0x1f2c491c3df026a 0x1c3639a870c924b 0x1c82493c74f0e3d) (w 0xd6c1c9492991ee 0x24b63a286f49257 0x24c621f892f8e86 0x30a37cc6fb0df1))) (q (q (w 0x24ce10b821b023a 0xb9c326873f0d61 0x46c078493580b2 0x46e3a786f281e3) (w 0x80c2b449378bd2 0x24ee30588469273 0x208e411876d0021 0x1602380c7350e01)) (q (w 0x2174008493d869a 0x24fe47d873090bb 0x250640182031031 0x25040fc81fd1099) (w 0x24b649686ca9283 0x1cfc33349438886 0x25161ef83728ccf 0x1bfa4a3c34d06e1)))) (q (q (q (w 0x252e39089498e8a 0x1b24a6c55508e2 0x23a437f494f83e6 0x1d24393867e91d3) (w 0x19c631e86708cff 0x25460f9816f0315 0x1b24a9c26b0429 0x7360e689558226)) (q (w 0x8524abc6fb0e95 0x5bc4a9495982d6 0x1c0c39386ce92a7 0x169431c873892b7) (w 0x16742ff46398da2 0x11ba4afc26f12bb 0x6124b0c45b092e 0x5ac10d496382d6))) (q (q (w 0x259e393874892cb 0x19fe0da867f0b99 0x17324b4c5af0b9d 0x8da4b5c5a909e2) (w 0x1cc42d2496d8b8a 0x177a4b8c63512df 0x5c40c449738b76 0x167413e821892eb)) (q (w 0x19b63a2866c92ef 0x8624bcc16f00d9 0x80c0c6497b84ce 0x16f42df82fa92fb) (w 0x260613c821892ff 0x21324c1c4150bd9 0x8624c2c8490a02 0x1ac417349878b3a)))))) (q (q (q (q (q (w 0x26262d182188d63 0x1d1c366c7350d99 0x15cc2bc85ec9317 0x26362da822a8ae7) (w 0x17be2f8856d0bdd 0xb5a2f8c57f06e1 0xe024c7c2d900ea 0x13042354991869a)) (q (w 0x46407744c1897e 0x264e39a87468233 0x15524cac5a90b99 0x116c23649978676) (w 0x16041b5846a9333 0x189435782e686d7 0x81c0fb806c8c4b 0x266e25187ca8d5f))) (q (q (w 0x14d44cec1710919 0x26860fa806c933f 0x1b2489c9130d09 0xadc1bc49a38172) (w 0x169447585cc934b 0x26a625484e5134f 0x1a26328871b0d11 0x26ae0a282010525)) (q (w 0x173236ac7510da9 0x86a4d6c46d0aea 0x88c3de89af8176 0x26ce23a88d49363) (w 0x18b6173862d0d69 0x11d235ac16b042d 0x34c0c249b58a1a 0x26de101856a81a7)))) (q (q (q (w 0x236a4dcc0bb0431 0xa9c1b949bb8b1e 0x26fe1538946937b 0x2706237857b06e1) (w 0x11c24e1c3df1379 0xe4a4e2c2a70956 0x1d4439449c78176 0x165c1b8893d0d92)) (q (w 0x11aa49ec45b069a 0xd341b649c988b6 0x1b2c37f89c09397 0x273627088f09383) (w 0x26c2359c6b305cd 0x4446d88c302da 0x169404d858f0b22 0x21dc2c182230f7a))) (q (q (w 0x21424d8c5bb0f32 0x16ec4d889cf848e 0xd444e6836a9363 0x15c42bd857f069e) (w 0xdc41b9816302ba 0x1bfc4e0824f103a 0x18fc31a87290d96 0x169c4d8872f0e62)) (q (w 0xbf443a8797114e 0x16ec43b88a912fe 0x2fc10d42fd854e 0x1ffc11089ce86d7) (w 0x110a17ec5bb05fa 0x12bc17e4635866e 0x22a44da897e85fb 0x16ec17e88d510ee))))) (q (q (q (q (w 0x18fe49f836e85fb 0x1bfe2d288e91331 0xbf62dd82fd1115 0x672394c171042d) (w 0x1a5414347978392 0xbf405388b6927f 0x116c23f497f8b76 0x91c11188509363)) (q (w 0x25fe2dd897f0f7a 0x1624e0c2250ffd 0x18f4332464d8c9a 0x199627285cc8c7b) (w 0x1c0a331c9570cc5 0xddc23c470392ce 0x259e097844286ef 0x120a4e6c70308d5))) (q (q (w 0x5ac49949d18582 0x274e49485549267 0x174c4eac98b06dd 0xa8c26b847a93af) (w 0x272615389c893b3 0xdba4edc57706dd 0x118c47849dd87ba 0x256c235446388c2)) (q (w 0x277e1a682a706e2 0x86c10c81d712a9 0x27860cd823692ab 0x173a173c6b705cd) (w 0x278e2d786b787ca 0xf24f2c4d10acd 0x10d206cc07d01b2 0x10d61c9839506c2)))) (q (q (q (w 0x279e2c185070bbd 0x27a62cc85350915 0x27ae39987350e45 0x27b62c884a90b49) (w 0x1234ec72d0d39 0x1692311c73d0c46 0x16a42f649ef8b22 0xd4c207837e93e3)) (q (w 0x27ce268819a881f 0x1b24c9c9930b9d 0x163c4b8476d8eda 0x13ac46849f58e86) (w 0xd341c149f789e2 0x173c2bb836c93f3 0x1d143a386cb13f7 0x1b2e39987310e6a))) (q (q (w 0x1b4636889570ba9 0x255e19783290ad1 0x180e30285830c05 0x1b2302c03b0111) (w 0x14f24fec27b04fa 0xcbc267821702e2 0x133e2ce86030c02 0x1faa4a7c201129d)) (q (w 0x128c3fc490d921a 0x17f2486c90d0976 0x9ac03649ff8b0e 0x16344dd4a0184da) (w 0xeec1dc838c9377 0x95428e85ea9407 0x281e0b78216940b 0x86410b80b912f1))))))) (q (q (q (q (q (q (w 0x1d0e4b8874292f3 0xdba4b8c0ad1321 0x2dc1c84a09869a 0x283615184769417) (w 0x1942205c0f30815 0x1a2402c46518e36 0x283e2d485ce8d13 0xe3e1c785850729)) (q (w 0x11da1cac8eb0b9d 0xb341bf4a118a0a 0x106449a4a13887a 0x12742d24a158836) (w 0x9bc4664a178b1e 0x286e47585ca9433 0x8523b6c8270ed9 0x1b450ec025004e))) (q (q (w 0x288605d838e943f 0x133a511c9d50b9d 0x30410c4a25940e 0x16a44c94a278b46) (w 0x1d3c39747338e66 0x242e3a8890a9327 0x1692514c4a30b49 0x2fc10c4a2b8d96)) (q (w 0x73604181cc945b 0x2342342c7510d09 0x12517c4b1096e 0x63c4c640058c4e) (w 0x9963448264831f 0x189e2ce85c50c0d 0x173a328c65100b1 0x128c412468993b6)))) (q (q (q (w 0x116c2404a319062 0xa4a51ac5231467 0x36251bc26f0c22 0x7544f940d98046) (w 0x106011804093e7 0x1502164c29f0591 0xa7c1634541865e 0xb2e14f82ca858f)) (q (w 0x10da219c32d0865 0xcbc29f4437865a 0xaf614e82bc8a7f 0xd9a15dc29d0575) (w 0xcbc29e43678542 0x5e601381788a7b 0xd22061c0250185 0x8c01e43498652))) (q (q (w 0xfe011803e807b 0x189a15cc29d0571 0x74059462784f2 0xd0619083408167) (w 0xb0a19ec3210679 0x8416242c38042 0xd600d8034858b 0xe201bc01b006d)) (q (w 0xa5415940398036 0xad614a82b48567 0x107220fc325083d 0xc94210441d864a) (w 0x14be193852e8843 0x14b219fc321067d 0xa641ac452d864e 0x2c600e80b086b3))))) (q (q (q (q (w 0x239a0b4c01f02d1 0x125c4cc48e7895e 0x190600d86409333 0x62231c29b08c5) (w 0x18ec00c46338c66 0x18ee32780588033 0x162325c64b00b1 0x195c03d40598ca6)) (q (w 0x193e32c809080f7 0xc32048c65b0121 0x1b141ac430d8d72 0xd6636383588ca7) (w 0x131a1dbc6e1076d 0x1c5426346578e26 0x16063958580898f 0x195a1dbc751076d))) (q (q (w 0x1c9c35546578ea2 0x196e393870e8cb3 0xc32355c7270e49 0x1bec356430d8e4e) (w 0x1ae637d86dc8d5b 0x1a1a03dc6fb00f5 0x1d1431946878e8a 0x16063a285808c67)) (q (w 0x1a02327c7350c9d 0x1a5c00c46818d2e 0x24634b80908033 0x19ca34bc73d0d41) (w 0x1cf432546738e7a 0x1a6e39f869a8c97 0x12350c73f0dc5 0x1cfc35840058e7e)))) (q (q (q (w 0x194e39f86528d63 0x19da351c72d0d45 0x1cb41ac46778e5a 0x1b0638d86c086b3) (w 0x1a7a322c6ef0c89 0x1bbc02c469f8dde 0x191e345864680b3 0x197a324c68b0c91)) (q (w 0x1a2c335465f8d16 0x19ee345867a8cd7 0x4214ec29d0021 0xa8400842eb85d6) (w 0xbde17b80108543 0x4214fc29f0021 0x215c00842f585ea 0x1b1642c80108d17))) (q (q (w 0x42363c8550021 0x1fa400846dd900e 0x1b8e43b80108dc3 0x42377c8670021) (w 0x21ac00846fb8f92 0x1c4e43080108e1f 0x4238ac83b0021 0x21cc008471b8f4e)) (q (w 0x1c9e43180108e4b 0xbea008c86f0021 0x3c17d400d801a 0xbee3b982fa801f) (w 0xb12161c2970585 0xc8c16142c5852e 0xb1619182c48587 0xb22362c77d0d89)))))) (q (q (q (q (q (w 0xcac16342c98656 0xb2e19582ca858f 0x1a2a14fc029053d 0x1df417d468b8ef6) (w 0x1b1e3bb86c685f7 0x1b8236ec7690db9 0x1e6437146e18eca 0x1bbe3c586ee8dc7)) (q (w 0x1c3a37dc7610df5 0x1e14389470f8f1e 0x1cae3c0885c8e27 0x1c6a38ac7710e29) (w 0x1e54392471b8eba 0x1c9e3c387268e4b 0x2462008c7910021 0x3438a472d8b42))) (q (q (w 0x1cf6006872a8e6b 0xf641f685ab0d65 0x1b8a39fc5d50b9a 0x1d162c689bb02ea) (w 0xb223a8c27912d9 0x1d761c783910b3e 0x1ee021833900f5 0x1622105c05d0415)) (q (w 0xae23b0c36305fa 0x1da623c8475062e 0x15523b8c1eb0aa9 0x644315477383ce) (w 0x1dde206843e8c57 0xaa4017815f0c65 0x3c39e415f808a 0x3c00686fa8c67)))) (q (q (q (w 0x3c00688228e7b 0x1df6266815a8ef7 0x1d3c2f5851d0919 0x1e1619a89348f03) (w 0x1cd23c3c4e71389 0x1bba39ac841001e 0x10c0da478b801a 0xd842c441e583ca)) (q (w 0x104420b89348f4f 0x1fa622d84828f93 0x201e2c985230bd5 0x1ac241dc5951305) (w 0x73c29e45218a42 0x139c19b894c90ab 0x1b641bf485783ce 0x16d440348598bd2))) (q (q (w 0x218600580aa90bb 0xdba431c5b51075 0x24c061486787be 0x85c10d811d10d7) (w 0x21ce264853c90df 0x20ea43bc16108d9 0x11ba48cc5b504b6 0x2524354494d8e0e)) (q (w 0x97412f863a8d53 0x34007801092db 0x2716056821e9307 0x17b251cc9270a99) (w 0xf3c1b74a3b84c6 0x11742364a3d869e 0x164c2f444d989b2 0x96c42e4a3f8a46))))) (q (q (q (q (w 0x3c00686e09483 0x29164ec854a9487 0x17aa521c7ef1485 0x14962da82610a4a) (w 0x15542a683350a41 0x16d420b8a3a8a43 0xc9c19285e8948f 0x40408185ec9493)) (q (w 0x16d40858a3a8203 0xd3c1d4836e8207 0x183430b88de9477 0x2144304884c9497) (w 0xa541b84a4b9496 0x28ec20e4a4d8532 0xf5c51d83b6949f 0xfba1dbc34f01d2))) (q (q (w 0xdc21f7c62d0dce 0x1102528c36f060e 0x1622529c321064a 0x9443e04a558542) (w 0xbfc1b94a57849e 0xc9c2a943018602 0x18244644a598642 0x18544664a5b8c16)) (q (w 0x214252dca5b11be 0x1864466493b9276 0x104c21f4a5d8c1a 0x91c12887c494bf) (w 0x298e04f871a94c3 0x28ec1b78a5107dd 0x148419d864c87df 0x4cc22145218aaa)))) (q (q (q (w 0x29962c889909477 0x1e2a533c1650901 0x234444c8507001e 0x260e45089828f17) (w 0x260a534c5010a1a 0x2132288c5090a22 0x1e2a535c7350a0e 0x14042ef478b94d2)) (q (w 0x18ce447863294db 0x1c92537c40d0bd9 0x29c6452800f001a 0x1674539c26f042d) (w 0x29de11287ba94eb 0x11fa53cc2b908f5 0x1e2449a4a7b8a3e 0x10f23c4c89710ca))) (q (q (w 0x1c9a53ec321064a 0x1f0253fc7d5013e 0x261a540c2450486 0x14a42f5498784de) (w 0x2a0e2c685a48a53 0x2a162d081750919 0x24d2543c2a710f1 0x17f23afc75f0f8e)) (q (w 0x120a544c5330b82 0x16bc4884a8b8af6 0x8441a88580951b 0x2a3e22e88768b03) (w 0x1c3a548c2a308f1 0x20f2549c7d9013e 0x1b341b94a958976 0x12ec4414a978e8e)))))))) (q (q (q (q (q (q (q (w 0x23dc2e74a998962 0x38c09380f69537 0x24de49b843c824f 0x2a76235857b06d9) (w 0x2a3254fc4f110ed 0x26f2550c3eb152e 0xf742e787470d9a 0x165420a85e8937b)) (q (w 0x23fc3a485cc9547 0x2a9654f84f10e93 0x1532553c51d08fd 0x2aae4ca8aa99252) (w 0x249e2f489270a95 0x245a556c2450f85 0x1a6c3214aaf8852 0x1384547469b8566))) (q (q (w 0x8640bb89a2951f 0xde24d1ca01042e 0x151416b4ab18576 0x1b3c31b865908fe) (w 0xb044ef89470d92 0x2ace153845b0b2e 0x66a4d0c2051341 0x17320acc1d102b2)) (q (w 0x7ac27582871206 0xfac4ea8a8c8337 0x1744494855083a3 0x174655385fc8aa3) (w 0x1622481c6b90e21 0x28441149d58b76 0x256e4ad836c954f 0x1b5a55ac3690ed1)))) (q (q (q (w 0xdbc1bf8ab791f6 0x15dc5514ab9869a 0x1c3435c875506fe 0x120a55dc47f0e22) (w 0x196c23782d902fa 0x1b5c36d89490cb2 0x2af6127880082fb 0x153255fc8fb06dd)) (q (w 0x116c0be4ac189ce 0x73c2a0417d8932 0x11fa0e7c56b0ac2 0xcec3c24ac38c6e) (w 0x2b162bd847e8f0b 0x11aa2d9c5b31269 0xd6c1bc494b9296 0x2b2631b86a6958f))) (q (q (w 0xdfa565c2d708fe 0x16c42d94acd869a 0x24b6496836c8b67 0x289a567c1710435) (w 0x10d61c784350242 0x15243c285b10bd5 0x201c2ba847e8a93 0x2b4619b84408f0b)) (q (w 0x2b4e2cc85350925 0x15d450dca1b0b49 0x75c13f4ad58ade 0x28d624a8a3495af) (w 0x12542c985231361 0x172c497843c9363 0xe3c2fb821895b3 0x24bc2ea438f8176))))) (q (q (q (q (w 0x2afe55f86f4925f 0x242256dc1650909 0x24c42e74add825e 0x136c2d585cc9263) (w 0x97412f893489b7 0x2b862ba85ca95bf 0x11aa4e9c9d30ba9 0x10342e84ae38aea)) (q (w 0x2b9632d86ce8ba3 0xf44573c5ad0b9d 0x11ac35482d695d3 0x201c2918a388d53) (w 0x17b408d843e9473 0x2bae374841e8237 0x20ba576c05f0079 0x28e2577c80109e2))) (q (q (w 0x138c2e64a39892a 0x7f42b14af18b56 0x2bd6040803c95e7 0x15a257bc91d0909) (w 0x2b8c2e64af98662 0xad600982b495c7 0x37a57dc203030d 0x23a42364afd8172)) (q (w 0x188c34c82b291d3 0x268e2d089a28c47 0x24aa573c3d915cd 0x24ae05d85a30736) (w 0x280403680b90439 0x10fa10ec20103e6 0x11aa57fc3d30822 0x1732580c3710af6)))) (q (q (q (w 0xe5a581c5ab09be 0xcb4197859b13fe 0x166c3d349ff8656 0x75c0ad47a78b86) (w 0x185c49c4b0583a6 0x15d42bd8858960f 0xb042ca84151576 0x2aee496843c90b3)) (q (w 0x25d239ec7cf0e79 0x16a435b4b0981ae 0x2c2e1f289308d6f 0x1fe0c3807f0311) (w 0x86a01fc03f01bd 0x45c0614b0d82ea 0x2f605e8218822f 0x2c3e22d84950901))) (q (q (w 0x17f2331c6630195 0x1b2588c32f065a 0x46a05eca01017a 0x28d2589c41507be) (w 0x2afc21f4a358b26 0x116c24a846c957f 0xa7258bc4e5162b 0x264258cc3790142)) (q (w 0x7ac4074ab7956e 0x23ec5044b1b9086 0x2c761ee843f0dea 0x277258fc2851261) (w 0xd3458e80c7156e 0x27761f58a22818f 0x1b461f586d106dd 0x31a55bc4e51555)))))) (q (q (q (q (q (w 0x28e2063c595082a 0x2afa51cc5a909ca 0x1ed255fc13507be 0x14ac2f54b1d88ee) (w 0x5a2590c59304ba 0x19dc2438b2382aa 0x18ec26f85270cae 0x164c31b85a9126a)) (q (w 0x594587448788b6 0x95438f82170c6e 0x139424a8a390a9a 0x45a26fc5930a46) (w 0x2a2c1c14117812e 0x13943a48b169473 0x120c48183829517 0x240e2cb85750aee))) (q (q (w 0x2c3e0b7827b042d 0x2c5e0c3807f0419 0xf94497c92f0885 0x9c10d4b25825e) (w 0x1c0c2ea4b27804a 0x23ec47b89fa9653 0xf9409a892e93f7 0x1f4c1248810925f)) (q (w 0x1b343808a9c9657 0x2c9254ec5d30e8e 0x3241c24b2d866e 0xd341f589d68193) (w 0x131e0ca84c6965f 0x9e42ff4b318a3e 0x47410b4b338b8a 0xf40c4411d8436)))) (q (q (q (w 0x20ec2bb837e966b 0xaac4784b37882a 0x23bc4ca4b39854a 0x274259ec8f71677) (w 0x110a4e8c49908b6 0xe5a59fc3390272 0x2cd25a0c363017e 0x2d0e0b58b3580fe)) (q (w 0x65432b4b458e1e 0x123c2ac81868caf 0x2c499455982e2 0x1fa624c87e89267) (w 0x12325a3c12f1615 0x250c4e14b4982da 0x21624a1c12f07be 0x85a42cc49f0a46))) (q (q (w 0x1b213ac16f04ea 0x25425a5ca01144e 0xb1a4a8c05f007a 0x23dc2e542c78052) (w 0x2d3e1538370969b 0x1b5431b8ac50705 0x2d4624f82c1158b 0x2d4e22d849908d9)) (q (w 0x2d561f983fd001d 0x2d5e44584eb1659 0x11d25acc7030ba5 0x13c44d94b5b89ee) (w 0x26c37149b389ae 0x120c572837096bb 0x116c1a682c1054e 0x2b961dc843686e3))))) (q (q (q (q (w 0x1a9417382c314f5 0x18be1a783510c5e 0xb2a164c0290591 0x209c3bd40298052) (w 0x1a9652e893a8597 0x14423bdc4fd14d1 0x28c53144ff89fe 0x24ee2d18b408a23)) (q (w 0x271a1b5c5a306d5 0x167458749c78b46 0x272624c89c894bb 0x2552499c0091265) (w 0x4cc03d4955964e 0x4ce3e6875e80f7 0x188a3afc49f1565 0x1c05e4623852a))) (q (q (w 0x298e2cb8ac4817b 0xeda3e4c3250f91 0xc9450a43b78b72 0x29a62ca8b36942b) (w 0x215a53dc2951671 0xc941f744b98972 0x144c177851a87df 0x1aec291833e8a27)) (q (w 0x1a8c16282ff0c96 0x10fc21e80770c76 0x26440848327003a 0x1be4509883b038e) (w 0x1d1c366836d0e96 0xd342ca841506fe 0x1d043a78aa30daa 0x1de1ee85a90b9e)))) (q (q (q (w 0x426195832f091d 0xfba162c1610971 0xc842a443ef949a 0x25fc1fc85de8973) (w 0x142c27d8a708a37 0xbdc17a85c68a17 0x74c13f454994aa 0x74e08e821702b6)) (q (w 0xfac41dc34d1445 0x194432e80b290af 0x19461b18a0a8167 0x197627882a71539) (w 0x1692505c0590e39 0xa9c5804a139242 0xf7450d4a9d895e 0x2b16475896a9567))) (q (q (w 0x2c062b483130ac5 0xdba162c2a70589 0x15b42e64b0f8696 0x2ce62728470966f) (w 0x2d063f884b1115d 0x1b25afc17502b5 0x21ea5b0c11d04ea 0xcac2454b63895e)) (q (w 0x1b125b2c32f0b42 0x28a443d4b678136 0x255e101895696d3 0x2c1e194832f160d) (w 0xd4c1aa815314f5 0x1fa4293899908d6 0x18dc53189490706 0x169439787310daa))))))) (q (q (q (q (q (q (w 0x168c05688930582 0x178413f8217042a 0x1de418f806b00d2 0x54e24b858f08b6) (w 0x25ba18fc59d1621 0x54c43d47799292 0x17642eb831f1152 0x2c1c084889d09ae)) (q (w 0xbc4179878b0482 0x29c3b441539142 0x210411187ad0baf 0x15740c3495792ae) (w 0xbcc174851912ae 0x2d9a0a9c8a102a6 0x54c11187ad02d6 0x54c49c884082a7))) (q (q (w 0x54e4508329065e 0x22722aec5591139 0x2da42ae493982e2 0x16344ca87471242) (w 0x185c30888a51152 0x2da24abc4d70656 0x18844f4889d0b1e 0x25be2e4832b0872)) (q (w 0xcac2d284a30ab9 0x183c454858d10f6 0xb2a2aec96f112a 0x173445485af0c4e) (w 0x157439888f7132a 0xbcc19682e9065e 0x22922aec4d705e2 0x54c4ab855d0bb2)))) (q (q (q (w 0x27a444e41539142 0xcac2c6858f1152 0x54e0a987ee8abb 0x135c11e88ed104d) (w 0x163c49c45d991ee 0x1cc45b185a49273 0xbc427f850b0bb2 0x22840a985051132)) (q (w 0x180a27fc7ef1272 0x189c454450b84de 0xcbc2d785a90596 0xbc4179832d05d2) (w 0x24e60fe81868bb3 0x1fba4abc15b0d89 0x22840a984ff1272 0xcac197848a82a7))) (q (q (w 0x25be3a1899489ff 0x16842454b07894a 0xcac1978b07113a 0x1844285455d8aba) (w 0xcbc2ae88a9160f 0x884420455d865a 0x1dec452855d1623 0x54c26b88a105e2)) (q (w 0x54e58881528abb 0x146237fc58f0dfd 0xcbc2b481ff048e 0x2d8e179832905d2) (w 0x2d8c30b82430a31 0xbcc174855d02a6 0xcbc28541539142 0x84c249450b865a))))) (q (q (q (q (w 0x2274449860313fe 0x16342c785911152 0xcac196832f0b16 0x90c4b5880c8427) (w 0x27fe09c86308abb 0x1634109860f1151 0x2d8e3a1896a8427 0x26e25b3c93b1125)) (q (w 0x246444989b98b46 0x4d4143868d0e9e 0x209c13f873d04b6 0x88c3d6824104a2) (w 0x1ac03482f305d2 0x774454884105e2 0x185c3048615112a 0x54c45085610aca))) (q (q (w 0x2272034c32f0652 0xcbc2c5858f0916 0x8843f74b698656 0x86a5b6c1fd16d7) (w 0x28c1294b6f816a 0xa444208b6d16e3 0xcbc14886210c4e 0x22842b08565065a)) (q (w 0x1a4197832902a6 0x29c42b888e96db 0xbcc17480a30e7a 0x229445485a905e2) (w 0x2dcc510889296e7 0x4225b9c32b065a 0x29e444c410982e2 0x42444e84a316c6)))) (q (q (q (w 0x159417481fd101a 0xcbc19481531142 0x2dcc1cf8b6b10f6 0x84c30788411152) (w 0x22842b08b6d0c36 0x2294197832902a6 0x80c420406980d2 0x1eb411282230fde)) (q (w 0xca4197856500d2 0xe12034c1531142 0x5f41bf4109815a 0x13ac55541538582) (w 0xd3420a8abe82fb 0x16ec2ce86068427 0x2292194c32d065e 0x8844208565848e))) (q (q (w 0x228627585cc8c0f 0x29e611082391081 0xcac196859116cd 0x203427589a69557) (w 0x209c2d78b110486 0x1a430384b714f2 0x2d7c44e49a79556 0x20340ce8161162a)) (q (w 0x1d1c38082390486 0x1a403584e50b96 0x1b142ec82211082 0x29c44783eb134e) (w 0x8943d680a30e7a 0x181c17482f105e6 0x90c28b84748f5b 0x17242a187ad1132)))))) (q (q (q (q (q (w 0xbcc110884100d2 0x2262303c60705d2 0x13a42ea47ad88ea 0x21ee25a887a89d3) (w 0x22724d3c2c106fd 0x285c44e4a7996ca 0x6dc06781849557 0x1b140b5815b0436)) (q (w 0x1fbc051809b04a6 0xf40c24b118c0e 0x184362815b036e 0xa0412986070fde) (w 0x9340ce895680c3 0xbcc10d809300c2 0x1861408b1100d6 0x224a035c09f0d89))) (q (q (w 0x28449d888f10ae 0x1b142ec832b065a 0x1840b5806b0e7a 0x1fbc17882f305d2) (w 0x1862e482270c0e 0x2904035ca130ea9 0x167444e88a9093a 0x1a4030858b0b42)) (q (w 0x5f60f5817c80c3 0x2274406849d0a46 0x22a403485a1047a 0xba403082cb0c4e) (w 0xcbc19682f305e2 0x22a426f87ac8bb3 0x1764197832d0c4e 0x7ac2e485430a2e)))) (q (q (q (w 0x184165823d101a 0x1a417982f105d2 0x22740b8849280c3 0x1764195832f00c2) (w 0x209a030c6070fde 0x95410a42cb8472 0x2b4178c16505d3 0x1a443d85a485e7)) (q (w 0x2cec2ae88988657 0x2104195873111ee 0x1622195c58d00c2 0x1d0c546432d8b46) (w 0x22a42cc84fe865f 0x137e0348aab0656 0x22a4030850b1081 0x18442086130656))) (q (q (w 0x2032195c32b1152 0x16bc2e684eb0492 0x23dc03480611082 0x278c16544ff8e62) (w 0x225403088410f9e 0xb2e39888f70656 0x184420823b104d 0x137c16584ff0596)) (q (w 0x28ea11dc56500c3 0xca445442cb8676 0x2294143825504b6 0x290453c432980c2) (w 0xcae413884100d2 0x225409a82510f9d 0x22a42dd831f0c16 0x1d3c113832b0652))))) (q (q (q (q (w 0x7ac39d86950e5e 0x184452824f101a 0x209a18fc0691082 0x184452831f0482) (w 0x1a443d85a50476 0x12b443b406196d2 0x12b4236406989ce 0x1a62b780688477)) (q (w 0x1b218fc8ff08d5 0x184357406d80c2 0xcae03089548653 0x25e219dc061143d) (w 0x1844fe44df80c2 0x73603081cc89ff 0x3a285c0611401 0x184006400f80c2))) (q (q (w 0x145e03089a0801b 0x10d22aec0611345 0x1845a5443580c2 0x2f603080bc8acb) (w 0x2d5210ec0610439 0x1844a745d980c2 0x1860308b608c0f 0x1082357c4d302b5)) (q (w 0x165c46046c58de2 0x23144e488c68e7b 0x10c429c806c8f5b 0x10c627f86010bfe) (w 0x1f3e25d84b7110d 0x1fbe42684f914d5 0x11da406c00f0d8d 0x1c3a23bc2b70a1e)))) (q (q (q (w 0xa72287c00d001e 0xadc17d800d001e 0x340078726904f 0x3400787129083) (w 0x223e413847890f7 0x220a449c16f00d9 0x87a44ac4b50952 0x12bc443421f84f2)) (q (w 0x210244ac89511a2 0x17042c44841880e 0x163c2c888bc9133 0x22960b88a72913b) (w 0x1022454c1711669 0x2aa42e644098ae2 0x53e02f814e929f 0x137a4aac16b0311))) (q (q (w 0x289a4abcb2709fe 0x12424bcc06d09fe 0xb1c4f449a182ea 0x158404385629347) (w 0x280628b88e493fb 0x161c10c85f90721 0x3400786ee8bf3 0x287e006871a9427)) (q (w 0x28ee2e1842f0bf9 0x1b24bdc0bb12f5 0x87209ec145027a 0x2e44bb421d82e2) (w 0x29ae0b8821492ef 0x29e62e085c3001d 0x24aa50fc00f143d 0x263c01a4aa9853e))))))))) (q (q (q (q (q (q (q (q (w 0x28452a4aab85b2 0x2c560b881d29623 0x215a59dc0990e49 0x1b644c84b4b8b52) (w 0x22d236cc41510c6 0x24b421f4b55849e 0x234c09a83df054e 0xd3403b87dd1112)) (q (w 0x2c2410d492d882a 0x4ac21f4b0982e2 0x2c362d08b0c96bf 0x7401089f90f05) (w 0x4a4098863a96c3 0x26c11086e08253 0x2d9e0ee8af896cb 0x2d925b4c2210ffd))) (q (q (w 0x2c2a5b2c0d1161a 0x12ec4454b6b826a 0x2dce04d871496db 0x207a5bac0bb161a) (w 0x86412a824110c6 0x211406888638b42 0x2d94423885116ea 0x1adc4274b758e9e)) (q (w 0x1cbc39888f716ea 0x211c42880a30f8a 0x12c42d24b7596ca 0x2dd454a85a496ef) (w 0x123254acb650fca 0x16845844b6583b6 0xb043e54a95952a 0x16ca5bac7d91613)))) (q (q (q (w 0x17bc09583330a56 0x1d3c21f843d0bda 0x1ce437c8b3f0e5e 0x2c8459f89008a57) (w 0x5443a786710df2 0x5e4397873b0e72 0x75c2d287e10b6a 0x24343f5824f0fc6)) (q (w 0x2ec120821b0432 0x1fb454a87f90b46 0x1efc09a87630fce 0x1fca2d9c22104a2) (w 0xf7c2d98b798426 0x16ce11082510f7e 0x2434399c7330b49 0x1ff45bdc3dd152a))) (q (q (w 0x1fc22d9c2210b66 0x8842d98b7d814e 0x2dfe11087f48b67 0x256c23745b38b66) (w 0xe5a4adc45b054e 0x75c13f8121161e 0x90410d82190592 0x21120ebc5a30176)) (q (w 0x1f141ef81d71412 0x169439888fb04a2 0x75e42587e5094a 0x211c0eb8b7b109d) (w 0x210a0ebca950b66 0x16cc0eb8b7b814e 0x16ce110885083af 0x75e0eb8b818ffe))))) (q (q (q (q (w 0xd2c2bb8a6f072d 0x287444982149707 0x17b417884829127 0x18dc1bf85770af6) (w 0x14ac2d242f18daa 0x1f742518b8587be 0x27c443887931112 0x2e125c3c5ef064e)) (q (w 0x2094518876b1042 0xc9c5c382410f86 0x1dae2f685ef0b6a 0x24842d284a31249) (w 0x1dac3ac87550df2 0x236412088308eb3 0x46c2d485b50ed7 0x1d643ec813507be))) (q (q (w 0x16d412088288eb3 0x1d3c1f285ed116a 0x1dfc446872f0a56 0x1f4425185a510b6) (w 0x9543ac88b110fa 0xe5c49d82a08a57 0xb24051852b081a 0xe6c4b28b270432)) (q (w 0x14ae0eb8a950b46 0x23dc48c896b0ed5 0x169439787310e9e 0x1d6645e8817119e) (w 0x14ac3b5c0a70741 0x246637c87388a57 0x14aa492c4970e85 0x2e0c1b7452b81a2)))) (q (q (q (w 0x1cbc398874f11f6 0x1f14518c5a507be 0x20f412a80a30946 0xe6c10c88430592) (w 0x1dac54a884b0b46 0xbc2295c0d10a56 0x19d40b442f18e9e 0x1c9a5c3c005170b)) (q (w 0x168c4b28b898136 0x34429581d70ed6 0x2e2e42c80108a57 0x44e089814f04fd) (w 0x248c206893b0dc5 0x1ce437c80a30fbe 0xb2444584a30b4a 0x2ec1cd8965116e))) (q (q (w 0x53e46d88cd0b46 0x6140f881fb00d9 0x2e3e38b852c971b 0x1daa5c8c7430b9d) (w 0x2a540eb8851029e 0x4d4589414f8a56 0x1efc3f985b504b6 0x1fc20ebc2210fc6)) (q (w 0x1dc3fe452b8442 0x1dae29582210fe6 0x168c05d82c90869 0x53c3b5847d152b) (w 0x2a52589c2410ed7 0x75a5c9c47d029e 0x2c4c5c9852b04a2 0x126c54f41d78ed6)))))) (q (q (q (q (q (w 0x29c0eb449b88b6 0x1dae47d8b0e83af 0xf7c1a6863f0b49 0x28c05387c51086) (w 0x1f942528b93108a 0x88442341d783ae 0x75e0eb863f8fea 0xa7a589c23d1035)) (q (w 0x168405d8435161a 0x1efc5bc87f09727 0x26c05180a71726 0x75c0a782210ff2) (w 0x2e4e04d829e96f3 0x168405d8435161a 0xe040568862972b 0xe0620a86d50e9e))) (q (q (w 0x12dc424898508e5 0xdb42d28b770546 0xf7c1c086c90e5e 0xe061a682510f8a) (w 0x2dec1c08077109d 0x1f944258b95108a 0x18fc0eb814f16f2 0xe0605d843483af)) (q (w 0x42636a810905e1 0x1054178c5a50e5e 0x44c10a44358582 0x11ce48e85a48227) (w 0x18fe1c282c110f9 0x42221ac4a30869 0x4263e58b750946 0x10fc431c9190b49)))) (q (q (q (w 0x128c16082f0923b 0x18fe4c8863e85e3 0x1c4c3638b8b0e1d 0x22ec21a8882930b) (w 0x28c4e187d29323 0x21fc2d2873111f6 0x23ec4a34b759156 0x2de615385a50e62)) (q (w 0x81405c832b15f9 0x56a5bdc18d0a2e 0x5ac35a81d30466 0x2dd24c2c9851717) (w 0x26125bac8bd092e 0xe04593809b16f6 0x26160a781d70592 0x27e405689650e4d))) (q (q (w 0xb042d2872f0daa 0x22b444088b90946 0x26c1c08985118e 0x2616164814f03ae) (w 0x168c5ba87691175 0x248c051810896f7 0x169439787390df2 0x125c21a841510fa)) (q (w 0x2de221ac9910213 0x22c44428923895e 0x2dec3b48435119e 0x2afc3e544358b46) (w 0x44c06f4b798146 0xe0c46580ad0482 0x1c9c36a8b4b02d6 0x1694051872f0faa))))) (q (q (q (q (w 0x22e4251834d0582 0x10d446388ad1102 0x75c04d89850b46 0xb1c3964113829e) (w 0x29c0898435972a 0x2592089c1d7029e 0x233a4c2c713019e 0xbc45bc49919322)) (q (w 0x20c25a5c34d082a 0x259403080ad0db2 0x9545a5870f02d6 0xbc443e46d989be) (w 0x261420a86d91162 0x1cda36cc03b0046 0x169416c89858cb2 0x231424b82c1054e))) (q (q (w 0x231c45688811172 0xac3b486d905b3 0x75c08982c90702 0x24b21c0c09b029e) (w 0x12bc3ac80a3049e 0x2dd408488b1110a 0xac3b482d91322 0x42608983810b46)) (q (w 0x137c08e8b6500d9 0x29c08485a102e2 0x75c08980230076 0x1054178883c8047) (w 0x212c4238a95108a 0x53c21a814f0046 0x2d4371402383ae 0x2ec58783908213)))) (q (q (q (w 0x8c5c041138b46 0x86c58a810883af 0x236c2d0817100c2 0x26c4aa86e280c3) (w 0x230a084c02303ae 0x10fc20681131412 0x1cc439c88fb0df2 0x222c03084a30b4a)) (q (w 0x4d41ef81090076 0x53c0eb80a30fbe 0x8c42888cd0f32 0x24fa011c023116e) (w 0x29c011406184aa 0x42615389608047 0x44e3678575063d 0x21020a7c12b13fd))) (q (q (w 0x26c37041d787f2 0x12e434181ee85b3 0x1d720f7c07900b2 0x1d4a18fc363016e) (w 0x2c7c2d489f11536 0x13e431943818b52 0x10d6364836c87f3 0x17ba25cc2510f7d)) (q (w 0x169226fc327064a 0x6fc0f745ef895e 0x105c5af41ef8886 0x139c19b87708d07) (w 0x18e44e146d98956 0xaec5634759895e 0x1d7647a88be8577 0x1e1218fc007063d))))))) (q (q (q (q (q (q (w 0x1dc629186370e9e 0xb6a3c2c4751189 0x16844ce48418d5a 0xf6c19a8442925b) (w 0x264602180f487b7 0x1b0a4cec1ab01e9 0x70c24046478c8e 0x3ec0d5899893ff)) (q (w 0x1a543388949050e 0x125c2d2873b0e62 0x5c41b580aa8357 0x23d43da81ab0f6e) (w 0x151c22141ab8f36 0x248437c85eb0b4a 0x1a3434886930e9e 0x6ac3dc81eb050e))) (q (q (w 0x4d410985b50f62 0x944120879b0f42 0x1e820d5c24f0f3e 0xf7c0d5825b0482) (w 0x8843ce82510f36 0x1ed20d5c0230f66 0x16c4294421388f2 0x1af435d86b10c96)) (q (w 0x88c0d54529867e 0x1bd447d89da8357 0x192e20b86830236 0xb22341c3371285) (w 0x7bc14346bb82e2 0x1d3c34a86f90bd6 0x283c3a0874d0e96 0x16a43ad87a50f56)))) (q (q (q (w 0x9343cd41ef87ba 0x104420b81ef026a 0x1e7c1ee82210702 0x7be11180230f76) (w 0xa1c2218b670f71 0x2e2c288419b8336 0x66c09a83818f36 0x1a5437c85eb0a3a)) (q (w 0x1d343a585a30e9e 0x283c3ce87b10e82 0x16a41ee822100ee 0x7bc31080230f76) (w 0xc0419f419b8446 0x18c424e84a30d86 0x110c0b8806f0f6e 0x85c13a833b0b4a))) (q (q (w 0x289c36689210df2 0x1e743a3874b0b46 0x1dc1108a0f0f62 0x1d6c3dd87a107ba) (w 0x97414282230f56 0x66c12a825b04be 0xe420cdc1ab0046 0x15aa0d5c363017e)) (q (w 0x7405941ef8a0a 0xa041b4819a803b 0x119c10940b38bc2 0x24841b985a50546) (w 0xf7450787470d9a 0x2cc14085e10046 0x88c3dd419b8446 0x90411187a08427))))) (q (q (q (q (w 0x8c12d82758426 0xcee0cd85e10502 0x1ed44a284670b49 0x19bc47a86cd1242) (w 0x69c0f580fb0f72 0x119e3cd83df026a 0x1c416985470a51 0x25142d28443008e)) (q (w 0x248437c85eb01f6 0x1a4c3a7866d11f6 0xa1c346868f0d22 0x192c08d841108ce) (w 0x1e7c3cd813507be 0x9d42da824f04a2 0x1eec3d587a50eb6 0x2cc2f082810046))) (q (q (w 0x2ce111833b0336 0x8c08dc2230f65 0x2ce05985e10502 0x66e3d0823d0f3d) (w 0xfac4dc883b1021 0x95411e823f0f82 0x33c5c6433b8b52 0x208c0b589590172)) (q (w 0x8843f1809b143a 0x96c12a833b1002 0x2c4a19dc25b0336 0x2af441a44118482) (w 0xcee12d833b0822 0xed61da835101d9 0x10c326866706de 0x97412d80fb01ee)))) (q (q (q (w 0x1eac3ad828504be 0x1d1c366874d0ce2 0x8fc3cd83eb0b9e 0x16a412d87a10676) (w 0x119e2d087288823 0x23c17384611229 0x18c4314835101ce 0x1ad4389408f92da)) (q (w 0x39e10c80bb0fe6 0x1e0c45e8151011d 0x168c2d0871310be 0x11c0218a0901ce) (w 0x26c07d80f7008a 0x19c412f825d04aa 0x29243a386cd0e9a 0xfac2e787410e9e))) (q (q (w 0x104419d82850b52 0x25640678188811f 0x95404d86fb02d6 0x8fc110808f0f7e) (w 0x67c1408b710822 0x23e20885c90676 0x39e3d082410f75 0x21c22b8ae508b1)) (q (w 0x65c28b820d0c3e 0x334067815b030a 0x5ac4ac80d10172 0x26e450e809b0e4a) (w 0x115a0c4c2410ffa 0xbe421b84510bb6 0x1e5c0e4820d010e 0x33c0ad81850a2e)))))) (q (q (q (q (q (w 0x168c06880b9019a 0x208c0b586b512b2 0x62441a87e30136 0x2cc2f082810442) (w 0x39c12a8a1d04b6 0x23c19d819f04b6 0x148c24a8ab6811f 0x179c57b85a4819b)) (q (w 0x39e17884a30582 0x173a0c4c49906e1 0xa9c58e419787aa 0x135c50a898f0546) (w 0x173c2e6852707ce 0x23dc35685eb1642 0x1cbc39887390e9e 0xbc425182c10b4a))) (q (q (w 0x1ec42d487a50eb6 0xfac1c0420d8f52 0x169439888f70b9e 0x168c2d485e10946) (w 0x97e28b818684bb 0x1ea2142c5a3023a 0x23c140820d04ba 0x1cba106c2210f3a)) (q (w 0x16a425a85a50f02 0x9762d081710f52 0x47412e825f0f71 0x1edc2d08171164e) (w 0x8843ce808f041a 0x9d4035885c841b 0x2632035c08f093a 0x27240d282750be2)))) (q (q (q (w 0x1a1447d894912c2 0xa9c2d2872f0e62 0x1e7c04787a9092e 0x97610687bb049e) (w 0x1ee412e88f50f69 0x1ae10687bb00d6 0x86c593828510d5 0x9762d08171023a)) (q (w 0x97424681db162d 0x1edc2d08171042e 0x8343dd824f00d6 0x1ae14082210f3a) (w 0x11fa106c34d134d 0x288212ec2970536 0x8843f5425f873a 0x88405187be850b))) (q (q (w 0x1ac2d487431222 0x121a19dc47d121a 0x106420d84ef131e 0x1f4c15389c90582) (w 0x2d8405187d70f8e 0x2c84488840d04be 0x23dc35684df13e2 0x1ce436a874f1292)) (q (w 0x128c2d2872f0e62 0x16a4035808f0166 0x11f4164833b02f6 0x220a12fc3690ed2) (w 0x24842d2833b892e 0x93440443718e8e 0x244444187cb12d6 0x97c48785a906e2))))) (q (q (q (q (w 0x10ac56b425f80d6 0x904510821b0432 0x23c21b8c5a30176 0x13842da83b70b02) (w 0x1f8c0b1815d09e6 0x272412782410fc2 0x1d8c22d82a712c2 0x252447d87ed0fce)) (q (w 0x140450689468703 0x23ec16087710ff6 0x9443df83810fee 0xe062d2872f0e62) (w 0xe043f9839d06e1 0xa0425182210ffa 0x1ac04780b30bc2 0xdc623e82c904be))) (q (q (w 0x2c843148129050d 0x16040b1815d0352 0x27243e988110b6a 0x20ac22d82a712c2) (w 0x22ec42f8251049e 0x1cec34a88c10482 0x1d3c26f87311292 0x169439786d516c2)) (q (w 0x7a414341298946 0x93c09888150703 0x26fc52888d30f12 0x149c1a683ef069a) (w 0x2cc21c85eb1642 0x1cc447d873b0d2a 0x128c2d2872f0e9e 0x11fa1eac41b0832)))) (q (q (q (w 0xf54208c5750bc6 0x18dc09482f10582 0x4a625185a50e5e 0x2c9c4b2809b0541) (w 0xe742d180bb138e 0x20ac42e875c87ab 0xb6a243c8c10482 0x4c4143807900e6)) (q (w 0x2c84293893507de 0x137c05984390bd6 0x106c2088a51149a 0xd3417882c10832) (w 0xf545b08129090e 0x1d3c34a88fb0d5a 0x1cc439c86d50c6e 0x128c2d2872f0e76))) (q (q (w 0x23c05982c906e2 0x1ce12f847d00d6 0xdb203cc1310701 0x1e450a83e9055a) (w 0x17ac59085ed0a4e 0x1cc43a7869511f6 0xd342d2872f0e76 0x21fc3e58809092e)) (q (w 0x93c42987751106 0x2e4a094c88904a2 0x168c05d83d512ca 0x222412088248263) (w 0xa1409881290b6a 0x264c50b41298166 0x243c0944371900e 0x1ac047825f00e6)))))))) (q (q (q (q (q (q (q (w 0x13943a48b3880e7 0x2c3416c4129854e 0x23ec4a387f30176 0xa9c25785a50e62) (w 0x97e11087f90fee 0x1cb446789231179 0x2cc12f8131058e 0xa1412fc3690ed2)) (q (w 0x1cea142c06b00e6 0xec4ba42d9927e 0x47424681db00da 0x16840b88b27042e) (w 0x1cc12f8285110a 0x7ac560406b80d6 0x4a6255812880e7 0xdca12fc16b030d))) (q (q (w 0x1d1c36682859522 0xb400c894c8703 0x1aa00cc04502c6 0x13ac404402d8446) (w 0xfa6378841c87ab 0x20321f7c41b0c75 0x135c2b04411801a 0x121e2d189ae8833)) (q (w 0x137e01280c100d9 0x2602280c5a11341 0x167410f45118b3a 0x14a62cd8a3a843f) (w 0x24320ebc3ff03ad 0x168c0d5454782f6 0x16062cb89d08357 0x622106c5970419)))) (q (q (q (w 0x167445241898b2e 0x178e2ce85f88bb7 0xe3a10ec5a10439 0x16dc598438f8b46) (w 0x17e62cb8b508be3 0x1622218c59d0861 0x168458a461f8b42 0x18fe2cb863e8c43)) (q (w 0x2e0a325c5930ee1 0xaac00c46678ae2 0x18be2b8862e8033 0x255a336c5a312f5) (w 0x13742f8466f8b3a 0x1a362d08ace8be3 0x18ba347c49912b5 0x1634016462f869a))) (q (q (w 0x1a4e0078a54805b 0x76082808d0039 0x41646080bb0f75 0x86010801f0905) (w 0x1cc219dc4a30675 0x2a43cd46c3967a 0x1d26050871a8e53 0x8ac2c08b211645)) (q (w 0x1d7634286370e9e 0x42058c0e50161 0x118423f47718142 0x1e0605087268eeb) (w 0xb9a403c07f09bd 0x8b2271c4f509c6 0x16d407184170ae6 0x15ce2d4866489eb))))) (q (q (q (q (w 0x16942f38ac30e5d 0x125c43e82c105e2 0x119c45588b108b6 0x1ebc3f888af1372) (w 0x9542c68221011e 0x1e844dc882a811f 0x8c05987ae901b 0x2ce2c685e10502)) (q (w 0x1c6a035c58d00d5 0x2d43924823800e 0x16342f7887c9057 0x25ac3a389211077) (w 0x26a2429c8b5115e 0x243e2d488a58b1a 0x1d742c0820f02d1 0x1d763a786371642))) (q (q (w 0x20a22acc55915e5 0x1564458875d047a 0x22ac3f8887d058e 0x16343a785eb0a3a) (w 0x135c27782e70cf6 0x23dc4ca8b0315ce 0x22cc41d872f0e62 0x216c4468131121e)) (q (w 0x214c40785a90fe2 0x1caa277c8af116a 0x1a343108559816a 0x1e433b83ee8c43) (w 0x1a543ae85ed1642 0x1cbc39d887d0e9e 0x16d431088b11076 0x203c45582411052)))) (q (q (q (w 0x1784140824f0262 0x1fc43bf888d0b1a 0x2cc11088af09de 0x1e603587af011e) (w 0x203a047c06b10a5 0x1e43e8808f049a 0x1e43e8825100d6 0x23e3b4807980d6)) (q (w 0x4c610781931319 0xfbe52485a91145 0x13a20cbc5ad032d 0x13440ac44e987ce) (w 0x13be360866882b3 0x188642f87831269 0xc72334c59d14a9 0xf1407842bd857a))) (q (q (w 0xc7605f898881e3 0x22421e2c6b50021 0x1882360c323159a 0xf7c07b46219122) (w 0xbec00686928ebb 0x13440ea853c8d27 0x1cdc355807283ab 0x20ee23a87f68f07)) (q (w 0x1fda429c4b510f1 0x13c43c2485f8ed2 0x12d4444478589ae 0x244613c8216921f) (w 0x234220fc10b083d 0x1dee3bd878b09f2 0x62a3c5c93b01dd 0xe420c5c1cd00fa)))))) (q (q (q (q (q (w 0x2aba48ac361085e 0xb4419f49238732 0x24fe2ce858885a3 0x2cb24a1c17115a5) (w 0x1394457494d89ca 0xa5c14c838292b7 0xc9c505852c92f7 0xb0425184829303)) (q (w 0x4f401149898b22 0xe5450b49a1828e 0x26be2e183ca872b 0x274611182210f39) (w 0x27443f282250f45 0x276e08880c293a3 0x173c2ea85af15dd 0x2c0c57888149417))) (q (q (w 0x200c0b087e4902b 0x13c44d64a0d9092 0x12462cc84909477 0x2e424cfc59d133d) (w 0x12cc54f4a4987ca 0xbb417c85188967 0x6440ef81b0949b 0x19c434081e51202)) (q (w 0x13c42d785d30e9a 0x17aa0efc12f07ca 0x796130822b0382 0x1aca130c51f0ee9) (w 0x1e6a1f0c5d507c2 0x27ac2d24775847e 0x8b408385ec9203 0x16744884a9584c6)))) (q (q (q (w 0x1ae03587ae9223 0x1a2647d88f70d11 0x20f415384791091 0x1a7435f4a9b8546) (w 0xfac54d83728d7f 0xe0c27582d09537 0x404680490196 0x1af437480ed0842)) (q (w 0xb9c35886490cd6 0xc142b685770b56 0x17542e7810700e2 0x3ec54686b7032e) (w 0x1b3433887470eba 0x110c4848a9b0da6 0x1a2436b86610dea 0x4bc1f5883f1072))) (q (q (w 0x12627585d48003 0x1f12038c23f0f89 0x1bdc48d408d8002 0xb46296848081db) (w 0x172a182c389058d 0xde2324c3eb152e 0x3c006829d0542 0x1c245a942fb85f6)) (q (w 0x13c45ac46618b02 0x18aa259c4b30cd7 0x8b44c680e301ca 0x19ac24d462b8b6a) (w 0x1af61f280488cd7 0xe4a384c26f1371 0x11b205bc363016e 0x166444c475d95aa))))) (q (q (q (q (w 0x24260bd89d09133 0x12ac235491b8146 0x58451d44ab89ca 0x143a4c6c8f71292) (w 0x173254bc5c30b82 0x19ba489c22d1226 0x212a1fdc16b07f6 0x13d254dc7f90442)) (q (w 0x88c3db44f584c6 0x23a557c84b014e 0x212c5578ab78446 0x2845a24aaf91b6) (w 0x5ac03f4abd814e 0x2abc54d866f0e1e 0x26c42582230f6e 0x212e42582230f6e))) (q (q (w 0x236254dc4f115c5 0x271c1a5824713ba 0x16d405187d90592 0x1c2446d866d1062) (w 0x199c1b74aaf9096 0x1d1c3a786cd0ccf 0xf7416489e30e82 0x2b0e12388d89583)) (q (w 0x2ec05187d91582 0x20c44dc82550b46 0x212c38488db0cda 0x19b6557839d118e) (w 0x19b633680a71161 0x15f40ad8255031d 0x1fe4235816b0d6a 0x1d1c11286850e02)))) (q (q (q (w 0x63e278896b0e82 0x1fe42e3816b0d5d 0xb2448b82250786 0x17841ad85a30b12) (w 0x284387866d0f6e 0xf0e42582470472 0xf0c46d8a970b11 0x231a1e1c35b0b46)) (q (w 0x63c46d8923168e 0x233c48b84af081a 0xf0c15b82c9110a 0x19b43db85a30546) (w 0x28438780a90fb2 0x20c42d78243102e 0x212c12388d90472 0x77e0b081de831f))) (q (q (w 0x1fe40b58607030d 0x21a43c7878d03be 0x1fe20efc1511136 0x56c0b582b7844a) (w 0x231c2ec858909a6 0x132c28741df83be 0x11ec2c48319077a 0x63c56381df119e)) (q (w 0x90c41888d9102e 0x1edc2d18239048e 0x2a43ec835b0cda 0x304050870f1096) (w 0x63c4b282b6831f 0x1edc2d180a10e1e 0xb54065418f8cda 0x1ad438741df910a))))))) (q (q (q (q (q (q (w 0x26ec112826f0ff2 0x110c05681df1722 0x18f437c893b072e 0x24c43a6874b081a) (w 0xd6c2d185af13c6 0x19b43db812f0592 0x212c05487d907ca 0x63e0c78399118e)) (q (w 0x2b0a0efc2391095 0x212c0ef8831031e 0x2c12280aa831f 0x77e336818f1096) (w 0x1034164893b0e1d 0x1c3a15bc25513e2 0x236a16ac5a3145a 0x1d4c16a826f056e))) (q (q (w 0x212c0e886890ae2 0x23640c788b107d6 0x212c0ef8a93048e 0x77e11c8830831f) (w 0x233a0c7c84b031e 0x205c26b84f108ea 0x16bc42582430b9a 0x29c32a88b0856f)) (q (w 0x8943db80a30fb2 0x22c216ac18f117a 0x9143ec8655157a 0x1fe40c788bd1096) (w 0xadc3a386cd05aa 0x3b636680ec831f 0x77c0c78ac31095 0xf7c4b3418f9096)))) (q (q (q (w 0xade275877283bf 0xb562d683d10b95 0x1cc21e1c60912e5 0x26ac33743d18d12) (w 0xf744b444d38c22 0x9bc30686008a1f 0x22822d6c59d0b76 0x12d42d245cb8b5e)) (q (w 0x2411188228bb3 0x314053808e8c1b 0x99c38a860d011f 0x1e640048007143a) (w 0x16c032876d043e 0x16e012802700c6 0x29c39583eb1721 0x16d42c58009000e))) (q (q (w 0x16c593859d0f32 0x87c1128822843f 0x16840c784a50012 0x91c3ca421f964e) (w 0x1c00486fb043e 0xdc457d8790800f 0x16840c780070eca 0x2c9c2ce87990b6a)) (q (w 0x9c10a825500b6 0x2872003c245004a 0x1674031800704fe 0x19402d8227164e) (w 0x263088600800f 0x63a012c11306d9 0x11f4164402791ca 0x18e23e854080b7))))) (q (q (q (q (w 0x63a014c47d0051 0x11f446b40658a6a 0x87e245818e8227 0x63a113c48d031d) (w 0x124c0c742c9891e 0x123623e853c8917 0x63a0bcc47d02f1 0x167c0c7448f8b42)) (q (w 0x14d62cc818e8927 0x63a0b8c171031d 0x14ec0c745318a62 0x14de29b818e8a77) (w 0x63a0bac175031d 0x12240c7416d82da 0x5de0bb818e8913 0x243229ec9e9031d))) (q (q (w 0x2a140c7454188fa 0x15762ae818e8b33 0x73a2cfc975031d 0x1a340c741cf88fa) (w 0x1406280818e8b43 0x63a306c9a3031d 0x176c0c7461f8c3e 0x1956535818e8bb7)) (q (w 0x63a336c47d1375 0x11f43d6468d9402 0x1d96454818e8e1f 0x63a3b6c47d1139) (w 0x2c340c7421d843a 0x151e23e85468ee7 0x63a396c72d031d 0x24b40c7446788ce)))) (q (q (q (w 0x1e3e5a4818e8f1b 0x21ca3c8c943031d 0x267c0c7479588fa 0x1246248818e8f33) (w 0x7520c7c899031d 0x11f442a41d588fa 0x14e4138860288fb 0x2b4174864a8f5b)) (q (w 0xb0425185230bf2 0xe7c0eb82fa85d3 0xbd417b8ab70872 0x16342f0802305d6) (w 0x1c14082230e36 0xbae003866883af 0x40620b8101087d 0xb2217bc95b1165))) (q (q (w 0x1c03642fb82da 0xca6003832880db 0x73227fc00709fd 0x1c28541cd800e) (w 0xa8600382a08a17 0xa7217ac00705e9 0x1c52a429d800e 0x145e00385168bf3)) (q (w 0x15922aec0070ab9 0x1c58c4565800e 0x152600385488cd3 0x2c42303c0070c0d) (w 0x1c21847b7800e 0x1a36003868c8863 0x25e209ec0070279 0x1c10e47d9800e)))))) (q (q (q (q (q (w 0x62e003818a843b 0x1622003c0071341 0x144a3fcc35b0926 0x18dc51c4513833e) (w 0x281410b48178daa 0x16660ba85991047 0x12741608adb05d1 0x852418c6370a46)) (q (w 0xa3c303884b8172 0x21562858292851f 0x21a6233803b0a15 0x24aa439c59d1665) (w 0xec06f488580b6 0x226e098862a9133 0x135244ec171030d 0x180226ac5bd0a62))) (q (q (w 0x91c46541198232 0x22a408d88469153 0x5ac03f866e8237 0x1c9c05988cd1163) (w 0x22a4423809b014e 0x1692059c11b018a 0x17f208dc1eb05b2 0x2cc5bf42d980ca)) (q (w 0x1c9e11287b28167 0x232c0598247108d 0x1e9c0c788268167 0x209e1f5865c8f4f) (w 0x14b2454c0b9007d 0xb1c3c848bd838e 0x232e56285ee918f 0x1cc2466c7430ba9)))) (q (q (q (w 0x2e22467cb77131a 0x175405948d782d6 0x228447585d891b3 0x262c46c48a18b5e) (w 0xfac44082a706e6 0x29c45680a30faa 0x236e059881309e2 0x175e46d85d71189)) (q (w 0x286410b47278e4e 0x16940b6858b0b1a 0x17343a38921142e 0x211c11c882d0b5e) (w 0x13ac2eb87b30446 0x1fd425a80b31026 0x1c9e46488810e4e 0x1fc285482d94fe))) (q (q (w 0x1274462c17108ce 0x1b442bb8b9091b7 0x163c3c088ad07d6 0x1fd442388db118a) (w 0x1ecc41682250446 0x232440984eb0bae 0x1692393c7270166 0x20b62b6857511d2)) (q (w 0xbfc15986bf0679 0x14d40ba8a7285ff 0x1afe11287f4867b 0x1c9a464c5d70f66) (w 0x23240b5872795f6 0x5b457d47818f02 0x2cc3c288129193 0x5e60bc82168f0b))))) (q (q (q (q (w 0x9143ea83eb11b1 0x5c457d48138166 0x1c3e387888091b3 0xfac3c283811025) (w 0x1e0445682450faa 0x1d1c380870f0166 0x1e0445687851026 0x1ecc0b886be8167)) (q (w 0x1afc39380b30bae 0x211a059c5d70f66 0x175c3d980b30446 0xe0605d85a08167) (w 0x175e2c785911172 0x211a35fc0b50a21 0x1ecc05982230486 0x9e43480268e1f))) (q (q (w 0x1c9e33781fb11f9 0x1c3c2eb80b30046 0x5bc06989528047 0x235c38740d3827a) (w 0x2cc01181f9030e 0x7ec0f8806c8047 0x211c12180b283e3 0x8e01187f50442)) (q (w 0xf82059c5e7087d 0x2c6c45941f99606 0xc8c193847e83f7 0xdfc2ebc57b07c3) (w 0x1a9c387c6d50c6e 0xc8401984a705b6 0xf82253c3250646 0x2b2a3c0c45b0932)))) (q (q (q (w 0xc8422d8499054e 0x249a24cc3270646 0xc9419383210b52 0x1ece1ee8a7c8f0b) (w 0x1f562d2898505ad 0x1fd6007800d0d15 0x8a30cc6190045 0x182c01146138c26)) (q (w 0x185630a80228c17 0x8a1ffc3ff0045 0x186c011439f873e 0x111622280228c37) (w 0x8a0a1c1430045 0x183c01144018802 0x100e20180228c1f 0x8a202c4050045))) (q (q (w 0xd0c01143fd87fa 0x112622480228687 0x8a214c4290045 0x109c0114425884a) (w 0x10b62168022884f 0x8a215c42b0045 0x112c0114447888e 0x113622680228897)) (q (w 0x8a1a3c3470045 0xe740114345868a 0xe661cc8022873b 0x8a0a4c1490045) (w 0xfd401143f387e6 0xfde1fb802287eb 0x8a211c4230045 0x4fc01141418282)))))))))) (q (q (q (q (q (w 0x4ee09d8022827f 0x8a0a5c14b0045 0x11640114147828e 0x113e227802288b3) (w 0x8a229c4530045 0x1144011445588aa 0x8e22b802288a3 0xd22219c4390865)) (q (w 0x10e41d243498872 0xe8621c83a0874b 0x1a21cc4390c39 0x18443d6400780be) (w 0x18762cb89a688af 0x2a523d6c01f170d 0x16d40f248138b6a 0x211e2d7891283cb))) (q (q (w 0xbc2418c5931061 0x164c07342f18b26 0xca429b856881cf 0x10a4510488180da) (w 0x22e605387aa915b 0x20fc55b88d78446 0x1692486c24711cb 0xa9c3ea4913930a)) (q (w 0x248e1918321095e 0x24b61238223107d 0x2b444885910709 0xc8c0b885a1090e) (w 0x8843f64385864a 0x1c7c1c2c6d5070a 0x202c0f584b514b2 0x21e4123883f049e)))) (q (q (q (w 0x227a0f5c92d0f56 0x243445381eb0c1a 0x294c1c286f29287 0x20fc4a18429026a) (w 0xb841288133048e 0x14c02b805505be 0x17f449687ab05c6 0x18242dd853500ca)) (q (w 0x243445381eb113e 0xe16214862083d7 0x1b5431b85d70c39 0x16922ebc597064a) (w 0x128c2eb890d8e5e 0x175e0f588910b2e 0x165c19283230e1d 0x175e2eb88788e1f))) (q (q (w 0x20fa496c4a310f1 0x1fb41108943848e 0x1a2c016876092b7 0x221405d8965111a) (w 0x7ac11187ab0b46 0x7ae4a1895b0bae 0x113a2ebc8d7107d 0x202a3b0c453010a)) (q (w 0x249c4a1c4eb0486 0xc842d4858d124f 0x7ac4518325064e 0x8942ed87ec92b7) (w 0x20fc05385db8f56 0x63c3fa497591ae 0x63e1bc83fd07e6 0x20fc4ad8975114d))))) (q (q (q (w 0x16c44f885311ae 0x1e124bac399122e 0x166c24e88a71286 0x20fc4ba858b0926) (w 0x227c0f588a311ae 0xc844a1854a8f0b 0x227c0f588a3064e 0x250c387871e9287)) (q (w 0x227c3c2889110a6 0x63e151818e8e3f 0x1ab41bf82d70696 0x169439787390daa) (w 0xc8c190871f10f2 0x22442c88853064a 0x229a38fc89f0f0a 0x227c429871f12b6))) (q (q (w 0x1cb43f6471f8bae 0x1ab416d80331287 0xb1c39787390e1e 0xe7c2d287ab10f2) (w 0x224442985910e3e 0xc8c190889f0f0a 0x169425d89428067 0x229c1f787551242)) (w 0x1c7e2c881eb0a7a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,58033051464416525168123929),(2,14499438098204019703812),(3,1144002826306986102),(4,77078245480487479047364798),(6,128657491853459),(7,128657491853475),(8,131952268165232),(12,257522057164194992526507319301),(14,3173191286739557343248),(16,13208400238713586335751),(17,9445732883617782431840),(18,304565894498710824090092585028),(19,869291496448401510),(20,14362927207),(22,8523522113),(25,1080985970654576719),(26,9740061028098951421956),(27,9740205143287027277828),(28,9740205152083120300036),(30,10201727113),(31,7969750132551123648656),(32,11275534473),(36,1711436585461579821),(44,14942214005766452543494),(45,1630311),(48,1950163646374346784),(49,1144045712696524903),(50,140203907735654),(52,13134617770966043172905),(53,954846692409614360),(54,11678236816),(56,105565666148380),(57,111225344864159682825560109),(59,572025878663061589),(60,1026937271796375576),(61,1062181872851422762905601449992),(63,11342758033),(70,58034195288656483206037529),(71,10268696641),(72,15975249690491451785235),(88,84022521314141358921023511),(89,106390158099034980726857760),(91,9076770979995400216723),(94,1107991622883369104),(97,963857191877664914),(99,4686035998007800537113),(100,103367511432038388318019593),(102,4686036006804967432240),(105,869291496448467097),(108,1319049),(115,4685936913317500543014),(118,12581251468755078930464),(120,122606016749714),(128,945892580172179116144766713887),(129,14093884494341919203351),(130,1134990127547465752),(132,13134545706773861965860),(137,131956697014375),(139,117658147291287),(140,5192928283521803696370665728991378),(141,35667481111202318548049952),(142,16510140575),(147,10478164997470417035289),(148,37783433377473435775082532),(152,11585127269531094720547),(153,386269332112014665571836854288),(157,88521357631584),(158,106114550341785),(159,88521357598816),(160,106113677910112),(161,88521223315552),(163,88520954880096),(164,106113677860960),(165,106113677795424),(167,123616244075262640916799494),(169,2393579379407835223375901385850921),(172,131403183644839),(175,126033652970105136648265733),(180,1324083581899038754),(182,92919941062758),(184,11342766182),(186,11208515686),(187,11745419366),(188,9076653863863087022183),(190,38388006967750141697073197),(196,3800484190580992712742),(197,860280448701702289),(199,631414709889061917577540395077),(203,208915598630997),(205,83566776385560),(209,77380661420846271945711688),(213,122060287959187),(230,12819243169),(231,77380624486822979906961511),(232,562996688168902685),(233,9372053980518385238179),(234,131957435752551),(235,1139499775965519937),(239,12986944723789992402969),(242,115464000900497403604779055),(245,2072655),(247,9445818459157528182957),(248,97318390276254),(252,8032775075258835191486012535193666),(253,8855392024066247000113),(261,8855234388183685071007),(262,12618036868861838139465),(265,138548666662977),(270,869292046204215398),(271,135255903748198),(275,135255903486054),(285,107598567396306946577735716),(302,13208400242012188368963),(303,11812544675),(304,108203214796076295335501894),(306,193137991266184144307630505990),(314,83571205742650),(322,186932345405525),(327,9482495745932913852569),(334,13221773458),(335,13355991186),(336,14161297554),(345,11953868503918762827780),(346,11953940565911115702281),(347,111225787599528249327460393),(348,14228750533),(349,8412706208291262996684),(350,71335036063469213077577868),(353,179226167279687),(354,34155881083312061513310249),(355,1753287),(356,130855172620390),(357,12987016787981905403921),(360,498232870680941083258908821192522051469350),(362,1711436585126076507),(364,77380661420849022000414822),(371,15053020595190753755202),(372,124827715766262215855497289),(373,140204511084690),(376,572013783833829449),(377,4228177943),(378,14698168466),(379,8855464092652247294036),(381,1071965574308061286),(382,139105066270805),(383,29017319088586640263872516),(384,186922681638989),(386,14967054535),(390,128452353245149422426816524),(398,14429962387),(399,999917878961709203),(404,132504104607902),(405,135250735972496),(406,16778977490),(407,4612217500363727003677),(413,15301681255),(414,140200685887590),(415,12396716465226405969936),(416,12396716473473078755344),(417,132505178579040),(418,114912723607648),(419,132505178087520),(420,114912656490593),(428,14647120165776485146642),(435,981902380739747986),(437,14429765779),(440,572024230469492798),(443,15369707733),(448,118208842637414),(450,42373665605458113640286044282482311184),(455,9482774990553374834841),(458,563017031214751836),(460,119311441764448),(462,119311441272928),(463,119311307055200),(464,119311374647393),(466,119311239938145),(474,10404346509174138716187),(475,15238541878790879404061),(481,1148557009375559900),(482,9076879052640615546992),(488,207266331197525),(490,774687862968655944),(493,12987016787981436035104),(496,13208400238713586335823),(500,15052975561944064507934),(503,1720513604644421711),(505,121510733455456),(506,139103053766752),(507,121510732996704),(508,76473450488741795987030100),(509,1148514673345454233),(510,121510330736736),(511,139103053717600),(512,121510330343520),(513,139103053652064),(514,121509793472608),(516,12544321954009664102473),(517,9298154428528259072029),(519,12618104424505784590406),(520,128657491853384),(524,1153054011731607661),(526,12913153249393756520478),(527,12913288357932669026327),(528,12913288357382577635358),(529,122610245099616),(530,140202699612256),(531,122610244640864),(532,140202699579488),(533,122609976205408),(534,140202699120736),(536,9445881521099398373520),(537,1004422578033639521),(538,1855533629716447300),(539,1144036915530088606),(540,1157564759124344929),(546,122610379333728),(547,122610379268192),(548,141302211256416),(549,122610378874976),(550,122609573568608),(551,9445732885817342951520),(552,8191345279406278180960),(553,9445732885817342558304),(554,9445732885816805687392),(555,1148550411030372527),(556,9445723876418527690848),(561,255045572327589054522597621764),(563,12752068710),(569,24093048936),(571,125908377247917),(574,1080995317913362535),(579,14429765785),(580,131404995551334),(581,1108016363505762406),(582,1080995317913337959),(583,2023526),(584,140201021456486),(585,16577650790),(588,4353895527688115445833),(589,13134644787066249257001),(595,35667112099767348011278361),(597,107599010140682713744089156),(601,309521885785527021149855522857),(604,139099495530524),(608,13134581738870691110980),(611,1039906509295987820911399493677),(615,77380661375799828164231337),(617,9408924951217691762841),(618,9335137998565373460582),(620,13134590746069945851940),(621,208915598811243),(623,118209178165392),(625,123315045777652445849600045),(628,1711436585461522509),(631,2760987),(634,115464000900485858732531741),(639,17114325136),(640,13288890470),(645,12953575568),(647,1711436584387780667),(648,17114292374),(649,1135039063399366701),(651,132503030800542),(653,9445872506202085826686),(656,33615953909756450349072306871418365109981552033798),(658,14093884494345543311407),(660,1153061708313092311),(661,116559507521601),(662,13503584177088541573166),(663,13503584176538450182190),(664,132507192090726),(666,17114783846),(667,132507191599206),(669,140203773485158),(670,140203907399782),(671,1144046262788374702),(672,11275149415),(675,7047274537),(676,9372081031802963378322),(680,309521886228302930911781584944),(684,954852191713288276),(686,106113140916326),(690,118210453422224),(697,1711437685778686053),(704,13208332683068834390054),(716,115461492305437917721837670),(719,11342512230),(720,11342626918),(726,140204712902849),(729,139650862661673),(741,1711436585461309485),(744,487326889899282490291595814244302061297734),(747,14295760975),(748,206716105793609),(749,1148524018052939855),(753,1148555908186038422),(759,206716105695305),(760,126941380505638513257439277),(764,137455463579794),(769,1153061708313116862),(770,62870636635070971071570060),(771,106114751733918),(773,141304359002208),(774,140203907530854),(775,141304358903904),(777,141304358510688),(778,141304224686176),(780,141304224292960),(781,141303418986592),(782,12618036868861838114889),(783,16778936422),(784,529870376669163829950157144080),(785,207996898847158477818741964804),(786,14352044320389790793794),(787,140203706269883),(788,14647012050793696116740),(789,28683385836118142332270315980964047803659843584004),(790,14794766178158820032578),(791,267897727131297793740453417331652345778334388377927684),(792,15089787958356128956422),(793,1053962173800874068),(794,12987016787981905764384),(795,3383655),(796,22885089384),(797,14610172612439680614406),(798,3547417),(799,12618527766169493626902),(800,193140408490553001469529890820),(802,3318025),(803,2760969),(804,4612235516961259814941),(805,124826276857169123924820030),(806,14462598659850004201478),(807,15532527832722422546451),(808,9076798002144061104275),(809,14499546213186808733714),(810,104464947265638),(811,1022575348745992497062811754541),(812,3481929),(813,3481959),(814,309521885896220996391800479789),(815,3350807),(816,32644797613785567904186404),(817,1715889051892105224),(818,1711436586065731685),(819,63477533427126460895898573720584364094),(820,990910679573217442),(821,37783433332437439970910249),(822,17046626407),(823,140199075192976),(824,3547421),(825,3186983),(827,3252519),(829,3350823),(831,37783433354926297895436300),(832,3547437),(833,34155881083312061513179161),(834,3383611),(835,3416379),(836,229256563753045),(837,10872832079),(838,1085460429533151334),(839,31133566511757491043901476),(841,1126035162478100684),(842,3547457),(843,3187015),(845,9777152703221035737092),(846,3252549),(847,3318085),(848,3219805),(849,3252551),(850,1157564200911634496),(852,267426484283635819374929559620),(853,3481969),(854,3514697),(855,138004481228963),(856,14499618272979467206722),(857,14610298737421724516418),(858,135252682285219),(859,1711437685778554909),(860,3514711),(861,13356048551),(862,14020088508101597437981),(863,140200283152531),(864,12618536781615085559887),(865,207273310806141),(866,15053110669932885622814),(867,10872832072),(869,1697925785170124868),(870,3449173),(872,563009332754137117),(874,3383639),(876,111225344823623436009480237),(878,94568872820780),(880,92369849565224),(881,139648849559678),(887,125355198398564),(892,3514721),(893,89070912028700),(895,486445941273698340),(896,3449189),(897,3121509),(900,140202162528409),(902,3449191),(903,1860043827621584975),(905,117658617004118),(906,105563989098560),(909,89070643593240),(911,8892222412335155372105),(914,138549337931900),(915,140199343759513),(916,117108189134872),(917,116559105376340),(918,13288939622),(921,572025880072487004),(922,1053962173263904832),(926,1135024762164011111),(927,119697676230353639839383581),(929,25569443944),(930,139649185103991),(932,117108861239320),(935,3383679),(936,140200283291802),(940,4353886518289837400093),(942,107599010118166365076160548),(943,4169428086951154196553),(944,9445732885817342435424),(946,11342643302),(948,1876180),(949,229262335115349),(950,14362271847),(952,131955690848368),(953,10939973734),(954,102814537973784),(955,1585389670891225120),(956,23958831208),(957,1139541012483276900),(958,130307899834531),(960,13208400238163696148553),(961,113945427958292598468649005),(963,107598567364772951415431204),(964,564532698138107373520033136656),(965,67103315980378605708607643),(966,15973294182),(967,1108016361559580774),(968,1148550409419563110),(970,1080995318114664551),(971,1053944579265757355),(972,140203907162214),(979,77077470577609400829648998),(982,19948973304261590514810884),(985,1585335794821406799),(987,137455463997602),(996,2576128492272046993798200480104454),(999,16106987561),(1002,4353900019742065344580),(1004,140202162372752),(1012,108203214751036998446268454),(1015,9335119974268373172288),(1018,128657491853391),(1020,137453383622758),(1027,968369588739031191),(1030,855786189553614872),(1033,115464000900497403604779039),(1034,1711493214270103659),(1035,1022574139598789424553990078486),(1041,115461492647732930214314102),(1043,309521885896220992542704246813),(1045,1134996176808108156),(1046,554002134774620196),(1048,15237582624166085582921),(1053,129753647185960),(1056,15827774833589406449672),(1059,4612172441275964211226),(1061,104464746012825),(1065,7584161871),(1066,1153027619291398288),(1067,563017029469773853),(1068,4685981958111478079561),(1070,14093884491596093177915),(1071,116559507652648),(1072,116559172567192),(1073,23690395752),(1075,1531277205324840989),(1076,869287647083831398),(1077,117658348617879),(1079,135254292873368),(1081,140754603065531),(1083,107598382910851810972770345),(1085,1053962173935091798),(1088,77380144722834631154597990),(1090,118211795427431),(1095,128658230165717),(1097,855776848537370768),(1098,16107995241),(1100,7969754636150751019153),(1101,3501389872573015421419716306270022617006129156),(1102,11812544614),(1104,4612217505310724022317),(1106,572025880340996197),(1108,7969750132551526326416),(1110,9408812373322172145760),(1112,140199075274905),(1116,14294835224),(1118,13503584177088541573183),(1122,12953395302),(1123,1148550410493304934),(1124,1085473624411103334),(1125,4686036009553612054573),(1126,563014831855960156),(1127,4612217500364800630825),(1131,14294835265),(1132,132504104542310),(1133,106114214404201),(1137,12987016787980898795549),(1138,12885942351),(1139,11208040549),(1140,13909331477518141374500),(1141,3121529),(1142,208915598770235),(1143,1876077),(1144,2150158270771006118228631549427716),(1145,1153061709118554334),(1146,16980517093),(1147,3416445),(1148,96768365961361),(1149,3416405),(1150,96768365895825),(1151,3481957),(1152,24764137576),(1153,37178306339835773781852182),(1154,3514709),(1155,16175112365),(1156,12886147113),(1157,15237560108916392214578),(1158,27649818728),(1159,138546787524713),(1160,17114292390),(1161,22079783016),(1162,9408947483511224983702),(1163,9076798002144061595846),(1164,3088737),(1165,12886188073),(1166,4353900029089323647008),(1167,113945612425733335698653222),(1168,3449209),(1169,531480287071821897),(1170,209464884781157),(1171,262719091293000872826733118900247743561807),(1172,3121521),(1173,118211795796121),(1174,7047274575),(1175,4612172460518827106333),(1176,4612235510914550038560),(1177,1108003167420047512),(1178,2150158270771006118235229424582662),(1179,314473646569911886701293961296),(1180,132502762365094),(1181,122060220711059),(1182,36876037982436770821210162),(1183,17114808530),(1184,797230050293841964),(1186,1531277205324726301),(1187,186922815889476),(1188,3416421),(1189,13614183572338788548676),(1190,37783101282034713645785113),(1191,37783433377478385121165360),(1192,106114617516184),(1193,106114617516182),(1194,11342733448),(1195,1148553156252344464),(1196,104464947372182),(1198,1153061709118554302),(1199,1153061709118554305),(1200,1603338098971279396),(1201,96768365977736),(1202,135251272949910),(1203,12986944727638283100185),(1204,208915598639163),(1205,1711437685778587693),(1206,119688341966159519812812806),(1207,572025880072519784),(1208,12618253054838561235029),(1209,1153061709319864540),(1211,17114063001),(1213,1540295949585768470),(1214,132504104542344),(1215,16980598910),(1216,311994743918519630106273644550),(1217,1080992568060772464),(1219,17114341526),(1220,13208332681419566948390),(1222,15385147564608570368041),(1223,12101532526851584983057),(1224,10477953313444389404689),(1225,3137913),(1226,208915733127276),(1227,111225344855152483302244369),(1228,1603340847884836900),(1229,85768954241052),(1230,85837754803547862986891290),(1234,8449599696438547857613),(1235,103367511472574634396368969),(1236,563017031550378085),(1237,9445602264932320223377),(1238,114861087508179586827198500),(1239,9408839397670125191322),(1240,13208440776058035019846),(1241,1143983582974156845),(1242,16980418765),(1243,9445818463005819019433),(1244,14429962393),(1246,4612235513113774563401),(1247,1531279404482338889),(1248,139649252048921),(1249,12544240887016878317597),(1250,135252682260503),(1251,972895731106496665),(1252,13134568225872584286281),(1253,1531274456680013892),(1254,14056905430107817787460),(1255,139654956302400),(1256,12886278296),(1257,37783101313563760603562032),(1258,140204713099474),(1259,4612235516961729716306),(1260,15368822853),(1261,963858841145106578),(1262,563017029335531549),(1263,32644834507279763577151561),(1264,619040748813742610065285988506),(1265,1711436584387567645),(1266,77380144848958513820860587),(1267,9445872512250876231885),(1269,3088753),(1270,206715770150999),(1271,25233784919),(1272,14093884498194169839678),(1273,131403183644834),(1274,25569329255),(1275,1080989263283986477),(1276,12618104419007823659030),(1277,1878069770264944708),(1278,1153054011731837073),(1279,886400735498763035597200678959),(1281,9076793500193768792262),(1283,135252682334377),(1284,186923151450197),(1285,14020552419000424833116),(1286,8412580083309285474341),(1287,208915733127260),(1288,132506520682669),(1289,1053967671761666148),(1290,2576128491667288936085706539925510),(1291,25233858663),(1293,4612235522460361752668),(1295,1053962173263577112),(1296,999917878962077849),(1297,563017029805318226),(1298,77380661402831323680719017),(1299,14429962399),(1300,206716105711689),(1301,4612217500364196978756),(1302,135254360178835),(1303,131956697014313),(1304,334873576068878689584609934345195462574109),(1305,108203214782563847118823462),(1306,13208440776058035019814),(1307,1148550409084076192),(1309,114861087508177387602157604),(1310,186923487027285),(1311,14093884496544566927454),(1312,14093884491596093202491),(1313,1053962173263708200),(1314,111229624522298881059979333),(1315,14093884494344469569567),(1316,4612235522460093259805),(1317,1157564200911765568),(1318,1135037413527871660),(1319,105793553434647972083834910),(1320,186922681647181),(1323,16978903068),(1325,1157564200911765600),(1326,17114194089),(1327,12986944727639021322271),(1328,16979066908),(1329,124825649627337670324174870),(1330,1540282755446382614),(1331,108205022599515166275854434),(1332,115465033918153988346789950),(1334,9445872513900143747292),(1335,14094316844858177667134),(1336,1135035763589218428),(1338,17114341542),(1339,138548666662953),(1340,140204578537635),(1341,2150185509078721673959301611405318),(1344,12952371228),(1345,25233973352),(1347,55531042103365),(1348,9445881518900375281886),(1349,4612235519711247114276),(1350,1711436583582261277),(1351,13134563722822712401961),(1352,1876037),(1356,15301681193),(1357,114861087508177387602346029),(1358,13135613063734913310793),(1359,107599010100150317097525289),(1360,562996687229378589),(1361,14093884496544365551703),(1362,37783433336941040000933929),(1363,117110471934010),(1364,968391028745904274),(1365,6653284013773255429744325292130308),(1366,106115354804252),(1368,8412706208291128754380),(1369,37783433399995283477897301),(1370,1876053),(1371,14228119617),(1372,4353854990343801053254),(1373,29319919527918515348176964),(1375,3579091735399373479965),(1380,2941257),(1382,12618104422856248696902),(1384,12987016787982039982112),(1386,563009334029344860),(1388,37783433354953239219109968),(1390,12987070831177568067609),(1391,21103644591356310488466182758950109190),(1392,1711436585126092892),(1395,208915598630941),(1396,208915598680155),(1397,14462814860124271362078),(1398,11745296521),(1400,208915598762029),(1401,9445818464107209531561),(1402,14026997897),(1404,1153054011731345489),(1405,132504104542374),(1406,972865491113812104),(1407,12987079838376621506589),(1408,1153054011731583152),(1410,12819226787),(1411,1148550412104351937),(1412,702618172557680668),(1413,4612235510914549547037),(1415,186931137445973),(1426,4612172460518826811417),(1428,196271215050844),(1429,963876428901089308),(1430,37783101313559911037378585),(1431,4612235516961394171933),(1434,11342758040),(1435,208915598860396),(1437,1134996177076559996),(1439,12986944727637813633041),(1440,1026937274548166740),(1441,11342733464),(1446,1878069772278399068),(1447,1531279404348096585),(1450,116559843393620),(1451,628911625732486018982373203993),(1453,16175161573),(1454,139648849617022),(1457,4686036009553813610541),(1460,139649252048961),(1461,4612235510914549817373),(1462,139646433304617),(1463,135251071541395),(1465,105563989155904),(1467,206716105695273),(1470,92369245077544),(1474,1765436345381347362),(1477,1144049558168608931),(1479,14462814868921438257198),(1480,563017031550304348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c0c68203107d 0x1a9c3f682db0056 0x1c7c251870f094e 0x129e2c883230642) (w 0x1c4416d86b90191 0xc8438787810d4e 0x12bc2c883250646 0x21e416384a68193)) (q (w 0xe641cf88910f56 0x63c45344a78066 0xdfc1f782d70696 0x1ce436a874f0d5a) (w 0xc9419183210e5e 0x12bc0c7c5ef03d6 0xff4227437f894e 0x23dc507470f8686))) (q (q (w 0x2a2445383ef0ea6 0x228c1e683f30fea 0xcc253870f03d6 0xdfc31084930576) (w 0xb7c02b805500a6 0xcc38782e305c2 0xdfe43c8897094e 0x2a2403285290fe9)) (q (w 0x16342c888a70c42 0x154029837f0b16 0xb8c17082df00ae 0xdfe01984a70e1e) (w 0x1c7e31b872f0bdd 0x125c22d858f07c2 0x225c1bf887907c3 0xdfc5ad803286ff)))) (q (q (q (w 0x6342af84748f03 0x3643d582250fda 0xfcc229844f014e 0x1c3c1bf87810fea) (w 0xb5a019c033094e 0x128c24282a31592 0x5940b684790b1e 0x29c0508b350d16)) (q (w 0xdfe19383230642 0x16342c88385114d 0xb7c02b805500a6 0x22e21c2c2e305c2) (w 0x21e41bf87ed044a 0x1aac52282d686ff 0x169439c87370d5a 0x129e19383230642))) (q (q (w 0x1c8c49085ef10f1 0xc9c19084e50a96 0x7ac451837f112e 0x63a387c033070a) (w 0xdfc44b887907c2 0x63e4488033070a 0x1d3c1f78791114d 0x8943f685ef0e5e)) (q (w 0xc143d588790192 0x7ac448818f073e 0xcc1c2837f112e 0x202a064c70f113e) (w 0x23dc41f824312d6 0x229c1f7875311ae 0x7ac45180c90852 0xcc1c2837f112e))))) (q (q (q (q (w 0xcc25788788067 0x152a019c37f112e 0xc9c19084e50952 0x1e9a064c1eb1146) (w 0x214c493418f86b6 0x229c44f85a90b1a 0xcc2eb86130c36 0x228c19283270642)) (q (w 0x2a43e6403383d6 0x16a449b837f87ca 0x228c19283270642 0x18321f0c03303d6) (w 0x12d4251889f031e 0xf8445387d510f2 0xc8c19082a310f2 0x1be41bf843c831f))) (q (q (w 0xc9419085a50e72 0xdfe0f588a30066 0x3220c7c18f08f1 0xdfa1f0c4a91202) (w 0x63c44b8879095e 0x13944a580c8831f 0x176a064c1eb1146 0xc945b5883f0e12)) (q (w 0x2a409981eb1146 0x163c2c888a70c42 0x14c0c7856d0b1a 0xb8416f805700aa) (w 0x1e22019c03305c6 0x102456c8abb13b2 0x229a099c56d0ae2 0x20fc2c686210e12)))) (q (q (q (w 0x8842d289ef0f56 0x15402984bb044a 0xb8c17082df00ae 0x228c3d986f71242) (w 0x63e019888d03d6 0x14c19283210265 0xb8416f805700aa 0x1bd447d83dd05c6)) (q (w 0x22340f588a30f66 0x1e6444f41338066 0xfbc2ec84a3114e 0x63c3f681330b4a) (w 0x1bcc37b874f1242 0x228c019888d0f66 0x12d4253413383d6 0x229c016883e831f))) (q (q (w 0xcc446860f0c36 0xdfc0c7889e86ff 0x15402989230f12 0xb8c17082df00ae) (w 0xdfe0998033111a 0x2ec32887730d15 0x20fc11187ab073a 0xe1445386210c26)) (q (w 0x162c2c6858f0b22 0x154029813306fe 0xb8c17082df00ae 0xcc3b4413390f2) (w 0x223443187b286ff 0xe160f588a30066 0xf743d989fb0de9 0x7ac4518033111a)))))) (q (q (q (q (q (w 0xa9c20c86a8894f 0x229c43c8065095e 0xc8c190856f0b1a 0x225c0998033111a) (w 0x248c446441986fe 0x10641bf88970066 0x2a243fa441990f2 0x4ce09984290a52)) (q (w 0xc9444885910d81 0x4ca2ebc033111a 0x1064253834300ca 0x1a9c36a85d70926) (w 0x2234153832305ae 0x225c43c84af0066 0xfba099c32106fe 0x1d3c09988a70b1a))) (q (q (w 0x12bc15382d70d4e 0x7ac191832110f2 0xdfc44b8033111a 0x15bc54380c88267) (w 0x4cc44f84a907c2 0xcc446837f112e 0x1eac1ce8a208193 0x32402d82230267)) (q (w 0xac420871086ff 0x80c0b2818d090a 0xc840c7889f15f6 0x1e2425183270646) (w 0x2234064858f0932 0xb7c17080550066 0xae171805300ae 0xac3f682250265)))) (q (q (q (w 0x21e402d837f107e 0x121c3d541338192 0x1294242822502ca 0x3242c783270646) (w 0x1fb40158878831f 0x1d5c32d88e5031e 0x4cc21488a707de 0xae064858f03d6)) (q (w 0x1b54397892d0b49 0x22340158891159a 0x163c19183250066 0x2a44253402b8192) (w 0xac1c284970f12 0xb8417180c90b1e 0x14c02a805705be 0x4447c8a368057))) (q (q (w 0x29743ec831d0402 0x21fc2ce821702d6 0x1c92019c4a3093a 0xf442d24053863a) (w 0x24c392805587ba 0x5ac4c3858f048e 0xce019859d042e 0x1a8c35882c304c1)) (q (w 0x108401586eb0dd2 0x23dc1ee804880af 0x134c05e89da8193 0x1f42ce898714ba) (w 0x18441018293031a 0x20ca03ec03306f6 0x200205ec7db03a2 0xe5439885af0192))))) (q (q (q (q (w 0x8e403e80bd142e 0xd341ee8243048a 0x2922019c26f0066 0x88c401407d8b5e) (w 0xf242c440bd8f3e 0x3c0eb40c9878e 0x11e2099c735001a 0x16f4006800f053a)) (q (w 0x82a0c7c9b50b7e 0xd0c22c41d780ce 0x806215845483d7 0x115422c839d086d) (w 0x1902105c05d068a 0xac23142618056 0xb7e015873e853b 0x1aca170c02b0c75))) (q (q (w 0xac02c42e38056 0xc86015864c80b3 0xb9a191c02b0c61 0xac35842e78056) (w 0xc9e015862c864b 0x24d21a2c02b0c49 0xac4b6437f8056 0xf1e0158520870b)) (q (w 0x18ba1e4c02b14f5 0xac13243d18056 0x53e015814e84cb 0x721f0c02b15bd) (w 0xac478401d8056 0x106601584e287df 0x226a231c02b0c55 0xac0fc44998056)))) (q (q (q (w 0xe634d80388057 0x7e6159869d05c5 0x223a16cc53505b1 0x50444044a796b6) (w 0x1d12269c61b0296 0x164446184870136 0x1692271c2250f7a 0x22a2271c4e316da)) (q (w 0x2ec195452180ba 0xfd420181328657 0x8f40be880e8baf 0x1fc4233849d0a46) (w 0x5ac0ad417d8442 0x1ebc119809b0e56 0x14ac459817d0446 0x63401d895682fb))) (q (q (w 0x10a430042338b3a 0x47430345db8b36 0x21f42c885ee8c1b 0x88c3d784871156) (w 0x123c0b8860d1086 0x188612388b48c1b 0xfe2312c48f16dd 0x88c03c43f98a0e)) (q (w 0x18b60c78a6c8c57 0x1b22f4c9930bd1 0x210a317c1410296 0x90c42146318c56) (w 0x18c612186308c77 0x7f411182330f5d 0x210c31888b70a56 0xe043d742338486))))))) (q (q (q (q (q (q (w 0x27b411187f11156 0x22cc1c0ca170442 0x17343a38921115e 0x8f441485af0466) (w 0x187a119c7690c76 0x8cc5aa46319332 0x18ee23a88ae8467 0x18ea320c2211085)) (q (w 0xd1c2b5463b8952 0x19460328af28c9b 0x1946328858f1451 0xbda1c6c4290719) (w 0x292422c468b88ea 0xc5418780dd01b2 0x11ec0db82b912c6 0x26c395816b02b6))) (q (q (w 0x88411187f10f5e 0x135c2a1863b05ee 0x8f441485af0466 0x37612687d10b1e) (w 0x1cbc0c2863714cd 0x22dc33786510076 0x22bc03c851d08b6 0x1ebc2c781ef0ace)) (q (w 0x28420f7c4a303fa 0x19bc45b80790572 0x29243d78343068e 0x1fc443e84a303de) (w 0x8cc26b82210446 0x163c11e88290b5e 0x374459824d0fa2 0x7be0b8893881bb)))) (q (q (q (w 0x135c34580dd0a56 0x2d5412188430466 0x8ce11187ae81bb 0xbde07280e907dd) (w 0x16bc13788a5116d 0xc3e4598247116a 0x89c306851d0f05 0xc562548171030a)) (q (w 0xb343f4816500fd 0x11ac2aa816305fe 0x18dc4a486ab1332 0x139c39787310e6e) (w 0x116c2c7806f0952 0x13fc01d8315142e 0x22dc11187af0b3a 0xc3c42181fb0c56))) (q (q (w 0x22cc45780dd101e 0x1ad42ac42ff8fe2 0x1e445b859d0432 0x1fc442182230f5e) (w 0x285c233430f85fe 0x22d42e587471242 0x203c17f830f048e 0xbfe3f888b301ba)) (q (w 0x22dc4bf851d12b9 0x91c4218a4100e6 0x23dc35585cb116a 0x1cbc39887370e9e) (w 0x203c233858f0b4a 0xc52187c4a901ba 0x1a4401d8921142e 0x1ebc14384ff0b3a))))) (q (q (q (q (w 0x18ac1118135116e 0x94442181fb0fa2 0x22bc40788b5048e 0x22da18ac2551166) (w 0xe042c6884304de 0x172c3a389210b4a 0x374407830f062a 0xbfc3f888af0952)) (q (w 0x15bc5bb42ff9166 0x16bc4c68aa50e62 0x19042548247116a 0x22bc06e880f05fe) (w 0x25c07842ff9166 0x144451281d50ea2 0x33445b88730b3a 0x22da04bc8b308ce))) (q (q (w 0x1fc404b827902fa 0x22d442181fb0442 0x374120823f0472 0x25e17f8829115e) (w 0x14bc159869f0e39 0x58c155846e819b 0x91c46588b481e3 0x203c03c884302fb)) (q (w 0xbc20eac8af01ba 0x5f440741fb882a 0x5f62c788af01ba 0x7540be82231085) (w 0x1c7c4c4417d8b1e 0x81401d818502ca 0x88c3f887af0cde 0x116c2c780970442)))) (q (q (q (w 0x7560be88b7115e 0x11ac0ae84c70791 0x147427888290cc2 0x2430188b50b8a) (w 0x10341a983550b5a 0x252435c863f0706 0x240c38587110e1a 0x2b410b81651312)) (q (w 0x754421898704de 0xb040be88b70b3a 0x25c06e880f0efe 0x22bc24b845b0b1e) (w 0x52c22b85648013 0x1f442d78a490852 0x91c1228829116a 0x3041948a370472))) (q (q (w 0x2d8c40741d5930e 0x22bc24b858f01ba 0x25c0ea88b70c42 0x22ac45784970b1e) (w 0x24ec08c41d58012 0x177421783610796 0xe9208cc5a307f2 0xd8450183970176)) (q (w 0xbfe2d183f50772 0x103421481351239 0x288406d8604861f 0x88c3f887af040a) (w 0x18cc188831b0442 0xf3417f830f1512 0x9043e881190bbe 0x22dc4bf843104a2)))))) (q (q (q (q (q (w 0x163c04b88b502fa 0x168c02d88af092e 0x75442180091156 0x46624b89f481b7) (w 0x176c1f2823f0fa1 0x169c2d7882904f2 0x25ac2e685d5116e 0x203c06d84f10232)) (q (w 0x2445588af01ba 0x100c319400990fa 0x14c43c640db87ea 0x168405d88c68233) (w 0x1ebc03c88b702fb 0x75611082230fe2 0x22d40ea82471085 0x1fc217fc009012e))) (q (q (w 0x9a188c22511b2 0x2418887af0406 0xabc1bf4027812e 0x118c0f284710766) (w 0x1c044f88813108e 0x15f422e845f0d0a 0x2a943a087470ea6 0x16bc2c6896b131a)) (q (w 0x1f4441488b704aa 0x91411c8a370526 0x15740378207028a 0x9c3f88b4102c2) (w 0x1dfc42d83110f5e 0xbfc2788009012e 0x9e45780dd101e 0x145c06ec8fd00d9)))) (q (q (q (w 0x9c0ea8842855f 0x263b480970012 0x15a2013c42505b1 0xf3422a4097868e) (w 0x1d3c537845483ab 0x292439783cd068e 0xbfe2d485a51722 0x1b2187c4a3061d)) (q (w 0xcc422743118286 0xbcc2424315881a 0x148c31b8a630c96 0xc6e1ff85de85e7) (w 0xd4e0538ab5116d 0xdca1c0c325171d 0x121c46143a591f6 0x16942c7859102e2))) (q (q (w 0xece1a988d5095e 0x1f7c1268a9b1039 0x12bc15386cb07d6 0x29c45b835311aa) (w 0x10be39888f71292 0xf341ef86150bbd 0x135c27388df074a 0x94440e87df153a)) (q (w 0x10bc47082fd049e 0xecc39888fb1292 0x22dc1a988d5054e 0x4743464353814e) (w 0x1c03643a582e2 0xd4e1a9888a8767 0x71426085451301 0x27244c782d70216))))) (q (q (q (q (w 0x8344fc858108fe 0x1b5431b89490d5a 0xa9c39787310e72 0x1752217c2c108b6) (w 0x88c3de443189e2 0x2d5c3de445786a6 0x128c524446386a6 0x222c46c847b8cda)) (q (w 0x2072242c8df0b5e 0x118e24284630486 0x1d1c4908a171189 0x90c40e84858b96) (w 0x67426689e48983 0x56c01e805f068e 0x284371816b030a 0x80c59788b706a6))) (q (q (w 0x186c40e89b30b5e 0x20dc26088df08c6 0xff43be8518898f 0x1ad40b5828b08b2) (w 0x22dc1cc80a10dc6 0x172446a84af104e 0x13362d1888b103a 0x23144a880630ad1)) (q (w 0x80c1a984cd16b6 0x25442b244cd8c36 0xd4e1a984cd068e 0x168c2858a070ac9) (w 0x230c1a9864d099b 0x80c30d8243098e 0x118c2d784c111be 0x8e442887df106e)))) (q (q (q (w 0x91442889cf11c2 0x2e421a9c45710a2 0xd4c5b44457895e 0x139c4748b7688c7) (w 0x163c250845b02c2 0x1306297854e8943 0x1bb215cc3430571 0x11d43eb44c7864e)) (q (w 0x186c0a482928a23 0x213c11c88348a5f 0x207a2a2c5a90b6a 0xbd22a7c241048e) (w 0x7cc09e416d82da 0x1566556881e83e7 0x1c62ac823900e1 0x1efa2acc2391099))) (q (q (w 0x1f122d6c7e3047e 0x1dd43d045db9236 0x115409084368bbb 0x114a176c2ed0686) (w 0xfd44c146058746 0x63c03c460d8806 0xbf6111836905fa 0xa82310c3eb0fb5)) (q (w 0x4fc036435f86be 0xc0c16b4633828e 0x166c1c643038612 0x137a184c39906b6) (w 0x119c163803b03b6 0x1cb42cf878d0b42 0x215226fc4a3071b 0x167e0c280d30076)))))))) (q (q (q (q (q (q (q (w 0x5c410e88690309 0x222441888c0843b 0xfac344463b91c2 0x18ee31d88dc8c7f) (w 0x22ac2d480e706e1 0x22dc45a887d1166 0x85421c8165073e 0x10ca320c9b9130e)) (q (w 0x28d4445464b8772 0x1902328c8871106 0x29c1d0852f0c32 0xa344dc8291043a) (w 0x190406b818c8c83 0x1ba420f40d78522 0x13a426d832513f2 0x237c43a820d0582))) (q (q (w 0x4220fc1971186 0x1f6c05689590132 0x163c160883113f2 0x2caa04cc6d5043a) (w 0xfac04c88bf09d6 0x23dc20f8995141e 0x1cbc39886d50c76 0x8742c784df0b4a)) (q (w 0x9241ea40999372 0x23dc1f58b09132a 0x1cbc398839505e6 0x21fc24e8a170b52) (w 0x264443888b1112 0xe84309852f0c32 0x8742c780d706d2 0x26614689b90522)))) (q (q (q (w 0x22fc4618a351175 0x926303818c81af 0x1c4a147c28f030d 0xa3c0b580b50176) (w 0xec26687128523 0x26414880df0136 0xa3c0b7813d02d6 0x1bec42b872a8523)) (q (w 0x28c05385450e4a 0x5ac140809b048e 0x2432148c291051e 0x33c12443d5902e) (w 0x163c1ea42498172 0x2d721eac2c10946 0x5941ea80ad130e 0xa4410e828f02d6))) (q (q (w 0x9244c3888a883f 0x1c4a20fc291083e 0xe3e4c3838f016a 0x136e05d88990999) (w 0xa4420f838f1185 0x4f426d802902d6 0x87404c828f02de 0x19bc13789aa8053)) (q (w 0x7cc06940998052 0x7ce1258b3a81a7 0x212a125c09906a5 0xa42cf86070512) (w 0x60c1d08afc851f 0xa44d582931126 0xa46124828f01a6 0xa44285828911f9))))) (q (q (q (q (w 0x2152148c37b014e 0x34c014803b0306 0x624468438f851e 0x19421d0c8871166) (w 0x12542cb818908e6 0x243220fc3a10012 0x235424e84739062 0x1da41d0841f1106)) (q (w 0x165c0b282930406 0x16942ba891e8743 0x12562918371083f 0xe7c1d082890319) (w 0xa404c821d0522 0x9241c780df051e 0xf7c333429181a6 0x25f21d0c74f11f6))) (q (q (w 0xe843ed44db871e 0x169424a872f0e62 0x7cc02d84a30b1e 0x26e412a800900aa) (w 0xa444285a3073a 0x37c147816b02ca 0x136c0698249071e 0x874251824b0b1e)) (q (w 0x34e04e87128053 0x1cbc31b876901ad 0x128c01480d30b4a 0xa3c0b581650132) (w 0x8742c784db0522 0xa4148887e8053 0x34e24e84948133 0x2644dc888704aa)))) (q (q (q (w 0x8742c7824b0052 0xa626d828f02ca 0x1f4c3ef80770fb9 0x2662c780d280ef) (w 0x672069c34708b1 0x2e410a827716b6 0x97c0e4851703fa 0x1b1a06bc16b02b6)) (q (w 0x221c44180d70136 0x35e24e84a3092e 0x21f20f9c9550d8d 0xa441e802d014e) (w 0x7cc01d866e843b 0x7ce04d821d1116 0x1b210ec39d1159 0x23c42242498076))) (q (q (w 0x1c4a125c8c30052 0x92e12588b10136 0x9de50b89eb0db1 0x2dca044c3470111) (w 0x168c05d89650052 0x26e4125428f8496 0xec0a380de8523 0x48402d8a20871f)) (q (w 0x5bc0b8838f00da 0x92c05d839d090e 0x1aec243438f8522 0x2dc15043a18496) (w 0x2ec4b283a1138e 0x17e205bc24b0b46 0x2ec4b2858706c6 0xc3a150c24b0b46)))))) (q (q (q (q (q (w 0x16841a983a18b1e 0x2ec2d182a1072e 0x92c05b839b156e 0x7cc1c783df051e) (w 0xa3c05186fa851f 0x2dc1cd89650e56 0x26c12580bb0b46 0x16c0b8821a816f)) (q (w 0x92c05d85a3016e 0x8a42bc822e816f 0x15f42ba822c8453 0x3a4071837e8497) (w 0x3a628e822681c7 0x2da2147c32515d5 0x122a047c08f12ee 0x295c3ee42a1858e))) (q (q (w 0x10941fa8454892b 0x137e28e894e89b7 0x1ada274c517030d 0x16222a2c12f0cc6) (w 0x18bc14945798d5e 0x10ca2fcc61b0b3f 0x9bc4af86030b86 0x167e309859e8c33)) (q (w 0x1b7231dc1350c69 0x19bc01d809b12aa 0x2f4401802d103a 0x2f411087e0817b) (w 0x88c3cf40bd9006 0x200c05e880f014e 0x29c49987b6817b 0x1eda320c35b0b0a)))) (q (q (q (w 0x19c4f046518d6a 0x5a2331c0c3022e 0x199e23f8483038a 0x26c423582cd0a95) (w 0x5c2336c45b0a46 0x167a344c1651466 0x149450a468b8c0e 0xd1c1cc88191022)) (q (w 0xf3418584550ec2 0x26542e789e3097e 0x91c145828d1036 0x23dc03788050ece) (w 0x17b420685eb0e62 0x16342da872f0e9e 0x8943f0430b84aa 0x169425d8808897f))) (q (q (w 0x99c400830b0b1a 0x1f04285826f103a 0x1a4605e880f0152 0x2f42d284a31189) (w 0x1a443f0869b9012 0x2074400858d0616 0x1f0413782670a16 0xc2e05e880f0152)) (q (w 0xc2c233858f0d35 0x1a6e52e85f88d23 0xf234fc9510bf1 0x258c2d1886b00ba) (w 0x28436e86b512b2 0x2f440780290616 0x1674174881c807b 0x1b7435a816b1012))))) (q (q (q (q (w 0x250451388110142 0x1a44397803d0c0e 0x203c05e828108ce 0x8943cf403d8616) (w 0xf43f0880f014e 0x2e442518808807b 0x16bc01e8a8107d6 0x91c40d82391002)) (q (w 0x1a6a174c58f017a 0x47c30140338066 0x12fa185c0650652 0xf2174c2e908ce) (w 0x2f4123881b1446 0x14bc4bb8328897f 0x20441a684be8d23 0x16bc174879f1372))) (q (q (w 0x2a0411c83eb1002 0x2f4123881b007a 0x12fe088806c85d3 0x20240c684bb0fc1) (w 0x1f82040c5690102 0x20440c88db096e 0x1d043a785eb0a3a 0x206c54683eb1722)) (q (w 0xa241468a81048e 0x2074400858d0b6a 0x95413782670a16 0xf601e80bd05d2) (w 0x1142040c26f0d21 0x259a05ec4590bee 0x13b42a542e987ca 0x17de0f6899688a3)))) (q (q (q (w 0xa860ba848f0541 0xc42348c7790c61 0xbdc07c413b8276 0x58c0ae84f3035a) (w 0x19c447f81091392 0xa9c1b986d30d9e 0x1c5c209832481f3 0x7143e4852d1302)) (q (w 0x116c01087e908fe 0x11bc0d680fa8623 0x12bc2c78311059a 0x1a6e27984e108b6) (w 0xa1c08685e71301 0x1fa423781c50352 0x1a6c14b829504ba 0x9dc09a8443087e))) (q (q (w 0x252439d86710d2a 0x1cbc31b80210e62 0x1be459f84e108b6 0x163c25785a50e72) (w 0x97412887c684bb 0x208234dc4f110e2 0x904143835304b6 0x1a6c1e6843b0786)) (q (w 0xb5c0b081a90fce 0xa54436887108de 0x1a5413b845b052e 0x1ab439889490e76) (w 0x163c25785a50e72 0x19e234dc4f109ae 0x19163338aab0c8a 0x88c351c2411019))))))) (q (q (q (q (q (q (w 0x1ff414882128d4f 0x9761e9825c8523 0x16e410880eb0461 0x1a1419280050d4e) (w 0x13cc27081a50042 0x191416082910d36 0x1ab40b1815d0446 0x95439786370e72)) (q (w 0x6a439d8695050e 0x11bc0b0846b09e2 0x1694398894908b6 0xb42075c58f095e) (w 0x8c612d825702d2 0x1a9a0e1c1c302d1 0x3ac33a87170462 0x95432282c10522))) (q (q (w 0x1a5413b82870446 0x18dc39c86ad0e76 0x5740b181610e5e 0x1384278846f0352) (w 0x1694398894908d6 0x3ae22d84af0b1e 0x16b20d4c1c713fd 0xfba0e3c5dd016e)) (q (w 0x8c61b68351069e 0x95e05b84b90ff9 0x95c12dc7290f5d 0xb0416e843b0462) (w 0x23ec3218aab006a 0x8439c86ad0e62 0x163c2d2872f0c6e 0xd609b8139026a)))) (q (q (q (w 0x1fc2118c0b704b5 0x8c43ce87bf014a 0x8c61e7836c814b 0x8c405282c1081d) (w 0xd4192800506ae 0x1a6c0758135026e 0x57427884e109e6 0x11bc235816102c6)) (q (w 0x1cc44a488fb0daa 0x169439786370042 0xd622d84af0b1e 0x1641c1810b134d) (w 0x199c3d6867906aa 0xb0423f81c50042 0x18dc36a80a58b1e 0x3ae2c785a50e5e))) (q (q (w 0x14b41f880b314d1 0xb9c38b86e7029e 0x2e12059c325064e 0x2cfc0524231838a) (w 0xaac11886a107e2 0x2cc270899902ba 0x11fc2078581038a 0xa5415382a50582)) (q (w 0x116c31b8021006a 0x1b543a787390df2 0x1cc44a482770e5e 0x2a3c2c784af0b4a) (w 0x25243a782770166 0x8439c86f90e62 0xd415282a7052a 0x11fc0e286d5081e))))) (q (q (q (q (w 0x18dc2c0845b0582 0x163c25785a50e5e 0x57433b86668167 0x126c27889990056) (w 0x1b54160840f0166 0x18dc39888f71292 0x12bc2c785a50e5e 0xae01a829508b6)) (q (w 0x25ac16a88150701 0x2ce0cf846509e2 0x199a118c3230d89 0x96e0868441059a) (w 0xce4168c3a90881 0xe1429642d5967e 0x55c3f443278e32 0xeb41d582cd1216))) (q (q (w 0x104c12d843f0882 0x1be4397863708b6 0x163c25785a50e72 0x1fa40ab866684b7) (w 0x11041d582cd1216 0x26042f385e5087e 0x84193867704b6 0xb9422d872f0c6e)) (q (w 0x169439c86f905aa 0x1e6a12dc58f095e 0x88c12b87bb04a2 0xa94059802b04af) (w 0x1cc447b8035052a 0x9dc2c784af0b4a 0xeb421e43278442 0x55c0b443398762)))) (q (q (q (w 0xebc1d5843c82af 0x4ac0a786c4869f 0x16c41f88443087a 0x1a8419c83250b56) (w 0x194c0018168829f 0x12040ab890b069e 0x11fc166814f0442 0xa9c152802b064e)) (q (w 0x18dc0108035052a 0x1ce437c845b0e5e 0xe2c784af0b4a 0x1cc447b8af104ad) (w 0x110a0a7c58f0b4a 0x4e4170415785a2 0x53c17381570256 0x1be400186770cf6))) (q (q (w 0xa9414a80210e72 0x11fc11082cd0056 0x1cbc31b845b064e 0x163c25785a5006a) (w 0x26b40ae81688007 0xc33a825709e2 0x252419384810442 0x1cbc31b873111ee)) (q (w 0x116c257858f0b4a 0x23b40e340038056 0x4dc39888f709e2 0x1cbc31b81a9050e) (w 0xac00181e108b6 0x12bc2d2873b0d2a 0x88401582570b1e 0x1104166847e8007)))))) (q (q (q (q (q (w 0xdfc1f0810d117a 0x70c0aa81af0086 0x97419286750e2e 0x1a0413b899909c2) (w 0x1ce437c87311292 0xd415282950042 0x1a5414381a90442 0x18dc00181350e76)) (q (w 0x163c22d85a50e5e 0x1a8c148402b895e 0x88c027825901d6 0x131423f404f84aa) (w 0xb540d982cf05ce 0x13c170804300f6 0x5a433b867b05be 0x1a04015846902ba))) (q (q (w 0x1ce437c873111ee 0xaac15282950042 0xa1c0d48221006a 0xc09a873b0d2a) (w 0x116c2d2872f0c6e 0x8c2015c4af0b1e 0x110403d810d0bce 0x120416682cf04b6)) (q (w 0x6a401587e90b02 0x1ce437c8277050e 0x116c39786370042 0x1cec34a8221006a) (w 0x4d42c784af0b4a 0x69c07a402b8006 0x1ee141802a809f 0x3ae05b892b0fe5)))) (q (q (q (w 0x54453480790e92 0x19d438b86670a5a 0x3843d6412b864a 0x13844cc815d009e) (w 0x16c23287e90256 0x1d3c31b86d508b6 0xaac4a486710e5e 0x1ec11181350442)) (q (w 0xac0f0873b0006 0x1cc401a8295054a 0x9dc2c784af0b4a 0x2dc07587f0809f) (w 0x131411780eb84ea 0x105c08383810986 0x13c16082cd0882 0x1a1413b805b0166))) (q (q (w 0x1be439888f70e5e 0xa9415382950e72 0x78409a8221006a 0x1694001807b0056) (w 0x2662027c58f095e 0x19d40b4815d133a 0x8a407540b3864a 0x2cc27089990342)) (q (w 0x110c22083e5020e 0x11fc24082c1059a 0x1a1422d805b009e 0x2524338872f0c6e) (w 0xa5439c86f90e62 0x88401a82a5054e 0x1ec01581e1026a 0x12bc2d2873b0006))))) (q (q (q (q (w 0xf4c52f404f8b1e 0x169439c86f9009e 0xc09a858f095e 0x13840ae8998809f) (w 0xf4c166837f0cce 0x1cc44a4843f0882 0xa9414a87390df2 0x18dc01082e10cee)) (q (w 0x12bc2c785a50e5e 0x149c210407b88b6 0x5740b485810902 0x1bc41bf84e11332) (w 0x8417086770646 0x2ce22d84af0b1e 0xb940ab82cd0621 0x7a4027807b0166))) (q (q (w 0x4d4110802b03c2 0xd414a82a50006 0x1ce431b89490df2 0x9dc2d2872f0e62) (w 0x3c2001c58f095e 0x2d0c3a4402b895e 0x1e7449587f0806b 0xe6448b404f8fe6)) (q (w 0x16fc099897e80f7 0x1872059c31b0b7a 0xa644bd80590216 0x8433380a50cf2) (w 0xb042c7847f038a 0x12bc22d815d02c2 0x244c4c740598b02 0xb042c784af00b2)))) (q (q (q (w 0xd043238aaa80b3 0x263c50b84f30446 0x1ab4397846b05ae 0x1c2c38886371292) (w 0xb04001845b095e 0x19641118644814b 0x57405280590db6 0x116c2c784af02c2)) (q (w 0x1de423740598582 0x116c2c784af00b2 0x1643bc802a80b3 0xae22d858f095e) (w 0x116c15382ad07a1 0x29627f821680b3 0xf2075c4ff0c01 0x284401e40f183fe))) (q (q (w 0x4ae216868a820f 0x1b5431b85d10419 0x25aa09bc5970582 0x208a09cc58d124a) (w 0x53e3c6848f02e2 0x17c20a8c58f083d 0x13ac2a6415588c2 0x12dc02489290353)) (q (w 0xadc49485d4835f 0x88c3d841b389d6 0x716483803c8387 0xca20e3c2230f69) (w 0x134c2b58455084e 0x1d4c2f941e18c36 0x105458541e98d0e 0xb5a0ffc5a9025e))))))))) (q (q (q (q (q (q (q (q (w 0x1f5a117c2db056a 0x1692118c3eb048a 0x101c1e142578bd2 0x15540df854a84b3) (w 0x96e282803c837f 0x1394497425d8ad6 0x93c01e4275866e 0x1cb41ad82c6849f)) (q (w 0x128c3d442778c3e 0x3a607485ea8507 0x1ac140803513a1 0x13e42838132806b) (w 0x1ef419e871a80d7 0x162c516858f0b1a 0x8843d185910f62 0xa462c784670f3a))) (q (q (w 0x8843ce817100fd 0x9bc3d184ff0b1e 0xa46148858d0f7a 0x18c214ac76513a1) (w 0xd43d142998782 0x12a43bc87868557 0xd412387a2856b 0x25fc3208588856f)) (q (w 0x25438d42cd856e 0x91c4e882cd10c2 0xadc4bf858904a2 0x25615b87bd0b3a) (w 0xf215bc3bb0b11 0x1fbc18d42438486 0x120a166c84f0b76 0x2214bc2970536)))) (q (q (q (w 0x127412b42cf8c16 0x28f2168c58d0a46 0x16342d2873111f6 0xb7e05b87e485ab) (w 0xe0a11ec23d0079 0x3941aa80910dbe 0x88c42640918422 0x28c3dc824505c3)) (q (w 0x29c17087b885cb 0xb94393825285c3 0xb9e42682230f72 0x136c30683670af1) (w 0x1ad40688087017a 0xbac1fd816b12ca 0x2974319866f0b3a 0x296c05b837b0136))) (q (q (w 0x1ee446f82e705fa 0xb844598223156e 0x77403040bd909a 0x28241fd86b50da6) (w 0x26c2ce80b70022 0xf7c55b87b911be 0x4d417088b30446 0x213417287db017a)) (q (w 0x297409584ce8023 0x91c008406184de 0x23142518886817b 0xfac0e885711722) (w 0x1f6c05e88dd0b5e 0x22cc419801105ca 0x1863098060817b 0x1dc2095c1db0919))))) (q (q (q (q (w 0x4401480bd1686 0x4411185588023 0x9e42ce83c4817b 0x2f43dc80110d7e) (w 0xb405388b283a3 0x8e442681d111be 0x4605e87b90022 0x28aa05ec5a91435)) (q (w 0x119a0e8c4af054e 0x8943fd42e184f2 0x88442642e58022 0x443fd824705cf) (w 0x4411087fa8623 0xdbc2bd8876864f 0x237a19cc8fb1292 0x2ddc45f858d0e12))) (q (q (w 0xcf651788d113de 0xcf405186210509 0x20ca142c0110ff6 0x28c11c87db151a) (w 0xa143668747067b 0xa1646e8327109a 0x23743dc88f70679 0xb9c3dc82850e62)) (q (w 0xb9418880110ff6 0x93401e42859166 0x7f60fe803c849b 0xf2173c5090079) (w 0x67c129432789f6 0x6760cf819c84a7 0x8220ccc19f0331 0x67c0254209833e)))) (q (q (q (w 0xcf60cf85148097 0x1321a0c19f0a31 0x6dc01e404d833e 0xd3e0cf8796836f) (w 0xf21aac19f13e5 0x67c0ac435788ee 0xd9e0cf8a0c82b3 0x29321c0c19f1415)) (q (w 0x7c401e4383833e 0x75e0cf81d683e3 0x198a01ec1ef0079 0xc641bc419f833e) (w 0x71c42441ef862e 0xa9c09b8434838f 0x1d2209bc34d08b6 0x88c38d4317814e))) (q (q (w 0x15221c2c00d06f3 0xac402c43ab8142 0x236111808c80b3 0x207a076c0ed1411) (w 0xa12158c23d0486 0xeb624b84a9007a 0x1fea1c2c00f0709 0x47c4c343af8022)) (q (w 0x47e13786190c06 0x1f2a005c00b02f1 0x5e644483e5048a 0xe121d8c2230f51) (w 0x9662f0851b04b2 0x27021e2c2030d3d 0x31448443cf86a6 0x1994381823a87a3)))))) (q (q (q (q (q (w 0x80c019423b89ca 0x8943df403384de 0x1f7404080330f36 0x1d0c2e54033848e) (w 0x8e43e182430103 0x127412387dd0b1e 0x1442019c0330fb6 0xf8626b83d389e2)) (q (w 0x1c42d7899b1721 0xcc1ee82810b1e 0xce12387dd0fbe 0x91c3ee83e10485) (w 0x24844cd85a487c3 0xcc2c789950e8e 0xce1f082470fba 0x25dc03681f111f9))) (q (q (w 0x1e6c11087bf14ba 0xda455b87df0446 0x135c1e980330f8a 0x87455b87de87a7) (w 0x88c3cd836900b6 0xa3a1f0c0330f8a 0x65c08583e70b56 0x8344fc85d50b9a)) (q (w 0x1cbc39886d511ee 0x1f2c58484a30b4a 0x2adc1e9858f0f8e 0x1f4c01987c506d2) (w 0x35c2d2410b87c2 0x1d1c11089210f7e 0x88c3cd858f0baa 0xf741e980330f8a)))) (q (q (q (w 0x2554175410b8216 0x42c3ee82fd0136 0x2adc3ef866f0076 0x1efc111879b06d2) (w 0xce01987c50442 0xfec0ad853b069d 0x5c45b786fb044e 0x1f7c29a82210f7e)) (q (w 0x12541118ab70f36 0x1724019836914c2 0x13c4570410b8482 0x65e47b8949153e) (w 0x42c4dc80770a5d 0x15741038145146e 0x26c2a440778066 0x89e24780bb0ee6))) (q (q (w 0xa84298819d02b5 0xcc247854902ea 0x89c121809b0216 0x28dc03b826700be) (w 0x42c2ae8207028a 0x8943e2879b0066 0x227203bc7db0442 0x1efc3ed82030066)) (q (w 0x9542fc414580ee 0x16a428e85370bd6 0x5f43ef42278b1a 0x1f6c03b87bf005a) (w 0x1f14111879b0066 0x8e43e14077828a 0x1dc47b85cb028b 0x2a020bec10b0fba))))) (q (q (q (q (w 0x169439888f70b96 0x1f7401487bf096e 0x1dc01687c50b1a 0xcc0a742678216) (w 0x42c2c687dd0b5e 0x894133879a851f 0x1f2a133c28f0f7e 0x99c3aa89210bb2)) (q (w 0x27ba133c0770b1a 0x5f43e984b70e62 0x18412187090f7e 0x1f5a0bec0770a86) (w 0xe3c3b485911352 0x5f43e282210f7e 0x1f742d7807706d2 0x5f613387df0216))) (q (q (w 0x8943e280610f7d 0x150c0be879b0446 0x18613387df00ee 0x1f741ee85af1721) (w 0x1efc25b80610216 0x1f4a0bec0770052 0x16342c887df0e12 0x27b43eb417d82fa)) (q (w 0x1d1c05b89210ed2 0x1f14110850f0f7e 0x42c3ee836902fa 0x1efa03bc06100ee) (w 0x1e6c0468225118a 0x1f74019806100ee 0x1de0a280618216 0x8843ef82e10f7d)))) (q (q (q (w 0x1f0c03b87c5005a 0x1d22019c03300c2 0x1492030c0a70446 0x29c3cd40778b1a) (w 0xcc3e88223011b 0x58c0ae86228217 0xfc20a2c46d08d6 0x7e434e86e515e2)) (q (w 0x1f120bec3070566 0x99e540810b8216 0xa3e050825f0df5 0x23b217ecb010681) (w 0x163c27884970e86 0xcc14787d0871f 0x1f6a147c10b0406 0x1c4133828f090a))) (q (q (w 0x42c1408a610fba 0x42e25888ce80e3 0xcc3e882250119 0x6aa019c0710f7e) (w 0xf3c3de40718732 0x6ae0518032811b 0x90a133c2250f79 0x1cc446a84b1131a)) (q (w 0xd4c3ff88e109c6 0xa3e1a987ff0b66 0xa3c1e7c463139d 0x2360d5808c851f) (w 0x174c26b8475051d 0x1cc447b88b707d6 0x2341a987ff09c6 0x16bc05383cf11c2))))))) (q (q (q (q (q (q (w 0xf3c4708239106e 0x2361a987ff04ce 0x236046846310a1 0xca0d9c3370365) (w 0x216446042678802 0x116c396428f9112 0x9e013808c86a7 0x33c1e7c7730dc1)) (q (w 0xf4e14089d10136 0xb1c01684910119 0x1b8405d87f102ea 0xf8604d80df014e) (w 0x122c24881db0765 0x85c3f982c70b22 0x1b843b981750176 0xf4c1f0809b091e))) (q (q (w 0xece14089d1011e 0xa044e880cf0435 0x2340168b7c819f 0xa044e880cf0b3a) (w 0x86e05683d4819f 0x29c3f8818910bd 0x274406787eb02ca 0x33e3f983b30502)) (q (w 0x23410e83df061d 0x13c051802d0066 0x33c02d837b1442 0xa044e882230fd6) (w 0x1692067c3b30b1e 0x125c2c7821d885e 0x1b40b980a4861f 0xc3c3f540a58b3a)))) (q (q (q (w 0x29c3f8802d0ec6 0x217c1d9828113a2 0xf4e14089d1014e 0x271c206834b157d) (w 0xe2c2c443e19442 0x18243bd856a8717 0x285c3fe8497075e 0x1d1c39889690b4a)) (q (w 0xd2c1b786cd11f6 0xf7c1f0838b0722 0x1f8c3198083010a 0x9e42f180df122a) (w 0xf4c3f989b90176 0x2342ce80a500be 0x1fc401986e1005a 0x26c06780a70146))) (q (q (w 0x274404783b30b1e 0xb4c1b940858502 0x1cc42b884430b4a 0xf7c31f8a230dea) (w 0x15a42fa861e811f 0x110c0ee83af0662 0x1a5437c82870c76 0x1ff4546874d0e96)) (q (w 0x23431387e313aa 0x16c12a802d0912 0x1fc409a83df0fd6 0x121c4dc83870712) (w 0x27441cd839d0b46 0x29616380850502 0x150425a853d075d 0x3441e740cf8fd6))))) (q (q (q (q (w 0x26fc42f40d18136 0x33c2d2873111f6 0xda42c880a50fd6 0x2df4016808d0fe6) (w 0x1cc206fc28113a2 0xe842d283970ed6 0x2ec2d180d10b1e 0x33c3f5839d07be)) (q (w 0xdec027802d011a 0xa044e880df0446 0x27440d580a5010a 0xf7c019404f8502) (w 0x14ba042c0a31412 0x15045c840a58652 0x33e16380ce81a3 0x1fda06fc2610a89))) (q (q (w 0xa8c3f582a708f2 0x12d44a742619542 0x77410383af09d6 0x76428e85650b3e) (w 0x184c1378a750c06 0x9843f142878852 0x91411c87fd0066 0x98602787e5048e)) (q (w 0xcc122804f0fc9 0x15d40fc846a85a7 0x28ec2e683ed02c6 0x2bc44a484f10862) (w 0x87a0fcc8f715ce 0x234551851d091e 0x2e443a78541019e 0xb1c4b485910e82)))) (q (q (q (w 0xe7c1cd83e50fe6 0x19458340cf8b5e 0x115c1c7858d011a 0x163c068421f8b5e) (w 0x87c1bb87f681a3 0x1be43f58635075e 0x25a4498874b081a 0x1e742d783e5025e)) (q (w 0x1ff411c87e3019e 0x13c3f28243048e 0x33e13087f105a6 0x13c42f788eb11d9) (w 0x16443f583770fee 0x1f8c06783990fe6 0x90c12387fd0472 0x9843f8804f0fca))) (q (q (w 0x87e1608816819f 0x29d44c381650435 0x16c52483090fe6 0x9843f8858f0a82) (w 0x91c3fe85af05a6 0x13c3f282390fc6 0x14a4253421b8fd6 0x9843f8853d058e)) (q (w 0x19402787e50c22 0x103456e859e8613 0x261c0bb8b070616 0x1d2c37c826f14ea) (w 0xc243fb84f111da 0x90c169821b00ca 0x8e43f182470ffa 0x86e02787e50c22)))))) (q (q (q (q (q (w 0x1fc410d80a70f39 0x16641d5421b84c2 0x1d043a78309891e 0x9843f889e308f6) (w 0x91c3fe85af05a6 0x13c3f282390fc6 0xc2e10d808d0b1a 0x23b2184c3090119)) (q (w 0xc243a988f711de 0x9843f884af0fee 0x1f8c12387fd0b5e 0x86c046858d0472) (w 0xc2602787e50fd6 0x23b44b584d71075 0xc242d2873111ee 0x1f8c12387fd0486))) (q (q (w 0x163402787e50472 0x17e2184c21b011a 0x27c42bc825502e6 0x103421183290b8e) (w 0x19a403d80c10b12 0x91c1ad85a30726 0x8ba1a5c08d0472 0x1fcc16082f1062a)) (q (w 0x2bc41a286990696 0x1ce43a788f70d5a 0xf641f6872f0e62 0x4e406885a5079a) (w 0x186c184854100b6 0x1fc43f387eb0616 0x16bc12182d304c2 0x8e43f182470ffa)))) (q (q (q (w 0x1634067804f0fca 0x1e72067c21b011a 0x13ac1438709165a 0x16342c8808d0fe6) (w 0x24843f584b50b4a 0x33c1d785cb0e8e 0x8e43fe87e30b5e 0x13c3f282470486)) (q (w 0x2a401940cf85a6 0x86e2ed87e481a3 0x8be1fa840310f5 0x13e430a84470ac1) (w 0x2112130c4f90786 0x3e442442878386 0xb4e41c876f0a9e 0xaa130c53304c1))) (q (q (w 0x9844794309854e 0x98630a85330b76 0x1cd2185c3b11079 0x11d218ac3f50806) (w 0x24fa1a2ca130ef6 0xd2e2dd800906ba 0x18541308507070a 0xdbc12c800886df)) (q (w 0x115212cc2610c2a 0x9641cf814701b6 0x36e27f82610c2a 0x128c2ce81370689) (w 0x136c1e68403045e 0xe740a381a308aa 0x150c06d8223012a 0x16ec30a82d904c2))))) (q (q (q (q (w 0x1e2c4d740db89fe 0x1fbc1d1836100b6 0xc5402e854312e6 0x16ec30a82d904c2) (w 0xb3209bc27906d2 0x4ec09b88430696 0x36c18a8455028e 0x17242a184ff00be)) (q (w 0x180206dc61504c2 0x16ec30a80db0b3a 0x3ae2ce80ea81b7 0x3aa09bc3091425) (w 0x16ec30a80db068e 0x36c22283c281b7 0xfe409b853c828f 0xe1414f839f0822))) (q (q (w 0x1fbc007800d10f6 0x29b40a3850705ce 0x36c2148425088a 0x9842dd86150a86) (w 0x3c00682ea81b7 0xfd43b080ea801f 0x16ec30a800f084a 0x141c007c0db04c2)) (q (w 0x3ae11187e481b7 0x36c00784030785 0x644071400f848e 0x212206dc22b045a) (w 0x3e453040e38c56 0x93c2ef83cd0a9e 0x20e407185bd097a 0x3c046862b0ede)))) (q (q (q (w 0x185427c82ef0166 0xbbc059862b107a 0x3c046861509f2 0xbbc27c80b30012) (w 0xd0c0e741378c2a 0x185409b81330a0e 0x23d4007808d048e 0xbec24982c6826f)) (q (w 0x82412081990f1e 0x158c4fe81c9036e 0x185409b853109aa 0x7342334147848e) (w 0x64417684668323 0x64600781370c2a 0x19c08885a10411 0x93c09b8083029a))) (q (q (w 0x6420ccc247018a 0x15ac0cc85170402 0x91c1a180c513a2 0xaf20c8c61504a2) (w 0x12e1a182050096 0x666319820b0411 0x12c0cc85370ac1 0x9441278343026e)) (q (w 0x175c30a8191012a 0x91c47a81470266 0xd0c2b5800f011a 0x91c30a81470266) (w 0x15aa025c00f011a 0x1ac02580b30686 0x1854007808d048e 0x1cb4104824e8267)))))))) (q (q (q (q (q (w 0xc1421b806700ba 0x4dc22c84550732 0x12c1ff80b30686 0x234123806b0c2a) (w 0x12fa0a3c133001e 0x4dc10b821902ee 0xffc30a80b313ce 0x234123806b0096)) (q (w 0x51c04181cd001e 0x35410a404b8266 0xb24153815280d7 0x21141a682c7107a) (w 0x38c03c80090167 0x103421180a70b1a 0x72c067806b089e 0x18b4062863303ea))) (q (q (w 0x155c0e6800f011a 0x18541fa85df0abe 0x862035c04b0b7e 0x44408a83cb0b0a) (w 0x944035814d021e 0x73402583f50b7e 0x894067406b8106 0x115421385170107)) (q (w 0x16fc03585df0abe 0x35630a804b07ea 0x123c36a89710431 0x11c4330827f0dfa) (w 0x2cc15381650396 0x2a640b08845107a 0xe7c07180790012 0x145c06780d5012a)))) (q (q (q (w 0x115420684270846 0x135c2ab855f08b2 0x1ac12782410bbe 0x12c1fa862d0b7e) (w 0x3c046858d0c2a 0x1b54106861e80d7 0x20f442286310dfa 0x11541ce840d0782)) (q (w 0xd445a740b388b2 0x64c0ca804707de 0xbc0bf81b1036a 0x1a04356890505ba) (w 0xa9c23887070e0a 0x1dbc41c8331107a 0x168c195402f8962 0x1c14482894681ab))) (q (q (w 0x20f4088c2a708e2 0x2cc00380d5108a 0xcc2c683a7005e 0x153c2ef84d704a2) (w 0x12c4127862d06ce 0x12c1fa85bf019e 0x1e007808d0c2a 0xf2c229810f01dd)) (q (w 0x108c1b0839d063e 0x2ce22d89de805f 0x12bc059816d030d 0xbc422809b107a) (w 0x38c03c8009000e 0x1ac007808d0c5a 0x177c26b82510482 0x12c2df861507ea))))) (q (q (q (q (w 0x1e04a80a7012a 0x56c0c28aed0339 0xbe41b382f502d6 0x16fc41e84af0d22) (w 0x234062835d0b1a 0x88c424402f8446 0x3c31680a1005e 0x135c120824f00d6)) (q (w 0x12c1fa85bf0bbe 0x2742017c0070c2a 0x26fc41e406b818a 0x277c41e407991f6) (w 0x2b3415f83530167 0x1ac2c680790dae 0x38c004862b108a 0x177c26b8007005e))) (q (q (w 0x18541fa862d011a 0x1e6007804b0b7e 0x1e406ac4af1079 0x23401780e30c56) (w 0x12c30a83f50c5a 0xd941e54079801e 0x2ca077c9db022e 0x135c2d0849708b6)) (q (w 0x18ac42280e30bbe 0x18b4007808d0012 0xbc30a860501de 0x1c0628079081a) (w 0x1ac02585bf07ea 0x168c0644007800e 0x1c21183610796 0x1e02583f50b7e)))) (q (q (q (w 0x84410780190c51 0x91c003400f8afa 0xbe109884e800f 0x2aa2025c3fd1349) (w 0x1e605d8773013a 0xb1c280809d0d8d 0x187a03cc4a500f2 0x1bba059c35d0b7e)) (q (w 0x1e43d440c9816a 0x22203cc4bb044a 0xa2432640898296 0x138432b40ef8a16) (w 0x4561268032821f 0x5c2099c2a71279 0x1fdc266807f0676 0xd3403fc2251176))) (q (q (w 0xcc1f589dd1722 0x22bc2d4858d048a 0x5406f413781c6 0x3dc07d81e5003a) (w 0x2774097857f011e 0x19c434282251542 0x4043a386cd0e9a 0x1be42c687410e9e)) (q (w 0x16a41ee85cf0e96 0x7611287f6802b 0x22ea047c3371105 0x16342c8808d0e12) (w 0x234425b8b9101bf 0x80c8d30c22 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58033051464416525168123929),(1,3800484196077745479725),(2,14499438098204019703812),(3,16980516960),(4,17181605972),(5,9076653863863086899303),(6,128657491853459),(7,540385680683099613050193973582640279920646),(8,16107511920),(10,2576175533993207837383867089756176),(12,257522057164194992526507319301),(14,125355600674841),(16,13208400238713586335751),(17,9445732883617782431840),(18,304565894498710824090092585028),(19,77380476912861037133086816),(20,12953395353),(21,31133566489232894897692717),(22,8523522113),(23,138551351246972),(25,1277980),(26,83571407069208),(27,9740205143287027277828),(28,207996898847158481117142654980),(30,132502493380652),(31,7969750132551123648656),(32,11275534473),(36,1711436585461579821),(37,8449581680390569566304),(38,112160656171053),(39,11274821672),(41,1135025316349362300),(42,563014831587467349),(43,32702504242858514865814424716871119953305623085086),(44,487303126885849986572636982142785829486598),(45,1630311),(48,14295515201),(49,1144045712696524903),(50,140203907735654),(52,13134617770966043172905),(53,12886278169),(54,11678236816),(56,999917329071628384),(57,111225344864159682825560109),(59,1720444884227678255),(60,14295048233),(61,9076798001594171441248),(62,4612217500364532310045),(63,8412584550070710091801),(64,4612217505312804397101),(65,1376281),(66,1531307992455766101),(68,72844901867707118069547104),(70,2080894),(71,1026882844159123537),(72,35666521727384797571104787),(74,16979787800),(75,9445818464103182770272),(76,572019281995743270),(82,8892199942720295477344),(88,84022521314141358921023511),(89,139102919499878),(91,11342651478),(94,4686036009554082070620),(97,963857191877664914),(99,4686035998007800537113),(100,1026909785751216228),(102,20937592543552549369948128208811835396),(103,1376296),(104,1744924),(105,77380144776890471200989280),(106,105560163524672),(107,92919001063527),(108,1319049),(109,3501383071578177821898116451357111458084290566),(110,792729203271516313),(111,1026926828181184612),(113,1026937276158959716),(115,4685936913317500543014),(116,945860545076827886419551502398),(117,105564390883353),(118,4685909894469455093792),(119,9445818463004812370016),(120,132504104607788),(124,144296839433674815928748881571870226489350),(128,42706622003030049285674931044496408617),(129,14093884494341919203351),(130,1134990127547465752),(131,132506520682540),(132,13134545706773861965860),(133,563014831385714729),(135,1022575348745987990164649500717),(136,32644834507273716128882724),(137,131956697014375),(138,360476),(139,117658147291287),(140,132506923114598),(141,35667481111202318548049952),(142,16510140575),(143,9445881514500516487265),(147,10478164997470417035289),(148,37783433377473435775082532),(149,1080995317913477223),(152,11585127269531094720547),(153,36876037982436770821251122),(155,8412670130559935873049),(156,572025879065829421),(157,95668317429856),(158,106114550341785),(159,88521357598816),(160,106113677910112),(161,88521223315552),(162,484580037182980160625620989160150578380806),(164,106113677860960),(165,106113677795424),(167,14094073650478299660390),(168,554003234286264358),(170,15495773987504701005869),(171,1585320401255923744),(172,131403116503085),(175,126033652970105136648265733),(180,1324083581899038754),(184,11342766182),(186,11208515686),(188,1135013215479767112),(190,63140216286731240738502550427564998660),(196,3800484190580992712742),(197,860280448701702289),(199,16980599013),(203,126035128849273411609141289),(205,83566776385560),(206,1053944579064422445),(207,41543121482021643209509577113210077229),(212,111225787599531549472981037),(213,1253404),(215,37783101322564359835459625),(217,309519165813108849076842373161),(219,11879669804),(223,13577312604388730732591),(225,117657945423937),(226,16175112236),(227,125357211713636),(232,4612217498714929537097),(233,9372053980518385238179),(234,9445732879216514170973),(235,1080961228623568941),(239,12986944723789992402969),(240,596758433676464350735444525152),(242,115464000900497403604779055),(244,95207594317150802842206270),(245,77380144776890474221011040),(247,1067471873238515917),(248,97318121750572),(249,11342651464),(252,8458074321168365842479931986386973),(253,572013784035156041),(254,132503030800428),(255,4686035998007800078361),(269,105564391079964),(270,2555875795345253617333169390428166),(271,1022574139598789424554191405078),(275,7748477227934312613130258239766624),(276,1414164371814563866),(280,8412584561065826426965),(281,116558433779777),(285,37783433377473436647235620),(286,1531948),(289,1581100),(292,783719254499467401),(293,1414184712981143578),(295,2072620),(297,1135012671697158189),(299,4686022498755334176862),(301,132507057823788),(302,9445818459157528182828),(303,11812544675),(306,19345137664821423367127046),(307,121510329843740),(314,37783101282034713646080029),(315,137453249044582),(321,83569930985496),(322,16107864176),(323,117660630319190),(327,76170222414210515675701345),(328,10201522200),(330,12886147174),(331,13208400238713586081830),(332,107603622322161972000104484),(334,31133492715769044853112836),(335,13355991186),(336,130856246337638),(341,105563317854232),(343,1085463179050598553),(344,4295442476),(345,11953868503918762827780),(346,35667481097702515520413732),(347,137455464063195),(348,1085484072456200288),(349,8412706208291262996684),(353,179226167279687),(354,34155881083312061513310249),(355,1753287),(357,12987016787981905403921),(359,1148557007428255828),(360,572024230469492830),(361,344403642216354713449996522070686883487773),(362,572014333791002709),(367,864775246866546728),(368,140200283283558),(369,1783483732595408962),(370,16107044889),(372,12987070831176628543513),(373,140204511084690),(376,572013783833829449),(377,1022576860198437436877838147654),(379,2150123604822501335320604474130436),(382,5192920853161189809631308859965485),(383,42540184322016428803812725045647097885),(384,186922681638989),(385,12101555061892621869126),(389,12886147144),(390,128452353245149422426816524),(391,38084963802051399995957254),(392,16980508784),(394,9335106465118758371392),(395,14295515160),(397,9445872513899808071776),(398,14429962387),(400,1765436344710070278),(401,1841997538375368710),(402,1769972933713297474),(403,132507057872940),(404,132504104607902),(406,16778977490),(407,4612217500363727003677),(412,1032474637598514425730777325609),(413,15301681255),(414,8855504637150434525229),(415,12396716465226405969936),(416,9298226494919463764013),(419,132505178087520),(420,114912656490593),(423,1053944579265749037),(425,108862993375331),(426,131403116462125),(427,125908377247788),(428,14647120165776485146642),(431,14295916706),(435,8412580081103282741285),(437,14429765779),(440,572024230469492798),(444,89070643593281),(447,262470491963644309505084358662),(448,14020552418997270446125),(449,1135037413527871533),(450,1053962173263577153),(454,11342651494),(458,563017031214751836),(460,119311441764448),(462,119311441272928),(463,119311307055200),(466,1108018010826801254),(470,954856036782350380),(471,16107044904),(472,10201137217),(474,10404346509174138716187),(475,15238541878790879404061),(482,8892199942721033666656),(483,4103509998749566693001990584835884055947100166),(484,262473817026188621641226010630),(488,12885237785),(490,463918595274227734),(493,12987016787981436035104),(500,15052975561944064507934),(505,121510733455456),(507,121510732996704),(509,1148514673345454233),(510,121510330736736),(511,139103053717600),(514,121509793472608),(516,12544321954009664102473),(517,9298154428528259072029),(524,15053106174029839482925),(526,12913153249393756520478),(529,122610245099616),(530,140202699612256),(532,140202699579488),(533,122609976205408),(534,140202699120736),(535,62642425177159505764209240885101666310),(536,1711436584656273453),(537,1004422578033639521),(539,1144036915530088606),(540,1157564759124344929),(546,122610379333728),(547,122610379268192),(548,141302211256416),(549,122610378874976),(550,122609573568608),(552,111225344864159681416372269),(554,9445732885816805687392),(555,4612235522459891892297),(556,9445723876418527690848),(563,12752068710),(569,38387748713329811161538633),(574,1080995317913362535),(579,14429765785),(581,1108016363505762406),(582,1080995317913337959),(583,2023526),(588,427415755685924351888863206407067406483460),(589,13134644787066249257001),(592,508963389520060457),(595,132506520862933),(597,107599010140682713744089156),(601,309521885785527021149855522857),(608,500956458844291995273170048441107347800110),(611,1580821749363736642),(614,118210453381264),(620,13134590746069945851940),(623,72237929957493804771377200),(628,132502493905054),(631,2760987),(634,115464000900485858732531741),(645,12953575568),(649,1135039063399366701),(651,132503030800542),(656,972869889227481241),(661,116559507521601),(666,17114783846),(669,140203773485158),(671,1144046262788374702),(672,11275149415),(675,7047274537),(679,16979066938),(680,309521886228302930911781584944),(686,106113140916326),(690,118210453422224),(697,1711437685778686053),(700,1108014715043627171),(720,11342626918),(741,1711436585461309485),(748,206716105793609),(759,206716105695305),(763,111225344855152483302219793),(764,8892199942721503608928),(769,1153061708313116862),(771,106114751733918),(773,141304359002208),(775,141304358903904),(777,141304358510688),(781,141303418986592),(782,12618036868861838114889),(783,16778936422),(786,91269733965926),(789,125358553686081),(791,106114550341728),(794,12987016787981905764384),(795,3383655),(796,22885089384),(798,3547417),(799,229256563695645),(800,137453249388713),(804,4612235516961259814941),(805,1004424227301081185),(807,15532527832722422546451),(808,1126035161068585129),(810,104464947265638),(813,3481959),(814,309521885896220996391800479789),(815,3350807),(818,1711436586065731685),(819,7261830582517546880698291272876066),(820,990910679573217442),(821,37783433332437439970910249),(822,61151749790195932987001024692961976393),(824,3547421),(825,3186983),(829,3350823),(831,37783433354926297895436300),(832,3547437),(833,34155881083312061513179161),(834,3383611),(836,108205096607172241304387685),(838,1085460429533151334),(839,31133566511757491043901476),(841,1126035162478100684),(843,3187015),(850,1157564200911634496),(853,3481969),(854,3514697),(858,135252682285219),(859,1711437685778554909),(862,14020088508101597437981),(865,207273310806141),(867,10872832072),(870,3449173),(872,563009332754137117),(874,3383639),(887,125355198398564),(892,3514721),(895,486445941273698340),(896,3449189),(900,140202162528409),(906,105563989098560),(914,138549337931900),(917,116559105376340),(918,13288939622),(921,572025880072487004),(922,1053962173263904832),(926,1135024762164011111),(935,3383679),(940,4353886518289837400093),(942,107599010118166365076160548),(943,4169428086951154196553),(944,9445732885817342435424),(946,11342643302),(948,1876180),(950,14362271847),(953,10939973734),(955,1585389670891225120),(956,23958831208),(966,15973294182),(970,1080995318114664551),(972,140203907162214),(982,19948973304261590514810884),(999,16106987561),(1015,9335119974268373172288),(1020,137453383622758),(1027,968369588739031191),(1030,855786189553614872),(1043,309521885896220992542704246813),(1045,1134996176808108156),(1046,554002134774620196),(1048,15237582624166085582921),(1070,14093884491596093177915),(1075,1531277205324840989),(1077,117658348617879),(1079,135254292873368),(1098,16107995241),(1102,11812544614),(1104,4612217505310724022317),(1122,12953395302),(1124,1085473624411103334),(1125,4686036009553612054573),(1126,563014831855960156),(1137,12987016787980898795549),(1139,11208040549),(1142,208915598770235),(1146,16980517093),(1147,3416445),(1149,3416405),(1151,3481957),(1154,3514709),(1156,12886147113),(1157,15237560108916392214578),(1159,138546787524713),(1160,17114292390),(1164,3088737),(1168,3449209),(1173,118211795796121),(1176,4612235510914550038560),(1177,1108003167420047512),(1181,122060220711059),(1186,1531277205324726301),(1187,186922815889476),(1188,3416421),(1190,37783101282034713645785113),(1192,106114617516184),(1193,106114617516182),(1194,11342733448),(1200,1603338098971279396),(1202,135251272949910),(1205,1711437685778587693),(1207,572025880072519784),(1211,17114063001),(1215,16980598910),(1220,13208332681419566948390),(1222,15385147564608570368041),(1224,10477953313444389404689),(1226,208915733127276),(1236,563017031550378085),(1238,114861087508179586827198500),(1243,9445818463005819019433),(1244,14429962393),(1246,4612235513113774563401),(1247,1531279404482338889),(1249,12544240887016878317597),(1250,135252682260503),(1251,972895731106496665),(1252,13134568225872584286281),(1253,1531274456680013892),(1254,14056905430107817787460),(1256,12886278296),(1257,37783101313563760603562032),(1259,4612235516961729716306),(1261,963858841145106578),(1265,1711436584387567645),(1269,3088753),(1270,206715770150999),(1271,25233784919),(1275,1080989263283986477),(1276,12618104419007823659030),(1283,135252682334377),(1284,186923151450197),(1287,208915733127260),(1290,2576128491667288936085706539925510),(1291,25233858663),(1295,1053962173263577112),(1296,999917878962077849),(1299,14429962399),(1303,131956697014313),(1304,334873576068878689584609934345195462574109),(1311,14093884496544566927454),(1313,1053962173263708200),(1315,14093884494344469569567),(1316,4612235522460093259805),(1317,1157564200911765568),(1319,105793553434647972083834910),(1320,186922681647181),(1328,16979066908),(1329,124825649627337670324174870),(1330,1540282755446382614),(1336,1135035763589218428),(1338,17114341542),(1339,138548666662953),(1340,140204578537635),(1345,25233973352),(1349,4612235519711247114276),(1350,1711436583582261277),(1351,13134563722822712401961),(1356,15301681193),(1357,114861087508177387602346029),(1358,13135613063734913310793),(1363,117110471934010),(1368,8412706208291128754380),(1369,37783433399995283477897301),(1371,14228119617),(1372,4353854990343801053254),(1384,12987016787982039982112),(1386,563009334029344860),(1396,208915598680155),(1398,11745296521),(1400,208915598762029),(1402,14026997897),(1404,1153054011731345489),(1405,132504104542374),(1406,972865491113812104),(1407,12987079838376621506589),(1408,1153054011731583152),(1410,12819226787),(1415,186931137445973),(1426,4612172460518826811417),(1428,196271215050844),(1434,11342758040),(1435,208915598860396),(1441,11342733464),(1446,1878069772278399068),(1447,1531279404348096585),(1453,16175161573),(1465,105563989155904),(1467,206716105695273),(1477,1144049558168608931),(1480,563017031550304348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23444fb808f0aa1 0x4f414981dd0652 0x40408f851d03b2 0x16bc122803307ca) (w 0x25dc3fb824711a6 0xa41378a750e12 0x1764441408f811a 0x47e214808c8203)) (q (w 0x220a3c60f0119 0x4740f8414d8c12 0x1cac2ce816b07f6 0x1ebc04d8ab7011a) (w 0xbaa0a9c52b0446 0x95410c86b5016a 0x16742dd81350236 0x2dc2c88ab7011a))) (q (q (w 0x12a455b808d059e 0x8843f88153115e 0x944019416d8466 0x26220b6c16d02ef) (w 0x7e448882e102ca 0x1cbc39888290c6e 0x26a44f685750b5e 0xcc05b859110b6)) (q (w 0x12a411187af0146 0x8843f8816d116a 0x2adc04688af02a6 0x23430780088147) (w 0x5b60518285156e 0x2ba40fc801702f9 0x13c454d89ad0862 0x22d200bc8f71292)))) (q (q (q (w 0x5b40018017029a 0x216c24b85a50e62 0x22bc0a98ab7011a 0x16443cc80a3050a) (w 0x28c1428ab7011a 0x5c05b8232802f 0xca00bc7690a56 0x4bc07d40a3847e)) (q (w 0x536305808c81f7 0x168c060842b0721 0x54e212808c8183 0xc4209dc13b0065) (w 0xef4558416d800e 0x27420bec5870e6a 0x1c520bfc17b014e 0x1d820c2c0a11716))) (q (q (w 0x1b41fe84290bea 0x2c1411a817d04fe 0x1c540b586b50af2 0xd6c06085830142) (w 0x29e40c2417d8732 0x2840be87150096 0x5f62c1835b0732 0x2924426858f0079)) (q (w 0x17144278253129a 0xcc25785a70b76 0x8d40e941858f46 0x6462c1816b0d6a) (w 0xd5c41e81851091 0x8d453c819d02fa 0x6442bc815b160a 0x1c54499816b0d6a))))) (q (q (q (q (w 0x161c05380a90142 0x5c42140a98b06 0x13e110804e802f 0x25420bec5870c81) (w 0x7f412e41858052 0x35e06b85408323 0xe20c9c5a90bd5 0x16dc08740138026)) (q (w 0x3ee1ef80fa8073 0x242000c2230001 0x79c0d74091815e 0x6562cb821e821f) (w 0x95a077c28d01dd 0x165c21741998b1a 0x6be2ca82f28347 0x2320e4c58d05fd))) (q (q (w 0x167404641cd8b8a 0x74e2cd808c839f 0x2320f8c5c10119 0x14d404641f58b86) (w 0x806304808c83f3 0x232102c6110119 0x17ec046420984f2 0x196032808c8417)) (q (w 0x232106c5330119 0x9bc04642118a72 0x87e134808c8427 0x232115c27d0119) (w 0x9c4046422d84f6 0x8ce139808c845f 0x23211ac53b0119 0x10b4046423f8c26)))) (q (q (q (w 0x946301808c849b 0x23212bc5ff0119 0x17f404642598c02 0x9762f08436811b) (w 0x18a130c5e10a7d 0x178413f40638bc2 0x9be2f0843884d3 0xca07ec0fd0065)) (q (w 0x914019409f813e 0x3fe07f8032848b 0xca138c3f70065 0x50c0194273880a) (w 0x136079804c8067 0x94a055c0f30155 0x9c422a40f381e6 0x9cc39a40338066))) (q (q (w 0x962019c03308aa 0x1c52095c08d0256 0x47c1634143813e 0x94e11a808d0916) (w 0x7be1ad81ef0575 0x4aa139c20904ad 0x15d4332412b82a6 0x12bc4a488f708d6)) (q (w 0x2d3a13cc2a709ca 0x15c42558705120a 0x9e439885a50ade 0x9e642484af054e) (w 0x5fc3f280a90c3d 0x27b450b884506b6 0x9ee47b8b3682ff 0xac4104865106cd)))))) (q (q (q (q (q (w 0x73c2d385af103e 0x13942b989a9135a 0x2524272827b1092 0x21240bf873111ee) (w 0x986268826084f7 0x9f64268007109d 0x9fe0b580a71669 0x85c08e8b0504d1)) (q (w 0x11c152830c84d3 0x287a023c4f307c6 0xd7a152ca43044a 0x19ac30f87f90542) (w 0x1ed411c87a10b5e 0x274404187bb0f3a 0x132c27b83cd000e 0x2742150c3270992))) (q (q (w 0xa94150840b048a 0x962150c319000e 0x2e42152c1cf0426 0x15a215dc48f094a) (w 0x9ac144834700c6 0xaec2c442bd8a16 0x8e414887a10b5e 0x1c3dd879d13a2)) (q (w 0xa841dd83bd079a 0xefc20542a18106 0xafe10480f28577 0xef415b42c984ae) (w 0x1cc45bb42b7839e 0xb220cbc4b1032e 0xadc39a84cb0992 0xc640038147039e)))) (q (q (q (w 0xb36053840a8593 0xa840d5831905f2 0x129430f42cf800e 0x1cd41de83bb0b4a) (w 0x283c3a38921059e 0xc641e682c90b1a 0x1f940d58007109e 0x9a164c2a1009e)) (q (w 0x23342c6858f028e 0x212439a84b1077a 0x1f94164825b064e 0x135c1e68007109e) (w 0x1cca013c04f0632 0x48c05242c98b1a 0x186c15e42cf8292 0x29405c82ce857b))) (q (q (w 0xefc15b861f057a 0x6ac20582f9077a 0x3fa15bc319000e 0x1c15b83b90816) (w 0x5d414f40ff8632 0x271c243809d00b6 0x9b41a3802304ba 0x52430d82130a16)) (q (w 0x1484052409d873e 0xfcc1cf809d053f 0x86204ec14901fe 0x161405280ff8172) (w 0x142c1448096856f 0xeec34984c9056e 0xc6404e85850b0e 0x9e01382a10c36))))) (q (q (q (q (w 0x9342b484c900c5 0xb3204bc067088e 0x112404b409d877e 0x2bf40c1809d0246) (w 0x85409f8319000e 0x25e01380b90caa 0x11141cf82bb0245 0x4fc18c8007012e)) (q (w 0x103455c40978172 0x99c00b80fd0246 0x19540f982c1012e 0xa41e6813f0172) (w 0x25e01380b70b22 0x374013816f09d2 0x25e01380970a2e 0xaba04ec1cf0119))) (q (q (w 0x2d3206ec22d0456 0x169442787310b52 0x1c06b80dd005a 0x2dc2c8802909ae) (w 0xa41e68017071a 0xb60538097004e 0x94204bc3850e69 0xa4c2fc844b0422)) (q (w 0xb2206bc61b0426 0x1b1c39280dd8946 0xe8a07ecafb02d6 0x16c07e893b06ea) (w 0x1c10180d7079a 0x142c1a3861b0046 0x9c01683c50516 0x2fc1b183928247)))) (q (q (q (w 0x111412e85a301fa 0x227402d81230772 0x80c06b83c504da 0xb401383cd000e) (w 0x135c1e688cc817f 0x13dc08c833b0b1e 0x9c18c83b9012e 0x1c01680bf005e)) (q (w 0x48e05e814681fb 0x48e09180bd0139 0x48a04ec1470139 0xbc26b84cb0992) (w 0x4fe24b858f000e 0x1c2c4a489c90615 0x48c28e81870d12 0xef41f981fd002e))) (q (q (w 0x125c09f80970682 0xc6426b83cd038e 0x1c01680bf005e 0x4fe013858f01fa) (w 0x5bc11b80630411 0x155c12f818706aa 0x20f20c1c4f704b6 0x27455b81230946)) (q (w 0xfcc13880f30306 0x13dc04b83bd077e 0xf342c7813f04b6 0xbc013831909ae) (w 0x3f4003802d017e 0x22742ab878c805b 0x1b2013c027005a 0x9ca016c233045e))))))) (q (q (q (q (q (q (w 0x74c03d4097839e 0x74c046409d823e 0x88c01a40bf823e 0x3f604187ba806b) (w 0x3bc14f4123800e 0x36a09fc149004e 0x9542da857d09e6 0x35c2378a8f08e2)) (q (w 0x81c34288ff014a 0x1b24367806f00ba 0xd34347836d0aba 0xe7445a88c1054e) (w 0xf34444813f073e 0x58425888710f26 0x1ff411c88350356 0xaaa06bc0070246))) (q (q (w 0xa0411180db814e 0xe640f7413f8c56 0x73c2d1828e8307 0x84c4dc88c0830f) (w 0x1c920f7c58d0b22 0x2b405a819502ea 0x85c10c88c102ca 0x8be0e782131372)) (q (w 0x44627381610221 0x56a119c90f0b49 0x5d402f848b04c2 0x1c94163848f0aba) (w 0x41405a80bb1062 0xc8205ac0c50a86 0x17b409880050836 0x1bc39282550116)))) (q (q (q (w 0x123c2ae87730432 0x1a1443887931062 0x22e2da874f00ee 0xdc43b9809b0e49) (w 0x22c46089b904aa 0x91441a815f0b6a 0x243c11780b50472 0x7bc119872f0e62)) (q (w 0xa4a045c0290ffa 0xa4a05ac213047e 0x20aa062c207040a 0x123c10b821902ea) (w 0x19412b415f8426 0x81e08f825883df 0x11a117c0270a25 0x164405b40478666))) (q (q (w 0x13b426e83248467 0x1dc16583c70642 0x1d3c37c86ab09ea 0x1cbc39c87370d0a) (w 0x73c12b425b8b4a 0xc1c05e42618426 0xb5c0188a150606 0x6dc0ad403185b6)) (q (w 0x6de030816b04be 0x99e14080a7038d 0x85a0acc159042d 0x82410c4271845a) (w 0x24cc0304273839e 0x86435a80c88513 0x26c4aa86ee8193 0x8ac116806d0076))))) (q (q (q (q (w 0x99c14081c701c6 0x71c0e7804f0192 0x26e140826701c6 0xf940ff807f0591) (w 0x1fe04d8849048a 0x119c2c7833b1491 0x91403f8213003a 0x212411c882f0b5e)) (q (w 0x137c128401d8136 0x93446889f70226 0x2d40ee86070406 0x1fdc233816f0c5e) (w 0x84c0e78217044a 0x8e441785af0486 0x1fe00e809b1092 0x5a453185e70261))) (q (q (w 0x22ec0ca82c105e2 0x6e44a984cd015a 0x119c14985f90296 0x16342d2872f0d0a) (w 0x26c42487f70406 0xa2c0e4850a8193 0x19ec44180c904aa 0x172c4ca88d10832)) (q (w 0x16941ec873111ee 0x91412188650592 0x26c4248239105e 0x60c12e40c98b1a) (w 0xd1c117838308aa 0x90c2e4813701de 0x2124136850b0516 0x119a071c8950136)))) (q (q (q (w 0x1fdc06480e30676 0x1fe112807f003a 0x3262338a2f0fed 0x148c50b89eb0351) (w 0x248454140e3893a 0x90c4fb89950e8e 0x1fc00e823f0c36 0x322098c09b1092)) (q (w 0x186c14681310226 0x26c424807f003a 0x94412680a4803b 0x82c22a407f840a) (w 0x26c10988488193 0x2940e780fe8227 0x4c6089809b1092 0x4f4108877704a1))) (q (q (w 0x1be41f28293024a 0x20bc12289e30e96 0x26c42482050472 0x44c00e87b50262) (w 0x44c04780f08227 0x212411c882f0262 0x23e00e87b50136 0x2e4411880a7115d)) (q (w 0x743da80df1532 0x23c2d4809b1092 0x740d587b4811f 0x23c01487f681e3) (w 0x26c424801d0f6a 0x23dc0248242811f 0x23c468809b1092 0x1ed405388af07d6)))))) (q (q (q (q (q (w 0x402024c0f1003a 0x1ed406f80490e62 0x234404d8849003a 0x91c424401d811e) (w 0x7600e88d30136 0x982024c1530549 0x87c12b408f8a3a 0x7c423e84668137)) (q (w 0x73c503862e81bf 0x9e441e40f18426 0x25a089c0170203 0x23dc54d4097839a) (w 0x94a092c7311292 0x1eea098c1f903e2 0x16444224137812a 0x5a60d589d082a7))) (q (q (w 0x28845b9805b02e9 0x83405f41a9890e 0x1d426041c783e2 0x190c38b803700a2) (w 0x14627288cc806f 0x18e41b641c98b22 0xd342c8883d054e 0x5a400b83eb108a)) (q (w 0x19720b4c01d0962 0x9627882a7004a 0x6a608f839d0351 0x93c0b681111079) (w 0x12c400b8169109e 0x744e881a9108a 0x8240ac82368223 0x5660e781cd012e)))) (q (q (q (w 0x4464e880a70221 0x22220b4c3eb0391 0x884088416d849e 0x252454e4111819e) (w 0x40400841a991f6 0x15c44eb41c9828e 0x7761f588cd0ada 0x742105c59105bd)) (q (w 0xf42c7801707d6 0x454089884d107a 0x9c2089c111003a 0x28438a416f82de) (w 0x87e0e7820d9266 0x5f410f80a90659 0x44e0888113014e 0x44c110c24f109d))) (q (q (w 0x8be0d487308227 0xfac41385770049 0x5a62548168804b 0xa9c1a9877908d5) (w 0x7441e82c7095e 0x82c05b823186f6 0x13c400b811102f6 0x87211bc01d0226)) (q (w 0x56c38a421d8952 0x4c41168625033a 0x90410e846702e2 0x82c3b7883d016e) (w 0x44c0a6801702f6 0x8dc42780070022 0x4c6053801d0222 0x8c210ec101109d))))) (q (q (q (q (w 0x13c408888450b22 0x5c00e8113109e 0x5be0e7816e845b 0xca118c22b144d) (w 0x4ec118806d068e 0x8b408f81c702de 0x5c088821d109a 0x5c088884f0392)) (q (w 0x9ca019c0d102ee 0x20f20e3c159022e 0x21ba012c0d5004a 0x211441e875f02e2) (w 0x213c0038011039e 0x4c40198017004a 0x72600e81110226 0x12f411a82d31079))) (q (q (w 0x72405f83cd062a 0x5c012884f12fe 0x87600e81130066 0x5c4189818b08a9) (w 0x177c2648795067a 0x76c115806d043a 0x72408f80bf04b2 0x94427897f000e)) (q (w 0x44c088801d002e 0x3ca012c033039e 0xcc0988113038e 0x3cc10486b4817f) (w 0x1c608f80710e2a 0x73c0898111017e 0x83205fc0250066 0x25fc1ff831b0306)))) (q (q (q (w 0x4c40888025017e 0x1c410f4025839e 0x13c425481dd002e 0x5340a3884f0022) (w 0x4c40e78033004a 0x96088801d0226 0x7ca019c4a900a1 0x164408a83eb03a2)) (q (w 0x26fc0b64051816e 0x2dc4f6873111f6 0x2224187803c80e3 0x1443c980710022) (w 0xec2028c017016e 0x271453240718352 0x96428e840d0d12 0x1e840e68209012e))) (q (q (w 0x1b5431b88f711da 0x27b4272872f0e62 0x16440e782230952 0x16940d183b0817f) (w 0x2fc00883ad007a 0x4dc3ad81c30b22 0x14600b822300a2 0x452019c3eb0065)) (q (w 0x222205fc0b702d2 0x1cc447d80bf137e 0x1cc205fc0b713da 0x70c27289ed00e2) (w 0x51c00880bf026e 0x14600b822300a2 0x144038c37b016d 0x2fe00e8111004a)))))))) (q (q (q (q (q (q (q (w 0x88c09b82910065 0x9400b801d022a 0x4ec22a4033817e 0xd1c0e883cd07d6) (w 0x8c40b7806d0762 0xa440198011028e 0x14408f80bf026e 0x5c1118111003a)) (q (w 0x1942b44033804a 0xa9c09285a480a3 0x16440f980bf895e 0x44e088801d016e) (w 0xa9c163802b0e59 0x44408988c11112 0x2cda015c01d004a 0xa9c05f856f139a))) (q (q (w 0xaa05fc4f1095e 0xcc00b811100e2 0x1c605f83b08057 0x74019802b026e) (w 0xae01280170446 0x18740f94033849e 0x103453280ad0b42 0x14741a681cf011a)) (q (w 0x1cdc36a86ab00e6 0x25fc05b89ed0e5e 0x5c1118095029a 0x742548033004a) (w 0x44401580070022 0x119a019c0a70057 0xa2404e805b057e 0xac0db81cf01a2)))) (q (q (q (w 0xce0198111004a 0x252039c1cf0511 0xcc05380958446 0x7aa012c0250056) (w 0x90c012402b87fa 0x2fe10980248067 0x1440680e50c9d 0x5a4094801b006e)) (q (w 0xa6c22e845f008a 0x6043a3857d0af6 0x19fc5458009015a 0x8640b286650476) (w 0x25c10b85a7014e 0x153428e81cf04c2 0x79c4c6867d0e42 0x58425884f1047e))) (q (q (w 0x6e0538284800b 0x73c10c80b9014a 0x7405f81ab000a 0x1152002c0250066) (w 0x29403f824d0ab6 0x1600280ce806f 0x143ce82910215 0x1b5a002c033003a)) (q (w 0x29c45a8a650672 0x1fe2588459079a 0xe7c45a808b1111 0x8c206807e8117) (w 0x2b403680870116 0x26e410c81cb1182 0x150c27381d7042e 0x52414981cf0ffa))))) (q (q (q (q (w 0xda011c23f0426 0xa4c01188dd01ae 0x1409b81490426 0x9411f801d0066) (w 0x1ff2002c0cf044a 0x74c1034023844a 0x94406f82a48067 0x2d41018607049a)) (q (w 0x8fc002821301e2 0x91c0124005804a 0x26f441e4005800a 0x54c0cb40258b5e) (w 0x207c104823d1372 0x213c3d183eb004a 0x1400e821b0fca 0x1e8a012c04f002e))) (q (q (w 0x1ac0278025014e 0x9201bca61004b 0x1dcc5b9407f849e 0x234115864b0176) (w 0x73c4bf806504ae 0x22e162883c810f 0x21600280851089 0x24140428b0f0659)) (q (w 0x141ef897f0e0a 0xa643f74085804a 0x21c04685df09ae 0x21340e7897f00ca) (w 0x42441e40879496 0xd9c0458085010e 0x943d1803700fe 0x5a012c01d000a)))) (q (q (q (w 0x1e8c0128037814e 0x1fe04f8378804b 0x92042c1f903dd 0x96067806b009e) (w 0x163c043c1d11079 0xf740808011007a 0x1400e8025002e 0x22c254827a8117)) (q (w 0x1f204bc84f003a 0xf440f80d10b1e 0xf203ec011047a 0x25c008807d092e) (w 0x1400e884f0116 0x27bc05b403d804a 0xf942ea87471242 0x1f625484e5022a))) (q (q (w 0x5c045c3dd1199 0x16bc22b87a8812f 0x25c068819b07ca 0x1394254807d0522) (w 0x1f60028025003a 0x7f40e8858f1139 0x7cc3d4409f87ba 0x4400b809f014b)) (q (w 0xf942d78456813f 0x29c06887a10522 0x1f404f80a5047a 0x1f60128005003a) (w 0x1cc447d89cb016d 0xf7c44482a70bde 0x1400e8017022a 0x9403e87bb0466)))))) (q (q (q (q (q (w 0x88c03e87bb014e 0x2bc161403d807a 0x93c01e407d8cce 0x27e14888cc807b) (w 0xf7404b84091079 0x1d1c36680d5002e 0x13c400b83dd0baa 0x1400e80d1109e)) (q (w 0x1c400b4097807a 0x25c0d5802f01a2 0x1c60bb803d003a 0x25e042822b0d19) (w 0x7ca052c4970dfd 0xec04b40038006 0x145c0288b010692 0x194042808d0242))) (q (q (w 0x8ac124403b83f2 0x7e41d2846702de 0x7401e80250006 0x4404a8051800a) (w 0xf9404f4085804a 0x2362578223005e 0xec404684f1005d 0x740088051010a)) (q (w 0x14038803d004a 0x164412a811a80a3 0x4d400180b708ce 0x9d43dd40038952) (w 0x88c00187a9012a 0x94002801d00a2 0x2332001c071007a 0x219a028c4f107ca)))) (q (q (q (w 0x19cc03e405980b2 0x4c34c80cb0d2e 0x17dc02c81450566 0x1be4355846b11c6) (w 0x18dc31e88fb1292 0x1ce439b815d02c6 0x294397873b0e62 0x12a4273812f142e)) (q (w 0xb7a009c58f08b6 0x20f43b7801d061e 0xdc012817b0006 0x213c4bf82010076) (w 0xf40bd820b00a2 0x20f400e84af00e2 0x9400880050006 0x11ac0d680fa8077))) (q (q (w 0x1b3c33888ff0212 0x116c4e182a70da6 0xd6c4bf832c80b3 0x1e8c02c8017043e) (w 0x163c028884f004a 0x20f401d8005095e 0xc00e803d00e2 0xee012803b0eca)) (q (w 0xf241bf80e101e9 0x29c3d1812f02ae 0x6fc00b851f034e 0x27242fb854b0aaa) (w 0x1be4355804708d6 0x1cdc0ae86711292 0x29439d87310e72 0x20e43b7845b142e))))) (q (q (q (q (w 0xcdc00e84e7095e 0x2a7401b407d907a 0x176439888fb1292 0x216273817b0416) (w 0x1e8c3418277002d 0x213a046c97f010a 0x1cc447b808d0d7a 0x1e8c341801702fe)) (q (w 0x20f401d807d010a 0x9401e80710006 0x1b2001c005003a 0x73c09e80c501fe) (w 0xee10880258426 0x94403381f50865 0xf94594849a807b 0x13c4052406d89e2))) (q (q (w 0x1f6123800280e3 0x22d2042c0290005 0x214067408d814e 0x95c4dc803c810b) (w 0x73c10980250076 0x1c446e8025840a 0x1f404281610942 0xee00e8003000a)) (q (w 0x163c24b80510f75 0x284392403d848a 0x222402c800900e3 0x8140e782130d6a) (w 0x1ff42c7849700a2 0x125c122803d00a2 0x914001403d8b1e 0xdfc086822880b3)))) (q (q (q (w 0x20d428f81a105ee 0x17dc2a58555037e 0x11c11c8ad102ae 0x57434286f90d56) (w 0x6439787390e6e 0x4c50b80a5066e 0x1e4c3dd8871025e 0x144273849708b6)) (q (w 0x1401e83af00b2 0x125c03e803b0006 0x29da009c58f003a 0x1f4009824500da) (w 0xc002801d0076 0xee0e6809a8027 0xc009821308cd 0x91c0af403d819e))) (q (q (w 0x91c53b80130006 0x237202cc03d0006 0x1c043ae406d848e 0x9141f283810e8e) (w 0xc10280650076 0x12c40b0801303f2 0x16400e84f1007a 0x2b54259403b800a)) (q (w 0x13c40b0882d07ca 0x8943dc40658962 0xf401d801b00fb 0x11404580cc8037) (w 0x1a426c84710382 0x1a0438081b1036a 0x43c3a68747066a 0xf9435e806513a6))))))) (q (q (q (q (q (q (w 0x79c25684e702c2 0xf400d8059048a 0xc002801d0026 0x4e10986b4800b) (w 0xe00180050485 0xe2002c2fd0ac5 0x3944c8401b8a4e 0x242c0f2835906fe)) (q (w 0x1a1400e82e3001e 0x6c00185b50e9e 0x213a007c1fb008e 0x914001813f02ee) (w 0xda4315883c8037 0x2acc25782450006 0x16a400e84f10b1a 0x5a00dc0030036))) (q (q (w 0x6e122801b01a2 0x163400e87591079 0xc1b4862b0036 0x91c3ac88888073) (w 0x6c001858d003a 0x91c3dd403b8072 0xe401480ce807b 0x6c1ef858d032e)) (q (w 0x1ea401d8003003a 0x7401d85a908ae 0x6c1ef80030b1a 0x11612388888073) (w 0x5419f84ef0769 0x19c407d80f70086 0x2c943a682ad082e 0x1adc32486d11262)))) (q (q (q (w 0x3b401d84f10b52 0xf7c01c812f0eb2 0x6c001858d003a 0xe606d8016802b) (w 0x23201dc0150006 0xec01ec03d048e 0x3c41e403b802a 0x19c437c8a4715fe)) (q (w 0x1cec39c87370e9e 0x116c24b85a50e5e 0x4bc001858d003a 0x2272021c76f1072) (w 0x123c0b8811d0a2e 0x213c2a78043008f 0x54001813f0036 0x3c44440438076))) (q (q (w 0x21c411c8835148e 0x1be40108aff048e 0x1cdc31b874f0ce2 0x1694397873b0e72) (w 0x163400e845b092e 0x22d2007c12f0006 0x3c12388c900e2 0xec00a801b0086)) (q (w 0x3c035803a801f 0x2430b88b48043 0x89412387fc8087 0x3e01d800f0042) (w 0x16a422b82231079 0x7400183e50b1a 0xee08580ce8043 0xc00b802101b5))))) (q (q (q (q (w 0x7409c80028043 0x164464831680b3 0x16342d4845710fa 0x8400e800307ca) (w 0x239c1b586c680d3 0x14409c88c910fe 0x16a422b806903fe 0x7400183e50b1a)) (q (w 0x163401d40218042 0x3c010801d0006 0x2132007c01b002a 0x3c001813f00da) (w 0x6ac0328886802b 0x3c00a801d075e 0x3e00783af00fa 0x4141ce80d3007d))) (q (q (w 0x5609b80071182 0xc2c687790211 0x222400e87fd0962 0xe0c0f0401b800e) (w 0xd1c1bd845504ba 0x6c2ae801500ba 0xa406b87fd02c2 0x186c09b8149003a)) (q (w 0x3c003813f04fa 0x29c02140158006 0x4fc13e8137002a 0x8a200ac00f0006) (w 0x158417b851d03d2 0x13cc270815d034a 0x1634235896109ae 0x125c22d80030b6a)))) (q (q (q (w 0x15fc5a7401b803a 0x1c1434289050932 0x86001801d0dfa 0x138420681d501f1) (w 0x954010846b0036 0x17c0a583470bf2 0x125c22d861b00de 0x1eb200dc01d054e)) (q (w 0x6240dc8091041e 0x23042fc82c10266 0x6400d84cd0a16 0x7422d84971112) (w 0x5ec43887930b1a 0x1c11c88350b6a 0x9f41018245002a 0x22740078003027e))) (q (q (w 0xc09f827d0406 0x15e45384019801e 0x52c392802b02d6 0x1ec26680a10846) (w 0x186c00383990b46 0x18c2b0401b82fa 0x8600182f90706 0x97422a802701dd)) (q (w 0x9b413583470042 0x1c00182930a16 0x86007861b0406 0x6c01081850c5d) (w 0x9f400c804300b6 0x22740078003027e 0xc09f827d0406 0x1b400a8083001e)))))) (q (q (q (q (q (w 0x3c001813f04fa 0x20f4257896e802b 0x7427883690c56 0xdc00a80030b1a) (w 0x2200cc0030556 0xa400c401b814e 0x7446580148043 0x843d480030b1a)) (q (w 0x7445bb87ea8043 0x1d1c490858d07d6 0x7400a800312d6 0x6430d81ab0036) (w 0x1e7200cc021001e 0x163401080190216 0x660018015003a 0x3aa00dc0590029))) (q (q (w 0x6400d83d1008e 0x89c08c80048037 0x1d043a780830406 0x6c30d89950272) (w 0x172400780030032 0x1600e801509e2 0x141d7858d0215 0x16001801d002a)) (q (w 0x91c001813f1079 0x8bc2d2400f9112 0x150c44a800f09ce 0xc2c6801d000a) (w 0x74273866c802b 0x140018543112a 0x1cc44a4872f0c6e 0x3a200cc7370d56)))) (q (q (q (w 0x123c13b82550b4e 0x5c00c846702e2 0x1694397874f002a 0x150c44a858d0fca) (w 0x3c001813f000a 0x53a00dc247002b 0x1d3c11c88350b6a 0x1ff42d2872f0032)) (q (w 0x22542c680150036 0x3c00280030a86 0xad41128038802b 0xc2c6801502c2) (w 0xf4007801d000a 0x540b08225056a 0xc2c6801d001e 0x26a400e400f800a))) (q (q (w 0x3c2d480050b1a 0x15e40ce40058006 0x14121400f82b6 0x660308714802b) (w 0x88c050827f0e29 0x29c00a80030556 0x1412187e48037 0x6e00d804f0036)) (q (w 0x29c00d80151211 0x741f580868037 0x5c001858d0c56 0x18ac00282210036) (w 0xe00a801b0006 0xe00180050229 0x142c2b28173042d 0x71400140058b46))))) (q (q (q (q (w 0x6e23a8002802b 0x7647b84eb1329 0x20f440f88a11099 0xae5ad80028043) (w 0xde11f81f50091 0x169201cc6c30005 0x33c2c6803900f2 0x14340014039918a)) (q (w 0xf628180028077 0xa01fc4fd0005 0x23d40014043820e 0x1263b48002808f) (w 0xa027c1910005 0x63c0014051894e 0xe025800280b3 0x8943d481b30f71))) (q (q (w 0x12e3e7824307ca 0x23140678225062d 0x123c109821702ea 0x29c53b40398072) (w 0xe601c88c5019e 0xa5200cc0a10031 0x1a4a01cc039014e 0x6c01d803f0166)) (q (w 0xe601c848f00b2 0x16401d803f0d25 0xe4024401b8036 0xee27588cc8073) (w 0x1e7201fc07f0285 0xb5412d405d81d6 0xea030c3df0b1a 0x18a01dc039093a)))) (q (q (q (w 0xc04228406583b2 0x16a42758ab280d3 0x1ae01c849d0b26 0xe40dd81bd0131) (w 0xea419183e880f3 0x2f40f181ed021a 0x163c071837105a2 0x1ee01c84eb0b52)) (q (w 0xb2203ec069098d 0x9c064408587d6 0xb41a389b70ad2 0x159a013c203047e) (w 0x37401c402d807a 0x1960328038807b 0x17e2013c28b004d 0x80c0c6802715da))) (q (q (w 0xe417c812a804f 0x22e12388c0810f 0xa3443f831d0d8d 0x1ea457d81ff02d6) (w 0xf94524803d0a82 0x17242d4826f048a 0x14a046c0390b26 0x1ff457d816b051a)) (q (w 0x2302029c247044a 0x1143dd805303f6 0x9ba029c039048e 0x14e0468053048e) (w 0x80c174806315f1 0x221c37c81850056 0xf43a585410f52 0xf9435b8a49072a))))))))) (q (q (q (q (q (q (w 0xe42c985a9048a 0x19457a856880c7 0xac57d8203031a 0x91c3dd802300cb) (w 0x5ac007408d80c6 0x90c1ad80a10e4a 0x133402f8239048e 0x169448c81de801f)) (q (w 0x61c19b800f0012 0x91c3dd8889051e 0xe424e82450b26 0x17c12380fc80bf) (w 0x14c031808d00da 0x16a42c98a4880a7 0x151c01c80530356 0xe40298029019e))) (q (q (w 0x18e14689b880bf 0x18c036c1fb0115 0xe402f8053008a 0x954518800880c7) (w 0x26e42d180bb1256 0x33c2a381ab0b26 0x18c02d80530052 0x17c022806d0072)) (q (w 0xec44340298072 0x163c2e4824302f2 0x1af41d740538072 0x1cc447b82450096) (w 0x90c02984a30b4a 0xa4a025c0390b1e 0x17e101818d01b2 0x29242d3808f02a1)))) (q (q (q (w 0x814122805f0a82 0x85c0b2858f0096 0xe401481cf0426 0x4c04987248097) (w 0x91c3dd8225019e 0x12c0e782130432 0x94029404b8052 0x22fa029c0290096)) (q (w 0x1db401c83d50076 0x85c0b280530072 0x26e40e78219015a 0xf9401480250426) (w 0x96121804b0356 0x2b410b816507a9 0x22c02281cf0432 0xa410989b9004a))) (q (q (w 0x1cc2012c0390096 0xe41218a17003a 0x186c0328082803b 0x943d4801d110e) (w 0x12e17287b88053 0x14e00e80250c36 0x14194804d0111 0xe6433480c10006)) (q (w 0xe012824306b6 0x197c08180b10495 0x10640ca80e71312 0x89414b87a10f62) (w 0x1a141ec80cf0472 0xc397874f0c6e 0x23dc4ca80650082 0xf342c985a50e62))))) (q (q (q (q (w 0x90c0428009007a 0x91402980290946 0x8943d840058072 0x5044358214809b) (w 0xcc403784550a16 0x8943d28031142a 0x13416082f1081a 0x1400f816502ce)) (q (w 0x1ab457880410006 0xfb4398873911ee 0x164c01e85a5079a 0x2403280cf004a) (w 0x128c1228243010a 0x12c01c80530052 0xdc0284003803a 0x8442fc4005804a))) (q (q (w 0x47c11882510652 0x76012823f0426 0x7c4226802d0019 0x30c05a826104a2) (w 0x8fc03381f70422 0x84c10c8025006e 0x2aa006c01d039e 0x9c002800d0016)) (q (w 0x940e78213048a 0x127404040058072 0x8e41218887104a 0x2e01c8003000a) (w 0x4c00888a1154d 0x140e782390486 0x2d2005c00b0006 0x28443589db03ae)))) (q (q (q (w 0x73c10982190486 0x9402d809d000a 0x1db4005800d8072 0xc012805b013a) (w 0x764246400b8072 0x47c019825103e2 0xec121401d8072 0x2c00483eb050a)) (q (w 0x1400e876d048a 0x84c11f81cf042e 0xe01c80250006 0xc005c0a70091) (w 0x186c03281228007 0x3a00fc003004a 0x2302007c0030b46 0x8943fe800f08e6))) (q (q (w 0x2224251801f11ba 0x164c0018137048e 0xedc03e400f8072 0x23ec3558155149e) (w 0x1cdc49082631062 0xdc40cc872f0e62 0x148c24f85b50b4a 0x21c444488b5106a)) (q (w 0x91c11c82450022 0x164c00180250486 0xc01140278072 0x3c00f8027048e) (w 0x1c2007c003026e 0x91c001800d0026 0x2622006c00f039e 0xaa41eb829d0cb6)))))) (q (q (q (q (q (w 0x251c5048a510db6 0x34004834d13f2 0xb040ca80910d92 0x23744608835093e) (w 0x59400e87930e7a 0x91c11c8045015a 0x141228219042e 0x3c10981cf047e)) (q (w 0xe40018025026e 0x11c42740038016 0xc5a18018800b 0x9a2004c00313a2) (w 0xfc05185a302d6 0xaac00080c7050e 0x2e0018009002e 0xaac005822500b9))) (q (q (w 0x11c017400b8006 0x56a005c0030016 0x28c0b5825f069e 0xc0158015007e) (w 0xfac01e830a801b 0x2c13e8017001a 0xc00480350a86 0x992005c00313a2)) (q (w 0x66403c81ed0836 0x38c03d81930b96 0x1dbc29185a900d6 0x1cc447b872f0e9e) (w 0xe424e85930b4a 0x5dc017400f8006 0x4540688017001e 0x88c001800b0022)))) (q (q (q (w 0xc4e880030556 0xc13f80188023 0x285c31f87308027 0x93c01740158072) (w 0x440098017002a 0x2744001800b109a 0xc15582230006 0xcb423988448027)) (q (w 0x164c0be883d0152 0xc005884d093a 0xdf406540158072 0x154c20e8075035e) (w 0x7b409686e900c2 0x55451f837f064a 0xedc03b885d04c6 0x1a4120881f0b6a))) (q (q (w 0x1d3c31e88fb0d56 0x1cec39887371242 0x3c50b802f0e5e 0x440098015002e) (w 0x148c3b788390556 0xe4005884d093a 0x88c00189d10006 0x2005c0030556)) (q (w 0x2a42c440018006 0x12007c00302fa 0x5c426800d0002 0x1e8c00581cf001e) (w 0x13a000c00313a2 0x45a002c0430572 0x82413981590066 0x51c00280f3039a))))) (q (q (q (q (w 0x340078001000e 0x2c42689d1039e 0x21c00d40018006 0x49c02b400580b2) (w 0xf6c31a843f1412 0x1be409783df076e 0x153c31b867111f6 0x1cec398873902ee)) (q (w 0x1542d2884f0e5e 0xe424e858f1072 0xcbc42740078006 0x163c08a824f0562) (w 0x3601c8003093a 0x5dc0518021109d 0x5c00685430b1e 0x274400581cf001e))) (q (q (w 0x4601c80030002 0xe424e84eb03b9 0x213c35280048027 0x1c00680110026) (w 0x27440e7800f002e 0x2c3d180010a86 0x6dc4e840018006 0x1ee2002c0030002)) (q (w 0x1e1ca82a30086 0x1b340028017128a 0x4541f289e30e8e 0xbc111819b0b5e) (w 0xc01c8001012a 0x1cc02d809c800b 0xe44e880010016 0x1c1b9400d8006)))) (q (q (q (w 0x1d1c36683eb0b5e 0x140068017151a 0x25401782230336 0xc01c81150002) (w 0x163c1418054800b 0x404a802f0446 0xe40018009002e 0x24cc0b58806800f)) (q (w 0x73c000807f12ca 0xc4e8800b02de 0xac019819e801b 0x24c35a87b9028e) (w 0x73413982090076 0x163c00680f307d6 0xbc4e881cf0446 0x14000800b012a))) (q (w 0xc0038009002e 0x2480a70072 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  intro h28 h44 h58 h60 h64 h66 h82 h90 h91 h100 h113 h116 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u94 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u92 92) u122 122)
  have u74 := (R (R (R u90 (R (R Z1338 u82 82) u89 89) 90) u92 92) u122 122)
  have u30 := (R u94 Z1500 94)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1225,Z2368,Z3260⟩,⟨⟨(R u71 Z367 71),(R Z4107 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1606,Z2616,Z3534⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),Z2790,Z3778⟩,⟨Z993,(R Z2193 u44 44),(R (R u57 Z2929 57) u58 58),Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u60 (R u28 Z1412 28) 60),Z2408,(R Z3313 u124 124)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4125,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3642⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1962 7) 37),Z2808,Z3827⟩,⟨Z1077,(R (R Z2270 u100 100) u124 124),(R u121 (R u91 Z3040 91) 121),Z3944⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4069,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u94 (R u90 Z1533 90) 94),(R (R Z2460 u44 44) u64 64),Z3351⟩,⟨⟨(R u91 Z538 91),Z4145,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1773,(R u37 Z2712 37),Z3692⟩,⟨Z794,Z2035,Z2858,Z3873⟩,⟨(R u7 Z1145 7),(R u101 Z2313 101),(R u121 Z3142 121),Z3961⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4088,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1568,(R u57 Z2499 57),Z3433⟩,⟨⟨Z600,Z4167,Z600,Z600⟩,(R u37 Z1879 37),Z2760,Z3733⟩,⟨Z877,(R u121 Z2102 121),(R Z2906 u116 116),Z3898⟩,⟨Z1184,Z2343,Z3211,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4005 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1229,Z2375,Z3292⟩,⟨⟨Z386,(R Z4112 u100 100),Z386,Z386⟩,(R u94 Z1634 94),Z2639,Z3610⟩,⟨(R u7 Z722 7),(R u37 Z1911 37),Z2794,Z3784⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z2201,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1468 u30 30),Z2414,Z3321⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4131,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1727,(R u60 Z2658 60),Z3653⟩,⟨Z761,(R u101 (R u71 Z1988 71) 101),Z2821,Z3833⟩,⟨Z1089,(R u37 Z2278 37),(R u57 Z3106 57),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4073,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u94 Z1540 94),Z2464,Z3380⟩,⟨⟨(R u28 Z554 28),Z4149,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1814 u100 100),(R u101 Z2729 101),Z3707⟩,⟨Z803,(R Z2059 u100 100),Z2869,Z3877⟩,⟨(R u71 Z1158 71),(R u101 Z2322 101),Z3158,Z3967⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4093,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1583,Z2560,Z3446⟩,⟨Z609,(R u101 Z1889 101),Z2767,Z3752⟩,⟨(R Z938 u27 27),Z2117,(R Z2910 u116 116),Z3902⟩,⟨Z1196,Z2347,(R Z3232 u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4009,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u57 Z1254 57),Z2385,Z3299⟩,⟨⟨(R Z410 u10 10),Z4116,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u94 Z1647 94),(R (R Z2644 u113 113) u116 116),Z3616⟩,⟨(R u71 Z736 71),(R u101 Z1933 101),Z2799,Z3791⟩,⟨Z1025,Z2219,(R u60 (R u57 Z3002 57) 60),Z3932⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,(R Z1472 u30 30),Z2427,Z3328⟩,⟨⟨(R Z514 u27 27),Z4135,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1732,(R u60 Z2662 60),Z3663⟩,⟨Z772,Z2011,Z2833,Z3859⟩,⟨(R Z1098 u30 30),(R u37 Z2290 37),(R u57 Z3116 57),Z3952⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4078,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u94 (R u90 Z1545 90) 94),Z2483,Z3386⟩,⟨⟨(R u74 Z576 74),Z4154,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1825,(R u101 Z2742 101),Z3713⟩,⟨Z811,(R u57 Z2074 57),(R Z2883 u64 64),Z3881⟩,⟨(R u71 Z1167 71),Z2332,(R (R Z3182 u30 30) u64 64),Z3971⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1588,(R Z2567 u58 58),Z3458⟩,⟨(R Z647 u69 69),(R u101 Z1895 101),Z2771,Z3757⟩,⟨(R u91 Z952 91),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z2921 57),Z3910⟩,⟨Z1209,Z2354,(R Z3236 u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4013,(R Z61 u10 10),(R Z61 u10 10)⟩,(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2394,Z3306⟩,⟨⟨(R u74 Z467 74),Z4121,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u37 (R u1 Z1677 1) 37),Z2650,Z3632⟩,⟨(R u71 Z745 71),(R u101 Z1939 101),Z2804,Z3821⟩,⟨(R Z1070 u69 69),Z2250,(R u121 Z3036 121),Z3938⟩⟩,⟨⟨⟨Z164,Z4065,Z164,Z164⟩,(R u94 (R u90 Z1527 90) 94),Z2435,Z3337⟩,⟨⟨(R u91 Z525 91),Z4140,(R u91 Z525 91),(R u91 Z525 91)⟩,(R (R Z1760 u66 66) u100 100),Z2666,Z3675⟩,⟨Z778,Z2029,Z2841,Z3863⟩,⟨Z1129,(R u101 Z2304 101),(R u57 Z3124 57),Z3956⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4084,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1556,Z2487,Z3405⟩,⟨⟨(R u74 Z583 74),Z4160,(R u74 Z583 74),(R u74 Z583 74)⟩,(R Z1842 u44 44),Z2754,Z3719⟩,⟨(R u65 Z849 65),Z2086,Z2894,Z3885⟩,⟨(R u71 Z1174 71),Z2339,(R u94 Z3199 94),Z3975⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4103 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1592 91),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3505⟩,⟨(R (R Z677 u10 10) u30 30),(R u101 Z1901 101),Z2781,Z3762⟩,⟨Z966,(R Z2164 u122 122),(R u57 Z2925 57),Z3918⟩,⟨Z1219,Z2361,Z3253,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4002,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1226,Z2369,Z3261⟩,⟨⟨(R u71 Z368 71),(R Z4108 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1611 28),Z2618,Z3550⟩,⟨(R u7 Z714 7),(R u37 Z1908 37),Z2791,Z3780⟩,⟨Z1002,(R Z2194 u44 44),(R u121 Z2935 121),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u60 (R u28 Z1413 28) 60),Z2409,Z3317⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4128,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1712,(R u60 Z2655 60),Z3645⟩,⟨Z754,(R u37 (R u7 Z1971 7) 37),Z2811,Z3828⟩,⟨Z1079,(R (R Z2273 u100 100) u124 124),(R u121 (R u91 Z3041 91) 121),Z3945⟩⟩,⟨⟨⟨Z261,Z4070,Z261,Z261⟩,(R u94 (R u90 Z1537 90) 94),(R (R Z2461 u44 44) u64 64),Z3352⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,Z1787,(R u37 Z2714 37),Z3696⟩,⟨Z799,Z2051,Z2859,Z3874⟩,⟨(R u7 Z1146 7),(R u101 Z2316 101),(R u121 Z3143 121),Z3964⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1569,(R u57 Z2503 57),Z3437⟩,⟨Z602,(R u37 Z1880 37),Z2762,Z3743⟩,⟨Z883,(R u121 Z2106 121),(R Z2907 u116 116),Z3899⟩,⟨Z1186,Z2344,Z3225,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1231,Z2380,Z3293⟩,⟨⟨Z387,(R Z4113 u100 100),Z387,Z387⟩,(R u94 Z1635 94),(R (R Z2641 u113 113) u116 116),Z3613⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),Z2795,Z3786⟩,⟨(R (R Z1021 u92 92) u116 116),Z2207,Z2999,Z3928⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R Z1469 u30 30),Z2415,Z3322⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z4132,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,Z1728,Z2659,Z3656⟩,⟨Z768,(R u101 (R u71 Z1997 71) 101),Z2824,Z3835⟩,⟨Z1092,(R u37 Z2281 37),(R u57 Z3110 57),Z3949⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4074,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u94 Z1542 94),Z2465,Z3382⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4151,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1817,(R u101 Z2734 101),Z3708⟩,⟨Z804,Z2064,(R Z2880 u64 64),Z3878⟩,⟨(R u71 Z1161 71),Z2325,(R (R Z3179 u58 58) u64 64),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1584 91),(R Z2562 u58 58),Z3449⟩,⟨Z618,(R u101 Z1890 101),Z2768,Z3753⟩,⟨(R u91 Z945 91),Z2122,(R Z2911 u116 116),Z3907⟩,⟨Z1197,Z2348,(R Z3233 u64 64),(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z1384 91),Z2386,Z3300⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4117,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1657 u92 92),(R Z2646 u113 113),Z3618⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),Z2801,Z3801⟩,⟨Z1028,Z2220,(R u57 Z3010 57),Z3935⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,(R u94 Z1475 94),Z2430,Z3330⟩,⟨⟨(R Z519 u27 27),Z4136,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1734,Z2663,Z3665⟩,⟨Z773,Z2022,Z2834,Z3860⟩,⟨(R Z1100 u30 30),(R u37 Z2291 37),(R u57 Z3117 57),Z3953⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4079 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u94 Z1550 94),Z2484,Z3388⟩,⟨⟨Z577,Z4156,Z577,Z577⟩,Z1830,(R u101 Z2746 101),Z3715⟩,⟨(R u1 Z814 1),(R u57 Z2076 57),(R Z2884 u64 64),Z3882⟩,⟨(R u71 Z1169 71),Z2333,(R (R Z3183 u30 30) u58 58),Z3972⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4100,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1589,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3498⟩,⟨Z652,(R u101 Z1896 101),Z2772,Z3758⟩,⟨(R u91 Z954 91),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z2922 57),Z3914⟩,⟨Z1213,Z2356,Z3237,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2401,Z3310⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4122,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u37 (R u1 Z1678 1) 37),Z2651,Z3633⟩,⟨(R u71 Z746 71),(R u101 Z1940 101),Z2805,Z3823⟩,⟨(R Z1072 u69 69),Z2253,(R u121 Z3037 121),Z3939⟩⟩,⟨⟨⟨Z184,Z4066,Z184,Z184⟩,(R u94 Z1529 94),Z2450,Z3338⟩,⟨⟨(R u91 Z529 91),Z4141,(R u91 Z529 91),(R u91 Z529 91)⟩,(R (R Z1761 u66 66) u100 100),(R u60 Z2667 60),Z3689⟩,⟨Z788,Z2031,Z2843,Z3864⟩,⟨(R u7 Z1135 7),(R u101 Z2307 101),(R u121 Z3132 121),Z3958⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4085,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1557,(R u57 Z2490 57),Z3410⟩,⟨⟨(R u74 Z585 74),Z4161,(R u74 Z585 74),(R u74 Z585 74)⟩,(R Z1843 u44 44),Z2755,Z3721⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u121 Z2093 121),Z2895,Z3895⟩,⟨(R u71 Z1175 71),Z2340,(R u94 Z3200 94),Z3976⟩⟩,⟨⟨⟨Z360,(R Z4104 u100 100),Z360,Z360⟩,(R u91 Z1597 91),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3506⟩,⟨(R (R Z678 u10 10) u30 30),(R u101 (R Z1904 u69 69) 101),Z2783,Z3763⟩,⟨Z970,Z2170,(R u57 Z2926 57),Z3919⟩,⟨Z1220,Z2365,Z3257,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1227,Z2370,Z3262⟩,⟨⟨(R u71 Z369 71),(R Z4109 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u28 Z1612 28),Z2619,Z3589⟩,⟨(R u7 Z716 7),(R u37 Z1909 37),Z2792,Z3782⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z2195 u44 44),(R u121 Z2937 121),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4053 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2411,Z3318⟩,⟨⟨(R u74 Z479 74),Z4129,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1724,(R u60 Z2656 60),Z3651⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),Z2815,Z3829⟩,⟨Z1083,(R (R Z2275 u100 100) u124 124),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),Z3946⟩⟩,⟨⟨⟨Z264,Z4071,Z264,Z264⟩,(R u94 (R u90 Z1538 90) 94),Z2462,Z3357⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1788,(R u37 Z2716 37),Z3699⟩,⟨Z801,Z2052,Z2862,Z3875⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),(R u121 Z3144 121),Z3965⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4091,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1574 u27 27),Z2541,Z3439⟩,⟨Z605,(R u37 Z1885 37),Z2764,Z3745⟩,⟨Z917,(R u121 Z2109 121),(R Z2908 u116 116),Z3900⟩,⟨Z1194,Z2345,Z3226,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1232,Z2382,Z3294⟩,⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u94 Z1636 94),(R (R Z2642 u113 113) u116 116),Z3614⟩,⟨(R u7 Z725 7),Z1931,Z2796,Z3787⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2217,(R u60 (R u57 Z3000 57) 60),Z3929⟩⟩,⟨⟨⟨Z156,Z4058,Z156,Z156⟩,(R Z1470 u30 30),Z2418,Z3324⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,Z1729,Z2660,Z3658⟩,⟨Z769,(R u101 (R u71 Z1999 71) 101),Z2830,Z3854⟩,⟨Z1095,(R u37 Z2284 37),(R u57 Z3111 57),Z3950⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4075,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u94 (R u90 Z1543 90) 94),Z2470,Z3384⟩,⟨⟨(R u74 Z573 74),Z4152,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1819,(R u101 Z2736 101),Z3710⟩,⟨Z805,(R u57 Z2067 57),(R Z2881 u64 64),Z3879⟩,⟨(R u71 Z1163 71),Z2329,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4095,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u91 Z1585 91),(R Z2563 u58 58),Z3452⟩,⟨(R Z625 u5 5),(R u101 Z1891 101),Z2769,Z3754⟩,⟨Z947,(R (R Z2138 u44 44) u58 58),(R u57 Z2919 57),Z3908⟩,⟨Z1198,Z2349,(R Z3234 u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4011,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2388,Z3304⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4119,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2648,Z3619⟩,⟨(R u71 Z740 71),(R u101 Z1936 101),Z2802,Z3805⟩,⟨Z1032,Z2221,(R u57 Z3011 57),Z3936⟩⟩,⟨⟨⟨Z162,Z4063,Z162,Z162⟩,(R u94 Z1477 94),Z2432,Z3331⟩,⟨⟨(R u91 Z522 91),Z4138,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1737,(R u60 Z2664 60),Z3666⟩,⟨Z774,Z2025,Z2837,Z3861⟩,⟨(R Z1102 u30 30),(R u37 Z2294 37),(R u57 Z3118 57),Z3954⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4080 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1553,Z2485,Z3390⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,Z1837,(R Z2748 u113 113),Z3716⟩,⟨(R u1 Z823 1),(R u57 Z2080 57),(R Z2885 u64 64),Z3883⟩,⟨(R u71 Z1171 71),Z2335,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3973⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4101,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z1590 91),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3500⟩,⟨(R (R Z673 u10 10) u30 30),(R u101 Z1898 101),Z2773,Z3759⟩,⟨(R u91 Z958 91),(R u74 Z2156 74),(R u57 Z2923 57),(R Z3915 u100 100)⟩,⟨Z1215,Z2358,Z3241,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u91 Z1392 91) u92 92),Z2404,(R Z3311 u124 124)⟩,⟨⟨(R u74 Z470 74),Z4123,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2652 60),Z3635⟩,⟨(R u71 Z748 71),Z1957,Z2806,Z3824⟩,⟨(R Z1073 u69 69),Z2256,(R u121 (R u91 Z3038 91) 121),Z3940⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4067 u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u94 (R u90 Z1531 90) 94),(R (R Z2456 u44 44) u64 64),Z3339⟩,⟨⟨(R u91 Z531 91),Z4142,(R u91 Z531 91),(R u91 Z531 91)⟩,(R (R Z1762 u66 66) u100 100),Z2700,Z3690⟩,⟨Z790,Z2033,Z2855,Z3866⟩,⟨(R u7 Z1137 7),(R u101 Z2310 101),(R u121 Z3136 121),Z3959⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4086,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1562,(R u57 Z2493 57),Z3427⟩,⟨⟨(R u74 Z587 74),Z4163,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1844 u44 44),Z2757,Z3722⟩,⟨Z871,(R u121 Z2096 121),Z2900,Z3896⟩,⟨Z1182,Z2341,(R u94 Z3204 94),Z3978⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4105 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 Z1598 91),Z2594,Z3509⟩,⟨(R u94 Z688 94),Z1905,Z2784,Z3775⟩,⟨Z973,Z2188,(R u57 Z2927 57),Z3920⟩,⟨Z1221,Z2366,Z3258,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1228,Z2372,Z3263⟩,⟨⟨(R u71 Z370 71),(R Z4110 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1630 u30 30) u64 64),Z2620,Z3591⟩,⟨(R u7 Z720 7),(R u37 Z1910 37),Z2793,Z3783⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z2198,(R u121 Z2940 121),Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1447,Z2412,Z3319⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4130,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1726,Z2657,Z3652⟩,⟨Z759,(R u37 (R u7 Z1974 7) 37),Z2817,Z3830⟩,⟨Z1088,Z2276,Z3105,Z3947⟩⟩,⟨⟨⟨Z267,Z4072,Z267,Z267⟩,(R u94 (R u90 Z1539 90) 94),Z2463,Z3359⟩,⟨⟨(R u28 Z552 28),Z4148,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1813 u100 100),Z2722,Z3701⟩,⟨Z802,Z2057,Z2865,Z3876⟩,⟨(R u7 Z1149 7),(R u101 Z2320 101),Z3155,Z3966⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4092,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 Z1580 91),Z2557,Z3443⟩,⟨Z606,(R u37 (R Z1888 u5 5) 37),Z2766,Z3746⟩,⟨Z924,Z2112,Z2909,Z3901⟩,⟨Z1195,Z2346,Z3231,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4008,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1253 57),Z2383,Z3298⟩,⟨⟨(R u1 Z404 1),Z4115,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1641,(R (R Z2643 u113 113) u116 116),Z3615⟩,⟨(R u71 Z733 71),(R u101 Z1932 101),Z2798,Z3789⟩,⟨Z1023,Z2218,(R u60 (R u57 Z3001 57) 60),Z3930⟩⟩,⟨⟨⟨Z157,Z4059,Z157,Z157⟩,(R Z1471 u30 30),Z2420,Z3327⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,Z1731,(R u60 Z2661 60),Z3661⟩,⟨Z771,(R u101 (R u71 Z2000 71) 101),Z2832,Z3858⟩,⟨(R Z1097 u30 30),(R u37 Z2287 37),(R u57 Z3112 57),Z3951⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4077,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u94 (R u90 Z1544 90) 94),Z2482,Z3385⟩,⟨⟨(R u74 Z574 74),Z4153,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1822,(R u101 Z2740 101),Z3712⟩,⟨Z808,(R u57 Z2070 57),Z2882,Z3880⟩,⟨(R u71 Z1165 71),Z2330,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨Z334,Z4096,Z334,Z334⟩,(R u91 Z1586 91),(R Z2565 u58 58),Z3454⟩,⟨(R Z646 u69 69),(R u101 Z1892 101),Z2770,Z3756⟩,⟨(R u91 Z948 91),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z2920 57),Z3909⟩,⟨Z1205,Z2353,(R Z3235 u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2392,Z3305⟩,⟨⟨(R u65 Z424 65),Z4120,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u37 (R u1 Z1672 1) 37),(R u60 Z2649 60),Z3620⟩,⟨(R u71 Z742 71),(R u101 Z1937 101),Z2803,Z3820⟩,⟨Z1060,Z2222,(R u57 Z3013 57),Z3937⟩⟩,⟨⟨⟨Z163,Z4064,Z163,Z163⟩,(R Z1499 u89 89),Z2434,Z3333⟩,⟨⟨Z523,Z4139,Z523,Z523⟩,Z1755,(R u60 Z2665 60),Z3670⟩,⟨Z777,Z2028,Z2839,Z3862⟩,⟨(R u94 Z1104 94),Z2299,(R u57 Z3123 57),Z3955⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4083,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1555,Z2486,Z3397⟩,⟨⟨Z581,Z4158,Z581,Z581⟩,(R Z1839 u44 44),Z2753,Z3718⟩,⟨(R u1 Z825 1),(R u57 Z2083 57),Z2889,Z3884⟩,⟨(R u71 Z1172 71),Z2336,(R u94 Z3193 94),Z3974⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1591 91),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3501⟩,⟨(R (R Z675 u10 10) u30 30),(R u101 Z1899 101),Z2780,Z3760⟩,⟨(R u91 Z961 91),(R u74 Z2158 74),(R u57 Z2924 57),(R Z3916 u100 100)⟩,⟨Z1217,Z2359,Z3247,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u91 (R Z1393 u89 89) 91),Z2406,(R Z3312 u124 124)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4124,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3639⟩,⟨(R u71 Z749 71),Z1958,Z2807,Z3826⟩,⟨Z1076,Z2262,(R u121 Z3039 121),Z3941⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4068,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u94 (R u90 Z1532 90) 94),(R (R Z2458 u44 44) u64 64),Z3341⟩,⟨⟨(R u91 Z535 91),Z4143,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1765,(R u37 Z2703 37),Z3691⟩,⟨Z791,Z2034,Z2856,Z3868⟩,⟨(R u7 Z1139 7),(R u101 Z2311 101),(R u121 Z3137 121),Z3960⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4087,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1563,(R u57 Z2497 57),Z3430⟩,⟨⟨(R Z597 u92 92),Z4164,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u37 Z1873 37),Z2758,Z3724⟩,⟨Z876,(R u121 Z2100 121),Z2901,Z3897⟩,⟨Z1183,Z2342,(R Z3205 u122 122),Z3979⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4106 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1603,Z2615,Z3531⟩,⟨(R u94 (R u74 Z697 74) 94),(R u37 Z1906 37),Z2788,Z3776⟩,⟨(R u28 Z987 28),(R Z2191 u44 44),(R u57 Z2928 57),Z3921⟩,⟨Z1223,Z2367,Z3259,Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
