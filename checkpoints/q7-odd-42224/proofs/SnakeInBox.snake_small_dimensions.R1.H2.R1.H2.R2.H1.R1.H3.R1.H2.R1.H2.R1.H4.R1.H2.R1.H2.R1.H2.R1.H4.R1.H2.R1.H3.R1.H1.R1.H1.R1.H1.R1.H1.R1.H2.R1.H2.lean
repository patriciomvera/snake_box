import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138551887888456) (lf 155653) (lf 155653)) (lf 104465886920854) (lf 123710025212113) (lf 3408193)) (node (lf 5436219409) (lf 55530236715013) (lf 136904835915977) (lf 3391869)) (node (lf 14966841503) (lf 15906611405) (lf 110621361574202983892762670) (lf 11275567144)) (node (lf 837765199746654370) (lf 136903762043081) (lf 2089087) (lf 131953610063926))) (node (node (node (lf 1122437) (lf 16912449615) (lf 1122437) (lf 1122437)) (lf 12953428125) (lf 59930162274341) (lf 3162443)) (node (lf 14295474329) (lf 1630279) (lf 1925227) (lf 12482723847)) (node (lf 123705863938193) (lf 101553901283135817486237712) (lf 132507192107241) (lf 16644276344)) (node (lf 4228243499) (lf 14967070931) (lf 3227907) (lf 136351925076026))) (node (node (node (lf 40134926082057) (lf 136353804124246) (lf 40134926082057) (lf 40134926082057)) (lf 106115691372719) (lf 1071984270166999206) (lf 3318163)) (node (lf 118209782161559) (lf 114912455614661) (lf 68726792478765) (lf 15301640199)) (node (lf 55528357437477) (lf 14698569875) (lf 991319) (lf 126455112319016)) (node (lf 62126769446959) (lf 123709890977949) (lf 3326223) (lf 139650862661696))) (node (node (node (lf 647215) (lf 138553901154406) (lf 647215) (lf 647215)) (lf 175926223028272) (lf 62129454227529) (lf 3408241)) (node (lf 1270064574955216914) (lf 1925327) (lf 132507057823949) (lf 102264782405656)) (node (lf 10920688686960707141640) (lf 119311441748119) (lf 16980599003) (lf 131952938975276)) (node (lf 132503030833321) (lf 105785658223678075989245982) (lf 3408169) (lf 16107724912)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 172627486793754) (lf 1013431976714764448) (lf 3522881)) (node (lf 11879587985) (lf 97926681079912863791333380) (lf 132506789388489) (lf 3506557)) (node (lf 53330676293663) (lf 647239) (lf 132507192058031) (lf 12886179904)) (node (lf 1417261) (lf 136903762026697) (lf 140204578824415) (lf 105565599039546))) (node (node (node (lf 73735) (lf 117661971955796) (lf 73735) (lf 73735)) (lf 16979959965) (lf 13134568226422339960868) (lf 3342667)) (node (lf 1745053) (lf 127008023060679) (lf 16040960235) (lf 1597447)) (node (lf 123708011454609) (lf 132506252353741) (lf 132506789224625) (lf 100066832859176)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 3416479) (lf 13087801408))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 140200686117023) (lf 1908841) (lf 3539297)) (node (lf 7895918115861830975622) (lf 8560262142083443769480) (lf 68727060930605) (lf 16107044871)) (node (lf 56628540153895) (lf 22817767509) (lf 1040439) (lf 139649252048936)) (node (lf 35737416605713) (lf 139103322218701) (lf 3408153) (lf 1695939))) (node (node (node (lf 1433745) (lf 139654083887216) (lf 1433745) (lf 1433745)) (lf 12953575601) (lf 57731139051561) (lf 3539313)) (node (lf 1302559) (lf 1053962173398220994) (lf 130307497500845) (lf 109961363914776)) (node (lf 10920940892388331913224) (lf 122609976631447) (lf 17114816699) (lf 102266795671606)) (node (lf 132504104607913) (lf 140202833862815) (lf 3522857) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 15301640271) (lf 1597587) (lf 1597587)) (lf 1126004372998013082) (lf 15504023779) (lf 3227975)) (node (lf 1812127763) (lf 125907571875973) (lf 128108474212521) (lf 10201653272)) (node (lf 10625756950164884619280) (lf 1695943) (lf 8855513644349823500462) (lf 1278031)) (node (lf 11068532859376786292748) (lf 123709622395033) (lf 140204511707358) (lf 12482895930))) (node (node (node (lf 1122439) (lf 131955623329876) (lf 1122439) (lf 1122439)) (lf 35738356244527) (lf 129757741859012) (lf 3424597)) (node (lf 30238247673875) (lf 1646665) (lf 15772442795) (lf 1105999)) (node (lf 1306066984232058915) (lf 123709085524113) (lf 1085498367650955440) (lf 13087604776)) (node (lf 12819226795) (lf 68725718605909) (lf 3178765) (lf 116561118134336))) (node (node (node (lf 7379454313395251101828) (lf 139653010145376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 140200551866527) (lf 57731273498665) (lf 3506533)) (node (lf 153933305790472) (lf 876623) (lf 68726792233005) (lf 16912449543)) (node (lf 100617059377319) (lf 14564368595) (lf 2039929) (lf 11543273516)) (node (lf 62126769446929) (lf 139103053717661) (lf 3522841) (lf 14362894422))) (node (node (lf 1433759) (lf 581699) (lf 66527500509225) (lf 3424633)) (node (lf 4228112407) (lf 6241755205) (lf 9298240007367613317292) (lf 117657945423896)) (node (lf 127554691580040) (lf 972895731106496662) (lf 2072701) (lf 109963377180726)) (node (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3522861) (lf 13893173320)))) (node (node (node (node (lf 872488965) (lf 16107044943) (lf 872488965) (lf 872488965)) (lf 12550774941) (lf 15504007331) (lf 3424585)) (node (lf 1253523) (lf 7822338331541218279556) (lf 136904835670185) (lf 11275395112)) (node (lf 106113677910169) (lf 62128917192781) (lf 13577312605488510992432) (lf 15033663584)) (node (lf 1433647) (lf 9150562459341049888920) (lf 1148555359906676926) (lf 123157785346106))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 69823350956079) (lf 131407277777063) (lf 3408215)) (node (lf 47832447000599) (lf 12101532530700077023300) (lf 62129722712165) (lf 14362001415)) (node (lf 124256223805603) (lf 14698586323) (lf 1859795) (lf 116559507521576)) (node (lf 8781505959783715651750) (lf 12839366271999406669900) (lf 3211535) (lf 126456722931776))) (node (node (node (lf 112709673787525) (lf 138553766936676) (lf 112709673787525) (lf 112709673787525)) (lf 9371810785588751483038) (lf 66527500755017) (lf 3309933)) (node (lf 88520954929289) (lf 1679555) (lf 139104396091627) (lf 10470227992)) (node (lf 6715398561535624495238) (lf 14832804037) (lf 2040024) (lf 116559775957036)) (node (lf 106114751783081) (lf 9298167940976408625308) (lf 3326241) (lf 15302418532))) (node (node (lf 1187857) (lf 1859779) (lf 128108608659625) (lf 3539321)) (node (lf 10671579287) (lf 14027432133) (lf 69826572574823) (lf 131951596797976)) (node (lf 32438747504683) (lf 136903762043093) (lf 208915598770268) (lf 117659958689846)) (node (lf 104465886920854) (lf 1585320401457348640) (lf 3277119) (lf 125357748158536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139651399532616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 104465886920854) (lf 123710025179297) (lf 3440961)) (node (lf 9731940489) (lf 55531042086981) (lf 136904835915945) (lf 3416479)) (node (lf 1318945) (lf 15906480269) (lf 132507192090855) (lf 11544002604)) (node (lf 1053937981860438178) (lf 119311441666201) (lf 8523735103) (lf 136351656640566))) (node (node (node (lf 13221568645) (lf 16913129596) (lf 13221568645) (lf 13221568645)) (lf 1417373) (lf 1603340847951945796) (lf 3195211)) (node (lf 1253509) (lf 56630687899719) (lf 7449976939) (lf 12483354682)) (node (lf 106113677861009) (lf 101553901350691461298487312) (lf 132507192074417) (lf 16912711804)) (node (lf 4228243495) (lf 16846151899) (lf 3252619) (lf 138550948364346))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 106115691372703) (lf 1044962122311188646) (lf 3408225)) (node (lf 118209782145171) (lf 119310502125705) (lf 68727060930661) (lf 15301927012)) (node (lf 55528088969221) (lf 8043744303020015894674) (lf 991287) (lf 131952670539816)) (node (lf 35737416605737) (lf 139103053766869) (lf 3391763) (lf 13422362691))) (node (node (node (lf 9961593105864873607174) (lf 139653412798566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 175926223028256) (lf 62129454227497) (lf 3441009)) (node (lf 837756402579759250) (lf 1794243) (lf 132507057823917) (lf 105563317338136)) (node (lf 10920940892388331929636) (lf 122610110881991) (lf 16980598971) (lf 136350985551916)) (node (lf 132504104607917) (lf 123710025195735) (lf 3424553) (lf 16643981379)))) (node (node (node (node (lf 1204359) (lf 14362992726) (lf 1204359) (lf 1204359)) (lf 172627285327898) (lf 1013431976714698912) (lf 3547567)) (node (lf 14027071633) (lf 125907840344261) (lf 132506789388457) (lf 3539325)) (node (lf 35736342700049) (lf 778319) (lf 140203907735727) (lf 1278019)) (node (lf 59926403964965) (lf 119311307448473) (lf 140204578824383) (lf 12482797626))) (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (lf 1135012671697289372) (lf 1062977070778040516) (lf 3178833)) (node (lf 1745029) (lf 7896134315035445444742) (lf 16846266603) (lf 1105987)) (node (lf 8265006124671624773784) (lf 123709085556881) (lf 1085498367919587536) (lf 102265856147496)) (node (lf 12819243183) (lf 1810525) (lf 3482023) (lf 109964048269376))) (node (node (node (lf 110512261177481) (lf 131956428636256) (lf 110512261177481) (lf 110512261177481)) (lf 105015911309487) (lf 62129454243941) (lf 3391845)) (node (lf 1253401) (lf 8560262142083443753096) (lf 68726792429645) (lf 16107233392)) (node (lf 88859811120685952352403462) (lf 22817710148) (lf 843863) (lf 100067101294636)) (node (lf 62126769446957) (lf 123709890863261) (lf 3424537) (lf 14227767363))) (node (node (node (lf 1695889) (lf 138555109113976) (lf 1695889) (lf 1695889)) (lf 106115624206496) (lf 66528037642313) (lf 3252619)) (node (lf 2214846491) (lf 1679437) (lf 9298240007368016167084) (lf 10201194520)) (node (lf 97318121824393) (lf 118211661586583) (lf 16846250171) (lf 105565330604086)) (node (lf 132503030800529) (lf 140202699612375) (lf 3375405) (lf 17046683715)))) (node (node (node (node (lf 1597603) (lf 15302516836) (lf 1597603) (lf 1597603)) (lf 1532077) (lf 15772459235) (lf 3342663)) (node (lf 150634838016019) (lf 125908377247941) (lf 136905372803273) (lf 1277959)) (node (lf 10625756967207516225552) (lf 1827023) (lf 9372026984762365821102) (lf 1695900)) (node (lf 11068532859376786243596) (lf 136904298930329) (lf 140204511707326) (lf 13893058618))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (lf 35738356244511) (lf 129757943210180) (lf 3473749)) (node (lf 47830433718291) (lf 57729796874309) (lf 16846250155) (lf 1695879)) (node (lf 11476983971) (lf 132505178546321) (lf 1085497268139327664) (lf 109962437656616)) (node (lf 12819226791) (lf 53332555767885) (lf 3195149) (lf 117660629778496))) (node (node (node (lf 7379454317793297612932) (lf 126459138850916) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 140200551833775) (lf 66528037642343) (lf 3539301)) (node (lf 1261025489527685128) (lf 876635) (lf 110016382146554406048989228) (lf 16912539772)) (node (lf 127005875314855) (lf 14295916741) (lf 25233924200) (lf 109962706092076)) (node (lf 91882494582086001678942224) (lf 8265136760400524181660) (lf 3195163) (lf 15033172035))) (node (node (lf 1695903) (lf 1614019) (lf 132506789404901) (lf 3449251)) (node (lf 10805829783) (lf 5167947789) (lf 1957999) (lf 123155503644696)) (node (lf 1044931881915957384) (lf 999917878962077846) (lf 208915598770268) (lf 12214460470)) (node (lf 1499191) (lf 9371950412022486253726) (lf 3178801) (lf 116561655005256)))) (node (node (node (node (lf 4630585349) (lf 16107823216) (lf 4630585349) (lf 4630585349)) (lf 1581229) (lf 15772442787) (lf 3457353)) (node (lf 1286291) (lf 8412634141899923931268) (lf 9150666052579048063176) (lf 11543085063)) (node (lf 123705863954585) (lf 62128917192777) (lf 13577312605488510795824) (lf 15302099044)) (node (lf 3288719403) (lf 1794139) (lf 3162371) (lf 125356808634426))) (node (node (node (lf 22541666164741) (lf 125358687682646) (lf 22541666164741) (lf 22541666164741)) (lf 69823350956063) (lf 128108608413863) (lf 3178845)) (node (lf 84023517546408279781031942) (lf 12101532526851584983048) (lf 68727060930667) (lf 14362402902)) (node (lf 24741763391523) (lf 14295916691) (lf 16779067602) (lf 117659019165736)) (node (lf 1450033) (lf 12839492374438441861196) (lf 3244303) (lf 131954281152576))) (node (node (node (lf 112710479126669) (lf 139653278580836) (lf 112710479126669) (lf 112710479126669)) (lf 1581121) (lf 66527500754985) (lf 3285391)) (node (lf 119307817394327) (lf 1794253) (lf 132507057873069) (lf 92369177608216)) (node (lf 8486285992611741450374) (lf 990910679573217476) (lf 16712007896) (lf 117659287601196)) (node (lf 132503030849705) (lf 1826911) (lf 3391779) (lf 15435874371))) (node (node (lf 1140957193) (lf 1613893) (lf 136905372803303) (lf 3187075)) (node (lf 12819095707) (lf 14832771277) (lf 62129856897071) (lf 136349643374616)) (node (lf 32438613270563) (lf 123709622509769) (lf 208915598770268) (lf 123157516910646)) (node (lf 12752183462) (lf 1585320401457250336) (lf 3326271) (lf 126457259802696))))) (node (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 1531963) (lf 123710025113761) (lf 3473729)) (node (lf 11879456905) (lf 55531042021381) (lf 128108608430249) (lf 3441021)) (node (lf 35736342749209) (lf 8707854109071898083468) (lf 140203907735787) (lf 12215091254)) (node (lf 1053944579064430763) (lf 136903762043033) (lf 8523604031) (lf 138550679928886))) (node (node (node (lf 1613957) (lf 17046683727) (lf 1613957) (lf 1613957)) (lf 2072749) (lf 1603340847951945764) (lf 3244363)) (node (lf 1745049) (lf 98531217785703672605851654) (lf 7315742763) (lf 12885426183)) (node (lf 123705863905425) (lf 132505178579145) (lf 132507057856721) (lf 17046929534)) (node (lf 7449468967) (lf 14698569883) (lf 3326211) (lf 139650460008506))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 140200686117047) (lf 1071984270166769830) (lf 3490145)) (node (lf 118209782210711) (lf 8560262142083443769540) (lf 62129722662957) (lf 15435874311)) (node (lf 1368103) (lf 1744981) (lf 1040487) (lf 136350717116456)) (node (lf 26941055115281) (lf 121510733455517) (lf 3211543) (lf 13423370312))) (node (node (node (lf 1187975) (lf 136355548954736) (lf 1187975) (lf 1187975)) (lf 1441187619047604256) (lf 66527500738633) (lf 3457393)) (node (lf 1319069) (lf 1925315) (lf 139104396091597) (lf 10201096216)) (node (lf 10920940888539839889416) (lf 122610110881943) (lf 17114816747) (lf 138550008840236)) (node (lf 132503030833297) (lf 140202833862875) (lf 3457321) (lf 16644595832)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 1414164371814563866) (lf 1013431976446263456) (lf 3178821)) (node (lf 7674638256168252833928) (lf 112713432342661) (lf 136904835899593) (lf 3383707)) (node (lf 53330676293657) (lf 909391) (lf 140203773485287) (lf 1597596)) (node (lf 11068262641749675245580) (lf 136903762026649) (lf 140204578693311) (lf 13087752250))) (node (node (node (lf 319495) (lf 125358553464916) (lf 319495) (lf 319495)) (lf 1564735) (lf 129757943210210) (lf 3244369)) (node (lf 954848893111255172) (lf 8486430125394151096454) (lf 16846282987) (lf 1597575)) (node (lf 8265006124671490523280) (lf 132505178579089) (lf 1085498367919587504) (lf 105564391079976)) (node (lf 16040468655) (lf 53332555817045) (lf 3514795) (lf 12885549120))) (node (node (node (lf 110512261243017) (lf 136354475212896) (lf 110512261243017) (lf 110512261243017)) (lf 140200551866551) (lf 66527500755045) (lf 3424613)) (node (lf 18143619768329) (lf 647245) (lf 68726792429613) (lf 16643981319)) (node (lf 100616656707747) (lf 186923151433796) (lf 843831) (lf 102266124582956)) (node (lf 35737416572945) (lf 139103053717709) (lf 3473689) (lf 14228676692))) (node (node (node (lf 1302663) (lf 139654620758136) (lf 1302663) (lf 1302663)) (lf 1597507) (lf 66528037642281) (lf 3375481)) (node (lf 4228128799) (lf 5436448837) (lf 9298240007368015970476) (lf 13892780056)) (node (lf 96768366002312) (lf 999917878962176198) (lf 16846119099) (lf 12214362166)) (node (lf 132504104607889) (lf 140202699579551) (lf 3391789) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 15435874383) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532061) (lf 15369789603) (lf 3375433)) (node (lf 1237139) (lf 125908377182341) (lf 136905372803241) (lf 1278087)) (node (lf 106113677910173) (lf 1958095) (lf 1974385) (lf 14228357204)) (node (lf 15906250925) (lf 136903761928345) (lf 140204511576254) (lf 116560715481146))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 69823350956091) (lf 1892455) (lf 3490133)) (node (lf 30238650343447) (lf 44535120437257) (lf 9224444023324234498218) (lf 14227767303)) (node (lf 15235080355) (lf 132506252353681) (lf 2056419) (lf 11274936360)) (node (lf 16040452263) (lf 68725987057749) (lf 3244301) (lf 123158187999296))) (node (node (node (lf 1207006482650996740) (lf 131956697071716) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 140200551833759) (lf 62129454243913) (lf 3359083)) (node (lf 153933775577096) (lf 12175328519692063703106) (lf 110016824868412175078228012) (lf 17046683655)) (node (lf 127005875298467) (lf 121510599237829) (lf 16712007896) (lf 11543371820)) (node (lf 97318524526761) (lf 9298167940976811344028) (lf 3244315) (lf 15033983072))) (node (node (lf 1695919) (lf 1630403) (lf 136904835916005) (lf 3473785)) (node (lf 12819112095) (lf 7315628109) (lf 62129856929895) (lf 125354526933016)) (node (lf 127555161366664) (lf 999917328870719638) (lf 25502392428) (lf 13893025846)) (node (lf 1396149973036613654) (lf 1843297) (lf 3359031) (lf 117661166649416)))) (node (node (node (node (lf 2483134469) (lf 16643981391) (lf 2483134469) (lf 2483134469)) (lf 1581213) (lf 8634112179769926238370) (lf 3490121)) (node (lf 1745043) (lf 8412670170696942895236) (lf 8855486620552901755048) (lf 12214255623)) (node (lf 123708011454623) (lf 62128917192721) (lf 13577312605488242360368) (lf 15436316774)) (node (lf 4228259887) (lf 6241869851) (lf 3187075) (lf 126456320278586))) (node (node (node (lf 22541666230281) (lf 126458199326806) (lf 22541666230281) (lf 22541666230281)) (lf 96114251522628260181950494) (lf 131407143297191) (lf 3277149)) (node (lf 100615582834835) (lf 12101532530700077023240) (lf 68726792478821) (lf 15033171975)) (node (lf 55528088969251) (lf 14698602707) (lf 1040505) (lf 123156577386536)) (node (lf 35737416622125) (lf 123709890978005) (lf 3260687) (lf 136352327729216))) (node (node (node (lf 647185) (lf 131956831289446) (lf 647185) (lf 647185)) (lf 35738356162593) (lf 57731273269289) (lf 3309935)) (node (lf 972865490711134344) (lf 1925325) (lf 130307900350637) (lf 94568200896536)) (node (lf 1384489) (lf 1761367) (lf 16712007896) (lf 123156845821996)) (node (lf 132504104607919) (lf 69825498701915) (lf 3227943) (lf 15436636262))) (node (node (lf 2214731785) (lf 55530505183301) (lf 132506789404873) (lf 3219847)) (node (lf 12819095703) (lf 15906513101) (lf 69826572574767) (lf 138548666662936)) (node (lf 58827831877675) (lf 136904298930391) (lf 16980599021) (lf 125356540198966)) (node (lf 12752183446) (lf 1585320401323032608) (lf 3350935) (lf 131954818023496))))) (node (node (node (node (node (lf 1335429) (lf 14228774996) (lf 1335429) (lf 1335429)) (lf 172627486793770) (lf 1013431976714764496) (lf 3506497)) (node (lf 14026940553) (lf 97926090784102505085681668) (lf 136905372803301) (lf 3473789)) (node (lf 53328528793625) (lf 663631) (lf 140203907735783) (lf 12483526714)) (node (lf 1053944579064422562) (lf 136904298930389) (lf 69826438225983) (lf 139650191573046))) (node (node (node (lf 1105927) (lf 17047347326) (lf 1105927) (lf 1105927)) (lf 2072733) (lf 1603338648727093284) (lf 3293515)) (node (lf 1286277) (lf 98531217821735768159698950) (lf 1630363545496281130) (lf 12886007872)) (node (lf 123708011454617) (lf 114912724066449) (lf 132507057856689) (lf 94569274638376)) (node (lf 7449600047) (lf 16846119067) (lf 3350935) (lf 12885450816))) (node (node (node (lf 110512261111941) (lf 125359358771296) (lf 110512261111941) (lf 110512261111941)) (lf 140200686117039) (lf 1071983720075411622) (lf 3514795)) (node (lf 6715326495144419672198) (lf 8560226109437932765320) (lf 68727060930637) (lf 15436144742)) (node (lf 30239321546787) (lf 186923151433796) (lf 1040471) (lf 138549740404776)) (node (lf 62125695672361) (lf 123709890928797) (lf 3277079) (lf 1597519))) (node (node (node (lf 1302673) (lf 138554572243056) (lf 1302673) (lf 1302673)) (lf 175926222913568) (lf 66527500738601) (lf 3482023)) (node (lf 1810589) (lf 1925339) (lf 132507057627309) (lf 13087473688)) (node (lf 10920940892388331929608) (lf 119311441649815) (lf 17114816731) (lf 139649520484396)) (node (lf 106114751733905) (lf 140202833862871) (lf 3506473) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 15034081376) (lf 1335443) (lf 1335443)) (lf 12819325099) (lf 1013430876934635680) (lf 3227973)) (node (lf 1204243) (lf 125908377215173) (lf 136904835899561) (lf 10200743943)) (node (lf 53330676293649) (lf 1712335) (lf 140203773452463) (lf 13423050824)) (node (lf 11068532859376786292772) (lf 136904298930377) (lf 140203773386943) (lf 109963645616186))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 35738356244535) (lf 127558718603460) (lf 3391829)) (node (lf 1237015) (lf 8486466157489704943750) (lf 16040943787) (lf 13422878792)) (node (lf 2617548835) (lf 132506252353737) (lf 1085498367919390896) (lf 11274838056)) (node (lf 11745452199) (lf 68725987057755) (lf 3547567) (lf 13893107776))) (node (node (node (lf 7379382255801213173892) (lf 138553498501216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 140200551866543) (lf 57731273498697) (lf 3457381)) (node (lf 153933775577110) (lf 745551) (lf 59930162339885) (lf 16644104312)) (node (lf 127004935774371) (lf 186923151433796) (lf 712759) (lf 105564659515436)) (node (lf 62126769446953) (lf 121510330736797) (lf 3490073) (lf 14362001475))) (node (node (node (lf 1433735) (lf 139654889193596) (lf 1433735) (lf 1433735)) (lf 565315) (lf 62129453998121) (lf 3408249)) (node (lf 2080595991) (lf 6241787981) (lf 9298226494919463764140) (lf 116558433779736)) (node (lf 127555161366694) (lf 999917878962176150) (lf 9372081034554964132026) (lf 13087719478)) (node (lf 7084346957107568115856) (lf 8265145767599913156766) (lf 3440941) (lf 13422420040)))) (node (node (node (node (lf 1089541) (lf 15436734566) (lf 1089541) (lf 1089541)) (lf 2072763) (lf 15772475619) (lf 3408201)) (node (lf 10403111059) (lf 8412670172896167502018) (lf 132506789159081) (lf 11274616839)) (node (lf 123705863954589) (lf 1712209) (lf 13577312605488510992464) (lf 14362574934)) (node (lf 1062946280693907596) (lf 8265118743802991411352) (lf 140203706269886) (lf 117660227125306))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 69823350956087) (lf 131407277777095) (lf 3539285)) (node (lf 47830836387863) (lf 57729259970569) (lf 1941613) (lf 14228185172)) (node (lf 15235113123) (lf 14430150867) (lf 2056403) (lf 13892911144)) (node (lf 16040583343) (lf 68725718556749) (lf 3162383) (lf 125357211287616))) (node (node (node (lf 95117487743109) (lf 136354743648356) (lf 95117487743109) (lf 95117487743109)) (lf 7084410014100092207262) (lf 62129454243881) (lf 3178861)) (node (lf 14563877015) (lf 1695949) (lf 132507057873125) (lf 17046757502)) (node (lf 127005875364007) (lf 14564368581) (lf 2040040) (lf 13892943916)) (node (lf 132503030849709) (lf 9298154428528259072156) (lf 3178785) (lf 15301640259))) (node (node (lf 927837191354318982) (lf 1728707) (lf 128108608659657) (lf 3506553)) (node (lf 14966595743) (lf 7315496973) (lf 69826572574827) (lf 126454038577176)) (node (lf 1400875) (lf 119311441764553) (lf 25502392412) (lf 116560447045686)) (node (lf 105015642742935) (lf 1585320401457348688) (lf 3359035) (lf 123158724870216)))) (node (node (node (node (lf 4630814725) (lf 16644694136) (lf 4630814725) (lf 4630814725)) (lf 2072769) (lf 1876069) (lf 3539273)) (node (lf 1286297) (lf 8412670172895966150788) (lf 9150666052579047833768) (lf 12214919222)) (node (lf 106113677893777) (lf 101553310987325458780586000) (lf 13577312604388730732592) (lf 16107405424)) (node (lf 7449485359) (lf 14967087323) (lf 3195139) (lf 131953878499386))) (node (node (node (lf 40133852274697) (lf 131955757547606) (lf 40133852274697) (lf 40133852274697)) (lf 106115691405495) (lf 1071984270166999238) (lf 3277151)) (node (lf 100615985504407) (lf 12101532530700077006856) (lf 59930565189677) (lf 15033491552)) (node (lf 24741763391493) (lf 14430134419) (lf 991335) (lf 125355600674856)) (node (lf 35737416622121) (lf 139103322218715) (lf 3293455) (lf 138551351017536))) (node (node (node (lf 647199) (lf 136354877866086) (lf 647199) (lf 647199)) (lf 1441187619047604256) (lf 66528037642341) (lf 3342703)) (node (lf 50029859659795) (lf 1794255) (lf 139104396091621) (lf 100065759117336)) (node (lf 57727649128457) (lf 1540282755446259734) (lf 17114833147) (lf 126455380754476)) (node (lf 97318390276241) (lf 69825498701855) (lf 3326247) (lf 16107044931))) (node (node (lf 5436088337) (lf 55531042054213) (lf 132506789404841) (lf 3375485)) (node (lf 14966579351) (lf 15906480325) (lf 110621361578709332299202606) (lf 139648178307096)) (node (lf 129204227498147) (lf 123709622509721) (lf 139105000063196) (lf 126456051843126)) (node (lf 12282282134) (lf 123710025212121) (lf 3375425) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27e629e896093ef15044fac5430ef127be273852e93cf279c4f7429f84e60a7a4f9c47d0a0e14c2488c3e706f624442ca49f1862a0c44222490583fa07ec05f890493df14c4299830109520ba24aec53d12b927b6121824100ed27ae01a8037088927a629b8590915f1cc4457870093cb279423884590e81279e139827505892796399845b0ff5236e0f388da895b165c2ca8315095a07ec0a9851093c7094c12a807687af0b741eb49e1862a0c3c29849df8dee275c37446718ce219cc342857693bb1334264885493b70c6c28f49d9882210fa1ecc48908550f561ec82db07a9011e023817093af054c4a549d58822273a4e9c04b02e5166e33d859b0005183e335860e93a319c43398662939f141c21f49cd90c615343c349cb908a153c3c349c9892a1572314c62905a9271e069895104cd24fe228893f138b260421249c387860ea24e0c047100526fe22f84c3137b24e42a9491d937224742bb49bb84fe0d2c470842293730ed41a449b7892626d61c7855c936702d40588886936309fc21149af923a0d224d6c37d0ab126ae2ba88b70a3d26a60a688c6934f193c21148e78ae6193e473864e8ba3130c2ba45cb8ce6172a2d7c5af0ba126960e588ea8b7316e403149a3906e02a439245e5890215522d5c5ab0bc92686190899f80c618ac33d85b6933b054c0fd48eb91d6154a4cdc88902d1178e33985e2915722ac218499988e610b24cbc8eb124126560b4899384ca222644485e293230c6c08682bf04ca263e44486188c970c6c1fe45a98b52192a4c6c0c303fd262e2af897e8c4b189416a49898cde154a4c3c4490aa5192e3258426930b027c39249838a962112317c5e50cce1732309c6130c5d260646b85e092ff089c392497d898a108a4bdc27f084d25e6060837092ef09fc230842892eb04340674973898a10924b8c27f069525be06081fc92db0e142ac496b871e234a4b4c04101a9259e23c842c81b303640b64965829a07ea4b1c293086125862a1878692bf04fc0b4495d8a7e218a4acc0410aa62564068495b8aa6033c4acc6770b9f191c2e743c98a6a104c1e4857e92af0a44217495583fe07ec057822d12a7033c12f89519112172a49bc93702e210b421782ff00460a624a7c46f06360af24a6c0c103fd252e20882a908ee110a4a4c1cb099225124a3c47902dd251611789438aea250644d8260927f11440a4816282cb052422e8164927b121c2ab493b821a23042ba459d8246079c135407f80fe058c0b481a300c616dc2ce85d70c560444020831e8bf3018c11e85bd0cb617e249cc5f30ae924de14a842e926b141c29881dd04920fa42cb49338a0a136429543e387c60cf41b64931817e01da497c10304c524b611b82609257076c03b4929925624a438f492b8aa6112422f846d08a611ac38d87010e3a1c3c20885410a861c5c38282a902a6110a494c55312521c3c224853d0a7e15042a187250e3a1c5c3828507055210fc222841102a61c6c23387009253154c224847108ca1164380871b0e3a104429e85430e4a1c14493c50702a611020f6c5350b2507760f681dd00ed249619980768c43167431082d492470304476412d83a20c7428f412b8256019c096492188e2154a48fc50b03b614c248ec6850c6319cc318434d87620d3248dc6ef123302a436c4917882a10b2311c62305a924562d4862f0695244e1f38594922314dc1b745638ac615a4437490f849a07f2486c4991205242e380809f0db524262498554920f091c1248076920b054403b4903872a1572480c411085523fe29f85410e820aa439d48fd882210ba47dc4df085923e625b83ab0afd23de12a81fc91eb14fc2a086f705521bc2479c50b00ed23c62af857e8b5716ac33a48ef8ad20842476c2a906e123ae445826691d313342ba48e78cce1a1a472c14d03fd238e122859291c3193c333863291bf0544120820081eb06ac07a807691bb18bc341866091b7076403b48d98a3e10a433088d78d06192a46ac88b04c9174e33e85d28bdb1a0c2f648bb917618ba450c8a10c95234e246855a8f9b1f3400a438b872a0e2c41948d18d6e201c03b464d8ce619323c6c78d0d460052467c39507062102466c4750aa9232e1bc855889f713ec27a88c980c60b542dc867d0c45231e0fd81ff01fa0322462c4870aa9230e23a85569183226c13348bf8c0e19163238644917b0fe4340c68111771a0c32148b9866e0dc245bc8990cc122d633986709167104423c84409163043413248af87960f0417448ad866e0db2309c6830b9100e601c80d28b83184c2d3c0630b4e1702455c27b069522a6271842c914f0e143fa4635821a098a2d6c5ad0c6922964478732913f043444f48a39136098a450c6830c01227e131889d8aee226e30088998d061a0244bc54b0fe922561c6855891270cd4205489181521c3a2fac68d0be9021e24581eb02ea021c299488f892a155a446c263111719c4444c6730c05221e00180630b3e19f42dc45a3800616862d185a0910b199c3274883867a0dd2304c5af0c112206341862e87930efc1e482e890ff019c034825690fb0eac1a4487b8b5218bc1a443d785ce0f5a43cc33503d614c22d2c0030b4e16922f9c6810d0619ba0e9c06303a616dc33d85f290ef048408b807690eb11fc0a9817290e709fc1a342e585ca0052438c1cb04c1) (ReplayFast.packedGroup 6 0x235c2e585e314aa0104529898b0afe12dc52b8449072e123452cc7030faa1c6a529c5570ab215145298a57871e1c3a52ac167028a07fc05780d094a70e5c2408a518a8e20f2527c261045a08d40fd898b0e4a15fc2c98439036a12a42884a4d83f607fc07e8a4b812a032250bc1cf044e15641be83811492285c1334a49821a1c62523c2270e0929163ba8013001200443394a43839e043450882649483151c41f4a3f844e1c1a51ec881069d19a618d851d0cd216bc4b44a3b818a0fc41b64a39844e1c222d4c5a90c2d28de0d9815a946b104423a842c9467003c00380ac9423180c2e58a109463151c3bc4513887e110c0da851291b3071c262831b11b128be25b84f30a3128b62a586f694570c5c2054a298a8e1bc2513c27f0b5a194421345ad84fe16b41a54a21844e1b62098c13114421f92152c5bb0c220a92469c38111a525ee234897a8fcb1efc10e87e4929f00244a747d980121f62512c04108de05a2511c44908de10fc15487fe944304c411387e4943f004c00880090cd504c6098886b143b089c39045cd814e026c33d413182621e8c2e687650dfa08bc4ac854f1086180c2e58a1d07020df44008a11109d287611789590a9a218430088d7106a23342aa885908f612040a08867100225de26289768b9b173439148fd89021fa61c085548b9b029c41a822f0dfa1fa42a7854d108621841c0837d1002213c020810d0a9221bc47e899110ce11ec04d89690d06173420c85bf1152273c42c82a108d20aea4c8c041039e11bc4c848fd84f609fc42c847511f9051e0a382648fd308bc37e854f0a9a210c3f4886100821554466847b08922164433827f039e264442784090a920f9c43748ef8a9e210a114c5bf0b9904c6098822911dd286e04d86669433152441348ef91de04c250bc6030b961c640868a1592d21c3a098c2270261284e23d8556942304344b449e78c06172c4b449c3855210fc4d9c53906d925ce020846f039e25dc4c0816892b3070c130413183e604c24a7c01300221e32477c2250e451fb600980110c8d1fa62aa822510c2120440047cd8082253a353c0130d4d04c638087050f9a1b6409887e58e461f8610f870882631c8409883810fbb153c38b41318a9e1c5c1be8719021a04c23ecc013002219ea3eac14108491f460a0893e8f9b156439047c9838e147a3e3c51f0bc6198a2e0c3090b820a9a3e2c14112e51f0e0e5851e8f5311d4208876f885e10b417f8298826304c4117874d0f1e070c398c04104ce051e4a880d48263098c2ff86010c0603d42e580cf01aa00ec020803d0f861fbc3a9878f0d9626cc0a3813b02f604c2386c47b0aa91b9e0a081688d9705e410346bf8a1a10fa35dc84708ce1cf2359c335081d07060e084bb11911ac6209853a8d5b093447746ab80860232354c73f09861d0a353c0110ccd01fe076807e8d3311c44ac40158d960052346c6bf0d191a0e36986828cfb1a4433e467b8d9e19ea339c69f0ce519ae353866a8ccf1adc3e646658d76199a32ac6c70cc9191e34a86548c831b0c32346278dae1902311c6990c4d186e35786228ac315844e142e98d660ba22fec6b10c35009e01385fc84eb00dc13a426d8d5609b2157c311055d0aae18882aa855b0c44156461d8d661872153c309054d0a9618482a4854f09c415342a584e20a92174c6ad05d1004e00982e880130024174401180220ba200ac7e100291a363ea80148d071fa400a467d8dce005233dc7e5002919ce3b780148cd71ea400a46678fa20052332c7dd0029195638680148c8f1f6400a46418fda0052313c7310029188e3e280148c3b1f2400a461b8f8e00522fec6a900290b8e171801484eb09d400a426d84da005213bc27700290b6616c801484e709cc00a427984f200522fdc5fd0bf5177e2fe85de8bb317f42ec42d58c820b52031c64100c5177633585dc8c2319ac308460b8cfa188a001c67d000516ce33e85b28b6f19ec2db45e98c1617a22f8c60b0be11866339861882631a0c09840938d06024a2edc6470c39170e33386648b7f199c30d44a78d1a195425342d58c4e0b52098c5db0261024e2e1809280c716fc03145b78b6e018a2ddc5bb00c501fe183807e93c327844f349b3805626ca49bc009126d0f2613c83c8915f1cdc45749c38672270a27fc30d09fd052e016814a86430c1c190428984de0a22280c30d0a010f8618583e0850f09bc14342a7805e0a9a152c02f05490c7e183831e86470c1c19140bb805602ea2cfc24d0b3d0a66139829880a300c4028404f8062013a064c0330191031e01980c682b700d40ad4511862a14420acc03502b10fc618983f0868709dc1a1429784e60a5a14dc27305350a76139829c8a270c54289441d84f210721f9c31307e50fbe18983ee855f09d415742ab84ea0aaa156c2750559014e0188052941f09141354a0d87ce1022505c2a9087d16f62de80628b3f15a42cc40038b3e000a2fbc04302d903d634685f68113022407a4a09882a04e2503c535088128161f385d5865e0dec20341d783ca075c03b417f82fe04e22d0c0e1000616842ea4a03818a07f24d7c9af0aed280603b81f9806600d40fc45f38be615ca17dc2fb060214ba219c4e3086527fe283852c8baf018c2db867b0bad27f6286859293f711b439d465b85520dca2dec65b0b7907b628381ed139d)) (q (ReplayFast.packedGroup 6 0x141c2e244a391020d2c13f87ef0a820cbc251880880030edc1da82d1094a12f407a800095830edc1d883b5096e203456884bd108e2afc56145d38ba6130c3db84b70aa619bc4408ac10e112b962a9866f113215d40474ae38386293a570c1bf0472098256fc41902aa1102144c04105112b762a18768884f086c36e414391ae0a140a1842695b710545474ad98a7a1bfa56bc55315ab21ec3374ad38a7a1f02568c6bd0fa62322567c1cd159b042c1334acb84461c92564c71f04461d822e0c71904461d72000ca9314ae15042a1853f040e0d2c11985b700021704315804106460af2563c5430eed2b1610e821b0e05235601d8a7f11a92b0e38c809b014e1a32560c09b014e19ac55fc41511552af61db84c70ae52ab6183830b07ed257e2a1877291ab188430688d4803f007c1444955860e0c3428b48d585120d2a3f2c41108ee10b2360c5d30aa619bc38a88990aea132432bc2230eb1174e0e785530cae23ac33c866f0cea042c30485af110222642e18a170aea15dc26384bb07622a1c2ddca5714fe23221ddc7550d361d44464420d90221f5c36088c8811f023c4aa4131867a14ea047c131077608341dd808f0fc90bde01d895e82ef042c2dd40e994ba034a047c1310776023c37e85530cf21e8c2d786090cda03d417b80e90466041455e853d12d2256c0dd886f100203bc0bb44a387ce102a0bbc6d3104614fc43089f3066605dc03b42f782620eec41a808f0dfa154c25187a2831b04ec0bd818f031a0bdc02a44a38cde220433c85af0da6208c29e85410a8614fc178886f10861e144308507094625a4086884f0b8b0f9c44989e30b2d128e4378507108619e42d78a930a2a19bc44088210da2200423e82a9087e14d42c883e7109e043453585d2811f14f437e87a310ce21bc2a986790b5e2a4c0e786570cea170c2f488210da21504421808f109e0f9c2058409062e0dec28e851f1002128c0208aad02cd023e36888210a861e142a986790a7e21842a085af1526073c39186570c1204342e2897511aa16f4057822d0b8e080c05d8155011e2ad60538682841b119c42c845b10c21044236886708e220042248ab5139e0aa40dcc541108504be0b4812f02cd05de36988230a7a150c29f820d10de1e14430817713c6142c0ab81b8957b08cc08282648b8b04342e24abb8296059a52eca5d02cd2ae60c78191027e015255bc0d10122082a55ac53d10dd2ace2a18784956309140fd4aaf848a07f2556c1a500c6197429f8500863f267c18f4aab9046004c00480110d050eee1dd8a60955314f441b4aa78c7e180a353c8070d4d0eee5108131077628fa552c53d13150eee29e83ba954707140b44aa18652102a52cc81b00260024008801487770eec52c4a9f86f6283254ec32f081529664c5857f044e29642338a9b8e3e137c38d4a59931615fc2a9866f11ae12dc11382250e3e137c52c43bb8a7a0eea54bc10d11d50eee236821f044a2a6454b8a3908da154c33788810cf216bc54983ba952f089c1fa8a9714712a660e381cf0e9d2a5e52488ea952b14f43d2413d827a1092083c10701e2256a549c03d02160352548c12f02952a3e04d80a70cf92a3611a895895170eb41fc4a89805600a406943bb88da073c2a986750b86195c1dd8a87860e0c3428e46578466041446a463b85de0bb41a744d5844a089c38143bb88da154c33c85af14ae19d42e185e90c1219b407a81cf0a7e0d241a582f1150a09840e782310b6e018c31d86570cba0eec169839d0a02082c28c851d00fe10840c584d4950b11b40e788ea9507183c14448d588da073c46a85528c7f22d42a945d38cf219dc30486450ba60f862db85bd0c5618fc19083e107f52a0613b82790a75174e0df85c58462099200fc03b003e05a2178c34905e20d2a070c091017617142e980e094ff09bc1a54a79820a08cc131400194ae16dc2de860d0b8e0a24000803b0176034250bc1bf04620982098c13112ab25543a346238e6e188a4aac2270e01188e00480130022188a098c131142e20d437e886b12aa219c53787bf14fa20042ab8559090e11ec42c886114f22456086827f0082035448a85c893cf04344f3826294fb124c2ab4a7b94e621ba4aac7850dfa20d42ab8559089229bc3df81cf12aa20040208a530c6e25c442c88c310c2284453cc84f06fa29de2a588429423073c0868a1104cd25561c7848d109e255442c4a7582b6003c0644a738a8e210a4aac7bf039e043413386030bc6118c4aa814502c605043b282230e4529c61c785e494df0874391497b91ae25ea536c54510c1285e50b8a1c94d70eb41a443d985160f62534c28b08ee10aa533c37b06d929962a3884094c717343904a17942e2982353c0090d4d2986113871494bf064c0c7805502fa18842d84a5d828a02bc1014a1f8f5e287a3f6c0090fd9295e015802901a128ee51d8370942f04c450b8a57147116a62d482ba94b7235c30b4a579442291c2ac855714ae08941138a5d071e296c38f848708921c0c387871b008209fc0a08a530ca6109a52ec39709261c7a52bc5590aae0df41c08225044e292452b8a5b83861c0a52bc44904ce180c2e585e314aa01043874a178262285c51cc21f1471294e2f485af14a9285e50b8a3e949f04341334a179442291c50b81cf0a2a089411385590aae112452786010c06) (q (ReplayFast.packedGroup 6 0x286e2a7876891c3108c47083468f1b0274055878c941b0e1c2ac49f98abe14ea4f7ca3703f927ae0b485e70bc6173c30180d304be02bc05c822d03fa1da24f2c1cf14492226444816693731044221499b9336099a4d3c10904c5267e24c855a927f170c30248ad86f222b249ac1b3036a164a0d7c27f08d221cc4708428830706bc0998182925707ac49549318aaa11ec24982ac923b1844312429b804a0a6a47ac9ed03f607f40ab8930897f12fc3ea4887816e02cc44348f38282071c262893e83cb079419689ee915323042bd44a58f2a22a4252879891db15d445b8518894b12943cd84750f3a26b446ac54b0f2d129622488ab094a1e3a455c38f0ab122a63ca810d076a073c50882670f1e180424688990f36130c2bd489f8a9a1da243dc6c3099a1e9e44286870ae9002626180088dcb0ed42bb86850d8f18c443946c3899a1f52360c443087e06d40ac469586fa1552309c34b0c260342347c3b10d1e15da339c37d141918f626481c713550b4e38e80a705a5176638280a70ce5174e061833f11d913ee2df8632863b147c28c831d063213ea1a0c3b5068117162618463008209fc1da831b0ae60afc30c8684894b130c219c27f07c7269c2ba439d876a227a1a0c10d039e23042bb4009839e24ea000c0010892119c238845b08da00243cd879d0f3e1e3c54a8411139e0aa40014291868214ea00fc8990aed0026000846d08b611c423384490d820004236845b08e2119c224863d011e0004236845b08e2119c224801f0012087438c871f0e361a54389870f0e3a0cbc49a80108013023c000844908ce11c422d846d003e1b0c25280090ba5004629e854112ba27e436b882710062114208832f06f6252c1548155087e0b241f182c50a06008c139828b0021002622d8471052211242a0839d077200244f28a9f1079002620885070bb2273c4f58adf09c2135c18885c50fea2a741f28011001209d2148c449115210cc20884150826279442486c7102e0a441458a9d04e60f9400844a58892119c238845b08da1b0c00f84a48d87007c3fe884b0a7a21a454f84a38a8220fa00fc3b50a7a15dc2a08685116a24a410e801f0f6e1eac3dc87bb09461f0200fc3b50aee1a243228aad0d0a18c434585af0c12285c00f46c1905a20c441784110fe614f441b89cf0a820aa441445d38a7a15042e942c1858214aa1cec54313ee1dfc1ce87708d4b0ed4348c5730d1f1a1431883468c7b1bd437486f70df2104431e4659845a165a31ecad911ea273a2ecc4110a0e1104295852d066a06a40f745d390a2200c422832f06f6103a252c5430a8214f440986c310a61aec42d883b094a1df22d2c3b51239134e34286311371128e1ce87b2803f2b3c53c810d003e2a244cf43e1838624ea1dcc8390fee21241cec2a913a90b4e38e809b0ca9082e20888a8803f04341da83fd068e0bb419040018002007c0c6c21d0e0d007e00086e10f2a154c33c86090f122b3c3378899110217a43c8878b0d42023c2bb857507620edc38382230e9a070c26084cd11d6098431081050c1a23240d181670082007c1a5418b8f36252c3c741138cde03ae1da887a800715043cb4001811e0004001821d0db1024e2a186de80071bbc37185530cde22642bb83b707620ed436c8575110219e42f486090cda03d404986f9000603ac37586e50de6285c34788c900f20734133826100fa08b411a81670dfe0514089822f0dbd044e37686910406150437885c5018a23ca075c23301d6098a001c4b70dde12f40014093896e1b644df80038dea2b6c45540018002000c031c21d0e29000e000808f0f621b043d888310aa619e43048a790d6a20145678a170b6e16c433788990aea15dc17a85b90bd217c433680f50f96044c03184c103862324133839d05ee024c0c680028127024c10580cd031605a20d2c0a71435018e3d885530cf2182453c86b5100a2b3c50b80630cb20bd426982d30a7a1ad440285530cf218245678a79142e16f431e86770c8a16bc1dc88050d6a043406a80410a820f82089c6b5100a0bd43e584bd11920ebc41586b7100e14f42a085430a7e20dc4148777094a20ba000c08f000226f42d285530cde22041a485d30aa626f425b825b0cee176c1da83b1076e2b14260811310321c4425188108227154c337888114fe19e42d78a570bd219b407a8112833f06940cf81628ba726f42668ac48b4b132456240018aa619bc44c808f000215da0e2c5050aca1642000c08f15ca174c25b85530cde220433c85af0bd219b407a83b507620edc00084cd09822b443d687a70d4a044e31485d9022600f40e2812f02d2062c09f8ab70b49176646a80ed01d703ac10441138c52176408988d581aa25a446a4ad18aa619dc2ed866f110219e42d78609159e285c53c820d0b76206438884a38946026c05385fc89470c241838415086210b413d848905721fba000c08f15ca128c56985530cda2b9c33c85af0cde220433b85db0ba6182450b800115a12b9e29e882495a3154c33c860914f2285c56783b7076219bc44085af0b75128e0478ae509462b0638482230e9d128e2a9866d0cde220433c8609159e285c53c8ac1076e0ec42e986770bb616bc00084a2957f1a4c38588c8894712dc2a9866f110219e42d785bb10321c44251820d0136029c55f85fc8947154c251866e894b) (ReplayFast.packedGroup 6 0x18be02081670c5e03425abc15503f5258e274896296ab1cf40e7884a96a714545a884610e7d2cde59b873a96a32d44231846f0ff12d4642a84690ff92cde2a38748947b09fc3738a3d0bc117ce2f985528a5b11b4326842489e309fc27842fd8a620bf42964b05855a0dd22ebc4cd166d171e44c85728b7b135c216456f81521dda05dc5bd0b8e02ea0d8cb4b03f604e40d8825885c72a0417282e30add0566222843f0a6a10644718b0502b104462eb8110967308543914b0390862afe2a787848dcf11a437348d98a9a1e12198c539085501a6034833089e3050446c44eb8ad215942b3879283a313ac16e84f0838307440e04331806e0cc218eca87063919a6237866891b311bc46c4887889e2ce227bc30d09ed166e015888684df09bc2cd4a238e222afa49bc46d1445011e023893692470e0c49149a9801a26a2498c037126117de0ef85f6951f113c4d8499988222662534c41114d10f6627083d8944f11f458141a5815206924a7c09f151d1afe20b86be8f271e4c4a747d9903e1f62161c03705850abe01b82ae855b00dc15647a1831a1e824dcc44f144d0f5e51e8616845308a406943318a220ab4198840d080e04841eb423f82a626e20f3c23f03f500c601881e703b22d42023c491008d00c60a98485006126e623c89b8918f2cd44634513882210fc28984a914690aae01b82aa96a327b45018076809f1fb402781708497054412581fa9353003c4d444a58fda12925a7c33f01860dd25a6c919076a1bba252c4a502e12d2e0ff80fd03f52d260558646968f15a41268592968b026c053861c87a7157c2ca8591036e144416e82e7095215fc11383d296870d0c29d4b4181fe292a59fc3630b212cf61e083a896770274055867c96730ed459bc8e713612cd6019803503fd2cce054871a8d5b025c35641f182de1fb40f84b3182a2094c0fd4b2f81521c7a0b9c15303fd03e62648574812f025c07c4031806207ec0b9804b13d922de45b8572965b029c3844b2b814e19aa594c2230e29195e32b8714964f2a3c36c4b258e461b4c04d80a713521a0a35bc7150d6e026c4d481a496371ec40e587588f4f130c3d38b1a96470d6c04e827296431ed410e8718963f19ac04d8708806300c401a8172963b091c28585929637130c225842496330c541898590962f1ec458ac0a90e11134e1da84d30ae52c4e10e871a962302a43824b0f809605d207cc0f901912c361f285670b290a7e0aa81fe80a3014406e402180420372011c023053d1fb60b7808502e10b0e16182aa8e271c4c3f643f791760fda585c81f09ca13643ec41318ace04c24f4c31106260c544f4837491070b8c33282750066220a584c4bd0ae92c1e0f381d913da01dc100c0bf0401166e2cd860d050d2c1628782470b25082e0c685530f41047e239820a822b047c08a4b038a06105c5054b018a06105c220479b831a1e84224853f0a82150c29e879d0f2e1da43d2818b0f3e141c58084110f361194233878f0e560aa40a98444960311240c687a1141611043c7815308e21caa0c5c18d0f4211b40c581530e55062e0c687a108d6117c0c54115822a01da492c9f3113e249257fc10312b5275623989d495fb0f9c2c8489f8a0e16440808592831b06343958a9f113e1e7257dc4c10ae92be6086826715d303ac30045c5876a15da252c021009d06360c687690a9e1e5c44f879d135a1e6447e878f0ab20de43ca8557113e1e742528a3f0f4611ec23a879f0b8a1e6a569c47b139d296e1f3836d06e614dc19f80c701fa165250dc10d076a0fe24e7c50703da273c2228419036605624f5c33706f22b7a4ddc3790aa923563018260913f063444f478d8902240a3c4c42314b60ae2370c48f0ab51a8e241855a875f0ebc2bb44fb8aee15d417a83af0c49129637084a512da1e5a252c18d1435043e0e6810f04cd06362ab8559031a11ec3ce86a30aae063423d879d127a1e6c249878f111e1cac2ac8449008212943cc89ad070e1e5c3ca82a304fe0aec27d834a894b12943c4818d127a1e6c2ab847b0f3a124c3c7888f0e5611242ac8a3f0f46152c3cb83790f2a0ed44398633110a1b0c10d874c894b06342ac84a50f2a22541c386e113d62baa252c18d0aae11ec3ce8559094a1a8e46a86e0894b063449e879b0aae124c3c7827f094a18de31b834a894b0634447872b0aae124c3c780410892294c0e18aea831b1e7c57484a5031a1e22252cad30dc21a8c3958557147e1e8c12d822b01521292351c55709321e3c11d879b147e1e8c26184490d4626ec3ca45ad8b5a1942351c89511961a8c3c6809d135124261c4890895ef09140ee852315eb165c07f88f68477123c2ab4239847208ec4644af3893213f2578c4bb0ae907060e0857489fb0e242ad44f789fa13dc46448bd917a15da2c2c3b5073a15dc34486450b0a0fe2352c4c304fe1a92577c381133d2bb622a82a305791a062b9868107ed2bae3a68ae984461c1a572c4f911d92b7e1b8836d01fe025406345b18b6e16c402a43fb86360fea56dc367088522ee45d834695b30cdc1ad4ad3813e1c1a568c4170a7527ae3cc88cb0f2e04342ac888f0aae0e243958449090e1e3c02081c30f3605044f54ab789261fa254fc4830aad2a7645f8264952b0c6c237851c94ff131428c4a578712179246ac38511a9271602089c502d1)))) (q (q (ReplayFast.packedGroup 6 0x1662022c4b713c61fd201ac0c10552248c2e984771296196c35f833d006a055c0aa83ed04ee01dc02287d086670ccc4f94b7184d607741f6859691ef02fc47b475782a61d5a52fc3b114bd27f62b289fc8247048c08c807696df18741354a41948221a2536ca6d10dd2db6428854710712dae2b383eb0b21137627484dd0fb12da6187867c8c831f4418780130c812d9e2af859296b7167c43a4b4583be05b254ac1550885294603b857d14050f4659a857d07a128b651686f094632cd42be81fb03fa055c05f8076939b073c54a49cb939a15142a4877e92f3272c2a48a30929b1bfc2a486de8907120c24c82ac8877253421d8978945328a437f486390c615145284b198dfe151437b4a078a0e11fc5034b0788fe141c2224a07940e2bf220bc50d082e111a57bc24d1225038607780e095cb2b9429f854110792b96420854b10bd0b7e2b286b085af0d1416b82de95b70a4c217433f867e14ea500c56514012a9e187801494cf1f4418780130cc91a3618787d100261a3250cc47108ce1fe2149c29505260ba4187801304e5280628688e293e30aa4283847d02b127b628287d891ff150439d88ff14cd278e41e883f13770cbc4c0493f927e20ba4c1c155118d2606283847d0a550ee623683b9109524fe4148831125b0aa44ea492b8026186a492c85b002221a21b8c033006e0dc2483c57d0b2a164c1f6850b00ed01a60348076920b09142ca836503f91fc63f887f706fa203a47ac22d0b29236e1d588da90c7260c43148db896e23c21cdc39b14bd23660e58a4e90ef152c41447f187020e3c3f848278a0e1102411c8d910c1207e3bb854d105d1f562b28aaa8f5f1f543d7481b8a961ee240bc7171027152c38e480f912e1fea227c80f0e66113c3a0480f88d211443fd480b90ba152c41f48078e82152c39d47f19092152c41c47d58a9a01aa3d7cb5b0efd1e4e3ad854b0ebd01ae2a58778806301ac018477580d6236a3abc06b160d1cde03589248c3b01ac57b411580d604522fbc06b11e9167e035892a802701ac009458780d627b2044c06b011115f603589e2883f01ac48343d180d624121e7c06b1401075e03581d683bb01ac0ee43c980d60f2203bc06b00ed0c9e035887685971c142a6871c851b1f743824045808a0a3419382ca879b17dc09c867a808f11e4023435b804a0d6a027c3c3079a1f62023c411008e013a1e2c3a30a750d8656d81fe862b118c2124313898a118c3ea431193022792170c86b109e0df442142df906a1c8c1e783c515550b5e1e883c3079a1c4a073c85f092a2172035c57d103e01ac2a28549102e206c3ba407586c20992035c06b083e208a039c22f04c101ae035880b0f5d01ae03580730eae072c16b87750b0e204c26185750d161824170407381ce0b7c40f82d70eea096c188807500e60c4c18a821304ae167c40b8483087e14d42cc8a188b3f0b5c4dd458781ce08ec2c382d70ee90b8649682611632209a073c0e70e6d0b7e5b382d780d60b5c22482df102e114c2ab881e85bf039c39b815313e10b5e17082df05ae18743c9859f102e206c5b4459f80d60b8416f82d70c3a1e4c10987570992072c18a83130b3e2b9441346698396078a30ec2050fe2204c073873705be0b8416b861d029a2d14389461d80ea0b840ff80950cd2088c0538185141218723f8c06b098615d4342864d01ce1cdc49f88170896108c29f881f154e201c13f87f1093226d42d2880e954f039c39b8311062622b4052809d015626a430e493f80d6206c4df881e9037039c39b8153090627c23e8c0a70e25039e07387d08ddb073c13042ef85de2322334c2d705be0b843894649954e09822c3c543103d0c3e04d871283c7132447640e785be0b8416b87130ab2027c2ab81e301ce203c18780a9072d0c3e035880b0f5e073c18983150ab20e041c287f10dda11bc0208a43021a08b43348597104e08dc2c387750c920fea073c0e5061e0c4c073840a90170b7c17082d7043a1c4a0f1c3810902078c405464994a6192228ec103011d0d8649f851c83c7152c40b406b8fa2206c18a830f06c214ac23d881700d6208c5b78b6a80d72db440987d110360c54187836100d61ebc295852f03c61d5c24a8737089221ea035c7d106c2206c187831500d61254295406b861e0d8418a881b0a5e01ac03a825b16ee07ba5b6c36110360c3c18a87d1090e14aa58cc31305ae0c545b849e9817a07fa4d9c9b3088d0d861b087d1903e15f61888313062a14f429f85430a82209c40b87751016165c58c89e90a6a07dc223441f96de209a1b0c81b06c224f4409436196da057425b881b05be01d403982e105ae107c5bb84ef0aae11ec5b787d10ab2085c10f857d04b207f40fd815b001e04d429d836106a20d0a3e8c47b102e1d5c3e881c3043e1eba3e8c7750fa21d5a5bcc8e7151d2db65b68b7785be0b8416b82230e252dd6122859696db2db439b4b73839223225b6c81b16e6207c5b68813062214f441389d50a7e205a5b6c2e105ae107c27782df05c20b5c5b64b73911e206a5b8c22d045e13ac2cc4b6f8abe2c625b6c2270e252dae2a2882696d3207c5b383150626167c413853d103d2d9e2a18774937715343ba44fd937613f41554b65871e0df41554b63876a22a25b0c0f1019d2d7e1da857296bb0ed42e34b5b8a9e20f25acc4c30ef9) (ReplayFast.packedGroup 6 0xc44418874310ba2f444334311841e1fcc41a882d0e72130c188831488b316045c0820f1481113620985bc856b13140a086010c06181446b85e30b8610a40b482b50a3d024622680a501222e44226445188a221ea226c09112350a7e22c844d0ff102462c085450a92024429686fa812315242a38545041e16040488b35053e284c58c896d10c50a7e37c883f053e2172077c5df0cbd02464a68783139625e43c083850e1900ae07780910055107643884d4841f14f41074137896204dc20e42a58a921e0a107c2a5143a083a152c2a5041e1514113871d153e1c024b9ca9f10c50a9610782a50a92291a152c20f044e14f415287208edf0aa41bd89b281d30104074462f828225ca074c1f301d22aec2ee81768c4f1f440098a808b07278c3b742a583e60a940e7820f0b0215442a28547042e1e8411a86270b0626b447e862f0fee043445885ff0c0e03d43228a8b0cd3082407089528c5f083c2a882170f4208d433445838b020a9410785450aa2085c3d082350b06189e0e78863135a212452188b10ff6180446988d710a60c4c112875e8b07032c4c1862716f9083e29e85490b02160c4e58783041e2a7c394420f8b06152429e87830b02272c3c281cf0c5e083c1308601113215d42e884b7146a1df2317c5830a92085438245838a7a160c43587210c5e1e8411a894111f7088c3b1462f8b0614f4435862f12822dca317c53d17a9160e28a85470b0618bc54f873b0e8e23f446186a88c5f160c2a2858114da218c3a08aef0ff60f8c11d88528b0714f447d85830f4208d431788fd0cd21c3c400822312821d4a334c2a508de010430a462f8a7a1e8411a85470b02210c5be894104461d6a2c1c2150b061c8c4a08b648b0723ec2c082a50a2a2a7447e81cf02ba08b40fe81fb015e030c0a281550b06029c13a861b170e18ba2c1c8fb0b022a7447e85830e461c3c237866916cb084c3814a9d842a2df247dc5450b022f1453642a591f614f42a485450b0214b447d8549153a23ec2a28581054923ee51088fb0a7a1bf43d082350db2250411186dc91f7085436c452d8706217c5cc8782854b2cd404f8b7d0e3a0a7e0608385053e156c5de82a48877073c5c2431f837a23ea14dc307053500a6261852c803300a400c429b80520c7a03dc3790535006603d8018854b0e1421d400182ba0002017c02f0549258e20a896292632d944984bd98df611b436d418b83161e72016c029005a1a5c0e7846d02cd2f5e01980c500ed275e42c89d7100125060e5894101f12f56390823515c308543d0407d805201f2252c48f0949267e25b852a92f70e3c4cf45b9820a16e21e4c3c90b022f34113892b8a8a1c72360c30f0fa224aa31bc97b0bc1187e0e18a530c6d18560e784df97a609821e4c48709be0f24216459b8d820df446642e18aae0b84243885885c309fc23480410aa20fd450988610ab21c8c170822305461d9415d81c305ef294c30f412f8bd2070c17b86090b5e17a4567812f0b360342177c0410bfe185433f8acf14f22b8415f857716120bba5e9ca550c0505de0828176957704bc55d4ab5956a1c8a10cc2190ec929562e585e314a928be51a8a2f08812f462c08bcd14e221543fe8b5104fe193c5644bcf8d161a1434385e90c62170c0b3863b0a3d2f364668b650a2518ee014863b063d2f2e0208166863f00f4020831e97931c041118726978f088c38e403f821600fc4e34bc58e3a0854111818d0ebe08d444dc959113603e2587c4970b3e2c3c0a8816e961f125c2cf8b0f00ed0abe15782c6978705345314bc18136029c1714b5384461c7a354c7330e861cfc3548b5308652e365c686fa87c709fc261846107c52efe47484cd0d0a19345474a7f839629fa327c8e9099a05043274bbd8146026413b4bbb813e1c6a5dcc3b10aed2ede39582150e012ed610982150e0526be1d889ae976709fc42345b9821616e25d8c2230e312ebe48b8ac2975b085438c40bb8b9625d2015c02b01752eae243877c96e72dcc3b14ba792ca298a55ac09b15692dce10c872093df1c843b182190f411a4613f8690819b03340b040158136029c00a4019803216c24c6c1c30dcd22fe45f8262812b02544f7898c91f72bec5b946e1807603521d9c3b306320ff21f8c15303e10f0e446892885b711fc47d429b974e2bbc45688b90dc203fc1f882db07860a6c56c4ba9813e1c0a5d3c4830ab51f0e23084c506361f0a5d2c70f15de1c5a5d1c0a3013e191a5d0c411141523ee20888fa87af118413f83d705711b0615586c0953b027c38243fb839e2a741fd4b9f92b21352360c47508221b0400387a8841f08dc11a8768836305344b284150362083c09c4b9d889205d25cdc54b0f652e66060829f17152e5e22886c295170f7454546658132028c3324b95813e1c2251bca3703fd2e4e04f87189723027c38a4b8f813e1c5a088c721071a1c5203ec07d02210a9618482a4971b027c3904b8b8132028c33d4b89815220ca327c64f0851144e23a8512970f11242898b52970b18241304585821a16125c1c153083206c254ac41915292e0641b8b7f8a8e20a24c1c00f13052df63928b7b8a8e1c5a313c09b014e189a5bbc09d01562a02313c6270a8e19921c1ca6510d900d61c1803496d319c42a949e3804a10ba491c7d100262da232dc5650ace004a1f6c50f04a6)) (q (ReplayFast.packedGroup 6 0xade00d82b689a313442bd42b7840a2edc10a871f111e1c8211ec22d0a250726420888f0e75006e5da822d07ba07240ce826711d618043018541110222642e585750b8a13442668afb1772156c27d80d50696189400d82b7150507265da83dd0392099c2a186010c06150444c85cb0aea17145dc8205045a156c27d84c10bf62d8411e41c9976a08141ee81c90a86152434585af15122d842fc45498aee156c11685410a91156e2b482150e4915261da851289f71f4c27d87ea8a27081410a80910e4a244c38c42d39202245c16944cb97722c2446483b7099615ea27dc9130f9d13e64d782f1119113de25881cf04ce180430188811132172c5dc8af1157a16ea258ca9312a22b3a22cc74b133a1d7a210c04b01190fee48b894e877f0efc4f043df892e14c21eec53d00f50f264ce882e87472e4437743838f3a267439540918f2e085438b407b81220e8c03d434d81560274107c14d0cf501ee04888330122151442f85490f0601ec107886508fa16041c182a9152a298a142c28506990d6e4d48a62812b003c04a427d959e2322132c539083214b211aca4d00e206cc0a3ca4b03f90246048822700f6051c1c0855b090224aa0a3c091044e2dea073c3810ab102460a3855900f60e0453980e701222dfc2c0858516d9051e03d8a570c6504b60a0842881cf22ac03d40e180820a9203dc0e1143a04b407380e10b02283403d8234825b039c070888f14c2083c2a28a9f10b9039e0a38235025a09941bc88c50122039c0658581135a09f44f582ad096218d430186050a92178c2e187710b7e1e0213ec37906b623341564265825a24f404880e1025a0f2407385810c160994418882b039e11bc18d84fb021a01d415084f90a2620ba132c20f044e1c7a096c12d028f173410787430a8a284c3a0412d828e04b407380e101220f7402085450a9209f40868a471426214c227822504c90f762a28a130ff50996509845904c909f65098848828f04b42c08314825b02440738657025a02a40a3870e825b2d44305812d10aa212c48a8830825b010410781cf105a1ad43e5882b1162043418d89910c0a26541fd807504fa10842e183df07ba04b427b4657935a08d2305c7f3041e1ff22e6c4230e7109c62a6885c846b02441388234828f02a40208a49028e073c38f426597a6099222cc1c30ebd08d60658235072e160422c870d10c50a960e189930dcd08d62c0831508b1076e15689ea81cf038411a82170f41038607382a501ce03840ed858104b606c453142ef8156027433d41db85de039c43581db0f4202443a287ff103a1b343f188330e4223ec11a8a8d0bfe180430180f51132172c2ba857715f60bd41d8860b12d21b2c2dc41db85de076a260c4d1098218a20edc1db01ce1d14070886b1066083c432820513de256430088990aea12dc2a2899910bd076e0ed82ef81ce0e8a11cc56b0d61076e07387ff012220cc435822d040a1d1402080e1103a1b343f1872113de070c0ed810b0b9a10542c18449135e084c3458afb0aea134411c42138b5e17a452e80d083b71cc43a240e181ce038432780e7054a039c107886510e2151442f815308fe21ec0ed816e81c3039c3a282a503e6039c32780e704261e8411a885710d602443ff804108d2207436687e304fe1a3c17780f510e20d7410480e10c25084e07382a50426039c42b80e710d61ffc438864f0496083c432887b0cae217a43dc17302a611fc3f68bd690e3039c5324657977e2dca2dec1410b79084e073874501ce1ffc42b82130c9f20cc1d1c0a90e410dc62db862b0645084e234886b04fe193c5b940e781ce08ec109837101221d1c59c87a1046a20044f3884e86e3084c2c089ad14f5084e109855886b70cdc1b888b9115a28ec061839f07462b641ad853b082a09ca109c65704251f362a688488d4715b4149465786f209c2319c0a9125516fe0e7841108ea01042378167028a28ba1f0c0a90e050d860208a548427039c11d8212846f085438a42138b7e039c04882130f4208d4319854907c2151c2a2820f073a20e44258849090e10442ac836102aa2b0a109c213046e18ce3f9882b13ce1ce230fc39d0ef508de1ce8bac842708b411b861f0fe620ac39c8777008207f40868213015e1d640e189c68c3f16145d645df876a22f22dfc0e7047624f42df820f0e8615145e8885c8b7f16042a28bcd105d16f60e1899a8a5b0d6c59144fb839e1f344c788b084e3151c13844bd813a2d22258c5490ef5108e054870081cf039c21185491621108e21188cb01cd108e2a280e70122032c055809d0152293432381550e390c46054871884e302a438b40e784e2039c048854506222a7c41743118a8a0c4454f8860862315142c28a9f109109c6073809104e220d4416873910560c4432b42718a92024413888590e8e1e14400804104fe11a439182230c3e1d92138c27101210f862c2877a84e309c439f87330dca1cf2138c2710b0a211a138c3e104e216143fb42718a8e1514020827f08d20d2c31986310b7e221434282bb084609c418482a7097a184427d8bb087c30f843a983110fed0f8613f84690c9e1b943ae4311899a0f82073c311111e0c442a2845906fa156c351882f041e039a188c0910b020c4418aca13135a218a188c311062a083c42a874302822b2218ac82d0e72050432b43118a8a) (q (ReplayFast.packedGroup 6 0xf2c194881d0d9a1f8c1a280cb0d1618241338103081e0e6457289f31302075c25b801d0ec510862cb840b0a160c9a1f6c4b70ace15943ec8329103a1b343f183e90b1214bc0eb81a90ec601dc26080790b4d0a260e188fa81d30fd409f808100361e84119823101a215942b3822d135a1f8c366881d0fb21d141f682eb08a203a403f828910bd03a600d87a1046208cc0688081135a1f8c366881d027e1d1411683ed0ace15943ec82eb04fa1c841e581cf07ce0fd422885750d161a1c30485af0b86099c081807f01d213cc515851a81d3217c0e7881d0d9a14d43b7893701d21ffa03fc231039e15d4345860904ce05dc2ee822f0466115c03f427d8bc2178c44c860317722bc413e43ed87ce07e42b285670fb221942cb85070a1609745eb872106e30c9c1e5889284bb0f9c29b8911160904fe116808112ca07f4057813f158603ac2e48974827f08b404081fd027e097428a8b3101960c8625682bd87d2292a12ec22d010225944d68a62827f26745d3888f135a202a02dc05b0119020600d87a1045e08cc11880d10aca159c3c18a450ee61a74175813f0ef604341da85770d161a24304864504ce0ff40dd8317010216dc315825d0e520d04571878106421d2c37284e70efa121c299425d845e04fc3bd83b50aee1a2c304888f0f0223643a582230e0904fe0688565045e159c52282eb0d3a1db43b98233046208b406583f5027e1ca41f68779057a042c1b8851304ba2ee457888c884bb08c40bb85dd04ba08bc119807f88421a2c2f484bb11da26ac5e784f5152201fa1b8c78112622b4c27c42bd8e521dcc27b872907ea0bac34e87730f0226dc49883290ee22b4c3bf845d05460af42ba84b70e621a743b687730376073429984cb17550af6020868b0d0a182430c8acf06e20af21f6c37d07ce1a5452d8597089224c421b84f30f020ab40e7896b16b223b209fc88f0476155c3c0877d09320f8c3b840d1803608b41ee813f01a21e941188233045e1e1c09dc3ed027615221f6c3dd0fd6209436a86790cde182444c8bb90aee0edc2fd823d95961d9a068c13f003608b427d823d046208cc1f6830b0b2a0f6c2cc880d0fa61af442585bb0a8203422ccc10d0bbd0c2e28a830b05da19bc44c8577076a150441c42ed8a820bb2185c51506ba0bb433c866f0c1222645dc8577076a0edc40687d30d7a17ec2e042ed8aa603442e2810d076a2be434586850d1222f42d786310c8a0c2c544834707fa0bb4159808113410fb62ec860b02160fb4251860f0aa611642a089fa87db182c08585d903f2032c1f383ed0b32183e3378899177215d45788abd0992288c11183ba8b3307e42a989290a7e1124236846b08b21d0439982a911fe029c04d8a9504ed116629f899d08b21f6c40a86c506090fb61a2871f0a7e166442e83ed0a1a0f041e58a5887db21744ce83ed0e860c9c000460b8bb2244c2a8854115ca20fc4ce8a850e7511660f9899d178e11622ecc5511226164c2838ae4847b006c11685d90f321e6c10586770c8a08f450d45d9845a04fc00d85d88317114c0c545d99226000a27dc22d0bb2182c11784fa8c17051c09f45d9827e17644fb45fb95f60c7c56688c88bb308b448945bb8cf219bc304889917722bc455e88c903822b320a3c01b15b904fe00d822d0f4208c4119822f028e0f7409f85498b4a214209fc3dd0f0e21b40fe80af0f4226b4422872504461d9c09f874903860f743f588250daa155c2ac8449071e200c020803f138e04bc2d3801d0d162ee4260413f827e1e1a0c8c0cb1495051e00d87a1045e08cc118822d068a032c0c881470a9216042c242b78b6a0d040e7880d0fa61af415b875c8b6b212c3b083b5113a2b8a2d1c5a50e7904fe04d813e8b0b07ec0fe85950b26155c2ac893501fe10e41cb83ef09260b9c288413f92ca04fa2c0c1fd0b2a156e1b285588a9308b41188233045e051c27dc77b021a0ed411e88bc828f032c48985950b260fa40a387790e0a13ec111874a8a271ca4224846f136a1dc227dc4fb0e521a743b687730386144c3c082b789920ada289c50709f113ee54f84f98a961dfa0c8c721032213462d2884c83231e8411181908427073c2ba868b0d0a18c44d5863b0425114640e86cd0fc6131c25d8421896226bc4644191903a1b343f1834501961d8c4898191060b13240e582b78aea007446041918d9e21942ca8593161a141c285850507d2217c19387d900ee0ca41e5805b081e0e640c8874508a2215c270828b060906462cf8420803b15d434286310d1617c408585b90b660ee40c882b700390ee60be84f885130554531401b80360854388423d87b61652108c8b5130d060e2a18720827f17640fc85128277154c4ae8449133a1d24236892108ce2492068c5530a7e1124424899d0e7a1aec49083b881671f3c35c88c8812f0edc268401b976a006c086822d07ba032c0c484fb0ab608f41ae82150e4a1c140fe81fb012e164c0c1821080ab1a2c34285af0be218c40c8818f028204fc09d82b700aa16d430785a301660d2c14480d0847b156c11e4513814e2a0200ec191031e007402a44fb803608b42a783dd0ab6043428942b7876e0bcc1a74183895e060a00dcbb509f6099c300889901f213ec133860101d60adc27d82670c06172c00d82150e3e1c6439089b7142913ee5da81c30396) (ReplayFast.packedGroup 6 0x5040b1405b87ba262c52385811439015e021822f040a000c11683450196210c3c280570ace1594555805b10d6034409d874701e22a12068c003040a08bc3c2805b10d6159c2b28aab045a0d14065815f01a203c6081810d011e1c8c1e5884e81a3000c3a3886700b621ac116834504b6032c08381c30eca062c43385670aca2aac072872280b715942b38003045a0d1406581fb0276016a02bc0031086010c117822d01e20344086818d0a2a015c2c9418d840a08bc068810d07ea000c3c28843045a0d1412d80cb10ce057c3a3810703861d940c5c22302560f54047415f933a04fe29f886081a3000c421822d01a1015e3c286d3150a1d1c0fe899d12ca2cc452880c310c214443418453095e12a44d288eb0eca06ec02b81968277259455a40f18006010c1178785108608b42c0886a817702ec30140d19226213a021c0430006034411680f10f461e5c3d089130f3204340d38769031608944d2874c81e3085c078412f8a861dea078c0031671010e11680030276057c0c6800301a208b409780f10b02010a078ca3f0f45010e001813f042e043411683dd03f207cc001886b01e21d1c12581fd12ca280c1e780af01861a0c2cf895b00862e72078c8210da2043425880f10bf20674083c8eb132e082a078c0f1020e1a64105c45b08ce2004430892d10b1057e001815f031b219c10b879e82bf08b400180d102be06342c98507042e208a0afc15f0ed2069e2a187a082bf000c0af82170f09057e10b80030a8621aa09fc217109d04ee0688913025f210c10b879681a3157c2b487a2816715942b3886510821c8407287d8805b237428c401d901202ca00dc7e30d9a20743ec82eb1191000e11683dd0036000c3d28231046608bc3c3801d027621b200ec3dd0a920f743d287eb104a1b5418a88690e4a088c18287668007034400d822d0ace159400e8003025e04fc1188233137e116401685530a7e11b423587410e6a1cbc34b86230e7e1ccc1828a6909d21c9a016c345019619bc44c8577075600b4000814782062a12016c6790bd200b439a872f0b7504fe097801b003a08b4001815f0e0e051c0d3819d11da132409f415f88a611b41c1414780361e2c3c886a10006007410585bb01da2694575413f84461d32097c003003a03442b285670a6a04bc1188233045e26fc52287730eda1a743be83050b761d2c2a984e9089210b2097c1470039000e00e801b045a000c097879f109608c4119822f02260bb43c0412f80060074116812f027e08c4119830a827f000c00d8799076a1e6c56a820a825f0074068853500362b74117877b021a0ed4089853f0b8a154c3bf86850d12112428386310c8a0d1c1fe82b313ee282c3b84003803a034400d822d027e000c0ab812f0945055e2b285670fa2196c553412f8e3e04bc3a183e703f20d1406583cb00020c9c2cb850f0a7e2172097c1f912ca07f406182d9014e1c7a001c0d1045a00742b285670036000c118823302ea04bc2a08a66825f05d412e81f90aa214d41a280cb05d60ca40ab8701125219e4337860911322b3c5dc85770aea288c38586930e2217ec1d584b716121c0c38d812f07b20e64203412f87d216240974157865209740fc834501960f2c040858902ae080c05785410e760004081815f0aea12dc295852f089206ec475415f8d161a1430485af116a099c069815f0aa5055e1e5855104da0004193815715c909b62a0873a84bb15444ce8ae482eb15942b383e70b2e141c12e80c304da1f4432d817484db0f9c2cb850701ca14fc38e405987ce165c285850704ba2f5c06180c50aca159c4b2859f00b21f440bac53f0ca9016619a83e70b2e141c12e80af05b2016402181750d56112457f40038006084e27580e50e0d04fe00d813f0f3e08bc3c0413f803a034400d822d15ba08bc07489f6825f075c29740e98aca159c522870501cb0f9c2cb80810a0e00cc12e408186520f2c210403f86fa296a013cb310641007600d87a1046608c409f801d004e14542d183410e32088c15b4027803a04fc04080d10aca159c11683450196009c0fd803f01ca155c249855900b60e5a072cb530b69016e0fe80c30aae15641c083650b2e06d421c815b17ae14440038013065a148c02980ad01ca016a01fc73d0e860ed42ab893d0aee124c39f86850d8e1cca013c4d1003b04fc068822d0102006c3d0823304620fd4074803f003a07f405781fb0aae15640a28449071e04bc0e7802705d60a2438586930e221c3c13e8bca804f073c2b285670fa2196c187861b004e17f413680410426059c263827c851311241758223039e0a2452989c70d16042c5dc857515e213241dd42898536010431e8752825f145403fc6a91186201a00ec22d003603443d082310466020409f80e9007e0fd42b285670fc61b3440e87d90e8a0bac0e784510aea084c03f868b08c611bc42f860910ae1ffc1338a69003a13743b1403f83f20a240fe80af0aae1564224838f07da12ec36487df103220fc3fe871f0082088c3b081c3025e00fc34585a71772025c57d8628897707ec0fe85650ace032c5098817057a196c187815b00e2032215ec32907960af421043ed8e86284c403428983f215942b380cb0fb21d1443283290e420f2c21083e90512292c101428987d21e84390828909762ee41f685748977159c2b287d90e42))))) (q (q (q (ReplayFast.packedGroup 6 0x5e4015803910e90056369832707ce224c0c680cf07821f52000c003068a032c00d80150e161a4c38889290cda19e433780f50c122264131826102060414085818b012e2ed43838577075600040e9819b040d005600d80150a82000c14d8223034e00bc41c875b12b218043018899116a15d429f8921008900be001829b044608540d3802f0b822b241f3803302ea1652017c003034e07cc1a280cb038625642ff86010c0603d444c88b5177214fc49085750aee12dc1d58001020619a43cc80fb0f3a26ec3c740158036150411182150036000c01780fb00aa250400a883e80ab096c5648bc90ea21d5434d826d0a7e154c598875f08920fc200ac00301f62cd41a289410d921d0c40c87df1662294403c80590aea12dc4ee80a7002a053448b8415092210c409c829905ba0612017cb350036069c017805510721cf45988a5100f217040d386bd101a1f4c02c8575096e1334423848b175d0166001867f0d161a1407a86090c62098453c81bd0772081a02acb3500aa08442be83e70b1e1cec43c847f15c9015602a825d0e7501565868b3507ce244c040856500b2188a017c215034e1e6404883e70422084c2ca401b80061c84111876301d2006c44d886480371c8410a87a104461d8c07480b306ba070c001839d109a1b343f1881d0d9e07cc1a2819104a615f4193807905120cd41ed83e50b1a163c00d80f10942060442b84cd028206dc08281b9056200bc2bc83b1076e0704464402f899a05040db810503861a1444c80550c9a05ec0bc8b9702ee00bc2ee814b019906e61a280cb07321ffc2078041075628f20dbc1c30006097c30088990af20edc0db418189ae104c29d84b50686003c0c0401b80060e74426833500f214541ae81c30e421b343f1881d07ba0d1406582dd05d60f2c3598399033a215c2668141036e041400d8579076206e40e0c179031e17ac07a82068373041426681c30b72169c46485b30cbe05f455c85eb0bde129c3268b9709fd006e0a084cd0d9a1f8c40e868b0d0a01542f8863102fa05e40c9801b050a16c20dbc1c30006097c30086030bda22642e586e114be15e20cec4e1091214aa0c8c0030e420e7442686cf161a06442cb808113d906460018721073a2134111876301d202cc1ae83e9032207f2066c6390bc203341af40b380060e7442686cf10820f9c4ac86010c0622642e585750aee13241d588650baa1ffc4b481031126241c2be80b281d3000c390839d109a088c3b180cb0e8a2cc4074835d06b503a639086cf10820f9c528828912822192072c1c101d21c843c181b7042a088c3b1854f00061e841ce884d0f06252443287210d9e096c42080e507ce06742b385650b161f6412583cb031a13842ea810310ae03843ff40e981d204be2a1870481d3150410a812f044606e407489f4825f069c09741b98006150c3a589410f0103ee3a689410f3d03a61f3800301d203ec2b385650b16150c34f8a450496063425b8103114615d207dc0e907ce096c57e85430a0a142c34f8257064e03ec0c68231148903a6489854301d106de39087830e8a085411187630a9e000c3d0839d109a1e0c4a488650e421b3c12d884107ce03940ce85670aca1f640c683270366281c105419d87ce1b3c0db40e580060e7442680b30409015e02b81b8819f06741e0889280af000c1a280cb01ca213c086829b04c6219c30188b500ae033a072c3e70da60a6c43380e504a609342be832700020dc41e0827d1555055e1d583cb0aee055c21d868a8537073c236864880670a6c0058033000a003401b888306e60dd41bd85370d5e0674490810311190a6e129857d064e0cd41b88893081a0eac1e0837b033a159432d8577061e1f44342861b116a2482108cb3504a615f4193889307560f040ce85650b1615dc4578685042221e2144c6cf064e224c1b883c10fb209f62b2819c84db000c33c866f0c1222641308a79031503964898b0d01ca1f52125c18d0652022429741b795fa14140db8257064e03ec0c687d904630cf459e420b8a9a217a102c91313ee21020e0cab310d5069e001839c833b164428280f1031b0f2c550418b957a2ee40e04097812e2ee418f404388ce2b5a001c04307ba000c0afc97f10dd04fe3318a7e819f154c490853f0892119c40088611742216202bc507027d010e02180cf00ad04ee2ab855909320e5a067c5410276032c116835d07ba262c067413b842e1e841178a4681e30ba407840d3801e04d429d83a10685015e021854100ad02ee592874680b704d40078b4280af000c021835d045a21ac02b805b0ad2159c2b28aab0276219c0698723045a07f405780030175034e001822d06ba04ec43381fb028a07f405783450196213c2ac8557071e1124400872304460f2c3b281cb004e1d1c02081670bce173c28e80d2804f009c0fe413b819607f436983450aae15642498723057a0e5a02dc0030e46000c435822d03fa02bc065805b10ce04ec05dc2230eca02ec46c413b83f607f442785950b26155c49a83e908720c8453a405b800608b41a280cb111e155c3a3858509260b84400405780062afa021c0570086016a067c1fd1682165202dc2270e2d010e02b8043045a0f744c58913045e016c09d822d019e291a09dc2271491041e45a892881e30c3c31340cf83fa02bc11380cf0b9e19dc49440d188c6) (ReplayFast.packedGroup 6 0x28441d5870f07f212041ed83d2807f1c6409d835d174a08ec3e1871a8037223c380893d14fa1c6c3878041054a135200bc227000100560008003044e005439080170e3e135401f81cb0ab2155c1c784490e1e006c380804109bd006e2ac838f0e1e072c11d8a9f0e36006c38e403f844e135400b871f068a1c1402a870100ae1c6c01f88f30e1e29c438e405792d6166c1654055953e26b440b402f8a961c5a00bc227135a00ca00ac001044e000c49486790c12005c00a841d0e3d00560008227125219bc33c85f10b5e145446b888107ba089c388870b131600bc00a870f00aa085c38087071526119c0a1834905e20eac47884d5096e1364272814103860e6c3894055865e125c59a893300aa0d241a583ab04f623c42728713161a09542be859f0666012c1574055892e0cbc48f8a5106f628140f583be805f2a6c43e857e802f0004113812e802b119413f89b111f20d3a000c0030196000400a8723002e088c3b2802f03860154427810d04be180c2e580d50082200453e886700ae23f44c18ab480af000c0e1810d04be180c2e580d50082200430285c30c02235c440815d0fce1b44430845700ae2164469848d1086016408681c30006254a02cc0af016e07f40ff8a6b04a60c740ad84b7122d015e22b87c480ab070c00185590aae0e3c2248801008229543018958807f1314317402f802a1c8c00b800104461d940658747111e219c017884f11b218142e1803f15de2c9201fc8010f862164252814d156900be00a80170002032c4d680ba8037131454788a104c1005e00a800100061e1400d884f002e00bc4338a431002153443084810a9e1fa4421402f802e0054000872300361e14017803f156e23ba01fc15d068a096c06588230e1a11ec2838ad3072e2dac1b180690b2e14d42b2887f088201fc555402f800200540178ab7160500be1ee80150ac6000400b815d0036213c0868003068a032c400802f0e1a01a41cb402f80821c8c3c288610292117401781c3043100be444825e802f0054000801b109e04343c287e71042000c1a28747111e219c13185ff0c02180c30385f501ea235c30c86450a9e0ecc4218aef10020c6c32583ad104610d400b885908c209fc4d882b90972247415340178e4608543d1854f10862bbc3f386d1019612943d48145002e088c0fa8765016a02c4103820902f6168200dc785135a23ba00ac0010006006c00a802f00ae00bc00189ad0ab2155c1c784490e1e010401986150e3d00ce5098816805f000c019802f073a170444d884a805f000c2ab893d08f61124249839d108e21243fb8041005e170201bc569049a1602019c003135a15642ab838f089200fc01988c3006e073c37686010c06226452a85d100821fe201bc2230ffa1d8442a80410386277413f814114a6194c2144033800600dc2ab84490ab20e3c11180330c02180c44c805514aa01043fe80f90ea501560e181cf159100ce00186ed006500fe00180370aae11242ac838f142624f411187930386203c0208a530ca6152c429827f099a04b201bc557089215641c787f5008200dc30a883e806f15641c787f50082155c2248a13127a20f441d82230eb600be0e18b9714a6194a015c23502b5005600a802b0006153c30f402b802a006c0ae800100060d14015854f0f021bb43008899005e174402c877c805f0d743d7402b86ba05744988ad30f5d005600d8001068a032c017871700561c140ae8551007e24c402a871f002a1c6c0e787a109862512017c01b000200bc03a8037000602043c0877b039e2ba4130408182ba000c0d387d3101a212c5aa87cd04c210d430086030c0a22642f186190b862bc455e8bb90c4a1844153808111fa1fda040c04108de16fc5d982ba80eb069c41c403782ba000c12d8075073a00dc386847b0a0e273c0348b6b06c614d42b2859708821a3443f807f83660bf411181ee80eb05742b48069006f000c01b861e80d31c3423d8507167e273a01bc1a70f9900be00d815d0002000c1a2802f006e1de441f81cf04c2180444c85d10a9a20ec41e805992d6166a01bc00100360d140ae80cb007e015401b869508920f9c1be800307ba01640e782610c02181444c85c315e22af45dc85770ba22a1c1d5877d0fae19cc20382d502060c9c18b854d0cba0664280807480b30d140ae80cb007e0154150869508920f9c1be80030f02215413888fd086e1ff42c8804104fe14dc0ab836f0ce602bc0818229057501564b5859b055900be0ae80cb126200fc56987790a9a20f200dc00100361c0402a802e80af0e7438c4055953e204a022c24d03f500be447871f00061c5c5d289ad0e3229241da88bf0c9500ae0d3871880370004001801b06ba0e74017804500561702022c01b06ba000c0178559071e01fc111835d153e08ec0198793007327740e5894280670d74405402f8a2a223c1f6401b80060e7400d85c10e7a223c015c9411095006e2a889ad03921cec41f823b12f620ec1f187f4802b15a4489869506fa0f9c01f8251049e164401b843700d1000607280010e4621ac02b80e500021d1c06580030e4621ac10a87a304461d9400a835d16490056421801510ce072c1308603116a14fc2a9886108d6117c4eb40158da62cc44218a5100ce01e42cf8015109e043441081f304c617fc30180f50b9614fc103820910c2)) (q (ReplayFast.packedGroup 6 0x3b2105c5d301d9081e4ff80ec840b1afc07641f9928e03b20fac94b01d907be46680ec83d710f4076414f829e03b20aac15501d9076e15480ec83a7142407641c1887203b20dfc50f01d906f628680ec8373140c07641b7883203b20a9c15301d906ce21a849c836311d407641af88fe03b20d5c47901d9069e24280ec834b1204076419b88ee03b20ccc47d01d9056e21a815a832310d4288418d888e03b20c5c44501d9061e22080ec8303110c0764177887e03b20bac50701d905c620880ec82cb10d424d416388e603b20acc47b01d9055e21a849e8293230c0764135800204d20a1c4d70a5504ee323800d129d04d60d28646825b02a400680050016191a095c013030d03be07785008243157c122859481f713243e440f388ce03944c440f1801e02f451b81fc81db03b410e871c81db1ee438e80a9013e20bc00086f681d3135c27087d080fb17a4304826102c605a407681a300f9039646b86c281b7036c3df80a90f620ed429e87c10ae614fc2a086850f721ecc45a89210aa61eac233846d05521edc4ea87ba81b71efc05487b1076a036c2388ad681b712dc3df87ab01b6130c3db87e50a7e1ee206dc7bb0f5612dc05487b10f7e010c3db84890136245c5954043876a010a06ac04d090a05c2066c41112cd02860668b9680a3028405280d5106e15641c28b7e8043008402840d58ab2155c1c2882901aa153c3bb40d58ab209140fe81f901b62dba068c47b0a0e0562067c4931205033626688e6814320c4050871e8193133c0c982f3085102b62838b46812b150c3b54087808218dc0b24059810a0b1a00ac0150f5629f43dd4015802a03243db4015819a2c5402c87bb172a005202ccb150f62016406687b5165a1eec4b68557111e11ec04a80ad0446021c05cca390f7d016602c87b301722c5a02ccb95019a1ed415887bb00b21ec43848223044e155c04387be819b1eec4d687b31426206a064c93d0f7502e65ca86e30ed609fc05c861300821cb42a68a9f0f71021e3a783b5092a121c249872d0f6e021c3d584cd035d03162b586a28187061409c40bb899a1a42015c02b149902de03d883700021bfa05ac47f104d02ce326831281630de456c40af838e034204bc47f124d02463db87bf11d21d3a047c4cd0849021e3db874f02821cb2040c0f3019101562b28ad08073000c00080390a8220a201cc0550006000441a8759166a2cc452880811056021c2ba84c9007220c2040c001106a2cc43ac825b07ce020441884ad163613241168942810f000434586090c6a08b429f83c8807312dc04380388103000412d80cb0d6e2cc41f38a51038a0204115812106e2023c44940818ad22bda02ac00300022b1a001c00308460202001c01b0102000c0658055119626a411184bc80ab006c040800300aa088c146405581960152047c3c10d4d02060018001165101fe2a7882880af0fac2b0401b8002193a001c00300361c02013c00f118e04d41a889f88037006c03f8057019626a4013855f166a2dda00dc01b119601fe00180010e2901d60a98b0680af000c02b870080d3242402cc3790e1a076a02bc01b0006000406587150e0a1f7402ac3790aaa120c4f540278006006c013805500021c5439187030992072c46c86050b862bcc387831b0f86147c28d871b0892115427984fd13b21c7202ac001007f1c545068718804f006c001888f0e3d006e3908003844e000c00080568007000c000801a8007000c01f802700aa223c4ee8867098a216201cc835099a20b2013c0a90006000441a888f007e000c02a800104b6032c4188b1b004e24ec4154027935a20c401c822d004d0156000825b111e123c59881f1029a069201fc227007e00042b7403f800600fc000805500af02a43ac405580020154054883480ab000402a810d04c6180444c80a90e72223c07c883080ab08bc570403f8002000c00d8001042a1e8401f8777141a1dea01fc03f109e1d744478949109500fe000803f141a1d6201fc001007e283441a403f8002223c4a48831141a212a00dc0a90e710046054883080072e24000c3dd0002057c1ee800100361d24001801110b5000e01f83dd00021fac41286d50006119c2a986790cde182444c826304c22b3c08281bf0995004602a82b100020f74001803f00361d2414d8869034e2144244801080ab00041ee8003007e006c3a487251006248433c860912b2015200dc00107ba00fc39285710dae000c12d8057044608543b3854112ba21145c18173133a054c06280c304b2250400d82e3035627040b6401b87ba000401f872500ae15c43f586d7104a096c1ae805910b614fc00d4059842a06c45e0405780020f744b0803f80020f740af800107ba000c01f839d10a100fe00083dd02be00041ee803f10d201643a481cf00ae211443680030dda180430188990a9e1e1c034880312d6174442d406988de0d8202cc00107ba21b44b9805780020f744d6886c80ab088c3b3403f87ba000443683dd000200fc42881a702bd00fe00083148037069c001827f08ca154c34786710cf219bc33b83b70c1222642ed82631612042c31286210c2218ac15383230571005600a8558802f130c454401594fa0e5a000c015002e000c38c8a4907861c8412d80cb025600042b883450036155c38f82630c0a181c2e18645042e135401f8701011e) (q (ReplayFast.packedGroup 6 0x9665308834828f051c1cc41d383a605d412c41e182a606bc0f0816e859b14fc41942c98466269a15cc1910b2104a62a6825e80df01bc297411d823a04a403242a18aae112452a4115822a20dc2a2825e822b155c15081590e2a153408a877705b6283a150c159054201c40058b1d0ace15641cd8365155e0a22150c55702b20ee443b429d84f214c214bc4d709c21a9a0dcc44d15b5050e0dc8142851706ec037826106de19620e2c361038909762648938849719bc2f081cf144a1bbc490883301ef0d3c2ac407d81ee09aa00ec01d00f9006600e8018841b00742d841ed803a2322075c01d0c41022600e862880c300742d3405f803a16da02ec153054101664c58aa500f6087c3de81490a8a262a01ac3a1078900c61d283a70a75009604f822300471b74000874e803b03ac40e853f01d620740188811003a20641de845f07590076075881d15ce00c4408801d0fde0eec402827f00b2008c01a832902ea009202cc0eb073a2072012c36116d607141a1401d80460cbc01a827b0039008e012802300622044075881d0776201418483070a7a007441287ef02ea119413f899f0f110096018881101d620741dd880506120c1c22481990fde09fc15c80350c2e220429e83b30f120d1c41284b7075605d41cc852f0112165a011c031077609ec01a80230332009414e4035876220841dd8805076a22ec1a04023806203ac40e83bb006a0a5c011805906f60e7202cc0eb103a0b240ed839c806b03ac40e82ff051500760cc80eb103a0b4416782cd00c2017c02e853d0a82150c412801d0ee605d40ed824b16d607b41a1812d064a016417e403182e200c43f780350e6a083440c816304b90a2e295817515cd09761dd8582841b03ac40e847106120c1c49086770cea176c2e182b912aa081613d84b7086100d601883bb02e206ac2c14031840a1cd41dd8805006a1bac00087ad01d6207416882cf059a018402f805d041a0074018895e840b03ac40e8ae705a20174030805f059a0b3c075881d006a1bac106801d03b605741dd880500021eb40cd83b110420c34183825d040a206423685530cee19d432285c30682145c1bd8361096e0db4198833d05160d0a106c0eb0a82207201ac0eb103a0e74075881d0a7a150c41280350ee503ae2ab8449077e1fbc16882cf059a018402f805d01d615641a588090a960c7c0a4820c81d70ec441083bb100a0ed455680eb0c850efe07388090aae152c0d2431f876220841dd880506120c1c13f854b0f12097c261881880ab0cdc02a8171063d0ef61d88821061a0c1c261845f0a2d0eee054871087670b4416782cd00c2017c02e853d0a820ecc412408b8726022c1c843b9869615621d9c36100390ec6168805d00c2017c16682cf044e288a1d6c63f0cc50e762a08808871b058c1904027871a009a15ac46105690676192819c872f0fd41cb439b87ea0fba188c40d06210e662058310872710241884391880e0c421c7c40f062104960928310825304a41884117822e0c4208dc11b0621047608e8310870f0f041884383877a0c42093c12706210e06201831086ff0dfc188437b86f60c421bec39106210cae1958310866b0cd41884373880a0c42197c32f06210dc6200831086df0fa4188436387ca0c421b0c3e706210ca6194831086bf0f2c188435b878e0c421a8c3ff06210d3e1c9831086970df41884349870e0c421a1c013061e1f442fe418183b606021a0c3b51559077e1c78310838307040fd41d583be075403240d98246054406c88de8667076c56f40bd817a243a196c04907a1059e2d58166864f056c0fd40b5836e053c05a424f82aa2ac210ccb1d043201b4127432182e210b2026c07504fa0134155431f82620a4a18ec41504ed0b560b1817105a90c4e0ba859286230c4c188882b00022c8218bc15d00050c560a0897686272e4c379430b82ea1642182c1af03150bce0a981f885e306dc29d42ed827609aa0e8c18903a1099619b853a800b001413242eb800a14b2174c005161d0ab600282ac82470014091427d800a09f2172c00516e10b8e0028b768063001401842e1800a1dd216ec00505c5093e002824e85b7001430e4115800a0452108c005042109e6002859e84e700141394277800a09e20eec00505c9075e0028276827700142c34089800a0222096c0050af901de002841e80df00140eb406d800a0772032c00500ed00360b881b1085d002e28582470b2d0016096800d0016001409d800d00160014032806f00da2344000866b043a191a09bc1350cf903c621a80f081db10d409b40ad815a03b216cc78d01d9033606680ec805710d401540d581aa03b204bc09701d902d605a80ec81a30344076405580aa03b216ac82701d901d603a80ec859710d4165426584ca03b215ec9c301d90ade2f280ec82e705cc076423f847e03b2159c2db01d90abe21a87f0855b1d5c07642a9930603b2152ca3101d900d601a80ec854322cc0764299933a03b2146c435089d0a2621a881e850b10d4516427d96b603b2138c9fd01d909b650080ec84c7105c076425f942603b212ec9f101d9095e54a80ec84a32d5c0764047808e03b2018c03101d9047e08f80ec849f1cdc076424d941603b20f6c1ed01d9092e51380ec846b2c04076423194ae03b2114ca9f01d9086644f80ec8427275407642118bee) (ReplayFast.packedGroup 6 0x277c37a405d8a821bc429e86ff0a7e05d403a81db0dd2119423886f500ba1b6a03ac53d0dfe14fc10980750dea119c36d417d89c6008a08dc32f0235047e08f802282f70454418417980022e320b7c0130fa20c3c13a416d80021bd20b5c1b704ed059e3788001105104360a08469038e0c6c08641658fe60ed44004157899222dc07d414f8efa1fe41178990829b132428c411b82360c4207fc153008d035612280d50b1203fc1cd82e7032224d40fd40ff81fe2aba027c597009e164a03ec24900fa165a09cc4c313b50466033811901fe0082078c12d03f502ee1da80ba81d703c439080eb02630ee4017822881d703c407587230e4204c411488cb005d04c638d84c309a61c52075c25b147102f6151844b04fe02f4075412b86921562078c0f1025d038e29c833706760ce4216843105260a3c14a81dd0556055c0aa80e31411043626287c71449006e00d8782821716442c98249073503b6147819b05a5038e257818c81c3002c08e839881bb16241b7806d0a5d032e0d3810c8047008c10e87028187283c16d85568047030c065802307c21d6206ac2450b2a165c2b28191036a07ea061cba90db902f646d878881071ab44874057848a238c2cb804f8ace0e6a025c11d04d5006e00d821d0e41006e00d80c3017a1bec3a287bd00f60004436883301522cc406a8045169607ec025806502de027452682ef01c60cdc027822b00ae0b7c20a8a0912c604c4095405782da020c0b7816500ae0f3429d813102fe04ac2c581e480af03b420d819709ce14845b587d8809f0cdc2af80570a76105420d8165009e2c2c47840d58e8a02f437d87bd00020d34419404b8e8a1ef403d886d1662006c5a58065009605b200dc0bd0df6006c3a282e117862d2a061c0bd01861bec00dc01b0f79030e3a280d501861ffa06ac153034e07ec121813b05c2274a061c745017a0354070815301ba215c0618299043e091412080ab013a293416e8337036e04e417884b3030903760a9829903561fb409d40c39066030c06a87630b5a09fc230897c806300c41d440d584421c82061c74510ca06bc0a98b4b04f205ba05ec0dd0e8a01243de807b10da02fc1ae810b166202f40a6815301aa27a415580c30cf505362a580be817b01243de807b10da02f41078044818706dc13180c28217001c5c540dd8e8a2e2c02487bd00f621b4196814d168a0f4206cc4d50e45030603d8984817f02645c780c111ca2e8a024c10b029a053c33280bf01b2012406e8167021605341c28b8a824b233c45387fe8093042c06c804902d60bb205fc10b02a202fa085c12505c209a410040bf817e07dc2ce806481b3042c06c414f8a96053a0b3c53f029f054c156816d00920842092c16d01b20124176411b824a046c032410d836e053c0c040db81b61c22085c1d902450416093826a81eb14f439240f18a7a14fc3928245053103ae15183d681c3054c0f340d782a601740d582f3169606b413c81d503e1034e266857a80ff268c39289850dfe000410e87c080bf054c5a5827c80b306bc0a982348077016429f8b29007600e402c8715044e017c41a807f1061017e4188171089211b423587390fe6033421782ff09da12a402e824d00bd01fe3ac84c91379017e03f877680b300ec41981490512016402f405b848a06a40da8a0f0702165a02cc8330076155c24687f316521d6401c883104761ce40e385590362096c03d883700b21bbc02082a10c061bbc46c834b10ed016601d85570362156411d80391652028c078896d0cce027c06b890f03fa07fc115825300b2016c06982e70571037e21582f90a5500e606f8557106614fc01c40df807200ec24382cc81930d8c1854039874600ec06480cd052e0acc59480df106e084c0ba803916d61ec407082aa81bf032411480de819300ec0b180c90aae20ca064c739007603243d88aa9042605d407082ab16d60a5c1c640e1807605c41ec80e109ae1a9c2b3821881c305d4109816305820b4a064caa916521d640e1803b05aa051406487f308e201040b38552819300ec28a8541127d00ee5948759105a032441982590ae200ec3d880df106e2e4437780eb0073057401c403b819200ec554883281bf14f4419403b84b2037c0648833007620b4594875901c207a4075c0f30e7103860ba882d0eb215c40798739035e081c17e84ef0a8609b43bb404d91ee05cc060804c81bf0b34064cb9116521d6401d81150f62223c39c882d0dde032406f87f3008226342f088d7172e096206fca7d0075032612f803a80c705043d3403b8076017e03187b080770b3c419882d16521d64418807b106e0b4437783170e720504231803b106a0024072805f04961fca01dc2d10dde0b3c03d883710660c5c39c882d1062118c5948759028208dc3ca81cb098a1ad43e5803b00be1fcc4f285e10bda235c0c78193019210a40bc828101be038408581050419037e4168b290eb220c41678833046e1e5403d883705a21bbc18b87390f961ad401d805f045a08bc5b387770aae06cc0e0405f83be156201dc4630282072c262810d149e16f42ff86010c0a0ad401e803b01ea17b446b85c3031e03242148a7f02f605f40bc826f050e13cc3068b6701d6017c11680df04110b4641682cf106620c459487590ab20d3c1c587f30f86198444c80f904b10b3e418882d137e)))) (q (q (ReplayFast.packedGroup 6 0x5400086db008a009c0068039001e0ed412f8a7d0056013c443857b0386015434584e109ae182400482610ace0fac47a404f896e05f44438054808b003412f85150016005401bc54b02cd003600680270016000c05480fa801b003444780ad006e0112006c0a90019009e28a800b002a2884000803b009e223c53e800f04be232c0138558809f097c11382ca8097089c0c040398dfa000441a402b8dd200043f9400f8a2a002c00a80f704be1564095834b00720004142400b8016003c2af888f000624f42ac8a7d04be1fe4399880101420abc4488164801f003c01585230aad00ae005802b14fa2292015ca7d02ba003c0ba800b112e24f400580690ee209144b68056801f238c10e800d8596097a005c00b0ace003c2c88b6b06c6003410f8080801f002c2b3804a8017097c005800f0056030c068400f8182157c12f893d111e0ac4537800f119604540438b12801f013c006c55904be223c158800f001a0e5a027c0c10abe29bc12f893d111e0ac444a809f022a021c38d400b818215942af80030aae097c2ac893d111e0ac429085270a4a040c589821d05f6038400588cb022a021c391400b8ab203042ab85270a4a1484001893d0abe159408182fb01c201f410e839b0016013c09180b0809f155c290852700fa15642928003127a157c2b2810305f60384027807706060874589825f111e0ac428a808d00a61c04055c1411371014e0bd80510156014a070c0e10b1a0e0413540c18aae097c060852111c6034610e82ca8183097c49e888f0562087c02588e30b26092403b806d162614bc19a810b119601a4060404b843e2c742ab825f0ab224f444782b10a462c4c040804b11960d2c03489050183045404387848097087412f80b10096091416540b184be223c00782ca810324f4589825f111e0ac444a80f712da04540438a7680d325b458981f300d2045455b83b904be08740404087851a000c1da80a10bae1cca040c7010db2087c0018141010e016e40081650141015e10e855903fa2ac402b800f00b6012a02bcab104be232c02b850b1466056a02bc55b16e9003e53e824505560094068850b001e2abc04080c2801f003c1934025848a2bd402b400980260022001cac5000600ec01284d50e46000c01d85a502fd02763b5877700021b7a037c551018101560b6882c80072b1458a80030aa201ba001c00311960374017400d81520b2a004c30f0fa204da001c003014a02ac04e813711960aa2001c055000600341aa81ee80072ccc0c2817f0aa2225448c80030012097c5974017839e005a02ac17f030a15440548705014a1b640018bb50f42153c38b8069066e0de4058871f066609ec02a8009029d04d609a80a5167504d6055809d026906162ac837909aa2c0a0c0c0010db105fe2ac834f02562b1401d802502fe1b620b6c16d0f6d05fe0008708816f08ec3964083825600ec05b8ac5010502de2a8812b0ab20d3c05b406f80f608f2011c06f0045051e0f08022827f0a2c011409183120242099c189153104860c484ec823b06540114103831213ba07dc189045503c626d802281bf139c011403d807a2a8a06ec2230045004638f8011043a1eea008c09f0df200040084083804a1c22015c11d163a002c1b980dc804f0e5c013802a808b01145a38083036a04cc0ad40b382a6069c3f6409782c601d627080de800f001c02eca210df9001e29f853d0dfe001c37c81750a821bc448c86ef00ba1b8c1228b7505ca011c1ed81030bbd017648c86ef0a7e150437880070df214f437f8175027e025c36d805d0aa619e43378609113217140e2804716d608b4096892312b20794011404786c2165a016c1990499001e2a086f10a7a1bfc03a86e9027e00b41ed8361000e1bf448d831b076a1a941fb8681040a1bd2003c53d0dfe1504378802d027e14fc2af80b30a760da40c08155000e19f2016c13f00ea1504378853d0dfe017429f80f1045a091437180fb0dfa157c132853b0dde05fc374815302e60894023836b00461bd40c681cb098a25c4279802c81f703c448d853d0dfe0914371812d045a01d4374853f05361b6c0a987ed03560f8c37a40f18a7a1bfc2cb853f05321b6c03a86e90a7a1bfc02e84f301e20c6c0a386e302421bf407d86611132086c01184c9169a15ca07dc0fb084d051e49089d1139903c629e86ff0a7e06fc2a086f100ba051c0f5820317ae0d9c2ca80f1030a022a0a3c53d0dfe14fc0de81bf09e60a6436d85410de201742ca85370abe159c1ba86fd12462f5c19581470dc6086c02580230376078a0a3c147030b0eac5b4413f8a7e04fa0c0c53d0dfe2ac4371853f040605cc116817f85361b6a0b5c19b12ad01d603a8007800e2c9a03ac53f0a821bc40ed853d0dfe01d437a81f502e2066c0aa824d0cfa2d3c2c4833e80eb14fc03a813f836e2c9a03ac5410de205ac1bd83770dde14f437f805d00ea19f405986fd076a130c2f940b38abe0cfa03ac5410de214fc29e86ff00ea1b6c0ed805d049e0554371818d039e154c27986750166170c011813f0a3105ae29f853d0dfe150437880750db6076c02e820b0cfa05ac127825702aa0634371819b09e6073c37a80b3004604fc1d68518827f130c11286fc816702cc09f40f18abe1bf203ac153034e1fb4078405d8a821bc429f855100ba1be422f8bd908d6) (ReplayFast.packedGroup 6 0x8b438d81fb02e210c4071815506ae0baa011c00d0e4224a41ee87250a861c1433788990aea12dc33c8609142e047c0ba871b1612009413081cd004e00fc12a812d066a008a013c00d0e4224a433788990aee15d417a86790c120b241d78a22804b1c2c006872112520f74392866f113215dc2ba82f50cf2182450b8693045a08cc01f83af021e07b2010c0050e021c240108707004a08b41178705004e07ea012c1c30049009e384800f0e2a055409a4021801a1c8449486790c12003c38a82170e462564116802f0e0a07ec0aa825d0e3e008423384710e361c3c0b880ed07b205ac26b87130c8e15b41484021801a1c84494866f001e1c54072871b02e2058c21781b9018a0d641a980350061001600787150e12008438f800507ba1c942b480b505c5001600787150042009c38f81af01f615c401787050532054c0b9805900be03f40e982d7030e062c00283670585009e38f800d0e42051c0974021801a1c84010871b004e130c2ba81070d09009e384800d0e4203640e585430e0a0a64116802591aa0034083872080431c24006872100421c8c06c821703961c1c06b870500e6222c494402183560c8400687210ae2008408e81f90a86054c3824021835605c40078715085e0c8417f851501f604841a98238801f0034390853d0e4a00940078bb50e0d003e016870900021b640068721125219bc44c86790c12009c391800f00421c2c34985750a862af45dc8af10ba212dc38280890e360334152870100f21bb450b823300c100b65628025801a1c84494866f004e1c8c007889901f1003e012870900021b64010871f001e1c04006872107ba1c94026812e804b008438f800f0e0206bc006872103d20094392817505fa0114019400f8e3e0084016800f0e3605c402380250e4a05d404b8032808f003439080f5001a1c84022c245025d00ce18982710ace1c4a007c02d158a00343908467125219bc013800e805b1c240138723001a1c84494866f0e3e00b438d846701ca00841ee872502ea000436c86790c12044c09f85410e2e2dac0e2803305f61c4a01fc175062609c42cb85670e260dbc06f8329004500ce023837f06c208b44978392805b000436c800d0e4224a433c8609004205c408f895907ba08b43928213005a0ac4155896f025d00b6010872502ea0034390870f005a150438b402f801a060a013c00d0e4204bc00687211472000436c80270e02150405f40279472000436c8021001a1c8449486790c1228e405180990c8e09441168b9e804b003429e87208043003429f8720801b00cc01380250e461564006812b069e0082006c0250e461564006870f072a0e24010c6d90e2a00043f0400d8ab2002c38f800d0e0200cc22b8551063600bc38a811111961b6438b8021059601043848aed039e0bda017c0250e461f8401980010db225b4017403382921c6c01987150aae06943878449001a1c04005871f0006071c0a084c509e203dc4e286d88067225436c8003025608c438781490e360034380800b021a1c7a012c0250e360524005871f001a1c0422b80250e36000c26481c70aa200cc2ab8559091a1c3c4ed8661007e1b645ae8110807f002c38f800d0e02000c0e384c90066115c012871b0aae123438789db0cc61864330889906360104576871711962d7c38a40338ab20d2c01740278a8a1c92012c00b0e3e0034380800300c60034380800300161c7c0e38557034a1c3c01286d900821b9c006870100161c7c2318003038e17842f188d70cc60c5409c803e804b1564005871f0aa203dc35281108043002c16580d50049003e0728722801b08a400687090aa201ec39283170db2029411d871b001a1c24098855100f61c9418b86d90e2a003c486870e801f002c38f831b0d4a1c8c4b680bd0e2d003611d800b01d61c7a005c00b0772009c0068515001e0054005893d0dea232c0bd8021008a02ec001400b804e00340058a28804f14540078015004e04540548515001e00540138115119600ca013c25f004201240138045076a000c2668b78809314540078015127a2c4a013c515001e005401385570a2a003c00a84871626011413f8159092a11240108515001e005400183b9099a2a3c32885db00920874380404980820aec151821d0e2d011653e8515001e005410e870e804f04ac08a402184be1514005815e801f002c2a88026801b24f4094800b0a2a00341a780cf001e27242ae8159008a0414028802102761df43b887290156020a010c00d069e033c00781271392157402281050042002c19a8311071e0e7c4b683f28043019c07e8020808b049c036852902320c42007c00b0a2a003a006c25f001a0114024872913920e140354049801601244b68b36808b15440058515002a009e03d807e801f01bc00a400d801615442ac8895072a0e1401d800d1006151c092400d8a2a002c03780150006003441d80bb043e009a006c00b000602ac2a3885a8017002c49e8bbb001e097c001800d068a29f4022804f00b6089c387404f8156000a022c00b04be15641c285510a960722013c96d1085003600588950075002e006803b0016145400a800f004e003401c83b50002000c02280530af6133402740538016145400a8027001a00e444780010db6097c00180450d0a19345cb804f8db2015424383fa808b12dc44785150016)) (q (ReplayFast.packedGroup 6 0x58c0014007833a000e001853d000601ec010806a800700840014005804a012c01d4003804e002c001800f00fd000600080068007000c0068011001601540028059004a1efc266803b076a15ec34286310076150c3b583b50a8221cc3d987ab00120ba2006c05900160154002800f001a117c0e58025152e01da006c00b00061efc012803b01361eac2a0853f001a1eca005c00b0022003c027400b80d6000c0ae800500b2005c00d800f004a00ec04e804d0d4a00ac57789a90015005e012806b00aa072c02c84c50076000400786fd128a017c3d0400d8196022a001c0270005002e01a803e8007000c00f801c8007000c48c80a5000700cc01d800500b2000c02180288007000c00e803b000a0164014800d0282070c1da84cd01a62d8c3458685021218242f885e90c6209840c9818f045a06840fd8145068e058414180188007007402c8005000600c402c803b000a00a400580430f05002e00581c3099a251402f80f30f41002e006800f0125000e01d800b0066000c00884f1002e2004026878511e60b6200ec01d000900c639485430e8900a6007804c802f073c2318017098600342a98b5d0cdd005e0a084c508c60ed4072805701a6005c0ab85e10d16042418c80af02d217c40d180190325007600a8044800b0084002400d80062e32002c025000a00ec000800d00b200a4007805d006e00e4015803d0062007400480650a7e02ca01ec005001e00ec0068081006f000437d82290ab20d2c01b4039899a11942194029800a00ec000800f0052001c01d802900630004049402980da00ea002c025004e0012004c0791405001601887bb0f7e00a4560800d00b200e402d80050f56125c197837b00120e42002c05b099a01ac232853f0156054c0b9829900de0eac182836700fa001201cc06b0a821eca018c06b00b2117c56085530cde22640484029812a01aa004cac100a2025c0048a1f00e614aa00ec15100d10036007800d00621b6a006c00d001e0164038801d01e6007c02e400d8172003c02c801d00e21b8c00680250a2a00ec29f806f00521eac0cc85410f660dec02d82bc8053133429f84670282010413f84290a8202ac32986510b520edc2f485db054e00f415f86110c5a0c8a006c0470f76119c0a080290cc6053429f85530a86003200ec00f00d6009c00e802500710076007801d009f020c027401d801e01ac038804f00b20004029801c80e3003c0388ac100ff01fc02740818a82059a01fc03f026d01fe000834500ef150c003809c80e3003c027806b00db000400186fa80d700543de401d8282070c00e8653011d0076304801d04cd016602c80210f6d01a603e81fa801300240e8402d82ee01fc1554009801214f40544013800200ea004c0a70602002403f853700da01ac03b400980a2027c1978301004e0024051884314ce03c401087b300260264046873a802701c40438069005a059a004c09f065e0c0426b848901d205bc009830f0a6209cc16282c706a20df404280890102002204fc301013e135c053805101d2004c18781d700ee028c5334077861e05bc02d836d06ea0dfc04480fd001201dc06340a38a8202a204fc0a70602027c05180a900fe150441d409f81520c040568449053e119450c806f0142027c39940ad815202b418080b1014e01fc2a087f4816301b403586c0815b00b425b83ab015700ec13f88e080ff016c03f408d804e0c0408184a9095612dc1d5807f011a016c11685c70c0200844ac87b281530084016800b1066003c04140a7860212a401380a70206148402887d100260c3c18e8273085d029e254830100162b1405387d9001e020c1c1803a814f14f429f806e8107002c28a806100021ef2040c0830102019204fc1af00fe02341b88101053900be050802f013d00260048a1e814701b40358640814314d4036806b013f05bc0bb401f8002013a00acb17002a007c0a44015803e28e43df80150f560adc2d281de802b005404dc3e30f6d022e01f8b1e803f2e6c073801e80471324269401f8116000c005809b14721efc01183b5003e198204dc0b70f5600543db854b0f660ee435280b8811715641a58b9a800b0e4c045800500c9026613c83de800b045c002409786be001203fc59100fd02362c9807e8113165c03f408786de01fa041c24900fd0206123807e80fb094c03f407984aa01fa03bc24500fd01ce282807e80df05d403f406d8ace01fa035c56500fd018e03180fe80d30df408d406782c6050a031c0bf047e0d7415540618df6002c37c405f842a001202dc36100fd016612d800500b2027c0b64059815220b202bc1c301ca1804130405581ba0012029c6f508c61be2028c3870009013e012803a809b00e43df40498e5a000439c40238f56008c3df4047838604cc3dd402380461eea022c7bd01b61cb2018c0310e5900fe0538004806b026c00240338b9a00843968001121500c600085cc805f032403f402d86b60012011c1c70992008a013c227000900960548004804711bc4ed4021843a0012007c09f0009003626281410cf219bc2f488d7015e067c25f813d01de052a002c00d0e42001429e853f0a861c94382824f001e12f438a4005801a1c8429f800f0e2a1c240068721000a1c0449486790cde182444c802101b22ed438385750a8615dc25b87050756008c38f86ed0ba2) (q (ReplayFast.packedGroup 3 0x1c0128013050a00140018007004a004c1dc86fa800b0084012800500120132002c005000d0026012803b0006001c009806100460152003c021002a1ef4001c53f0003005c00f8027001e009400e853d0042002c0268007002200ec0008025003a000c004846d0aa619bc44c80f91581002e00e80030042009401d80010089000e0a9800300162932004c0490db5001e006806f0012006c1978007003200ba00dc029001a01bc00d80a080530034037802c803b007400fc025106600840bc87bc803b008400780250a860272001c0630005006e03a80028033019c00140178292000a006c1710005002e0fa80028013) (ReplayFast.packedGroup 0 0xf0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h94 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u89 := (R u94 (R u90 (R u74 Z1320 74) 90) 94)
  have u92 := (R u94 (R u90 (R u74 Z1326 74) 90) 94)
  have u82 := (R u94 (R u90 (R u74 Z1331 74) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4112,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1392 u92 92) u123 123),Z2463,Z3615⟩,⟨(R u7 Z344 7),Z1728,Z2681,Z3874⟩,⟨(R u71 Z751 71),(R u101 Z1939 101),Z2832,(R Z3960 u14 14)⟩,⟨(R Z1070 u69 69),Z2257,Z3211,Z4046⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4128,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u94 Z1540 94),Z2560,Z3661⟩,⟨(R u74 Z479 74),Z1765,Z2700,Z3907⟩,⟨Z799,Z2034,Z2886,(R Z3977 u14 14)⟩,⟨(R u7 Z1143 7),(R u101 Z2313 101),Z3321,Z4062⟩⟩,⟨⟨⟨Z161,Z4144,Z161,Z161⟩,Z1584,(R Z2642 u123 123),Z3756⟩,⟨Z529,Z1845,Z2762,Z3927⟩,⟨Z877,(R u121 Z2109 121),(R u59 (R u57 Z3002 57) 59),Z3994⟩,⟨Z1191,Z2359,Z3390,Z4078⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4160,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2659,Z3827⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1896 101),Z2791,Z3944⟩,⟨(R Z991 u28 28),Z2200,(R u121 Z3137 121),Z4013⟩,⟨Z1221,Z2408,Z3509,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2484 u128 128),Z3619⟩,⟨(R u71 Z368 71),Z1735,Z2685,Z3878⟩,⟨Z768,(R u37 (R u7 Z1971 7) 37),Z2839,(R Z3965 u14 14)⟩,⟨Z1076,Z2263,Z3251,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4132,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u94 Z1546 94),(R Z2567 u58 58),Z3670⟩,⟨(R u90 (R u74 Z485 74) 90),Z1799,(R u101 Z2729 101),Z3912⟩,⟨Z804,Z2051,Z2904,Z3982⟩,⟨(R u71 Z1161 71),Z2325,Z3331,Z4066⟩⟩,⟨⟨⟨Z184,Z4148,Z184,Z184⟩,Z1589,Z2647,Z3764⟩,⟨Z541,Z1869,Z2768,Z3931⟩,⟨Z926,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),(R u59 (R u57 Z3012 57) 59),Z3998⟩,⟨Z1196,Z2369,Z3433,Z4084⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4164,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1634 94),Z2663,Z3832⟩,⟨Z705,(R u101 (R Z1904 u69 69) 101),Z2798,Z3948⟩,⟨(R Z996 u28 28),Z2209,(R u121 Z3144 121),Z4034⟩,⟨Z1226,Z2418,Z3515,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1499 u89 89),(R u121 Z2516 121),Z3645⟩,⟨(R u1 Z398 1),Z1754,Z2689,Z3896⟩,⟨(R Z780 u14 14),(R u101 (R u71 Z1997 71) 101),Z2855,(R Z3969 u14 14)⟩,⟨(R Z1100 u30 30),Z2267,(R (R Z3258 u123 123) u128 128),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1555,(R (R Z2592 u82 82) u122 122),Z3710⟩,⟨Z496,Z1818,(R u101 Z2745 101),Z3919⟩,⟨(R (R Z833 u25 25) u49 49),Z2055,(R Z2910 u128 128),Z3986⟩,⟨(R u71 Z1169 71),Z2335,Z3372,Z4070⟩⟩,⟨⟨⟨Z190,Z4152,Z190,Z190⟩,Z1595,Z2651,Z3782⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u37 Z1880 37),Z2773,Z3935⟩,⟨Z948,(R u74 Z2147 74),Z3052,Z4003⟩,⟨Z1202,Z2374,Z3439,Z4088⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1672 1) 37),Z2667,Z3860⟩,⟨(R u7 Z722 7),(R u37 Z1910 37),Z2805,Z3952⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z2220 u123 123),Z3158,Z4038⟩,⟨Z1232,Z2432,Z3534,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1534 94),(R u121 Z2529 121),Z3654⟩,⟨(R u90 (R u74 Z469 74) 90),Z1760,Z2693,Z3900⟩,⟨Z790,Z2025,(R Z2881 u64 64),(R Z3973 u14 14)⟩,⟨Z1129,Z2273,(R Z3263 u123 123),Z4058⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,Z1562,Z2627,Z3718⟩,⟨Z503,(R Z1839 u44 44),Z2754,Z3923⟩,⟨(R (R Z859 u82 82) u89 89),(R u121 Z2096 121),(R u121 Z2942 121),Z3990⟩,⟨Z1177,(R Z2351 u14 14),Z3384,Z4074⟩⟩,⟨⟨⟨Z286,Z4156,Z286,Z286⟩,Z1603,Z2655,Z3816⟩,⟨Z577,(R u101 Z1890 101),Z2781,(R Z3939 u14 14)⟩,⟨Z964,(R u74 Z2161 74),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4008⟩,⟨Z1213,Z2381,Z3475,Z4092⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1704 65) 101),Z2677,Z3864⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),Z2811,Z3956⟩,⟨Z1025,Z2252,(R (R (R Z3183 u30 30) u58 58) u61 61),Z4042⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z2458 u44 44) u64 64),Z3610,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4113,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1393 u89 89) u123 123),Z2468,Z3616⟩,⟨(R u71 Z361 71),Z1729,Z2682,Z3875⟩,⟨Z758,(R u101 Z1941 101),Z2833,(R Z3961 u14 14)⟩,⟨(R Z1072 u69 69),Z2258,(R u59 Z3229 59),Z4047⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u90 Z1543 90) 94),(R (R Z2562 u49 49) u58 58),Z3663⟩,⟨(R u90 (R u74 Z480 74) 90),Z1773,(R u37 Z2703 37),Z3908⟩,⟨Z801,Z2035,Z2892,(R Z3978 u14 14)⟩,⟨(R u7 Z1146 7),(R u101 Z2316 101),Z3322,Z4063⟩⟩,⟨⟨⟨Z179,Z4145,Z179,Z179⟩,Z1585,(R Z2644 u123 123),Z3759⟩,⟨Z535,Z1853,Z2764,Z3928⟩,⟨Z880,Z2112,(R u59 (R u57 Z3003 57) 59),Z3995⟩,⟨Z1193,Z2361,Z3403,Z4079⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4161,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2660,Z3828⟩,⟨(R Z646 u69 69),(R u101 Z1898 101),Z2792,Z3945⟩,⟨(R Z992 u28 28),Z2201,(R u121 Z3138 121),Z4014⟩,⟨Z1223,Z2409,Z3510,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2485 u128 128),Z3620⟩,⟨(R u71 Z369 71),Z1750,Z2686,Z3879⟩,⟨Z775,(R u37 (R u7 Z1973 7) 37),Z2841,(R Z3966 u14 14)⟩,⟨Z1083,Z2264,Z3252,Z4051⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4133,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u94 Z1550 94),(R Z2588 u122 122),Z3689⟩,⟨(R u90 (R u74 Z486 74) 90),Z1813,(R u101 Z2734 101),Z3913⟩,⟨Z807,Z2052,(R Z2906 u128 128),Z3983⟩,⟨(R u71 Z1163 71),Z2329,Z3335,Z4067⟩⟩,⟨⟨⟨Z186,Z4149,Z186,Z186⟩,Z1590,Z2648,Z3776⟩,⟨Z546,Z1870,Z2770,Z3932⟩,⟨Z943,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R u59 (R u57 Z3013 57) 59),Z4000⟩,⟨Z1197,Z2370,Z3434,Z4085⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4165,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1657 u92 92) u128 128),Z2664,Z3854⟩,⟨(R u7 Z707 7),Z1905,Z2801,Z3949⟩,⟨Z1002,Z2211,(R u121 Z3149 121),Z4035⟩,⟨Z1227,Z2420,Z3527,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u94 (R u90 Z1531 90) 94),(R u121 Z2519 121),Z3651⟩,⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z1755,Z2690,(R Z3897 u14 14)⟩,⟨(R Z782 u14 14),(R u101 (R u71 Z1999 71) 101),Z2856,(R Z3970 u14 14)⟩,⟨(R Z1102 u30 30),Z2268,(R (R Z3259 u123 123) u128 128),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4137,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1556,(R (R Z2593 u82 82) u122 122),Z3712⟩,⟨Z497,Z1830,(R u101 Z2746 101),Z3920⟩,⟨(R u65 Z849 65),Z2056,(R Z2911 u128 128),Z3987⟩,⟨(R u71 Z1172 71),Z2340,Z3373,Z4071⟩⟩,⟨⟨⟨Z191,Z4153,Z191,Z191⟩,Z1597,Z2652,Z3783⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 Z1885 37),Z2776,Z3936⟩,⟨Z952,(R u74 Z2152 74),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4005⟩,⟨Z1205,Z2377,Z3443,Z4089⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1692 65) 101),Z2674,Z3861⟩,⟨(R u71 Z736 71),(R u37 Z1912 37),Z2806,Z3953⟩,⟨(R Z1021 u92 92),(R Z2221 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4039⟩,⟨Z1341,Z2434,Z3545,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 (R u90 Z1537 90) 94),(R u121 Z2532 121),Z3656⟩,⟨(R u90 (R u74 Z472 74) 90),Z1761,Z2694,Z3901⟩,⟨Z791,Z2028,(R Z2883 u64 64),(R Z3974 u14 14)⟩,⟨(R u7 Z1132 7),Z2276,Z3317,Z4059⟩⟩,⟨⟨⟨Z155,Z4141,Z155,Z155⟩,Z1563,Z2630,Z3742⟩,⟨Z519,(R Z1842 u44 44),Z2755,Z3924⟩,⟨Z865,(R u121 Z2100 121),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3991⟩,⟨Z1182,(R Z2353 u14 14),Z3385,Z4075⟩⟩,⟨⟨⟨Z288,Z4157,Z288,Z288⟩,Z1606,Z2656,Z3823⟩,⟨Z579,(R u101 Z1891 101),Z2783,Z3940⟩,⟨Z966,(R Z2164 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4009⟩,⟨Z1215,Z2382,Z3479,Z4093⟩⟩,⟨⟨(R u7 Z335 7),Z1712,Z2678,Z3866⟩,⟨(R u71 Z745 71),(R u101 Z1933 101),Z2813,Z3957⟩,⟨Z1028,Z2254,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4043⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3612,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1447,Z2470,Z3617⟩,⟨(R u71 Z366 71),Z1732,Z2683,Z3876⟩,⟨Z764,Z1957,Z2834,(R Z3963 u14 14)⟩,⟨(R Z1073 u69 69),Z2259,(R u59 Z3230 59),Z4048⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4130,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u94 (R u90 Z1544 90) 94),(R (R Z2563 u49 49) u58 58),Z3665⟩,⟨(R u90 (R u74 Z482 74) 90),Z1788,(R u37 Z2710 37),Z3909⟩,⟨Z802,Z2049,Z2897,(R Z3979 u14 14)⟩,⟨(R u7 Z1148 7),(R u101 Z2320 101),Z3327,Z4064⟩⟩,⟨⟨⟨Z180,Z4146,Z180,Z180⟩,Z1586,(R Z2645 u123 123),Z3762⟩,⟨Z538,Z1865,Z2766,Z3929⟩,⟨Z917,Z2117,(R u59 (R u57 Z3010 57) 59),Z3996⟩,⟨Z1194,Z2362,Z3424,Z4080⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4162,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1631 u28 28) u64 64),Z2661,Z3829⟩,⟨(R u94 (R u74 Z690 74) 94),(R u101 Z1899 101),Z2793,Z3946⟩,⟨(R Z994 u28 28),Z2203,(R u121 Z3142 121),Z4015⟩,⟨Z1224,Z2411,Z3512,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1473 u25 25) u61 61),(R Z2486 u128 128),Z3632⟩,⟨Z386,Z1751,Z2687,Z3881⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),Z2843,(R Z3967 u14 14)⟩,⟨(R Z1097 u30 30),Z2265,Z3253,Z4052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4134,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1553,(R (R Z2589 u82 82) u122 122),Z3691⟩,⟨(R u74 Z488 74),Z1814,(R u101 Z2740 101),Z3914⟩,⟨Z810,Z2053,(R Z2907 u128 128),Z3984⟩,⟨(R u71 Z1165 71),Z2330,Z3337,Z4068⟩⟩,⟨⟨⟨Z187,Z4150,Z187,Z187⟩,Z1592,Z2649,Z3778⟩,⟨Z551,(R u37 Z1873 37),Z2771,Z3933⟩,⟨Z945,(R (R (R Z2142 u10 10) u41 41) u58 58),(R u59 (R u57 Z3014 57) 59),Z4001⟩,⟨Z1199,Z2372,Z3436,Z4086⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4166,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1659,Z2665,Z3858⟩,⟨(R u7 Z713 7),(R u37 Z1906 37),Z2803,Z3950⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z2217 u123 123),(R u121 Z3150 121),Z4036⟩,⟨Z1228,Z2427,Z3528,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u94 (R u90 Z1532 90) 94),(R u121 Z2523 121),Z3652⟩,⟨(R u74 (R u65 Z415 65) 74),Z1758,Z2691,(R Z3898 u14 14)⟩,⟨Z787,(R u101 (R u71 Z2000 71) 101),Z2859,(R Z3971 u14 14)⟩,⟨(R u94 Z1117 94),Z2269,(R (R Z3260 u123 123) u128 128),Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1557,Z2594,Z3713⟩,⟨Z499,Z1831,Z2748,Z3921⟩,⟨(R u65 Z853 65),Z2057,(R u121 Z2939 121),Z3988⟩,⟨(R u71 Z1174 71),Z2341,Z3375,Z4072⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4154,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1598,Z2653,Z3801⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z2778,Z3937⟩,⟨Z958,Z2154,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4006⟩,⟨Z1209,Z2378,Z3445,Z4090⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1698 65) 101),Z2675,Z3862⟩,⟨(R u71 Z739 71),(R u37 Z1913 37),Z2807,Z3954⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z2222 u123 123),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4040⟩,⟨(R (R Z1362 u25 25) u28 28),Z2435,Z3572,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4126,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u94 (R u90 Z1538 90) 94),Z2537,Z3658⟩,⟨(R u90 (R u74 Z476 74) 90),Z1762,Z2696,Z3905⟩,⟨Z794,Z2031,(R Z2884 u64 64),(R Z3975 u14 14)⟩,⟨(R u7 Z1137 7),(R u37 Z2285 37),Z3318,Z4060⟩⟩,⟨⟨⟨Z158,Z4142,Z158,Z158⟩,Z1579,Z2639,Z3746⟩,⟨Z522,(R Z1843 u44 44),Z2758,Z3925⟩,⟨Z868,(R u121 Z2102 121),(R u59 (R u57 Z3000 57) 59),Z3992⟩,⟨Z1184,Z2356,Z3386,Z4076⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4158,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1614,Z2657,Z3824⟩,⟨(R Z597 u92 92),(R u101 Z1892 101),Z2786,Z3941⟩,⟨Z970,Z2170,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4010⟩,⟨Z1217,Z2385,Z3501,Z4094⟩⟩,⟨⟨(R u7 Z339 7),Z1724,Z2679,Z3868⟩,⟨(R u71 Z748 71),(R u101 Z1934 101),Z2815,Z3958⟩,⟨Z1032,Z2255,(R u94 Z3193 94),Z4044⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z3613,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2482 u128 128),Z3618⟩,⟨(R u71 Z367 71),Z1734,Z2684,Z3877⟩,⟨Z765,(R u37 (R u7 Z1962 7) 37),Z2837,(R Z3964 u14 14)⟩,⟨(R Z1075 u69 69),Z2261,Z3231,Z4049⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u94 (R u90 Z1545 90) 94),(R (R Z2565 u49 49) u58 58),Z3668⟩,⟨(R u90 (R u74 Z483 74) 90),Z1791,(R (R Z2722 u49 49) u61 61),Z3910⟩,⟨Z803,Z2050,Z2898,Z3980⟩,⟨(R u7 Z1149 7),(R u101 Z2322 101),Z3328,Z4065⟩⟩,⟨⟨⟨Z183,Z4147,Z183,Z183⟩,Z1588,(R Z2646 u123 123),Z3763⟩,⟨Z540,Z1867,Z2767,Z3930⟩,⟨Z919,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u59 (R u57 Z3011 57) 59),Z3997⟩,⟨Z1195,Z2368,Z3427,Z4083⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4163,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2662,Z3830⟩,⟨(R u94 (R u74 Z697 74) 94),(R u101 Z1901 101),Z2795,Z3947⟩,⟨(R Z995 u28 28),Z2205,(R u121 Z3143 121),Z4016⟩,⟨Z1225,Z2414,Z3514,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 Z1475 94),(R Z2487 u128 128),Z3635⟩,⟨Z387,Z1752,Z2688,Z3895⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),Z2850,(R Z3968 u14 14)⟩,⟨(R Z1098 u30 30),Z2266,Z3257,Z4053⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1554,(R (R Z2591 u82 82) u122 122),Z3708⟩,⟨Z493,Z1817,(R u101 Z2742 101),Z3916⟩,⟨(R u1 Z814 1),Z2054,(R Z2909 u128 128),Z3985⟩,⟨(R u71 Z1167 71),Z2332,Z3339,Z4069⟩⟩,⟨⟨⟨Z189,Z4151,Z189,Z189⟩,Z1594,Z2650,Z3780⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u37 Z1879 37),Z2772,Z3934⟩,⟨Z947,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u59 (R u57 Z3015 57) 59),Z4002⟩,⟨Z1200,Z2373,Z3437,Z4087⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4167,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2666,Z3859⟩,⟨(R u7 Z716 7),(R u37 Z1907 37),Z2804,Z3951⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z2219 u123 123),Z3155,Z4037⟩,⟨Z1229,Z2430,Z3530,Z4103⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,(R u94 (R u90 Z1533 90) 94),(R u121 Z2525 121),Z3653⟩,⟨(R u65 Z424 65),Z1759,Z2692,Z3899⟩,⟨Z788,Z2011,(R Z2880 u64 64),(R Z3972 u14 14)⟩,⟨(R Z1125 u82 82),Z2271,(R (R Z3262 u123 123) u128 128),Z4057⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1560,Z2626,Z3715⟩,⟨Z500,Z1834,Z2753,Z3922⟩,⟨(R u65 Z856 65),(R u121 Z2093 121),(R u121 Z2940 121),Z3989⟩,⟨(R u71 Z1175 71),Z2346,Z3382,Z4073⟩⟩,⟨⟨⟨Z285,Z4155,Z285,Z285⟩,Z1600,Z2654,Z3810⟩,⟨(R u74 Z576 74),(R u101 Z1889 101),Z2780,Z3938⟩,⟨Z961,(R u74 Z2158 74),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4007⟩,⟨Z1212,Z2380,Z3469,Z4091⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1703 65) 101),Z2676,Z3863⟩,⟨(R u71 Z740 71),(R u37 Z1915 37),Z2808,Z3955⟩,⟨Z1023,Z2251,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4041⟩,⟨Z1384,(R (R Z2456 u44 44) u64 64),Z3589,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4127,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 (R u90 Z1539 90) 94),Z2541,Z3660⟩,⟨(R u90 (R u74 Z478 74) 90),Z1763,Z2698,Z3906⟩,⟨Z798,Z2033,(R Z2885 u64 64),(R Z3976 u14 14)⟩,⟨(R u7 Z1139 7),(R u101 Z2304 101),Z3319,Z4061⟩⟩,⟨⟨⟨Z159,Z4143,Z159,Z159⟩,Z1580,(R Z2641 u123 123),Z3754⟩,⟨Z525,(R Z1844 u44 44),Z2760,Z3926⟩,⟨Z876,(R u121 Z2106 121),(R u59 (R u57 Z3001 57) 59),Z3993⟩,⟨Z1187,Z2358,Z3388,Z4077⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4159,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1627 u28 28) u30 30),Z2658,Z3825⟩,⟨Z612,(R u101 Z1895 101),Z2790,Z3943⟩,⟨Z989,(R (R Z2192 u41 41) u44 44),(R u121 Z3132 121),Z4012⟩,⟨Z1220,Z2392,Z3506,Z4095⟩⟩,⟨⟨(R u7 Z343 7),Z1726,Z2680,Z3873⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),Z2831,Z3959⟩,⟨Z1056,Z2256,(R (R Z3205 u122 122) u128 128),Z4045⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z2462,Z3614,Z4111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
