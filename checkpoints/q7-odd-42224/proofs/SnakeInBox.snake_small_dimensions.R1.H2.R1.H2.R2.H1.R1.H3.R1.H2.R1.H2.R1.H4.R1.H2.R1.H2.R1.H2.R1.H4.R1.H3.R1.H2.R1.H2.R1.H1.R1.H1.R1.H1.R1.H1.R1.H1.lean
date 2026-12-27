import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2450193 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 127005875314855) (lf 414377900465750036) (lf 141303956185273)) (node (lf 5435957261) (lf 16040468655) (lf 139103053766869) (lf 3326221)) (node (lf 100066162565266) (lf 136901614297257) (lf 8781695141208057757862) (lf 116558702215196)) (node (lf 123705863954589) (lf 1638599) (lf 139104127393965) (lf 138552693194836))) (node (node (lf 11074117765) (lf 101716705222823) (lf 53332287332377) (lf 8255266875)) (node (lf 1812127763) (lf 3959873587) (lf 14967062686) (lf 3260711)) (node (lf 6789122479188201341064) (lf 105015911211163) (lf 7047258153) (lf 126455112319016)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 7449976913) (lf 11208532131))) (node (node (lf 92919001325701) (lf 10994736874783114616866) (lf 136903761928345) (lf 141304224653501)) (node (lf 46732801155093) (lf 3557179428) (lf 6913040483) (lf 3342667)) (node (lf 1286173) (lf 139100905971869) (lf 136904835670185) (lf 109963242962996)) (node (lf 55528894341157) (lf 15906480325) (lf 2056439) (lf 55528894341157))) (node (node (lf 9887797121271134789636) (lf 130304812916909) (lf 68725718605909) (lf 17249009888)) (node (lf 117110136316053) (lf 64874877435942) (lf 130307766132901) (lf 100065759117336)) (node (lf 6375596055) (lf 11953868503918762827780) (lf 68726792478821) (lf 109963645616186)) (node (lf 125906229502117) (lf 123159329734800) (lf 974903) (lf 125906229502117)))) (node (node (node (lf 10872832132) (lf 1035923583082487970) (lf 121510330785989) (lf 1153058410315186360)) (node (lf 10805715085) (lf 12819226791) (lf 123709890928797) (lf 3260687)) (node (lf 396334361072549908) (lf 136901614280857) (lf 1908841) (lf 126454307012636)) (node (lf 123705863938193) (lf 48933703852101) (lf 909419) (lf 2031736))) (node (node (lf 13221798021) (lf 6789194545579406164104) (lf 53332287234073) (lf 16980598971)) (node (lf 10403111059) (lf 3959840787) (lf 436900847076180048) (lf 3260715)) (node (lf 7969822190145161576584) (lf 9224227824150620029082) (lf 8121032777) (lf 100067101294636)) (node (lf 15235113123) (lf 1925339) (lf 7248609360) (lf 15235113123))) (node (node (lf 110511187435657) (lf 129205167038635) (lf 6241869851) (lf 1153060609606779068)) (node (lf 83418980732527781374738436) (lf 103916265447589) (lf 15504023779) (lf 3277149)) (node (lf 86322065875085) (lf 1135011022429847708) (lf 7315742763) (lf 125356405981236)) (node (lf 99517145063587) (lf 15906480269) (lf 2056419) (lf 99517145063587))) (node (node (lf 112710479093893) (lf 8707709976289488486564) (lf 68725987057749) (lf 3219847)) (node (lf 117110136283269) (lf 105015777091735) (lf 1062977070778040484) (lf 1245208)) (node (lf 12819095707) (lf 125908377215173) (lf 7315693613) (lf 138550948364346)) (node (lf 8412526040113556504708) (lf 14698586323) (lf 16577781943) (lf 8412526040113556504708)))) (node (node (node (lf 4630618117) (lf 57727112241189) (lf 990910679573217476) (lf 2056315)) (node (lf 14026940553) (lf 97318390276241) (lf 139103053717709) (lf 3293463)) (node (lf 84122774184073) (lf 1116994424628641944) (lf 57731273498665) (lf 98967321215016)) (node (lf 1008894837821472912) (lf 3837319128084159954952) (lf 7449960551) (lf 136354475212896))) (node (node (lf 40133852209157) (lf 8560118009301034123400) (lf 136904298930389) (lf 68727664902236)) (node (lf 29138736029715) (lf 12148170899) (lf 141302345474257) (lf 3178821)) (node (lf 32437539397651) (lf 103916399665325) (lf 128108608659657) (lf 1409068)) (node (lf 29139809902627) (lf 6241787981) (lf 974899) (lf 29139809902627))) (node (node (lf 900803498022609028) (lf 1053937981860438178) (lf 14832853203) (lf 7986864223)) (node (lf 99516339626131) (lf 846777897163571364) (lf 15504007331) (lf 3285391)) (node (lf 6936696433977169445004) (lf 105015844126878) (lf 16846266603) (lf 109963377180726)) (node (lf 125906229436579) (lf 6510223437) (lf 1859763) (lf 125906229436579))) (node (node (lf 385041) (lf 1433647) (lf 68725718556749) (lf 3285391)) (node (lf 17044108140563) (lf 9076653869361651925142) (lf 1892455) (lf 136349643374616)) (node (lf 6509830175) (lf 117111747289221) (lf 68726792429645) (lf 126457259802696)) (node (lf 56628540153895) (lf 1744981) (lf 8121139288) (lf 56628540153895)))) (node (node (node (lf 10000343173) (lf 468396903785332744) (lf 990910679573102740) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 1826911) (lf 3277083)) (node (lf 119307280507017) (lf 67074169126938) (lf 66527500754985) (lf 116559507521576)) (node (lf 2885984291) (lf 128106595131529) (lf 16040935654) (lf 138553766936676))) (node (node (lf 40134926082057) (lf 32438747504683) (lf 136903762026649) (lf 8389492828)) (node (lf 29139004497941) (lf 12550824099) (lf 8302034753247350751392) (lf 3195211)) (node (lf 102814874558611) (lf 139100906021037) (lf 128108608430249) (lf 136350985551916)) (node (lf 55528357437477) (lf 14027432133) (lf 811091) (lf 55528357437477))) (node (node (lf 24740957921293) (lf 59376648093708) (lf 9224371956933029675162) (lf 7919747166)) (node (lf 99516339658901) (lf 846777897163456660) (lf 486445941139456036) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 55531042054213) (lf 9224444023324234498218) (lf 125356540198966)) (node (lf 99517145063557) (lf 6510223377) (lf 991351) (lf 99517145063557))) (node (node (lf 1433759) (lf 60476293988390) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 1252030385236402194) (lf 101717107974313) (lf 4353900032388126785574) (lf 98966515908636)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 139104127639725) (lf 123159530176596)) (node (lf 96218610196643) (lf 51132995510293) (lf 141303956299993) (lf 96218610196643))))) (node (node (node (node (lf 1204357) (lf 127005875298467) (lf 414379549934518292) (lf 141303956054201)) (node (lf 5435957257) (lf 11745452199) (lf 139103053766813) (lf 3162383)) (node (lf 1253401) (lf 136901614297241) (lf 9076843046387410583718) (lf 1277980)) (node (lf 123705863954585) (lf 15436677319) (lf 1067481769849749676) (lf 1835104))) (node (node (lf 13221601413) (lf 128104447402121) (lf 48933972287513) (lf 8255135803)) (node (lf 10134659219) (lf 3691405347) (lf 1843297) (lf 3309863)) (node (lf 7969714099905612644488) (lf 138001528610971) (lf 66527500738633) (lf 136350717116456)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 7382859880) (lf 11476967587))) (node (node (lf 110511187370117) (lf 10994736881380318601250) (lf 1008925627771322520) (lf 141304224522429)) (node (lf 29139004465157) (lf 3557179412) (lf 7181475939) (lf 3178833)) (node (lf 51129237020685) (lf 139100905906333) (lf 1049465172316979368) (lf 116560312827956)) (node (lf 55528894275589) (lf 13758931085) (lf 2023651) (lf 55528894275589))) (node (node (lf 86321394720901) (lf 130304812884133) (lf 51133398294557) (lf 3162371)) (node (lf 99516339626117) (lf 64874877435926) (lf 128108474179749) (lf 102264782405656)) (node (lf 10805829783) (lf 11953940561512800755716) (lf 59930565189677) (lf 116560715481146)) (node (lf 125905692565637) (lf 1728595) (lf 7986798647) (lf 125905692565637)))) (node (node (node (lf 1089541) (lf 1035927981531652258) (lf 117112149942421) (lf 1153058410315055288)) (node (lf 11879456909) (lf 16040452263) (lf 139103322218701) (lf 3326223)) (node (lf 396330512580509704) (lf 136901614182553) (lf 7047274597) (lf 136349911810076)) (node (lf 123705863905425) (lf 44535120437257) (lf 7449960495) (lf 2064508))) (node (node (lf 7231862348606289805445) (lf 8560118009301034123428) (lf 66526963769369) (lf 16846250171)) (node (lf 14161207443) (lf 12282405043) (lf 436900847076180000) (lf 3309867)) (node (lf 7969822190145161560200) (lf 9224227824150619963546) (lf 8121032745) (lf 102266124582956)) (node (lf 8338730055520019054755) (lf 15705260236) (lf 1007735) (lf 8338730055520019054755))) (node (node (lf 110512261177481) (lf 102816082649251) (lf 6376087579) (lf 1139548160517701820)) (node (lf 86321931657363) (lf 103916265447573) (lf 15772459235) (lf 3211615)) (node (lf 121506572230805) (lf 1135011022027194524) (lf 7449960547) (lf 126455917625396)) (node (lf 125905424130211) (lf 1712209) (lf 2056403) (lf 125905424130211))) (node (node (lf 112711552966797) (lf 8707709976289488486540) (lf 53332555767837) (lf 3227907)) (node (lf 7822122132367603810436) (lf 105015642742935) (lf 1044961022799544484) (lf 123155503644696)) (node (lf 12819095703) (lf 117111478853765) (lf 8389501005) (lf 1638472)) (node (lf 1368103) (lf 14295916691) (lf 2039929) (lf 1368103)))) (node (node (node (lf 2483200005) (lf 57727112224777) (lf 990910679573217428) (lf 1024123)) (node (lf 11879587985) (lf 97318457409680) (lf 121510330736797) (lf 3326231)) (node (lf 101715094462613) (lf 1531963) (lf 8121032807) (lf 100066832859176)) (node (lf 1008894837687255184) (lf 119310502125765) (lf 7449960495) (lf 138553498501216))) (node (node (lf 22541666230281) (lf 8560118009301034107016) (lf 123709622493337) (lf 8389607532)) (node (lf 46730922074131) (lf 12550856883) (lf 141302345474209) (lf 3227975)) (node (lf 50031738724379) (lf 103916399665309) (lf 128108608659625) (lf 123156845821996)) (node (lf 55528894275619) (lf 5436448781) (lf 1007715) (lf 55528894275619))) (node (node (lf 900812294115631236) (lf 1417261) (lf 14832853147) (lf 8188248174)) (node (lf 117108525670547) (lf 846777897163571348) (lf 15772442787) (lf 3252619)) (node (lf 8117414157133615939732) (lf 105015575691422) (lf 15906726059) (lf 116560447045686)) (node (lf 99517413531813) (lf 6510223433) (lf 1728691) (lf 99517413531813))) (node (node (lf 148437157003280) (lf 3154468903) (lf 51132995575837) (lf 3293443)) (node (lf 30238247673875) (lf 9076626847213796245654) (lf 56631493189671) (lf 138548666662936)) (node (lf 2214830105) (lf 125908377182341) (lf 68726792429613) (lf 136352864600136)) (node (lf 56628540203047) (lf 51132995624981) (lf 66528373178456) (lf 56628540203047)))) (node (node (node (lf 11074084997) (lf 57177356419080) (lf 1777753) (lf 1007723)) (node (lf 1204243) (lf 3959857203) (lf 6510338139) (lf 3326235)) (node (lf 101715631349909) (lf 67074169061402) (lf 57731273269289) (lf 1376296)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 16040935598) (lf 136354877866086))) (node (node (lf 9740205143287027277828) (lf 58827026571307) (lf 136904298930377) (lf 141304224768237)) (node (lf 46731190542357) (lf 12550824083) (lf 9445746397716005191840) (lf 3244363)) (node (lf 120409073885339) (lf 139100906021021) (lf 136904835899593) (lf 138550008840236)) (node (lf 29139809902597) (lf 14832771277) (lf 811059) (lf 29139809902597))) (node (node (lf 24740957888517) (lf 95119232770189) (lf 1810525) (lf 141304224751841)) (node (lf 117108525703317) (lf 1499191) (lf 468429893160960036) (lf 92369177608216)) (node (lf 1302559) (lf 55530236715013) (lf 1941613) (lf 126456051843126)) (node (lf 125906229469349) (lf 12396644407632368042000) (lf 8121147495) (lf 125906229469349))) (node (node (lf 11678236816) (lf 11879702699) (lf 123709890978005) (lf 3326217)) (node (lf 100615582834835) (lf 101717107974297) (lf 128108608643239) (lf 100066027552796)) (node (lf 6509830169) (lf 1026937276964839556) (lf 139104127590605) (lf 125358553464916)) (node (lf 100616656707747) (lf 414379549934633028) (lf 141303956299961) (lf 100616656707747))))) (node (node (node (node (lf 1335429) (lf 127005875364007) (lf 121510599237843) (lf 136904835801273)) (node (lf 360305563516633096) (lf 12819226795) (lf 123709890928845) (lf 3211535)) (node (lf 13745439023113) (lf 101716973658265) (lf 9076870068535266164902) (lf 123155772080156)) (node (lf 88521223381137) (lf 1884359) (lf 1135037413930401964) (lf 1867876))) (node (node (lf 11074183301) (lf 101716168319113) (lf 66526426865689) (lf 16980599019)) (node (lf 10403094675) (lf 3691405331) (lf 53332690051161) (lf 3195179)) (node (lf 7969822190145161576596) (lf 7010609527555859234970) (lf 66527500738601) (lf 138549740404776)) (node (lf 15235063971) (lf 181426532859980) (lf 7382859856) (lf 15235063971))) (node (node (lf 110512261111941) (lf 102816082665643) (lf 1794139) (lf 1153060609606910172)) (node (lf 46732801187861) (lf 29140413874196) (lf 6778806307) (lf 3211601)) (node (lf 414348759850450956) (lf 851282596235411612) (lf 1117020815994978472) (lf 1474612)) (node (lf 88255274378863047984037892) (lf 15906611405) (lf 2023635) (lf 88255274378863047984037892))) (node (node (lf 95118293082253) (lf 130303739076749) (lf 68725718605853) (lf 3187075)) (node (lf 117108525670533) (lf 64874877337622) (lf 130307497435301) (lf 109961363914776)) (node (lf 12819112095) (lf 117111747322053) (lf 8389501029) (lf 1523770)) (node (lf 125906229436549) (lf 6107603027) (lf 16712130791) (lf 125906229436549)))) (node (node (node (lf 2483101701) (lf 1384489) (lf 119311307415701) (lf 1121531562716496056)) (node (lf 10805715081) (lf 16040583343) (lf 123709890863261) (lf 3178773)) (node (lf 396334361072549896) (lf 833265998702641304) (lf 66527500755045) (lf 138548935098396)) (node (lf 1008894837821505688) (lf 3837319128084159971396) (lf 909415) (lf 125359358771296))) (node (node (lf 1122313) (lf 8560081976655523119240) (lf 66526426767385) (lf 16846119099)) (node (lf 14161240211) (lf 12550840499) (lf 436900846807679008) (lf 3326251)) (node (lf 1269787) (lf 9224218816401005428890) (lf 7047028777) (lf 109962706092076)) (node (lf 1351717) (lf 1679437) (lf 974947) (lf 1351717))) (node (node (lf 110512261243017) (lf 129205167055019) (lf 8255135771) (lf 1153060608667254972)) (node (lf 99516071190675) (lf 101716973625493) (lf 15369789603) (lf 3318163)) (node (lf 121506572230797) (lf 105015911309487) (lf 7449960491) (lf 136351522422836)) (node (lf 99517413499043) (lf 53331750395977) (lf 2056371) (lf 99517413499043))) (node (node (lf 918828891648401540) (lf 8707709974640019669132) (lf 53332555702301) (lf 3252619)) (node (lf 7822230218758660702340) (lf 7010591510958326464662) (lf 1062975421309026468) (lf 125354526933016)) (node (lf 14966841503) (lf 125907571875973) (lf 8389500973) (lf 123158724870216)) (node (lf 30239321546787) (lf 14698569875) (lf 66528373178456) (lf 30239321546787)))) (node (node (node (lf 4630814725) (lf 22542538801160) (lf 972894631594852500) (lf 8389615723)) (node (lf 14027071633) (lf 97318457376912) (lf 139103053717661) (lf 3195163)) (node (lf 119307280507029) (lf 32438948806682) (lf 7047274569) (lf 102265856147496)) (node (lf 1335331) (lf 128107132035271) (lf 7449927727) (lf 126459138850916))) (node (node (lf 40133852274697) (lf 1400875) (lf 136903762026697) (lf 8389607516)) (node (lf 29139004465171) (lf 12282388643) (lf 141302345375905) (lf 3342663)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 136904835915977) (lf 125355869110316)) (node (lf 29140078370853) (lf 6241755205) (lf 1007699) (lf 29140078370853))) (node (node (lf 1155085) (lf 59376648142884) (lf 14967070931) (lf 8188248158)) (node (lf 117110136283283) (lf 828761849185206420) (lf 59930430971941) (lf 3187075)) (node (lf 8117414157133615939724) (lf 1613893) (lf 16846282987) (lf 1490998)) (node (lf 95119098552453) (lf 53331750363153) (lf 1126035161941164210) (lf 95119098552453))) (node (node (lf 1302673) (lf 7449468971) (lf 68725718556701) (lf 3318163)) (node (lf 30238650343447) (lf 9076653869361651826838) (lf 4353927054535982596166) (lf 92369446043676)) (node (lf 6509830173) (lf 1026937276964864197) (lf 139104127639781) (lf 138551887888456)) (node (lf 10847144907794660253730) (lf 46734814781461) (lf 8121024600) (lf 10847144907794660253730)))) (node (node (node (lf 13221568645) (lf 57177356402696) (lf 53332287332425) (lf 1007707)) (node (lf 1543675923) (lf 3557187619) (lf 6510338079) (lf 3178789)) (node (lf 101715094446217) (lf 549471593488007194) (lf 8121032805) (lf 123156577386536)) (node (lf 6644129827) (lf 7969930299079227113608) (lf 16040902830) (lf 138553901154406))) (node (node (lf 84122371432581) (lf 32438613270563) (lf 123709622395033) (lf 141304224768189)) (node (lf 29138736029701) (lf 1482805) (lf 9445746396616225063072) (lf 3260747)) (node (lf 120409073868947) (lf 103915996946589) (lf 136904835899561) (lf 100067638165556)) (node (lf 55528894308389) (lf 15906513101) (lf 679987) (lf 55528894308389))) (node (node (lf 42334217805837) (lf 130303739125925) (lf 53332555817045) (lf 17249042680)) (node (lf 99516071190661) (lf 30239992635415) (lf 486445941139210276) (lf 94568200896536)) (node (lf 2080595991) (lf 55531042086981) (lf 7315742821) (lf 136351656640566)) (node (lf 125905424130181) (lf 123709085524113) (lf 8121147447) (lf 125905424130181))) (node (node (lf 1187857) (lf 11879702695) (lf 139103322218715) (lf 3178765)) (node (lf 100615985504407) (lf 136901614297269) (lf 9076870068535266394310) (lf 102265050841116)) (node (lf 6509830161) (lf 21878079559) (lf 139104127590573) (lf 126458065109076)) (node (lf 127004935774371) (lf 414379549934632980) (lf 136905775325369) (lf 127004935774371))))) (node (node (node (node (lf 1335443) (lf 819750800968704162) (lf 119311307530437) (lf 1153058410315186392)) (node (lf 9731940489) (lf 16040452267) (lf 139103322218709) (lf 3244303)) (node (lf 48929945346057) (lf 136901614280873) (lf 9076870067985174806694) (lf 125354795368476)) (node (lf 123705863938201) (lf 1646665) (lf 1957999) (lf 1884262))) (node (node (lf 13221666949) (lf 128104447385737) (lf 66526963769417) (lf 16980599003)) (node (lf 14161191059) (lf 3959840803) (lf 53332690051153) (lf 3244331)) (node (lf 7969822186296669536392) (lf 9224227824150620029098) (lf 57731139051561) (lf 98967589650476)) (node (lf 11476983971) (lf 1925325) (lf 7382827088) (lf 11476983971))) (node (node (lf 92919001391241) (lf 102815948431523) (lf 6376104027) (lf 1153060609606910140)) (node (lf 46732801122309) (lf 3557064724) (lf 13060772241828668530722) (lf 3342673)) (node (lf 121506840682651) (lf 1135011022429913260) (lf 7449976939) (lf 123157382692916)) (node (lf 95119098552483) (lf 14832738445) (lf 2023603) (lf 95119098552483))) (node (node (lf 95118293049477) (lf 6936768500368374268044) (lf 53332555767885) (lf 3195139)) (node (lf 117110136348821) (lf 105015777091751) (lf 1062977070778040516) (lf 116558433779736)) (node (lf 10671579287) (lf 125907840344261) (lf 7315693645) (lf 123157785346106)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 16712130743) (lf 8412490009117514285188)))) (node (node (node (lf 2483134469) (lf 22542605918217) (lf 121510330671253) (lf 1153058409375531192)) (node (lf 11879456905) (lf 97318524526761) (lf 139103322218653) (lf 3211543)) (node (lf 396334361072533512) (lf 1116994424628740264) (lf 57731273498697) (lf 94569274638376)) (node (lf 1008894837821505680) (lf 3837319128084159971336) (lf 909359) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 8560118005452542083208) (lf 123709622493385) (lf 2072701)) (node (lf 1220629) (lf 12148170915) (lf 436899747296051232) (lf 3350935)) (node (lf 32437673631771) (lf 9224227823600260169882) (lf 136904835916005) (lf 116559775957036)) (node (lf 24741763391523) (lf 5436448837) (lf 974931) (lf 24741763391523))) (node (node (lf 756688309946753156) (lf 129205167022243) (lf 4501428942933745877018) (lf 8255299679)) (node (lf 117108257235091) (lf 103915996881045) (lf 15772475619) (lf 3342691)) (node (lf 103914654638229) (lf 105015911309471) (lf 16040960235) (lf 138550545711156)) (node (lf 125905692565667) (lf 5436448841) (lf 1859795) (lf 125905692565667))) (node (node (lf 253969) (lf 8707709976289488437388) (lf 68725987057693) (lf 3260675)) (node (lf 1237015) (lf 9076653869361651925158) (lf 1062977070777794724) (lf 126454038577176)) (node (lf 1318945) (lf 125908377247941) (lf 7315497005) (lf 125357748158536)) (node (lf 30239724216359) (lf 119860996235410) (lf 8121139304) (lf 30239724216359)))) (node (node (node (lf 9463472261) (lf 57177356419108) (lf 990909030104334484) (lf 8389615707)) (node (lf 14027202705) (lf 1466419) (lf 139103053652125) (lf 3244315)) (node (lf 101715631349911) (lf 67074169126954) (lf 7047274537) (lf 109962437656616)) (node (lf 2617548835) (lf 119310502125705) (lf 131407411994799) (lf 136354743648356))) (node (node (lf 40134926016521) (lf 25841543503907) (lf 119311307448473) (lf 68727664902236)) (node (lf 46732801122323) (lf 12282388627) (lf 9445746397716005191888) (lf 3162443)) (node (lf 102815008792731) (lf 103916399599773) (lf 136904835915945) (lf 126455380754476)) (node (lf 24741763391493) (lf 7315628109) (lf 1007667) (lf 24741763391493))) (node (node (lf 24740152582149) (lf 486413501586505740) (lf 14698569883) (lf 8188182622)) (node (lf 86321931657349) (lf 846776247694688404) (lf 486445941139456068) (lf 3219847)) (node (lf 8117414155484147122316) (lf 55530505183301) (lf 16040943787) (lf 123157516910646)) (node (lf 125905692598437) (lf 5436416017) (lf 2023543) (lf 125905692598437))) (node (node (lf 1433745) (lf 7449468967) (lf 105180088500219139439820828) (lf 3326211)) (node (lf 1252017190694215698) (lf 9076653868811560468630) (lf 4353927054535982596134) (lf 94568469331996)) (node (lf 2214797329) (lf 954875284611965060) (lf 130307900350637) (lf 1736788)) (node (lf 10847144912193109418018) (lf 48933972254741) (lf 141303956300009) (lf 10847144912193109418018)))) (node (node (node (lf 10000375941) (lf 101716168335525) (lf 66526963769429) (lf 1007675)) (node (lf 3422724115) (lf 3557187603) (lf 1576312652513886238) (lf 3211559)) (node (lf 119309428072601) (lf 105016045559979) (lf 7047258185) (lf 125355600674856)) (node (lf 3615787041520735256611) (lf 8560262138234951729288) (lf 7449976937) (lf 138555109113976))) (node (node (lf 92918464454789) (lf 58827831877675) (lf 136904298930329) (lf 141304224653533)) (node (lf 46730922074117) (lf 29140413874196) (lf 1859683) (lf 3293515)) (node (lf 981871590655615122) (lf 139100905971885) (lf 128108474212521) (lf 102266661453876)) (node (lf 55528088969221) (lf 14832738501) (lf 549504032302579762) (lf 55528088969221))) (node (node (lf 9887797112474236461060) (lf 130304007577765) (lf 68725987057755) (lf 17249042656)) (node (lf 117108257235077) (lf 30239925518358) (lf 128108474425541) (lf 98966247473176)) (node (lf 6375596059) (lf 55531042021381) (lf 8389501035) (lf 138550679928886)) (node (lf 99517413499013) (lf 114912656949392) (lf 974951) (lf 99517413499013))) (node (node (lf 1140957193) (lf 12819243183) (lf 123709890977949) (lf 3244301)) (node (lf 86871620378770) (lf 101717107875993) (lf 9076870068535266394278) (lf 109961632350236)) (node (lf 88521357631641) (lf 21878325319) (lf 130307497500845) (lf 136353669906516)) (node (lf 100617059377319) (lf 396363501956268052) (lf 141303956185305) (lf 100617059377319))))))
set_option maxRecDepth 524288 in
private def p2450193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23924a6c5e1114d21ee159887a929714a42fa48ef890a23ba45ac5db101d21c62bc88b4896b0acc4384095812a12d2425c2af109521fe150887e900f013440347e58bce1f92423c2af108d16e62dc877687770eec039494981ee223e000888f0d1d251e14f829d037619b2333c667000100fe01f8228928b02bc0a949438bd21752415c093105525062dd82c48d9f0a4403d44c78002131c33b86af0d9d24fe12383268d5b18ac193466b826a000433586968cf309041d286790d5924f621286e8927723e416143c7878a0f1c13549398a561ada49ac2b3066e24d249bc2b3126b18ac12483268be71b6c0de86ec87f7176c2f943f587ea0fea499c5870a0d24c606282c28d13199435843bb8da21a22195c3bb07c10c9619585cd064924be20f84250dd524b60de873492570a643db45b9883e1e0a1fac5b907ea136a494c1c1036a1c7a493c5af07f924961e985a88d1b14ac2f74045808a1a32491c6130c6924860e3824704cd247e12381aa923b04e40a9491b8c26195248cc065030a0562331c6d50cc6000248bc30705b1245623786348d831b041d24913860e1832488c2ad06620b5a487c65f0c151f9617e87e4921b156c325490b892a104a484c489085e1062414c2f305e20a244144907882a174c16b490585aa174c20a490388821504026839e920310ec30748ff8b6a0ff247ec299058123ee07a80f30f6920b60de882c91c70d6447148f98b7a0ff247bc1fb0ff923d62b286328d0b1a1403948f386161eea478c0e705a523be2e584bd07721042476c5350c0d23ae035826c8d8701cc36186d50d0522f62c088bc91d30f4c1c848e787a612ba35dc6bb0749239601c821c91c7130426b48e18c4a17242e0889891bf110430648dd86b2147c26e48db884205ec08448d9818a11ac46a48d789b616e41ff48d5883a0d6420148d383ae13a2468c5c1119f10ec466c53b0c0d232e21188c98072043a463c303118b10fc30548c381820ffa460c36f09d922fe0db821c8d7b1b24338c3a50ce21af245ec06b04dd22ee0f782e08f63172426587b10c8922e61b684ea916f0bcc0778108916b0ce4124826c912f132429988968f93226c0ee822f09d213ac1e0801d06ed060e0c187c89167109c2fa438f8a5a0f4c1c748b18bd21e1a457c31f069122b626c85b30c6522ae28881f1042d22a62db85b10ca5229e14c82e0914b175419783e902ce04fa44fc481113d228e24384310831228606082c68d1b077411740c98002032433186d50d19227e1f48416913b13241b4853109d5226e0ee837309d5226627e85030516166a44bc1cb09d122562aa85d49127037c20a46b78bb217ba332c6650d6e0e92448c29b0581223e36b8666911b0f642d44287870a14e41c041938a9e166c1468287064d06360c68075032519660608423058616f41ff46578cb216ac32b488b8c3e0c5a444c5b10b6e1952443c5d90be122162d984da91071d340de879691030a2c1408230896b058c25a487f8bc20b8a43ec5b70c6921ee438807b10f304dc1a7832890e30914438487786d2139a35cc6b9074921d62ad88738c2618ca438c34d064d21be0ed82d490db07ac0d5486b8cc21922434c2470659219e2d885f08cf319e43604865851e01ea431c33b0c912166185854110b1218621b80db0245217e2e784128d2b03441694669826a19a434a485d84620684119485b8bce183242cc4410c1d215e15d82b9001121560e5822e90a71764428c5090bdd213e2ee85ee909b1324273484b867e073416b48498afa13a2423c1cd107d21161e083bf0c89210e100822e9083074c41fc33f05a120f621f88109077184c2b986329073186431a48378c1a20d62f28384896b12d40c748338b820ca2418c36909d507e60e3828f03f208b2417c1fb056a0bca416c29905890bd62e382f4905709fc414c16500f5209e0e58008904b07241684823855e0b42348c3e9082519d633a869090430e841cf83b906f520362e784cd101a105240fc51d0bdd2076347881b8dae1a5240cc2b1019a0b4a334c6690d1e03da40bc57d0c8d1a9634786d70d4920562e784ea902714342f745f38a2617ca408c65b0c1d203e28985ee901b033c00446a98d321b44354480b81c210dc093480988821e22403c53f060a076c11746a18da21a82402c2fd0bce182a401c5e50a5e181a400c3070a7a183a3ffc073074a1a1436b86b88ffb0bbc179816b01fd1fee2e7840709d51fe624484128feb10c43fa47f7892a19223fac48708251fce2f2852f0c1117fe2ff84e308291fc618487ef887218323f6c2b101aa0b4a3f5c53d09d11fa609683188fcf03543d547e585560bc23f1c6290ba91f86264853309fd1f7e15887dd855e00223edc1d10fb3079400447d78556080417785030a0a1f56267828d0b351f4e1f485d48fa3033c1f584128f9f13ac3e584e88f9b11d431a47cb87820dda3e4c18b00f51f1e07382d68d1701cc33c868a8f8b019403d47c3836a0b023e0c1bd05811efe14d82c28f7b0c0c3ddc4390c151ee617e86088f6f178c0f882e08f6b000403986670dae1a12336c0010cd719b433547b385320b0a3d8c47d09160eaa3d7c001074a19ac36986ba8f5b121c32241818312060403d47ab83921ea60ec80088f4f068c004446d87a211b425747a58f06109c3b547a386d210423d0c1c90011) (ReplayFast.packedGroup 6 0x4b63b4807181821efa011c7650532008c09682750e5e06d415f80b9017a01c2096c7c30db9008e14c8253025a0eec13a870101720afc0dd8022877704b412982990282178430f887f114e222c18c86550ca603cc07a81ef03da153422581350d52090213ac0c1058504b614c86e7025a24c436c412d85320d0c30f8319058604b44a2401180221e2a038c87f01e601c211dc56911b901c64b4806f025d005e01c852d11d1004600b80110eca1ba41a1807112e106de004819f85621a52038c34305421edc2f0861f10fe0b8407a81eb03de1ddc18a86530caa161c239817b093601c432585c90f0e0eec27f81078a6a1daa038c55b0afa16243c285210b522234018c3d10ffd004600b80110dfa1d8c371873f02e602ec19f89710cb61d9c235842111f225d2008c01705b60a8401880110016178430f887f05c20c6432a816100c702840f689488063005c12982db0022002c011c2a10bc2187c43f812f05c2222c32980f300e207b42a6800180021aac12040178062041c3b280170dba1b7c352834101c606dc0ac860300420b6200bc19f0e5e1c9c1a080e302b2018c0348021002e008c16b82d90b9a192432d86030c021ccc1f083a302f61ed20cfc00b028221fc07980f512d1041e08386fd0e561d8c3718173033e02ec226823b0ec1041e018800b020e1ba4398887f01e603d44b489790eed041e018800b020e1ba20bbc5e511d9041e39885e10c3e21fc32a80f301ea12644b4862105421edc18a84bb0c0e041c47d8462820f041c3bb842112dd041e3bc8705020e25ba018c0310eca050415081770dba1b7c1a081b70cb619a20dbc2a10282192432686110ab60c6443f8275014205740db896882ef05dc1a087448fd305ec1dd47b587761cb2352c1410dba1b8c15087b70dde25ac334c6eb0bc2187c43f83f98caa0c640b0849b014219a21ddc421007214b41e988cb07220fe425741778542178430f887f05c2195407980f503de187c0a08319025a112c0aa813500aa1a6440d83bb0d9600cc0bb808507b2127a13ac319025a055402a825882631fa40a9403185b600c2097c5e1054221fc11c82e0802304c43c4841b04ea1bcc37186df0dce1b64150833f12e2180c32d88470dd6002423581750bc2187c04d82b105a602bc1708319028a100c25781ef03da04bc04080110f6909d620d82750eca106c38182a102e625d213ac2530ec61d0c3c0870105420cfc0b989710cb61de423685e10c3e222c17083190ca609d42a681ed026619e2098c7770f12094c4b986e30db20a842f0861f10fe0b8418c83170ca607bc0f68131025e153412086a501ed25ce3b28703054202ec0b987b7119625cc3c5897982e60a8432d897512ef10843c149758176043c084802f006608e44b34973862a182c303830d12e61e7429a877492e70cfc4b8438f807210a41c749718c921934312862712db16041d540318e361cc43aa80310dd218860cf8776847307bc310419f88361c0c05d8173021e042401780330eca0a8411c88fb03da06bc11e819e92d30a842f0861f11160c6432a823d12cb112c33546978d2e04d247dc033005e0a8417089650c4307b447d44638a12086c0f8846280631ddc3aa80310e36113639886e90eca041e21084230d66113408387888ac7187c32a41078f16108443f8315020e118c30384738cb61e0a231c5090a6a14ec10e81b90f2911363b987750eda1dc418a865b097a181c40183cb0a1225a43b7403180621c0c38d844d0dba1bcc37186f105421edc4b286ef12d61bac235817508da12bc25585e10c3e222c24e849b0ca60f642a687fe889b1cc411dc0bb02e604240878033005e08ec15181ed12cd08ee07980bb070e23ec336866303de1ac44b385bd07fa0ffc239846306c61aec0dc823b0ac6095218ac5e50f0d00c601886f70dfa1c2c36c86f50dfe0a8401c87b70e1214b410e81ad03721c1c01ac52f09921f3a018c96d0e1e1c5438b86db054202ec0b98109021e00c401a8239047a222a11cc0f301760a8433b88fb04720c5418b844d0b6a18841fe84730d8125b64b786f312da1bc24b7c0bb02e61d86084810f005e00e4019872d0ec2259415088fb03da06bc11e82e1033f16b40cf496d8dba1b8c37282a10f6e1bbc4b586eb08d605d4473496b8bca196c25e860710060f2c28486ed12d315a42d449678bc20b824b2c2a103de08e417085ab062d258e0b380a90201258619b806504cd257e2e5841292bb08b408e822a92b70acc12381c703f606ac2e182f305de03f41a6807b008e0a441144959848e1ab41d549578c5a1162216c76b085a1ba24aac4cb0ba9254e14e829f0cd925461e283c1082d1b3631686cd065121ee09b834f064920ce2e388328da3159438f445388a618b436887d785720cb236bc5cb08291b5637a81bd0e0d1b4e14c82e28da318b400486cd05760cb2280c5010b861412366c13d00111a7612483aa838b198c336869d0d7615c40e246bf8bd21f5a35cc33710f51ace15087b68d5f0a344a846778d5e19da34dc6af0d351a4e35786928d031abc340467b8d5e19ea1d2c6cd0749000636680008cdf1b4433746878da61aca341c6d70d71199e36b866680e71b5403943a58d7e0e92039c68300e519ce3438072800319cc000466f8cde000233bc677000125462a7859a8faf0be43eb494f8a5a)) (q (ReplayFast.packedGroup 6 0x2412500c61311e9237e18488de93ff11bc49149fd856a17a410182f693f7192c2e484e886ef133427584e90af60dda4f7c3d3095913d635485b309e919f631e89ef09cd01ce039867d00bd27e61a082d293ef163c32b49f58c3618743ff49f3899e17524f8c0df082a007409348938902104a1b5c36b112500c61ec80308a2306f428848e988ba119c47449ef80520dda4f6c5e50a6e18224f5c1c1058d27a61e9852d0b4d27961e989e493cf15a42d147c185321f02476c5e5086a23b2395c9710e55279620e84ae93c71934313897493c3120c1d549df8b0227762bc83aa93b7031416349d985920c32464c4291191275e23583d3083a05d425748c982f6232247bc2af05f223da4eac4e909de170c206860c93a70c1c0ed853d05aa171c30448c5861223124e8c6490c8e11f44ba49cf890e196c32449cd8bce0aac17e82d30c86182a00bc429002d272e0e781e30011270e32f8802920b0b5448282b1055e270a4e4c4c90a05271e24883aa938b10dc20a49c386e60022489c541122526fe14189be927f0ae449f49c1857604e419449bf834e09424dec02706f11b5e36b83bf12bd26ee2db865293730aac17d82f2936f093c0d549b5856a0a9615b800885470a8c152866693670da427589b18b9e1052318c6310c2a185c36049af837a22824d6c2d3039a0afa4d5c2ab05fa043408780ef015e0bcc4ce81eb035a08522b9c57311f50a2e2f2850309fa081e14582068f73179c3dc49a9863202844d3c3170632152409a869b0d81232e05d81731195240629d8900934b14ec21d8968934707840f281d1134306dc37b40238e12038c011499f8bea1bea4b4c5e712d1267617e82ab05a9152e2a585be889f1d0429a874a826704cc227466988d218d2011c0230e1115362a6866891770a8445d499b854203d4171437d8d761a1c1be49998bd2134410184fe91af0b4416c82b1055e17d21afc35f037e235a35ec1b10ccd11de2c48652863b1af423b415d82ba0c620cec5bf033a0c72238c4710ad618c24cbc2b100112656264853109d1264e2bd83aa917f109444341af835e19b401788be835f06bc0f6821693230b8411c82e2931f1334276498d805e06fc10e43e587ca13fa2c5c58b0b450d762ae835d0ace1a0a364c0b30f5d1b0e36183da8ce30d54276447992a61aea008c93900210f960f581ad042d0ed61f283fd076a11e22fac0e30011100e333866d0d0a162c35d43b188ba12aa188c2d705b20aac18843af87620ebc20143ff8a5617d21dac3fd076a0ffa23cc6710d9211e2365c57d0c95127e33386cb093d0f961f2844707f926260bc8988889f0f9422e849b089d223e44780f89317187c0b0865487cf01cc34286b10cce0f9c1fe83ff076a0d8a4c4c03307b202124c3c61f0d43127432a43938c3e163c329435d8aba13741ae86828023004438d42778b0e13fa096c61f0bc20a8443f82e111160c643b086550ca603cc07a82770336112c09a81f50d421a62008c01107261e7c3af85e70ed21bcc3c0812d05fa261c304860b0836142417e85e70ec21e7429a87750072042a4c3c2fd0bce1bcc32f87610f3a26143ba8039084614b4085498588761bf2096c6f30f0204b43a7439387261e222aec55d098613624c1c5890aba168a1b3c3670a62139a25fc4d9042e12fc0f584fe930318942ba864a87270e4c3bb4689868219221b0c68906c10e4e374897d072524b60da892c92ff0d0c4b8497d818225ee3df8764916f06d416345118982144426c4393872600443b286e90eaa22dc3a249758af615d41d548b792ea179c17e82ab0682182c304841b0a12042c01c88b691f706e426c48b78bce1824284860b08361d844bd843b0ee21fcc45b410b8556087410d81ad03d60b5417980af01de042a45bc5e70dfe23ec0b980bb116d25ee22189798a6a1e1a4bac7450c9217342f382fd11f2182416981ad0a12085c0f5897385de0bcc0b5896f814603fa4a2c17b02e61c1245bc21703d622da1c9c3930ec924c60d08208872700441c947e9884202ec23583fc87270e4c2f285e70ec21d6a1c9c6e90eaa1d1417e82ab07261fa44988945035a23e441f82d50c820d04470853b09d213bc266836d01d6028c17882f312d70a241044945928a145c3c343938e8a0aac17e8393035a23e441f86410c7a23863c281b90e6118f6264852f09d10e4e4a783930e8a0bf415587850a42085c0f587fd05e6000c00380a305aa0b4c19f81e68727196c297896b0e8a0bf4297860d055618f417e852f0c1a132415588f905a607440f28393001118f620d84c90c7a19041a085d509ce0f8c1aa83ff01761c0a1c9c0a70baa18ec470839309cd25ae221874112d30bf43064945928a0aac17e865b042e07ac17980ef0ec21e3c46d80af01760b4c1a087088fd3196c3f489498ec21e3a4a2c7610e9524c63b0877091f706b43a0876f05fa0aac0dc883f0e5923e617e82ab05a123a605b80c70f5d206e2b489248f6b117423386c08ec7156c2c385a28ec3187c35443d5899214bc42443cd87aa0f3431046fd8a6a1832354c5df0bc7163432944f98bc607c428884c109f11a96293835911ad1a5629a84fe8cd304d418e4621893612743ff4473806605e4087446380b20962226c3e707f90eee2f088ba802300443c442bf81c6008e06880088023004401187810de6) (ReplayFast.packedGroup 6 0xf0c47581490dae06b4490814902960d542f287c504d6156c26e8784829b1c7c39288810e4105260a68149082523ae13f83528f8b1f1429085170f291f1638f850b0e411b5e15c882306a5052e208814b08290f0e1b483c286f3091c0028857066e0ae436b8379039e133441183c306de0eac2bb87d704da05a43e243c3899a073c20884ed092615dc1d543798dae091c0028857066e291c1bc84110926052c1dfc7d707550de61238337057200141bc83c1077e0f0c475826b034a20ac13f8155064605a42ea85e706a51b5e123800510ae0cdc49f86230c521b5c24980af01b6039c208835507820dbc47581ad038e2a1454487170e3e147c5154a8995122a2e290852d0edd2a2651582c70e912a1e16386df0e8223243884a858e4a1bcc4a7877495070d942498410950302e41634a7f88820e024f6c30713d90f1632383c50c9102260a98157011201b253ec87d058529ee15682d28187030c4a94869868615f4313864a90af0cdc09d862d10ae21a253cc4350f4529de06083fc86bf02fc1af444d816611324c9c9811326192a0fbc69f03ed29d616c82d1055e267a539c13b02a905e60bc803302191f5e31587d694e318b409d83288d5b154c356491d819a0ccc0c3891c94df10ac44348af85fa179c16780dd01b2033415588af0662002410184d114db05ac17781ab050a0d42457c0090406134417788af035529ae0dd81b10cd90ed62c483b494d3077c004491f857213440e3891e936f1784369427783d609da4abc13b12ad26c62e784e6935721dc1b4843713610e9e2f283a684670c1c11940a38bd2028a4adc4d3136d25662f389aa91ef14b440d40ab8bd202aa1bbc00506ed238e00388f68023083400847c985fe256a311c2b912b1011602287c88467289411941338c4604ca09ec62d027900fe148803e8a1f143c4714a67860228ea051c30101450ade18582b68a0b179428249b7857226da1b3c4c906cd26162f28984947318ac51c4a65834e08223e7c5c30f9d298e06e81d905a9298621c80030bce171406f8041061627c40b1810094bf0494046805294bb170c29d883094b709241964a598b8e0c1c16a4a5786d2105204ac04d02560e8404a812694ab15e432346bd85860b0406186bc94a7079c16b46cd80ea011c080812884a3159450d413d827a0aec003800307521b34128832c94a3170c2744a4f840217a44e4403f83aa00fa486c90d0b450df624d837c808b14fc02240d381a600224e4c533139119f628185010ba202ac3fe43a7899213f444c83a70a9e19f2203c4c908860e0427e88990aaa153c2738373080d08be0f48051045d274e15981ff069a0bba3e5c1c1081b15a426042338a7a200451181db13a6170c10584eb09d210343e5420b800a00645058027046613ac13e84c904151ebe26881fd09fd0d6e19b813902ad0d5e1ab835b0f5d05ae179816b05dd038e38380e3141929361f785d494970fac3d585d305a9292622d8638948f105420983bf06f108ae11581e905252916115801b0461059e2b68872815302a40b345958bbe165432943bd877a0f82408c43b1021290e30986a8922f245c4cbc2d3039207644cb4825855e2092520c0e3140d283600480d10e0d282631482ad066a0ca2503c1d9122d0dee1e0837a84a30a1412849778aa60942440c56509811a862f086a10d0913062608a0890bb217410544f78982142c27b43978dd225dc3bb42b78a820134119416782ce03fa0f4c22b011e08ba051c2010a6e183405181e9056e0bbc17685d1056a140c0048381072e110411782311102290407f4895818a02e437342b78a6e18340f48201051a28342818381072e11041178231140e1ff20f4c2010a6e141427f83810ba211043fe40a3814614dc30682010006001c15b82f305de05ac44a850509fe0e5c264822f046207a4367c27f0d9d225610080ab856e0bbc14682f30156283444a859a940f0ad41598009140e29060ea8075052504660ee88268147028c10082ab05e614dc30687fd023228fe3d588428147080429b860d014608c435f8397872e0e02051c2ab04020bbc179816b04fe028c16989ed0a6e1afc1a88381066a261432f4637858216dc31b432f85661794264852f0a06226427e82030c56153c2ab85d50c7a139c19780ad147b00a40044a3b8bca0bd629b860c85db0bd41764a398c5a0eaa411c285051206aa22cc1d110450fb61f680a508b11f1e39481b50e25185619e87c68ac318542b086328c2f0f4c254446588ca185a4a0c41108260d54057894109b528de20f85f090870bfc421486790ce0b0a0b1c12b02c6049a05ac0b5058514662ed85190bdd28d61f587f89467178428181eb114d28c606d8418945f14f43064a2d8b8a105230bc6170c69117e31a8633076e117c35d47638c7a1d8c27f48858a4e06f41ac88850cd128ae2b284dc94531794297860c944f1edc2c688a88f7b179c3de40bd858e0b0405e8952944b179c1808a238a7a182250fc469143d288618089ec943f21f413a4a1d837a253a50dc1bd09b928662908a04942f0da444e8419035a285605782c6880f101c4da85d494271504508455f8abe18543194a11886a1832507c58f0fff16243ff4a0d899e166a505c019004a08ba504c50b09b1141629b8504940f0a341a849478586251c1634a05837a085a501c0e103c2))) (q (q (ReplayFast.packedGroup 6 0x6ac028800510ae146430481ad0786088407f85c90f09044e309865281ff1b4438f871911ba1c5a04cc09902260ae412384d1040606ac0e685e9066e21ec0288519000a215c00383ef0baa03fc1a6832300f6055c0c280ec81ff17a4101800713fa0bbc08b80fe8227091c0028857066e0f1c0a383be8133026428c8337000a215c123860904420474135845b0ab6044a08ec247066e09ac15c84d1040606ac0e681ad07861d2430a871082270ae412384d1040606ac0d686370441026619b800510ae091c15c84d1040606ac0e683c30a3209ac2f4887b00a21824003815502b203b4089834d064601ec0c989990a0e0474179811101320e0208ec303023a151404cc3950131044e2f4820313fa044c177465d8bca1a5230ac55b0c29172611081ad0aca1852128c35904a1088600288570442277c3c545258a6a13fc14083ef0baa18ac2cd422184421e2a192c2810b35088619b86290c960cdc123851904d618a413682b9064e09fc1968169034a01440028857000e123c32383530cc2179c52641498d8a0f6a028c2b9048e05242688525035606b41e18519064a2a140288337000a215c30485c912721e5c11086158a4222b22e4c519048e05241e18325150a014419b800510ae18242e4452582920f0c28c832500a20ae430a8337000a215c123860903d6080c32e85250f2e1f043ae45258a4a1d64295884e8a4b1494502465d8e921d3439e8525109d17263cc85c90f3d176e20d85f08b93149435b4519800a215c19b806b1506188a1e1c1fd123d0c9619b800510ae091c30480510e460536047871e82932a14123800510ae0cdc0a4893f0c460c942e4806b0afe04dc0a683c309431c7c5008724878724841bcc29110c9053619b8149127e172400288570c4615fc0a685d906f21e5429285ee86f314640a641f98836221a0a6c14900a21e6c0288337127e172400288570c4615fc15c861511062a143cf88810f2d05260a48a8500a219720a4ca83066e05340a48a9302d207e4367892083f30ae430a8a83066e05340028857048e182402887c503f20de4441872286f30de439085db0bdd0de61bc874f073b290c3a54379837a0e720fcca83066e05340028857048e18240fc8051066e001442b82471506182411083790e3e0e7628c879486f3014419b800510ae091c54186090442159439285190f3908863cb85650f3d07e619b814d10e61e64260879c82930cdc0028857048e2a0c3048051105607e413582670ab606b40a48221030105260b28149030a01ec110c34d10e622aa0a6c6290fed05260a688730f261bcc3cf842b07fd023e2ec881e80a30ae4123800510ae0cdc1e18a8500a210d40a485cf0b960c9c1968a8302d2182411081ad0342023c1358a8905d314d435784fe811f10d4415827f00f6023c04b837907460e7429a838484430cdc1e18051086a05242e782b9048e172c1938a8304420cb40b4861504ce208c0d5882b00f6023c04b82e9142214d41c2839d06f3102c204815885d30b9c4b188610619088612382b91426071c49082210355014619b800510ae091c15c805108620de42e583271506173c2448a85078612841744609839e1b5c13644a18572091c193832d02d21284304882b04fe12e404b807a8c13091c15c826b04ce068454642e982961e1a028ca8507860ae4123800510ae0cdc02880db08720de42e785cb064e0cb454181690c120ba413582670dae068446048ab8e4a1d7c3cc88ab0f39230621c8a8d0a86197c30342e982d220ac13f807b011e048c09582e912c51826541833712421f244754051866e001442b80510c4624fc2e4857f150a105a2bfc1cf0afe230220bc78b032328043c24051866e2a0c123841704da06940e781ad00a220ac549816904fe01ec1488323150a0f0c15c86150321101636f8741129e1c420c8c5d50cbe1e0c54380af02b2101430385090f161e142b28190882f0144541882b152605a413f807b05220c8c1238a8507860ae40028857066e156c12f86d7082e197c54b85430c120b9c54781ab12b602bc2e7895107552a5e15c84d104062a32547c78310e61c943ba88c90de5105e00288570dae156c0288a8310562a4c0b4827f00f60a4415c8615151e105c1e985a9152b2a2c28f871e9527091c0028857066e05543eb849307551b5e2bb86d6951f1e3438e87470f821d5a20bca930e2d06463c189250ed5014654183c30572091c0028857066e01440fc826b04ce13840d081a50a862a3c1d584930782064403b8075082e2a32549c74115231dbc3e08750882f0f0c15c85cb0292105c1a9860512de0bca0c8ca8d064605540b28190951b064c5464a8f8a9e2a361c085069507091c0028857066e0ae403580650756134c3eb862b02d21ae41a98823051a09942ac41f9848e001442b83370572071c490896100d60eac26987d710462a32028c247000a215c19b8a83038e24844b0806b00a20eac0fc87d7151b05a403d4a83950a0f0c1238337150621ec1a6807b12c206b40d081cf034a0e042818a898f161e14440878695072a1415c8615061a2a0a542c00510ae0cdc314849513be192a541c3c30cbe18221e1c3370b8a17040a485f90fee0f0a30ac1cd0c291b5e2bf83aa87870c540a5ca430f150526123800510ae0cdc15c837915060eac31184d30fae18ac0b485d50bce) (ReplayFast.packedGroup 6 0xe9e3c483a7078216c4436843f10ca1e2c51486b50f0916c61e080f10606218437980f106061ad437686c50a0f06b4203c8750c790f061d380f10bae141c31b843f0dd10e9e1d385b107821c6a1d3c5070bae2194514852f080e0e9c436c0f10dd121962ef878690c3177c37743a7888229fc1d34407945210e4203450781e20c0c37444ff8b02125c2fb42878a0e0a1c27f485b840229144da48578a5214743b7449389920da443b889f12e90ca619d832886df0dbc1d5437189260dc2419c2030ff9208e0da894e85cf0b9c281481f890e194240ec86d04351fde0de878c8fd705ec25647d7925224b438744098b9e102427647d386d226c453c47c78b562452367c4c909d1188e311837e86e303941b884188d6300fc004467d80321062078c0f104f119962088027082519462088413108a26f2078c0f1077f17843aa40f18bbe1e1c2eb80f1060214dc0818201077e19443bb43bf877e19f2078c0f10e35198e048809704610bd618082f4880f14bc5148a11080d17260da873687cf189452a4213814204d440e80f881e317643c485df0f0e03c429783e681e303c41c383e7099216c42eb82c10f8606b431e83810e6215dc44c40f18bbe1e1c07885c90f061dac3c2843b0426194438187770912285a328c5b104e9172635a878b04f2177c3c380f10b9203c42eb87830cb6200c30387850a1214d40de88e50ed517263c18323086210ec3b58a1d0b271e142c5c52f074d09e62ec8788842716c405c82c281e3175c2ec85df0bc203c421082790f121e1c36281bd042509e62ec878904f20f9e2d883c185820d8e0de878484f3177c3c3862f01e2106c25189c281e3177c2d586c5035a06f407882790c66156c3c2863d0f0d03c607886c5037a06b42ef85d90f361dfc3cb889d0ee6172429683d30ca2169a13cc5df0f0e03c436281bd0bc2175c109c785036a06b4106852f099218f427583c10f1615f42ba872f0f8e0eac1b98627136a1f4a078c17b01821b140d881bb037a16bc367846708ba230c4648109021e11cc1b18213041e1ac4332866301e20f9c2c982790a92162a367c5af14ed1b162d882c08d6b16ac47a46af85660bca34ac5370bca0c2c3f746938602216a345c43f0c6f196c30545fb868217ea318c0c50f7d188e33b86b482af019c0ab4615867a17ea304c6930f6917fe2ad82568187030c16345fb81b20f0a2fcc06701ae05622fbc6290c9517260bd89ee8b2f1634089456f81c20c2421c87f1120a17fc0e881e50a330fac004450b8a6a24c2269c8a90f8505362b7814c83ef199c2c781f688a30aac17d82d4878f03ec17943c385560bec169437b891e0cec32642df866a0b4a12dc1e1122105f60be868a849f096c0a8401f83aa007c13741a78542259a0a6c1b504a9051e24b89e0811311440a680890bce17142e182b9034e051c0e582df104615ec2ba8353075605b42418956834f01d419d8629057220cc193813b0346069c127824b07560f142fd85f70455051e03a8089106a179c2e285c30c520cec2a283c705720014269864b0c92156c2fb85f906f6104420983c1015e160c12787d7026e0d4c41181ad028e13041e1437b8ab6142c1bd839b104202441de44d38a4a02242f385c30c520cec1e382b9092e120c1d5824f0fae156409b855b06a6208c0d6814709820c52044c62906760ae428c864b092e0224269824f0ab2149419342df899a0b7a2a2c65b091e1922292c28d0b39051e0a387488a331494044857500ea1462292c075067618a424b864b0af61462285c50b0f0914661e385188a1714942c6850b0b45149639b874b0efa1dc40e088dc8a331e140d4878687871d2c3d9875a83531d143e58730811301d419d8629078e0ae40028007075604ec241832d0c9602240d3824b0352160c1e187d3061603b2228c3c7029a1e7403a874f0e761f2c3cc84cd039614f427484eb078216144ad81eb03f625343af43c7866604721e1c1cb0a7a08aa16fc1cb0fd5053626885e503fa14dc27f82df060e0c040a6874f0ebe0ae447e81ad0356256c125859a829b179426882b90c52175419d86290572053216fc5e509a207f429b850309fe0ae400383bf05be18a419d88370baa29fc3fe814d832605321dfca1107010b7e0fe85e509a214dc281878105be0c8c306439582d6274c03d432388760e0216fc3c30e76179426881fd0a6e140c51d8a7f0de6197c4f68a230e9e1e6406089ea829b134415c85cb0c96114424b83ab049e1f5c2ac8597064e04dc1a9411d860e209203ac2df07861c6c16f814d00ea0472172c58d0d6e1e6a16fc221066e14640028857048e1824135ca4310e615943ca425f8f2a06f43a5409985ca16c416f40758786134428c8247066e0ae403a80990b92053204cc267035609f414a4075800a0cdc42b82470a320144110814d01320ae403b807506a624fc3118611075a097c2e4826684bf01f4268825f035607ac3aa87770bc2159417286530b1e09ac507868b08c218c2135c1611235053619b800510ae091c28c86090f09051e47e8758823b146412383370b9209b208bc43b0a6a0e8a07fc6d110e502661e184d100a20cdc0028857048e146430482b9000e080c2f4809901fe045c0a685250e45045e19b8247000a215c28c86090f0a091c15c84d1040617240d540ff866e091c15c84d10406)) (q (ReplayFast.packedGroup 6 0x7fe04f800f10260bfc2f389f101fa188451781ff00f606144f9812a83ff07fc3c3888502fd27ce07e82ff0f0e20ac0fd81c702fd27c617f85e7024e20bc415481390261e0a4f4c8f50f0922160e3828f13e608a2409c813110a1e22421c5330232210a442c09f001e08042f482ff0e8a221c2f787a50a1201344218231035a22441638765015e0acc1ca80930255204e3c4888510261e1a442c8850f1124b602689cc910b0e14007809f110a24b40268785139b0da429f839e9217036c485493f8f1224b63d28886910b24b43c4462181f6032c09343ef8f120e660618776801f1e0c51b85e70606027c305800f0cbd0d460ef81cd03531464523403d81de27c4523400f946e027c007803d00a717ec2f38303055625a407089cd05be0b5420c841300520fac00481a102d60bbc1a881a900ee04ac1cc8052807b28dc04f800f12d20fbc3b2803d0b2714d44d4403d946e027c00783ef0eca0c0c4d48a2906061c6c3b5803d127e211c4b343ef8556179c2c983350c52001c47c81a507dd15763cc89ff0e0d003e38d800f0e89133e2678934806f1d9427a8784801f28dc0078885013e28dc1818a290bce1fbc29a85e706061fbc28487850ed606f41e9821d0aba169c2d480370b1e159c31089bc910b22143a248ad86721c9a442c5e706061fbc442853b115926f644482c0915b1e1c3c281bd0b1a22a416045db81b6176a442c7870ed616344f4400f813e28dc00783030bce243a007c71b013e28dc181800f0bce183429a88ad0eca22143a248ad8e8a179c181860d0a6a28a4456841d8f0a10743bb48ad8bce0c0c306853514520cec456803d8f0a1dac47b8730801f1e1c1818283007a1d142f386290e061ddc062846b116e003c4de873085071d843b2403d8e8a00f405780d7019622dc5228730807b179c18182b30c520cec43c8283069a01ec0c2860d0a1200f40958731005a06d410e4a4580ea002201ec343056618a403a8879096a0a0c03d8185007a04aa1f7c1a30baa0cb422b83ee946f288c3c44a3193fe1e72511c68d0e3528760f281d10a321052249c5310925107e198873a8187107c44340b581860a7c05a4a178ada18e2339c33505a10236092808d1051176e24a834312be192a27ac1bd1121003e0ba834f069a01ec03e814505860b1c00785b71112254c2ca849d0ce50ec624d83b086f3163427a41c7838e0de4114409f8f06027c3c385db088228163b588d98a2a0f4c2c685a6883b1dac46c87028353059420e835082ff06a43c24121824205fa4fec2ff066a0f0c412896682ff05fc03d4121808e061409043fb87f61e1a4f9c1d5001107e60fc87888bb7176c3c4496b85661abc4b582f093d711a43cf48558c5221524dec339050526d63c484390eed26c63b289a98ec21e1a141c2b3064e0bbc1418a64926b09242ac492d946e1dda474c33b10d5235624181528d4b1c0c4ff878a8b270cd44b383c289ff194c309878a8193027406440c394d6030a262c9630eed027e2ed809e89870acc3148329027624d427f83aa8187030c16043f588360ffa08ac359037a0452034c06902b1045626d81150d4a130c26288e8822b0d641fa88d4810f05c4255403d869e01ec01e8087125a002204fc5e9013e0aac17d8593040226e407d81150f560b524b3c0cd01ba00222c9c09f0f121e0c220876b08721ddc2208a7f0872162c2c9893f12c711a43c5493f85f60aac169833f0e36247e39888f70f09164e2f480cd01ba04544dc82030011027e04f83c10f110c962818501099e0c921e0c2ff040217a453f85370781027e3c4809f0f0610e4128c77708821dac4eb8702813f10e453f8441013e1d142c9871d04a20d0c19d891f0e65164e49f85930e3524fe38d893f06761e2a04fc43914fe110404f87470e3a258c128c7930ef21db42c5878d151609424b1c76d0b161e340de88910eca06f43bc88ad04761cca04fc7450e36110404f893f8eca22163b583d30a5a22442d481ad037a156c31e8784813f10e4442809e915b18a415985e91159027e18185e905661e2c314809f0e6222b603a86b9105601940c2891902a2120c24b813907de22b41d5409f856618a443c877704a606d449f834d09a601ec03e87c3058e027c14e8889018e199c24e858f0d0924fe31482b30bd2270419482ef064e04ec49f89be910b10e453f84410b271dac3bb88850b25256e44487c292af0fa44ab493f87de22b2496c13902a12486490870b018a11ac3df876512461e7c19c8929916e1ce2490c4690f3e0d0c19d8739123f1d940da889088d311a4491491582b200ac24b8374902f198440b415d82ba26a20ecc2d503b2291a475c2fd121d23962d5866891830be410082ab09a2072453648ad8c4a27ca419c007106522ae43d8341033e17d4169489f81aa2206074800890f71d14078c5d901e10bb617f820105da26d4179486d804a0022430c9b50012080c17744ed86e6078c276484983ae212242ac3390c8d20ae06b80cb00111f5624a8a308d8b12141d546b583f6215220ec077031d0e9e3bb841d0ed5012602483a68b63012403d43a7830a04aa078c0f1077d0bd62ef85e10eb503c61d380f10f110bb602082ff04020bb4179885b141620ac09040f181e20bd21c1c5370a820e0a17ac3010bae219429b82010dd20bd453f83c18a0614042e887d505dd) (q (ReplayFast.packedGroup 6 0xac088811f02420dd414788bc830b08840a8800881970cec1034049830a012406586cc82c7070411d412783fa140a080c30b0082035c0b18101024d10760eb8a5086e31bec1288341033e1eaa128c6fb0682067c53a402980521e0a0f8c2bb0ba9027e1c08500806b174c1f587db05a900a638d81f10d4a00a40f88a37006a003c04f8754819317944874029801e07c41288371146e00a41f88035020626dc4a687c103da24ac2ae80c9138628c21b8c75f13fe1bea028c051066e174c2e583e907d6002419383710d390946014814107e2003c0818755136e25340f680c985320b043d981bb019107c638d8a37005200d400781f104a21d943aa841d0e8a0384184833f10960b643f68a68883b1acc3a287310f0e0c5418487f11452142429a878510361daa128c74501c209420f8c029006a06a418f841d0c520a6408184a90e06229c0f889b70f66027405784ab0826120424884cf13ba1312267c49d01ee1af434744c58cae161c1d584cf0f0d12ae19c86290ba60fa41f5813f049212ac1f489c6895725b4325413f864e04fc19644a9853212a220ec299083a12a63e18730883b242c2ed83e913bd0fee03b835287ef14bc26485e503fe22642ba863c8733283c4fa865286bb195c32a861d141d00a6014871a83e70a642df894d03e627d2014c399006a00a40d4877702fa289c3a28315061218340ba846b13ca25e43b5413f82d204fa014c7030eee00a44b1409f8e8a0c2404f8765121e1acc18a42278612182a0b8c80302e2182a014c0290eed04ee0f5894c80530e640d48035005204ec3b286b3062a1d143c380d906120d041ae819f0c1a0abc29a822687eb036418489f886bb036418482d282e30c243a5413b805204ec1cc4029805206a40b8831f8eca187c32982c58c3e0a643e18891077616240d881bb10fe0c6418b8001814200020b8c2990f86127424d800f0e6201d40a8800904861e1429081bd020626dc1ae868f01ee02dc41640298052158c3b2416f86820d0c3934029873200a409dc13b0e8900161c08004827703641284029873200d4007816f00521e140de82c4805304ec01481518c520cec06582bb027227041968249048a05940a8815300d62782014c1710ed601d4014800882df0cec314813b00ea1b2c1218497090600240abc2bb0272296c1d5413b92b61cc2014c629067600a422d864b02ae16042bc804382760eaa014c04300ce035c19d84ab095205bc1e5802902b105c64f789f70cae162430b81710f69090e314833b0d96120c24b806703c621c41d5414d916e1f0c26980c7053a254c2c785890d4e1aec121814c858b148432a88890b660c7c16243a38c520cec124825d028e192a014c147025615e44388855005218041d1409f81b20c2404f43c993760b821ccc78906db16e42f8431f87ee136a16fc74d0e720a643e1415781ae055a0d4c00f0ea900d638d8035087206a2152c1b9047500d601a878284a30c2411140358e3600d412881a883f3239c3b5417d818a1eca0b8c17102f906a61fa8788806b00d421c81f8822b18a443540358f061c6c01a81a9001e045426240058bca14bc00241158eaa29fc220811501b20d040cf82d3055e089e1a082d90ed600240f281df123d04563bb8745083624ac3c3858b022900d601a871a84470ab416f409f866629ea01ac1a9006a0e6440480d90efe027c16c877305a61f7c0f281df0f2e23dc39c4035806a1ddc0618808806b106c01a85f10efd00d620d80c313d61d3400782230ee6089c01a8796844f1d7414c87c30e72205c31281470cc225c20b2c16506a5088e490874c835306a43c14207827623520ffc50309fa068410341fb89c2191a0e4c2ad0fc506a620d800f03f2110453f83090bfa181438d87770352001408ac7450ed61e1401ac52702290016264828b0a0600140d08034838f15f442a41a98e8a1e1c495875480db056432583c900d904460338914813f0ccc1a087650f3e187c3344027948e00a420a400f813e003c17f8027055605fc08885e7122628bc533860b0cbe1e1442087310f0e1ddc3b585690a1d05fe15582ff035200fc0d54111804e0aac00782ff013e05fc0208047035204442f4820113720e5407d88c1001106a6026804101c20b540e481db03510446007817f009a04420bfc0270556003c17f809f007e06ac0bf81c70a7228fa0e3c78305fe0aac1c086bf0a1200fc0d58789074e17b20d5c0e105aa298c3d0417f813e003c0138111070a0bfc1558a63035614fc0bf41ab85fe00fc1cf882105fe1ad41b6800882ff1e243c387850b7214342f641118f060e9c1fd8788812b29b418f81aa807f033407d8126804f027c007881314ce1e0c3a2800f05fe204c2f3809f145e009c0208047009a00fc3f78223044e025407d80fd022201ec52389d30b9e174c5368008812b20bc15282f2807f027c409800f004e01340ff82ff0bce28bc20e402783fe003c17f88130bce027c5178027012a03ec07e878505fe1e1c0bf803f001207ec0e3403f8b1a037c095818f007e07ac27b409585fe049c41780cf01be0022013c1ff001e0bfc40985e7013e28bc1c2882910b215044818095004e2082414c00f05fe204c2f3809f145e10740ffc00f03fe0104023809f001e0bfc40985e7105203f403d89d3136120a62f382ff105e20ac09282a51051) (ReplayFast.packedGroup 6 0x3461fc84ab00ae041422e8467099e131422d87650c52192c2ad846b02f610840688109089a1174233846b07ce1ca437d824f80ea0afa068c2ad0bce0bf424e88f9049e00944d180d1021203bc17981eb0342085c2908a0c81a31bd438780d11489133e1fc84ab00ae041422e8467015e1134262c61f06d9113624e845d08ce11ac22d87650c520ab432582d70ab60d6c1d7c3af05c60f9e07a835c875f16dc1b6435b8e521bec425835a87471bd4387807506b709940ef835b00110416082842102f609c61ec84ae836f0c1c08e8703148206da127c453060e047447c805f004a2682082c17b020a1d94210861f0caa126c1e8836c82cb108425783b102c904160bd8421010e12bc1ec8421095e0ec4156862902ca02bc05d80bf020a127416982d7064e0c1c1d1871b054602643424165884223fc1d7836c820b10841d882ad015e02ec24e82d305ae0c1c08283d107310416057862904e20d4c0b28169065a0e8c04c870f049e1bd204cc1ef042a041404c43a38e520e8c37d42a38546264212ac629055a0c9c32582350bfd08f632486290e55017e15582f91081015e02f80570e1611ac1fc82378176051e0bd8421010723fc08783b1010e12bc1e886530106283a02fca6f07f1015e25583f90cc2030c0a38739028205ec21083b107a2017c22d8689074e193430887650ab6015c1b6405f884205ec1e883b1010e12bc1ec839906da18442da861b089a191c1fe86c10ab602fc340867700be08dc12b414792e20f9c0a3405784b2095402b807f047e08f4364810e895705f43a244a9944e1bba229c307122d097631486470c920f1412e857908a60eaa24ec2ab05fa0b4a241c5890d7512062bd864a888319ec36343a78c52218a1b6c653088219520bec3a706da05f401386e70ef21e04309891b0936194c43989230a8e0edc35d80bd035a156c30986a90aca1df431e877a88eb11d44914479805e043a1eaca7d0586118423c43a782fa0db401386e90902009c37480c10cbe1e4c1d3871d0952184c51083b58d521e3a1d3c9af02261e342c6878f0a0e22821b0c5b30c3a136c26c856706c105f63bb836d004e127437583a700e21d9419d817c874f009c24e86eb06da05f41d380710ecd05f6382817d0eae09d445085b7035a1aa43c780a30e3a06d40de873307aa1e321d3c0c1076a106c211876d09561ccc31483ef01821ecc4508757035a129c1d3871d090621a43fb44ab916e1c7425384a98f661d5a1dac1410c5e030413a85bd11120ed445443a78c5201d41d58157074e21c2134c579049209a2253c5410d2512962418a72893b0fe4240c42101820b0c2db85bd05320a7414f86551186228446d849d002a223a1e8c46707a212ba1aeca0f09020d72248c58d0cae120625385a48883127450743f9804e1ba21f7c4970b02192a1b6c02706da1b9c3bc8a6f0efd0db61b6802707de0ee43c843ef87de287c21085f10f3d0fbe23486f287c317a410087e086db0db401386f10efe1e4403887650c520f8422d846b11d21c2a1f0c02706da1bc43c8877f0842030449d43b9925e17c208ac45b02290e9e033800887070da450e889c84870da450e890683b3037c40641278a6e134409340db8ba20b52049c2b1019a0b52013c0270f050126531800880570fa44494027805600a4013804904861e2c18280e100ef248c22d8a4b08250126015807700521a540138385001e1e2c4ff8049061610e432f870311e6183c06d85c514c214f45234077804e00ac3a287890be21e943c589ff00ee1c0c2f788730f0a036c284855b135501de2f788731246135425289bc804f00ac014800f01260e0c21c830b0d2a01dc024874501c206ac2e385d311e628bc20980270c860b620d5c0e103560fac0ec4383870600ac0708029060a088c0078755127e013440580ef10fe1d920ecc2d503b607621c1c0930e8906a64a5876a812700ac014800f012610e4185869500ee0124502878680930c2c21c804d0a82240c1d083650091024e3c48491070606a401580290f4a013404987030faa0da43c2851d109d0e0e015824387e2106c2f889b4805700ac3bb418f8cbe08ca015c02b12c5056e19d828280ef0e0c41b402b80561dda024c3e100ee025c42e866280570fbc014830b0352003c015815b083628ec024817d0485056e01581a900520fbc185815b02fa063c51d82438e8a07e619a89b0831f05d4235844103f1056e01581a9031e040c0ad418f8e8a058e1a0870282b70fe43b2833b0e050126381841b06160e9c1c2804880570fbc014830b0056047440c800901ba281a015c1a9005604060be8744805706a401483ef001e00ac3a281a902061c0c240802907de0c2c51d8385001e0404024c04d0a82240c1d083b900920f82080c15b02021dac0b18784820318bc398808902a20404004415b8702056a015c7450206120438186d3088229fc077802b0e62056c3c281c111f9056e3b5858b013b23643c3402b8c5e08840a8882b0012090c01540938206050445381eb136e23f43d9884f01de02740d68013032e02bc28481230cce08b4347809301ee056c0c744918be21e22240c76507f3187c14c83f9136d021e24e808686eb06b447e4207860a04820c2c62f030904864128967132e0b6208fc305068203640cf87ab05b1044618281db05a100ae0ea804100ce))))) (q (q (q (ReplayFast.packedGroup 6 0xeaa006c00d0ec9008e38481e1067a0b6422c8022817f0ab405f4163887614ec3064147828e1e2a0aec8b70e75051e2cb8786827b12340ac4135815e06f416341338de62804376412f941608ba084c47d0755017621f81db0a7a28bc02e82b714a2171c41a804d100e09f408883a104c20f74149405d83b614f4517805d0416296202ec1db0a7a0172066c0470255018e2a1860c80930aac06685e904020bbc179816b01f60124143828d00f6018c3b987ab0a7207a2066c79b0ee210fc2534095821204543b980950bd20aac07a82d5040a0f1c3ed4095819a1f6c04a4115887e28a2084c79b134a1dc2082c629039204fc22b832c81fb10fc4c286370ee903d621e8183024a04ac07e85b0812b033406e85e905560b444b388610406134404a40c38f1226143b5404989a20122043c00b0186021a075c5e7087e28ba061c789087e299c3c340878186002c3c485e7010d030e06187890016034621f8a290f0d030e3c4800b070e18bc21f89690a86030c0d685090f0a0d6451540c391f222bc4ce40b3867e02ae423896705a5029e39c86150e15021e21f86370f1501fe38186150e6101ce10085370bce299c1918505064a02ac42d87fc80c714dc53383230d7d01860e481690446029c436405d8f9e28ba02cc1b90819015e19a841e8063069c13b86528017002c3c1400d8542057443f400b82ca11a4018805900ba01840618057035a00340188059004e0b5c156829706220b6417c817b08421f7c3ae87650016187c039899b05c60b8418c83b1032e03cc335400d88d200c402c805d00c601840064063884217c2006c07f015e015c018805900c605ec21087230e160afc0ca882505f21d740a3845d08ce042408780f3001a19b435d861b08ed01fe039805880c70164018846900ba018402b803100b2009c1068421035a0c44057847300c61174233807f098a1d9203fc0570062016401381ad08d201741068311015e0454031c42101650176061879e80b3009c01883b90de100c602c83070e360fe4210817b00b20bf4234805700620ec402e876500e603aa02ec335020900c61fc842102f6016417e8057035a01743b2861f00e6018c16b82970eaa266c43f88bb034e194c04383b101e607b4107810f006212bc1f9854b026900c633780310d321532031c3f900ba1d9430f80af084211cc07a845d08ce0db202ec96307f2108402b81ad055a0b5c057847301a20fe402c842100ae06b415682d7015e11cc4b182fd01ea11ac37d824f02790166013846902f21d9402c86e900e6015c0d6878b00ba23e4096825080bb11a401386e900fe1e2a02cc1790eca11a402b805902f61084039805d00c60ec4075c163130e187c386875f067a0a8443f81a70e760c640798211035e1a5a031c17900b201743b2807300ae06b416882d905620abc53a85f5084202bc239802707e203ac005812e80bb10842348057035a009c1f888f9133a02bc23980f508b600440a7818c80b305e43b2846900ae06b401383f10de6016437082a100ba0cfc1a086dd031a06e400887b70dda190c3f986ee80bb0a8430f82d105620abc004800b05c221fc18c898700c5016601384690de605e43b2861f00ae06b415588f9133a20fc1a080af0dba1b640ba846b0266051402c805d06d905e62348057035a009c156816905a21bcc082c333020905a6156867282cb0fc4255410580e61c3202bc3f100ae258a07cc33d135a0b4205fc33103c20b42059c47301e9021e05f847880df0aac3148335141201bc1934083892e120202bc78309560fe402b807f80e6058a030c34100c201ce235823680c3030c385405780ae0fe4255807300c101be24e80a500dd01ce0bd842100e602ec235808280e705ec210807f0eca187c4c383b100e60b6c24e80af0212084c18c831b0b7a0aa411f83fd0c1203e2039c17b08420ec430f8653130e0e4c1e8858900e61ffc239812d0e260c1c1b84073884205ec1e880bf026a09c425780730b42096203fc087015e041416d82ad0c5205ec210810f005a02cc138847300fe116c12a864b0ab6223412b8509046a0cb40b48353051209fc38d8307046102ce0bd8421015e02ca082c087015e0ab4314825302f61084087810901de04f413883d908e601fc22d864b0ab6169412b858d046a0c5419680a5020a04741838023133e08043574105820a1c4a09ec17b084202bc08480ef055a18a407a845b0c96156c09e811d060e0dc424885e705e60804011413d8c52116c32580ef0eaa041615685e705fa23e417980250342079c00485750af604f41d540f582f60592043c49d010e1d542108223060e0344239871a81a305ec21080b3821203d41e883b10c52059422d864b0ab60d7204cc991054616dc3504087816602fc11183070c5205ec21080d1010e116c1f9864b0ab602641ec888d0b4a12b42c4858d0c9e1c6c01981790a42085416e81ed098e16fa04cc087084205ec1e883b1075d021e210817b07a20ec413880870e3602641cc40d1893a1d52037c8f9004a1e9a030c05707f212ac08280d100c2187c037846b0842194c2c481b7026b1174233846b017e02cc1f987b50d7619b434d82a7026a0672030c76508d6108403081b788e606dc38d406188b618a432582ad08ce11ac05780bf0166127422982d706b60e8c0198989042a01840f6866d0cfd) (ReplayFast.packedGroup 6 0x105c000800b000a05aa0b7c8ad041505ae3a2876b060e016e2a08810800b0004005865b0e8a1634183805b0e62210419f810b0b9a001432341658dca23143a04073860201ca0a2c43b094d042606286a90b6e0b0a055c7370dba10fc51d408190e61e7202dc51513cd00ee0ef800d0dea1f5c540400180021c6a006c6290672215408580058af2042432440018016003432d8005087605dc01d81030002233c46889010bce0c3432d81f913a100060058005001a196c21d81770002016c3b284f50101016e005800d000200ec32d8005087605dc005865b03be0af40b5825f15021c22001c1bd0a222a042ad88550ded0006006800b0cb6001421d817700761f141c380030eca002c32d843b02ee0e1c038808100b6026c30f87610eb60a841dd888b0632069c43f898d1306066c000409b8bce0bf431b40818ec21e5202dc00b094606e430f85690ca6163c32a825911f608742d483b30b7605940af831880770034005865b000a10ec0bb803b119e14ec48085e7036e0c240e481fb0532289c3e187370afa0dd4528403b801a002c32d8005087605dc1c3816f0eca00ec27a814480771d9432d843b02ee0e1c038814500b60204055803b013505be32d81df000605140b781710dee1c2442a855b0a2105c60de89da82df052402c8708829306d44ed41458cb61bb43ca81470227289c3ac40ab814a1d8437782270612171c05540a58ec21cda040c43b0cb615142e685c107ea181c31b853505fa06da02dc7650cb60d0402d808080e31d840384081867e1b7411387610bca1cda02dc7650cb6094c1a2805b00761b6404d85e5044d016e37682270ec217943ca403b8946001e0dc85210ad2118c12c821d0b52016c1d9803b08820f6a001c65b0c52077c04086490c8e0f1423e8007041627742c185530005001e2ad82530b06154c0018749037213040384003855a0cb409f8003000e02945294081866a0ce43a4872700b201c6227874b0bca181a002c00b001a196c1f88005010201c4089817902d61dc2089c071010200144d7876e80e3002c0068081000a196c038897d03be071c46588230ded01c64a788cb036a1f5c36a848f068601c411e4081800a002c006865b07e2020407f874102f21d2c32d87611196080c3b240ff8cb60fc40bc80ff0ee2289c3b087510eca1ee417e8629039903fe1f8865b02f203fc08987651196026c24789e30a89044e31489d081ff0d0419a87651196026e3b087088103026c3a0876f15160014005800d0cb6128c07f8751131a02043b2861f0542266c0d3887f0caa0c640f680f30896127a040c4a30c520cd40ef86490c8e1bfc22d855b02e602ec2d4814501020ecc151814881ff002c006865b0bd61ee417e80c30a85018615588330446018427d897281372a2c002800d0016026c07f87848217122c2c0864c81ff0d6401c842306be0e4408980fe813700e42118a8b01361d243ac85e705fa042a04dca8b02de026c01c865b11961bec24783410a8a19343128627075608742c081b90e5105be32d803911961be4247821d03721c9c0b7897081372a2c17e85e70072108c08540058016003432d83f1000a026c0bc8171028e002c32d81fb0532289c3e18737038e0c7a0fdc00b0cb61d6c3b0876503be1bec06281c7116e1ca20b8c3f10016196c0bc86e5036e05c4377417982f2200a0b8c5e70a5a196c2c687610eca0acc0b881af8ab6168a0b8c6290a5a0fc43d8837b0c8a175436c845b07c622541fe84010712169a04dc65b0136051c548809b1516196c0a3817105321f043e1873511fa1ecc06286d5091e25fa0b8c759037a0d644488765143608ec2ad88550e51026e545865b0dca1bb42f988910eca0d6450d823b0ab6215436e4005801a0fc40d7809b000a06dc00581fb001610fc32d8a27062a05c20fdc43f0cb61d6c39e8761061223143b2860f0b8207360b4833503f506de25486e0813706bc005800d0cb62a2c0db81cd0bca231439e874901361d02105c727062618a442a823d078a15e408442038df2077e24783a68137002c32d809b0eca077c0dc872710aa0ce42c08579021208f20efc8dd0476156c42a8726839b150c41e830903931cf40dfca270e9506de545800b0dbe1b9437086ed036e026c37141b78cb618a419a86470c920f1423e83ab054a15e436e41af8016003432d86e9028f179c463400d801a1e2a089c521131a108c01c8359072216841eb88a9132103fe290835907ae135c2dd899081c714840dc89e70ad2161c25f409b8542187c4c181a7117621fc18b83190ca619540f6898b0896028404d85670ad219e204dc8dd0b5206fc1eb83cf08050036006871a805f0c5c0cd81f4801b03fc309811301fe051c30987cd0ca6059c238855f10e618d42c3859f0ab6159423081750e921cd435d81af0eb20034383807501c624440d681df042e087400481ed005e026c33641af8e0e0cf447c849d03be0734506419d8bca28a40b181798646162a07fc147001605e436d80ff10e6156c368863d022a06b418188fd0e2503fe00587110612045407f417982f2051a0cac07502b2054c03381390011055e09c815702a505e6309865310e6161c2ad85650b3e1e140bac5e50a5e13241f2863c82d7163445482748227030408988a10b1206ec23883d482cb00cc01c86c282af11fc24681570c56)) (q (ReplayFast.packedGroup 6 0x264a010c939010e008404a80230002002c3b286f10e160a8430f8187091e194c056834101b204c2010c0950086002c0118001010e24e40104069830a035c0ca40218de21c2c0c3848f0676008416f815100ea06da010c33b091e061c31482ad123a036401083270c96032c16b808100d2068c4bb4021867618a415680d90c96056416b81530042099409b83fb00d9025604a816b010e02dc407802f8eca0a8430f887f072600bc4c586a30cea0c6405080f6805f0a8430f802f034d02de49c816a815b0004162874c812b008c0b585f10bde021c080808b8a3a14ac1568335127a1e14088871a810f010c3aa40498b1e07bc1e440478e461bc4103874c808707ec0248043008e01ce05b87650c3e0a6c3df88910caa0c5c18c80c7033201ca023c0230e0617ec3a2404383f6010c17f8049004600040058629008e1c0c2f886b7030e0cec0da841b0a12144c043820b1162083c4e980af019a01ea043c08305fe144c28e8529015a1cd439686f70e6e10f402686211085020e19d83390ded011e314862f0e1617ec0c3848f06761d340828739027a02bc0ac8153019604e4023879b0b1a1f2c04188a90f2e14241608975035a27ea023c2ff0bd208044e9823101ea011c0458773108608a43cb81ad0475020e2c6890c8087010c0bc86b68087010c02481fb004600043b287230e16187c2fd874d11220a6c0d881bb0632195405b807382be2592021c04903f6008c000800b056618a406280730a56144c28e852900861bd4390871f0e2e0d3c1a68187091e0cec2f484c9087a01ec4c080830baa0f741d58455097101ce31483130c5e1c8c38585210bf6123c19d87970e9a260408280830e720eac222814c809307ec0008073010e02543b28761009218c43a640958d6e1d94289851d0a5202543188744812b1e1c3b587850402201a043ca2300e600043b287230c6201cc3b2861f0d5207ec00584a3004600043a682fb0556021c0d28095000e1e5a119c1e106a1085e2f4821684630acc1ca42118bd20842030c5e900c1020619b8080845f0ad4536422b81e217c2113c0f109ed065619b81948443177c1bc41ab860a06aa10bc53305d908562f282e882af0cdc0ab42138676130a108c2b5106503ae18180ea83ef0d0c1f741e9867612920e4c33904d106d61598878833b10dc1b5403f85f600fa0c1c6290651052629d87d2827f13342bf412981e21a32093c5e5024d04261c38a94818b01cc0628022815b18a431780ad091e0412056c629096a0acc0ce8707091611f42be83ab0492132c196813f0ab202b44a1859c818b002c00081c90bde18a416d862f0e461c2c24785fb06761d3408280c50e71041611086b910562462062c0b7036a22dc3e184d3042e031c14e858d03ed01ce0a4850900460004005810503f60bfc084851304160314433841b00e60d3c1a682c700f6060c0d68047025207a2107c2ff04a6219c20d8073069e0d34163807b030606b4023822b02530bac094420b93fa1d120fdc0010de224f42f84105800207ec08281798a561c6a082c1410e46145c290852d0f361e5c3b98105018a05e4163410585661d340d28335020907ee378852b0db5052601181c9029200042f7810882430cd4456410985fe07ec090874d018a04f439c820b02121e6a105c7c905fe0acc10085e90d5e0e5407d86b083f70cd419c874d0e72031409ec2c7058607042db88a90f2e1aa409e41a58e7206943a64149804607ec00081490bde0acc31487230e7206943a680c5058e0b0c0d688830b7a22a4365857d05ca116c26486710801069617d80b2829307ec0a08001029217bc082c3c301ba0bec40c816905661c8c4b387db0f4e06943cb810500b2080e2f4879a83f7000419a833902921ce4346870e829300042f7872302921d320e4c0010bde1bc20dbc5f90011067638386cb0ded010e314852b0a3a1bd438f848f06520cec0418981008502de05b829f058501a6125824d1056002403483aa82f306b40da89950afa1ce2011c78b0c26008c0b5c0010f1104f63cd858707c1036e29986ce810301d4538832713820914124800903020eac033813c8047008c3194049860a002c043804880e70acc458893d05fe0bbc10087868047194c2cf85ee800b1c6c51387548003036c002800b07e2000432d81c9070e05e43c3400182d6008c06080010f661d52000c16b0206036c00080730015008e000800b000a036c01183070e9e1d2c20381d702ce1c9a011c3f1033a1e743a5847500461cdc2b6808082d7036c002800100160fc40db86f302d61e720dbc3f10016000400280db0a7a06dc0ce84c90616059c43986dd0ab6234a0dbc53d0dde10fc185816710e628bc39b855b083905ae185819c81b7036c00080050a7a002c0a5865b144a05ac0db80c10f66002c00080050296196c5128754839b15f43d88848836f196c1f886e10ec21d940ef86d9112a1eca0b5c30b1079036e00080050016052c06d816a825f196c183805b0465036e32d838704661d12022c53d060e076c117812f01b60112002c0050f0905c60e08730800b001420b8171036e0726005865b0ed610ec0bb8786836f06dc1ac8658836f002c000865b0f0e0c543748537087e181a039c0730f0d05c620b80050016196c3b087650212077c3814005882e00143a2800b0cb600044f68786800b) (q (ReplayFast.packedGroup 6 0x18a447686490ea20ce4036872880c703c401387bd0cb61e2a006c0070dd200d4029819100c603c401387cb00e61c94387865b001a0a0a039c7cb037a289c44884c10ebe1ca43b2855b0cb62152031c4f101e2009c01085e70f7a0c0c32d80630e4a06f42c68891044e1da40f582b3026a0bbc1a680f480d7173c2e580511149014e010874910f6009c500874f0cb6121c029830b00b623cc033c5c50b821942029c87b004e28043a7865b090e1ef439e80210e22014c3a585e511da0594290802700da01240b789830e7e0a8430f81a706320c5c32a81ed0932112c12084bb096e1aac0c583a5075a0f7a029c87b004e196c3de8711144e1cf201ac035008303c401ec0010eed00d6003802980161d0a010c43f10f6009a00ec65f1199001e003878906121ba2007c58703d61972003c00b001e1ba400e877f0eba03842f08027094610cc014879f0042121c38587d10826174c52582d501661c8c3ed87390f2e1484036800680531ba4005801d0efe003c3ae85e10052009c21980e100ee1c8a014c6e9001600743bf80e10c26003c3ae85e1004e10cc5008797120a1f6c1f587d1082a116c1b484e30ca621f42c387b705c21e6c0f5809e803b1ba40078053003a00d401480270bc20bd434a8712805310e4070806b0e4a292c0208028806b10e4317803500ce009a01ac0e1087200f401a8041945e076c52c403581c200d450184130e1e116c50b403d8e3610e40708a4b0053104c014812b0966231442c85c7035500a60268041148d00763748053001e083401e801d077e00a200ec43901c201ac3af8a270f3a179408a89850f7603f43cc8a8b00da1cec00e805c80db15a40dc84dd043a0e2c2d4406b8d1617143fa403d841a1ba40298439001e18bc01e802900cf032417a403d8dd2014c070862f0872003c521803d00da241450181e503a21cdc004856d14921f4200ec5d30826105452384b3003900f607084390eaa17845008795130a059c39a805d052e174c01e82e280bb08cc16a401d803a04aa029c00b0dd2003c3a985e1004e10fc0298719040e017451d877b0efa28043c083350505014e3a985e1004e014c3c0868b0bca289c3be40538ea6178401380530efa04540214053944e1d4a023c1690fce088a010c0e7092a0d0420985d305a5003e3c486e90042002c023800f087205fc392802300a5003e2f387190f0201fc345877d0bbe003a023c5e700161ba40108613008e1ef421c856f02fe1b4431940478e3201fc3be85df004e03ac02140218f121ba4106800b0bce008434587770872014a010c0210f15008e218809a8043008401185e70405008e374862f0016008c32f8789136a182a011c6e9004218bc155800b0322011c3bf80e10866008c16a4047828e01b42b7877c808728043bd403f876e269a011c7db01f6023401f4021808e177c01080270556002c011804305aa07440f081e502ce029c37b80090e5e10e451a40478bbe0084013820d0556002c02385c50bce1dfc070843314020b5420a879703ca1f6c1b480fb14be00fa023c141004213c4317820d0556002c011804305a60b540e881e1069225ac07d87da8087002c010802302ce0a0c50087970e6a0cc424e402381c21dda010c62f0266059c36e80bf0ec21b8a00fc0dd03ca0b52005c01f001625f4010401f804222fc02180690e99002e01088bf008621ec02380430046008408183f1001600043a6870b018201cc00f8739027a1ecc3ae401f891e0cec3148075003e01ac004806701020a44147807b030204dc0aa406b857604e44e0832d050a09240c0835302aa055c0b6806b07da0eaa040c33b03aa019c0e4826704de09142c0818103d20eaa00fc48f067618a435c801f03120194148815502b204e419080ed004a2582039c0010046002c023870b091e0cec314802100861d340608723116e1ce436588831141007e19d82b314e218a44e086b900ea020449b8291001225b400f4047804222fc023804300e603c40b540738e9a00042ef85e10e7a028c3a540478042010c023842504560ffc3884047808601a401080430176008c3a68723008e228416188cb035a220c2db87730afa2654354879a80d321ec00040478e9a24a43914043805e17640238020805f010c3c4802f00e60002017c939005e010e1df816a805f00bc13c80210086011e21285f080871e24017c02100460aac00082fd0bd621942d78103042222ac38188cb0fd2010a011c02310f6008c1df80230bb21e2401182fd055616ac023878b0e06059c07c87308043008443d8021077e00842ec878900421ba417d80690bb2177c0174069804217643c4802110f600841df802100e61ba41848069004100be2eb868b0bf61c0c3c3878313ae041c017407f8782299a039c86501461c6a034c5d710ca01b4034850911be2a2a034c06d0b5a01a43c5807f0ae61e12036c7f3022a197a034c5ab008f1f343c5404381861e0a017c78911be1daa010c023012a008402180470bde021c289802e808f0004378870b0e46047c039874c8087008404a80430046000400583f1008e021c37487030be217bc0c3848f0836022c3a289b701de0a64284833b11fa0b0c0d680af02a604940918139061e0104026885706ee0022023c75d0de21c2c0c3848f0676011c034873905320cec31488fd0586070405787970196) (ReplayFast.packedGroup 6 0xb0c00981970ca602c4336854708bd01960ed889f133901760068035082e001c040805d0eca019438d89c3010d00fe03a803e80cb01dc032405d80ba270c002405d93861c6c04d808d02f601dc033805c80ef01dc3b5408d8eda02dc03b817300cd02060068035082e001c20d838101021d94032871b011a021e3aa86b30f0d019638d85e70702184c043852f099213f42c3806501e2194a032c78302f61d14032876a810f026c4a4817b0f0e1dac3a288c90a3600e4057810d133a03bc0d6808681030e0404080a50bca14bc26484fd03fe0a2c27484eb0ff60ae405040a58102001600287868143153c2ea862d06dd02061c086130bce0204078871b013614bc26484fd0b0e194a04dc0f10c26026c3c38653016a164422f409b8c260ed2040c5e70702020429784c909fa161c04d805d80ba1c0a04dc6130ca61f1c3c140818102017602e87448103106c4a2870300cf0204033871c8103184c4328653123611bc31c84af0f0e1dac2a385950799019e3b6874700cb00e44ac405d85660bf404d400d806a105c003805d001a0194033876500ea14f4264889b08620e043818127091200241f5807a80cf14f4264889b070217940938899001218ac05f406594861e1a006c05d082e001c032876500ce003203ac0b90f7d019e2838890807f0a6c07886130632246c3df88731072057c22580b1007d003614d80f10c2600340a08a430e4222440d881bb0632246c3df815f089602c43354065806a10c420b80070206017415e8065061a28a40788a4301021c82032c4310bce019429784c9019228a2032c43102ce0034244806714861cdc03a83370d720284032818907d602aa006ca430e420034384405d806a105c003805d014a1d943a284310a7a1a4c0818045018b07ac061c1a70ea9029605284310a7a1a4c39e85e1018e184c521874b0bca132444d86530b0e1ebc00480bf87d607c2052c53d03b60c1c15682d510ea275202ec417000e02fc3b2805d0c26029438986a90e42179429784c90061029605280c28063178401840a5814a03343a840a5899214bc2f280390a5a02944a740c385ea1d84040405d817e1d9401a8431082e001c08185e700ba1d0438880390ec214b43a5852f09921014052c21b035a07ac3b1405d8c26105c17e8a2900ba1aa4390405d882e0bf451489690a12179c1558765006a001c06180a503c2017407480d50012133411781eb0ec21dc401c821a8187094c06140bf806a105c00380bf0862040c06287110e7a0c3451481be818b10c406285e50a5e132406580c10862179429784c90196059c39480cd8bc2014a065c2ad03c2096c275840b081e019c2ea40c58c260bd406285e30e410316156861302ce1aa43b88737007214b40f0825b01d203540048247099a207205fc035082e179c05f80c5073a14bc26480c987020b9c19740c78c5618b43628066818b10c43098a290d521d2a05fc43105fa28a405f80c38c261aa40b387368183059c38740bd8cbe289205bc7470e0a0bf4199819f11f211643ec40b5817a29ac058894681671d4c2f08a2700a61df2056c00b0e3101a60348742813f02e43d9407b813e104a028c48900a201d419b834f069a02840c0807b07d60194055c00901ca0562053c1b30386070405c82c310e61584232829f038901460288075014312243fc809f8cca034a04dc33311e102562f388ea810f179c15582fd05e607ac10c407788521e0a035c00b00861e0201ac00b0eed009e1b4853f106207644d94021936e03c42c6851504421aa432b85a709e616d40b083cf07ae07ca007c37301be1062003c0070f11003630980f110e618d42328653076e151c05a86ba800f001c3748021006a0034007830b0d2a14f451785c30bae009c41e814b0f3a059c05581d710ea13a2007c00d000e1ba4010874501e2009c0358077010e1c4c39085e5100614bc264865b0e4a184c5198381129a003c32940878e8a03c40138021010e196c4018786810f1d14043878a811b179429784c9113213f40ff808b8a9e18f2043c0f10103014c3c340778e8a03c4013830301a101ae00386e9006a1d14078802700d6196c03b871a80ff121c32d88cf0b8a29e203bc58d0a2e1d843b28629035e1eb2035c0070dd200d400687450042290c392806b00e7289c3af406b89e203c401385e706061fbc2c687610eca0acc269873b00d611ec2428a39075625542bb83eb13961022035c7d10566019c03b80730b3214942ab806b05e101de3e882b300ce01cc2e780770aee24d203bc3e906de106406f8009027e0eaa039c41109be1752033c5cb0c5618b402dc36f0821014e30986530b0e21cc2ad859f02e9003601a80070dd2008402980f1004e0644006879900b61c7c185802a80b7003400386e9006a014c078802703221e6432d87bd0eb2121c010805b0f2a1794476868b151625340f580630c4a189c4af83ab023623ba031c4870f5a19442ad85cf0b460e04499405b800e1ba401a8053001a03c401381910f32196c3de8112801b064400386e9006a014c078802700420034185878b0057196c243805b00ce18da006c0070dd200d4029819101e2009c010800d00c601cc392871300ee00ac05787b28057121c32d802b1146257c42289dd0f5901de3eb88fc80e706f4078802711221d94036c7c10a421d6c3af865b090e)))) (q (q (ReplayFast.packedGroup 6 0x150400a865f00d610d430783070e89008600a865f001a001c03588ed004201043cc87250f3a06f402c876115021cec3b283370e19008600a865f001a01ac4768435070e00843b28071100a00b401240218cbe00ac1988805004a008401140258e4a01cc3ce4015801a00e400a80f10002009403f8776804b003421d80390cb605dc0038015007a26c415e84a30676009201ec00d087600e432d8177002a03c400080070efa1dec0ad87cb0e021cbc03a83390ec900e63c5800d007a015c3c5800d007205141068007002a00fc023c1670e620cdc381809f1502029c3ac4039801a011c29d803d002a0af402d87250072122453c81490b9e20c402e8263068d01761b48909015e0cdc0ae4039801a0da415e800706961c3401c8a810f3a06b42c68517035e13ba02dc03d001a011c02bc8731246156c22d8148808f0034003803d002a01043cc8725037a224454087650e1a0cdc39d805900da1e742f380458a6a038a020c007008200fe01f87648083010438f80870dea0cdc0604041940221cc0b3856b0e6a00ec19b8706807b010400a403b8abe119405a86ba802b1d1401a800d002a196c47681f8802b00d400a874480730da444e8263109900ae3a78a010e910056006843b002a0da401582c9059e28b40b1402b8a7610ec52e89b30596058a00ac0150eca00ac3c5402d8c3e1d8447a87948057187c4f440158662005402b802394021cd200ac00d002a0c1c4c2878b0043184c41d86a90f29005600681670f321c942b48521037202042d489e709ba00b41e5858d06aa045c3ce40138bae179c0008752801b1e240118013002a0034015874507021d5401085e502762722015c381149e00863b5809d0f05003600980150a7a008c00b800d0cb610c424381cd144a181c01c85c5139e1eb43fa84110af613940108765068a053c25e83df0122025c062822c80430e0402e874500561dac3c38021129900ae32d8a25017a1d4200ac023002e004c0068007005600543b2803d041a00ec0a0812d0ea900f630f887b07021d8432987870b0e0804282403b8eaa00be3a2809f0e05005603b8381005e1dac05185370bca18a43c287830e8a1d541e980150e06125419d864b0076153c0c985d1113100ee09d8504805f1e143b580770c521e0c3a2878707a61f2c2c680150e62020c38181f7092a192c2bc8657075612644ab402b8046005c009800d000e196c218802f005626c2017c5e50a6e181a015c65b0946077c012c3130f0a1d1404d80a90e05008e0068013002e0c1c0038103004601140ed81eb02d21d9406185e711c60192011c00d0026005c003802b0eca1dac0128077060e00ec01784f10f0600f40118784807b0c1c106812d06e1008e1e9817b077e187c3aa87eb0046126c1bf865308da1a1c241402f805e0cfc0e988470fda220416c403b8702017c01785370d7d00be30f87850e62147c2b486a9124a1e3a015c307008d0096183812f086200aa00bc0170079008e150851f07a610a430f87eb0936069c43f888b0ca60e34079819b0b120d5a00bc02f0eed0056078817b01722a043f582c30386126c2db895308da120c3294013801a001c01280170eca1c6c0098023002a1daa011c0130cb6008c2188487100600e43d6855b0afa1d8404687708073172c312862700b5008e43d80010071004e3b58023006a01dc1c0852d00260d04073849d0075008e07f83810072008c1fb89a880730e042c587610ef9005e38d8061016e1dac05080158e8a14b401c878307a60e3c00b88c9043a169c00a80b10362163431140a18c52196c0ef84310f5a071c40180a10e821bfc055872c8143156c046c52d129e168c2c685c90e95018619a82ad0702040c01a806100770fdc0024025801a001c012803b0ec902160be8742807700ec38d806f8f0a13d43a2406390f600043a184f50ef500ee3b5871b007601dc01a80391516004c03181ad0439018e0738341092a235c16b85cd0ba619243018412802700e44a2821d021a043c4ac821b00261d5411c83d7010a1e0c3818143095d00ee01a871b151600e401184310cb61d545138787062a087403188e10c4a189c19f810b07550096012806f00761dac314808d0e36042405084950c96156c3a28039043a06f4492878c814302843a2408d86760234050871a811b0234090403b8c52196c21889cf014a0ce42e286070a12077c2a1803b0e821dbc37f80a90e5900ee314806300761c42031c039043607ac031406f8ed618a419a8025139e1e0c084871b0072232410e80af035a244447040618bce0bf447c849d12e6068444f4025804a00f643d803c804b040c01283bf0079009615683350bce01bc17e88f9093a0d3c4b9802512de06844b581e700c209744b4865b088502f6314865b0f5a01742ad875b0a2a16342d140b7816e03c401440b780021c643a1817d0cb6077c0e387010e5e02ae05c88b68153070454040a182120282052c65b103d028601c821d037a1b543c680b91191022e2f382130115026e39887830672196c243823c811b1c443a4852700720202045c2b30c52125419d81830c960c9c05486ad137e0bda043c0a7150100360068788810306e410e405d8a7a10c42f284c91476272444c84fd043e022a006c78b082e001c006805d017a1e0c033818f0e89019e1df86130eaa0a6447e8873129a) (ReplayFast.packedGroup 6 0x132c009404986d210dc406404792720002022c0f10bdd00f621b803c800f001c06a803c803f0bec155801e802b10dc00a4027805a009a021c5d90001004600887868083036c3c34007800e1e1a01fca4f0f0d00f61c187868077210c3c34039842e1e1a01bc3670f0d00ce44b8786806322743c3402f840a1e1a016c1fd0f0d00ae2998786805314c43c340278a021e1a012c5030f0d008e27e8786804313243c3401d89e20e1200dc4371259006630c85dd0c6618d41db82a105c20c6418b844904e6066c2a486830d3e1a340fa40178dae263a00ac0270a7e226c413401381e2214443b4011899222743d1889b03961462006c2ab05f221ba003c7db11390016005877b0007023c000c789001a000c2a08005002e23b4000800706d22274426863f02320fac53c4007801a00142f280170002004400184351226001c00c8785005e1d1414c849511fa0b0c0e080af0e6200742094001800600142f2800d002e10d44898a1311da0004003801b0f06105c1b4889d03ba072c1128009022e0fac2588a78800b0034001854100220e1400b8435002a004c0028369139a0e6c025832b077a0522002c0050e8a00640038005002a18bc0068017086a000c00887870f0a00bc3e584950e620074209807b015e02244bd401d892a172c1f481f713ba192a00cc0010ea900160068011002e10d40028002802b005c0008007003200543c1801b8f16019c3a24019801a005c21a83850006150420b8369139a0e6c00c85c514ba29e411284b10c1d00661b484350a82181c30684b1044a205453c4015801a10d40018011000b0c1c08e87ed1226171c3d482d08003000c05188650002003400185e70602284c3bb4003801a00d421a80070206000c00a830d000a179437e40158e3600d4006800511da14d400d8011002a0da4426863f0c7629e41f48992802b1e14290800d003600d40038005000610d4008810300de1d1400a8765037a286424a808b0bee07ac4a085cf042900563a287850e0606f45404005801a00d4003800302060e1400c871b0f8a0fc40068387000e1e1c3a287850d5206f44c6898306c1000e0068035086a006c0088007020600541df871b000a179429a8a1100061d5400e889d059a124a00ec0490f0a14844c6809900fa00cc4c4888d0102087402a855b0e6206b4136826f04f60a52001c0030f0500160038103001a00d40088435002a001200cc4350a76006200ac5e705fa23e4155849d12d225cc00a850a8007006c008800d0006004e21d8487139e172c312862708220d941d540038036003421d865b02ee2194000800702060044056877d144e1d4c0098023119a00a4031877b0f961d940ef800280371e2c0038103001a0084012802d032210d429d8019106a007200cc369073e0e6c048804f003600644d94025800e00840068103006200941868985070a00dc21d853b06d200e44804025804a1c940068007020600c4010874f0bce10ec01587990a760da44678039070a22740d68a810e1a2854484402b8bce003421d8007037a224454087650e1a014439d87cb008a1e72012c5e7001a00c421d802110f600ec012853506d221342ad889d0c26194c31c858708b6266453c841907d621b2012c02110f60004015871b09460094003403b8062003421d800702060e1401b853b06d2233c01cc39f0736024402784b10cf900de010802b09420d8c5444031804221ec014878b0002001c2518719004b21cc2af89230ad600ec18e8447123500860068021004a00c432f88ec806300340108435004a0254003801102060e14018878b0e361e141df8755001a0e1c3c18787123613fc43985910ae20df427c4025801a008421a8025130a105c44e82cd070500960038103001a00440118021086a0e1401280318a760da41cf839b0122090c074804e804b09ac01240238bce23e417e82ab093a26144b98015126100863c58021077e00043a98719144e1df40298001008500863c58011001a001c08185e711f20bf4155849d12e6068400a8209130a008c3bb401585fa179c155897300f20a244b787e48023008400a800d000e0044018803d005a1d1401b87850eaa00bc47e834302e100de21a8541006e00e201ec031077e0004006801100420cd418387650eee10d451d89a88063003400884a7086a00d2008c021001a001c0818011086a00c429d80370c0e183c2f389d914b900de3208643029100c6010803d00621d1438d8007008200da018c00d002210d401083350eca187c38d87550d661e1c18a853511da00c450886430596217a01ec021007a00fc38d8007008e010619c833b0081011e037876480831cc40558702807f1d1401ec00d002210d4010833512d2164c3b24011802a02b4008802d90f605f40344011802a001c0818397004218bc19a8341031a00443bb870308b6000405d892680470004472878280430054006800b0cbe008429d8023144a0efc0168085086a00e647683690c1e181c1c2839f044a2972016c00d002a197c01080230016200421a877680470034010853b002a197c003810300460af4078817d086a183c30385e70619008e00680150cbe008429d8023086a183c3038a5d05921d12011c00b0e861e0438c87b90165008600a865f001a001c010820d0a82008c078817d086a23b4349878b008e26c2011c00d0042)) (q (ReplayFast.packedGroup 5 0x6602c801b006e01a41d54013800e000400980570089004e00381670026000400c8013000200c43a885290d6d004e0118299002621d402d402390a60002005c00700161ba200fc0570d6d006601c81290e25004e0d682c0801b14ac02e400780321d14000800d000e0014070801f0e3611441c0852b00be14640248023008e012c20a4007800e1ba2006c059006200a4038800d009e146402480130aa2018a003c0070001008e4588021004a008c01785550b350126024804c80e301c4026401180220132030c061009900e601c804c809f013c026403f807e013200aca570099003600a804c8007000c006405980b2013200dc01b0099009e013804c80b7016c026401f803e013201bc037009900ae015804c80830104026402180420132019c033009900a6014804c806300c4026406f89ce0132007c00f009901b64ba804c80d315d402640678396013202fc1d10099011e271804c803300643c5403d809a038401e401982ce006201dc04d01c20084015889b060a076c01d4019809a00042ec874500be1ba4070806900ce011c346800100321c52023c0470e25019e026804f01c20084015889b060a00ee01d87dd05a9017e0008745000f01345378887000e01aa02bc5290eea14ac392851d0f32015c008803480af14a43ba852b0e4a14743cc85130de601b4005803103b61d3a02aca6f0dd1013600085d900dd012e20d85d90bd90126010805e802f015c348401580420132009c89f12a10046024801480170004115807300161ddc20d842b00d6005c009878b0ada04a452487770e3622d40084013803601443d185cf12ea004a00bc01b00ce005c02a804b075501ce078806f000101c626681d1106101ae081842c802f1e8c00b85cf00d501be2f7851d0f09005e1b4801b002d00561b48015019e0fac4e2406b80d6146200bc03f002d01b6005878080d713b4398406984b61cc2033c6d70e61018e129858480c3078c39840498b9e06740244017802e1cc2027c1e10e6101360f28029117100fe0e787308073075c398401d81e2109c2f8401b809e018200cc06300310036070876b007a1e12002c0010086006c3a2800d000a1e140bf841b086e1dac29185ec801b003407080348037000401a80030f0a006c1c0803f0a26011200dc04d0036007401c406580a601443e84027804200ac44d80270011016e01084e880770c1402d4039807203ec01d40638bba203a030c3e900ae1e8a02fc2ab1162175202ec5290e2d016e0ed8092800f013c00340598052008443b40118056004202bc47b0f050156242878280a710cc3c14051890e1e0a027c42f0f0500de2bd80368097) (q (ReplayFast.packedGroup 2 0x14c1d480170012009c0168067000d000e0058011007a00ec00688b3000500463a2801102521c6a008c7450016004400e876a800f166c140895c800b00040028167003d0016000800b0026010c0038005001a17ba003c007001610dc01881ad007e018428c8a150029002e000800b00aa1ba400c806b0351) (ReplayFast.packedGroup 1 0x3116a0002001c0350002001400180190702001c00686b6800f002c0288053001e0194010802b000e01b40208033147a01ba003c02b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450193 : (runProg 6 (evenMask 217) (s2450193,get4 s2450193 0) p2450193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h43 h56 h58 h63 h107 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u160 := (R (R u32 (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2450193 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z952,(R (R Z2142 u58 58) u170 170),Z3096⟩,⟨(R u7 Z338 7),(R u71 Z1165 71),Z2361,Z3380⟩,⟨(R (R Z545 u67 67) u107 107),Z1429,Z2643,Z3971⟩,⟨Z788,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2799,Z4138⟩⟩,⟨⟨(R u65 Z67 65),Z1001,Z2236,(R u57 Z3123 57)⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3503⟩,⟨Z593,Z1487,(R u56 Z2660 56),Z3994⟩,⟨(R u65 Z840 65),Z1869,(R u56 Z2862 56),(R u65 Z840 65)⟩⟩,⟨⟨Z181,(R Z1046 u5 5),Z2269,Z3199⟩,⟨Z456,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3670⟩,⟨Z652,Z1545,Z2693,Z4022⟩,⟨Z882,(R u101 Z1937 101),(R u121 Z2935 121),Z882⟩⟩,⟨⟨(R Z272 u5 5),Z1117,Z2335,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z482,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2580,Z3943⟩,⟨(R u7 Z723 7),(R Z1734 u33 33),Z2758,Z4053⟩,⟨Z908,(R (R Z2061 u103 103) u120 120),(R u63 (R u57 Z3012 57) 63),Z908⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z966 u67 67),Z2148,(R Z3100 u122 122)⟩,⟨(R u71 Z362 71),(R u71 Z1172 71),Z2368,Z3386⟩,⟨(R (R Z569 u28 28) u140 140),Z1436,Z2647,Z3975⟩,⟨Z799,Z1829,(R u63 (R u56 Z2808 56) 63),(R (R Z4144 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1017,Z2241,(R u121 Z3138 121)⟩,⟨(R u65 Z424 65),(R u57 Z1254 57),(R (R Z2456 u64 64) u176 176),Z3522⟩,⟨Z597,Z1496,(R u56 Z2664 56),Z4000⟩,⟨(R u65 Z856 65),(R u101 Z1901 101),(R (R (R u56 (R Z2885 u24 24) 56) u64 64) u184 184),(R u65 Z856 65)⟩⟩,⟨⟨Z185,Z1058,(R u37 Z2285 37),(R Z3207 u122 122)⟩,⟨Z462,Z1325,(R u121 Z2516 121),Z3746⟩,⟨Z683,(R Z1550 u96 96),(R u37 Z2710 37),Z4028⟩,⟨Z892,(R u101 Z1941 101),(R u121 Z2939 121),Z892⟩⟩,⟨⟨Z291,Z1124,Z2341,Z3320⟩,⟨Z486,Z1373,(R Z2589 u122 122),(R (R Z3952 u43 43) u107 107)⟩,⟨(R u71 Z745 71),Z1752,(R u56 Z2766 56),Z4063⟩,⟨Z915,(R u121 Z2096 121),(R u121 Z3040 121),Z915⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z974,(R Z2164 u122 122),Z3105⟩,⟨(R u71 Z367 71),Z1220,Z2372,Z3428⟩,⟨Z574,(R Z1445 u96 96),Z2651,Z3981⟩,⟨(R Z809 u96 96),(R Z1844 u164 164),(R u63 Z2817 63),Z4150⟩⟩,⟨⟨Z156,Z1021,Z2261,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z443,(R u121 Z1271 121),Z2475,Z3632⟩,⟨Z605,Z1531,Z2676,(R (R Z4009 u43 43) u107 107)⟩,⟨Z866,(R u37 Z1907 37),(R u57 Z2922 57),Z866⟩⟩,⟨⟨(R Z189 u67 67),(R Z1072 u69 69),(R u101 Z2307 101),(R u63 Z3228 63)⟩,⟨Z472,(R Z1336 u122 122),(R u121 Z2529 121),Z3823⟩,⟨Z699,(R (R Z1603 u96 96) u127 127),(R u101 Z2734 101),Z4038⟩,⟨Z899,(R u56 Z2025 56),(R u121 Z2943 121),Z899⟩⟩,⟨⟨(R u7 Z305 7),Z1129,Z2346,Z3324⟩,⟨Z494,Z1390,Z2594,Z3957⟩,⟨(R u32 Z768 32),Z1756,Z2770,Z4109⟩,⟨Z926,Z2117,(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z926⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z994 u28 28) u148 148),(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨Z386,(R u57 Z1239 57),Z2382,Z3446⟩,⟨Z581,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2656,Z3990⟩,⟨(R u1 Z817 1),Z1860,(R (R (R Z2853 u103 103) u120 120) u127 127),Z4156⟩⟩,⟨⟨Z161,Z1025,Z2265,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z452,(R u121 Z1279 121),Z2483,Z3663⟩,⟨Z631,Z1535,Z2683,Z4014⟩,⟨Z877,(R u101 Z1932 101),(R u57 Z2926 57),Z877⟩⟩,⟨⟨Z261,(R (R (R Z1102 u24 24) u30 30) u150 150),Z2325,(R (R (R u63 (R Z3236 u31 31) 63) u64 64) u191 191)⟩,⟨Z478,(R Z1340 u122 122),(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨Z704,Z1726,Z2748,Z4044⟩,⟨Z904,(R u56 Z2031 56),(R u63 (R u57 Z3000 57) 63),Z904⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1151 u24 24) u31 31) u151 151),Z2353,Z3328⟩,⟨(R (R Z519 u3 3) u43 43),Z1422,(R Z2618 u179 179),Z3962⟩,⟨Z776,(R Z1761 u97 97),Z2788,Z4133⟩,⟨Z944,Z2135,Z3084,Z944⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z958,(R (R Z2143 u58 58) u170 170),Z3097⟩,⟨(R u7 Z341 7),(R u71 Z1167 71),Z2365,Z3382⟩,⟨Z546,Z1430,Z2644,(R (R Z3972 u43 43) u107 107)⟩,⟨Z791,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2802 u120 120),(R (R Z4140 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z68 65),Z1006,Z2238,(R u57 Z3124 57)⟩,⟨(R u65 Z415 65),(R u57 Z1250 57),Z2435,Z3505⟩,⟨Z594,Z1489,Z2661,Z3996⟩,⟨(R u65 Z843 65),Z1870,(R (R (R u56 (R Z2881 u24 24) 56) u64 64) u184 184),(R u65 Z843 65)⟩⟩,⟨⟨Z182,(R Z1049 u5 5),(R Z2271 u107 107),Z3200⟩,⟨Z457,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z2493 57),Z3689⟩,⟨Z670,Z1546,(R Z2696 u120 120),Z4025⟩,⟨Z884,(R u101 Z1938 101),(R u121 Z2936 121),Z884⟩⟩,⟨⟨Z284,Z1120,Z2336,Z3317⟩,⟨Z483,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2583,Z3944⟩,⟨(R u71 Z736 71),(R Z1735 u33 33),Z2760,Z4056⟩,⟨Z909,Z2064,(R u57 Z3014 57),Z909⟩⟩⟩,⟨⟨⟨Z35,(R Z969 u67 67),Z2152,(R Z3101 u122 122)⟩,⟨(R u71 Z363 71),(R u71 Z1174 71),Z2369,Z3390⟩,⟨(R (R Z570 u28 28) u140 140),Z1440,(R u56 Z2648 56),Z3977⟩,⟨Z802,Z1831,(R u56 Z2810 56),(R (R Z4145 u43 43) u107 107)⟩⟩,⟨⟨Z87,Z1018,Z2242,(R u121 Z3149 121)⟩,⟨(R u65 Z428 65),(R u121 Z1265 121),(R (R Z2458 u64 64) u176 176),Z3524⟩,⟨Z598,Z1497,(R u56 Z2665 56),Z4001⟩,⟨Z859,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2919 57),Z859⟩⟩,⟨⟨Z186,Z1060,(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨Z467,Z1326,(R u121 Z2519 121),Z3752⟩,⟨Z685,(R Z1552 u96 96),(R u37 Z2712 37),Z4029⟩,⟨Z894,Z2011,(R u121 Z2940 121),Z894⟩⟩,⟨⟨Z293,Z1126,Z2342,Z3321⟩,⟨Z488,Z1384,(R Z2591 u122 122),Z3953⟩,⟨(R u71 Z748 71),Z1753,(R u56 Z2767 56),(R (R Z4106 u43 43) u107 107)⟩,⟨Z917,(R u121 Z2100 121),Z3052,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z986,(R Z2166 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u71 Z368 71),(R (R Z1232 u96 96) u120 120),Z2373,Z3430⟩,⟨Z575,Z1447,(R u56 Z2652 56),Z3982⟩,⟨(R Z810 u96 96),Z1846,(R u63 Z2821 63),Z4151⟩⟩,⟨⟨Z158,Z1022,Z2262,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z444,(R u121 Z1274 121),Z2477,Z3645⟩,⟨Z609,Z1532,Z2677,Z4010⟩,⟨Z873,(R u37 Z1909 37),(R u57 Z2923 57),Z873⟩⟩,⟨⟨(R Z190 u67 67),Z1076,(R u101 Z2311 101),(R (R (R u63 (R Z3233 u31 31) 63) u64 64) u191 191)⟩,⟨Z473,(R Z1337 u122 122),(R u121 Z2532 121),Z3854⟩,⟨Z701,(R (R Z1604 u96 96) u127 127),(R u101 Z2736 101),Z4041⟩,⟨Z901,(R u56 Z2028 56),(R u121 Z2944 121),Z901⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1141 7),Z2347,Z3325⟩,⟨Z496,Z1391,Z2610,Z3958⟩,⟨(R u32 Z770 32),Z1758,Z2771,Z4111⟩,⟨Z935,Z2124,(R (R (R Z3077 u28 28) u64 64) u188 188),Z935⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z995 u24 24) u28 28) u148 148),Z2223,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z387,(R u57 Z1242 57),(R u63 Z2385 63),Z3449⟩,⟨Z584,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2657,(R (R Z3991 u43 43) u107 107)⟩,⟨(R u1 Z823 1),Z1865,(R (R (R Z2856 u103 103) u120 120) u127 127),Z4159⟩⟩,⟨⟨(R Z163 u3 3),Z1027,Z2266,Z3186⟩,⟨Z453,(R u121 Z1280 121),Z2484,Z3665⟩,⟨Z635,Z1536,Z2687,Z4015⟩,⟨Z878,(R u101 Z1933 101),(R u57 Z2927 57),Z878⟩⟩,⟨⟨Z264,Z1108,Z2329,Z3302⟩,⟨Z479,Z1341,(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨Z705,Z1728,Z2753,Z4045⟩,⟨Z905,(R Z2033 u39 39),(R u57 Z3001 57),Z905⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1158 71),Z2356,Z3359⟩,⟨Z522,Z1423,Z2624,Z3963⟩,⟨(R u32 Z777 32),(R Z1763 u97 97),Z2796,Z4134⟩,⟨Z945,(R (R Z2138 u58 58) u170 170),Z3085,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z961,Z2144,Z3098⟩,⟨(R (R Z360 u24 24) u136 136),(R u71 Z1169 71),Z2366,Z3384⟩,⟨Z548,Z1434,Z2645,Z3973⟩,⟨Z795,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R Z2803 u120 120),(R (R Z4141 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1010,Z2239,(R u121 Z3136 121)⟩,⟨(R u65 Z418 65),(R u57 Z1251 57),Z2436,Z3519⟩,⟨Z595,Z1494,Z2662,Z3997⟩,⟨(R u65 Z847 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R u56 (R Z2883 u24 24) 56) u64 64) u184 184),(R u65 Z847 65)⟩⟩,⟨⟨Z183,Z1051,Z2276,(R Z3205 u122 122)⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2497 57),Z3690⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1547 u96 96),(R Z2699 u120 120),(R (R Z4026 u43 43) u107 107)⟩,⟨Z887,(R u101 Z1939 101),(R u121 Z2937 121),Z887⟩⟩,⟨⟨Z287,Z1121,Z2339,Z3318⟩,⟨Z484,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2586,Z3948⟩,⟨(R u71 Z739 71),Z1749,(R u56 Z2764 56),(R (R Z4057 u43 43) u107 107)⟩,⟨Z910,(R u57 Z2070 57),(R u121 Z3027 121),Z910⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z970,Z2158,(R Z3102 u122 122)⟩,⟨(R u71 Z365 71),(R u71 Z1175 71),Z2370,Z3412⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1441 u96 96),Z2649,Z3978⟩,⟨(R Z807 u96 96),(R Z1839 u164 164),(R u63 (R u56 Z2811 56) 63),Z4147⟩⟩,⟨⟨Z141,Z1019,Z2243,(R u121 Z3150 121)⟩,⟨(R u65 Z431 65),(R u121 Z1268 121),(R (R Z2460 u64 64) u176 176),Z3525⟩,⟨Z599,Z1498,(R u56 Z2666 56),Z4005⟩,⟨Z864,Z1905,(R u57 Z2920 57),Z864⟩⟩,⟨⟨Z187,Z1064,(R u37 Z2296 37),(R Z3210 u122 122)⟩,⟨Z469,Z1328,(R u121 Z2523 121),Z3756⟩,⟨Z687,Z1590,(R u37 Z2716 37),Z4031⟩,⟨Z895,Z2022,(R u121 Z2941 121),Z895⟩⟩,⟨⟨(R Z296 u69 69),Z1127,Z2344,Z3322⟩,⟨Z490,Z1388,(R Z2592 u122 122),Z3954⟩,⟨(R u71 Z751 71),Z1754,(R u56 Z2768 56),Z4107⟩,⟨Z919,(R u121 Z2109 121),(R (R (R Z3073 u58 58) u64 64) u188 188),Z919⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z991 u24 24) u28 28) u148 148),(R Z2167 u122 122),(R u57 Z3110 57)⟩,⟨(R u71 Z369 71),(R (R Z1233 u96 96) u120 120),Z2374,Z3443⟩,⟨Z576,(R (R (R Z1468 u30 30) u31 31) u157 157),(R u56 Z2653 56),Z3983⟩,⟨Z811,Z1850,(R u63 Z2824 63),Z4153⟩⟩,⟨⟨Z159,Z1023,Z2263,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z446,(R u121 Z1276 121),Z2481,Z3651⟩,⟨(R Z621 u5 5),Z1533,Z2681,Z4011⟩,⟨Z875,(R u37 Z1910 37),(R u57 Z2924 57),Z875⟩⟩,⟨⟨Z247,(R (R (R Z1098 u24 24) u30 30) u150 150),(R u101 Z2313 101),(R (R (R u63 (R Z3234 u31 31) 63) u64 64) u191 191)⟩,⟨Z476,(R Z1338 u122 122),Z2554,Z3866⟩,⟨Z702,Z1712,(R u101 Z2740 101),(R (R Z4042 u43 43) u107 107)⟩,⟨Z902,Z2029,(R (R u121 Z2945 121) u122 122),Z902⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1145 7),Z2348,Z3326⟩,⟨Z499,Z1392,(R Z2615 u179 179),Z3960⟩,⟨(R u32 Z774 32),(R Z1759 u97 97),Z2784,Z4112⟩,⟨(R Z940 u3 3),Z2126,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z996 u24 24) u28 28) u148 148),Z2234,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z389 1),(R u57 Z1244 57),(R u63 Z2392 63),Z3488⟩,⟨Z586,(R (R Z1473 u31 31) u157 157),(R u56 Z2658 56),Z3992⟩,⟨(R u1 Z830 1),Z1866,(R (R (R Z2857 u103 103) u120 120) u127 127),Z4160⟩⟩,⟨⟨Z178,Z1028,Z2267,Z3188⟩,⟨Z454,Z1288,Z2487,Z3666⟩,⟨Z644,Z1543,Z2688,Z4017⟩,⟨Z879,(R u101 Z1934 101),(R u57 Z2928 57),Z879⟩⟩,⟨⟨Z267,Z1109,Z2330,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z480,Z1355,(R (R Z2567 u58 58) u178 178),Z3941⟩,⟨(R u7 Z716 7),Z1729,(R u56 Z2754 56),Z4047⟩,⟨Z906,Z2055,(R u57 Z3003 57),Z906⟩⟩,⟨⟨Z334,(R u71 Z1161 71),Z2358,Z3372⟩,⟨Z525,Z1424,Z2641,Z3964⟩,⟨(R u32 Z778 32),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2797,Z4135⟩,⟨Z947,(R (R Z2140 u58 58) u170 170),Z3088,Z947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z964 u67 67),Z2145,(R Z3099 u122 122)⟩,⟨(R u71 Z361 71),(R u71 Z1171 71),Z2367,Z3385⟩,⟨Z555,Z1435,Z2646,Z3974⟩,⟨Z797,Z1818,Z2806,(R (R Z4142 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z70 65),Z1012,Z2240,(R u121 Z3137 121)⟩,⟨(R u65 Z422 65),(R u57 Z1253 57),Z2437,Z3521⟩,⟨Z596,Z1495,Z2663,Z3999⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),(R (R (R u56 (R Z2884 u24 24) 56) u64 64) u184 184),(R u65 Z849 65)⟩⟩,⟨⟨Z184,Z1054,(R u37 Z2278 37),(R Z3206 u122 122)⟩,⟨Z460,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2511 u33 33),Z3696⟩,⟨Z682,(R Z1548 u96 96),(R u37 Z2703 37),Z4027⟩,⟨Z891,(R u101 Z1940 101),(R u121 Z2938 121),Z891⟩⟩,⟨⟨Z290,Z1123,Z2340,Z3319⟩,⟨Z485,Z1372,(R Z2588 u122 122),Z3951⟩,⟨(R u71 Z742 71),Z1750,(R u56 Z2765 56),Z4058⟩,⟨Z913,(R u57 Z2074 57),(R u121 Z3029 121),Z913⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z973,Z2161,(R Z3104 u122 122)⟩,⟨(R u71 Z366 71),Z1209,Z2371,Z3424⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1442 u96 96),Z2650,Z3980⟩,⟨(R Z808 u96 96),(R Z1843 u164 164),(R u63 (R u56 Z2815 56) 63),Z4148⟩⟩,⟨⟨Z155,Z1020,Z2260,Z3158⟩,⟨Z440,(R u121 Z1270 121),(R (R Z2461 u64 64) u176 176),Z3613⟩,⟨Z602,Z1499,Z2675,Z4008⟩,⟨Z865,(R u37 Z1906 37),(R u57 Z2921 57),Z865⟩⟩,⟨⟨(R Z188 u67 67),Z1067,(R Z2299 u173 173),(R u63 Z3225 63)⟩,⟨Z470,Z1331,(R u121 Z2525 121),Z3774⟩,⟨Z690,Z1591,(R u101 Z2729 101),Z4032⟩,⟨Z897,(R u56 Z2023 56),(R u121 Z2942 121),Z897⟩⟩,⟨⟨(R u7 Z304 7),Z1128,Z2345,Z3323⟩,⟨Z493,Z1389,(R Z2593 u122 122),Z3955⟩,⟨Z758,Z1755,(R u56 Z2769 56),Z4108⟩,⟨Z922,(R (R Z2112 u97 97) u107 107),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z922⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z992 u24 24) u28 28) u148 148),(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨(R u71 Z370 71),Z1235,Z2375,Z3445⟩,⟨Z578,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u56 Z2654 56),Z3987⟩,⟨(R u1 Z814 1),Z1853,Z2845,Z4155⟩⟩,⟨⟨Z160,Z1024,Z2264,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z450,(R u121 Z1277 121),Z2482,Z3661⟩,⟨Z628,Z1534,Z2682,Z4012⟩,⟨Z876,(R u37 Z1913 37),(R u57 Z2925 57),Z876⟩⟩,⟨⟨Z259,(R (R Z1099 u24 24) u150 150),(R u101 Z2320 101),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩,⟨Z477,(R Z1339 u122 122),(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z703,Z1724,(R u101 Z2742 101),Z4043⟩,⟨Z903,(R u56 Z2030 56),Z2999,Z903⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1148 7),Z2351,Z3327⟩,⟨(R (R Z515 u3 3) u43 43),Z1393,(R Z2616 u179 179),Z3961⟩,⟨(R u32 Z775 32),(R Z1760 u97 97),Z2786,(R (R Z4132 u43 43) u107 107)⟩,⟨(R Z943 u3 3),Z2132,Z3083,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z998,Z2235,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z395 1),(R u57 Z1245 57),(R (R Z2404 u39 39) u43 43),Z3500⟩,⟨Z591,Z1475,(R u56 Z2659 56),Z3993⟩,⟨(R Z833 u145 145),Z1868,(R u56 Z2860 56),Z4165⟩⟩,⟨⟨Z179,Z1032,Z2268,Z3198⟩,⟨Z455,(R (R (R Z1309 u28 28) u30 30) u154 154),Z2488,Z3668⟩,⟨(R Z647 u69 69),Z1544,Z2689,Z4018⟩,⟨Z880,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z880⟩⟩,⟨⟨(R Z269 u5 5),Z1115,Z2332,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z481,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2570,Z3942⟩,⟨(R u7 Z720 7),Z1732,(R u56 Z2755 56),Z4048⟩,⟨Z907,(R (R Z2060 u103 103) u120 120),(R u63 (R u57 Z3010 57) 63),Z907⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z1163 71),Z2359,Z3375⟩,⟨(R (R Z541 u67 67) u107 107),Z1428,Z2642,Z3968⟩,⟨Z785,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2798,Z4137⟩,⟨Z948,(R (R Z2141 u58 58) u170 170),Z3095,Z948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450193 ok2450193)
