import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2377398 : Store4 := (node (node (node (node (node (lf 155653) (lf 1441187619047604256) (lf 140203907735783) (lf 155653)) (node (lf 48930482233353) (lf 1744981) (lf 16846250171) (lf 48930482233353)) (node (lf 100616656707747) (lf 139103322218715) (lf 3490073) (lf 100616656707747)) (node (lf 101717107957911) (lf 66527500754985) (lf 3506557) (lf 101717107957911))) (node (node (lf 9887797112474236461060) (lf 15637995717) (lf 132507192107217) (lf 9887797112474236461060)) (node (lf 2214846487) (lf 1777753) (lf 140203773386943) (lf 2214846487)) (node (lf 58827831877675) (lf 53332690034775) (lf 3375425) (lf 58827831877675)) (node (lf 136902151184553) (lf 16712016101) (lf 1523770) (lf 136902151184553))) (node (node (lf 5436219409) (lf 15705260236) (lf 16980582645) (lf 5436219409)) (node (lf 53328528777241) (lf 123709622509721) (lf 141304224751857) (lf 53328528777241)) (node (lf 12819226795) (lf 12986944728738332016672) (lf 3424597) (lf 12819226795)) (node (lf 16980123821) (lf 68726792478821) (lf 123159530176596) (lf 16980123821))) (node (node (lf 10470228114) (lf 62128917192721) (lf 2039929) (lf 10470228114)) (node (lf 123705863905425) (lf 14967070875) (lf 3416479) (lf 123705863905425)) (node (lf 132504104607919) (lf 195720318353509) (lf 3441009) (lf 132504104607919)) (node (lf 106115691372719) (lf 132507057823949) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 872488965) (lf 55531042086981) (lf 140203773452463) (lf 872488965)) (node (lf 10805780617) (lf 186922882998340) (lf 25502392428) (lf 10805780617)) (node (lf 100617059360931) (lf 123709890928845) (lf 3522845) (lf 100617059360931)) (node (lf 855785096552530086) (lf 66528037642281) (lf 116558433779736) (lf 855785096552530086))) (node (node (lf 385041) (lf 15637979273) (lf 9445818464106941382832) (lf 385041)) (node (lf 4228112407) (lf 53332287348761) (lf 1153061708313116862) (lf 4228112407)) (node (lf 1351139265060642858) (lf 140202833862871) (lf 3506497) (lf 1351139265060642858)) (node (lf 1116998273120665752) (lf 16175145129) (lf 1835104) (lf 1116998273120665752))) (node (node (lf 11879587985) (lf 7315529805) (lf 16980549845) (lf 11879587985)) (node (lf 53330676293657) (lf 15101272277) (lf 141304224686273) (lf 53330676293657)) (node (lf 1450033) (lf 9445746397716005191888) (lf 3277151) (lf 1450033)) (node (lf 138551351525548) (lf 62129722662957) (lf 136353804124246) (lf 138551351525548))) (node (node (lf 47830433718291) (lf 14027432081) (lf 136905641238713) (lf 47830433718291)) (node (lf 1368227) (lf 68725987057755) (lf 3178765) (lf 1368227)) (node (lf 132503030833297) (lf 1892455) (lf 3408249) (lf 132503030833297)) (node (lf 140200686117023) (lf 132507057627309) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 22541666230281) (lf 14295867589) (lf 62129454063665) (lf 22541666230281)) (node (lf 50031738724379) (lf 9003002018649834406084) (lf 17249050845) (lf 50031738724379)) (node (lf 1035923583082487970) (lf 123709890863261) (lf 3424553) (lf 1035923583082487970)) (node (lf 855784546461073558) (lf 128108608659625) (lf 1376296) (lf 855784546461073558))) (node (node (lf 1433759) (lf 1044953874094915720) (lf 2007251) (lf 1433759)) (node (lf 14966579355) (lf 66526426865689) (lf 141304359002337) (lf 14966579355)) (node (lf 1941677) (lf 140202699579551) (lf 3342661) (lf 1941677)) (node (lf 12819325099) (lf 16040960235) (lf 2031736) (lf 12819325099))) (node (node (lf 1812127763) (lf 14027432133) (lf 991319) (lf 1812127763)) (node (lf 123705863954589) (lf 16711950553) (lf 141303419248833) (lf 123705863954589)) (node (lf 62125695672361) (lf 9445746397715736690848) (lf 3539297) (lf 62125695672361)) (node (lf 1564735) (lf 68726792429645) (lf 126459138850916) (lf 1564735))) (node (node (lf 118207768879251) (lf 15101206673) (lf 1121530463204868280) (lf 118207768879251)) (node (lf 11611218083) (lf 68725987057749) (lf 3211535) (lf 11611218083)) (node (lf 132504104607889) (lf 1071984270166999206) (lf 3506553) (lf 132504104607889)) (node (lf 140200551833775) (lf 139104127393965) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 11342585993) (lf 125358554316997) (lf 13577312605488510795824) (lf 11342585993)) (node (lf 1279039888305635340) (lf 999917878962176150) (lf 8523604031) (lf 1279039888305635340)) (node (lf 1333122667527872520) (lf 139103053652125) (lf 3359023) (lf 1333122667527872520)) (node (lf 101717107875993) (lf 16712016103) (lf 126455112319016) (lf 101717107875993))) (node (node (lf 2214731785) (lf 181426532859980) (lf 2056371) (lf 2214731785)) (node (lf 1318945) (lf 136903762043093) (lf 141304358969537) (lf 1318945)) (node (lf 7449600047) (lf 1843297) (lf 3342667) (lf 7449600047)) (node (lf 12550774941) (lf 1941613) (lf 126456051843126) (lf 12550774941))) (node (node (lf 10537345171) (lf 15906480325) (lf 1040439) (lf 10537345171)) (node (lf 123705863938201) (lf 1794139) (lf 3195139) (lf 123705863938201)) (node (lf 62126769446929) (lf 15772475619) (lf 3539301) (lf 62126769446929)) (node (lf 69823350956091) (lf 139104127639781) (lf 138553901154406) (lf 69823350956091))) (node (node (lf 118209782210711) (lf 14698586323) (lf 16980599003) (lf 118209782210711)) (node (lf 1368103) (lf 68725987057693) (lf 3162391) (lf 1368103)) (node (lf 12282388627) (lf 62129454243941) (lf 3391869) (lf 12282388627)) (node (lf 35738356162593) (lf 62129856929895) (lf 35738356162593) (lf 35738356162593))))) (node (node (node (node (lf 141839281831940) (lf 175926222913568) (lf 140203907735727) (lf 141839281831940)) (node (lf 1261056276323049494) (lf 51133264076869) (lf 16846119099) (lf 1261056276323049494)) (node (lf 127004935774371) (lf 123709890977949) (lf 3522841) (lf 127004935774371)) (node (lf 105015777091751) (lf 66528037642341) (lf 3539325) (lf 105015777091751))) (node (node (lf 9887797121270329483268) (lf 15638077639) (lf 9445818464107210014928) (lf 9887797121270329483268)) (node (lf 4228128799) (lf 53332287348821) (lf 1153061709118554334) (lf 4228128799)) (node (lf 58827831894059) (lf 53332690001951) (lf 3408193) (lf 58827831894059)) (node (lf 136902151184537) (lf 136904835899561) (lf 1572928) (lf 136902151184537))) (node (node (lf 10805715081) (lf 1679437) (lf 16712114405) (lf 10805715081)) (node (lf 35736342732817) (lf 16711885015) (lf 141304224751841) (lf 35736342732817)) (node (lf 12819226791) (lf 12986944727638820388896) (lf 3473749) (lf 12819226791)) (node (lf 16980123805) (lf 68726792478765) (lf 125358553464916) (lf 16980123805))) (node (node (lf 14228324498) (lf 1513262256791060496) (lf 206716307046488) (lf 14228324498)) (node (lf 123708011454617) (lf 9224371956933029675162) (lf 3514795) (lf 123708011454617)) (node (lf 106114751766697) (lf 195720049893444) (lf 3457393) (lf 106114751766697)) (node (lf 106115691372703) (lf 132507057823917) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 4630585349) (lf 55531042021381) (lf 1080995317913796782) (lf 4630585349)) (node (lf 7969822190145161576584) (lf 186923151433796) (lf 25502392412) (lf 7969822190145161576584)) (node (lf 127005875298467) (lf 139103322218709) (lf 3178785) (lf 127005875298467)) (node (lf 855785096552530070) (lf 132506789404901) (lf 123155503644696) (lf 855785096552530070))) (node (node (lf 148437157003280) (lf 15638077577) (lf 9445818463007429755056) (lf 148437157003280)) (node (lf 6375858207) (lf 66526426882073) (lf 1148555359906676926) (lf 6375858207)) (node (lf 1351139265060642828) (lf 123710025162911) (lf 3522881) (lf 1351139265060642828)) (node (lf 1531963) (lf 16712016041) (lf 1867876) (lf 1531963))) (node (node (lf 14027071633) (lf 5436448781) (lf 16443547861) (lf 14027071633)) (node (lf 53330676293649) (lf 136904298930389) (lf 141303956250849) (lf 53330676293649)) (node (lf 35737416622121) (lf 8302034753247350751392) (lf 3408225) (lf 35737416622121)) (node (lf 138551351525532) (lf 68727060930637) (lf 138552827412566) (lf 138551351525532))) (node (node (lf 47830836387863) (lf 132506252353741) (lf 1153058410180968664) (lf 47830836387863)) (node (lf 1400995) (lf 53332555816989) (lf 3195149) (lf 1400995)) (node (lf 106114751733905) (lf 13208364209916567142438) (lf 3424633) (lf 106114751733905)) (node (lf 140200551866551) (lf 139104127590605) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1188972292932182020) (lf 15369609413) (lf 13577312605488510992464) (lf 1188972292932182020)) (node (lf 50029859659795) (lf 1761367) (lf 16980484317) (lf 50029859659795)) (node (lf 1384489) (lf 139103322218653) (lf 3522857) (lf 1384489)) (node (lf 106115288719529) (lf 136905372803303) (lf 116559507521576) (lf 106115288719529))) (node (node (lf 11678236816) (lf 1044953874766020744) (lf 2007219) (lf 11678236816)) (node (lf 12819095703) (lf 66526963769369) (lf 141304359002305) (lf 12819095703)) (node (lf 4228259887) (lf 1008928926708973726) (lf 3162443) (lf 4228259887)) (node (lf 9224227823600260169882) (lf 16040943843) (lf 2064508) (lf 9224227823600260169882))) (node (node (lf 1237139) (lf 14832771277) (lf 991287) (lf 1237139)) (node (lf 106113677910169) (lf 15101272217) (lf 9482770506746634698944) (lf 106113677910169)) (node (lf 62126769446957) (lf 9445746396616225063072) (lf 3391845) (lf 62126769446957)) (node (lf 35738356244535) (lf 68726792429613) (lf 131956697071716) (lf 35738356244535))) (node (node (lf 100615985504407) (lf 16174948497) (lf 1153058409375531192) (lf 100615985504407)) (node (lf 15369314467) (lf 53332555767837) (lf 3244303) (lf 15369314467)) (node (lf 8855301943827497320616) (lf 1044962122311188646) (lf 3539321) (lf 8855301943827497320616)) (node (lf 140200551833759) (lf 8855504637150434525356) (lf 140200551833759) (lf 140200551833759)))) (node (node (node (lf 11342651529) (lf 1630279) (lf 13577312605488242360368) (lf 11342651529)) (node (lf 1279072873855819802) (lf 972895731106496662) (lf 141304358887647) (lf 1279072873855819802)) (node (lf 8560118009301034123400) (lf 9298167940976811278492) (lf 3359035) (lf 8560118009301034123400)) (node (lf 136901614297257) (lf 136904835915945) (lf 131952670539816) (lf 136901614297257))) (node (node (lf 3288473609) (lf 1794253) (lf 1859795) (lf 3288473609)) (node (lf 35736342749209) (lf 119311441764505) (lf 141304358904033) (lf 35736342749209)) (node (lf 91277957943850287122169894) (lf 53332555800657) (lf 3178833) (lf 91277957943850287122169894)) (node (lf 16980074669) (lf 62129722712165) (lf 139650191573046) (lf 16980074669))) (node (node (lf 14295441555) (lf 15906611405) (lf 843863) (lf 14295441555)) (node (lf 123705863938193) (lf 6376087579) (lf 3227907) (lf 123705863938193)) (node (lf 132503030849709) (lf 15504007331) (lf 3359079) (lf 132503030849709)) (node (lf 35738356211759) (lf 130307900350637) (lf 139653412798566) (lf 35738356211759))) (node (node (lf 819742003801809042) (lf 14698602707) (lf 17114816747) (lf 819742003801809042)) (node (lf 56627600613411) (lf 68725718556749) (lf 3277079) (lf 56627600613411)) (node (lf 12550824083) (lf 57731273498665) (lf 3416479) (lf 12550824083)) (node (lf 1441187619047604256) (lf 62129856897071) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 1335443) (lf 9445602264933327044768) (lf 140203773485287) (lf 1335443)) (node (lf 1261056275853262856) (lf 1531274456747122756) (lf 2072701) (lf 1261056275853262856)) (node (lf 100617059377319) (lf 139103053766869) (lf 3391773) (lf 100617059377319)) (node (lf 105015777091735) (lf 62129454227497) (lf 3383707) (lf 105015777091735))) (node (node (lf 95118293082253) (lf 14564253833) (lf 9445818464107210014896) (lf 95118293082253)) (node (lf 2080595991) (lf 48934106603545) (lf 1153061709118554302) (lf 2080595991)) (node (lf 837765199746654370) (lf 12913288357382577635358) (lf 3440961) (lf 837765199746654370)) (node (lf 136901614182553) (lf 16712081641) (lf 1736788) (lf 136901614182553))) (node (node (lf 11879456905) (lf 5436448837) (lf 16712114389) (lf 11879456905)) (node (lf 53330676293661) (lf 14564384921) (lf 141304224751809) (lf 53330676293661)) (node (lf 16040452263) (lf 123710025212121) (lf 3539285) (lf 16040452263)) (node (lf 16979959965) (lf 68727060930661) (lf 138552693194836) (lf 16979959965))) (node (node (lf 14228357272) (lf 1513271052884082704) (lf 141303956283625) (lf 14228357272)) (node (lf 123708011454609) (lf 1810525) (lf 3547567) (lf 123708011454609)) (node (lf 132503030833321) (lf 1603340847951945796) (lf 3482023) (lf 132503030833321)) (node (lf 140200686117047) (lf 139104396091597) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 1122313) (lf 1459212463857246212) (lf 1144046262788374702) (lf 1122313)) (node (lf 32437673631771) (lf 1531274456747122756) (lf 208915598770268) (lf 32437673631771)) (node (lf 127005875364007) (lf 123709890928797) (lf 3211553) (lf 127005875364007)) (node (lf 828762948696850582) (lf 136904835916005) (lf 1277980) (lf 828762948696850582))) (node (node (lf 1302673) (lf 1044953874766020804) (lf 2056437) (lf 1302673)) (node (lf 12819112095) (lf 66526963769429) (lf 141304359002361) (lf 12819112095)) (node (lf 11879686315) (lf 140202833862815) (lf 3547567) (lf 11879686315)) (node (lf 172627486793770) (lf 1925227) (lf 1884262) (lf 172627486793770))) (node (node (lf 14027202705) (lf 6241755205) (lf 1040505) (lf 14027202705)) (node (lf 87046200935750735069642768) (lf 123709622493337) (lf 141303956250817) (lf 87046200935750735069642768)) (node (lf 62126769446959) (lf 9445746397716005191840) (lf 3490145) (lf 62126769446959)) (node (lf 138550948757660) (lf 68727060930605) (lf 136354475212896) (lf 138550948757660))) (node (node (lf 10256777044239291965458) (lf 132505178579089) (lf 1153058410180968632) (lf 10256777044239291965458)) (node (lf 1466531) (lf 68725718605909) (lf 3244301) (lf 1466531)) (node (lf 132504104607913) (lf 128108608413863) (lf 3449251) (lf 132504104607913)) (node (lf 140200551866543) (lf 139104127590573) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 92919001391241) (lf 15369674949) (lf 13577312605488510992432) (lf 92919001391241)) (node (lf 837756402579759250) (lf 12617996333166656798742) (lf 9445872513900345131228) (lf 837756402579759250)) (node (lf 1333122667527872550) (lf 139103053717709) (lf 3391789) (lf 1333122667527872550)) (node (lf 106115288719513) (lf 16175145191) (lf 123156577386536) (lf 106115288719513))) (node (node (lf 1187857) (lf 1044953874766004360) (lf 2056419) (lf 1187857)) (node (lf 14966579351) (lf 123709622509781) (lf 141304358969585) (lf 14966579351)) (node (lf 4228243499) (lf 1144037465621479582) (lf 3195211) (lf 4228243499)) (node (lf 12953542813) (lf 16040943787) (lf 2080894) (lf 12953542813))) (node (node (lf 1269907) (lf 15906513101) (lf 1040487) (lf 1269907)) (node (lf 123705863954585) (lf 136904298930329) (lf 3162371) (lf 123705863954585)) (node (lf 35737416572945) (lf 15504023779) (lf 3424613) (lf 35737416572945)) (node (lf 35738356244527) (lf 59930162339885) (lf 131956831289446) (lf 35738356244527))) (node (node (lf 118209782161559) (lf 132506252353681) (lf 17114833147) (lf 118209782161559)) (node (lf 15369347235) (lf 68725987057741) (lf 3260687) (lf 15369347235)) (node (lf 12550856883) (lf 1071984270166769830) (lf 3187075) (lf 12550856883)) (node (lf 9371810785588751483038) (lf 9298226494919463764140) (lf 9371810785588751483038) (lf 9371810785588751483038)))) (node (node (node (lf 92369178460297) (lf 15503909063) (lf 13577312604388730732592) (lf 92369178460297)) (node (lf 1279072873855819788) (lf 999917878962077846) (lf 141304358887615) (lf 1279072873855819788)) (node (lf 32438747504683) (lf 9298154428528259072156) (lf 3277119) (lf 32438747504683)) (node (lf 136901614297241) (lf 15638257833) (lf 1409068) (lf 136901614297241))) (node (node (lf 3288604689) (lf 1925325) (lf 1728691) (lf 3288604689)) (node (lf 53330676293663) (lf 15101272279) (lf 141304358904001) (lf 53330676293663)) (node (lf 12819243183) (lf 12986944728738600517664) (lf 3211601) (lf 12819243183)) (node (lf 16980074653) (lf 68727060930667) (lf 138550948364346) (lf 16980074653))) (node (node (lf 14295474323) (lf 1712209) (lf 843831) (lf 14295474323)) (node (lf 123708011454621) (lf 14967087323) (lf 3252619) (lf 123708011454621)) (node (lf 106114751783081) (lf 1053968771944571042) (lf 3285391) (lf 106114751783081)) (node (lf 35738356211743) (lf 139104127639725) (lf 138554572243056) (lf 35738356211743))) (node (node (lf 963857191877664914) (lf 14430134419) (lf 17114816731) (lf 963857191877664914)) (node (lf 56628003282983) (lf 68725718556701) (lf 3408153) (lf 56628003282983)) (node (lf 1499191) (lf 66528037642343) (lf 3441021) (lf 1499191)) (node (lf 175926223028272) (lf 132507192090855) (lf 175926223028272) (lf 175926223028272))))) (node (node (node (node (lf 1327250) (lf 1613893) (lf 140203773485231) (lf 1327250)) (node (lf 1261056276323049480) (lf 186923151458389) (lf 208915598770268) (lf 1261056276323049480)) (node (lf 127005875314855) (lf 139103053766813) (lf 3490077) (lf 127005875314855)) (node (lf 101717107859607) (lf 66527500738601) (lf 1245208) (lf 101717107859607))) (node (node (lf 253969) (lf 15637995657) (lf 9445818464107209818288) (lf 253969)) (node (lf 4228112411) (lf 66526963769431) (lf 1153061709118423230) (lf 4228112411)) (node (lf 1417261) (lf 140202833862875) (lf 3473729) (lf 1417261)) (node (lf 864792845495894168) (lf 136905372803241) (lf 1753174) (lf 864792845495894168))) (node (node (lf 14026940553) (lf 6241787981) (lf 16980549861) (lf 14026940553)) (node (lf 35736342700049) (lf 136903762043033) (lf 141304224686305) (lf 35736342700049)) (node (lf 16040583343) (lf 123710025212113) (lf 3359063) (lf 16040583343)) (node (lf 105565599924380) (lf 62129722662989) (lf 126458199326806) (lf 105565599924380))) (node (node (lf 1237015) (lf 16174948557) (lf 141303956283577) (lf 1237015)) (node (lf 7084274890716363292816) (lf 53332555817045) (lf 3326217) (lf 7084274890716363292816)) (node (lf 132504104607917) (lf 9003074085041039229124) (lf 3375481) (lf 132504104607917)) (node (lf 140200686117039) (lf 139104396091565) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 22541666164741) (lf 1459221259950268420) (lf 1974385) (lf 22541666164741)) (node (lf 32437539397651) (lf 14832804037) (lf 16980599021) (lf 32437539397651)) (node (lf 819750800968704162) (lf 139103322218701) (lf 3408169) (lf 819750800968704162)) (node (lf 855785096552431766) (lf 15638257893) (lf 126454307012636) (lf 855785096552431766))) (node (node (lf 1433745) (lf 972891882010476680) (lf 2007267) (lf 1433745)) (node (lf 10671579287) (lf 53332287332377) (lf 141304359002353) (lf 10671579287)) (node (lf 1417387) (lf 140202699612375) (lf 3178821) (lf 1417387)) (node (lf 172627486793754) (lf 7315742763) (lf 1966192) (lf 172627486793754))) (node (node (lf 7674638256168252833928) (lf 5167947789) (lf 991335) (lf 7674638256168252833928)) (node (lf 87046201075363972919820304) (lf 16711885013) (lf 141303956119745) (lf 87046201075363972919820304)) (node (lf 35737416605737) (lf 9445746397716005126304) (lf 3514795) (lf 35737416605737)) (node (lf 138551351410844) (lf 62129722466349) (lf 138553498501216) (lf 138551351410844))) (node (node (lf 100615582834835) (lf 16175079633) (lf 1153058410180837560) (lf 100615582834835)) (node (lf 15235080355) (lf 53332555767885) (lf 3162383) (lf 15235080355)) (node (lf 132503030800529) (lf 1071984270166999238) (lf 3473785) (lf 132503030800529)) (node (lf 140200551866527) (lf 130307497500845) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 10268844169) (lf 125908377247941) (lf 111225344864161882050265136) (lf 10268844169)) (node (lf 1286173) (lf 999917878962176198) (lf 2089087) (lf 1286173)) (node (lf 10920940892388331929608) (lf 139103053717661) (lf 3522861) (lf 10920940892388331929608)) (node (lf 136902151184567) (lf 132506789404841) (lf 125355600674856) (lf 136902151184567))) (node (node (lf 1140957193) (lf 745549) (lf 2056403) (lf 1140957193)) (node (lf 14966841503) (lf 14564384981) (lf 141304358969569) (lf 14966841503)) (node (lf 4228243495) (lf 1144036915530088606) (lf 3244363) (lf 4228243495)) (node (lf 16980123835) (lf 9224444023324234498218) (lf 117659958689846) (lf 16980123835))) (node (node (lf 14161240211) (lf 14832738501) (lf 1040471) (lf 14161240211)) (node (lf 123708011454623) (lf 16711884953) (lf 3187075) (lf 123708011454623)) (node (lf 62126769446953) (lf 15772459235) (lf 3457381) (lf 62126769446953)) (node (lf 35738356244511) (lf 139104396091627) (lf 136354877866086) (lf 35738356244511))) (node (node (lf 118209782145171) (lf 14430150867) (lf 16980599019) (lf 118209782145171)) (node (lf 15369347241) (lf 53332555702301) (lf 3326223) (lf 15369347241)) (node (lf 12282388643) (lf 1908841) (lf 3219847) (lf 12282388643)) (node (lf 1581121) (lf 1957999) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1155085) (lf 15436792007) (lf 141303419363565) (lf 1155085)) (node (lf 1286299) (lf 999917328870719638) (lf 141304358756543) (lf 1286299)) (node (lf 32438613270563) (lf 1826911) (lf 3350935) (lf 32438613270563)) (node (lf 106115288604825) (lf 16175145189) (lf 1490998) (lf 106115288604825))) (node (node (lf 5436088337) (lf 1925339) (lf 1126034062429536434) (lf 5436088337)) (node (lf 35736342732825) (lf 136904298930391) (lf 141304358772929) (lf 35736342732825)) (node (lf 16040468655) (lf 12986944728738600452128) (lf 3391829) (lf 16040468655)) (node (lf 12953428125) (lf 62129722712109) (lf 139650862661696) (lf 12953428125))) (node (node (lf 14295474329) (lf 62128917192781) (lf 712759) (lf 14295474329)) (node (lf 106113677861009) (lf 14967070931) (lf 3350935) (lf 106113677861009)) (node (lf 132503030849705) (lf 1603340847951945796) (lf 3408241) (lf 132503030849705)) (node (lf 96114251522628260181950494) (lf 139104396091621) (lf 138555109113976) (lf 96114251522628260181950494))) (node (node (lf 1253401) (lf 981902380739747986) (lf 17114816699) (lf 1253401)) (node (lf 56628540153895) (lf 123709890978005) (lf 3424537) (lf 56628540153895)) (node (lf 105015777091763) (lf 62129454243881) (lf 3473789) (lf 105015777091763)) (node (lf 175926223028256) (lf 140203907735787) (lf 175926223028256) (lf 175926223028256))))))
set_option maxRecDepth 524288 in
private def p2377398 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11ac3398377073216ac2d684550cee15dc24a46ef82ae11040fe820303a2076406485b50cee16a42528495094e0ec4193824104aa1bb616883528dd7014c03e46e982ae110437386e90cee12541dc85230c3e110416186bb08d616ac1bb83608dd3115436585ac8dcf080c0fe80c903a207642d485b50cee193a30ac4c10b5e18542d046d78bd21afa30ac5bf0dae1852372c079066a0a5a35fc2af0d7d1b5e2c3859f0dae12b4371c5b50dc3115c2d346d78dae12b42da86df88aa16b236bc6df095a130c1cc8157058608742d485b50b5603240ec83850402148c292861f0a221b5a36fc4c1095a130c26286dd8d3a0b0c3368187021618bc36dc27d000d1b661b78373028a103236bc1190dab0034118820706c51b4e1b7814501d2043a368c197074a11b209fc13f08151b0e12e834e8d3b0b0c1cc869c8b7f16fc2d946bb858619ca332c39906e116fe2d886c30d9a11042df859d0d761992367c1c30b191b360e085a28d8716c436185b28d8f0a7414d849b0d8d1b2e1cc86c9858611aa363c43b06dd1b0e34b86bb0d8612b4362c4590b6919f633e8118803f007c09546c383ee05f435e46c1829e07f235fc2f3050d1af60d3846e8b7f131425684590b7d1aee16186b988be169a35bc31f094d1a5e22085b28ccb19cc2358399074a16bc0a8864b0b5a19942d545e3894e16d22c2c151083915de1dc83608aeb1104260839308d515960a683bd0c25158e13a84bb085514b62028359076d147e22585e2807f028c01f451988f21a5a20fc147083d139e28f84e68a0f15dc28344eb8aee13aa015c5750055144e29685128a2f14b428b44ef8aca158a09dc5850a3204ea015c4ef005513ce279802a883f12741d8841f0819190e0cc86428d2f09e434b468f89961a3a1fdc44507f5146e10e836e89eb13d401540ad8b0a146a024c04901591ad6194826f057a0d220adc16902b600ca359c20705091ac603c818a8d5f100c213450b805613bc2ba850a8bcf1014252455d8bce122a27ac55d09e9197e200865f0d41162e15682b10b1516de22884530b6d1ab61ca840108511aae10e82968d5301c414c46438316062403986428d4f10a4215825b07620902352c655091507860f181e1006518860b586208cc307c40f98032811701d4045431d847a0c722bdc3d3079a174a00cc019023515b6217866089ab10bc200839506e1000e2ba84d5000514fe2b4857b0a7d15ae2b5856d0ac11a8e16b83ab003608d229fc53f0d211a86200836e8c4710e40bf84a48bb7064c311427b85360a7413d83348113010c044801c8b77176c22e85ba8d3f0afc14c469d88e6134c22084708a730be424542398a7208e234dc47108de0e942694699870a0462339c4430ce519961bd86650cfa0d8234bc30505c51a561c18693878a198c231469185e20a1a347c3a505a211ca32ac655050d1a3615f846e8d171224314c55f0839155e31485568a070f1424444ff8ada13fa272c4e50a0513c6278802a8d070acc0a986828d130e64235455387920e1429184e189c2154c1b04687855a1a0a342c10703111a0e062862d8c5a118a276c4ed023114462b685108d0315e41a144ed89da144229bc537047119fe05f81fe8cfb187c287467b855e0324041467987920d8233bc4750b6919d603a818a8ce70e842354101820206222a7c463010615c4280c54f0a0119c627684fe8cdf01d40c6466d86aa08741c783728cd7074c334c4890ccf17e40fe466586f603fc08a454781921844244451d8b0a151a01fc03f022a04dc26bc02b09de135c29d826283bf00ac0ef84f50aba1472331c5e70911085e10b824082bf057c0194661820e0dca32fc435094918ce23a86328cbb05c40b080328cb709cc0194659843a0a72299c4d70a6608e232bc0750c5d19562be85418ada150229ac21506cd141e29a823889c7138c283465383da07bc01946518962193e19484a68c9b06e42ce464b879216aa324c1a5075618fa323c3a508d519160f381e90065190e08280328c831104256846a8c7f0b5c239463d86e216b231dc35506cd14162bd85048c7307cc0c5463784b2095c24a463588ea1252319c401094918c622184708c5f087414d462d8be2080a315c3d3091103de07b85aa8c5315942bf4627820205dc0c6462583ca12922a1c5570aca150a311c10503c2063a056c13d015a00ca069c0d30065142627285088c430574019461f8af6154a128c2330462094410c45158af61452071c0e30b5118761d084708c3716ac30cc0f70b39185e02d80068aab15b42aa46158b4616cc26285b089f315d427c43fb857211ba1fcc3fb07f2184e015823909e215dc29a46118bf2080a2bcc5290a9b153c2a6454b867a15e42bd854a8c1f09dc14d455f8bee157a306c2f3018a0cf2305c56d0ad5182605f820281db03b4303c179000d181613b82988c0709e421f460184ee0a5a27bc2fd0915137e01584df09ed17fe18482408bfb03240ff85fb891617e629185f78af615e22fac275069d156e2c2855a8be70e9c23645f18ad613b62b6852489b3000c01584d90aee13c226ec09d0136008c04784ed09b7000c26e84da8bdf15942ab45ed83f614ae272852a8bd707940f581c68bd315ec29f431d847e0c722f3c5790af615a22f2c0db01a200ca17bc25f05ee0d0a2f1c215052117860e9815303f9) (q (ReplayFast.packedGroup 6 0x146a39dc3fd06b20dc232dc6ad0e6e196a39cc3290976128a29ac44b0a691cde20084a3016e129239ac2b908e11cb60b2842485971114165872c8e6703241014731857e1cb2397c4b708d51b9e22286e68e5b12dc1d5846a8e3b111438e407b816a01ea363c329052e0a7421b827d00f602cc25346a7843a1b1a286c2d1099609bc119801d00860114286835105ba1a9a395c27705721c52394c4b508d91c3e178848a8c630ba424540ff81fe160c289811486470e34318415582aa1c3a190c3230642184a2f9c19b0be51c9e22282cf0c8d1c96221819b074611b2314c62909191c8e1e6848c8e430e94239471f86f20d8238ec3ab0e311c6e1de84888acb1594244454b8a96122a38cc2cf08e107d624e814703e91c5e16183ab08e10fb61d283ec8e2b0a6c38a829684af095c10c4715816a1c4e029807a84f70a7414d827b087a02dc35847118586087a20cc15904050516100814508311c3e06582028e1b09dc1484709874a1b22383c3c908291bf616786888deb17a414346ed81920802373c2cb08dd1b960a284148d4311d421f4603895a1292276c35506e513ae276820289b302f40ff414589de149a0a1c143028a12920b7c4450c05057e0b7815e814f026c04e80a7004613ac278406b801e021a034c06b00d21362308c6110919101e20384a48abf157c20a46558bfa0f4c2f7c5ef0afe122201ec3c50079150e0cb85430866062a2fec3d306c1043e1b9836f028a043a2b3c2bf08d51436265826f0dd901de03b827d0c5d103625b86e487f3055c30443c3854a0a1a1d7c41d082a098412f83f8837f0bc40df4225843a0dbc1b98225028a08fc2064381873216b21b1c2f10bf906fe06481570c22122a01ec1570a8d0006000838707020e241bb85af0b5616b41aa844d08a216d401e85a6819f10c41b340a185fa195427b403d843a1a82000c5a10b0e169400f800103ee0ac423185690bee13dc2c680a10562118c2b485f709160bec17682f1091213dc1e983c3007902860df859c8003169415884630ace15cc2b4852b09ca17a42fb848b0912168c17682fb0cfe052c37c8613075e0f04000403d8562118c2b485e90ae613942898363014200f4008811881430ac414482b10a0e14341b186e7001e033c05080848dcf14cc297820e8c4b0ffc23d84a286c70ac43128086800302b4000420b84160d8a35fc59d037e163233fc1550c97031c101400185621c042288453035a0a240eb80008c4b003c15885330a5e083c14441178796121a00fc591003e16ca07cc0f9022d007e00f85a48353055c0fe401f8b0e1bd400f85a1089a06a21efc26b069d06a631281a9070e0f7c22385aa87bf0e1c33b8495038716bc1ef85aa8353189433b85b50b5e192c24a84330352168c0e1867f0b5209bc1a783290e0919fe15884630ad217a435f41a98562118c2b9852b08c207dc0d4867f0b1a07142ce814f0dcd19fe23185730a5602fc33f854f03a2074c033818b0b3d192e15884630b5e15a42f483d707ca0f7c120864b0e1216a4193826f069d192e15884630ad2187c2b984e50a26145c1dc87010b5e16ac1eb83e507ce09042ce82d9029e18b408c812b06c602fc007824f00411896226867705620e24231856f09de15a430f85730a561bf42da8625092a111c2d587070b4607042ce864b06c11c1e158838908c615cc29581570dcf1b9c382c4510b4d18962d483b90e0a168c0e0859d02a2107420a825d07ee0d3c31287068e17074c2cf46fd85620e2423185690bd21bf4384c5a303861afe35f858c8e0f16a42cf83290d711c161dc8157083a10542d4825d07ee0d3c252832703a21b042ce83f107ba0902381c4530b3d1c0600880c7010d1bd637a85868dff03140ff4245848e091414646f7801e0462126c287049a0a2237ac01f0dea0ac437b85b5096212bc2d485af0dfb032437dc38902ae18b237cc0bb03ae07fa000c02b09ea14bc27d820f0002003c03680848297052c0ea81fc8def16d425985a28deb113400f46f38b1a1bc60e2859c803f164400f85b28dd30e6416184708dcb0b4433946d187420b0c318401f803e16c21ddc3bb06c1185617382868b7f084c1c78366803f007c2d24021825604a4010812109d314cc27440f981f2019c0c84543832e11b21f6c2d108d50896372829a803f16fc2c384410c2a007c2d0859f0b5e089436885a2844b16bc1f683a50b4e0a9422085af08d6150c2d582250b3a053c16885a90192080c29185290a2a187c2a684570b6a19dc24a83b907ae0f94094824102420b6437484010b5a1bbe1bd83608dd3128c252831f0cc20cf41a0803505de0994299853a844b11041f382248d9b0b442d4454387be08921f6c3a508821b2200fc6150b7e161c220801f0b3e168c36681970b3a11bc23681c30b1a0b441bb85a90742192c2d586bf0a860d8200fc5a10b0e055c2cf86e90b4e1bbc29384ef003e16a416883ec8aa70fac1ec824087db1104235835306ee097420e83b9044b125422b8676803f1bbc29384ef0a46187c28a86e90b4e110437884570b6a19dc24a82250742007c23642258a4617a42d586bf0b1a07142a9859c803f0ee40ab81f707da0fac1ec8241003e05ce22d85ac803f16741aa801f05be03b421f401f86aa103c25184a707ee051c0c18661083205cc1b9825d044a007c02746f18882) (ReplayFast.packedGroup 6 0x1962d285b108b2115402b84970b0e16bc2cf86e30b5a067416382d504f5015e2268057081e125c0fb85b10882115422c86e30b5a167c032858b0d3901962d884590b3e11542d684970dc601940c3840f0b2e16440df85a90dda0e04291852505861aa410e861f0a220c8c2d541bf8b6211542d684970dc61d4402b40658c0601942f78056814b029402883d080cb061c140807f012e019202bc49708aa115c22c844d0b62167c2d686e300ae16440cd856d0e2d015e24b86e308aa16b422c859f089a16c42d9818702ae015c2d081d9037e07f43ba85a90a46167415f85f70a0616ac07a8077000d015e20784590b3e125c37184550b5a11342d8828b00ae16aa145c4d70b65061e24b845508b211342c381870b62167c2d686e3088206743744187889a16c42c3844d08b2115424b85b30b3e16b43718187033a01d40ab818f01da19d40e880590b1a199c27b41878b62167c2c885ad030e1b8a104c209051503de2ce838301ed136e2d384db0b59032e06586808d531b743684391878a1aa215dc19d0575014e15b805283eb0e440fa40df8326037a02bc2c300ad1b760cb86dc8003044c00040cf8742033a3adc4bb0eb50f8e1c583e28b130ce42c4475f89621d7a124c41508360924131477780f200ca061c1590186080a041c0bf01051936326858c8eeb054c33385368ee711042c547718b5a1dbe16886888d1f066c347476d878216ca2c5c2d10b1513c605d84f0834b06942c3476b88aa1da61c0846a86db067423742d58b0e0b540ce836c89af0f14244857d0aaa0d82122c081048a004426b47678bf213da3b2c30f09291a8e12e86a28e0f054c383476385da122a02ac055036513c606384f08d370b0c34d40cd819a109a340c15904c21a0410041f586aa03b40fa469d83361a722c5c3ab0bf50bbe177825f06851626159858b0b111c9e26087268e2f1c5c2d3472d8af21cb23b0c3c50b5515d62d685750b5d1b4e36983728e87066438e473d833201d4076818a8e5b0a8c30646db80be1632363c3c903750d6e1ad85ac837706ec2ce40cd84ba0d0a01cc039019919660a782028c7316bc1c185aa8c0707642d045f18be2118a24cc0c9055e0bc41b184990a95179e1ad86c68a870bc42ae846289b701d432c410b8cae19b408586da82bb01cc31c411b88f6179a06fc10702ba046a069c0df01a5126e0cb81e50a861d0c39e4425872e1cb21f7c47d065e128a1edc3550716146a038c391058a19b4353810300e2001a0d6c3ef07b60902091c49b052d023e23a8602811b06bc0d6808f0122023426d8122809b108c02684248d8f042c1b946438cc2190a2ddc0170065157e2af8488883f16ec22a84590b71061e1638107030e10cc20f44cb84ee195a02cc059000d0aee15d873486db132c1c9847284f701d410e827a85770aec1b680ed083d175e15e86c68b9311d425884a28b8f172422784510b8d17262e4845b0bad1b1e10e86c68ebf111c18783eb0c691d7620087388eb709bc3ad46ab857a1aaa3adc401072a108a3acc56908c5197e15f865e8eaf198425384a50662100c019475582a61cca32fc329052d0dd632f840103060dd203dc07b052d033e10a80cf0e311d4e13b875287c70d541f185348adb0e7410e856c8737066c38e4187873617ea029c053030d089613b82b904491d4e15b851e830f0874307818706e51b561e48361870a0d8234cc21d0a190c8e1c286d50d31015e10e83230cda060c02b47518882130c36546fd8cda061c32c45dd8dfa1772112c0530449091e19e82470681014e1ad843b056e014c31745fb833611c220cc0cb083117562fd8732817302e40fd418d80de06322e9c1d30dfd17462fc848887330e6428d459b8b5616441c385b0815302a4041441f833a19ba1b8c3990a5a107c1b84599846a08bc1cc821e8b2f16bc0ab8590828b055c0a2437b8b2e0dec2e8837f0ba50dee1bd83850ba9165e2cb859b06f2166236ec3a108861b24161866d0dba061c353474f8b6a1cbc2d44719859e147a354c3890aaa0d8227dc42904aa109213ec27d0d510f4627a84fb00d90bd61e882f50919142e1d28718819b142c066474d83a2074c253847f0b411bf61d2869708d5033e21d80ce860b11241828494863b00bc18e456582b21592348c2a30d21195e16286568a1b0e9428643ed89960fb2350c4410d4116fe1aa85be86b30e541ac452d888a1bf2118c47b0a59011e1d38472803b0e8410a822d0462011c00e4749879a1d2218ec40b04e20d441a480db063906de08381b689db041c0c481010c0d03c60788006836f0e44276401f836e007a029c053000d07060e0859c8e33111438c474b86b6040c1b847498bee123239ac4450e691d1e02e80068e8b11fc0f584a48e8702d43754741876610fa080c1770201186e1e683c50c351cfe16884b708e50ed61da81b28e7b11b421684a68bdf06f42c64537879a12220fac10706e206240c680b303e9086612c821887830f142f783c089e71104256846c87830f1438f438d888a1692091c537024613ca1b7c32708fa129a0c7c177021606320bac0c505f2152a02bc17506aa0e3422183730db20dbc0858481076a10fc0d98057000d05ae1e0848882bb067c0b5815d03c200cc039818e857701d415d860e8007000c297820c8c6712bc31943fd888e0d9a1acc3fd06b2))) (q (ReplayFast.packedGroup 6 0x16bc31980a481df0f9418c8634818f066c1d584f2801b027c0b480a90b3e07440748677095a00a434b82a505260dbc1f685af001a1634063808309fa116c2f4861f0b5a0f0c08d803b05ca09042c884950ebe0fc42d586d50b39031e0b480290d2e12b43b7809f02d20744054859f00521a5c0748677095a0a4c03387730502029607684a7014a0642006c5af01d219dc256836f011e0c4c24a81c50de20ee42a983b102a616ac1f9863704aa00ec2c8824505a21a242cc85ad001a19f438f40a988be027a052c14302220014077843f05be09fa04fc02903a203a404f82af0b6619dc0ed409f8b4e03a40b486770152074c0ea81d10ca216a42cf80c9039e027c2d886fb018e16442b9852b0eaa03dc05286f2813f074407481690cee194405485a9039e03240e9859f03aa00a434b84ad011e129c1fb831f03b21634179860d0aa214ac27285090832027a0ecc40f03b2165c39985270d761b2c27785ab06f61c1c37841d983361c5a0e7c1d10b5e18cc2d6806502b3113c2d840a581921a1c231854f02b215cc0528509039d027e04f808282d300a42d940a980520744054816905620abc0ec81db8b4e19442d441d98b96173c0e585de82d305a401480a903a216cc2d385a10ca216a40ec85b103b6167c06385730a561d540dd41db805202a42d381690b4204c40ecc1d1005216cc32885a9095a129c18f81bd037616343aa85790c1905a60b485ae839f0bcc04d41698052169c0b481d1005216cc2d881b78c6606ae22785ac82d31a5c25a8708826b167c098c4530b6102a623a847f0b7900a607480290b69029e22885b0814309b40b481d8805300a42d482f1055e1a9201fc0a3015100ee0cd83ab0e7d00a60ed81d1007e0ac4014847f0b4207540eb80a1007616bc0e7808588a2031a01dc47d08f609041088704805300fc22880850b5e00fc158833903b607442d3864f065212ac1fb803b018e15cc2b4852b0bee080c3b1871b022e141c27882b1018e15a42fb8763022e1c6c283853d0ade13bc01480a7026a1642053c0c702620df41c180a70b5904c62b784ef0c361052063c463089e0e241c185ad0b22029e2d580f9036d00ee2d782b103f204cc0a981590b2e00ec05381d70c9a1682053c2b102fa03a40fb81cf03be118c22781ab070616b42d581f5057a1bf2042c03f03a212ec3278704807f0ce40ed81d10b6212dc1b7803f087210b423f847b0b4209040ea81d70486029c06385a7054a162c2c88245010a0ef409840c7881e12dc19485670e6212a41bb859707ee157c2068760814f10b4191403f846e07e405f82210b5e07442d884b7094a0fdc0e585a7007e07542d0864d014e14da01fc0c70176076c0be80e903be00fc3b1871b022e184a01fc1f9096e0ce40ed81d10afe13bc1128591048a10541e5803e848b0e14122422583361c942d583c5044a157c219837708d908de11081d10b62072c0ed85af046e080c29185f70a06091620685aa846f169c2cb819b0202181c112c68502e508860e885b10396169c25b84a5080205ca0edc59f08a61c2c11282210b3e076c2d085a901920abc178848b0b0614ac3aa803b0c99089611085a108fe07442d785a9055e16c42d484b501920bc435b854a844316842cf81d1044212dc2d8422188fe193c35c40a1856202842c6421189760ca4135831109520d3c20185e4807f07540fc82a503ae04c42c18513077a00fc34541cf8ae615a429585f70ec61c6c08b86130aca192a042c1570912160c29582030afa1504152868b048a0212098c1310576184a09ac3890491029e09a83cd0b06145c094403b80761d9c101403b85fa13dc2c1857d09ca14242a08087013a0a3401d8009049e029a0e5c4b70c9d0726192823704c904c638086710cfd045e17d811681f316b410e85a681d31134029409f814a026a029c0530b610076167801c80cb1104260870880af0844120405380ca01fc02984410dc20b0c04f83ab0bf603e402b85a4813f1b8416180530882019403f81f701f2169404f81a70e560fec39a849104421c3204fc0530dc2027c16180f90b4a1c9c24b84550b5a0e04112405380a603a4370806507560b3c22285fb00fe015e24b872b043a107a029c05301d2111402b85af0e121b82029c497013e07dc269806501d2111403f84570b4e014c0d3869a80a7115c2d383a50a16014c36f40e9813e01942d285a9093216ca02bc497013e07dc20784d300ae0e84221827b059e11aa02bc0e90756125c04f81f7081e134c02b838d0d921b82074c497013e07dc20784d300ca03a42968130830f07dc0e541318b6616ac1e085ac81d3015c2e285c30b8200f42c940cf8bee140a04fc2c7013e130c22282d10ed5027e16382d5074211140fb80e9061a027c0678131039103a60fb81cf0dbe0854098863a813f11141688187061a1c64067809f00ba10ec21e800701d603a40d983710dbd0b5622282d506470fb42d742d58b66111416a858b05db11642cf42d58b56140c2be8555078a0d842c842c788b2019403f84970b4a167c02b85af08aa1b8c2d6868f0d3103e602b84550ae90216272851301f2021215dc2ed0d490a2e1f08366830f120424185ff030d09ee02b85a483b30fa421541bf829e13aa032c0650b61061e21b84810906085c148406580ca161c24b845508b21b8c2d682bb0b3d) (q (ReplayFast.packedGroup 6 0x1694006c0e90b6a003422880210b4d0036009804902d2009c0108013001a169c2d885af088616ac1e2845f0b3e00ec2c885d10351009e0b48013085a10bc0fb807f097616c401384010e6e0e4c168847304de1ab4077815f034d009e010821f0b6201fc013859f00761432013c6b90043009c028800d0026008415885af0b66111c2d5838308c615cc29581ff03fa02fc0a986f280a3008400980498d2e16c2013c049004e0ac42308021002610b400685a90b66032422984af03fe167c122844f0a4a1d5c1f2826d0b5a182c200846306ee108a024c027002610b43ae81aa804f103c01080130b62110425a82c30bb900860108461026a02ec0108461026a05a41948013004e0142010c169009212140098431085a0a0419485b1039612dc15f869f0166128c0a3803300420c72024c04902d1019621882990e220a7a024c013085a0a0425d83290e72193c2018051016616c40198443057e09d41a883a50092010c11a82190ac50146218806a804f0194009842d09761ce420183290eba1ddc227858f0bca073c08d402188621aaa009c0210026014401340138b52004c25b876f00d20a942d3801300d20a8425b806701d211bc0cd83ed081a1cbc1bb8021017e003411083290436088c1a482e5022e16cc33b86510b9207ac33083f70b4200d42d685970b2216ac0fd85210a4602b42ad85e90c3e0dac104820b01f60232034c013096e1dbc00984b7004202fc006808300d201b4042837b013216bc2c8815703f6148c2f4861f078616ac17285770c69026608b85b2810b103400940838b4e004c033806900da12dc168872f004202fc00682210652088c1a482e5050e15142cb85ec80db019c2c5801280d30fb4009406780fe07dc0548013804202fc00680130b620ac403281ff089e1144292805109fe182c041846300ce0ddc2d484b10bb2172c15e86a68027008405f800d002607fc2d480518dae148a013c0bf001a07fa009c021017e0034065817d00d216c4158811103fe148c29284510a0a17a427f860b05120934041808708c6002c1c1820f0a5e14c427c84e70026009c01b806d00a20262034c5af01d2077c33b808500d21004251832704820f5c3ad406983be03a433b85c7010a0ca431280690481019605f800d00c9032e06585b70b61032e03f85b108a60712063c3d7046102161f2876480d70af414c4069860207e2032c76703fd00860ef800d004212b425884af02e616c42d485af019207fc22985250b3e182c03440218b1a03a40ef8677001a07d42d480c9055e090c03281ff0a42148c29285290c3e182c2a682ef00d200841728319060e032c19e8241063e0eb425184a707ee10140f586f10b5a16840a980850b4e031c1908591023a03f409d402183ea16a4157824300ca003406481ff0a4a182c03485290a9a0bbc27f85230c3e163407481df0cee18d40de86f10b4202142d380c70b2201ac01086d50b5500860a983b9019207fc29185150aa60e8416c84f308b616b41aa80ef07ee0514130802081df12940c18664810b021435d85aa810b0294364859103b60e02034c0850b61019612181f50b520abc064858d01d2077c33b800d0b5e03bc12286f3037a1684032830704820ffc31284a503e608da032c5af0be61644006814f03f6149427f806b0a46187c28a85210a3a03a433b86350772070c37781290b5a019408f811d0c66100411285a70cc2128c10d8035063e01a414a42458b6207fc292860b08a2118c22785a706ee16b420083db07de166c12081070e75090e2cf84530b62167c0fb807f08be169c16180a50d7908de032833283eb16340ef800d0de208dc0fa85af02a6090c2d882b103fa1494305808484871bc40fa85af02a600340fe86f103ea16bc0a983130c6a0ee429185270c3e13bc2c58591048a090c2a985ab03b61dc2121c313064e0dbc2e481f107ee1794361841683eb0c4c31a80ef07ae090419381f50b9108de2cf813103ee01fc05441f5880610842f2834e83bf16cc0b4811783be07d411b85af0672090c29185250a4e187c2fb84ff09de1d8c08b871b0a0e14f42c585910b2e091420685ab078a12341af841d05061c041314243801a07f42c585968237046c3128240846f0fb40fa422587260dd43944221896e1a3415f83290cbe0a7421b8185039507d60fa80bb8b6216bc1588085001a02ea0fac1f5097600343ad826f07721ab40a48668842317dc24441f989761ad20fac1ab0b6102ee2b985690a5617dc05d41df826a07dc03f8169015312dc168872f015211ba0b4c1690b51076e1bf867883b30f841cf8422839f0c0c2fa411182ae0e242f881fc817707fc0fe80bb0221071622785d70b7105ce15882af0b9905a6006836282370c441ef4111822e1d8c2b2400d801a03de07485b481530eac0d340a587561b2204fc379075d00a62b08706801b027c053809f02d202a42cf80e90cee074425684a7063e00342d480c70052163405285970e5a1cca014c09f02d202a42cf800d018e16442d480c903a200a407b81570406149427f867a81ef16bc052c63302e500a604b809f02d20a04054859f001a031c2c885a9019207440748677095a129c18f80290d2e0a9405281570406148c29285290a2a13fc2a6806b048e0cf41a082e505ce09840de84950b421bc41dc8020814b019c0e884ad0526) (ReplayFast.packedGroup 6 0x9fc12481b483bb09fc24f828a837f088c13341b182d20af20d7c1af0ca5002e106800b010d06361ff83b703621292097c1ef0319041e2dd808a8033041c0978018833f086411d4199897a07741648288831b111c0cf40478342011a007c1a1001d05de246857d0aaa1c7a057c0af05c500660c981e303c2188400c411d848e09ec1444101823a15a2079c3c905a5029e0538743002b0634037800701e6063403780070332029c07485b502ee190c00a81bf02020a4c16b86490756094424e80f103b5029e05381be838f1d1c2c6418d831a041c22d81be831b06640e3818d000d071e0cc8626837f169c16285a7033203b43378107089e169c0cc80750c4e001c13e81c7037e014c2d88649093e16d20e3c73d0b4d06fe00d85a280b301642c640cb86f20f14065835e81bf116c2d340bb866e0a2a00dc0df089e006c2d840b3898a02ca00dc0df0332006c05d83ab0e3a07dc16b80f104a1038607080d5006506d61328032835f0384132828c821f099413f410386b6040c087412982d2098c13f4121836a163208fc26301b209b413f411d8c3e0d7a056c44904261252049c127038d021606d803280db04f40424011850e094c146400f87561b342394003870a054c1e480c90e6606fc29085230a4e004400780ad0a2a187c277812900da0d94383811f02420474001820d07ee14bc04785330056074404981ae85a713842b442d183ae1362166c15703520f141c286e48597056c21342c981ae039401942c7878a0e442be848684770ea411d429d84f6072e1128240828b09b403a814502760a7408681ca857b09e413a851e80130024125802283df11e423b8241057a123c21a81ee858303a42d142bf81d219da15ec5b1089a19da126c24304fd072e162824d006616ec132823280e304ec038812b01fa072a15dc38108e10ae616e82df05210ad6121823705050abe1358644854b04ac07e853480970a1c025828284cf0914312423b84c610aa071c26d01c609fa01dc23b0075076613381d883bb12f40ee4099899a026214fc33906350a6619c8334852b0ce4199428d86a216a2145c34b0b510a261a785a8850f0d342d44283869216a213fc3530b51038607085a881cb03942d440d181a216a206ac0d50b51035e06b85a884f70c042d4427585fe16a2138c2b50b5109be16085a884db0b4c2d4426b84ea16a2132c2710b51098e13785a8849f0d1c2d4424d865616a2124c32d0b51091e19385a8848b0ca42d4424384d616a211bc3090b5108c618885a8844b0c3c2d44223897616a2110c30d0b51036606c85a881b7036c2d4421f862616a210ec3450b51086626885a8842f0b342d44213861616a2107c4c70b51082e25885a88413133c2d441fb897e16a206ec0dd0b5107e625b85a882d30b242d44117888e05a2087c13b022d01ee1c082c30d9210bc218813b021e001403d418d82f2063206fc12f0036037a0fbc44305ae18720fac1150949067e07e843e8027044c009416987d605a205dc19f017507be10983a107f9077e13b843e82a3054420a407b80f60a6a0eec40303ce12a209fc369027d01961b48064818f031c2d641db8e9616b20e7c6850b59072e36985ac8393132c2d6418f831e16b2038c0710b59042e08585ac838b13b42d641c3884a16b20dcc63b0b5906ae2f385ac81bf037c2d6419b873216b20c3c3e30b59060e32b85ac82fb196c2d6417b8a3616b20bac6d90b5905ce1ac85ac821f043c2d6407780ee16b20b4c5bf0b59057e26a85ac828b19b42d641418c5e16b2086c10d0b59040e08185ac827708742d64137881216b209ac4050b59041e08385ac82670e5c2d6412f873a16b2095c38f0b5904961ca85ac82370da4205411786e616b208ac4010b5904461b4835c81fb0d542d640f186d2087a077c38b0b59014602885988197155c28140398a5600e410140bb803601d404585db01a502ce220846e81170b1404540ab82ae1cca04cc1a3013102a60908128814b12bc31a4041879a1612013c041004e1bfa051c387013e1d6201cc5130a5607f408a8119014604dc01c409f8c3e17f204cc3a50c7d023623d87410949021623d84068107054c231856b083901b61ea812b049e0d92035c4a502820eda034c27308510186002806080cf0314101405d8362050409240558aaa1b52028c2b90e19010617c855d0566009c399813305f21134064846308a214e40ba8581015615341a18041082213d401585490a760722013c5230bee14e2010c1530b5d004e2c885b1004e16442d880130736004c010805500ba16c403f859f0d7207bc15c827700a2127c389829880ab004c010805500bb061c02e80f080ab008403f81b900c211fc097817b00a9014622280a48077085c145402780260b3c1d586408043164401085b10736004a010c59f004216c425685910d72110405240218b3e167401085b10b66032401381ff002600ec29185f70c5616aa01dc6b9088a03240ff85230bee0ae43a982e5091a0f342c880670b5d009e009859100a21ae42c8844503ba01fc15c827700ce009c2d7803b0af6149c0a982e909de1c5410e85ad013e16aa033c4b5074e11aa028c3a30d72111415c846b096a1d4c172803b804e16bc3a48522804f1d542d74021801a07dc03f85b1004e164c2ca81a70041009e2d482cb0025008625b86e68027)))) (q (q (ReplayFast.packedGroup 6 0xbe436d401788c2011c2d180530b6a000c1c086410b66005415d874f002601242cb85af0b2206742c3800d0b4a005c0dc83b90a8d005e2d9803d0b55000e23080470b46014c2da800303f212b42d980b3002a005c2d583a108e206742c38049001a1694009801d01e21d4c17285970ba9005e23080470b46014c2da8003095a16cc00a8049078216ba001c0b308c2011c2d180530b6a005402485af00261644339836d0b56161c00685a5000616cc00b843708f611f402b8241007a078200bc04708c2168c02985b5002a01242d780130b2e19cc2d580030b66005c1e2859106fe12941fb855e802f168c0e8801703f9000e02385a308c2014c00a80b306da161c00685a508de16d433b80310006128c25383b302fe1a8413b80de800700c41d680470b461184029801501660db42c3800d0ce616ac2da80130b2201242d7837f063e010c0e881f10cc207ac01a85a1004618d41ee859d0bd6000c042810e80470c7c23080470b46014c00685a50b6a005400980490b2e16bc2c882e504260c5c06480030b1a07f429185250a521414288854d0dee0cfc12f809b013a02442748022808700c423080470b46014c33b801501660db42c3800d0b4a19cc2d5846f0b6a004c2c880490b5e0dfc2cb808f07ee0ec431a80ad05ca0c5c06480ab0b1a148429185250a4e14a42ad85050a2213bc2a686f7082a1c1c20d833d078e1b1c13082a90b42169c13b808d03020a6c10d836b01f61372018c461008e168c0298677002a02cc1b68587001a16942da80490026010c08d80310286051c253805100ae090418a86350e1a095414a8599011209fa028c32f01da1bac0c8404388c2011c2d180530cee0054059836d0b0e00342d286730b5611ac23785b5009216bc0098591011e1d1431184a30cc207cc0c285a100860144120824702de000c08886f100c1014631b831504d20142021c22b0452010c11382b90c1e090414a831503b9012625a8646805b0be4026401388c20eac00981a508e1005e0678522802b00542348461008e168c0298433085a012422185ab071a00342c38381074a11941d58597005a005c2d783c506ee16d4065845d0a06157c34582070b3e160c1fb825d0a5612942cc81d10172022a016c0530b6a00b4019845d02ba167a016c0530b6a050c05986610311005602385a3071a00342c3843308c2014c2da802d08ce01642cf8015002e19840c4818b00de01cc00381090b75005623080470b46014c2da802d03f20e34006858700b2167c03285a70546110c2d584b50b5e111400a8591070a165c02483c505e21234314857d04ba1504359823480cb119c2188433030601d433a849f00c901662308049088616ac02385a300a616d401684b50b5e0f141c681f905e200342c38431085e01e42c8848d00f615f42c085410a9a028402c80b10b4e03e4091819a81630a8c1428343040e1a8a050c1030d22169a02cc0c500b101ee1e2817680f3118402484430b56011c2d180530b6a00b425a85af078a0e340fc82f1085e0e140ab848d01fe055c1c283c505e212342bf84ef082a0fdc0bd86b8809b0314308402d808e168c1c6800d0b0e110c2d58461009210b402985b508e619240ce859f005a050c02685af0b2e0f14335813d0b41013622e815e805b011c2d18461009201e41c6800d0b0e11cc0ce859f0c92164421680530b6a00b42d081d308ba1c3c2c1852b035207f42d7814902f900b602385a3071a00342c38473033a167c216846100a616d401684a3009a117408a404d88c2011c2d180530b6a10b401684a307ee0e34006858708e606742cf874d009219242c884430b560b342d7402d808e168c230804900f20e34178800d0b0e11cc0ce86490b22110c2d58441085a10cc02985b500f604b400b80a103a2128401685af078a12342fc81a8805b00b4139804d046a10a412c815b07e902862cf84a507ee02c40d982e1027609041e283d30b5e02842ce40b187ee167c09d83b9078a0f4c2d7859d04e602c209dc591091a15fc277845d03ea16bc2cb8385082904b62cf803306621ae2058c12d085501ee216843308c2011c2d180530b6a01ec3298033094a02c41da407b847e01e422185ab08c2012402385a300a616d4016829500f60ee41e285af07fe013203dc0470b460e340068587002e11cc0ce859f027616bc139807a8277011c2d1838d001a161c00b8473033a167c3248591088616ac2308049070a055c03d825d0d1501ee119845d027501e602385a3071a00342c38473033a167c32484430b5611840248445085a014c2da807b0b5e165c1e2866b0b4204f40708141048a09242dd803304ca01e413f4141835e129a09ec1ed094a117409b407b885a118402385a300a616d4131807b080610a404cc13d094901ee13180470b460e340068587088a110c23080530b6a0384146827f048a09242dd807984ae1662023c079099a078c0cb859f008e026422f85a708ba01ea03cc0790b3e11740a081a1034601e42cf81750b6a12e403d86b882eb01e4176414180f2167c0a084b90d890506239838100f202ce22e859e80f301e41c085af00f2065c05983a10eda16aa03cc19708e211cc2178431097208242da845508ae169c07c8141052e05d403c823f0531078e2668720810b034404241e1846e0a420dcc215025606e20dac2c9050e) (q (ReplayFast.packedGroup 6 0x4fc0e7413581c204d206ac6db0055025614380d5012904f623c83048277019c08441378512044c2134135817610a427d826b023504c61568542825b18642c84097820603c2004c23f047a025c004844f016903a606380f08013002415385a7089e05ca004c23f047a025c1eb85a3018a000c07480bd0011046e06c81030235049e02385e28247008c00185730a56182208fc03501da167a08ec0bb01e1046e05d80b301e1045606380e10409008637f81fd000a0082043c087022700c4089810d0091044e028825b0222040c08741118b4e1144024410f808e03d2086c44f0175036606e80d90065042e00285b28213031c2f14103814a028412040b58062132433b80bb01e2037432e80d900d200ca057c0b5015d01a609280688203064c0e240ff87061c1a04cc047013102e605c80f0809f0fdc0784025804a013a07dc0c10065025e04b829e81cf025c0734095812e0252068c0d10b19036e06d858c81f3087c2c640f784621632012c0250b1903d625185b481e312942da40eb895216d2071c2490b6903860fd85b481bf04d42da40dd83d216d206cc1e70b69033e0f885b4819b07cc2da40cb826e16d2063c1e50b69030620185b4817b0ffc2da40bb822a16d205cc1eb0b6902ce25e85b4816312bc2da40a9896616d2052c47d0b69028623d85b4813b11fc2da4099856e1812004c009000900f601e827e81270e240a8408b870e164201bc385006d02260958144810f05b40cf4067848e16d2031c20b0b69018604b80608077112c11e803a805701742d282ad001a000c2c385b30ae614ac03185a10056019c053859f0ba61bca033c5910056169402e85b301ee019c2d7859707121a1c3794067855a019c00185730a56074437f86f280cf12bc15680030ae2153415f84a7063e1834379402b80c616842d282ad000615bc27785690bd215cc28b852b001a161c03385e102a6167c0538591071200ac1e7825f083900ae156861502a607f40ea841905a2184c1df802a80cf169407b805d00ce16ba035c0a70e05019e2d982ad000615cc295800d0b0e1c0c05385910d8207440db40638b4a0ab400185710a9a15cc295805d0b660afc031858d0c1a0c7c07485b500d6019c37f815303a216bc25784a680d701740dd85b280c701740de85b280bb1694156853f000500ae10180bd02aa052c0548612801700ac297800b0201014611185b4808f09142da40458872062201ec20b017500be0ca8075031e185a016c10d0c79007e02b86950b650016024802d000a007c1f28089005e00f41078199055e0112017c493003f001414e820f007a014401e801f04c600bc0cc82490cba067c2c8402f84c6083c01e805d0592047400281ca803f098c107803d00ba0b240898475011612140178047043a007a023c03d000a0a740cc402f841e00f4131805d005e011a02ec1610d5d011e01982c9008d00be01e820f000a00bc14e81b4807b11d4107805d00c6022c01e82250486093403580e100db161c2d2800d0b4501ae2018099084d018e1f2803d80ba001401e824080bb010c2d1404588ea129a002c475041e0ffc251847507ae0ffc0df820f049201ac213806d00660114002821d00ba031c1db80f106ae021a02ec249041e0ffc1eb806b08ea021425280eb00b9001610783ff07ae01ac213824908ea1974042808b014a10bc1db84a5031a01740498005023e018a035c24907ae11d4107824f04d60294019842f00d5021e043822e813700d42cf409181b21632047c2210b19023606e858c8117082c056405980b208ea044c2470481021e1478256810b0b2c2ce407b830e167203cc1c30b390176093805c80ef06b42ce407382b61672012c0250b3901c61ee859c80df058c2ce406587e21672030c1270399017e1f3859c80b305942ce40578046161a01ec27b048e00f200cc193003100de1e48584801315cc2b8852b0a9a080c0a4800880530154014400985ca1244066400781821404271854d010e027404d833d068600dc004824b05b613a2001c0030b62118c00185b1089e114c38280070b3e169400685870216029c2cd400780ae0ddc00185b1089e114422987050b3e03e415b81ab00ee001a02bc00308c616c2029c0a70b3d014613180e2809b03d42ce4049800616c200cc0ed0032073a023c2490519010e1368169002d00f61318223050500d600181308063000c22685b08047000c2d88023005b11342da4023800616c415885a50556169c15982a1048a180407c801d82b2000e00e85b500060b0c370401d803a161c16b8002803b000c16185a7005a0e0400e8023097201fc24d402d8586037a011c5a3001a16941678002803b117c2cf40178b4a005600685868027059c2ce4003808e168c23080530b6a005400980030576005c0d3859f003a1ae40388768803b118402385a300a6005400183810e9e16d432085b3003a169417880170b3e004c02485970b5e16442d58385078a1a2c011825d040e08b422f80f8803b011c2d1846100a616d400a801300060aec00b81a7070219042d9874f0092165c2d7801d0b560f1401686da80470f141c2848d0afa15541af401d808e168c23080530b6a005400980030576005c0d383810c8216cc3a780490b2e06e41dc801d004601342c640238006005c00a8461008e168c02985b500260aec02f81a6803b) (ReplayFast.packedGroup 6 0x16cc006801f0b46015c08f80030ad217dc00382c1001214dc2d74009800a012407e844b01de00ec08181df0e09001e00485a300ae000c00585af0ae614ac2c380ab000d00362d9809b001a01240178704801b00642c8804900ae00342d7838908c615a42fb85370032015c024800d0b5e16441c484630ad217dc007800880270384052813a801f14e4002804d038d003600280fd01de00ec01880bb0166031c04b400b80f60012004c005036201dc1524007825a0016024844d001a0124002807f00ae16ac00386390d2616ba003c00700120124227800a800b003400285ab001e01242c383870262113c382870303921692007c0490b0e003c003400d8b6600240e08006801702ec0098068801300242d58049003a001c002800d002a16cc00d85af00161c0a00ac0a90cee02d42d783c900aa158404983f701d21c0a006c049003a001c2c88703018e0402004c0490b56002400a800c80370e1c02a82c70ac2010419d8028802b0e1c32a85b2801b001402480090b6616ac0038591001a18e4007858707a600ca007c59100361c0a006c01d000e02ec0b68068801702cc00a40098d9e001e2d1800b000e002400285ab009200842d7800f00b60032010c02b07061a0c01e8586801f19dc024800b000e16bc058800f00ae000c2b9852b004e0082007c04900d60022005c5a30092001401285ab001e001c0158281006a16bc31c83c902a6161c02b80c90006020c2b9856f04c2097c29584e509de080407f8139007e15cc272800a806b19dc058858700ae032400185730a5607fc013c1d1089e0472012c5a300920354002400d8b66113c0068586800f002400780070b5e017c058801d0049001e2d1800f001200142d58035004e01240298383018a161c02b80030ae615a42b8852b0c3e153417b81bb0c5a030c0ff85a1029a075c26f83bb04720bac00340278de6003e2d985a3001e001400480390b5e0124227800d804e00342d281330176076c0e340398b4600142d5800f078a0124159807c8013164400285ab001e01241c382b30012168c064814f0c59002600780490072001402285a3001a169422486770b5e017c058813d092a00243794045801e001402482b30b560e1c23185730a5602ac2d14009862a0024120403d889e1c140e48702807316442d9800f0b4600e40028027009100e600785a3000a16ac02482b3070e118c2b985690bee14ac051864d0b4219fc318816b05ea1be401e403385660b4c231400f801e026c2c38049003f113c0e48704802303b433a8039019e041a007c0050b4600ac0244005800a003c070867700220014063809a8023049c088400f8b66011c0028011001e04fc0c98045022a01bc00f8060801f1c0c007401f813a038431080e30bc50046019800501b2039402380e1002209ac0438288802300cc00280d901ca031c00780e10b5616bc1c183c50b6e0044137801e8023012c008828d05ca0974246857f09de104c1fb810301e900ce0028033001f0014023800f0b61011e2d985910b56012400280e1008e0144075810d009d014602485ab000a135c07185af0cba113c0928134809f135c2d7404789ae038406e80d901ca00cc22785af04d602ec32e81368067031c02385b68047028406f80f0802b02ec05c8060800b16ac00a85a300ea012402880050b5e013c011815300d6048c2c340238cee018c056807100ca00cc2c38241004602fc03380030ae614ac0ff81d10bc500ce33b8063015a019403881bb0065013e00285af0cee018c379815308a6014c02b80030ae615bc29584ef03fa013c07f40518b6601442d1807300fe16ac02b800300f215a2028c5a300e601fc2d5801501020ee41e285af00a20162040c05700fb198c001407987a60842019c24100ce00cc28c40758b46169400680738b0e168c00a805b814e026a01cc0cd0d6100ce109821700b60252012c0bb00f100562c880150b56168c01c8033004a161c01185b3000600142b985af0a560fe2012c04900e616bc02880250e0901ce024858700461a5201ec14b0c2500ce02480330073168c2d2800d0b0e04441378049006f113c06b8702804b011c04c827704e20ad40128241014a09d405782870096039a012c0a1017a043a00ac5910b56005402485a3006e042c2d18025002a01242c385ab070e16bc01180f3000500de0a78387014600e404f85230a1e19640408118805303cc2314015804a01242d186f3005216cc02885ab002a169404783870b0e008c23185690bee12241dc812904c6034406d80fb010900a637985b30b5600940248587070e16bc0118692804b1644012810b00e6012403a867700c603e42d58387012216bc2d1802900aa0fdc2b0810f01e203d401b80b700ce0974021803c80eb00942d94073804a1bcc2d9402580fe16ac02485a3004a022c2c88039829e00e42ac85fc80671c1403a8702804b1644048807d00a209b4131827f051a044c0718073010a03042dd8025006502e604e80b880fb024402485a30b5e09b403e85aa81af1144382804709b501f61e28157070e0b1c1c882e50ac2107412e828b008e1c12027c1d1009d01a6059812500d213ec08d400f8412003a022c0c701c2064c00d80d7059204142ed8189008a05e4084804700f901d603a8098827f038404680c7032608140b6862101c6178c07584390142))) (q (ReplayFast.packedGroup 3 0x60068001001616cc2d1800300ba010c01b400d8582002e000809b001311340ca800d0012034c00887048003000c03680010b65002600780cb0059000622680010006169417e80078006015c2d2809b000e00642d785910712118c37a85688003026c22680c700320014004801301c2008c04680030b22090407b81210001002600185890032001c2c885af0712118c2b485f70d7e0bc43914007817602cc034800b02e2046a002c5a50007000c00e80070012090413c811f025e001200ec2a50009006e0448004802b045c002400f81fa0012006c12b0009002e0ec800480130f64002400787d60012001c09b0092) (q (ReplayFast.packedGroup 1 0x26c00080030b4600ac00d8704800b026c00480018006005c2d180010136005422680c70152008c002801304810016005844d000a0bcc003400b8d9e) (ReplayFast.packedGroup 0 0x1242278049000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2377398 : (runProg 5 (evenMask 217) (s2377398,get4 s2377398 0) p2377398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h58 h59 h64 h74 h82 h94 h100
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2377398 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1631 u28 28) u64 64),Z2837,(R u1 Z5 1)⟩,⟨Z564,Z2117,(R u121 Z3149 121),Z564⟩,⟨Z945,Z2358,Z3437,Z945⟩,⟨Z1370,Z2656,Z3878,Z1370⟩⟩,⟨⟨(R Z269 u5 5),(R u100 Z1847 100),Z2888,(R Z269 u5 5)⟩,⟨(R u7 Z710 7),Z2223,Z3257,(R u7 Z710 7)⟩,⟨Z1032,Z2383,Z3614,Z1032⟩,⟨Z1438,(R u100 Z2687 100),(R (R Z4018 u26 26) u90 90),Z1438⟩⟩,⟨⟨(R u7 Z344 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2973 121),(R u7 Z344 7)⟩,⟨Z771,Z2256,Z3301,Z771⟩,⟨(R u71 Z1169 71),(R Z2460 u64 64),Z3710,(R u71 Z1169 71)⟩,⟨(R u94 Z1541 94),Z2758,Z4133,(R u94 Z1541 94)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z2031,Z3052,(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z802,(R u101 Z2317 101),Z3331,Z802⟩,⟨Z1217,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3828,Z1217⟩,⟨Z1584,Z2791,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1729,Z2850,(R u1 Z36 1)⟩,⟨(R u74 Z583 74),(R (R (R Z2141 u10 10) u41 41) u58 58),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u74 Z583 74)⟩,⟨Z954,Z2366,Z3458,Z954⟩,⟨(R Z1389 u123 123),Z2665,Z3951,(R Z1389 u123 123)⟩⟩,⟨⟨(R u7 Z305 7),(R u100 Z1860 100),Z2910,(R u7 Z305 7)⟩,⟨(R u7 Z722 7),Z2230,(R Z3262 u123 123),(R u7 Z722 7)⟩,⟨(R (R Z1098 u18 18) u30 30),Z2414,Z3618,(R (R Z1098 u18 18) u30 30)⟩,⟨(R Z1446 u90 90),(R u100 Z2692 100),(R (R Z4027 u26 26) u90 90),(R Z1446 u90 90)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1908 37),(R u121 Z2978 121),(R u71 Z368 71)⟩,⟨Z777,(R u100 Z2260 100),Z3305,Z777⟩,⟨Z1182,Z2482,Z3754,Z1182⟩,⟨(R u94 (R Z1548 u90 90) 94),Z2766,Z4144,(R u94 (R Z1548 u90 90) 94)⟩⟩,⟨⟨Z497,(R u100 Z2050 100),Z3093,Z497⟩,⟨(R u82 (R u65 Z840 65) 82),Z2332,Z3372,(R u82 (R u65 Z840 65) 82)⟩,⟨Z1224,Z2594,Z3859,Z1224⟩,⟨Z1589,Z2795,Z1589,Z1589⟩⟩⟩,⟨⟨⟨Z158,(R u100 Z1749 100),Z2878,Z158⟩,⟨Z609,Z2164,(R u94 Z3200 94),Z609⟩,⟨(R Z966 u67 67),Z2370,Z3510,(R Z966 u67 67)⟩,⟨(R Z1393 u123 123),Z2677,(R (R Z3981 u26 26) u90 90),(R Z1393 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1868 100),(R u121 Z2933 121),(R u71 Z330 71)⟩,⟨(R u71 Z746 71),Z2239,Z3293,(R u71 Z746 71)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2427,Z3641,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R u94 Z1475 94),(R u101 Z2729 101),(R (R Z4031 u26 26) u90 90),(R u94 Z1475 94)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1932 101),(R u59 (R u57 Z3002 57) 59),(R u1 Z398 1)⟩,⟨Z788,(R u100 Z2266 100),Z3310,Z788⟩,⟨Z1195,Z2486,Z3764,Z1195⟩,⟨Z1553,Z2770,Z4153,Z1553⟩⟩,⟨⟨Z523,(R u100 Z2055 100),(R Z3102 u123 123),Z523⟩,⟨(R u82 Z891 82),Z2341,Z3384,(R u82 Z891 82)⟩,⟨Z1228,(R Z2642 u123 123),Z3863,Z1228⟩,⟨Z1597,Z2799,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z1763 u66 66) u97 97),(R Z2883 u64 64),(R u100 Z186 100)⟩,⟨(R (R Z673 u10 10) u30 30),(R Z2219 u123 123),(R u59 Z3230 59),(R (R Z673 u10 10) u30 30)⟩,⟨(R (R Z996 u18 18) u28 28),Z2375,Z3536,(R (R Z996 u18 18) u28 28)⟩,⟨Z1428,(R u100 Z2681 100),Z3994,Z1428⟩⟩,⟨⟨(R u7 Z339 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2941 121),(R u7 Z339 7)⟩,⟨Z758,Z2252,Z3297,Z758⟩,⟨(R u7 Z1149 7),Z2435,Z3670,(R u7 Z1149 7)⟩,⟨(R u94 Z1534 94),Z2753,Z4045,(R u94 Z1534 94)⟩⟩,⟨⟨(R u74 Z467 74),(R u101 Z1937 101),(R u59 (R u57 Z3012 57) 59),(R u74 Z467 74)⟩,⟨Z797,Z2276,Z3319,Z797⟩,⟨Z1202,(R u121 Z2525 121),Z3783,Z1202⟩,⟨Z1557,Z2784,Z4160,Z1557⟩⟩,⟨⟨Z538,(R u121 Z2096 121),(R u121 Z3137 121),Z538⟩,⟨Z917,Z2345,Z3422,Z917⟩,⟨(R u121 Z1277 121),Z2648,Z3874,(R u121 Z1277 121)⟩,⟨Z1614,Z2807,Z1614,Z1614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2841,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R (R Z569 u10 10) u28 28),Z2128,(R u121 Z3150 121),(R (R Z569 u10 10) u28 28)⟩,⟨Z947,Z2359,Z3439,Z947⟩,⟨Z1372,Z2658,Z3879,Z1372⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1850 100),Z2906,(R Z270 u5 5)⟩,⟨(R u7 Z713 7),Z2224,(R Z3258 u123 123),(R u7 Z713 7)⟩,⟨Z1038,Z2389,Z3615,Z1038⟩,⟨Z1439,Z2688,(R (R Z4019 u26 26) u90 90),Z1439⟩⟩,⟨⟨(R u71 Z365 71),Z1905,(R u121 Z2974 121),(R u71 Z365 71)⟩,⟨Z772,(R u100 Z2257 100),Z3302,Z772⟩,⟨(R u71 Z1172 71),(R Z2461 u64 64),Z3712,(R u71 Z1172 71)⟩,⟨(R u94 Z1542 94),Z2762,Z4134,(R u94 Z1542 94)⟩⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R Z2033 u36 36) u39 39),(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,⟨Z803,Z2325,Z3337,Z803⟩,⟨Z1219,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3829,Z1219⟩,⟨Z1585,Z2792,Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1732,(R Z2855 u103 103),(R u1 Z39 1)⟩,⟨Z597,(R (R (R Z2142 u10 10) u41 41) u58 58),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z597⟩,⟨Z958,Z2367,Z3469,Z958⟩,⟨(R Z1390 u123 123),Z2674,Z3953,(R Z1390 u123 123)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u100 Z1863 100),Z2911,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z725 7),Z2233,(R Z3263 u123 123),(R u7 Z725 7)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2415,Z3619,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1447,(R u100 Z2693 100),(R (R Z4028 u26 26) u90 90),Z1447⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1909 37),(R u121 Z2980 121),(R u71 Z369 71)⟩,⟨Z778,Z2261,Z3307,Z778⟩,⟨Z1187,Z2483,Z3759,Z1187⟩,⟨(R u94 (R Z1549 u90 90) 94),Z2767,Z4145,(R u94 (R Z1549 u90 90) 94)⟩⟩,⟨⟨Z500,Z2051,(R Z3099 u123 123),Z500⟩,⟨(R u82 (R u65 Z843 65) 82),Z2333,Z3373,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1225,(R Z2617 u49 49),Z3860,Z1225⟩,⟨Z1592,Z2796,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R u100 Z1750 100),(R Z2880 u64 64),(R (R Z164 u3 3) u36 36)⟩,⟨Z612,Z2170,(R u94 Z3204 94),Z612⟩,⟨Z970,Z2371,Z3515,Z970⟩,⟨Z1425,Z2678,Z3990,Z1425⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u100 Z1869 100),(R u121 Z2934 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z748 71),Z2242,Z3294,(R u71 Z748 71)⟩,⟨(R u7 Z1137 7),(R Z2430 u103 103),Z3661,(R u7 Z1137 7)⟩,⟨Z1499,(R u101 Z2738 101),(R (R Z4032 u26 26) u90 90),Z1499⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u101 Z1933 101),(R u59 (R u57 Z3003 57) 59),(R u74 (R u65 Z415 65) 74)⟩,⟨Z790,(R u100 Z2267 100),Z3314,Z790⟩,⟨Z1197,Z2487,Z3776,Z1197⟩,⟨Z1554,Z2771,Z4154,Z1554⟩⟩,⟨⟨Z525,(R u100 Z2056 100),(R Z3103 u123 123),Z525⟩,⟨(R u82 Z894 82),Z2342,Z3385,(R u82 Z894 82)⟩,⟨Z1230,(R Z2644 u123 123),Z3864,Z1230⟩,⟨Z1598,Z2802,Z1598,Z1598⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z1765,(R Z2884 u64 64),(R u100 Z187 100)⟩,⟨(R (R Z675 u10 10) u30 30),(R Z2220 u123 123),Z3245,(R (R Z675 u10 10) u30 30)⟩,⟨Z1021,Z2379,Z3589,Z1021⟩,⟨Z1429,Z2682,Z3995,Z1429⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1891 101),(R u121 Z2942 121),(R u7 Z340 7)⟩,⟨Z764,Z2253,Z3298,Z764⟩,⟨Z1151,Z2446,Z3689,Z1151⟩,⟨(R u94 Z1535 94),Z2754,Z4049,(R u94 Z1535 94)⟩⟩,⟨⟨(R u74 Z470 74),(R u101 Z1939 101),(R u59 (R u57 Z3013 57) 59),(R u74 Z470 74)⟩,⟨Z799,(R u37 Z2291 37),Z3321,Z799⟩,⟨Z1212,(R u121 Z2529 121),Z3784,Z1212⟩,⟨Z1558,Z2786,Z4161,Z1558⟩⟩,⟨⟨(R Z540 u67 67),(R u121 Z2102 121),(R u121 Z3142 121),(R Z540 u67 67)⟩,⟨Z921,Z2346,Z3427,Z921⟩,⟨(R u121 Z1280 121),Z2651,Z3875,(R u121 Z1280 121)⟩,⟨(R (R Z1627 u28 28) u30 30),Z2813,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1657,Z2843,(R u65 Z31 65)⟩,⟨(R (R Z570 u10 10) u28 28),(R (R Z2138 u41 41) u58 58),Z3158,(R (R Z570 u10 10) u28 28)⟩,⟨Z948,Z2361,Z3452,Z948⟩,⟨Z1373,Z2660,Z3881,Z1373⟩⟩,⟨⟨Z287,(R u100 Z1853 100),Z2907,Z287⟩,⟨(R u7 Z716 7),Z2227,(R Z3259 u123 123),(R u7 Z716 7)⟩,⟨(R Z1070 u69 69),(R Z2408 u39 39),Z3616,(R Z1070 u69 69)⟩,⟨Z1440,(R u100 Z2690 100),(R (R Z4025 u26 26) u90 90),Z1440⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1906 37),(R u121 Z2975 121),(R u71 Z366 71)⟩,⟨Z774,(R u100 Z2258 100),Z3303,Z774⟩,⟨(R u71 Z1174 71),Z2462,Z3715,(R u71 Z1174 71)⟩,⟨(R u94 Z1546 94),Z2764,Z4138,(R u94 Z1546 94)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R Z2034 u36 36) u39 39),Z3089,(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,⟨Z804,Z2329,Z3339,Z804⟩,⟨Z1221,(R (R Z2567 u18 18) u58 58),Z3830,Z1221⟩,⟨Z1586,Z2793,Z1586,Z1586⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1734 u33 33) u36 36),(R Z2856 u103 103),Z141⟩,⟨Z602,(R (R Z2143 u10 10) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z602⟩,⟨Z961,Z2368,Z3470,Z961⟩,⟨(R Z1391 u123 123),Z2675,(R (R Z3962 u26 26) u90 90),(R Z1391 u123 123)⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1865 100),(R u121 Z2931 121),(R u71 Z320 71)⟩,⟨(R u71 Z739 71),Z2235,Z3291,(R u71 Z739 71)⟩,⟨(R u94 Z1104 94),Z2418,Z3620,(R u94 Z1104 94)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2700,(R (R Z4029 u26 26) u90 90),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R u37 Z1910 37),(R u59 (R u57 Z3000 57) 59),(R u71 Z370 71)⟩,⟨Z780,Z2262,Z3308,Z780⟩,⟨Z1191,Z2484,Z3762,Z1191⟩,⟨(R u94 (R Z1551 u90 90) 94),Z2768,Z4150,(R u94 (R Z1551 u90 90) 94)⟩⟩,⟨⟨(R Z519 u3 3),Z2053,(R Z3100 u123 123),(R Z519 u3 3)⟩,⟨(R u82 (R u65 Z845 65) 82),Z2335,Z3375,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1226,Z2630,Z3861,Z1226⟩,⟨Z1594,Z2797,Z1594,Z1594⟩⟩⟩,⟨⟨⟨Z184,(R u100 Z1752 100),(R Z2881 u64 64),Z184⟩,⟨(R Z646 u69 69),(R Z2192 u41 41),Z3205,(R Z646 u69 69)⟩,⟨(R (R Z992 u18 18) u28 28),Z2372,Z3528,(R (R Z992 u18 18) u28 28)⟩,⟨Z1426,(R u100 Z2679 100),Z3992,Z1426⟩⟩,⟨⟨Z334,(R u100 Z1870 100),(R u121 Z2939 121),Z334⟩,⟨(R u71 Z749 71),Z2250,Z3295,(R u71 Z749 71)⟩,⟨(R u7 Z1143 7),(R Z2432 u103 103),Z3663,(R u7 Z1143 7)⟩,⟨(R u94 Z1529 94),(R u101 Z2742 101),(R (R Z4033 u26 26) u90 90),(R u94 Z1529 94)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u101 Z1934 101),(R u59 (R u57 Z3010 57) 59),(R u74 (R u65 Z418 65) 74)⟩,⟨Z791,Z2268,Z3317,Z791⟩,⟨Z1199,(R u121 Z2516 121),Z3778,Z1199⟩,⟨Z1555,Z2772,Z4158,Z1555⟩⟩,⟨⟨Z529,Z2057,(R u121 Z3132 121),Z529⟩,⟨(R u82 Z897 82),Z2343,Z3386,(R u82 Z897 82)⟩,⟨(R u121 Z1274 121),(R Z2645 u123 123),Z3866,(R u121 Z1274 121)⟩,⟨Z1603,Z2804,Z1603,Z1603⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u100 Z1799 100),(R Z2885 u64 64),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z678 u10 10) u30 30),(R Z2221 u123 123),Z3246,(R (R Z678 u10 10) u30 30)⟩,⟨Z1025,Z2380,Z3610,Z1025⟩,⟨Z1430,(R u100 Z2683 100),(R (R Z3999 u26 26) u90 90),Z1430⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1892 101),(R u121 Z2944 121),(R u7 Z342 7)⟩,⟨Z768,(R u100 Z2254 100),Z3299,Z768⟩,⟨(R u71 Z1163 71),(R Z2458 u64 64),Z3690,(R u71 Z1163 71)⟩,⟨(R u94 Z1536 94),Z2755,Z4063,(R u94 Z1536 94)⟩⟩,⟨⟨(R u74 Z473 74),Z2011,(R u59 (R u57 Z3014 57) 59),(R u74 Z473 74)⟩,⟨Z800,(R u101 Z2304 101),Z3322,Z800⟩,⟨Z1213,(R Z2537 u97 97),Z3823,Z1213⟩,⟨Z1559,Z2788,Z4163,Z1559⟩⟩,⟨⟨(R Z541 u67 67),(R u121 Z2106 121),(R u121 Z3143 121),(R Z541 u67 67)⟩,⟨Z924,Z2348,Z3433,Z924⟩,⟨Z1341,Z2652,Z3876,Z1341⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z2833,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1712,Z2847,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R (R Z572 u10 10) u28 28),(R (R (R Z2140 u10 10) u41 41) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z572 u10 10) u28 28)⟩,⟨Z952,Z2365,Z3456,Z952⟩,⟨Z1375,Z2662,(R (R Z3942 u26 26) u90 90),Z1375⟩⟩,⟨⟨(R u7 Z304 7),(R u100 Z1854 100),Z2909,(R u7 Z304 7)⟩,⟨(R u7 Z719 7),Z2229,(R Z3260 u123 123),(R u7 Z719 7)⟩,⟨Z1076,Z2411,Z3617,Z1076⟩,⟨(R Z1441 u90 90),Z2691,(R (R Z4026 u26 26) u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨(R u71 Z367 71),(R u37 Z1907 37),(R u121 Z2977 121),(R u71 Z367 71)⟩,⟨Z775,Z2259,Z3304,Z775⟩,⟨(R u71 Z1175 71),Z2463,Z3716,(R u71 Z1175 71)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z2765,Z4142,(R u94 (R Z1547 u90 90) 94)⟩⟩,⟨⟨Z493,(R u100 Z2049 100),Z3091,Z493⟩,⟨Z805,Z2330,Z3359,Z805⟩,⟨Z1223,Z2588,Z3858,Z1223⟩,⟨Z1588,Z2794,Z1588,Z1588⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1735 u33 33) u36 36),Z2859,Z155⟩,⟨Z605,(R u74 Z2161 74),(R u94 Z3193 94),Z605⟩,⟨(R Z964 u67 67),Z2369,Z3509,(R Z964 u67 67)⟩,⟨(R Z1392 u123 123),(R u100 Z2676 100),Z3975,(R Z1392 u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1866 100),(R u121 Z2932 121),(R u71 Z321 71)⟩,⟨(R u71 Z742 71),Z2236,Z3292,(R u71 Z742 71)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2420,Z3632,(R u94 (R u82 Z1107 82) 94)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R u37 Z2710 37),(R (R Z4030 u26 26) u90 90),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z386,(R u37 Z1912 37),(R u59 (R u57 Z3001 57) 59),Z386⟩,⟨Z782,(R u100 Z2263 100),Z3309,Z782⟩,⟨Z1193,Z2485,Z3763,Z1193⟩,⟨(R u94 (R Z1552 u90 90) 94),Z2769,Z4151,(R u94 (R Z1552 u90 90) 94)⟩⟩,⟨⟨Z522,(R u100 Z2054 100),(R Z3101 u123 123),Z522⟩,⟨(R u65 Z853 65),Z2340,Z3382,(R u65 Z853 65)⟩,⟨Z1227,(R Z2641 u123 123),Z3862,Z1227⟩,⟨Z1595,Z2798,Z1595,Z1595⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z1755,Z2882,(R u100 Z185 100)⟩,⟨Z652,(R Z2217 u123 123),Z3211,Z652⟩,⟨(R Z995 u28 28),Z2374,Z3534,(R Z995 u28 28)⟩,⟨Z1427,Z2680,Z3993,Z1427⟩⟩,⟨⟨(R u7 Z335 7),(R u37 Z1875 37),(R u121 Z2940 121),(R u7 Z335 7)⟩,⟨(R u71 Z751 71),(R u100 Z2251 100),Z3296,(R u71 Z751 71)⟩,⟨(R u7 Z1146 7),(R Z2434 u103 103),Z3665,(R u7 Z1146 7)⟩,⟨(R u94 Z1530 94),Z2748,Z4042,(R u94 Z1530 94)⟩⟩,⟨⟨(R u65 Z431 65),(R u101 Z1936 101),(R u59 (R u57 Z3011 57) 59),(R u65 Z431 65)⟩,⟨Z794,(R u100 Z2269 100),Z3318,Z794⟩,⟨Z1200,(R u121 Z2519 121),Z3780,Z1200⟩,⟨Z1556,Z2781,Z4159,Z1556⟩⟩,⟨⟨Z535,(R u121 Z2093 121),(R u121 Z3136 121),Z535⟩,⟨(R u82 Z903 82),Z2344,Z3390,(R u82 Z903 82)⟩,⟨(R u121 Z1276 121),Z2647,Z3868,(R u121 Z1276 121)⟩,⟨Z1606,Z2806,Z1606,Z1606⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2887,Z247⟩,⟨(R u94 (R u74 Z684 74) 94),(R Z2222 u123 123),Z3247,(R u94 (R u74 Z684 74) 94)⟩,⟨Z1028,Z2382,Z3613,Z1028⟩,⟨Z1437,(R u100 Z2685 100),(R (R Z4017 u26 26) u90 90),Z1437⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1901 101),(R (R u121 Z2945 121) u123 123),(R u7 Z343 7)⟩,⟨Z770,Z2255,Z3300,Z770⟩,⟨(R u71 Z1165 71),(R Z2459 u64 64),Z3708,(R u71 Z1165 71)⟩,⟨(R u94 Z1540 94),Z2757,Z4078,(R u94 Z1540 94)⟩⟩,⟨⟨(R u74 Z479 74),Z2025,(R u59 (R u57 Z3015 57) 59),(R u74 Z479 74)⟩,⟨Z801,(R u101 Z2313 101),Z3328,Z801⟩,⟨Z1215,(R (R Z2562 u49 49) u58 58),Z3827,Z1215⟩,⟨Z1579,Z2790,Z4165,Z1579⟩⟩,⟨⟨Z546,(R Z2112 u97 97),(R u121 Z3144 121),Z546⟩,⟨Z926,Z2356,Z3434,Z926⟩,⟨Z1368,Z2654,Z3877,Z1368⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z2834,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2377398 ok2377398)
