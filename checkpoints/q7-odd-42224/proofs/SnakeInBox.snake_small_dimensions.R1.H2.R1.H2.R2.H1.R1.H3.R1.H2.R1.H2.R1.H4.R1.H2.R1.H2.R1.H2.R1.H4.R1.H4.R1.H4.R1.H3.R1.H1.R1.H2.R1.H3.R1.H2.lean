import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2293708 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 51133264076883) (lf 3211535)) (node (lf 927837191354318982) (lf 11363464594523139899412) (lf 68725718491165) (lf 3490133)) (node (lf 84628054252196339615170568) (lf 69823350956087) (lf 1071984270166769830) (lf 688135)) (node (lf 87046201075363972919820304) (lf 8486466157489704943750) (lf 1085497268139327664) (lf 12885426228))) (node (node (node (lf 11074084997) (lf 13422788680) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 119311441649815) (lf 3309861)) (node (lf 1812127763) (lf 104465886920854) (lf 123710025162911) (lf 3391845)) (node (lf 1269787) (lf 105015911309471) (lf 1974505) (lf 85772107743256)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 7986798647) (lf 13087719478))) (node (node (node (lf 1368199) (lf 15033172052) (lf 1368199) (lf 1368199)) (lf 11216124826914795126800) (lf 48933972287513) (lf 3473719)) (node (lf 86321931657349) (lf 1548349) (lf 123709890961617) (lf 3539315)) (node (lf 121506840682651) (lf 869299194305052832) (lf 68726792429613) (lf 131951596797976)) (node (lf 11611185315) (lf 13758931085) (lf 115457101795695841518534718) (lf 13893058618))) (node (node (node (lf 86321394720901) (lf 139653010145376) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 6376087579) (lf 3227975)) (node (lf 118208171548823) (lf 68723570810925) (lf 59930162274341) (lf 3539327)) (node (lf 10805829783) (lf 46734143692805) (lf 140203773485287) (lf 139648446742556)) (node (lf 15637733541) (lf 114912724066449) (lf 3195139) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 1015875) (lf 1597573) (lf 1597573)) (lf 97318390292621) (lf 12544200349672429731908) (lf 3326223)) (node (lf 5435957257) (lf 34638307581975) (lf 123160135155916) (lf 3473751)) (node (lf 84122774184073) (lf 96114251527134608856825886) (lf 1908841) (lf 15033171975)) (node (lf 106113677910169) (lf 99135754527527676485877828) (lf 974899) (lf 647220))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 118761685827734) (lf 3440941)) (node (lf 1220629) (lf 35737953558553) (lf 8265145767599913156766) (lf 3539301)) (node (lf 87421711769747) (lf 140200551833775) (lf 7181459499) (lf 102264782405656)) (node (lf 2886000675) (lf 1794253) (lf 8523849851) (lf 12214501430))) (node (node (node (lf 40133852274697) (lf 1015892) (lf 40133852274697) (lf 40133852274697)) (lf 12953460911) (lf 123709622509721) (lf 3391803)) (node (lf 1237015) (lf 33539064504365) (lf 1013431976714698912) (lf 3219847)) (node (lf 8117288054694580748428) (lf 106115624206496) (lf 131957302051020) (lf 10469408796)) (node (lf 56628540137507) (lf 8707854109071898083468) (lf 17114579134) (lf 12483067962))) (node (node (node (lf 112711552868493) (lf 17046683748) (lf 112711552868493) (lf 112711552868493)) (lf 3557187603) (lf 122060556427418) (lf 3457353)) (node (lf 118209782210711) (lf 106115557187741) (lf 13134568224772871192612) (lf 11543830572)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 9372026984762365821102) (lf 105564659515436)) (node (lf 15637815433) (lf 132506252353737) (lf 3293443) (lf 12885917760)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 103915460010125) (lf 12544200349672429617172) (lf 3490073)) (node (lf 11879456905) (lf 93696104703966975552176150) (lf 69825498701911) (lf 3211615)) (node (lf 119307280507017) (lf 106115691405471) (lf 62129454227529) (lf 15435874311)) (node (lf 106113677893785) (lf 128107132035271) (lf 811091) (lf 15033172020))) (node (node (node (lf 7231862348606289805445) (lf 15435874383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 53332287348821) (lf 3391797)) (node (lf 29139004497941) (lf 94905178124558541550665754) (lf 53332690051153) (lf 3506535)) (node (lf 120409073885339) (lf 9371806279240076607646) (lf 1941613) (lf 109961363914776)) (node (lf 11476983971) (lf 1925339) (lf 8523833451) (lf 126456051843126))) (node (node (node (lf 110510650499205) (lf 126458199326806) (lf 110510650499205) (lf 110510650499205)) (lf 11879686289) (lf 15101272265) (lf 3309887)) (node (lf 47832447000599) (lf 68723570860061) (lf 7181475939) (lf 3441021)) (node (lf 8117414157133615890572) (lf 680003) (lf 69826572574823) (lf 109961632350236)) (node (lf 12282290339) (lf 909391) (lf 8523751521) (lf 139650460008506))) (node (node (node (lf 253969) (lf 16107143280) (lf 253969) (lf 253969)) (lf 3959840803) (lf 68725718605909) (lf 3244363)) (node (lf 1253401) (lf 105565801365660) (lf 108203214782563847118798886) (lf 12214919222)) (node (lf 14966841503) (lf 112163408068740) (lf 7584211025) (lf 123156845821996)) (node (lf 127554490237064) (lf 8855446076609906966728) (lf 3449251) (lf 688195)))) (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486564) (lf 103367511405016791359471638) (lf 3277083)) (node (lf 14027202705) (lf 104465886920854) (lf 105785658228184424664121374) (lf 3440993)) (node (lf 972865490711134356) (lf 140200686117047) (lf 15638257865) (lf 1015815)) (node (lf 123708011454621) (lf 8560262142083443769540) (lf 8523800679) (lf 1015860))) (node (node (node (lf 319495) (lf 1695868) (lf 319495) (lf 319495)) (lf 12819226791) (lf 53332287348761) (lf 3522869)) (node (lf 46732801155093) (lf 104466222637210) (lf 123710025212121) (lf 3359091)) (node (lf 51129237069845) (lf 4362592305) (lf 62129722662989) (lf 117657945423896)) (node (lf 55528894275619) (lf 14027432133) (lf 8389615709) (lf 105565599039546))) (node (node (node (lf 13490069641) (lf 15033204832) (lf 13490069641) (lf 13490069641)) (lf 132503030833297) (lf 1008925627905540248) (lf 3440961)) (node (lf 84022336846697872777953286) (lf 35738221912093) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 4228112407) (lf 1613893) (lf 140203907735787) (lf 10469802012)) (node (lf 15503646887) (lf 1958095) (lf 8389533761) (lf 12885549120))) (node (node (lf 1433745) (lf 31339638464533) (lf 68725987057741) (lf 3375445)) (node (lf 48930482233365) (lf 35738356244535) (lf 131407277777095) (lf 12886007872)) (node (lf 35736342732825) (lf 98531217785703672605851654) (lf 1085498367919587536) (lf 11543740460)) (node (lf 102816082665643) (lf 6107603027) (lf 3178761) (lf 15033172035))))) (node (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 48933972369429) (lf 3244303)) (node (lf 1187857) (lf 11363464596172608667668) (lf 105181121531399715726917660) (lf 3539285)) (node (lf 84628054252200188107210760) (lf 34638576148527) (lf 127558852591782) (lf 1106004)) (node (lf 88521357631641) (lf 1646665) (lf 1007735) (lf 548916))) (node (node (node (lf 13221568645) (lf 139651399532616) (lf 13221568645) (lf 13221568645)) (lf 3288719403) (lf 122060287959238) (lf 3309863)) (node (lf 10134659219) (lf 104465886920854) (lf 140202833862815) (lf 3424613)) (node (lf 32437539397651) (lf 140200551866551) (lf 16175145161) (lf 94568200896536)) (node (lf 8264866511433774596240) (lf 876635) (lf 7986667575) (lf 109963377180726))) (node (node (node (lf 1630343) (lf 819284) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 53332287234073) (lf 3506487)) (node (lf 85772108734610) (lf 35738222026805) (lf 123709622460577) (lf 3252619)) (node (lf 121506572181645) (lf 106115624304816) (lf 110016382146554406048989228) (lf 10201563160)) (node (lf 11611185285) (lf 15906611405) (lf 140203773386943) (lf 12482936890))) (node (node (node (lf 95117487743109) (lf 15435874404) (lf 95117487743109) (lf 95117487743109)) (lf 3691421747) (lf 6107586587) (lf 3342663)) (node (lf 118209782161559) (lf 68723570810909) (lf 13134568226422340206660) (lf 10200743943)) (node (lf 12819112095) (lf 55530236715013) (lf 140203773485231) (lf 11543150636)) (node (lf 11879637129) (lf 132506252353741) (lf 3227907) (lf 12885721152)))) (node (node (node (node (lf 1204359) (lf 1597564) (lf 1204359) (lf 1204359)) (lf 103915460059301) (lf 12544200349672429731860) (lf 3211543)) (node (lf 9731940489) (lf 93694038668630720082395158) (lf 121510666272924) (lf 3490135)) (node (lf 119307280507029) (lf 96114251522628260181950494) (lf 62129454243941) (lf 15033491552)) (node (lf 123705863954585) (lf 99135754527523827993837576) (lf 1007715) (lf 1695796))) (node (node (node (lf 11074183301) (lf 15033172047) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 999917878962077846) (lf 3178801)) (node (lf 29138736029715) (lf 35737953542169) (lf 9371954918371161129118) (lf 3359079)) (node (lf 102815008792731) (lf 140200551833759) (lf 16040960235) (lf 105563317338136)) (node (lf 6644129827) (lf 1925325) (lf 8389615723) (lf 117659958689846))) (node (node (node (lf 9739988966106397196292) (lf 17046683732) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16174686383) (lf 14564384969) (lf 3440955)) (node (lf 30238247673875) (lf 33539064504349) (lf 1013431976446263456) (lf 3375485)) (node (lf 8117414157133615939732) (lf 106115489988768) (lf 130307833036972) (lf 100066027552796)) (node (lf 56628540203047) (lf 663631) (lf 8523849841) (lf 126456320278586))) (node (node (node (lf 95118293049477) (lf 131956831289446) (lf 95118293049477) (lf 95118293049477)) (lf 3959873587) (lf 1810525) (lf 3490121)) (node (lf 6715326495144419672198) (lf 103916399599773) (lf 13134568226422339960868) (lf 425991)) (node (lf 14966579355) (lf 112713432342661) (lf 9372022478413690945710) (lf 109962706092076)) (node (lf 96768164659336) (lf 123709085524113) (lf 3326211) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 130304812884133) (lf 1761367) (lf 3522841)) (node (lf 14026940553) (lf 93696104730989123407757334) (lf 53332690001951) (lf 3318163)) (node (lf 119307280490633) (lf 140200686117051) (lf 16175145191) (lf 15436144742)) (node (lf 123705863938201) (lf 119310502125705) (lf 811059) (lf 819252))) (node (node (node (lf 1105927) (lf 16107044943) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 48934106603593) (lf 3424565)) (node (lf 46731190542357) (lf 94905178115550791936065562) (lf 6510338141) (lf 3309933)) (node (lf 981871590655615122) (lf 1581121) (lf 62129722712165) (lf 10201194520)) (node (lf 93469629776035) (lf 1053962173398220994) (lf 8523833403) (lf 131953610063926))) (node (node (node (lf 10268778629) (lf 131955757547606) (lf 10268778629) (lf 10268778629)) (lf 16174686381) (lf 123709622395033) (lf 3350935)) (node (lf 47830836371475) (lf 35738221977645) (lf 6778806307) (lf 3473789)) (node (lf 4228128799) (lf 811075) (lf 62129856897071) (lf 10469670940)) (node (lf 15503515811) (lf 1712335) (lf 8523751489) (lf 12885450816))) (node (node (node (lf 9961593105864873607174) (lf 139654083887216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 53332555767885) (lf 3260747)) (node (lf 13745439023113) (lf 103916332482716) (lf 108202919607636519910162470) (lf 12482723847)) (node (lf 1318945) (lf 1630279) (lf 132507192107241) (lf 11543543852)) (node (lf 127555161342088) (lf 8265082710607389065360) (lf 3514795) (lf 1597524)))) (node (node (node (node (lf 4630585349) (lf 13422592072) (lf 4630585349) (lf 4630585349)) (lf 8707655931444491223180) (lf 103367511432038939215052822) (lf 3326235)) (node (lf 7674638256168252833928) (lf 12752183462) (lf 123710025195735) (lf 3514795)) (node (lf 972861642219094152) (lf 140200686117039) (lf 1908967) (lf 1106044)) (node (lf 106113677861009) (lf 8560226109437932765320) (lf 8523800663) (lf 17046683700))) (node (node (node (lf 581639) (lf 17046683727) (lf 581639) (lf 581639)) (lf 16040452263) (lf 48934106505241) (lf 3359031)) (node (lf 46732801187861) (lf 855787295844155546) (lf 123710025212113) (lf 3391859)) (node (lf 85837127663780156267462668) (lf 4362592289) (lf 62129722662957) (lf 123155503644696)) (node (lf 55528894341157) (lf 14832771277) (lf 8389501021) (lf 12482797626))) (node (node (node (lf 13490135177) (lf 126458870415456) (lf 13490135177) (lf 13490135177)) (lf 12953460881) (lf 6376104027) (lf 3547567)) (node (lf 100615582834835) (lf 68723839311917) (lf 59930430972003) (lf 3383707)) (node (lf 6375596055) (lf 46734412161093) (lf 140203907735783) (lf 126454307012636)) (node (lf 127005875298467) (lf 1712209) (lf 8389402689) (lf 13893107776))) (node (node (lf 1302663) (lf 11363464596172608782372) (lf 68725987057693) (lf 3391829)) (node (lf 31337759285257) (lf 35738356244527) (lf 131407277777063) (lf 13422362631)) (node (lf 53328528777241) (lf 127008023060679) (lf 1085498367919587504) (lf 139649520484396)) (node (lf 102815948431523) (lf 5704933395) (lf 3211529) (lf 15033983072))))) (node (node (node (node (node (lf 1204357) (lf 16107044931) (lf 1204357) (lf 1204357)) (lf 90673421238059478307651620) (lf 51132995625029) (lf 3260687)) (node (lf 2214731785) (lf 1499191) (lf 123709890977949) (lf 3359063)) (node (lf 84628054252200188107194376) (lf 34638576148511) (lf 1071984270166769830) (lf 14362001415)) (node (lf 106113677910173) (lf 40136939708425) (lf 974947) (lf 1597492))) (node (node (node (lf 10000375941) (lf 688207) (lf 10000375941) (lf 10000375941)) (lf 3154468903) (lf 999917878962077846) (lf 3244331)) (node (lf 10403111059) (lf 35737953558581) (lf 140202699612375) (lf 3457381)) (node (lf 50031738724379) (lf 140200551866543) (lf 1908937) (lf 10200973336)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 1908953) (lf 12214460470))) (node (node (node (lf 1122313) (lf 15435874388) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 123709622509769) (lf 3522871)) (node (lf 85771907383428) (lf 35738222026797) (lf 1013431976714764496) (lf 3449251)) (node (lf 121508719730837) (lf 106115624304800) (lf 132507057873069) (lf 139648178307096)) (node (lf 94569074278532) (lf 14832738445) (lf 17114710238) (lf 117660227125306))) (node (node (node (lf 95118293082253) (lf 16107044964) (lf 95118293082253) (lf 95118293082253)) (lf 3959857203) (lf 14967087323) (lf 3375433)) (node (lf 100615985488019) (lf 68723570745373) (lf 13134568226422340206628) (lf 10201653272)) (node (lf 14966595743) (lf 55531042086981) (lf 140203773452463) (lf 100067101294636)) (node (lf 15637815463) (lf 123709085556881) (lf 3252619) (lf 126456722931776)))) (node (node (node (node (lf 1335431) (lf 17046683715) (lf 1335431) (lf 1335431)) (lf 95119232770189) (lf 12544182333624451366932) (lf 3375385)) (node (lf 10805715085) (lf 93696104730989123407855654) (lf 1826911) (lf 3539287)) (node (lf 88520954929289) (lf 106115691405495) (lf 57731273498697) (lf 819207)) (node (lf 123708011454623) (lf 99135754527527676485861384) (lf 1007699) (lf 688180))) (node (node (node (lf 13221666949) (lf 15034081376) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 122060220711062) (lf 3211569)) (node (lf 46730922074131) (lf 1531963) (lf 9371950412022486253726) (lf 3408231)) (node (lf 102814874558611) (lf 7084410014100092207262) (lf 16040943787) (lf 10201096216)) (node (lf 11208532131) (lf 1925327) (lf 8389615707) (lf 123157516910646))) (node (node (node (lf 9740205138888510980100) (lf 123159664394326) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 132504104607919) (lf 119311441666201) (lf 3522875)) (node (lf 47830433718291) (lf 68723570860085) (lf 1013430876934635680) (lf 3391869)) (node (lf 8117414157133615939724) (lf 565315) (lf 1957999) (lf 102265050841116)) (node (lf 10846928735012479320070) (lf 647239) (lf 8523849825) (lf 131953878499386))) (node (node (node (lf 112711552966797) (lf 15436054630) (lf 112711552966797) (lf 112711552966797)) (lf 3691405347) (lf 53332555817045) (lf 3162443)) (node (lf 7895918115861830975622) (lf 106115557073053) (lf 1892455) (lf 1105972)) (node (lf 12819095703) (lf 112163609419970) (lf 1974385) (lf 11543412780)) (node (lf 127555161342116) (lf 132505178546321) (lf 3350935) (lf 13422362691)))) (node (node (node (node (lf 873787397950718084) (lf 13422461000) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739076749) (lf 103367511432038939215151174) (lf 3195163)) (node (lf 11879587985) (lf 93696104730988573316399126) (lf 69825364451415) (lf 3342687)) (node (lf 119307817394313) (lf 106115691372719) (lf 132506789404873) (lf 16107044871)) (node (lf 106113677893777) (lf 128106595147913) (lf 679987) (lf 15435874356))) (node (node (node (lf 73735) (lf 16107823216) (lf 73735) (lf 73735)) (lf 12819226795) (lf 48934106603545) (lf 3473717)) (node (lf 29138736029701) (lf 105015911211163) (lf 53332690051105) (lf 3285391)) (node (lf 981886983952621714) (lf 35738356260897) (lf 68726792478821) (lf 13892780056)) (node (lf 1351717) (lf 1679437) (lf 8255266875) (lf 12214829110))) (node (node (node (lf 10268844169) (lf 14362312790) (lf 10268844169) (lf 10268844169)) (lf 106114751766673) (lf 15101272217) (lf 3375425)) (node (lf 47832446984211) (lf 35738221977629) (lf 7181492323) (lf 3506557)) (node (lf 2080595991) (lf 1614019) (lf 69826438324327) (lf 117658213859356)) (node (lf 12282355879) (lf 1695943) (lf 8523620417) (lf 13087801408))) (node (node (node (lf 1187975) (lf 17046683772) (lf 1187975) (lf 1187975)) (lf 31339638579221) (lf 68725987057749) (lf 3293515)) (node (lf 31337759301653) (lf 105565801250972) (lf 108203214755541699262988326) (lf 12483354682)) (node (lf 18144022470681) (lf 56630687899719) (lf 132507192107217) (lf 126455380754476)) (node (lf 127555161325704) (lf 8855378520966094717072) (lf 3547567) (lf 14362001475)))) (node (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488486540) (lf 122610110881991) (lf 3522845)) (node (lf 1204243) (lf 12752183446) (lf 140202833862875) (lf 3228003)) (node (lf 972865490711134344) (lf 140200686117023) (lf 15638257865) (lf 17046683655)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 8523800631) (lf 102266795671606))) (node (node (node (lf 1122439) (lf 17047347326) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 53332287332425) (lf 3408183)) (node (lf 46732801122309) (lf 103366643761306) (lf 123710025179345) (lf 3473779)) (node (lf 88521223397525) (lf 96716463925156082222497824) (lf 68727060930605) (lf 10201366552)) (node (lf 55528894275589) (lf 15906513101) (lf 14020088513050138345532) (lf 109963645616186))) (node (node (node (lf 7379382255801213173892) (lf 131956428636256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16174817457) (lf 6241869907) (lf 3178821)) (node (lf 118207768879251) (lf 68723839311901) (lf 59930162520101) (lf 3408255)) (node (lf 6375858207) (lf 55530505183301) (lf 132507192058031) (lf 131951865233436)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 7584096321) (lf 12885590080))) (node (node (lf 1433735) (lf 11363464596172608782356) (lf 68725718556749) (lf 3424597)) (node (lf 84626873552489231146975240) (lf 35738356211759) (lf 130857454854342) (lf 13422878792)) (node (lf 35736342700049) (lf 7896134315035445444742) (lf 1085498367919390896) (lf 12214255668)) (node (lf 129205167038635) (lf 6107619411) (lf 3293449) (lf 819267))))) (node (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (lf 97318390292645) (lf 51132995624981) (lf 3293455)) (node (lf 3288473609) (lf 31339772698647) (lf 123709890863261) (lf 3408215)) (node (lf 88520954929301) (lf 69823216705591) (lf 130857387475110) (lf 14362402902)) (node (lf 123705863954589) (lf 57729259986953) (lf 974931) (lf 13422362676))) (node (node (node (lf 11074117765) (lf 1695828) (lf 11074117765) (lf 11074117765)) (lf 4228243499) (lf 122060287959190) (lf 3309867)) (node (lf 84672462880915) (lf 31339772813337) (lf 140202699579551) (lf 3506533)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 7315742763) (lf 100065759117336)) (node (lf 2885984291) (lf 1695949) (lf 1900760) (lf 13893025846))) (node (node (node (lf 40133852209157) (lf 16107044948) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849709) (lf 15101272279) (lf 3359035)) (node (lf 85772108734596) (lf 68723839311931) (lf 1013431976714764448) (lf 3187075)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 132507057627309) (lf 94568469331996)) (node (lf 1368103) (lf 15906480269) (lf 17114710206) (lf 123157785346106))) (node (node (node (lf 112710479126669) (lf 1015908) (lf 112710479126669) (lf 112710479126669)) (lf 3557187619) (lf 14832853147) (lf 3408201)) (node (lf 118209782145171) (lf 106115557187757) (lf 13134550210374361710628) (lf 11543085063)) (node (lf 10671579287) (lf 55531042021381) (lf 8855513644349823500462) (lf 102266124582956)) (node (lf 15637717129) (lf 132505178579089) (lf 3285391) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 130303739125925) (lf 12544200348022960848916) (lf 3408153)) (node (lf 10805715081) (lf 93696104730989123407855638) (lf 53332690034775) (lf 3277149)) (node (lf 119307817394327) (lf 106115691405487) (lf 62129454243913) (lf 1106020)) (node (lf 88521223381137) (lf 119311039013063) (lf 1007667) (lf 14362001460))) (node (node (node (lf 13221798021) (lf 819279) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 1777753) (lf 3375413)) (node (lf 46732801122323) (lf 94905178124558541550665770) (lf 1843297) (lf 3457383)) (node (lf 120407060603027) (lf 9371810785588483047582) (lf 130857723322538) (lf 13087473688)) (node (lf 11476967587) (lf 1925315) (lf 8389615675) (lf 12214632502))) (node (node (node (lf 9731907717) (lf 14362116182) (lf 9731907717) (lf 9731907717)) (lf 12953460909) (lf 14564384921) (lf 3277119)) (node (lf 30238650343447) (lf 68723570860077) (lf 6913040483) (lf 3416479)) (node (lf 8117414155484147122316) (lf 581699) (lf 62129856929895) (lf 105563585773596)) (node (lf 10847144907794593103878) (lf 778319) (lf 8523849793) (lf 12483264570))) (node (node (node (lf 918828892453707908) (lf 139653412798566) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 68725987057755) (lf 3195211)) (node (lf 7896026205551422750854) (lf 105565801365676) (lf 108203214782563847118798918) (lf 12214255623)) (node (lf 14966579351) (lf 109964384813188) (lf 62129856946257) (lf 117659287601196)) (node (lf 1044931881714614408) (lf 132506252353681) (lf 3416479) (lf 13423370312)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (lf 6936768500368374268044) (lf 103367511432038939215151126) (lf 3244315)) (node (lf 14027071633) (lf 105015642742935) (lf 69825364418591) (lf 3408225)) (node (lf 720660063086346376) (lf 106115691372703) (lf 16175145191) (lf 16107233392)) (node (lf 123705863938193) (lf 119311039013001) (lf 13651140118577370775602) (lf 16107044916))) (node (node (node (lf 188423) (lf 1015887) (lf 188423) (lf 188423)) (lf 16040452267) (lf 53332287348809) (lf 3506485)) (node (lf 46730922074117) (lf 104466222637226) (lf 106389051217826615441096736) (lf 3482023)) (node (lf 1286173) (lf 4362592317) (lf 68727060930661) (lf 10201235480)) (node (lf 55528357404707) (lf 6241755205) (lf 8389615725) (lf 139650191573046))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 14564270233) (lf 3408193)) (node (lf 47832447049751) (lf 68723839311925) (lf 6913024035) (lf 3539325)) (node (lf 6375596059) (lf 1630403) (lf 132507192090855) (lf 123155772080156)) (node (lf 15503581351) (lf 1827023) (lf 8389533793) (lf 109964048269376))) (node (node (lf 1302673) (lf 33538930286629) (lf 53332555767837) (lf 3342667)) (node (lf 48930482233367) (lf 1564735) (lf 108203214782563297027211302) (lf 12885426183)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 132507192074417) (lf 131952938975276)) (node (lf 10994736874783114616866) (lf 5839167571) (lf 3383707) (lf 14362894422)))) (node (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 122610110881943) (lf 3178785)) (node (lf 1543675923) (lf 12282282134) (lf 140202833862871) (lf 3375461)) (node (lf 972865490711117960) (lf 105015911309487) (lf 16175145161) (lf 17046757502)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 7986798679) (lf 105565330604086))) (node (node (node (lf 1237127) (lf 14362001492) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 53332287332377) (lf 3424567)) (node (lf 86321931657363) (lf 104466155389082) (lf 123710025179297) (lf 3506547)) (node (lf 88521223397517) (lf 106115691421873) (lf 68726792429645) (lf 126454038577176)) (node (lf 10773132750418740527108) (lf 15906480325) (lf 2089087) (lf 12482895930))) (node (node (node (lf 1155085) (lf 15033401440) (lf 1155085) (lf 1155085)) (lf 16174686353) (lf 8255168603) (lf 3162439)) (node (lf 100615985504407) (lf 33538661785629) (lf 55531981545509) (lf 3441023)) (node (lf 10805829787) (lf 55531042054213) (lf 140203907735727) (lf 10469998620)) (node (lf 11208532105) (lf 62127843385361) (lf 3187075) (lf 117660629778496))) (node (node (lf 1433759) (lf 11363446580124630417428) (lf 68725718556701) (lf 3473749)) (node (lf 84628054252200188107210772) (lf 35738356211743) (lf 130857454854310) (lf 1105999)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 1085498367650955440) (lf 12482723892)) (node (lf 1053937981860438178) (lf 5839151123) (lf 3162383) (lf 1597540))))))
set_option maxRecDepth 524288 in
private def p2293708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x269e22b852500b60e724d2c4d509ae221a32ac47508150aa615482f904d60cf432a89929347147c4d0c4510b4d267e2c6840a933b098c4ac499b819e032c448499984c609fa453c2cd114d265e0e3829e91470d7c45149958b2a102a362c5bd0d8a102a4c8c521132221ca4c9c0d10b460a3a4c8c53710d1263e1ba84f4931b074445c46d384aa091404046a589de15342be46138da61a922fac5f50c25262e15587ea8c03180403949898c6204124c3c375130b133c2774983911e0a02459c1d9053519c633883a48cf722cc33d498187ee1022451c4cf09c51ae626783f70b3e103445186790db61ae24bfc0e3085112d625a80fe89d70d7c28884ea92fb10fc0bf80fe92f702ec4bcc47712e125de292882292eb139c2c8840c92e310f44b8497386be232a4b8c35f082125be064829c92db06d413f496b817210324b4c0e30539043608681ea8ce7074414d45e7874a179c339496780da087a308c69b0c2122b60c588ac92cb038c14f496380f2095419883488bef0bb41a1834b063a17da4b0c03700720a424afc349094625024aec0b905051a1636d868492b70c3415c495985c209ea4abc19b04b60d224aac0730616193e30286b50c9d254e0b28951812a02024a7c49f0b89253607084269297155c27e424b849602024a4c1d90a05251e0e98502928b076428249438a4616024a0c261049a020249fc3ed010124f618c85c88cdb025411880808bbf177c33683a49277133c27249398d92178228ec3810a3a0df249bc3f7082d02261c58089071124d605c844104fa165420649338b660aba498c88f04f524be0c881930fc124b611d823103e51b16368867d8d8a19f248dc24f123524ae2ce8307051d24a60cf834a924f249c040832182560c8415c492783f2249a337c66f0749249e18f82b6924b128c2e44923849e0d2a490c325064e020248fc6390501247624f85c8923707040f5491983f60af246fc30f11bd245e1248342922b090c0404913899e2072488c3230539243e19282b6921b0c5c1a0490b85a60b0c3b3490986360c74040490783e606b40fa4905861a0a72481c457120314942d348ff9162103247ec2d70e8523ee12581f291f30b4c16b877891ef115c2d348f591620a02479c25303e923c6195829c91df07640f848ed86f610a2475c89909e91b4e35b86d291d3074414f48e7833e115408e48e58632171a471c35506ae0e72470c88f09cd237e188808091bb1a9435b867e91ab075446a48db83a20a6246cc22f11af058c04048d5862a0a62469c24903aa07ca30ec5f50c39234612480808d431b3c35048cf83ea07cc0d681c4919b0e7c1ce83b906e1232e1fb840c91930b8c463c47f0b7918ce1df85808c2b1b2430a46298c661b1431446978d2e19ea462c8c5049e094c3f348c58ed209743bb47f38fe60052461c3e9073d2306381882701011a8e36286a2917f1f8c0cf88588c7703fc31d86db0c1922f603983a50c021b2433748bb82de172245cc29b053e05b407646978d9e1a5a322c5f50c8922de34f86d98db61b6231fc6c50c7d18e62fa8638916b0404318c63111671b3c30748b18be618da457c1b503e922b60ce80808ae70c642b948a98d72165a2fcc25d03120d22026c073009a17fc36385f8914b04ac15c460980ca087a2f6c0730bda182244ec2e1110b06ec13d4813836207722fbc195010117be0c681a1010115ce18e825d0bee0202215c5730f4620842e2855b103a1bf440987ef06fe157c2e482f708561f5c18e831301021ef413085af0f0e0b3429088150bde0a9c39885f780aa22122f7c26b103a168437e88130fde0dfc2f7828d051e071c06481f3085a015440b80d10e6117be31d863d0bee17bc31786bb04fa229405c8730885710ac152878688570bdc2d0889d0e621e1c13188ad0bee18ec14780c901a2205c2158447115122b616b862f04fa02e440a489d8a42169c22a88a88ae720842e286fd102615642af85c905ee0c64191832b0fae020444e85731153176c40c48a58b4e113c40d8787102e133c132859f11470fdc2cb45f1889e205a2b9c8210fae1ef42d782c7102a1bf440983ef11521cc42b9889b098a02540c387510166229433e85f10da216f429888a08ae70fbc4548731102a204c3f788ad076612142b946d584ca16f413e868191061b422b9c75101661f5c0bc88ab10421ef416385af114614c42b985bd0b4e1b5445285f38be61a02456c7d711560f0c243875102f2228a455c2ab0f0d22a60ce84550995228e3a888210fae1ef416380b3114617bc3188787114f099413e48a5885e111c20583f7102d228e1f787d710421ef41638657067a08fc450c5210b01227e022809a835f087c10e81af04011b3636786cc913b205423586fd102611d423f88190ea2061c44dc3ef0991226634f86ab8db61aaa32ac655112f1b6c31d489583ea224e04985809123000403985e10d9218022f2c0010bc717942f1488f8c6a223635b86a49117098c13e48898d9e19ea196c07700f20cb2443c001074a178c361867089170ec4245488583e607d40d681dc910717c4319488187de097c2bf45eb800217b42f5487f8d9e18c2315c073048217fc363862a90fb0bac15a821c830f065c0c3808090f7145c0ec81f290f31ef43e487c306be10221d7c3af0029154e0e5855309e121de15282a90e49) (q (ReplayFast.packedGroup 6 0x14e429984e10cee17ac1fd80ad0819209e41c801300120044361472f904e1cba3fbc3e309911a3e06489968cdf071c27845df84ca2912241c48d0f221df424f86c90f1d116e22d840b076e120a01ac037006a040a138c6770bbe17ac32e82710fee0da22f3c66f076f102c1db840c8907179c347848293630d441a6840c88b70fe422d840a8bff02e44d841818bfe0602534c40d06ce1782159c531135506a60d482b294cf14cc26884e494cb0fe4236840a8e5f00243974a6386960d1418b86d294c3108414f4a5f806e00d40804a5d8d42199a52dc67f111a139a523c78b148d2966064810094af028c07646bf8f4e004c00480110d7d29564448a5094a71a143064a51887e02cc23b840a949f02f44434a4d86be139a25ac0d107ee10fc31786370d0a18442f984b49497133c27a44b58d9212d42054a2b888e28aa524c3fb0815291e009801100121aea522c0b904f9290e29d84ea948312341b984248c4f000431381f6947f144c27f4a3d88962082397c0130e5d28ee4c986c905ee12342e44a3988c2178a51bc59d0519286e1758065042d280e3fc882b0e12224249cc3ef0b01249e17586088d2b17b434a481384a2090c50d480f861a0b9c12783409017098c3ea827d100f21fc31e480386460afa02bc05707da026a3ffc04f01351fce173824504aa1fca3fdc4d111511fde26988a88fe7237c040812b05751fbe23382bc8fab098c14747a184c60a323c2c82703f607f4004872f80221ada2b9c31b0ae51b3e17589268d93168c49c40158e2e0052363c70b0d8d1b0e38d86c28d831b9436046bf8de21afa35ec6f90d791aee37686ba8d6f1c0c3f946af8e0e1ada34dc7130d5d1a4e387869a8ca71c7c349451d8dfa194a1eac3d50a390d5e021835687670104409438187aa0e021bec3d506f90dfe1ea837e86f30f341bc4377879a0dda1bcc34f06f10dde1a783768027004c1d9400980120eca008c0110765005640380148d8f1fec00a46c390160052360c72f00291afe3d080148d7b1f5400a46bb8f0a005235bc7f700291abe40180148d371ffc00a4693901e0052329c7ef00290d5e1ab801486ab0d5400a461b8ca6186a1d2c693074901ce349807280031a4c00045fd8d2617f226cc6c309b1198636186608cdf1b2433745e18d92178232fc6c70cbd180e36786028c931b3c324468b8d361a2a335c69b0cd51a7635b86ae8cd31adc33445978d7a165a33ac6bf0b2d181e36085968c071aec2cb44d98d3a13621d2c675074901ce30380728bd3180c03940018bd200024fac9e713e926e615389b8933700dc4cd496380ee258a4d2c2551405238e1a989a4919b238c466404d806a013249cc4351271154e2d0855293ab148c4ea4a35889623b228ec3570a3924ae135892a839b00e40e640d9806e03620e7c039039d13661a984d886d30d341b44499879e1262025c03500950de601d837886ef00ec1bb455d8a2e1572336c3d90cd9254e1eb895280bb00f402e43f587a60fd21f9c3d307e50fc61e983f081db00fc07640ef807e03ba075c03f01d5204e11988128acf0f642b341dd80820772255c3d709550db61aa836c86df0d541b7456987b215a2256c3d7095912a61eb84a887030d5c1c0437d86ae0df22b5c3d90ad50dfe1ab837e93b308dc4ec4a3387d60202518c551145f133c2784a2d86320d22515c49f098d24e61fb80d1082d181630280728c17000449c860a945303443e245e18bc2000248dc04f03d5196e02a891a8c9b196c32646db856218bc323c6db0c8d236604a88d8922b094448a4a278da216f2512c49f07d2111426248a98db622a2123c259048e020230bc1fb056d178e09380010bc6185a1e2c23d010101be02a89e9023e0f14012806e944703a414e4a21853607542f74a1f88ca17224cac99504f928761e183c50439286e0408a19807e010414c4a1785d628560fe82b69417157c2e348a585d222945054a1380aa045a508c2e3059a1d32452c31305d222944a0461f8ab615ea2ffc0730bfe1b1c30f46b580f201dc198464f87ae0f4c26543098612193c03946058d6a1812507c0bb0ec1280e03b81a112c60b9c1a549f593ea280a1b8c35506e128361738a0b86260d1a28ac5150ab615fa504c059013515f62ac85450af9281e1fb840a8a0b0f641ea8504940b075414d4a038afe16041e1852b0765280601580c493ff05b404049fd80b604724fdc0c9082d27e618b8315010127de24f842293eb0d541ab839893e7096c46849f186520cac04049ef87d6132a4f6c0e3023927ae0ec896493d3015404d448b8756122a4f3c3d907a615fa4f2c25b0101278e1b989e187ee10624efc5410a7a21922b2c1d70aca13fa4eec29b03aa020406f829c93b716242c389be84eb165413a840c93b314b40ff49d7838207ec10b455d83ae157427f49d584be01640f949d384ca0b34140448f87fa123c20a49d180ca063c0a849cf8fc2175c3f349cd81a204024e5c0c90831272622b852500b60e824e3c55b09f926e613180b11371271643785a10f6d270e42b85a30f6d27062238426937f09f4458840a937b14842d349bb85ae1faa33bc677074926e613e863101f926de21f80b9136b04144d9c63104f926c613282c304f926be131829091af0a7c14e823911ad26b62138393085926ae1fb843306be10344d4c8dd09c5) (ReplayFast.packedGroup 6 0x2ace3e7844f08aa1f143e38ab30f852bf622a8afb8b9a1f1a57cc88908112bde2ed87c695eb144c2d347d587061bd4209837d0f9e11543e385d70f9a144c4e387d486b70d841ad88e295d71a7433f4aab891a2aaa079c0f30efd2ace23a8ab281e703cc3e145778aee239255dc161053925163e387cf0fab17343e8448f832a06144fc87d481e71f2424787cd15761f3c07987bd08a22512079c7cf091e1f3455d80f3088e25162eb87c681e7123c3e683830f9e14dc37a87c506fa175c3e380f310f3146c4a4448f957610bc3e786f50de61eec3df89450e52115c22784550f7a1f141be87c707ee11d43e488790cf219fc34286ab0cd2223406987cb0a262522069c35f0a1a133c2cf83751146139c247808909de13d429f8535037a06e411580d2928b2bac4a24af386be1f1422587bc95d71f3c3e086f505822a9450882e10f721d9c12b8a63068606544fc494595d61ef405c8abb0a422514578835f0f912bc621787cf119610443e2847515c3111c3e349458d0618e433c868515d61ef455d842f0f9e1bd457087b90556176c2e78a450f8e1f442c485930b2a111c3e2837d15e2123420a83750f96156c4a24af18f821bd42e489f115e2271c3e54af19576111c3e286ab0d0a10bc1ba89e10192220414f854d038e13da570c68515d61ef405c80f1157610bc3e787c10dea2bc43e384470f8a0df41fb895f0fa216a42cd8af3091a2bd414e829b019227841ba8ae095eb0c5c4fc894103420fbc2c0889b0a6211ac3624af38b361f3c2d486d90d0a105c20a80c906ea0a743e582f709fa15342e0495f8632172425f895e95e312bc2e684590fa22bbe18c8aed8b92107c14e4aeb957610bc3e7844b08a21f143e383f70b9a176c32a87d10f7219e418c829d0d0a032447285c90ab612343e5859f082d2aee2d3852115761f342ec87ce95d327dc3e24abb8f9e1ee455d87c515ce1f4418c891d0f8e26f42eb87cc95cf26f43e685cb0f9d2b8e18c88e5053619be2a6866e9577169c55d8ae30f8d2b96054811e95c71f242d387cf0a421f3429b8abd8a4a2af2079c0f30f952aee55d85d70f9d2b860ec87ca8cab0fdc05c8654950b2a141c640d9813e03624c2c50b0b3215444c24a318a1628c24c3c59b0aa2261a56fc5370f910e561ca819b02392b762ad850689c3181c45486390cf21b2c140840f09c216f23eac6d3068518ee31d87d495b70e04225837e95b30fdc20a4ad7871213bc355866495ab16442744ad392061ef24d9c9b301fd2b4613180b9096a291233dc67b12f92a0618d8566818f22c44b840c38186001406348d1959e2a044fc818511a20d0a567c195159b096c1a54acb87ee102c564c415158f22243434ac58d1618da55ec7bd157a03ce28680f2958702e440540f3899e0fdc21980f306be11ac2718ac191ba1022079c43306ea167c1fb84cf06be26ac271869f0d4e1a143358419082a0e241c5848d07b603cc26284550e512afe0dd8282957b146c3e54abb8a421f3255cc17908162ade33d80fe956b22a43174ab387ee1ef421988789563105c52980fe955f05ec07f4aad8d161ac2555ca930b892a9e15f82b705d204ca550c43f15412a9616b82c70efd2a8613180b9054e195454fc8b104f926de0bf82ab136d150e2a187b8846708e411d85c6836308cc0d8401b816a006c082860f10fe222413f801d12d52a2e0de827e8037006400d8a9e94d7224430b86c2912304b415c455393262a2c36444258b3a0a9405d8aa6836306c40ff424b84be092a04ec5090e3620dc40487190166109429088710a4a146c410886d06fe219c22084cf06be15bc42a844715422a8c43a8aa5091a128421480c90f322aa43f4809d11121a84206841112ea138c22e81b9037a29aa04ec0c90b3203c441b88090e321ab430786dd09e2071c55587b501d6154c0e4809d054e03fc080808502ea011c4484aab85360bdc18685c10b661f3a554c441016605e415582d501fe24d43074a2194420d22553c2d50602202a552c44708452a8e22389f6954315444fb88748adf0d7c26784410b3e0dd44d588cb0cf219fc355866909de15bc1c4493590fe222449a4a9f91fe09fa54ec4e7127b223c4ae4425884a1484438442590ce10943da885f08ee05ec21f80b30d2e149441046978ada0f7434b8970884b219c059885f02f611dc2d2893d087e1c6c29085250a3621c4410837f07ba25c4341867d0bea1a6407f84b701920344246842510a924f615387988d2f1a5c43884b7091a17742e887e9127a21d254dc3e907412a6634e8640952f0f8c2664a33898e13342518a3289270ff41ff888681a722f433884930bca034c49b4a9584da09bc2f045638ac6171a549c54d09dd2a46206867b02012a3e271859108112a361f484510999028615880a10c370abc1588527024e186c33b4a8b8d16190a544c77105da1d5a543c74905da1d8a465c43511952a16334867e950710d45034a8193f20d1253fc43f0ca929f6368867d081129c64158a7094f720641bd884c8c1309543044a7987f61032139c27307f6180a53bc4d109c515562aa84ee860b09ac067830494eb15642e246b38ce2134c2f24543858e0b343c043a58a860e943594a7387f21022538c7090ff222f2537c319053905560aa82b092c32584377454f8a9e13ba182c305051d29b618c829a94d7))) (q (ReplayFast.packedGroup 6 0x1d0c2ed85d70e561d045b7cb4904ba2ca449d805907da2c4c1c0839b0b0200bc5b34b6d8b9a1d0a5b5c52513412da62ea874496cf0efc1b84b6585d224fc1a04b638f360a9c3db4b618bae1e5a5afc7a9054e1e325aec791054e1eb25adc03d008207ca5acc1d915b52d5e15587dc96ab0c3414d829d06920d0c0d6816101da0b9c00281c496a70c341a14b518b9a215a52ac5cd1095294652a86868d3314942d3844b08a210bc1c18b350f321c6c43a88550e3220dc41c88091092217c43382a70172166c1fb84910f6a12dc46882c105d2034c2d98265050218bc31b8685115217cc49b84d112d629941db80cd06ce09c225bc87509220fdc2cd85a7085e14143af817b08ee294433c867d0d0a1a6449b84b7019217441ed829f164a21c25a7c7350dca2ca42fb8acf0e460ba42a08b4d81a616bc2de4b4b86320a6c1a481d5127d2d2618d8a0a93f70c642e4829d091a27ea5a3c5d70e752d1629b8b43899e142c2724b41920e077259fc5310b012cf62eb8742967721dc3934a318b3228c259cc5cd0f352cde3f382ab0f2d262e4c5879a966b1e6415587e896671f7c155878e966301040ea8b2f93f2020455d8348965b1eac153878e96571e2c15387a6963727e458d47db8f160aac3ed4b1996322c743cf4b1985562c6235ec6bb05561af258dcb1b01012ca60408909069205942e44b278f660a9c3cb4b258b0215fc11d8b238a5615aa58fcb1f1642210421c883e964310fc21a884c963f1cdc39d84310e712c763c082a70e552c6e072829c963321dc3be4b178a4a2c5602d81f493ef10bc398837f13ee1cdc21e873a9627149430cc05903e918163028619117a049c2da82b09623059c0764047816a011c0824b0f893a1722011c02306e12c3623f8a829617218442f8b078b962172500c9cf0fd125462ed85dd10e1141628d81d90a0a252427f829f0536010c11e816d01022c144a880db01c601541be81f308ae2364500811e960b07b404881f092a3146c0ec8949053613fc11e850500860a7c0b680810b4e22e6021829f0842254445c81f103e60014007825103892c0e05d80b10e6d256617182d50fd125461c9837c8db709942d786db12b1057e0af8950836708d411c81b286af004400983570d5e127c2168423089203aa57dc3d907ae171257bc31906852bce2068af18b22138a574c1c703d51ace26886b295c3096c12489f901020a8606f82a09253093c4944adf81be047228bc517138d2af613d859309cd2a060dc85e494ff156c4a74201843e085c2a28200927f065449f4a118aae13fa4a9c25312cd24fe0c2808092771454306893e8f9b06441a547c191ca1efe18c834506862aec33646f588ca287c54085c48c1b156c2e281710b8d0cb602c839a81e71b3444484090b1a16f2069c0f30f3a034c19682a70efd0cb630687cf065a173c3dc432d8efe18343e787bf01e61e7413187c10c1a1674196804501a61bd43b387cd06960d2417682f70e9a02c413e862f0c6a225c44687a1038e24ea37ac32d008a1bd40f981c712a51bd63e7860d0a421bd24a9c0f30f3a098c306859d065a011406987cf0b4e07d40da899d0c5e225c14880d112a61f123e6c0f30f3a098c3e0860d0b3a1f3c196804501a61f343a680b104fa18bc31a8897111a24ec0e3829101a21f143e18ae90b4e254e2e68ae0927707cc0f585090a362b7c3e481b512761f2a3e6c60d0f9e066457d47c18f9e2a943dc82c10c1a1dfc1708a110ece093c5818afa8f7f097437ac5cb0f9918363e787c10dea1f4430682c1154a1ee44a2834312122b3c508877e8c1b1f443bf87c301e61e7413180d30172291431786370c6a225c34285f3111a2ba42d38af114762bcc3e4432d81e61f3c3e086f50c1a1ee44a987bf0f8a111c2e787d1093e17242e28427065a05b41e247bf8f9e18343dc8aa501a603cc3df879c92a71f3c3068af70f71183606980f30f3a1f3c30682c112a61f1c2eb87cd0a42169c3bf87c30f92098c05c8475116a29143e28637089617cc4b887bc92a71f3c37a89530a36148456f852506fe1f343e485cb0fa22a8c3e28abd0f85254e30682c101a603cc3ce85a7088e1f143dfc7c3116a1dfa306c7cf0f821bd4306825d0f9a1efc4a2c25b049224241a289530b9118363e18b070f8e2c1406980f30f3a1f3c3e086f506860d2c17b8173128a2424567808f0e9a02cc082860d0c1e225c44486a114fe16542c3828d038e2ba40f94b0980420172583cb0501a61f3c581834b0e9a05cc3e180b308fe041430788890d422a0c3e284470b4e2ba657487c8960b034c21785a70a4a1ef422087c2960706641a54ae98a12146c56f85250f96228c3de48b5886a034413180b9116a2912081c5f502052b9e18d85ee95a70fcc2c04ab38b42034421d8375156610642ca859105222a6427a4ab38b421a3434486450d3a0a442c984f494bb1684068837513c11f5605680b70bc1034e39480d315a51efe2e587d08f77113c2d340d38e522b9c069877e8de7138c52e838881a70e0c3e786f30f761efc3e187c915d21f3429085a7085e113c22a8ab30f8a1f1c33c867f0faa1a143558669111a034c3e54ae98f860e0c3e786f50a6e175c3e384550b4e146c55e837f15d12b7e3e7852115be1f3257ec1c7036a07b2573c7d115ce1f4457e87ce9603113c57fc51b0b4d) (q (ReplayFast.packedGroup 6 0xd7c13b8203058204dc059847f05e603cc20883130d0e19fc2e4888d0906228c282879484ef0b043b18a8705ce02cc23f80d3082216bc33e8a2684030d7c03084410a2214dc25b82ab054e02e413c86d110ee228c27584e315e609dc0dd85850b16164433c85bd0d0a175c235847f09e61ba410089fb0e960bb43b2489583ca0a6a279c061096e2c6435e84f30fca104c1be88788dd32bec374487780c202e415382ab15f612dc35486a70c7217cc4658275082211ac23a847f09e621dc2be86e98dd20d0c1a5831906362d7437885ee8dd3093c37489448afb0b842be4877858208042bec1bb050113ce57d80610fc22c6435e8b330e9e2cc40c38a2a84032a2409784471546127c2d3804306fe13e42e2412f8eaa0bb43b74061896e1ccc37186e50e5a1cc439e87370e861c941af8061025e1c9c43b8b1d04c6080428d85a7085e0bbc3a0853709e6175c39d8aa30e72168c1fb82790da215f434f86a70be61024206847d08e216e405e80af0d6622a22bec5370a220b041af84eb09c606ec2c587230b7a0bb423f872084f314441af867d0d4609e457944f38dca0df42238b4685df271c2ad837d083a1712100c2c10e7a1cc439b835f0e6a1b9439f837f0a1a133c2d082010e82148412e8b4916520bbc45184e70a6206d444a42ef84ba1b9439a8b49165214842d3873d099e1cc428687370d3e1a9c35186ab0be61b4417784470e7611d44bd8b4f0e410bbe398873908b20dd4549888084031cf4398850d0a6e175c39d89f7154615c41ba8738825f01843a184b7025e1d0410082ef053908063a1873d096e018409787410a6e1cc428887370dca13cc28d873f06fe133c451869f0d5615f457182008afb167c39c85d715461cea279c73d0a6e14442d3842f05de172414d841f03b21ce439f859f06ea15c2177c31904031764395412f96621cdc39e87310e6a1b942908b71117604bc556831906460a5c17781ed03e6084c449412f8dca1cd459885211176169c5b887430e6e1cc414f829d03b2074418c832306fe1cac17882ef09e620b403286c10402024c2bf85810afa170c2a38011085a04bc22c848508d108060fa809b04260fbc2bd84590b8610b2030c73d096e1cc439b835f0e4a1d0c39a86e5167a1d0429085a716ca1cac16b88770e4e2cc45b884f311762dbc14f829d03b2074417b83230e7e0dfc069850d099e16bc132820103ea06d4273869f0d52191c31c82b113a6048405480bb014e1c843608061028d08060ef808b012608042bf85810ab2170c2a5842d0786226c22c4b6f8dca1cd42908b3111762d94395872505ae2dc427985a70e7a0d7c55682f706460a5c06988b903da07cc2d7826510f206d404580930e7e160428684cf0a62139c34f86a90d46191c31c86d10562274c2de8121017611ac0a68720955b03242d3842f0b92171c14d841f0a9a156c0e387390e7e167c1ba89e10a1a133c55684f0917722ec04044f38e7a1cd437284f311ae058404044f38a42169c04b808f0afe16040f9887b0a9a14c40e3873f0a1a133c451869f0d5613cc1ba873916db111c2ed873a96cb14844a28af716920d2c5948097011e15fc0f989070ab6077259ec7350dca2cf439d8b650e562b9e4a2834315ce0d2a4fbc7310dca10bc21985a70e72146c4fb4b658bb21d0a13cc27909d515c61af84cf11461a7c37986ab0ae213ba35ec00b0006003435e4b57807e010414f4b3183aa0ca414d48ab91561f5a500c1ed004207ca416c251009e070c0fa478b8f220aac3f044b7905a12dc5b685250f160aac5008b5713421f842d3831908962cc25abcb6b10c1280629285a7105a2db425b8a0113161a6643a86990bae21ca500c44b085e12bc5b6878b055620b42928afb16620c64191832b0652275437c8a011666034c04080b907ee2dc41f685810a622cd42a184750b5e1b12598c5250b922bec50c829b053a171c11981d902de02041c080ed0952016400283a907620dc42b383ed07351e2e25b85250dda1e2c3cc879b13421e445b08b6f1657176c3c0482d96da12dc5b1852516322d945958b3116b62dbc4164b3184ba20b6593882d054e29462eb87b4905b175c3cc44b7896e16a43cc84b70b522db41538a51109220b45b5885e94a312dc2d487b4905b2db425b85a90b66034c597858d0b062cd42578b21061a0a7438d883910aa03240b38491126e29443af44b796da20b425b8b31054e2d562e687b4966320b42e68798965f1494589c44b0b4d2c4616682cf0ec512de4168b6d096e2c4a052c0a516212c4e2e68b3493ab2d5c3c646998a4a09745ad89e70d320a6c4ea89f88d3309741c9852513ce2d6c0ea8b2507da2cba25bc5250b4e112c2df85d10b9a1e6438d883910e2212442a886704ba12dc34c88d103760bb43bc482d8b7e2db42928b650b4e114422588590f222104385882d109a217c58582ab01720fdc2cd87e104ba0e4c42d84cf1626034c166826511521384317847f05021d5c0dd8a8911a12c4e29285a708960c345aa829b16262cc25bbc79505561f925b2cb6d0a4a26845ae4167861a0ba414e829b03aa2d9412d808102ce256a5bac79305561f8a5b6c52516da268439d4b7383b222e21c9c5250b4e076443c839303e52dc612f824b117727c445d829c96df14942d3844b16dd2db639a86e50a4a169c2258b6d0e8a) (ReplayFast.packedGroup 6 0x122a099c4cf0a1a1392010c063000a00bc010820b040e083c15c809b07920504099425b84b61862511c0b914430d7c20649e7861a0a6a48dc1c31235275646981d50492275401081ec86fb010c1be49d580f2017446949a593f2288c040431f83aa0c7c14d498f8b66034a4c6c1bb0a762d0a4afc343068a092449f48ab816625e239ac50d1495003e007898c8d7b14342678a4c86bb1434267898e81870a1c27a4007800e030c2ab40f586ba0d8c44340e9899e14341af8a5d06da139a061c0c30a42169c217800700c212dc25687350d7a092c07486b1038e03d43a2872b0fb7173c3a140f596ea2ddc599898b115627541af850d099e16641ba80f509e91ac614f816d053503d635686b111121a2c46580f513c11af635e86e481d30dfc12580e9144605c421647358fb61cd2256c87903b2010c25640c38a42169c00384b716b6030c2ab887903b212b6530837c8187148403084b701860f6c256455796322cec39540c38b02030c2bf44ad8a42169c2568447085e001c03084b70aae15342bd8531134a1cc439b873d0e72257c39f49a5966622ac5ba8b7713aa257e1af83750f17143426786f28aaf1e2c599898b11562dd45bb855713a91e2e39887450e6e1cf439c873f0aaf0d7c2cd83750a1a133c56b44ad80c2001c260898b166a17343c5442188421d0a061c52b0aea15ac5928079125a2c240f640078a42169c03084b70186001c223855716c612b42e68b5c90ef22244bc45578a42169c003844700c213063a287430b9a1cea073c57b0afe0ef404b83f2800f12dc03080c30a4209745ad89e70b4e11641be800709fa140c2ae855703a617bc1a480e70102237c0b8816901a621dc1f184c108d2291c35f800900220a9c360487786960b042d3842f0b021324298846b0786152c10182ed10ee1d1439b87430e4a1ce439085b307ee2c0c362487785822d8c5af8b2d0b660fdc25686c5017202cc54344ad8f32108615387b481cf01dc4d283ef0b02152c1d483c3095a1322003c25d000e07b40f9802100ba01e444083ef0ad614ac2c0400784ba2c9426183ef069208e40ee800700ba241a061c52104ba2d6c4f385a70186111c510837d13f221e443b83ef164a0a7a061c52104ba2d6c4f385a708b2030c073842110ee03a443c834905362c940ea8097010121de12e8b5b13ce0c544fc829703e6140c049858101d72c8c2bf40e7853e2d6421640c38a4209745ad89e70b4e107c20e88d5053a0a7c43c831713f22c94255809307ce025c1d881f5069615ac2bd82130a95018625b806101ce030c29085a70f322cd457d871b054e1ed418c895f0b920a7420f84588187039c061887081cf030c07380eb10ee1f9c4fbc5db10b921de03080eb16ea039c25b85210b4e1f6c58c88ab0d7a1e2c21782ef166222ec5b889d516ee11d41af850d099e21dc298857b0b02153404981f503e606d40e384e70d3e1a9c35585f309e2161c204487780c203ac5ba84b70d7a14842d382ef16ee133c455850d13aa0d7c073878b085e138c43b8b2a81d7039c25b89f70a4209745a485a716b62bec59482ef08b22d941bf8a270b0215fc57780eb03ba07b40f9821300420712075c077001e241c075808f085a29de2e18348944f0974049809703e6241c51681dc93ef039c0618061096e2c9c42e8717106a207c43287970632110c598829d053623942e4884702de07642b3835f010221ac296852b10ee096c28684cf1146139c1a489df036a023410d877683cb0d7c37440e793ee030c0308a27164e1c5c41a831916620a6c51080e703ca169a513c52104ba2d242d38b5b15f617bc594842f12be111c573834911020fbc49c8b5f165a0b0418985c30ab2132429883f701a611ac1e185af0d8a152c05c80b305da1d224fbc0c300c212dc5ba87db163222ac35e8b370a42169c177844716622dc44ea8b77166622ec49c850d099e167c1ba88810a62153445189e5913213ba4c1c5d90fc51c0e19185c68d2f175c2ec87e08ceb1064345867489e70d2c1a1831b127d12f61fb847f01661b12241c35f07ba2a144b843af897e12f404d436d8d161a9a13bc53b0376260c5a140fb816615ba073c3190b920f5c25f84a313ca28b2061c56d00c212dc57d80c301f61e6438d8b351042212415380b908821ed459883190b920a740b7808104b60d245108b4b02e6217c3af84770d2d030e57d8061096e1c3c5ba8793054e1ebc598831911ca1724339829d053605bc0ec80810ace096c1d583b1069228845a5836d0952023404780c3083e039c2d383af03c200c207dcafb00c212dc07d86fd0f0e22ac15387a316620c642e4829d02de020412d8a210bae206207dcafb00c203ec38189d516be2cc418c85c9053a05bc460825b144208062eb884081f72bec03082010dda03ec13b894506860d2c18c831b0bde175c5ae4277840209da07dc20100c212dc07d82778bb21e0207dc5d70a6e11041af827705821bb4288879109e61d240cc82e901a616bc374846b08fa11c4515878f06fa03ec465856f135619e43ca85930b0a225c342851b10f2140c3be8483038e034414a81b785ee172207dc7910f121bac3c1835f0882144407d80ad016e06dc34f86a70d0a19ac1c6838b07b60dd4264879510f2120a0dbc35f0a2213ac53b81b7110d1ba62de86d10cfa1a8c54744f38882)))) (q (q (ReplayFast.packedGroup 6 0x1fa43e083e0977f2eb42c28b96977b22c45114bbb8b0e16244208b7517752eae5d58819088e2e8a5ddc841144621625dbc86110de111c5db4bb9976e21ba4ddc71b13760dac1918a6b105a1b3a5dbc59f10ad2ed605282b89767176c4244bb190b616843d64baf889611445c64bad908a167c41f4bab889611445cc4ba990da16843da4ba78f5216844224a238882288a5cac5c5041627c25c7cb8f17292e963ef859f0fc92e8e40e8ba18b3e205a5cfc7a30b46205a5cec7af0b46213a5cdc86b0b3e214a5ccc85b0b3e21325cbc84f0b3e218a5c7c5a1171d2e563d885a310a12e4e3d985a310a52e463d985a110d5275e4eb8854971f167c3d54b8d909a168c3d649d78b3e21b21d3c3a713ad02461d3809093e70e9c4f944f3874e13ca0fdc3a703f5057e1d3815e95c30e9c570495f874e257a573c3a715cd0d5e1d3835682cf0e9c0b34b19874e2c624d2c3a7134922ee1d388ba91a30e9c4684b4b874e2d2a247c3a7091d25161d3894492770e9c49d493f874e24fa531c3a714c5092e1d3824a80130e9c0044011874e0042369c3a70da5204e1d388128fe70e9c3f94013874e004a4fcc3a713f123661d388d893e30e9c4f84921874e2482484c3a7121122961d388a493bb0e9c4ee4247874e091a46bc3a711ad25061d38940915b0e9c45645ef874e17ba2fbc3a70bed1b3e1d386ce91bf0e9c46f4573874e15ca040c3a70101061e1d38186971705644aa4b8992a625425c3c79f0b421f925c2c74b0b421d6a5c0c79f0b461f7a233c77b05c221d209ac14702a2119c09a4a1d80da085c50e802b02a12c963a585a30ea90f863da85a310a90dae069854305861fa2028c05106d60f841d049bb92b21d7c16b874e935326ec43a458588821614522497d81720aac4be45859162288a1e2c59d078a1ed42ce83c50b0a166c3d5844716490f162c2859b0b320f14428844710b622e62e6886c878b0e9c2c280f10a3607644a484ff16ae0a6c35888b9078916162cc85870b0a2bfc4228863170226f4435886d0a6e2dac2d3881d0a1211044d44b818b322bfc5c08b8387ae169a5c0c59915fe174442d4b7f8c7229125bec43f088220625bdc51b09592de6049809903e526a6511835f13512dde0208502936312144d84b759162291241ec51f0b4d20e642f844710a90f664de887087af148443543a7874e20e21cdc35907350e9e1eb83d9074e20f2310c0d1155d0e9e2e583a6837f000431081be96670dd420a483583220d021e9c26b05190e9e1d3883507a60f642908578946f036c14f48eb83862cca314c26b146d0eb6267837511d6228a1d3c835074e094c5ba43a7875a0e9c2a542058c5208125bac3d307b22dc6290857e907b171441e4b6585a6098c1528931931a06ec49849d785d22b3c46f895e9233098c152827a922b1144223837c8c63056407f4215842a21cc2e787e68527210c05c873c85170a4c2c4828a8c172d9430588728c2f18c407f460b8bae2c2a10ac5d90b961faa0fdc2eb03f6085448a812b0579036630580d8842b0bac10a8616922b003448a89d68a5f1e7c197c263132508560fd800d12320bac03680650026237c49082bd02d21b3c19781b3047a08542974b6f8fc21f9c2e887ea96cb17345854b59889e115c1be4a37860e28da48cc2eb026224625a7c313056d0aee18782ba968f15fc1de857a8db70b3c0dd86da967b11d45944b3b88ea104259ac2650af92cce035821e83cb15040f247a784ba0d2c3da86f10f4e24fc0cc87ad0b9a2d243db4b2b84ba0d2a594c2e10a8206ec340c5af13a61a042de4b258b9a1eb24ffc1f9042d08be09882b8812300f41a58345045e02444ff4393872612b625685a6963b127c22484c696370bac15c414f8262053a57dc47701760fdc21889be958711544de49b1826211a2105c0790415116e4d8845a957302cc55c4483887a120a557c2a7158517fe15585fe8a030104021850084e30d34138420b8086082a22dc3cf08b515c657d8b288a1f143c2b84a338b3e2aba07ac34d01e9120e28884828deb0ec437a448f85da123a31dc2a70c75193e3278a32949b0a9452640e9887603a207dc50b01f52c660058b1a94d70bac535449386a2124a2b7c50f0add235e5ab88d6801f003400749878a16261a45ac2a7116929762198a5c95770cac55d49538a8e254a32ac43f0ca9246e128891a914714344514b0981e2155a2a1caa50a851826176860895b7010c56d43d580860f521c0c04307010dfe021837e95f30bac0a8814b00d604b43294699907a002434c454f87f20fec2f586630cee0ddc2a74aeb932619143034ab988fe2ae21e4c3c910c12b8e22a85a695a3133c1fb837508660d7c27a8ab795d61032557c43306ea0fdc267850d06be139c34f86a70d0a19ac2f984190716103406480450152046a556c04503e12a4e454869e951f2be43334a85937a21ca530c1fd0579293616182f91015292e0688439155d289e03b805501de04721b1c363037a139a4d9c43b13651a6641e80130022194a1e4c6990f6e03c425b8525144e21d41e481730582292c17089230ef50f2634c87b701e212dc2928875079210fc05c865501a22ada525c7eb14960b5c43a4a4b8d321edc07884b70a4a289e56883c88d331a64272c7eb0917176c43a43c99626215a105c56706fe0fac26584c5032e) (q (ReplayFast.packedGroup 6 0xf6c1c6438f8f7e1304571838f11762e4c1f085d717191efe26082010f7e146c2d38743088e107439d855b0bae1d023dfc20109821efc5a744c1840222b457f8447089e1302456c201164a22b24e1cb5910f110762e2841d09f9197e25285c487ab197c1ea820113862e1c5c78b6912062ea41bf8aa30bb62ec25b4c7270b421cfa4e1c65f0402146c4e1872b0f762e024e1c51b0cbe0f544e187bb138608043a185db0e76127c2e2855b16d12e1600886c09543046408f80e100aa02024e1c51b04022d3c1f085a708aa0e3c2ed8aa113852db60c78080969f1c9c2d18738963f002400880130d250d5e00483569543168c4264a6d86fe25fa4fec24b10f515e62bc80990af527ae1758a6c83b7076c281465f87aa197c5c2865f04021cac4f58b7f15461cec2ed874293d708042d38b6d0e85197e100865f174a19744f58ac3173617644eb49eb8cbe2e945cc85db13ad27165ab89f113b9197e32f88bb8a362c7a32fc51b0aca22ea32ec7390b3e1cfa2b4c569086210f440b4569907e10dc40a436986d20de432f865c87ab0f542cc88ad04022c042b449c38f6a23be2ec87b28b3327142cc859d0f6122b64e1859d0b361eaa2b4c7450b3a1c9a1eac20107aa1cac3f585990b361f944f587de87ab2d3c550845507aa038c4f58b5712ca25fc0ea837f115a27f21eac4551586298c28d81d90a0a21e40c9804306fa0f5414d86b100b608f404088ef023e15a45bc802b07560dc44e44aa1969e08045508447137a1d0c5b4c5d90e812d3e1008b4f16d22e1622780e30852169c5bfc51b0a4a0dfa5b4c20116d21cea5a7ca63164b146c5508b1f95fe2d644a44aa18e8a166c39c48fd91fa1caa536c9d10d9d298e5dc85990b362142520c7450b321cfa283c5d910d50f5628383d509fd276e42482cd0f85273e3ee82d7109126ee0648a4082cf059c02089e68f7f0764536460b808a0e2a2c4c88f09d10a8e19182a28b0b075404045438012004400986ae8793004400480130d8d0f16008801300121a6a100c3c501e2161c10083c9000e018425b887310ea21a4411853717850f262a182010b0e16241e4860b06fe16145518ba3171e2eb45cb89d714462cc43418b4f16fd16162a183c9040216144dd87bf085e2bbc5d48ba705c60b345a78b8501a601f41d347bf93761614100860b06fe150c21484230a02169c0b789f30f7d26ee30585430792080442f8b2517622cc45a747bf8a42150c1e482010b0e16245e980b9087e1efc23a89bf05822d3c18d83428f7f2ea404e8b4b0ebd182e2928b6b0b4e112c2c2c543079208040788b99163e1efc5e643c98a860ccc10083c50b0e1624434884b0792208c51186830c72298c52243c996d60f222a1c3c501e2273c100860b06fe161421789bb13b62a845c38ba515da2a8c19187e10a862f42550c2010b0e162416b8baf095e111c5df8baa93b726ec2c28201078a1fac2ed8bb6937716142d2860b04020f1443a8ba90fd226ec4ed45858402182c1bf85870b122a845cf8bbb15462e945d18bad172e0b5c2c24bbb973e182c5d787e1137a2f1a5d7c2d70bb62c925cfcaa10402182c1bf858710ce275c3f4884910422a8c2148a2310be032434185f512f92b9e2ec89f68c172cbc30549bb937623e2550c9bd173d182e2928201174a275c2ed89a11731140601f804308510e4e2af808084030f1407883930a36169c22584ad040201845b142018726140428d85a70896111c21783c50402157412e8ae716b60bbc4308bcf05820b8c595893f0ec108061c985010a36169c2258447085e0f1430585651542080405c8b4f17922c925a7c2c1059a034c1898b4f0686171c296824f128a00340ff4201878a146c2d38393088e182c5508201108d2a8628d8565072614042d3844b095a161c38d886710921ed441089db0172288c1608683128a18e41a585711332023c457460b8c1621d2280c3c501e214044e7c0611315140628d8393078a161c57f8447089612b44e78ae71542156c28082ee9543212c4d4886115421eda573c8750e360bba4e7caff0a360e4c22584ad088e104c5738baf05ae273a5d7c7e910e2177441c4b9f878a2e7643a87eb16ef17644394b738bb2211a573c9db0b0e2c9457387dd15421e7a573c9db15ce27da592cbbb10312b9e2ec89db8b0e162443388490b0a20823e0c95110bd0e4e1e280f10f8201841c9898a8f830f1407885870b12146c2d3842f0f820e4c2b28b2511762e745ea80b915ce29144ed863708ea17cc5d78a23173d2b9e28d85a705821efc48a8b7715cd0e4e28d871f138614140ec839311a20cfc14d47c18a3603c43e08565071e2c9445d8b810bb22e4a45dc51b0b4e2d5c45d4b258a36169c38d83e1117722ec5b988788f83146c2d383c510ea270c3f585db10f2245443047bf86660b043e087bf16490e3e289855b138e18342d385c506fa0e3c22884a90a2a15e41d483b10a9614041234bd7830e193a592c2c1059a0b8c0698b2506260ae42e48131025612a25eac83f0b461ea25e9c8471797175c4244ba797522f2c5d34bd18fd22f2c3ee4bcf878a21d45e5884a979b2eb44eb8bcb81722f2623a89da978f1f9c5e2c5d70fd1298e160871f0fd621d4437846705c616843b087b7091f123c5314bc390de21a44258bc19146237451147bf91ca2d5c3df47c18e36) (ReplayFast.packedGroup 6 0x19415a8a1a977f176c3d640378a8e160201ac03514a600da22dc5d110e10c0622d82010601173e2ed885886030c042e74bb7838e225c3d04baf8a46092c4834b99805e0d523edc26501a500ee3ed845b04020c0419985bf0075173e2e788488ba71154272403b89ca2b0c2e98846807300ec01c84f495e314fc2714a4190aa038c3a14445888a0dfa4ebc0bb05aa222a1b2c3650a722bc22a7c3f70a9d00861d480208bab1434520448b8baa122a1d6c59f0759161e21889d68a9f161c2a7402180ee0082061c59f0185138610084e095d7168c5754af996ae2e6255bc433156d054617581508837167c20d46b386a61aca1d6c50d0759202e0fd8af88c77080431d42698402202a057c269015d2b060018ac0970f00345c346218b461882526c20114992b462cf8ad08d030b343404aaf84022aba5d4c2eb175d114e0ce84529703167c5d4439f80b20e7a1aec59f06b9233617588cc966f111c4de4a138336284a3d0c2010f4125ce02a81ea912b05e405980fe8b630ccc44a445b8b9e1e62212c433111622c44b943018602173c433430197022edc5618b37095e173c3a18bbf07ee10d43cc80b9179221b425687b50602098c2d880d11326154c57584250c7a134422d4bc997021e645df83f715861d0c59b84af099e2f243da830104c616c45754bc995861d0c3cc80b9177e10d44d1882113970fdc4b986790e6b0dd434289cb0e6912b629089a3095916c613183010b62154a22dc88908b516c613180b9086a03444c984250c7a22242d84b9f82ee2e7a5e3c26314892f0e2198972977f12bc41c89bc93eb12144fa42b5856a051a26fc4df081d2eee31c85ff01a52ee60c3814c82a307ec0a8814b00d604b435d4baf890a121c46641298a46092c30c81d503d9039607281288c33148c125861901012cde1998baf01e2001c2e98b36976f173c2e98870976315bc4334baf8ba6173c5c08baf08aa0f625d7c0070e8111a6090846895e32bc42074bad8702230a5d5c055023d1cd635589970e69114e22989ee9187148c4614ba987ee10cc5994ad18a1a2b425d3c53711452e9606d829c97470efc0184b9f82fa18021d0c44b0a3e0e825cdc26b01a52e66358824b03d52e062ea8b80972f0fe41fd8126970b0d942084b6f8a3607640f645b18b1a16c422d434d86a20d343f8896b0e59139633a84e4953f122c43040af815e2a7c53c494791c2246246bc51b128d19d646b8b8481870dd428684cf0c0619d435680c296db133c45448d78baa235a545c6d10d4619f456a8408839f06940e748ff817a0d9c47f8a8a95ff02f41b38a8b11621042545c0bd151529e60578a788fdf090c4ff420d828e052c036820d0fde1222547c51106be2a3c1c44a49815e2922485c679081123360968a6100210e76466802f0739235e2e687e8882b02ec445415b8ee60d7c3b540d98386194a04fca3310d10256485828515fe03643f287d30dee1e043f187dd012a011402d837f0fae25fc04f87de812b240c57f80950fbe1f743f187e516de1f5c51981b5037623cc3b440d992162bfc14285d50ff21c243c8885910b6235c4268b6d008a016c40c8841013f0dd428680f107ee10cc1af8a33071606e40de86650cce1a1444489e1082a10340ad809f01b12db648585d50f2221045b6890310312db657f88d7109a216442d8a33036a06ec3b88b6d11e7148447948d792fe025402d837e812b038c4bf811d16fe0dfc46b842700ee025404b84ab03ea27241d4802f06e12e4e2908b92883724dc20d4b93849607ca08dc03d0235106e20d837510290e7e291839e972317443ae439f87da0e7a5c6c68312f5242e48584e589ca21825c3c1c103d6090c12880809217242c5c2c7e11703173c42f4ab787ee0d7c55b898696db174c42e41298252029a34dc0bf0d35242e22b844f138610bc48580c9007e037c08885d50fca1f7c3eb8b6f0fba12441ba8521049624dc0f98689038e1a745b6490b88ae113c4e1842f0baa1f943ef87d70fba0dd448586890d3a0a7c0e38b6d8e6a1f8a5b4c5d1108d2d3e3c782d50ea92c962e880149603030405f86c69583014c0608ac095df01540c781169583045c552c18316d9161650c858505312906267835f1582139a4cac87f1112265201bc0370076106a09ac13502d2051a4ebc4770176281a485c49115b123e601b803b13c21c1245dc8f90f320b6c3b148ad92161dfc1628762912b2a941b587988f7f02fc06086c282ab02fc06086ae81430554050465d82d605940a3459b9046166c40b40898632255c4e2404b8716022402543d587aa17222ccc05303d5004e3bc82ed0ebd00260048013170915de1ed838887ab129c0404395833627e414e439183b22b840f9438f83360624040420187aa08041c783950b3215dc22a8ae3033e19745c7849f1546132c1c8837e8cbb067c5718319112a28b22bbc3d50b3208041c783950aee113c5c78b990632113c5c7829d13ae00fc08780df0bae0d244a08b9a8aef1664100838f072a169c2bb8bb11752175c2908b908aef0c645ab829d11ca0a6c2e480e301be08ec25480810762066c2b3857706911666100838f072a2da432e8319123a08041c7865d16d20e5439d8aef0402169c3a185d70a421d021caca4114c6166422780e30b4e2d5c14e897f13f20e541bf438f8f7e2c0428d838e8983))) (q (ReplayFast.packedGroup 6 0x11441f584cc873f0d645b5886d176220821c3c2ab0402172424682ff92de2ac217ec001008e1ed417b885504b20cd44a84159887e10d412c404785f60aac00082f7070a096421f82fb05562f1c31b861105ee00041c2825912fa0a240658263136e05fc42a85f30c5e1aac17f82fd106e1c6405c820112a229944de81b70b8e112c252854d0ab2156c410882710da011c02483b511c617b43318158870b2f1c3178685112e0dde1318a3a86d31f1c17c87ac846f14b411b856685f700043cc427187f2102a12cc855123a217a0a8c5dd0f210006000833304b20854180800102a21edc17b879b0bb6218405c84ad13460a6c43788691046071c5684151860200043cd82010666262c05c83f7086a05442ed89a910761c7417e8263178e03444df862f0c6e11c434286110d9203fc24c817d0d290966000830110ae0c0400085db10c20ccc59b821482bb0f8c2c085310a8e0efc3bd8a9b0376208c01ac35f15aa288a00dc0f100c1000600082f704b20fdc21a815d04020aac2ed80b905ae20ac3848151006a16bc17d85ff04ca2f743178637137e1a142f9847108fa232c2ec885d0b92171c246855b126e2b6442d80cd06ea13541388a7102fa006a01ac00102ba176c3e380350556096421a83f708260bdc2e3834f81e219cc48880c9014a2ae440182b90eae0bac4ec42598bb209621a6c069102623ac1de87fe84b3000401a85db109a0bdc19a89f6806f0f9c12c8036866b1484151caed0b4d057600085db0f210076032804f1026070c5d18966800300d417b833b0bb20cd405c82ab04021724246830b07ee10d455880c9069a0bdc01a833505ae176418582ab0b92123410080b9067610d41fb8ab1019a03c400e815102ba2474142830105462fa434686870c7222244ae8a450bfe000420642a385ee00d419a82d70bb20c2c15585c9091a080405c833b086a0fdc55880cd019205440ae84a306020a8c2d785ff04ca2f743178637136a26fc00d86850be611c423e86b315b21034471838506d10a8e14282f701a625541518083143208ce1198080869b0bec48880d28617171c2e4891d161e03c442985590a42150c2d389a1109e12e440b829d02920d7c0648aa90ea9099e1e78be8803b08041a78ac906990006133830b003a0004328415d886a104c47c8a5314bd05460ae815086b32dac5bd415382a618c219ccbc3158e2e020a4c5c90946247429085a7143212fc1c9829d00ce029452b8148866b0bdc2ec879700a32c3c376891d0b92171c1c9878f091a156c2ac84350f2a0e04523859f00a21d24059847f15960dd43c382c788a20e7a028c91d0f1e1bb41c98487032e2a343c38b810d0e1a84028853111461e4a028c6ed17dd00d619980f10aae0bdc01a82c705f21df45df82650bb21ecc5f283f7067100d619b85d9006a2efc17f82fd066603c42ab82f713ee176c19d85c90b8e1e44385854d0ab2157c2ad8263178e216c31788970d0a28ec42684a5094e0f2404083e701060cd421784411032147c02882dd00b22d9c1d043358e1220ac2f68663178e18dc308862f0d56098c05c8201136a03fc14480cb02b2164426b801b1405056627b84f1070e0dda01ac5d9006905460a98159156100d60698151006a163c2c1858d0b5616b45fb833301e2155c17b85c90b8e2c3c24684a30ab20ce419a83b5148e0d5c19d80b9086a2fc219cc91d0b8e156c1c085590b921234587877d17ca1afc3d88a45086a0f8c31786370d0a17cc5c0896b0f460d64228851f07310cd617b85c9091a247419980f10aae0bf417f8ac517da0cd4364868d0c7219145e389610f122f8a19ac82917cd00d60698151006a2fda113c0b9178e10d4102c0d10c2d00d617b80d3123a054419980f10aae17242e3848d0ab60e041028035085e110421a8be5102e2b145fc420585ee171c2ac85c909462c3c19c833301e2155c11382fd0efa1bc435f83e3040a0b7612588a0840b14c42a387650f5e06ec102895c806b0bdc069891d0b8e156c5c785c9091a0cec0a8833301e2155c18080350efa1e9437786f117ca02e41c983f71562020c5c5403585ee24742e3855b171e15642e484a3091a2c3c19980f10aae0bfc5f9839307de020c36b8b8f17e6092c29089390a6216f4238847d08fe0b741fb80d10d9200d45588687017202b405b87890f061e544718a950c010b763c783570eaa02e413183c7032e227c4da4151866603c42ab82f7066a0b7416d82d70f2e1bb43a4877d123a0e4c0cb81b70f1e171c587848d07ee10d406885a30ab2291c558848702a12fe61cf839297ef0ccc078855705ee1e5c3d9891d017206dc429888b091a2fd631786850d912b160058003001a1bb435780b90d922b144454bf38016000c00686ed0d5e02e41fb8bf181a22ac25f7c5c909460e4c125852112712fb604183928daf1b5c31c86cb0d0a1b245e3878e97d7061c243889a97d30f3456c8828872717242e384a3072528261258a0897cf1fd438288bc97cb24743d54be38f0622f20a8c0a901721d240a8876297c31acc2734bdf87de1ffa5edc2dd17b52f761328ab5114d2f6e16a8798952b2a543014a7388e229ca5ecc00b00061b024cdc28d051e072c0e4899a97a7164c2744bd18bb621025e7c791179b176c3cc4bbd87ee2ef42ff4bc984d6264a4c4c98905052ee60368bb8856b) (q (ReplayFast.packedGroup 6 0x4401188670172080442a871b07ee10d407b885f02fe0e1c19189f101a617fc1328bbd05fa18bc31b89b7104212cc34285f3008a147c1f68ad911960dcc1cd40f78e3621543318233070221b407b832301a62ef4163882081ef10d41fb80b9070e2c3c2e485c702e605e424685590ebe0ce44138487151a2082011c7b50c422152008c01115ce0044021802306b203da0a4c6b30ce20336066866106f2278207bc0ed002e10341fb80b904022dac07b832301a62ef448984f681ef2cc421a820101e217242e3829d091a159c06480a50a5a24dc4018bbb0d1903b62ec88648047004400b84d68023010c2ed80b90402005c0008011164218c4426882b0e120fdc2e780230646034c2ff8265177a13dc17e862f11fe2064267847108fa1a14359851f10b603344f189c68047010c00885cf0bb6005c42683f7000218c459080b90402171c2ad885b099e13dc1a780d28023010c05c8201002e008c07b8233070206ac1fb80110646034c5de84f7099e1c4c40e82c70cc5004600b80f70b8e15642e484a3091a2c3c21a83f70172080407889bd16d60a7425c80c901da2ae449b80110d0e05244448bc30ea106ae119856d0e0e0c2c331832b06460fbc06986bf035508ce28b891515e906ae428870705ba2dac29888a3102d03de05c8201002e000442787fd105e1c3c1fb84350cc603dc19180d30b5e17fc13284f705fa18bc235847108fe11f432386850eb20abc0cb81ab0a520f1c44d8671103612345c084d881ef005c427843507ee2c3c2e38559163e172407889bd053a12e4064814915721d62011c043002e0004137839300460fdc31086f101ee156c289860d09fe220411940f78de202e410083810932133c27b80d3064e24841f786f105ba14c45e082c70f45008e00b80010f562f1c31788970f42071c011855b147d008e00b87ab178e220c32c8001155e09bc1c98381093214841f1842f088203dc40b833d07d20e64461823f0c66008a1f1c017000214842b688290fea1c145e388830cb218bc44b87a10396072431b85f3155e033c0658707010e08fc1258253067a0c9c3b78179173e034c36d8615172e0faa1c9c0b90b92171c246855b070212641f1862106721bc43d182c707250f8e2e3855b0932133c58785590b060f8c2e484a304021eac41487070fea2f1c13183930c5e18d40418897111a0b744cd8531037a0d9c274426f909e18843d740438f3213545e780170dda010c28b860d06fa0fa4125851480871e4c00b878f086a0144376800106021e5402180b30e9209bc3be866306560fbc2cf83f70dda0b745b585310f0e228c1e4c7350d3d09be257815701a609b63768921032e0fbc19283270a420b74440852b0b862fac13640438f2a005c3c9878f086a010c3be859f16d6272c3c340438f26005c3c7843500a21e0c3c486ed0dd612bc00083010ca2055c021874901a61234490832514ea2fac0cb826d87ce291a021c5a301a210d41fb80010d92154c558868d0d0e09bc136864511120fac14581cb173d005e02180170f82005c021800107920d6424f8445007e127c2578413107209645ca8aa28793127c3cc87b5155e0e8606489c0841702044908a0a808715b400b800100861e641ec80b90e36217c433842f0b4a112c0bf882105de0d7c4368935099e143432b860f067a041411f804503ea06d454e40438ada111c1ec4017802e2b9c00b849f123a2a8c22389c102da010c2e2823d0102082c27c85a6802f00043d285cf083a005c2e485db0f221fe4415885b040202e42678247019209a43d683230742034c29f85b70bfe099427b862f0c6e0fe41fd86470c220f24217883d16f90f260008895079203fa123c42715b610b200bc41d0b9e129c2ed87910e16216c00b87ad074214c42a08771048e148419a85c30af50e8629083350b4e0c8c22580d30dae206200bc5cf083a176c42d84cf0f220804385870910561fe4253856d00022f1c131862f1106225c36885210496021c5be81ef0802020404183ed0d2a01644cd83a1002e2d9a200c55f0b8e15ec1928531169907be2dc84011151021e5e38635111a18bc44b8263099e0804000808702fa266c0de836715fe16ec274408780022f1c31788970f42072c0e388830cb218d44468aaf019e098c26780b9040226d419e8045010e07bc4cd862b036a0d9c2a084e8883b144c2ad841d0b4d1e9653f8aa313460dfa318c6310f59126624c88508c6318c43c8479d8bb621b2377c0b316191b5e45186bf911e17fa34ac3ed12851a4646c808f03e5198e4f88392888b10b422284268ca30fdc0688ab88c631884426461b8ee2206442c85ed837613aa2f3c4731709160e35f86210a85155e13182650f3913de2d78bdc89e312345c044d791de000426a8621081913562ec879689331e5431087b0808f127c20989b1123a253c193804682af168c0ab435386460a6a0abc5af086a0fdc20980d104d60a3c2a98aeb0c7a190c1e783530c92222434582af056223e40ab440d8bb2214a1f5c7d514d10f9e242889a879305dc30d415788c2055c29481ab09321a443ea85e686af127c0c389ee869b2ea40a64337890e1fda023c55906ad00061808001008e21d217ec265137d0bee0dd885882b32b4440f401d869a04f400e4047866e0bdc000815905f602e402387b505fa0fdc19d8386878f) (ReplayFast.packedGroup 6 0x1ac0e18251124e013c50d83bf0f09008e00088490666040c4e780230bb60004043883f0086040c10087f10e022094078884106b22dac4228815108614341ba84cf01fa05e40bb817d0ea605fc06985af04ca229c27b862f0c6a0ffc1fe86470d5622341ae84ef06c608ac30086150bc2049c0d4417f864624441758bb481fb0004043883f10822dac40a884306b2211408180fd01a6099445389b30c5e0324355899706b903f621d8201064624442e480c9091a26cc2ca8ab0810f00045e8835915462dac1bf402380020ccc4248103139e1ea40d5883f010e05fc21c8022810f010c000884902061ea419989cf035620fc0688a4d01a6222c3178897065e0bdc31b8611108206dc2e384a3010e008c07e842f087601142ec8815108e156c5d64087800205cc0bc875305d607ec44886b70006070c03587ef118209445ef80868357000408185db0f52210424f81b7074209a2081c0010f19019e30b888a808f118c23084168087000442480430206141442287530eda0b6442180670f1a02c40dd82830c6a22345a28047108d065e0ec8adc82a314943b54103820600042ec88488207000442480430bb600043b6884900021d4c3d482db0f1a211c058888b0c5e225c131800102a2040c4c982f70b8e156c4224103820621040aeca7f107d0546058888b0c6e18441318179000213b4081841301a20e044dc80ff13660114217881511862102081c841107e127c12381b7019209a207bc37f10822a8c41f4043808603a6000876c808700040218067909215044214043808600044248843008e00045b9404780021e340dd8bd116ae1e3410085210b4e0d645b586631102111c42288150a9a20fc267850d06ea27940994043808600045d94043808605cc000804701a622b43d48001108200043b68001109216bc13582f900021e344218541113a18bc44188970da2264c2de883f08d628aa023c001109200043d480010eda00040b9833b108200042ec878d04c600044238843113a18bc44b8993107e127c19b804680b31504028c1bb0265010e000876d0f52210400088490f1a17641008263108e010c421889d0c5e225c1478993019220fc24f8a7f048d010e00082f7036e24742e38b0f091a128c41f855f0ab2156c06888c10e5e21140cb825f090e019c54b8a8d075e10bc20d804502061a32011c83f003708144454011837a2a02000c3010002004419989a90f35000600d8000803b02040c38251056900060118799017200445ed875f10ce1c6c45d85b10582000400e87b504c6010c42a83f7086a03444c985530c7618f4246817f1112217c5118a830b922084235832508a22f5a021c0230f32004416085b111762f6c3af801d0f6a098c05c820110ce1c6c40488370002010c292844b00a20c9449081ef01060164106885f036a0e7421f899906f618bc31b863510da225c2f9888d13360f641b3850b12e9014638d8a6b056e0ae40e181f90256083404040438826008c3cc8011058216c445d8bdb0ebe00743da80b90e36000441084410086248412880e90f8207ec38d849f1362021c02886c281d307ec38d856d166e148442f803707b205fc177863b105a0dfc064815d0d85010e0118011058216c445d8bdb0ebe29ac15b8259045e070c0fe8b89104d008e0088bdb05ae1d2445d85b1058206ac1918011117616c416b86ed05822f6c3a481ab124209440328327064a07ec3be802309aa14941f6893b141207743484023802222ec2d882d70dda0b045ed8749035624841288065064a008c3cb815103f61bb40c380870d7604b41a6402381ee0df400882d70f0e1e3c068879317b61d243c186eb1176080c2d880430a2e1e443ca84750046143455980e9015a02dc0e481be835707ec3768891056e08bc15c86bb03f207f4523812b00d6020412888eb077a0efc3ff813d009d03de00888bb0b622f6c16b874903f61bb416080f70355083602c825103e907be22583568357004416b8bdb0e9222ec2d882c109aa07ec376852104a6010c0d58921006e07bc0e186bb025a233415e84a50cbe083c2ad8581048e025c051820c83df148437681ab124200dc0328253043e286c2a28a470cbe156c1d98b04835707ec44882b7045e1aec0fe8a470386254a00ec71b06461b3c190822f142e29ac15c801d104d057621684a5119903de19186cf0642285c448822f0572291c00e86ba810f070c03587ef030e085c10f81fd0a920ef424387ff0992128c0404051825a2ea444888cd064a2ee2027c04f038600c2021c26d00a1008e33d8a8280230c04199801113160c040088333173a0c040088a9f004600441808b3710ae21a421a879b0172080425689a310de272c41140238602004454f8011060200043db879b0c42215c55780c91382128424d8875088e10a44348bc70c5e225c3d081c711061b4431a888d0c6e17cc065826301720804406871f10761c74290824b008621bc1bf8023099e07241f481ef0b0215fc298852b0b7a1a642c685ab0b5a0ed42078367110d010e38f824b0aba2844040869907de05742c0808f07861332011c30100221c7c00087b70f36188442b8aaf01922704250824b0a4221d4434856d101a20ec38e808710dd004600d8010802f19941c54011802203dc3e08011002e215407b88710002010c01180b9073d03de00080170086))))) (q (q (q (ReplayFast.packedGroup 6 0x8443ce87e504ba15b42578713056a03fc18580e70642020455d856b075614ac56943218fca0974073856d056a03fc04b85810a5615ac18c85a7066a1162185c56d07ad0ad6389893f07ae2752108c79d0fca097438988b910de2d2c257879d0fca008c45c886f04ba28b457b831915761c4c09481a30d2a084c04383350952172202bc3ed00f2148c2bf8b230d29008e3ce87e504ba1c4c185831913f20c5418b802300aa0ad440e852304b6015c5d7821106950ad62b683d7056a1d6c3ca879d0fca0c2c18687cb0596099438989f900aa0c6418a802304ba218c2b6820d03e60a5c08b80a9050218dc2f9897b10890c2e3ce87e50ada0f5c12042118422009c0e242b58ada0f5c3ce87e504ba1c4c15a88d3120e07cc18589f9052e284c560869a86171e743f2825d05fb06441a442b58f3a1f9412e81910e26015415a421d85d20c3441a4175927e040c0fc813f043903fe03c807f0345033e067817501fd083e24f8713033e114c58e84cb12121bd41dd820f07890be65b5881d00e301c4521424d849a0d0a16cc34b068a0c5c4f942c783a225cc4e242bd81b62bbc4e242bb85d6040c0a6401d8602007443742b593f20d22154c25d0ae617e44ab83490102067c13fc115039f24b407341a984ba241c0f981dd125a08e4073834882a71a1c217820111f2099c2d2845506fa199c3568819109a0fdc0a9885b06ba14341ba85d5038e0e2c0da8aac82a710bc1fb84090cfa1b4433f888d0d0618e433c84550e1608042d286dd0c7a270c27e85030f5a153411d81c704c6054c42e81a90a2e0e3c12e886116560d242d482c105ee22a42de85c1052a137426d853f092a035414080bd17c1054e204867d0da219fc44688190e1614dc039861b0b1616f434b82c1071e248a0a4c455085e22240a48841130221320a4c4550292175c423823703510526350888906fa10bc204859107ee205c5a8851710a601ce29b851109c5013626884cf029100a601483c106e1006606880b904c6080433c8683112e1a1431c85f5065e0a444f0827f020203fc0a9822900320214026807306ea188c0e7426f840209942d988a881bb0374214426d86322e9212cc34b0686066c46f42419432169c14e810f01be25041a4423f8a3e23da07ac6a10c060d8c1ff83fd092603d45784237908e088e481825d0a422b0c40a8b5b0b4e1eec1118b59107e08dc5a3857f0af60fcc2988b7900aa071c0fa81b50426210c2a5823f1296211211fc35d113204ca11bcac3108208cc290825d16b62d242ad838f0ae60d22119ca55109108be5a380e70afe0d2435a83f284470d0c1a5838f047a039a107c5c90ac612ec327420b8aae09ea0f7c98d037f223c08d41b780020074425418787ee14dc100835f09d610cc34f86a90d4e1ba445486390be611f423884d109a60a0453c8a4e82ff1f9c37c85210b4e10bc0c3820b089e111c3eb87dd0e561f843f187e90f0202e41af847502fe25c4177867f0fca19a4446850d099e228c27385310a820834462804503dd061e3f385210b4e10bc3ef81b70fae0df43c08201037e1cac0c388790fba1f8c3f280b9139506fe3c081b70fae1f9c29085a7085e11540d487dd0fc21f941fb87e906ea1f8c23a835f0a1a10242ea867f041a19a430541878fbe1e043cf81b70fae1f9c29085a701e22c243ee8459017212bc3f1818712b206fa0dbc7e70a42169c21789a311ee1cac00387810fba1f84100817f01721fa432a86790d0606dc3428639091a229c49b86c90f720324488879e841b06d40dd88c503e9082e3f382058a3e2c4a0fbc5af03c907be260858082d70bac0b5818f13a200dc03284890262051a0b5c921041617240b582b8837f098c100835f088202e437b87d907ee2f0c0688a910cf21a0c02488970bea0cbc14880ff02a608a40c041b78cf21a0c44b8639036e1ee445387e8836f172417b83230a5d06ae52d8bc28353148427285a716b2145a0d3c8e10501061e22a8451088e001c3eb84250fbd05fe33a87ea82fb113c2d385130a3e29b20bcc0f102ef018400e415d856e08dc2e3414f87da15fa093c1f103e6094c0e2411b84ca06ec164827a82070bac49f81f9057503f60598a4a81f30c0442580010e8903de2e587e8810f0ea41d8854a80e323745e1404f83a22e1a023c0ef1425010e01f811a804706741c784e4803b010c00080f11092008c00e878d16061d4c02383290656230403a85db0bb2210442381870a4222041f780370b86156426484850e5d011e00080430bb617644208847161e24942908047006e171c2ac872e808f2cc4460401d804602a400088490fe21c040218203066603c43d48087107e2f540688103139e2c0c05a80ab04c61d4c00e80d30b5e0be4197863d0c8621fc324868b12320abc15881a7009e05dc07c80470bc5013e17c832f0c7a21fc48c82630b5e192415781a70bca18942f0862d05620aa42ec822303ee09041d180710bc50076000884902060ccc4e782eb000220fc07b832f0c7a176c43f8841123206d40278325064e007403a88c0809f013c2e440f785d607ec17b81b711221adc035804f01ee197425440f7943e053a027c1fb05d6224435b81c300d61fbc58784a3009e2302043c0010046212402180f102062c0c3a984130bb617644208847088e1484129815d01ee28941f489f4809f) (q (ReplayFast.packedGroup 6 0xdde00087e110c208042d3842f089621341fb89fb0f5a2d741bb44b38e7612dc4ae4397909a14dc27484e300e606d40dd85090a1620641cb877108960dec211825b049e05bc0f681d700e912b653c80bd0d65129e1ba859f13c20db4451425986661ddc46282ed08c1062611782590312103216cc2370e81000e00182d8849b000c126410f8006043a09ec003027908be001822e891f000c24741a9800606a2073c00301cd03fe00180fe81d7000c0754175800605d215dc0030575052600181488207000c081416b800605aa252c0031549126e0018b9884b3000c12c42dd80060b7224cc0030c3104a600181288927000c5c94489800627aa1c7c003071d118e0018aa0878b000c1e2439180060e421d3c003074d118600184f282bf000c0af445380062b82226c00312bd0bbe00182ee888b000c4d24439800615c2216c00311a110760018b4a8837000c4a243a180060e8220bc003127d092e001824a881b000c369435580060d52200c0030fe50fae00189f887d3000c4f843e7800624821a7c00312110cb600188a485d7000c4ee42a9800619b20a0c0031281020600185f680fb000c46f407b80060d3a03ac003010100fe00189f28043000c17583bb078601ac09581410da6287410f887d03f20084040403d8f3e1d2c3d387b28047148c1f6832c801711fc05d82e300160a0431b88830be61b44006c99f0b79002e2c785950d89000e0068003001600fc01186c70067175c3614023801a002c001803d08aa1b0403a807d00f62304228851d088e1abc1fb842f00461bfc01986bb054e00645118692807b00fc00680030016140401e86ae842713b410940ff89da03fa02bc4ed00ad052627682a8803b052400e415d89da0572123c4ed048d065e0cb801c87c7252c00e43d796de00721eac8d700390f1e459801c878b27f400e43c189da298a0edc1db00390e461c8801c876b2dec00e43b3947e0072177c2ef00390ebe282801c874713b456d43a1927600721cfc87900390e6e306801c8733145c00e439794f600721cac61f00390e4e2ae801c8717159400e4387929200721c0c9c700390dfe51a801c86f723b400e41d783ae00720e9c1d300390de61bd801c86b313ec00e43578ac200720ecc1d900390d3e2768572869b146c00e433d8a32007219dc4ed07650cde276856683bb13b40ee43358a060072193c4fd00390c962ad801c863f13b41c042f989da15aa15fc4ed06fd010e43d801c8083144c00e403f80821c5a01ec00d0016000c35b803d007e010c37c88e716d6169c5ec86fd0a360074387856f01721bb2021c00d0016000c35b803d007e0004372811d0086064c06241278626171a020c041007a00340018521024d09c62388270841f0b2c20a41ff857e0b9c0ff402396ae1bc200ec2f90eea008c42d801d063e1f9449482ed10da1d6c107847f1089083e011885b003a11544de8863063e1f9417c87750046216c00e892910da0b9c3e585af0f2a0994176875b058221ac10785370b7a1b4433e884501760fdc34084df09c10be600e802310b60be42248413137a083a17cc79510c606ec17c884501761d6c054802310b6007418f87e5033e214443682e1064e046408f809105d21f2c13285af003a008c42d8ae30a121e5441888010e220c941eb818710390c9e00e802308aa216a17cc8450046216c3ca886303760c9c43582f9041f21ac00e831f0fca008c42d845510a221b42e5886f1546083c1bf4327803a008c561885a864b240c00e431f8046216c00e8ac30a0e21b2109c23d0ad50076192873f0046216c3ca871310da00743f28b6b103a084c19b875b108a0cd423f87cb064e1a0c33e86390da229145e3895d0b1e1ec42de830d063e218c2f78537037623141a443378e7e0c9400e87e50e260e9c3e58845066b21b439f8325003a1f94109802310b62dac40e87950172177c31b86350be62234431835f14462f0c2c8885100e6111c5c1432788821e5405c841106be218a109c7950e260b8c16682130eb50c96003806110d621bc2e5886c849b016c07183950499084e1d387ca8047008c109886a8643070c3f7430b8bd20c2c45e410f871e043c46a430b8022299a15ac0110ce1093622689ec827b04f4081422f86960d1412a88de8427175c436421184ca0b3413d41a985d2039c0ca893f11be0932073c3450696098446f40238f3a1f9425787130046039c16080ff84ba14842d38b2b068603fc0b1890911be020411c823d172615fc1cb822e81cf008c3ce87e504ba15b4257871307ae039c1a481a90ae622e443741a98f3a1f9412e84af004615b41eb80e706920bdc2d3873f0352112c24c88448353001c39f879500461ec41318863103a21b4422847501722dd44b840e78b4e10bc3d8825d0e2605cc07f821104261cfc00382b50352039c02e823b14010ad63ca844b10a2089c42242138b4e240c08a81a8842305cc3ca8713127e0e3c040875b0e7e001c0b281610162006c123885081ff01e403b808f16822e4a075c90907a9008e2b683d70f3a1f9412e80ff06920c545168211004612bc15a80eb095e1e74431802304221f9412e80ff145a0d241a582b50f2a0c343e5871313f21cfc04981f504261dd4422886d01722cf215ac7e5062e0c5438989f904ba16042bd8b790ad60a5c1d884ab0b4e091c22c40ff8046) (ReplayFast.packedGroup 6 0x10bc05d885f08fe216402e85a70b1616342928521103221741af840f11ba01ca07fc35f081e1644039405d90be169c1a685250a42206442c885d06be133c29b80730c26232201dc85f00761f8402e875701fe1f1c3c8885902ee20640c4842f0b4e0d342908841099e217405d835f08660e5c44788a6831305dc40c88590f2203fc3e3805d0eae217c420847f01760d7c20888b1114d05de07f87c70f22099402e875710be0b4429285a7108210bc225827081ff03fc3c8416b86260d0a07fc0ff00761f8401a82e7049e2d4a07fc0ff10be01743ab82e3040200ec3f0803505ce093c3d6826302d61cec058888b0c5e225c0bb8077011e0d0c17b8313051a071c2498b0a82ef00ec3f0803505ce093c03e834282d700ec3f0803502bb0b9c0c440ff80761f8401a82e71245017601a803b0fc2093c176805d0f8e0d2c01a81fb05da105c081812d027e0c84363405d80761f8401a82ed089a00ec3f0803505da10b43d6826b049e217c17b8791040201740da82110c5e225c14681c708c20d2c4308417047a2c1c07f83b280bb05ac01d87e1006a0bb40ae824f042e01ac032834b082e08e40f681eb0a4a01720b5c03b0fc200d4176824f046a105c1a5415d806a00ec3f082ed049e1f3209ac005018201ac09a41138646057201dc85f15ce1e4401d8858814f036c488403b84020ccc0bb873b09ca217c16b8521047e169c3dd8819108210bc177884d06be0fdc267850d007606d427389470d3e1cd43d6403b82ee1cec19984e50a42169c01d885f05ae00d4479836902261eb40b5826304e900ee0bb873b006a029c01d879110c208041bf819711e6094c290805b03da169c3dd8819038e21645ac884d070209fc54c835c86ff05dc39d80a7007621841bbc03510be2b9c1b4c8f305f701544e2427f8f8e1eb41b483d2814f1f1c0bb873b0b621e441328197014e09d63ab885f0a42169c3dd8841085e09c642683f7030d029e42f81770e7616c43e385af006a06d43c882110c5e191c44b826504020ccc27281c303821b1c05f82bd0f5a0da414782b101920484053419795ce217a0b6c12b00e904ce0cd8baa812b097458a8148806b00d43c8405182820e82026c197078a016c1be4035809a00d43d6885f04021dc4028885d02fa0bec11f8859108221341be88190a8210cc1fb809510c20e641e48132812b0bec420885f10b215040be884d047e2064219800b0eae0fdc10085bf0b5202540d487c704ca0ed40b4c4cf152604ca028c0350f5a013448188190ada217c1008b0b0d2e210426b869f0d0a210418c829d12d21724064884d091a10cc49b404d806a1eb442f877105c21cec0268169120221640dd805108a625744204169885e1dc401a804d10ba1cec3d6885f05c221640dd81691032014442084b901720d7c4ae86a70afa17cc13a405190ba206442f853d0c6a223402883b482d306ec42f82e1108212e444784b2809b1eb439d8169137a148417d885f05c2080441587f90e1221642a0816d0706112c420884d0172000400584b307ee1f843ab862f0c6e06a444b86850be61f1c1bb827111960edc1378367009905b642f88590a820bec39d82e11032001c1da8841127a04ca0b4c42f137900d63b8803502da05a20e7c4cf0731061e05d847f137d05b60b682f70a42240c2d38187054a1f8412e85f912ae0d2413f8074830f05b429087bb109a2104481881910be0b840c3842510b1061e0b685210f7621342d3884107ee10bc481881904c6217c415870910b215040dd889d06be18dc31a85f3111a102453984e908fa12b20b6c73b05ee217c17088590a8206ec153885f02ee14843f0825d0b4e0d2421781731082089c05c800b109a26243ab844b008a073c20b416984c6217c3b8885d02d21cec1538859113a18d444684b9108105a642f885d0bb205b43b840358ee200d415282a70e7605a40b6c8590376217c42e853d0fc2098c170820102da133c5a286a90d46223431c86d10afa210405d8757074e1f1c2d78597080e16f20b6c85f10ba14f43f0826305c20d3442085a710be20ac3fc8709085e113c22b800b109a20643ab8511074e061c2d787c682d30a9c39d82a50fc215b411b8859054a1f84153873b047e148417d87bb109a0fdc2d3842f10320df412e8263050a217c2a0800b0eae06441d383490f8e16bc06183d507262c041cc833102da05a456080a70d8d00d63b8826309fe13f431a888d10be21642a081bb006a2d0c099885d103214842d3890308961cec197884c806b21640dd885f0a82098c100828f0f4213f431a888d0c6e17cc0e380c9069a140439d832f109a0dfc4208035103114062d38b59066913f642f82e109f913fe131885f0ee20b8431e887f09fb221442c420988021034104812b057513ee1af86b889f310bc2278a07109913ce003845380c22c2a0bbc0f1060205dc43042b9807e0d22045c1d10ce6114c18a83eb120e0e3c045809313d10ade1c7811c80870764021829f008a2962116c07d0571057e18682b712b6000c5a9822d02bd13b61e384df80aa0faa26dc3eb0691136616f8abe89af21643b8853b0c35135606f8074898309bc34f898c89770b2c140435b88660fdc2d98265040218bc31b8685115217cc5c08409149212541ad44b98e7626340dd82e1040614dc30d833d096618bc44b86850b96))) (q (ReplayFast.packedGroup 6 0x2124171826901a206260c4883e841714842d3825d03120d740d8c26704ea136a0c4c5cd0331032e176848e81031e342b68081046e1cda040c5211092169c217825d169210e4200821d01e2001c065876d01021d4c23d83ef02f6062417b831306321f0c3d48443003618ec298883f019215e41ca85c3048d062603b825d06860d2417380970f860b742988442819703c4003825d169210e403b80830a4221244218401043a080c2a081bb01960d0c1a485c70312025c047855905e60b7424988cf010e06c40028aa68197080438087f105ee0c4c18c87c30f52155c10585af0c5e220c44b86470da20c1414787a1055e16f4065822508f60f420c4c8490802080410e856d0e021fc409b818905da1f0c3b685af04ca09745a484391086105c041841d0a8206ec1a487a905ee08dc39b8007042218bc44188970c8e1b44182828f0f420abc2de80cb044a0f46237847907a1100642489db05c606243a9421d96921144205821d08021db4290844888172d2422885c90b8a111c1a78575010e0684205840f0ea5114622985c9069e0c742284453848601d4228c26705b911265a48203010e111c121814100ea06841338a770afd111e2e48a750b8a0d3c397857503420f0c18b440f862e212423580310a62103c12b81b70e6e1e3405882e3088608bc3e144438b5e1b52207c56d046e001a205c197056a0c5a200c5470a8a1cba11ac23500e90fce10385c887e306dc2d343ef81621e32117c2e7045e0d0c0d0807c844f060c0cc837c82bf057c3ee41818402099413e862f112e0c1425a8993044e22d4181808503010fa61fb8433081501fe13282cb01760a0431b85f30b0e1744429401d803a01fa185c01d0615006600e801881eb007407a43e5803a221a1d0c01d07410f5600e86b287a700742a743d1803a1812050c01d01410c2600e8308830300740c043cf803a22f21e6c01d0ced0f2e00e8670879300742f442918c520a445148728878b1c8c00087688773063403a43b7830620f200ec01d0f110b4618a809705a10ece54785910de50e962cf8734870b0a9c1c243a18b42266a00cc2a70031006e153801a80cf0a9c033418785c6061a1cbc20109ed0e0615289d686ff167c59943778a7617b2113c2a7044d0cbe153832e86d30a9c5e341a3895e068a1aec4af08b10d6e25783f2865b12bc2554321895e12a2018c4cb00610c5e2648030862b131c01842d1898a00c2163c4cd006106760ce803083430684018418b831600c20c6c18d00610ad62428030833f067c018428d897e00c213fc449006109d6261803084e30f94018426787de00c2129c4a10061090e2518030843b12740184207893e00c20f6c4870061064e0c98030836f11540184199888e00c20cbc199006106261968b49082d060e228803082fb01041cc8b590b4d007641b817d069a080400e8733105e169c21788250172060c0188451088e20444148267158e2f0a0c1c5a702fa081c2eb883305de06da00ec82f02fa20941a682011206169c3dd8811085e11541af826700621a1c23a801c82fb20bc0c488370402133c0c188330a6e142c0be86ad12061a8440888a31049060e0c48201158600c4290823f0f7620442b48183104906260c48733106e00c40f6819710222094103c3cf079a080421f847501722b2c5898828832f065c41241ed8a42175c41941b78b9a20ea0cbc031088608040c1882e83131ccc1008825105e2dac4088441030506161d380d283070f441e683cb099e14341af8ad682fb0f341e884ee82ef04c458d4135860206da03fc2b5074901761738401042d00ee1738185082e10344ff4035840e1002018c17700ba1d5c01d803504061e440be80310f5a0a943f0892f15120d2a018c17d00ba1d5c01a807f030604d427281890ce61b1c58081c300a601ac0188369162e07ac0ea84a500ea1ffc1dc83f0831301743ab8035026a139403f818306520fa402a804f0d8e2b0414b891a826b01743ab803500fe060c0be82031512064410e8341026a0fac36381d10cb5060e06d80bf15de0af403a8585062a139203fc17d00ba1d5c01a820300fe060c06f8ac103121b1c58082bd09ca2a24486418981be070446d82c7062e13920bec0350f2200ec128824f0fc2139415289c50f590526128824300e901760bb818909ca052402e83770fc101763c881770312139442f82e3026e05241d780350382070c3638859014e133c4e287c704a216bc132884108fe02ec02e84e110ba0fdc0be884c831305240bb8035049e06241c7810d11aa07040e180db0d8d062642f8791026e05241d78177006a20ac384880f0f8e06240da81c103861b1c06d826d11aa0a7c4308b1903be172c509811d046e02a422b844f08fe274c40c835b1099062601a814902ee062442e85210482137c479418990b200d4127805d1081054e02a84da821b0e3c0ea810d11a905260bb885f0f2205241a6884108fe02ec42c89030b4e1eec40c84f906be22240a9405d8f2202ec42f847f05c605dc02e8537001606d458b881906be144420886e90cfe162c446807282931eb442c803b0f220a943f0817700ba217c26781891206210440c847f01760d7c208867f111a01cc42e85210292169a0c4c79104c6217c0bb805d10c216a44818819161614843dd8841109a02ec27d417789e600ea02ec7911082) (q (ReplayFast.packedGroup 6 0x6d4053878f0f8a099441f835f034e02ec0728754804f027c4e2805500ee009c07188530496233a013c05500ee000c3ef80e310a6092c0fa80270bb62152071c8550bae0fc206cc37d070d033e04f89c5019e07645bc89c8819f0c7c4d340c582aa0af204fc0030fbe0c0442b408b8b8610aa013c25f033a099c01340898f1e1f143aa884f0ede02ec0334027804e1ffa037c7610b9a1d7a033c2650201016e03782c68007000c02d814d102a019c071844f11aa0ada033c05b0006206c02d8003102e0fdc3c3806701b2133c04f80890a3a06b40e088e90ce6022c4f3876b018a0c644bb87bd0982207a044c0d9099e0fdc02d80030f0e036c13688d5120a0224411838f0f7a02fc08e826f0ea206dc33c8586813f036402d80031742019c01581c30112037c01f80c5013e207a062c0df0926148414b8240813f016c00187870ed6208406c84cf0a1626342e5869f10461aac18c82fd0686058c179405b80ce036402d824d0a4a115c18f839c811323541c7811680ff099425d40038006038c46a8089071e075a001c07f01be000c0878111021a036401f8a2d078206dc21780c900ce06d4062809f019e0dd44f0836d0d79043601f8493052e0d22062c003021e01fc06f803f145a06dc0868856813f21a42e8886480070534001819b027d000e00189bd00ce047c054807f01be00fc0da80d901e228b40628857013e212a062c5d102a612444294003823e01fc06f803f025a0c6414b81f30a42019c01580a900fe036c06c80f1000603140a28315091a054c42b884b067221a20a9c13d02a6172c4298339108d054e5208339109104f643281038b96219a03fc8d5071e022408e842f011201fc0db408980ce077c02a83eb053101fe46a838f14de036408b80a900fe0974290801b03e6071c0448103021b173442a410395a21734433407f94de0a7c0e3807f019f2da4425407f8152241406988e901b201fc044c85715a221a203fc0d900ce00ac067808908ee0f04054807f06ea124456540cf83b602fc592408997221d8203fc067036a215c03f878e80cf03640448067019e071c0e8813d02a6047408b80a9021a05d40c581ed02aa20fc3aa81b70206213c43b86ac83db04f4033815303af113c08e418b88ae17c20bac15304ba14840fa410d80ce04f40a9811d021a06da0acc81f108e2b444324153819e019c02a81e309b50436481810d027a033c0e38067000603640a983eb067e015450981f50152148411b815910c9054e09e829c829b015409fc3eb05d504f606781d50279033e0338003019e00fc19f82a0827b037c14b895700e9043604485d10bae21d2033c067021904b61a48adf007d040e42988571462213a080c2c904ed0366276834d072101c605d8070819f07ac0868152814b06740c58074810b071c064821080db1c94166874280cf09241c7405d85820d2c1a2834f0626095458880d280771fac26785910b16164c1a6879b109621d400f83f108ea00ec217845716b2208c19a835f0bae075c2048873071e1a0c33e8b2b0c721b442de854109ba1dec14082ed141d00ee267834d10ea0fc42eb8a84806b07644f34021851208a4058888b0c6e1844067810100ce0214184401f859a0b8c23387d10ec207ec00f83ab076207f4466865300d6070c02e401f85ce00841048035027a007c34c813105760194116401f83f601b40a6812d0256194c0158a1d003e087c0fc83bd013601d201ac02103f6202c081813f025a036401d4021806a0f0c34c802102060b9c59580a4806b0b9c01a860900fa093c10c40358042040c425846b03f60b9c0da803502ea0bdc03e8311061a01943db8147015200ac3cd8653017e028c3a28b63133218bc31b88970be60cbc42b82230d3207b41dd832d013626b410e422388d60ad4232842708960876411897110d1008609880210d3105d6173803502ea0d02010c1fb025a0084329421983f6087c03588910ca5084610089ae84170fac502844483ff075c47d40e581b602fc57780e500e9076e06080bf0ca5072610381898332108a0b1c7030cde279a0afc25f00ad049629281238306169a07ac123024a0f9205ac31d007d02ae1038422811b087c10c808d02c608d2052c3a907621522040c18d034201d200dc78d0102212c07a80410b4e21240e483f1044e066439b800707c60cd419381c7047602ac3a98b03016a1f0c05287a900360842052c333061a24140af81db014a07fa05ac753160608041568265114e18bc44b8291075e1ea2055c0f50082169c0e48227064e153419a81c7033220fc3c683f1000e1cdc0c18081109621242d4884304021c043f8813703521f0c4ed8265076a1ea4183862901a218f431f826910fe192436f80ab016a09ec15885c10372125c51c40f5844603d400dc2f70f1a0204425825d0a420d0c1a485a702e6006c3d4829d02c20a6c42481d500ea17340d0401b885e0b0439b83070f860ba43a988491606006c0c440f581ea14842d381830393020411940f5800e1cdc3c6881504161d4c0d487c304ca210c42489db01ea1ea421682ed0eda2214447805881eb2054040884b03521f0c2d9878d04ca14842d3870103121434267820106ea0cbc559863d0c82072407a869d0aa9082e3c68b030a42169c003825d0e6e0204425884904221ea44ea820b0afe160429582f88423) (ReplayFast.packedGroup 6 0x1e1c0148781013e1c940e2c155036d027e3c680290f020c643be83130efe09ac2d782f7010e1e1c0288793085e027c061c18d0f1d027e26783f701862baa043c79300521e0402884cf085e112c11f851f03061e343c787250f320fdc5a481c508720fb42c0857f010e172417b831906261df43bf85af04d612dc57540878a6201dc3c785c306420d241a18087032a0b041738749013e1dfa0e2c02904ba1e02028c04116920e6c02882ee805305e401487248383095c04a41ad82f21e020cec1b7004b06740d680250f0106b6001819d83361df43cc878d033a1e040aa85a7137a0d343c987970a6e067c1c182bf11461a7c35186d1035a16a42d7879b01a60c4c2e48349035f090c01f41ad8b42133c29b81ad0efe09ac45483f70f1e07242e5879a835b05741d380950e920b94463419d8f3217644de8796806f00dc04a419b92021e1a0c6c19902ab1e642eb8797070626f42908175031a0d740aa82ee831b1e642eb8797070609744de852102ea0bbc0bbcb4900f6255c21c417596721e620aac7930f1a1c942178199089611d43c3850d0bae1e5c5a480eb04c201840aa874902f602cc45586830cfe17d444681050d7a056e02288ae82ab2d243c9878d026e06a420b84610efe01740fb8a86816b02d41c7831b122d04be20d846081571d643af8749055a05541798203049e172c055851102ea1d42055c76102aa0b340ad874b01560d342d3838b0ea6175c1f8819901b21c8409782f70c4105d62eb81248157055416684cf02ea175c0928751057e1d4c1b48721036e038c055812e82eb0b342d7853704ca08043178635110622a444686d109c616f4202875282b71d8451685d7166202020aac5d70b961d8420d80b5068606841a740b5868a02d41a5415385ce1f3a0a8c68507fa22a422f837e81cb19a434e80e4829b11b4204414387f60fe41f240e581ca012c2fe8622827f0ed43be40a1860e0284495412d832e0d2a094c345068606340a04113807e0362087c1c7145e0762072c4ef09ea08ac0e640958ef2039404a80f1021e1ddc3b68001078a10fc3b188c50a4226f408987650b9a1dec18c8b31145a107414d8aed0872025c3a380df04b60d72089c09501e21db41e2810f0eee26f400387630172039421f87790dce04443b7844b02b62cec34186391116229c17180d3074e1d1a088c43f00321952087c0e50bae1de2080c4770166120a072c7790202169c0a880e50202169c3b9834d16fe02543b1876d017215bc3b781c90b961dea080c1990ede1db41fb81830ed610bc07280950dce1dcc29b81010eca1d8c086c019144504060cc876f0eda0fdc0c1876b044e02541cf8bc10ec503963bb80e50ede03a60cc89bc81cb1ddc07280950dce097429085a7024a10bc3b5876d07ee03a408083b50ec61d940ad801912d5040607285a70eda10bc04a859f06ea278452e80c90eca0a740d88319019d03a6072876d012a03c4003868d0d0e18e444486ef0e8e065c1d38b2b0ece0b042ef8a8681cb02540748768812b1c8c07280950ef5039607285210eee172c3bc40e587e21de404a85cd0ef5025604a834d02fa169c3bb87790bae06da04ac903057e1de404a876f03921eec2eb85210eed02563b187790ee6240c3b5876d08660fdc07187770a42169c0db84750baa06d404a85db0ed1038e2198375040214dc28740df836a078459f800a81b303641dc834881b70b240dd81a681b306841a440cf8afe16042958212818b0d241a1819705e5029e21a85410979027e2d784bc8113172c3cc40698c6e18d42f9888d15e5003e00781c480b7161c05d88f4809b0ec4190402d94662b440da8ae8804b009c5e687930f1a00b402a819d004a00a4031811f00d202a40e381d9024a2b443c34029979a06da012cbcd005a067402a807706021e6c013878d07ee1e4c20980890f2e01341258267063e167c267809b0052008c3c384330a1a0dd402d8025022e032420c84a70d1214c434e86a4804b009c054810b004a2b4447486bb038e28da02dc19d00aa026c08f805b02860b1a044c5d90f3100b64e2802c80d3037c06d80551236013c35d402f804600bc24c4027804e113c013897f004e25940ec8903057d018e02a819d023900b6180879a804f000c3ef8027005a0b6c42a402d813e000c3ef802700d21f1448880df005a029c35789c506460b043b78a151026018c0e18b4f043e05540bb84890786150a034c2c30f1d00b6013809f00061f7c0e8835301ca1f14162876e804f027c00187df004e074417d86b109260312013c0cf013e009c51b82fb093607c41a6809f004e28dc17d80cf09362be44298355005a01a40018b3101b1009e067808906aa00b404f82fb03b2075403482030006009c06c852110a5036610187df0ada04043aa85dd094a06dc08f40c581b2214a044c1d900d2080c067809f000a036c05380c511e2038c41f836f0252022442940e380d2080c0f0802680d3033c04f80030ede038c05380c5138a2cc4128810d07560efc03482f1035d0436002837081c7033c24d876f013e0bec47980e281cb027c51b82fb138a1ac448d804f0d5d033e07280ce820304dc42982f5107e044c04440e58a42038e42980030fbe03662ec8854818b031404f40cf909e027c0678817138a2cc403b805501b2133c2868027009e094441681f50d5e)))) (q (q (ReplayFast.packedGroup 6 0x50e0a980db024a207c22080b9100a1c54432835f10e201fe2d7847f08221a0c33e86390da2050c03f40db82a602e419987150eba05a409283a7103e034c13280db0f662c9c0c582c90302214c0cc815d10e1062e1998095118a0bb409640db874e034c40f8153076a032c4328095099e0d7c28680da82d303c40b48061031621ca0b4c871074e034c0a980b908ea0b3422185cd10e6277c12c412f85b204bc17480d310e216bc3cb82ed012a0b043a080030f66098c481881f02ba10bc0db847510ca277c0dd835f151616f20aec5af0402169c43289df0a120d340dd835f099e05a406d8403080e0792097c741089a04bc4398191159e1f34481803f02e2062c018c1b700620c541dd83f482b31f9c0d287b302b205740c5c5cd10e105760c5867d0da205720c5c86502b2161c4bd818b1202207a0aec86510e6098c05d88050e2a1a0c31c80b505820a040dd809502ba21c406985af0287050c26e88c8834b000c3f34159800621940db85a70a12067c05d834d099e240c40f835f02b2214c5e1833908660dd433f848d0cd215dc0184159836e169c5bf87b304c614240cf80dd10e2072421482e301c2069c01f81b503760d2c1a4809505ce0cc40d982390b320052072c7e700021d0443280bb026e06bc341867f0c720e043d98027075e240c43284cf111a080440f815906be1af4286843306ea0d8c0d280e4835f00043a080bb1206207c0d78979069a0fc20d7c81f057e25e45e181ad8392214a0b5c24f05ce08bc2e6816b10e506760dd80950286034c1738b52828719f43688679037206f410085af04ca232445485350a7e050a0cdc1f90129063610b8094830b057404a4183804e1e7a00fc01f1351028e08e80a3023d05ee1c7834882eb0c64598808882bf133c0af4167837e0dda0b1c88f09b1057e45180b70d3d036e13280da82a7006c423414d90e60c040bf413f85ee0c1c1a182e701a50416000873c810b112c1bc833d06f6021419a40bd88b62084082849108260df400783e10f6a09744de83930f32219c193826310920d742a6838f06960d2416082f7017a1b742e085b301a6054c1d380950ebe06ec02d40bd86be0fdc00787b504c610dc20983e10e3222245e1897b0812053453c80bd0ebe11cc1ea83a7131e180a082c52108b503f624880fd1042003c3da841301e21b241ae8689137a169c34e886710e2261c1a640fd8826003c1f087b50a4a240c2d38743096e10bc0688849020a124449b868d0bea191407e892b030a1d7a082c5250b4e212421789030e86003c3da871910ea1e641c280190582161c097875e801f04140018743001e1d7c04e8848820b003c1d7859f0ebe000c3a180290162041443885a704ba001c21788671092133c1fb813f10ea057c2488183036220842c0850d0565057e0018743001e0ebc2cf875f005202c4082887104ba001c2d3842f10920fdc09f8867067220840af812507d605ec17f413f863228b42e48a6f02e612340648ab0820b003c3af80030e8600a405883af0b3e219c267850b109215bc41084b7024a04142c385d101a619e443a86ab02c5003e216800f02ce034c09b80030e86004c014813f04ba21c4433806702b702e4424413f805204dc009800f02ce034c0018743027e05561a48a05082d04fe13282c10b3e0c6443a88670b6606ec267884907ee02e448f8606801f000c209834d03b210b4176813f07ae2804007413f867e0f1a082c26505962bea079c6390bea26640ad810481b3205423a8820815b15fc5a3807986b62de403c8093013f241c0ee408981b206bc2e4408784d60c1c4994029804a1e6c3cc80290f0e066c2e68182805300a439280250f361e643c9878d06021e041c1808701121e5c4de852104ba001c0c682270f1e027c3a486ef0cf2225c056813f07260cd406880d9038e0bdc14540ad8d0a0fdc2208a5d074a1df204fc78d004a1e6c1808781010e02243cb89bd031a1e3c1fb8029000e0974392844107061e643c986eb026e0e9c0cb812d0efe0d241608a8705ee150404f877d027e0e9434f88a2813f0fdc220835f0b5209ac4c98aeb0aa618f424a888901e602b45e14089804a02243cd4087804a05d2014c0250f360c040438780804b00a4392802500521c9404f81b6816f167c1ba86850d562aac5c04087804a067422b81550f0d00a60d680870336055405b878f010e066c0d680290f2e081c3c684410b920d3c0d082d1006211ac1ed879903921e4c1b9851106be14dc1d940b78f1a021c05b8113869a169a05bc1130efa021c0cd843b00521e5c3758a5d0d0e1e4c05b87988227021c0cd81ad00521e5c18c87990b4e0a6c47287930a6e071c1d68358810f06b4043877d0632027c0cc878f03061e1c3c6842f00521e5c37587930f3202dc34383b509e21722043c09f03321e3c0c187870f1a10bc07880290f2e1bac3c98799016e18f40308086816f0d7c1fb88890d422f0c2048a7300e602b605b80ad08fa0f52043c09f03321e3c0c187870f1a00a43cb808714ba1a1c3508ba70f25021e0d6809f03321e3c06885a3010e030e1a685c90716090c089409f813e1e62026c33702de013204fc02916c1021e17b8313051e09ac3bf4029937a1e64043878700521e0406181c5013e021c014878108260d7412e8b4901b107160438787005207143c0409f810e) (q (ReplayFast.packedGroup 6 0x1642b6802502fe008c290800704ba03f442a820510421e6405c8061058201b43da83b5041601bc35486a70c7217cc13e8595144501be2b688a30d7a14c4449820c80db0d7c16089350c7a02e4404843f04c60da431786370c6a191c2f9888d144622ac53285e70b1a16443af8013074e06ec06980a109d1018602e856d004a05fc290805901fa21543cc80b9040a208412e8023000e10fc595834302e601b403083b507261ed420b80f3171a1d7a036c0b9087e1aa435380f30be61ed4455842d0ebd018645186bd0a6206d40dd808c80bb008c3a14059803a21d2012c01d01f2008e014852100460a1400e856d004a0c040bf823f137a09740db85cd00b205ec02e80bd00c101761c7825d00da033c02a835b0756084c5a34059937a06dc12e823f0a42008c1428059069204540ff892d015901664de81b704ba08fc2908023050a08e411e80ad0a01009601182630402148400e856d10d221d4425802502fe2a1401d83f1047e1eec21784751046215c1af83f7081219e434188a90c7216bc06981a9030a01bc05d857c804b00742908333004901461668028807b2edc3174023804606dc4de40258ba6169a011c01d0ada008c245817e804700740018b550f6d0076012856d004605fc00e803d00a2176c030405180ba016401e8051003a15b4011817f082610c41be81cf00f2176c410835f0a1a0dd402b80b7036a06ec332860b031501e60be803c80c3215422783d880bb15b4011817f003a176c4334059803a15b40118bb302fd0146481803d804600742b6817f0bb600de3a18001109100761db89bd0ada008c0bf8179044e0e6401181b7020a133c0128061033210bc2b6872d0dc61cc439c87370a1a1d0c47e835f015e057c0d780b70a7e150429a84710c5e1a7c00e8abc804709745a480370b7e008c02c8731137a001c410801b007a0224040817503320bdc189805d0f46205c0ab80d2807b00dc01180590e62006c01280b910422d2421c80070a420144192803d01b201b4049808f0b020d2402e85310626110c069402380a20c945a4820508720c7c011405980a200dc045805880a3171c18e834f028201441338b7080a3171c1a7831d028201e44728521015a014203cc51f029d00de012803704ba01ea01bc03701bd015e35e86a70cd61a7c342835f06ea28cc21983f7170206dc1c484b10ba900de12e89bd0a4201445a480eb085e113c0cc80570036143403b800706be00dc05c806d0126023c16e8b2b069214c4160831300d2155c522406d813e07ca01bc007137a10bc12e87430e4e00dc06983a70e4225ec17188b1082900de3a1847506be01dc2868521070601b42d781e50dd200dc298807905b9037e1c1825d137a14840288b490872143400d835f01be05dc03b850d07060d7439c826702be14c416e40df80362d2412e843900ee26f421780f10172001c1ae80890102099c1898b2b05ba034c160853100d2177a04bc43b07ee0432041c0bb00fd014602080510b4d01ee03d89bd0a420d245a4843910ce10bc0128417011e025c00d875903ea037c0f9407b80f61cf43fe82f706260d3c18c831b01a6020c3d7826b137a001c433842f00a20e8c01282cd0036008c14985df0c42206c3178637109e225c2f9819907420d8459d407b80b205f4290807a80b32d240bd405786320a8a017c17f005e000c12e89bd000e10bc00d8475007a1d1438e880d003e21a405c89950c1e010c267815500ae208c4b886830cfe18e4446895d00b20674065876082ab000c1f5829d02aa0d240b081a2807b26f412e8003063201445168b4915da10741d18abb0346008c1ae402f82fe1edc3d7803d04ba26f42908051169210bc1d18439003611d401187a30a1a06bc3d5844f0e4e001c0ac402380ee1a54011802f16cd056605c847512e21a0c33f8639111a25744538059041a034c0478158807b0b04171803c819f033c1a441c38bae0052082c105108506fe3f485d702fd06be1fb84cf06be02dc48541ab8bb20052082c1050fc504fe1af81aa812b04fc04a40c5840603120d6c22f0129032e0658094811b023404a4149829202520d2cb1b0129064e5308094831723cc04a416b919a02520b4c1fb01290576206809482b3283404a414d93a202520a1c963012904be10188ce80cb019404a410b848a0252084c1fd012901ae0358094820f093c04a40e58436025206dc20305e502660e18094809f094404a401785da025200ac0db0fce21c42ed8015108e036c0a6879701ca1d7443287e702f21d040db8193024a169c08f881f0a122dfc1a6804506be07242678853016e10cc1ba8016802b211c43880db029a1e5c072875d10ca1f9c0bc8741015202fc0608015025e1ecc01388e9009e27140858107021211ac23a82c7024a026440f802d076904be06d87e7029a05e43a0884710e21e5c05482d710ca0a942ed81b7024a169c40f8b7f084a06b2027c0a903a223a435883530212034c0278b290129036e199815301b61d04097875d02b21e5a06dc79710e221940a1815301b602e40ae86ef12f2214c597881e82bb036c1718865028604dc0a980b901e20ccc40287150d0618e41b485cd0f6621cc1d78061099e13644ae88c50339050e0a180d302a6036c092881f088202e41af887108fe0b8c20886830cfe18e4446836902d61ecc04a80590069) (ReplayFast.packedGroup 6 0x542018c0070061024e1668442811f10d425e4019886a0062035c433094d01a60a98065811e1f72027c2ab026900de003874080270b5400e82d705a60b04199836b006e01a4027801307ce024c0b681a4809f05a43df806500aa05340c7804f028e026c09883bb104d01a6199836b05aa007416b82d302d20b041d583b10212064c0b5812b00d100de16b803680d31b0c03580688127066c487408f9092001c5b9408d840e007a045c5d710c9022604485bf0025022605a801e802f007400b814a810f2814040407f81660fba039c27f04a62532037c4cf0a1a0d7c3794069829202640c6406186be0a040d386370b2217cc5104013800e005400f85d1003e01840378029060201a43f48073030a034c13285b3036e169c284819f10121c6410080070006041c092834d0f6a050c1a58349012a2084267855100620b04009835f091a05c405d85c100ea069c37086dd044206f40dc864d0d4209cc04388a30a4e189a039c01f0b9606dc2d3834d003e0c043f481b7033e01bc0308029037608042a8898d0d3e1aa435586d90c7226141b98073104228cc00188550f6a108c131848d04a600fc1a5834905820bdc14085c1015216cc231830f01a501ce0db890080df001c00a8103003d01b602a80a3144d0186030884880d3172c00f4061803e010e2e5803b800e005200fc84b10ea001c0e1879b003e010c03082a70e8a0a943f5800710e6098c10081b7033e0fc44348509069a2dfc4c8897706be00ec45180e30d3e215c44b842901ba0324070803f06920bdc14a81c700d206d40f38ae5034d01a63cd804300c20a943f5803f054e1d140f5805500a601d40d9865280c3001c43980610a1221d443485111046008c0914061909621d403680610e8a01a403787eb033e0fc4434835f0fd61e6c00f800710e6010c131803b069a01cc49886a9020e18e41a5841500f3005c00e406f800e2dda036c82300c2240c3a2406180c201a6011887480c321d43cd80b9000e21cc021801f06d2049443488230a6e11041af8068808721d4011804280b3029408f811900aa1352021c7b70f36203438e80430fa221d400f8007024a005410a88691096208c1da80030a160d7c3a2806101721104065807f0039010e43a8043000e0852021c8750f6e1e6c0018745005e0494434884b00fa208a020c197003900f63a1885517921f3a012c5b50ff50076003875d003a1d3c2ee8024802300441e44025803a1d3c180876102f21c843ac80070eba04940db87510ea6169c014875f16fe0d3407181c90ea900760128007003a1d72017c107035900963ac80070eba009409287510a2202ac3a687610626022406183f3024e08c43aa8753035a14ec0af40258ebe008e00381c2803b172c3af401b97ea0da2007c0b908fe0b8c20888b106d1001e00380e9001e173401740078046006c39c804107060df4017800f0ada00940bf8521000e09742e6815307ee010c39081a9032e01bc069834905ee00a400e83b50e7a1c9c19a803d023500762b6802502fe006c011800f005e17344de815307ee010c390825d032e01bc2178521008200741ba80cf07b61cf41af85410f15010e2b6802502fe006c0078023005e17344de815300b2097400385210b5200a423f842f0176061c36282630a6201b4393401b805e003c2e6856d004a05fc00d800f0082010c03c802900fb15041af80b9037601f451185950b2216242be407d83761504341867f0c7222345e9857c80f30104021835f0ada00940bf85210b4e0664220800f00b2008c0e0806f005206b405c80d300f22f0c3418639000e177a03cc7050fea01fc3aa4043805201e42b6802502fe14842d3819900b201040078023003a1c3442787590352065c069807b0f5e001c05c8441114e18dc308825d008606c4067407b81720a9c0c040798ada00940bf85210b4e06640208441001e016401785a90e1a213c37784bd003214c43d7825d00d9018605c84cf06be06ec2a081a70b2a2f0202cc00f0ada00940bf82c100a204a4069807d0342039a017c5210ada00940bf802f02a6007443480230e8a1c7402083830b4e066442b8029012e02e43db825d00c20ed2017c01d0ada00940bf886900461d14020800f02a611d4014801f005e02e406383688083003c2b6802502fe008c00e8041040a0edc0a980590e3a1d1442b8029022200ba02cc00f008217341db4041803a208c00785cd01d2206c2b6802502fe205c02083f70035010602084cf00b201bc2b6802502fe06a4069801d0b36003c41185a900461cc401481530172099455a8b3480830164037856d004a05fc0d480d3102e00742cd87ed0df6003c41180230e6201042d3842f02a600a41fb80b904ca15f4594862f0c6e11f4238868504de17cc26884d311960f341e58367019a17aa037c56d004a05fc0e080170259016640b801d0b36003c41185a90df6008c398856d004a05fc3a8802902a6206c05c82e307ee10d423f86ef00b2029c36280190082070429887a30b4e01b60d8858080b3003c377867907ee133c454805905ca029a02cc56d004a05fc0e081ad0fb600a2007c059076e20844de886700b215b4012817f004606640a9800f00b9018628684cf15a22bf409f405d8e861c6442a87b5012e00a2007c059033215b4012817f001e215202cc8670ada00940bf801b00ba))) (q (ReplayFast.packedGroup 6 0x1cc2009c001017a00fc00980630159004e00a8001017a00fc046800d002600841a48041051a00ec09285a70a6e14241a68029099e2cb45af807f054e26ac3d1402180260054000800d017a00fc04683330076049415c834300820a3416085a70a120d3401484cf00fe0084069802f02c62632010c537072e229c049835108ba18bc31b863508fe1204308888d107e1ea438080211029004e00a800d002600dc024c12516be00a4153807d0f4500de00080a501a6004c0068015006e009605280d305ee00ec09280490f521e3401281bb100e2672024c2cf02ae1df40b387a2806f023401d8125107e019440b40138002029406985af00a60054046800d002603e4160807900522cb4153803b0f5214dc04740138002014c00a808d001a004c0078017814a034c2d7805303420bdc01d80510a6e03e401480790aae005c047863d13261ea2007c7ab024a20fc07c881700520d7c0078078802700540468027024a004a013c125107e110440b4015811a02f4000800d004e005403680490572067c0208037024a1cdc398807180e200a2036c00d000202f401380150a82023402980a100da012c39c8727024a1cdc398837d00d60d34193406d8002023405e802700a602940698015001a012c01b81250e6e1cc4032c1670051012e0d08056805b0684217806d00961ce2013c0a300c60ae200ac00d0002001c00a8537005202f401f808d004e00b402482b9033e0a342d381250a120d3439b8b030e62133c4d54027805202f401f81ad0aae034c00380150a6e023402981a101f2009c03c804b00ae1cb437181250e6e020c3984057836e01b2025c1a1085e01b4092873708661cc2024c739033e0ae200bc2cd0b5e21fc32486cd114e0ac42de80a9024204e42358016804f00a439c87f50e0a0424013883e805b010403c8346804b0bdc0528b9b1325008644b80d104220cbc058843b0042080444b830504c60cbc06a830300920f3c18583ff0049009e05d847f000e0054100818507e2034c28485af0d0223240dc81bd0d961b44355867d0d4603fc1b2834d01362db2009c43508762052000c06f00020194009802d00de003402580270076240c01483b50376015c2ec8820809701bc006803b009600a202cca7d0b79012e0dd890307e20d345b287ab00ae1e8a009c06f000200340378013005b0fc45bf80da8027004c000c06500021d0c2ec8036802701940098027036e240c1da808100b202a4025814900ea015407b802d1041012e05e80a68027001c1f88509002a00a4009800103561c6440488550f6a0fdc1528263036e240c2d38821069a0d7c219837500ae133c00880af11fe06e429985390bc20f942fd80990cca012a038c1bb00e101ae0358287075902060ea80aa801b042c040800c80c7028c043400d80c600343c98867040200ec092884310360ed423f80bb0116000c044873d109e11041ba8acb091a03c2045c98310cd018e3d7800d0f26219c100870d01da210c092847f0176206c073884f00320fa4219873d0cf222fc0db83f10d0a0d345c08375091a278401880c900c5022604680f0801b0034040c00702790036085800d020a013e02080a301e50036003813d0f5e1e4c433800d054a0a9c3f1873d019a001c044808b036e0fc45bf80db009e02fc06c8a27062a014c07e404f823e04cc0f48102801b1ebc048810b0e7a1e4c433808105c2098c4218a4511061b4431b85f30526013c3f180410e1a001c4ef812510361104006846b018a1f2403d884f0332035a062c041014a032c1a2409181da210c3d7809102161e4c433808105c202a4445862f0d0a1f8c06681b707e20224481834d16fe036440d80db062a13c4427409190ce001c04587e3019a02040db83f1023e046404880cb026607a402980c48217008c433408190ce008c040410980f203341a58345016a0572040c081020b1f8c076c867000e03b2040c0790102219c00388650b9601e402080b502ba0d2a081c053069103f605e82b881870294061401981720064541408186860d14085808081f3068456640f78bb200ea055c0ab053503ce1a4803f017a007a077c0a3018502b60518348806b099413187cf006a1ed2041c35f0105014e05a80ad00e900ae002805303d600ac08f811704fe03ba078c0a3003d03ae06982c9005103a60dd80bb12f20b7c47a40df819a0d2a06bc08d062901be0378064813f15342a8809f0185035621d89cc80df05fc5e280df00de035415f817f01ee036a06ac06f02fe0d343f485d70332169a037c0e901be1f5c3f1878102fe1f4c37b87df012e1cac3f485d70a6e06dc08980118866015c1ba806b075a01bc06a80d703960f7c00840e981be1f5c3f1817f0f3e03a4395818308260df43f48537073e01ac34783ac81d31f8c06f87d70f0205fc05c80e90fbe0df42b7839e81d303a407b817e81d305fc5e280e7833202342d38b7f0845038e14e841f003d037e0df812481b702340c440a7814e007a060c13701b50076060801c81b3051400e40cf832a0072066c1910039032e174801c817f02fc00e40c78b7e0cc200fc5c9003d030e2e3801e817b090c00f40b786ae007a05ac31d003d02b618d801e81570ca400f40a78656007a052c313003d028e18c801e8143170c00f409f8646007a04dc59107a5015e286805680f7000403d40998b3e) (q (ReplayFast.packedGroup 5 0x42a88b43116e1702004c0050249001e00085510b66167400688970d561b64495898513761702002c03b0ba2000600280230001001600280090002003400787991092004c4248001000a00240068743013a001c08385a7002a028c07780f1078e020414e80e3009900563a1809d001611dc05d871908421ed4131801910aa112c410897b02021a0c022863912da07d2009c7990016061406982cb04ca11dc05d88090e32041c0018903104214444bd843d09060184341867f008a06d40de81b90c3a22340fa81eb069a0cec45185310a7214cc07280f500be04ea008c079020e037a007c009000a01e408380128017001c4384005800a0034014800f0012000401d834d0b4e14ec00b842f05be06ec00580350022016c2258854802306ec074800b104100160068029001e0024000803b0022034c0758005002a005e0118848802b09941a685a70a7606ec00a80b905022cf43178635112e223400b84eb003e0f1c410848d08421ed4042801b10a9005e17b80a308421ed40b38a3d00790016004800f069a000406685010f76074c0028349003e0ae40f1816f022e007405f8032800b002400180b500a600fc02a812f000a0074023401580461d0a009c3430696033c029400f801a00a40dd8201001e0024000801305be00ec285898d0d3e1aa435586390bae1d0c05880670506034c21089e7013e043a009c02900760044069802300ce056c3a14011814a032c061801f068a0d0c0b282a8801f00a44818001001a00ec4c686a70be6003c2eb882112f62122007c00d12060024000800314a22f2c13180cd0a160804267898d0d3e1aac01c86a70cd614ec0dd85d7104220241ee835f087a00441c68855008a113c08f811d015203840d3803f0582037a004c06f00761774000c009001a000401d81251092039c4108855001e013c00183b501f61d0a007c00f01ce21540928821109200ec3da801300e2039c42a8849024a1c6402080c505720d140698077017a0b04018802900f61d0a009c1251042041c1a4819f00b9003e073812510422124051805300960172004c00d0002004c078801f05ee029402980d301f216bc028800f0012039c01d8537165a2d7c024808f00f10026073804b00a216bc0d0812506fa00ec29b802d0e721cdc398872707ee01ac1af826b069a0164014846b04f20c9c18b864b016e09c415884690011003e052805301f20084060801500a6039c00b8027001d008600a805301f2039c0928079004a00a441f807d102d005605280d300a2014c07c81a101ce049400a802900ae2c0c39c87370e6210943934015824a00ec03c802903de0d341f8873702ce) (ReplayFast.packedGroup 4 0x7600042e880031092000c00085cb00d1000e000830100de001400680070052000c00a8743017200ec009812500120ed404e88210b4e15bc41c4009884200a2001c00500520004180806f001a067c1f881b7030a14240698265002a002c0018107024a003c0088b7f069a0d2441082c10176133c1af8ab7034e21540da807301ba031c11c81b300561b0a003c001060201bc002800d001200a41f881b7030a034c00a800b0006041c092834d00221ed404a88210176083c55b862f000e215200ac043000100260028001060201bc0048013808201e4007c10706950026004800500020c04017806e8013034c006800908fe00a405d80930a6e00ea004c00d0e861e6416585df0c6e17cc059809d024a169c4108bc310710016000803b0b9600ec000830100de00240148013001a06ec29d8015000a212441087b506ee000c1da869f0e862f0435580b90882165400782df00c1005600680290376002401d8263000a208442483770d3e1aa43558639002a0d3400782df01760a0200ac71907e2169c3a180971071003e000830100de010400681bb0402002401d82bf130e20e442a8423091a094c01f82b906960bdc065898f001d004e00685111041003e006803b0a76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293708 : (runProg 6 (evenMask 217) (s2293708,get4 s2293708 0) p2293708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h122 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2293708 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),Z2118,Z3384⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1313 u58 58),Z2349,Z3713⟩,⟨Z570,Z1560,(R Z2643 u113 113),(R Z3921 u106 106)⟩,⟨Z782,Z1817,(R Z2911 u128 128),(R Z4019 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4112 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,Z2205,Z3495⟩,⟨(R u1 Z398 1),(R (R Z1392 u92 92) u123 123),Z2415,Z3776⟩,⟨Z599,Z1591,(R u124 (R u84 Z2691 84) 124),Z3939⟩,⟨Z804,Z1870,(R u57 Z3014 57),Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4133 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1205 u20 20),Z2238,Z3577⟩,⟨Z477,Z1500,Z2472,Z3841⟩,⟨Z682,(R Z1653 u92 92),Z2771,Z3956⟩,⟨(R u84 Z891 84),(R u101 Z1938 101),Z3237,Z4055⟩⟩,⟨⟨⟨Z284,Z4152,Z284,Z284⟩,Z1228,(R u37 Z2291 37),Z3645⟩,⟨Z526,Z1518,Z2560,Z3886⟩,⟨(R u71 Z736 71),Z1727,Z2843,Z3979⟩,⟨(R u84 Z1000 84),Z2050,Z3319,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4099 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,(R Z2138 u58 58),Z3390⟩,⟨(R u7 Z341 7),Z1358,(R (R Z2376 u106 106) u126 126),Z3721⟩,⟨Z574,Z1577,Z2647,Z3925⟩,⟨Z790,Z1839,(R u57 Z2922 57),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3530⟩,⟨Z440,Z1400,Z2430,Z3783⟩,⟨Z626,Z1597,(R u37 Z2719 37),Z3944⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),(R u57 Z3106 57),(R Z4041 u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z4138 u106 106) u126 126),Z159,Z159⟩,(R u84 Z1213 84),Z2256,Z3591⟩,⟨Z493,Z1505,(R Z2485 u128 128),Z3868⟩,⟨Z700,(R (R Z1657 u92 92) u128 128),(R (R Z2800 u114 114) u126 126),(R Z3962 u90 90)⟩,⟨Z932,Z1957,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4059 u114 114)⟩⟩,⟨⟨⟨Z289,(R Z4157 u114 114),Z289,Z289⟩,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3656⟩,⟨Z538,Z1529,(R Z2566 u58 58),Z3902⟩,⟨(R u71 Z745 71),Z1735,Z2856,Z4002⟩,⟨(R u84 Z1015 84),Z2054,Z3325,(R Z4077 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1119,(R Z2143 u58 58),Z3437⟩,⟨(R u71 Z366 71),Z1365,Z2388,Z3752⟩,⟨Z581,Z1582,Z2659,Z3929⟩,⟨Z796,Z1850,(R u57 Z2926 57),(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,(R u71 Z1165 71),Z2224,Z3564⟩,⟨Z452,Z1470,Z2437,Z3791⟩,⟨Z635,Z1605,Z2753,Z3948⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u57 Z3116 57),Z4045⟩⟩,⟨⟨⟨Z180,Z4142,Z180,Z180⟩,(R u84 Z1220 84),(R u124 Z2266 124),Z3611⟩,⟨Z503,Z1510,(R u57 Z2493 57),Z3876⟩,⟨Z704,(R u37 (R u1 Z1677 1) 37),Z2811,Z3968⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1974 7) 37),(R u64 Z3272 64),Z4064⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4163 u126 126),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1253 57),Z2335,Z3665⟩,⟨Z546,(R (R Z1549 u90 90) u126 126),Z2616,Z3906⟩,⟨(R u71 Z751 71),(R (R Z1763 u106 106) u114 114),(R u64 Z2867 64),Z4010⟩,⟨(R (R u84 Z1020 84) u92 92),Z2058,Z3333,(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1124,Z2194,Z3446⟩,⟨(R u71 Z370 71),(R (R Z1388 u89 89) u92 92),Z2406,Z3760⟩,⟨(R Z595 u92 92),Z1586,(R u124 Z2681 124),(R Z3935 u126 126)⟩,⟨Z800,Z1865,(R u57 Z3010 57),(R (R Z4032 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4129 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1172 71),Z2230,Z3570⟩,⟨Z456,(R (R Z1496 u89 89) u125 125),Z2462,Z3833⟩,⟨Z659,(R u64 Z1615 64),Z2765,Z3952⟩,⟨Z873,(R u101 Z1932 101),(R u64 Z3161 64),Z4050⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4147 u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1224,(R Z2271 u106 106),Z3616⟩,⟨Z514,Z1514,Z2511,Z3880⟩,⟨(R u7 Z722 7),Z1712,Z2834,(R Z3974 u114 114)⟩,⟨(R u84 Z952 84),(R u101 (R u71 Z2000 71) 101),(R u64 Z3279 64),Z4068⟩⟩,⟨⟨(R u71 Z321 71),Z1302,Z2343,Z3707⟩,⟨Z559,Z1554,Z2626,Z3910⟩,⟨Z770,Z1788,(R Z2906 u128 128),(R Z4015 u126 126)⟩,⟨Z1051,(R u57 Z2070 57),Z3351,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,Z2121,Z3385⟩,⟨Z334,(R Z1314 u58 58),Z2353,Z3715⟩,⟨Z571,Z1564,(R (R Z2644 u113 113) u123 123),(R Z3922 u106 106)⟩,⟨Z785,Z1818,(R u57 Z2919 57),(R Z4020 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),Z3505⟩,⟨(R u65 Z415 65),(R (R Z1393 u89 89) u123 123),Z2418,Z3778⟩,⟨Z605,Z1592,(R u84 Z2692 84),Z3941⟩,⟨Z806,(R u37 Z1885 37),(R u57 Z3015 57),Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4134 u106 106) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1209 84),Z2241,Z3578⟩,⟨(R (R Z489 u90 90) u106 106),Z1501,Z2479,Z3854⟩,⟨Z696,(R (R Z1654 u92 92) u128 128),Z2776,(R Z3958 u126 126)⟩,⟨(R u84 Z902 84),(R u101 Z1939 101),Z3257,(R Z4056 u106 106)⟩⟩,⟨⟨⟨Z285,(R Z4153 u114 114),Z285,Z285⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3651⟩,⟨Z529,Z1519,(R Z2562 u58 58),Z3895⟩,⟨(R u71 Z739 71),Z1728,Z2847,(R Z3999 u90 90)⟩,⟨(R u84 Z1002 84),Z2051,Z3321,(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1107,(R Z2140 u58 58),Z3424⟩,⟨(R u71 Z361 71),Z1362,(R (R Z2380 u106 106) u126 126),Z3722⟩,⟨Z576,Z1579,Z2648,Z3926⟩,⟨Z791,Z1842,(R u57 Z2923 57),(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1148 7),(R Z2221 u123 123),Z3545⟩,⟨Z443,Z1406,Z2432,Z3784⟩,⟨Z628,Z1598,(R u101 Z2729 101),Z3945⟩,⟨(R u1 Z830 1),(R u101 Z1892 101),(R u57 Z3110 57),Z4042⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4139 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1215 84),(R u124 Z2257 124),Z3593⟩,⟨Z496,Z1506,(R Z2486 u128 128),Z3873⟩,⟨Z701,(R (R Z1658 u92 92) u128 128),(R (R Z2804 u114 114) u126 126),Z3963⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),(R u64 Z3266 64),Z4060⟩⟩,⟨⟨⟨Z290,Z4158,Z290,Z290⟩,(R u57 Z1248 57),Z2329,Z3658⟩,⟨Z540,Z1534,(R Z2567 u58 58),(R Z3903 u90 90)⟩,⟨(R u71 Z746 71),Z1751,Z2858,Z4005⟩,⟨(R (R u84 Z1017 84) u92 92),Z2055,Z3327,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1120,Z2170,Z3439⟩,⟨(R u71 Z367 71),Z1366,Z2389,Z3756⟩,⟨Z587,Z1583,(R u124 Z2678 124),Z3930⟩,⟨Z797,Z1853,(R u57 Z2927 57),(R (R Z4028 u90 90) u114 114)⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,(R u71 Z1167 71),Z2225,Z3566⟩,⟨Z453,Z1472,(R u64 Z2438 64),Z3816⟩,⟨(R Z647 u69 69),Z1606,Z2754,Z3949⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57),Z4046⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4143,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1221 84),Z2267,Z3613⟩,⟨Z506,Z1511,(R u57 Z2497 57),Z3877⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z2813,(R Z3971 u106 106)⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),(R u64 Z3273 64),Z4065⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4164,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),Z2340,Z3666⟩,⟨Z548,(R (R Z1551 u90 90) u126 126),Z2617,Z3907⟩,⟨Z758,Z1765,Z2886,(R Z4011 u114 114)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2059,Z3337,(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4108 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1125,Z2195,Z3449⟩,⟨Z386,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2409,Z3763⟩,⟨(R Z596 u92 92),Z1588,(R u124 (R u84 Z2682 84) 124),(R Z3936 u126 126)⟩,⟨Z801,Z1867,(R u57 Z3011 57),(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4130,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1174 71),Z2232,Z3572⟩,⟨Z459,(R Z1497 u125 125),Z2463,Z3835⟩,⟨Z677,(R u64 Z1616 64),Z2766,Z3953⟩,⟨Z882,(R u101 Z1933 101),(R u64 Z3172 64),Z4051⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4148,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1225 84),(R u37 Z2278 37),Z3620⟩,⟨Z522,Z1515,Z2542,Z3881⟩,⟨(R u7 Z723 7),Z1723,Z2837,Z3975⟩,⟨Z958,Z2011,(R u64 Z3280 64),Z4069⟩⟩,⟨⟨(R u71 Z327 71),(R Z1310 u58 58),Z2345,Z3708⟩,⟨Z560,Z1555,Z2627,Z3915⟩,⟨Z771,Z1799,(R Z2907 u128 128),Z4016⟩,⟨Z1054,(R u57 Z2074 57),Z3352,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4095,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1098,Z2122,Z3386⟩,⟨(R u7 Z339 7),Z1341,Z2359,Z3716⟩,⟨Z572,Z1565,(R Z2645 u123 123),Z3923⟩,⟨Z787,Z1822,(R u57 Z2920 57),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1141 7),(R Z2218 u105 105),Z3521⟩,⟨(R u65 Z424 65),Z1395,Z2420,Z3780⟩,⟨Z609,Z1594,(R u124 (R u84 Z2693 84) 124),(R Z3942 u90 90)⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R u124 (R u122 Z3092 122) 124),Z4039⟩⟩,⟨⟨⟨Z141,(R Z4135 u106 106),Z141,Z141⟩,Z1210,Z2254,Z3579⟩,⟨(R (R Z491 u90 90) u106 106),Z1502,(R Z2482 u128 128),Z3861⟩,⟨Z697,(R (R Z1655 u92 92) u128 128),Z2783,Z3959⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1940 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4057⟩⟩,⟨⟨⟨Z287,(R Z4154 u114 114),Z287,Z287⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3652⟩,⟨Z531,Z1520,(R Z2563 u58 58),Z3896⟩,⟨(R u71 Z740 71),Z1729,Z2850,Z4000⟩,⟨(R u84 Z1003 84),Z2052,Z3322,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4101,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1108,(R Z2141 u58 58),Z3432⟩,⟨(R u71 Z362 71),Z1363,Z2382,Z3724⟩,⟨Z577,Z1580,Z2650,(R Z3927 u114 114)⟩,⟨Z794,Z1844,(R u57 Z2924 57),(R (R Z4025 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),(R (R Z2222 u105 105) u123 123),Z3546⟩,⟨Z444,Z1447,Z2434,Z3786⟩,⟨Z631,Z1600,(R u101 Z2742 101),Z3946⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),(R u57 Z3111 57),Z4043⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4140,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1217,Z2258,Z3596⟩,⟨Z497,Z1507,(R Z2487 u128 128),Z3874⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),Z2806,Z3964⟩,⟨(R Z938 u20 20),(R u37 (R u7 Z1971 7) 37),(R u64 Z3267 64),Z4061⟩⟩,⟨⟨⟨Z293,(R Z4160 u126 126),Z293,Z293⟩,(R u57 Z1250 57),Z2330,Z3661⟩,⟨Z541,Z1540,Z2594,(R Z3904 u90 90)⟩,⟨(R u71 Z748 71),(R (R Z1759 u106 106) u114 114),Z2859,(R Z4008 u106 106)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2056,Z3328,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4105 u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1121,Z2191,Z3443⟩,⟨(R u71 Z368 71),Z1367,Z2394,Z3757⟩,⟨Z590,Z1584,Z2679,Z3931⟩,⟨Z798,Z1854,(R u57 Z2928 57),(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4125,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),Z2227,Z3568⟩,⟨Z454,Z1487,Z2439,Z3823⟩,⟨(R Z651 u69 69),Z1609,Z2758,Z3950⟩,⟨Z864,Z1905,(R u57 Z3123 57),(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4145 u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1222,(R u124 Z2268 124),Z3614⟩,⟨Z509,Z1512,(R u57 Z2499 57),Z3878⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1692 65) 101),Z2817,Z3972⟩,⟨(R u84 Z948 84),(R u101 (R u71 Z1997 71) 101),(R u64 Z3274 64),Z4066⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4167 u126 126),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1291,Z2341,Z3668⟩,⟨Z549,(R (R Z1552 u90 90) u126 126),Z2618,Z3908⟩,⟨Z759,Z1773,Z2888,Z4012⟩,⟨(R (R u84 Z1022 84) u92 92),Z2060,Z3339,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4109,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1126,Z2201,Z3458⟩,⟨Z387,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2411,Z3769⟩,⟨(R Z597 u92 92),Z1589,(R u84 Z2683 84),Z3937⟩,⟨Z802,Z1868,(R u57 Z3012 57),Z4034⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4131,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1175 71),Z2234,Z3574⟩,⟨Z460,(R (R Z1498 u89 89) u125 125),Z2466,Z3839⟩,⟨Z679,Z1627,Z2768,(R Z3954 u114 114)⟩,⟨Z884,(R u101 Z1934 101),(R Z3183 u58 58),Z4053⟩⟩,⟨⟨⟨Z189,Z4149,Z189,Z189⟩,(R u84 Z1226 84),(R u37 Z2281 37),Z3632⟩,⟨Z523,Z1516,Z2548,Z3882⟩,⟨(R u7 Z725 7),Z1724,Z2839,Z3976⟩,⟨Z969,Z2028,(R u64 Z3284 64),(R Z4070 u106 106)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1311 u58 58),Z2346,Z3710⟩,⟨Z567,Z1558,(R (R Z2641 u113 113) u123 123),Z3916⟩,⟨Z775,Z1813,(R Z2909 u128 128),(R Z4017 u90 90)⟩,⟨Z1058,(R u57 Z2076 57),Z3357,(R Z4091 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1103,Z2124,Z3388⟩,⟨(R u7 Z340 7),Z1349,Z2370,Z3718⟩,⟨Z573,Z1566,(R (R Z2646 u113 113) u123 123),Z3924⟩,⟨Z788,Z1828,(R u57 Z2921 57),(R Z4022 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1143 7),(R (R Z2219 u105 105) u123 123),Z3524⟩,⟨(R (R Z436 u89 89) u105 105),Z1397,Z2427,Z3782⟩,⟨(R Z621 u5 5),Z1595,(R u37 Z2710 37),Z3943⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z4040⟩⟩,⟨⟨⟨Z156,(R Z4136 u106 106),Z156,Z156⟩,Z1212,(R u124 Z2255 124),Z3589⟩,⟨(R (R Z492 u90 90) u106 106),Z1504,(R Z2484 u128 128),Z3866⟩,⟨Z699,(R Z1656 u128 128),Z2795,Z3961⟩,⟨Z917,(R u101 Z1941 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4058⟩⟩,⟨⟨⟨Z288,(R (R Z4156 u114 114) u126 126),Z288,Z288⟩,(R u57 Z1244 57),(R u101 Z2311 101),Z3653⟩,⟨Z535,Z1528,(R Z2565 u58 58),Z3901⟩,⟨(R u71 Z742 71),Z1732,Z2855,Z4001⟩,⟨(R u84 Z1012 84),Z2053,Z3324,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1109,(R Z2142 u58 58),Z3433⟩,⟨(R u71 Z365 71),Z1364,Z2383,Z3746⟩,⟨Z579,Z1581,Z2653,(R Z3928 u114 114)⟩,⟨Z795,Z1849,(R u57 Z2925 57),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1163 71),Z2223,Z3563⟩,⟨Z450,Z1469,Z2435,Z3789⟩,⟨Z632,Z1604,(R (R Z2748 u113 113) u125 125),Z3947⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),(R u57 Z3112 57),(R Z4044 u114 114)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4141 u114 114),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1219 84),(R u124 Z2259 124),Z3610⟩,⟨Z499,Z1509,(R u57 Z2490 57),Z3875⟩,⟨Z703,(R u37 (R u1 Z1672 1) 37),Z2807,Z3965⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1973 7) 37),(R u64 Z3268 64),(R Z4063 u126 126)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4161,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),Z2332,Z3663⟩,⟨Z545,(R (R Z1548 u90 90) u126 126),Z2615,Z3905⟩,⟨(R u71 Z749 71),(R (R Z1762 u106 106) u114 114),Z2862,Z4009⟩,⟨(R u84 Z1019 84),Z2057,Z3331,Z4080⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,Z1123,Z2193,Z3445⟩,⟨(R u71 Z369 71),Z1384,Z2401,Z3759⟩,⟨(R Z593 u92 92),Z1585,(R u84 Z2680 84),Z3932⟩,⟨Z799,Z1862,(R (R u57 Z2929 57) u58 58),(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4128 u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1171 71),Z2228,Z3569⟩,⟨Z455,(R (R Z1495 u89 89) u125 125),Z2457,Z3830⟩,⟨Z652,(R u64 Z1610 64),Z2764,(R Z3951 u106 106)⟩,⟨Z871,(R u37 Z1910 37),(R u64 Z3160 64),Z4049⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,Z1223,(R u124 Z2269 124),Z3615⟩,⟨Z512,Z1513,(R u57 Z2503 57),Z3879⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1698 65) 101),Z2833,Z3973⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1999 71) 101),(R u64 Z3278 64),Z4067⟩⟩,⟨⟨(R u71 Z320 71),Z1299,Z2342,Z3670⟩,⟨Z553,Z1553,Z2620,Z3909⟩,⟨Z764,Z1787,Z2892,Z4013⟩,⟨(R Z1046 u5 5),(R u57 Z2067 57),Z3341,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4110,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,Z2203,Z3469⟩,⟨(R u1 Z389 1),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2414,Z3775⟩,⟨(R Z598 u92 92),Z1590,(R u124 Z2690 124),Z3938⟩,⟨Z803,Z1869,(R u57 Z3013 57),Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4132 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,Z2236,Z3575⟩,⟨Z467,(R (R Z1499 u89 89) u125 125),Z2468,Z3840⟩,⟨Z680,Z1634,Z2770,Z3955⟩,⟨(R Z885 u20 20),(R u101 Z1937 101),Z3211,Z4054⟩⟩,⟨⟨⟨Z247,(R Z4151 u126 126),Z247,Z247⟩,(R u84 Z1227 84),(R u37 Z2290 37),Z3642⟩,⟨Z525,Z1517,Z2551,Z3883⟩,⟨(R u71 Z733 71),Z1726,Z2841,(R Z3978 u126 126)⟩,⟨(R u84 Z999 84),Z2030,Z3318,Z4071⟩⟩,⟨⟨(R u71 Z330 71),(R Z1312 u58 58),Z2348,Z3712⟩,⟨Z569,Z1559,(R (R Z2642 u113 113) u123 123),Z3919⟩,⟨Z777,Z1814,(R Z2910 u128 128),(R Z4018 u90 90)⟩,⟨(R Z1072 u69 69),(R u57 Z2080 57),Z3382,(R Z4092 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293708 ok2293708)
