import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342675) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 11953868503918762827780) (lf 62129722662957)) (node (node (lf 3288473609) (lf 3473789) (lf 3288473609) (lf 3288473609)) (lf 58827831894059) (lf 132505178579089) (lf 679987)) (node (lf 10256777031044749778962) (lf 132503030800529) (lf 14832853203) (lf 7584096321)) (node (lf 4228128799) (lf 11585104751532957909034) (lf 15772442787) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 14362935495) (lf 132507057823917)) (node (node (lf 12013707411) (lf 116560312827956) (lf 12013707411) (lf 12013707411)) (lf 11068262641749675245580) (lf 14698602707) (lf 7852564565)) (node (lf 48929945346057) (lf 12148170899) (lf 68725718556701) (lf 3457285)) (node (lf 1318945) (lf 16980123805) (lf 61029808365607) (lf 3457327))) (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (lf 56628540203047) (lf 181426532859980) (lf 7449927727)) (node (lf 29139004465157) (lf 91277957943850287122169894) (lf 120960574963860) (lf 8389615675)) (node (lf 87971199090824) (lf 12148056213) (lf 1826911) (lf 3490065)) (node (lf 123708011454623) (lf 4228341791) (lf 15503794345) (lf 3359035))) (node (node (node (lf 900812294652502148) (lf 3457393) (lf 900812294652502148) (lf 900812294652502148)) (lf 10920724719606218145828) (lf 15906480325) (lf 16174948529)) (node (lf 99516339626117) (lf 62125695672337) (lf 48934106603593) (lf 139105000063196)) (node (lf 18143888236557) (lf 1107989974220161174) (lf 123709958095008) (lf 3391773)) (node (lf 11476983971) (lf 4362543153) (lf 15906726115) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 125908377215173) (lf 68726792429613)) (node (node (lf 10805715081) (lf 3408255) (lf 10805715081) (lf 10805715081)) (lf 129204361732267) (lf 1008921229187940496) (lf 2023635)) (node (lf 118207768879251) (lf 3691421747) (lf 9224371956933029675162) (lf 3195139)) (node (lf 6375596055) (lf 12953542837) (lf 59930162274341) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3244383) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855906) (lf 40136939708425) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 11611185293) (lf 48933972369477) (lf 974951)) (node (lf 84628054252196339615170568) (lf 1482805) (lf 123709890978005) (lf 3522821)) (node (lf 35736342749209) (lf 864793395117523100) (lf 13208400238163494748198) (lf 3391797))) (node (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 15705260236) (lf 132507192058031)) (node (lf 86321931657363) (lf 11745452199) (lf 1761367) (lf 8255266875)) (node (lf 32437539397651) (lf 93694038668630720082395158) (lf 6376054815) (lf 3211543)) (node (lf 106113677861009) (lf 106115691405487) (lf 16174882985) (lf 3506491))) (node (node (node (lf 95117487743109) (lf 3424627) (lf 95117487743109) (lf 95117487743109)) (lf 10920724719606218129416) (lf 15906480269) (lf 958563)) (node (lf 7822122132367603810436) (lf 97318524526761) (lf 53332287332425) (lf 909407)) (node (lf 51129237069837) (lf 35737953558581) (lf 1859683) (lf 3359007)) (node (lf 1351717) (lf 12953460897) (lf 16846282987) (lf 3490121)))) (node (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (lf 125905424130211) (lf 125908377182341) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252833928) (lf 3211649) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944578930204834) (lf 6107603027) (lf 2056371)) (node (lf 100615985488019) (lf 3959873587) (lf 68725718605909) (lf 3260675)) (node (lf 12819112095) (lf 16980074677) (lf 13134604253569890156580) (lf 3522857))) (node (node (node (lf 22541129293829) (lf 3514795) (lf 22541129293829) (lf 22541129293829)) (lf 1368103) (lf 12101424440460528091144) (lf 8855504637150434525356)) (node (node (lf 46731190509587) (lf 1638472) (lf 46731190509587) (lf 46731190509587)) (lf 3288719399) (lf 102762089264516544363790356) (lf 7986798647)) (node (lf 84122774184073) (lf 11363446580124630417428) (lf 123709890928845) (lf 3227913)) (node (lf 35736342732817) (lf 4362592315) (lf 15503777959) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3441003) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 6241755205) (lf 1974385)) (node (lf 117108525670547) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 16980598971)) (node (lf 10404224882845128286226) (lf 93696104730989123407757334) (lf 123160269373598) (lf 3375385)) (node (lf 7084274890716363292816) (lf 105015911309487) (lf 131956697792680) (lf 3408193))) (node (node (node (lf 148437157003280) (lf 3252619) (lf 148437157003280) (lf 148437157003280)) (lf 11879653543) (lf 62127843418185) (lf 974947)) (node (lf 30238247673875) (lf 132504104607919) (lf 12691792317210438467608) (lf 14093861976347205419070)) (node (lf 10478164982626875818004) (lf 35737953558553) (lf 7181492323) (lf 3277089)) (node (lf 29140078338083) (lf 55530505183301) (lf 1941613) (lf 3260747)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3539287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 95119098552453) (lf 1630279) (lf 139104127639781)) (node (node (lf 1812127763) (lf 1277980) (lf 1812127763) (lf 1812127763)) (lf 59926403964965) (lf 12470404365078758055954) (lf 1126035161941164210)) (node (lf 963857191877664914) (lf 3959840787) (lf 53332555767837) (lf 3350935)) (node (lf 12819095703) (lf 12953493661) (lf 15906676901) (lf 3440941))) (node (node (node (lf 40134925950981) (lf 3391845) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 13490495625) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 1867876) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 102762974726248130400518164) (lf 16577650871)) (node (lf 720660063086346376) (lf 11363716796102272647188) (lf 139103322218653) (lf 3260687)) (node (lf 87046201075363972919820304) (lf 34638576148527) (lf 15504023753) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 1035923583082487970) (lf 100344827939109294114897932) (lf 16175194321)) (node (lf 117108525703317) (lf 35737416605737) (lf 1108007568553951382) (lf 14020088513050675347548)) (node (lf 981886983952629915) (lf 105015642742935) (lf 123710025212113) (lf 3522841)) (node (lf 6644129827) (lf 860289795624386718) (lf 7449960491) (lf 3178821))) (node (node (node (lf 11678236816) (lf 3375485) (lf 11678236816) (lf 11678236816)) (lf 1400875) (lf 12396716473473078755344) (lf 1007699)) (node (lf 47832447000599) (lf 132504104607917) (lf 6241869851) (lf 925793)) (node (lf 121506572181645) (lf 31339638497305) (lf 15772459235) (lf 3522851)) (node (lf 24741763391493) (lf 55531042086981) (lf 59930565189677) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 286725) (lf 286725)) (lf 29140078338053) (lf 11953940561512800755716) (lf 68727060930605)) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (lf 10994736874783114616866) (lf 132506252353737) (lf 111830139851395718072385586)) (node (lf 10256777044239291965458) (lf 132504104607889) (lf 16846135515) (lf 1729450434148171840)) (node (lf 2080595991) (lf 11585104751532957909018) (lf 1053968771944571042) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (lf 125905692565637) (lf 15436677319) (lf 139104396091597)) (node (node (lf 10403111059) (lf 1474612) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786292772) (lf 14430134419) (lf 7852564533)) (node (lf 84626873552489231146975240) (lf 12550856883) (lf 68725718491165) (lf 3482023)) (node (lf 18144022470681) (lf 16980025517) (lf 61029808136231) (lf 3178801))) (node (node (node (lf 9740061028098951421956) (lf 3359079) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10846928735012546469922) (lf 1794253) (lf 13503521126143666995246)) (node (lf 46731190509573) (lf 11879702699) (lf 117112082825364) (lf 1007723)) (node (lf 1269787) (lf 99517749035156) (lf 6510338139) (lf 3358995)) (node (lf 106113677893785) (lf 4228309039) (lf 16175112393) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 10920688686960707141640) (lf 13758931085) (lf 1085498367919390896)) (node (lf 117108525670533) (lf 35737416572945) (lf 48934106603545) (lf 1007727)) (node (lf 51129505521691) (lf 1107986125593821334) (lf 1013431976714698912) (lf 3440925)) (node (lf 12013854883) (lf 11806208975238511067168) (lf 16846266603) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 117111478853765) (lf 59930162339885)) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (lf 129204361715875) (lf 1080978823225868432) (lf 2023603)) (node (lf 100615985504407) (lf 3959857203) (lf 1810525) (lf 3219847)) (node (lf 6375858207) (lf 12953542829) (lf 13134604257418382426180) (lf 3424553))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (lf 8412490009117514285188) (lf 48933166964745) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 117660227125306) (lf 29138736029715) (lf 29138736029715)) (lf 8707655931444491223180) (lf 51132995624981) (lf 974935)) (node (lf 84628054252200188107210760) (lf 31339638579237) (lf 139103322218715) (lf 3547567)) (node (lf 18143888220177) (lf 1135009372759752860) (lf 13208400242012120989734) (lf 3424565))) (node (node (node (lf 92918464454789) (lf 3506535) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 1679437) (lf 131957436268774)) (node (lf 99516071190675) (lf 12819226795) (lf 52232775720983) (lf 8255135803)) (node (lf 50031738724379) (lf 93696104730989123407855654) (lf 12913153249393756520478) (lf 3227927)) (node (lf 123705863905425) (lf 106115691405471) (lf 131956832239816) (lf 3522875))) (node (node (node (lf 918828892453707908) (lf 3473779) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 8707854109071898083468) (lf 958547)) (node (lf 7822230220957683957892) (lf 132503030849709) (lf 53332287332377) (lf 909375)) (node (lf 51129505521685) (lf 31339772813353) (lf 6913040483) (lf 3440927)) (node (lf 24741763391523) (lf 106115624206496) (lf 16040943787) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 954875284611965060) (lf 132507057873125)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 5704933395) (lf 1859795)) (node (lf 118209782145171) (lf 3691405347) (lf 51133398294557) (lf 3285391)) (node (lf 14966595743) (lf 16980074669) (lf 107598678076771388835266596) (lf 3195179))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 40133315338245) (lf 40133315338245)) (lf 25841275035683) (lf 12101460469257547055112) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 1736788) (lf 46732801122323) (lf 46732801122323)) (lf 4228259887) (lf 102762974726248130400632852) (lf 7986667575)) (node (lf 88520954929289) (lf 11363716797751741530148) (lf 139103322218709) (lf 3162383)) (node (lf 53328528777233) (lf 4362592311) (lf 127008828350631) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3539307) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 7315497029) (lf 7584210993)) (node (lf 117110136283283) (lf 1450033) (lf 103367511432038939215052822) (lf 16846250171)) (node (lf 10404368998033204142098) (lf 93696104730988573316399126) (lf 123160269340830) (lf 3408153)) (node (lf 8264866511433774596240) (lf 864796144299327662) (lf 1925227) (lf 3440961))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 11342766217) (lf 53331750363153) (lf 974931)) (node (lf 47830433718291) (lf 106114751766697) (lf 1794139) (lf 1024113)) (node (lf 10478164980977407000588) (lf 31339772715033) (lf 6913024035) (lf 3359011)) (node (lf 55528357404707) (lf 55531042054213) (lf 62129722712165) (lf 3293515)))) (node (node (node (node (lf 10000343173) (lf 3227993) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 56630687899719) (lf 130307900350637)) (node (node (lf 5570224147) (lf 1376296) (lf 5570224147) (lf 5570224147)) (lf 59926403964941) (lf 14430150867) (lf 8389566565)) (node (lf 963870386419851410) (lf 12282405043) (lf 68725987057693) (lf 3391749)) (node (lf 14966579351) (lf 16980123829) (lf 15369543845) (lf 3457325))) (node (node (node (lf 22541666230281) (lf 3424613) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 14027399305) (lf 7584211047)) (node (node (lf 29138736029701) (lf 1884262) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 121510330785941) (lf 2056315)) (node (lf 87971199107220) (lf 11363716797751741415444) (lf 139103053717709) (lf 3293455)) (node (lf 87046201075363972919787536) (lf 34638576148511) (lf 15504023721) (lf 3506487))) (node (node (node (lf 756688309946753156) (lf 3309935) (lf 756688309946753156) (lf 756688309946753156)) (lf 1035927981531652258) (lf 14027432133) (lf 16175177937)) (node (lf 99516071190661) (lf 26941055115281) (lf 1108003719927611542) (lf 16980599021)) (node (lf 981886983818403986) (lf 135802505322663) (lf 123710025212065) (lf 3195163)) (node (lf 87650737709102135901454371) (lf 1581121) (lf 7181459499) (lf 3227973))) (node (node (node (lf 1187857) (lf 3391869) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 114912724066449) (lf 1007667)) (node (lf 30238650327059) (lf 132503030833297) (lf 6107586587) (lf 925761)) (node (lf 14832345237) (lf 35737953443865) (lf 15369789603) (lf 3178789)) (node (lf 55528357437477) (lf 46734412128261) (lf 68726792478765) (lf 3244369))))) (node (node (node (node (node (lf 141839281831940) (lf 3391829) (lf 141839281831940) (lf 141839281831940)) (lf 55528894341157) (lf 117111747322053) (lf 62129722466349)) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (lf 10994736881380318601250) (lf 123709085524113) (lf 2056439)) (node (lf 87421443301523) (lf 7084346957107568115856) (lf 14832853147) (lf 3162371)) (node (lf 4228112411) (lf 11585104749883086422042) (lf 1876069) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 15436792007) (lf 139104396091565)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11068532857727317475340) (lf 981902380739747986) (lf 7852433461)) (node (lf 84628054144109948558278664) (lf 12282388643) (lf 105180088500219139439820828) (lf 3490053)) (node (lf 35736342749213) (lf 16980025501) (lf 13208400242012121219142) (lf 3309873))) (node (node (node (lf 9740205143287027277828) (lf 3408231) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144907794660253730) (lf 1925325) (lf 132507192090855)) (node (lf 46732801187861) (lf 11879702695) (lf 990909030104334484) (lf 1007707)) (node (lf 17044376608787) (lf 1499191) (lf 6510338135) (lf 3490067)) (node (lf 123705863938201) (lf 4228309023) (lf 16175112361) (lf 3440955))) (node (node (node (lf 24740957888517) (lf 3359091) (lf 24740957888517) (lf 24740957888517)) (lf 10920724715757726105608) (lf 15906611405) (lf 974965)) (node (lf 117110136283269) (lf 91882494582086001678942224) (lf 53332287348809) (lf 1007711)) (node (lf 15944730714125) (lf 1107989974220062870) (lf 123709957996704) (lf 3490077)) (node (lf 15235080355) (lf 12953575601) (lf 15906726059) (lf 3408201)))) (node (node (node (node (lf 10872832132) (lf 3539285) (lf 10872832132) (lf 10872832132)) (lf 95119098552483) (lf 125908377247941) (lf 68726792233005)) (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (lf 837765199746654370) (lf 1728595) (lf 2056419)) (node (lf 118208171548823) (lf 3557187619) (lf 53332555817045) (lf 3227907)) (node (lf 86441664369572614550798358) (lf 12953542813) (lf 13134604257418382426148) (lf 3457321))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 8412526040113556504708) (lf 48933166948361) (lf 130307497500845)) (node (node (lf 46730922074131) (lf 1523770) (lf 46730922074131) (lf 46730922074131)) (lf 1433647) (lf 51133264076869) (lf 974903)) (node (lf 84628054252200188107194376) (lf 31339638579221) (lf 123709890977949) (lf 3383707)) (node (lf 35736342732825) (lf 1564735) (lf 16040911047) (lf 3473717))) (node (node (node (lf 92919001325701) (lf 3539303) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 5436448837) (lf 131957436268718)) (node (lf 117108257235091) (lf 12819226791) (lf 103367511432038939215151174) (lf 16980599019)) (node (lf 50029859659795) (lf 93696104730989123407855638) (lf 123710025195735) (lf 3277079)) (node (lf 123708011454617) (lf 106115691372719) (lf 126459139653800) (lf 3350935))) (node (node (node (lf 253969) (lf 3506547) (lf 253969) (lf 253969)) (lf 11342766245) (lf 1712209) (lf 958515)) (node (lf 1237015) (lf 106114751783081) (lf 48933972287513) (lf 778303)) (node (lf 51129237020685) (lf 31339772813337) (lf 7181475939) (lf 3178785)) (node (lf 29139809902627) (lf 1613893) (lf 16846250155) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 1026932878649892996) (lf 139104396091627)) (node (node (lf 1543675923) (lf 1245208) (lf 1543675923) (lf 1543675923)) (lf 26941055131685) (lf 6107619411) (lf 1859763)) (node (lf 118209782210711) (lf 3691405331) (lf 68725718605853) (lf 3293443)) (node (lf 10671579287) (lf 16980074653) (lf 13134604257418382180388) (lf 3244331))) (node (node (node (lf 22541666164741) (lf 3228003) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 12101460473106039095304) (lf 9298240007367613317292)) (node (node (lf 15944596496389) (lf 1753174) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 102762974708232082422267924) (lf 16577781975)) (node (lf 88520954912905) (lf 11363716797751741530132) (lf 123709890928797) (lf 3211535)) (node (lf 35736342700049) (lf 4362592303) (lf 9076870067985174806694) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 7315628109) (lf 13577312605488510795824)) (node (lf 86321931657349) (lf 26941189365801) (lf 1108007568553951430) (lf 2072701)) (node (lf 10404369013426501148690) (lf 105015642841255) (lf 122610177982622) (lf 3424537)) (node (lf 1335331) (lf 864796144299327646) (lf 7449976939) (lf 3522881))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 11342749833) (lf 62127843385361) (lf 974899)) (node (lf 30238650343447) (lf 97318390276241) (lf 6376104027) (lf 1024097)) (node (lf 10478164982626875768844) (lf 35737953542185) (lf 13060772241828668530722) (lf 3391779)) (node (lf 55528894275619) (lf 46734143692805) (lf 62129722712109) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3342681) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 179226167279687) (lf 139104396091621)) (node (node (lf 82814444134824463330082835) (lf 1409068) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055082509) (lf 14698586323) (lf 8389566549)) (node (lf 1253401) (lf 12550840499) (lf 68725718556749) (lf 3424517)) (node (lf 14966841503) (lf 12953428125) (lf 1062975421309026468) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3457381) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 936859236700815496) (lf 7449960551)) (node (node (lf 46730922074117) (lf 1966192) (lf 46730922074117) (lf 46730922074117)) (lf 7449468967) (lf 121510330671253) (lf 1024123)) (node (lf 84122707067016) (lf 12148170917) (lf 139103053717661) (lf 3326223)) (node (lf 106113677910169) (lf 4228341815) (lf 16175128777) (lf 3178809))) (node (node (node (lf 900803498022609028) (lf 3342703) (lf 900803498022609028) (lf 900803498022609028)) (lf 1384489) (lf 14832771277) (lf 16175177905)) (node (lf 117108257235077) (lf 62125695672361) (lf 1108007568553853078) (lf 16980599005)) (node (lf 1286173) (lf 855784546461073558) (lf 123709890896033) (lf 3244315)) (node (lf 11208532131) (lf 4362592313) (lf 109412288176133265261609002) (lf 3211591))) (node (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (lf 32438613270563) (lf 132506252353741) (lf 811091)) (node (lf 47832446984211) (lf 106114751733905) (lf 104576584825608357357961242) (lf 794689)) (node (lf 1302559) (lf 11511025036863824265240) (lf 15772475619) (lf 3211559)) (node (lf 29139809902597) (lf 55530505150469) (lf 68727060930661) (lf 3342673))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (lf 55528357404677) (lf 125907840344261) (lf 68726792429645)) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96218878664867) (lf 132506252353681) (lf 2023651)) (node (lf 100615582834835) (lf 1466419) (lf 16846151899) (lf 3187075)) (node (lf 4228112407) (lf 12819325099) (lf 59930162520101) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 1646665) (lf 132507057627309)) (node (node (lf 1220629) (lf 1490998) (lf 1220629) (lf 1220629)) (lf 11068532859376786243596) (lf 1744981) (lf 2023543)) (node (lf 84628054252200188107210772) (lf 12282388627) (lf 105181121531399715726917660) (lf 3514795)) (node (lf 53328528793629) (lf 16979959965) (lf 13208400242012121219110) (lf 3375413))) (node (node (node (lf 9740205152083120300036) (lf 3424615) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 10847144912193109418018) (lf 1925339) (lf 132507192090799)) (node (lf 46732801122309) (lf 12819243183) (lf 120960574849172) (lf 1007675)) (node (lf 32437673631771) (lf 31339772698647) (lf 6376087639) (lf 3522835)) (node (lf 123708011454621) (lf 106115691405495) (lf 15369576617) (lf 3473723))) (node (node (node (lf 42334217805837) (lf 3391859) (lf 42334217805837) (lf 42334217805837)) (lf 10920724719606218145800) (lf 14832738445) (lf 1007733)) (node (lf 6641530511650192507012) (lf 91882494649641645491191824) (lf 48934106505241) (lf 974911)) (node (lf 51129237069845) (lf 9076653868811560468630) (lf 123709823778976) (lf 3522845)) (node (lf 8338730055520019054755) (lf 12953575585) (lf 16040943843) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (lf 99517145063587) (lf 125907840311429) (lf 110016382146554406048989228)) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (lf 1053944579064430763) (lf 5839167571) (lf 2056403)) (node (lf 118209782161559) (lf 3557187603) (lf 53332555816989) (lf 3252619)) (node (lf 10805829783) (lf 16980123835) (lf 13134568224772871192612) (lf 3506473))) (node (node (node (lf 13745036271621) (lf 3342687) (lf 13745036271621) (lf 13745036271621)) (lf 8412526040113757855876) (lf 12101460473106039095364) (lf 9298240007368016167084)) (node (node (lf 29139004465171) (lf 1572928) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 102762974726248130400632900) (lf 7986798679)) (node (lf 88520954929301) (lf 31339638464533) (lf 139103053766869) (lf 3178761)) (node (lf 53328528777241) (lf 35738356244535) (lf 16040911015) (lf 3506485))) (node (node (node (lf 110511187370117) (lf 3391851) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 7315529805) (lf 131407344877742)) (node (lf 99516339626131) (lf 16040583343) (lf 103367511432038939215151126) (lf 16980599003)) (node (lf 50031738740763) (lf 93696104703966975552176150) (lf 123710025162911) (lf 3326231)) (node (lf 123708011454609) (lf 106115691372703) (lf 131956832010408) (lf 3375425))) (node (node (node (lf 385055) (lf 3539315) (lf 385055) (lf 385055)) (lf 97318121824393) (lf 53331750395977) (lf 1007735)) (node (lf 17044108140563) (lf 132503030849705) (lf 53332287234073) (lf 7449862207)) (node (lf 10477894764999764770828) (lf 35737953558569) (lf 6778806307) (lf 3244321)) (node (lf 55528088969251) (lf 46734412161093) (lf 9224444023324234498218) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 1026937276964839556) (lf 132507057873069)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 59926672416811) (lf 5839151123) (lf 1728691)) (node (lf 819742003801809042) (lf 3959840803) (lf 68725987057749) (lf 3326211)) (node (lf 12819095707) (lf 12953493677) (lf 15906676963) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 3375461) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 114912455598217) (lf 1957999)) (node (node (lf 29139004497941) (lf 1835104) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 102762974726246480931749908) (lf 16577781943)) (node (lf 720660063086346376) (lf 93091568007182266614972436) (lf 139103322218701) (lf 3244303)) (node (lf 87046200935750735069642768) (lf 4362592287) (lf 16175128805) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (lf 819750800968704162) (lf 7315496973) (lf 16175194349)) (node (lf 99516339658901) (lf 35737416622125) (lf 999917328870719638) (lf 8389501021)) (node (lf 837756402579759250) (lf 105015642841239) (lf 1843297) (lf 3490073)) (node (lf 2886000675) (lf 864796144299262110) (lf 7315742763) (lf 3547567))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 792726454291169416) (lf 12396644407632368042000) (lf 1007715)) (node (lf 47830836387863) (lf 132503030833321) (lf 6241869907) (lf 1024065)) (node (lf 10805813397) (lf 35737953542169) (lf 15504023779) (lf 3457315)) (node (lf 29140078370853) (lf 55530236715013) (lf 68726792478821) (lf 3440973)))) (node (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 127008023060679) (lf 132507057823949)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 59926403915789) (lf 14295916691) (lf 8389566517)) (node (lf 31337759301641) (lf 12148170915) (lf 51132995575837) (lf 3449251)) (node (lf 8191210140627843104918) (lf 16980123821) (lf 1892455) (lf 3359023))) (node (node (node (lf 40134926016521) (lf 3506533) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 876621) (lf 7449960495)) (node (node (lf 46732801155093) (lf 2064508) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 120960574963908) (lf 8389615707)) (node (lf 87971199107208) (lf 12148170901) (lf 9298154428528259072156) (lf 3457297)) (node (lf 123705863954585) (lf 4228341807) (lf 16175128745) (lf 3277113))) (node (node (node (lf 900812294115631236) (lf 3441009) (lf 900812294115631236) (lf 900812294115631236)) (lf 26940786663433) (lf 14832738501) (lf 132507057660081)) (node (lf 117110136316053) (lf 35737416605713) (lf 53332287348821) (lf 16980484317)) (node (lf 18143888236565) (lf 1107989974220161190) (lf 123709958095056) (lf 3326235)) (node (lf 11476967587) (lf 4362592305) (lf 16040960235) (lf 3227975))) (node (node (node (lf 2214731785) (lf 3441021) (lf 2214731785) (lf 2214731785)) (lf 58827831877675) (lf 123709085556881) (lf 811059)) (node (lf 10256632915856673923090) (lf 132504104607913) (lf 14967087323) (lf 8389533793)) (node (lf 2214846487) (lf 34638576050203) (lf 15504007331) (lf 3227943)) (node (lf 55528894308389) (lf 55531042021381) (lf 62129722662989) (lf 3227987))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b24d3c0bf096904ce0998276934b092c1af49a3881a16724d0c1f904d11fc6412871388821c4c3f8499f846216a2467c23907720d2a3abc8310ead1eae3468579119e1b8238fc7ab0f5a1c7c391887f107a267636c86770b19266e18588fa91ff06fc47f4999821e0d8a4cbc6b1047a0d2a4cac23d04c1264e11e8264901f1a9405f833a845f221c40742298452002411749918d3e0cca4c7c1c905fa0faa4c6c40d097d262e2a6855e9313153425084d4930f042c03c4985893a12fa4c1c2ef00f1260606e84c28fd7101425f42f186060bc403c47078e0e1fac220497f86160cca4afc56b0b1924e643b8708925b10942e08420924f123c26740838866020c21748078462093c45d856b0d52169a3b2c6c707011d8e33b867b0b221c9e46b83328dff228c0ff88b8879721fc1e4c873100d0ba635683bd069900060188001113500be35c8360800300bc000889482ab1fb422041518e4e1d9206bc20d03cd028610682768027126c260401187920f2a000c081006601ec00a8017002200b4007800101da004c45883290dfe22ba009c8b101da04fc09e80cb002606fc38540138972003403c8249124a09dc2e485c105d224b444e4001805a00cc000892701da05443854001800203b403f803300f600540098017002200b400788b1113205bc3b1871f0f56228c09f813d0142035c19c86a31249035e09f83090616229c06b88ad03220f4403c40a1914622644ad88b301d60ce44af80a106120c2c45b88a7115a06fc03c824d07a20d7206bc4a7127225ac45340018062226c017889500020554076802d1132035c09e4945854e2514403497d8a7207144994001806600b40008927005e2252493c0ed116222bc49388b712f71be449b4979878e0d824bbc24d00f1000601980011161202e48184b4800300bc44a815501da005400b802d0b82171c45d88b91132228c2b586a30b2220f439187ad1016000406c813c90170054009833a8eb71bdc45f470b8dfa22da0a8c1c5027d01b6481833880030554017806d002a004c00b80011146230407f87490e161d6c0a9815109f613e418583390f5e20c4459880b096d256e45186a511650556018815511351d8643e876082ab00bc0aa88949077157c2b3819303a11c06230845f0dc1055601988b10e0201fc017806d002a004c00b8011000217042e388bb117215ac3518591107620f438f87230ec61eb40ba833909f20c241858155129603fa491c41f0d6a136a380c95b010201fc019807b002a004c00b8011005a003c45880ed0b9217042e388bd117622e445189230ad61a844968591113a20ec38f8763027e25dc1748079037e1c024bbc21704ee04fc09e80cb001a092403c81bf116e14640ba47018e0222da4adc02f12b62252440c8631101256e4ad88ae92eb092c192836292b700cc4ad88b092e716444b1c9631079256e01680ed124e256c179807b001e25cc2e388b9116e1a8c4ba8939027e08340de8277049201e24bac07f002a004c00b801112bd24e649c88b287970f2c03c4973805a03b437f4971907a218c40446ff924e172445188b7117a0e6c37f88be92b700cc4ad88b092df09344b2c965079a25b6345836492d7092c192835c92b7256c44e4969858e259e0c8807892b7004400b80150102256a4b2c3cd06b9258e19c89618e461eb24afc51902ea1d8c38f87ab100e0ce434084b68ecf1cac3b3495b8b8e256c45c479b90c61e6a4aec2ed00f120e643e883892b717242e0892d917a24b445d4959873622fa4abc49d0981255624784b492a722c44a8c5c9129f1bec45e494d8a421b624a5c749129321dc3ad4947928a1eaa498c0d31261251643987989287244c1a14941866e24fe3d68723107a164249ec3e3066224ee46287d092730034066813c9087086c13b479390ee1e4a396c72d10861692491c8a3124622ca49bc5c9117924d624786a10d0524ce24185669263127c052492d8ad61804153892d0b1d24be1538593125b1e64495c873107524a62e388b0924f073409f49258b8e22e2491c0df02791e0642c878091cf0ebc473492191c61e1a3d9c1270f66221c3a8491f80e2110439a891d90ee1fb248dc35f06c6066408c49198a66130248bc49b09b5211e4398846910b221c44249158da21a62489c321063e0032488c1950146045a487c88b0f6f21cc3db4813911621cc409490b8cd21994485490d8be211b432a490b847a169a3d8c72b0f61242624d84d4920f04a43d4c7a9120b21f43a9490391e21eba480c0cd093e130247fc1cb00f123f643286828e7b0bfc0de83ea808f01c4023873310ea1cba38cc0710e321cf247dc1f7066523e6102833291ef07fc19948f586161b6419a88f3918e21fa478c727101523be185833491db00b4048487b90fa21ea475c6b10ad607ec11e858d0b4e20dc474c8871085239e358836f05b208f41f1834b11cb1f3c471c8870f6523860068259013e0d8a46fc007001608aa46ec8730fa5236e0ba817100ca05240a3870f800a01c438488770e691c36002870f0e1923662c688d78f5a2356431883c91a70c2419a47d587c61cac3ea48d190fa2012467c52b0a6e1122466c3f911970014220870d10e21fba464c5330dc1231e38f87aa918b21f43d447a38e6621d43d144b9841e087400644b1896219ac25c48c3881212fa460c3691145) (ReplayFast.packedGroup 6 0x1b1c1ea4a578efe091a52ac6a91175294e2f98a518ada1632527c4910a1a12ca526c6ab1169292e2c88841107e1ec447883370d02269a39bc1f706f2203c3d6879b0f5e21dc15382a300ce019405f830b04fa09ec13f87ef0fea1c3438c8493029203bc39b4a498f1a09a251dca3b09b5291e35487d78fae0c3420e83370b4a1ffc3d643b7876a0edc39247e590721f92522c8410b21290e0fd858c94830c6c134826703d208c41a18363014e03b40944a3f86be0d8c0cc8a3d813e046246ec8dd04c128ee08a855109a9204e40984cc94730fcc2c849c98d6208f42b585a891cf0104134488784fa15cc3a2487d892603c439d487785b6018c1534875892612ca070c27d0701033e07080cf001921ce35280bf066921c630089b890df1764002c00510db1e5c141486b84fe232a434c3bd0d5a0c441b982e910c60d2a38ac0c300ca0fd401c81f90e29218e11c88628f231e44447486784f61c3a431c23513b12186094875111c60ba242cc23503d60992429c5df0c991cce13e876488e7018c239873290a307ec134484f8d5a0d2a424c68f098120d6184881b066a20ce46287b49063135c26c86b5084520b62bc8698904703344e4430d861a0c3c38648218ade0f5240fc6970989206e184834c8ef70c241a5420b8e0a1c343bd87ef0c0e082a3e6c31111cd1c5e3e687168f0b1f343c2475f8f9a1d7a3a7c7cd0e9d1106416844080e320b40384005905a0012388c8590e2115d64388574893321c424c47df90e2206a3bfc8710efd1d2e438874a8faf21c43ef477590ee1dd20aac87702a91c2643b87088e5321d439441db8fae076a04ec7d7013900663eb80188f231f5c3c8479d8fae1e723d0c8730f411c76439871c8f3f21f43cf477790fa1dda3a0c87d0e811c5643e87148f8721f43e1476b90621daa39bc8310e6d1cce41887328e3720c438d48179062205a3f4c8310fd11d1e43187468e87218c3a1408790c6021a390c8630e41200643188608fff218c42447e790c61f9a27ec88709f90b0644382c08e8b221c3a2473f910e1cfa39dc8870e751a0e43586828fef21b434147f390de1a0a3d0c8690d051e7e43386828bbb21442ee477990a617723bbc84f0bb915d641a85748eeb20cc2ba44fd903e13f23b9c82309f91dae41084fc89331ffc24c47699002126222cc7f708b111063f9844085831e7c16047478f420b020edc77903b51d163b981da8e871ddc0ed47418eea076a0c6c76b03191cfe3b4818c813b1d1c04e473b8e86027239bc7450139021e39f80868e671d0404340718e7601c2394c73300e11c9639b807080331ca400c471d8e3a0062390c72100311c6e39280188e2b1c6c00c40058e2a0012388c71100091c5e38b800490cb1a8443249b38d4226ca4ffc66513fd270e27489c293bf1a844ef471f8d361c7a3b1c6670ec526e635089b8939714c44e54a378d3e27ea51ac69f11dd0ba618882e8946715ac2d347398e7201c249cc00512721d2248ec54b0882247441348ab81f222aa384c7090009012e02582768f971f5c3e54a3187061e9c3e0c8870f8125a60478968945f15ec0f348fd8cfe163242bc11306c10f5644388fc85d70bec175807887a70f5403b83d28fdb110432187ed10ee215a233c05314060504233802100d528b635c811506c125864b083349457043c26b4a2980b20502513c5590cc5289622e84650cc5288e18184870cc5078e0f18698944315242a3891e8edb01c439988750ed9287e03a807307b11376086854f09af135c34484dc8e73216439c4a1d8612265a50dc6270cc514fe0ae853e94330cdc50bc78d04c1285624784b292ef0d841af810b12ed284e087813a942309341af4a0f804e03aa506c50109fe1352505c3cf079a01e244bc38d112d28264f0871f0665281e18488fa92bb0bf44ae4a05821e04fa501c0530121280624784d093ff19d433989ee93fb1ae434c49fb86160ce2382c8750e0a00123edc8710fb527e607c812893ef03b426849f581e204a2398c8710e6127ce34289f18c461b8202dc089003604d402d49ef866a240c25947f58fea11024f6c1ff04d127ae09687a90669269e35289a693d311cc21a496786c60d84166896693cf0d74135834293cb0d0c4f1c6970985278634d867b0cfe1b6441e858c93bf123c27083f3096a25c42c548e58ae215cc46545178d3a145c25943af86e20ebc18883e311ca1aca4eec6790965276e184899093b303d4078870e93af07fc184833693ab08c41b149d386ee0cea49ac3f31269258634084b28f1b25843c643cb8d3a1b641e584b29353092c48d46b381f21acc1a64881883616a23d1c7a300e120f6440883c8eb313bc4d4475590e61d52395c72b0eb11cd639a807093a31ea409649cf883615ac2d2490583ce0eb448249cd875a0faa4e5c68f0ace116c25f47238e461e324e4c1090149271e127835e91c31a44342800b013e23841b182cd06c11e2e439878a938b118c2ce49c3817226a246ec8dd0f15270608983628fdf1fbc22049bf8bf2232a482c279070120164828804926b15ac2c548658ad6123c35784b5126a200c4438864937b1a3c34289bb821e136a4dcc3f30b2926de06289af8a3226ba4dac56b0c0216324d9c5910cfa12d24d7c4e9135d26c61f98954935f0fcc25849ad821e0d824d4c1af135126ae27689a98082)) (q (ReplayFast.packedGroup 6 0x18bc22286348b131a742c4486386e6218a54ec69d15392a961848aa4963f1abc5b54abd8d422c7a3d9c36d0f652ade3588ab6802b031c00a4a5f8d5a2af2365c6cb14bd2bbe3578aee969f1a4c5a74b0f8d3a2c3a4d4c00b135128ee35c8a3a88e706cc2394b3f8d3e2cfa483c36d120d23de35188f6953f1a6c54f49d786d6275a410c37b10411436365850c910f0c5c443487d862a21f2470c00711c12d5617a8b54966b1ab459a49bb8d7226ea411c4a3104525b635c896c96a72d4c44d4b718d0a1a1c16582cf0bdd1f8624884930e2e1f8253bc1e104b11f863f087f5083a29da5b7c4ff0aa92db63c68332960b15ac350848f083613841f985a9160a12d25b5c4e10836123c350856b07e6164441b883f045e1fa447884d1086612d4076802d014e04f25b4c3d5106d2d9e41b859096cb022402f4b63907a1b62387c03f00721c3a5b0c07300a6046c09f4b5f8d460fdc104859096bb116c245466d9166126c45a433b89de13942748895116a2a9c4594331866219b419d4b5b88362bbe11788e915de1342025c2fd00952d661f984b496af0f1c191835e96ab086402540a38d72028a5a9c37911452d465058a2d00f12d3e25f84c10052027c0064b4d8d2e13524dac6a3040a26d25a5c8a306da229a5a4c22f0999065e0cb83d6910315ac4404347868e16a25a3c3f107ee232a5a2c36303320d7a3a0c7411089205e26887f7902e1fda31cc63904fe17725a1c48f0a4202e41e547e5803e09da1a9c6b10fca0d4a5a0c601040a258c4af4a9d8db221fc1e4892b15392cfe1028338926b1a8449a4b3d893e12e434b83429677130c260845f08292b6e2c880a703d20d0a4d2c325134929f624f809f0989145e53e84d0832b093c1b140a381460652275c4eb0a8a145c56d892696731304069800c966f18241e54b3586220ef41a94b3387220e6c45683b1115d2cc635c8545116906560ca811885031fbc1408724965f15f432285b4965b0c9412983629657017c09f4b298276006c09f4b2791fa0ce2525c521152527062768a4a92db0c9c4e0435d92da0d72592c49b0a662aca518c30b0d8228c44c84b238c3218a42244b218c46185422449c585960b340f3446988d227124f7c6a513dd2c7e25a867d0b1529ee2b68a7a86cb0bf41768a0b00f2042c1b249878d6e261a3ecc7050fb2100258ec10b027d2c6e26084bf014e0fb449f833a96331dfc39242b5856a0ac42d34b17815e0cd258ac1f50e192c4e0ff8594820b041409b4b118cee1b62587c87b11a212bc33c86d8961b06841f5490789c603e418480bf120e21ca585c07500b92c2611c82350e1d2c1e1fa84b48fcb2ad42d4431386260d3a217c58b0fca10ba582c7ff10112c0e1bb80b7035a27444e94b0191fa0cca525c3f314952bfe0ff826095fb202c19d4517891e02fc28b4afb846216aa57cc49b1185025604a80fe95ef212c26945898fe60f543d8880310f20ce425b85890db11ece3d9881a8d8b106c2d546c38d861b1257ac48f09992bce24d84be8d8b1b1448f4af1899a2bbe33e85a495db15f434c4aeb803e04f2574c40b13012b9e33e859295cb20dc2b5872c95c707fc4af4ae18836169247bc30911ed2b7e28c8add891e12cc2668adb91a2204256cc2dd11cd2b5e4b884ae95ab1e344734a4b817e292a569c1930aa92016402812695a30f543d349a9863e26a2425c81710952b3e3e983e2959b127429784c09597084c111800c958b0d0c4f28321063e2b12564c69709812b1e3668698958b10440064ac38f4221fa560c90306692ae63518209066d005600a80171571260e1808982957f00dc3874abd876620d255dc30907660d324bcc32312f1292e350837903fe292c33f867d1573202c19b4a4b8d4207fc5254ab7847a265c2d58ab58ffe1ee2559c4bf15631304557c02908292ab6298847d0acd261e505835f06c209544c34a898bf22a22555c31b06c52aa624a849711952a9e35c810f122d286e19283270019120607b80f30e1d0c4e18983150e110bee17d848114352a861b98aa0954b23ec0fb87ad0e46264a527c4e90962293c551c3ef123d2a8602086b1047a264c42c834f04ce07e44ecc2db13b12a7e3048a42953b162c33e84ae95370e041c185d70ebf054c3af87f495330dec05c81ad13552a5e08984a3124525562718954952b0c6c1a14a9389c62852548c147034605c2547c067123d14360a5850c951b21fc1e484b09517124c25a4a898ada290a543c6470cc52a1618b856f0f3d2a0e15e82b504c12a060bf812894ff15b42c548cf8622233a1ddc31101ea0eea53ec67d0b5129ee3f7856f0e191e963c9873485cf1e94173460f8c1e215622088548fe325240a94185870a0e040c281528a4b1fc429241ef8ade07ba53cc03d025929de31c85a4934300d44d04a7583d608d413048638696218c1a64a738af61672538c5c3082529be01a820104d10eee1dd834c94db18743704a6b85b609a24eac26501da2752534c03b035604b2533c30b10e529961e283c30e6907be0f7858c904300ec0da812c88071fd438387170fb20c5c410840294c712cc22884b494c31c4c412852694bf12440a5851309fa150e24884f509651436248850d0a8613f252ec48f092624e40814a5b8e521cd43ec8709092612cc25a8451080506e63b681b8911b22343ff85a494b3) (q (ReplayFast.packedGroup 6 0x64409b8bd7803a017a5eac0cb01b6003257ec6a503fe0fcc57e4bd38686087459d4bcf849e0c6c2bf820f16e52ec63668aec94ab002c5d8498181a603940064083805a04da021c4330106010a4b2c10f1652286a353cbcd04aa2592332c41113010a261448a5486cb093c1b242898d4e199414488950d5a229c35588b5021e2f3c5948a1b06c6094c00684a30b6226ea5e8c60500ce0a9a5e7c1c914162f3a5caca1b172a0032111c411044616725e7c36106ba286c12a8b29179b07240de80789797130c5e4c01f16752f1e08789788c4f2274313861708910bd630f86130891035611082110019032606a80c9001902865aa82f5014200325ddc53108912506416840c809301240a0467580aa01e2332c6650d5a229a332c2890d4e199444a86a90d5622ec45a824f021e19c61b1835d14360134594813d12d2009c13b4665915e226c5e2875b0d5222ec1ba83290cea19945dd88b90dfe0ccc3d688d50df622f44a088b30ce228e62de88b08ce319c43328a3892831aac4a088b4978b1c2c45748579436215c006492d925a16d25e1c6190b392f0645a86af11752efe46b8592928314cc24d8940977b11b4331440d881a112257cc53315f12ed604f80e69763094c48d4b4f8816131a563c90314452abe0c3812a9477077412b4a2389da2ec246cc0ed122d1ea62f681e68eb3236419940d796aa035c00642898d5222ec144889b0f5222fc379875893ab007c20a47a98d5222ec144889b0ce619d433287a9017e170445884ed0b7622e45d8880d0f6227544578339040a239a4eac6730f520a2444d86a91176170445884ed0b7622e45d8880d0f6219d41bb88728f531b5435688a70d5222ec144889b049e1aac45a811d06521a9c459866d1476109c3d48533097e1c044b6800d064a15fc34c86cd0d9e11242068ac68f5322dc35488bb0512226c37c87598b7e22f2380c4bf005213022d9c52f0a76112219bc4bf09821c045574289976a142c3ac87a9117a275445c83290dfe1aac19b84a70cda1ab445388b50d5222ec2d988af06f219d435386650b7a22c40208bbd116e14c429484490c8a0ccc5a7871f0f5a0b4c2f886090e46198c511889d04ca156411884d9022a282c03c828905a12ef637a8758976b275445c83370d56129c33683290dfe2ed23acc9d511720ca437f86ab066e129c33683790d5a1aa433a86a70cca22fc51d8bb5176614cc05b8759116d2ed61bc89408f531bcc5da47598f521d625dac6ab066e22fc4ea88b906521bfc253866d06f2250454bc5330df222da4a0c6710cea199425f8941098128ee45f84a70cda229c45a88bb116228ec2998a97097d250605383ed1281275635488bb177a1bcc45f86a9117616cc457858506f22ed402085b713aa22f24ffc6cd0d9e11224eac39f113a07dc16e8b4e8cdf27540944337916619bc45f85b3115e0cdc473c39f11390cde05f86a911760de433a866503ee0cdc3d688e711aa0b744ff88bd0b6e22e2473c1f70d5222ec1bc87ad0e4623544ff88e717692ef62db88bc93ff19c433289c1116216f445e86011485252e37c88bc8dcf0e8444c466f817e1ab435586a9117616cc45783790cde19d443987a70f5e1f043ab86f30dce22f42de88b1008213b44d5812913fe05fc28885211132252c1c18bb9871a22b24a5c09902a6252c08145b38dee16cc45f4ac78c6a2c940148701139605dc07345b397721bf41ed825d0d561ab4354811d06521a9c45b88bb116a229c5de88b30cda18d425f8a97158e0c9c089896d1062245c1b082550b66153c48a83d6958f00a400680e7064a15fc12986990d9a1b3c368844916e610341d38228952f18d40148a97083e1014006898908920c942bf8ac6977b1aa445d8bbb1172270445885bd129d2eee35488bb0b6e253a5dcc70b117e142c1bc85330df61aa445d88b3117a02fc2de89ff16db13b44584b4f8cea19945b68268947722ec45a88a70cda22cc458841f169e242451d850709fe1a6425f84c1176f00a450d4bb5917622c42dc88b88f531ea419b4bb39166226429e88be969f15fc349841f1246242451d84ff169d2ec61f989a6975f02ac05d8716975b106c26640a386be028c1ae4b8d971a0cc25d5cb19048d2ea6398804493af04a43d489d6974f041c1b14ba583ee0cc24d6c6b913592e8e02287310e492e8611e8348909f0c444274b9f83fe0dac1324a1d86d628725cec6b91211281e1b58a06973707fc3938ae297330c241b4833286a308f450c434986a219d41a44b978d6e2e56129835e94df0dac45347d78f52049a397c6a90ad60dd41348a6f00761f5c1db47058e0a1cba5c9c0bf1129295e52b83b69273031c059893901292e4637988bc934722f4316c6f3117d084e109862d13452e3e18486b293d300fc4f4484f877a213a5c6c0c106192e2e02f8138971302fc2594b878e121df41234b858822207a518c20514612e0e1858b3e97030b3c3314b7f8c122df61f98a9c94e3167422f8a7096ef18241028b7696f718245bcc6bd0db12dde360869f146e23cc36c4b758e721d340814b73968a0d7c0f382cb07ad1db60fe81ed0e1906de3b681b6959f1e2c5674abb8d5a2aea5b5c053026d2a961b58aa4802b1a9400a4a5f86d2297a571c6a315c523de1b588f693af1a8c4eb491986ee299a43ec0ad10f918d624d89188c5f) (ReplayFast.packedGroup 6 0x15340ac80a485330d0c6148276848708c459a80ed027a0134135894282b70fcc2b587c310720a641c041319176078445386f7117e23046018895072222b418883a3113a0f6c1e983a50e161bec45e8c2107ba129c0658bd5067e0d042e288b917be17244588423068e25d445a815b0d0e1a1426e8983048609240f38277051604c426b854d1642067e22485370dc1056e4c48b2102b6067c177824904ee04c426b84db0a821a3c37886e10c6e289a0cfc8ff048604342a7819e848723fc4c18079090e119c2b341e18df622f437b88bf07ba0f8438583db03c2090c2df837484870f6c38583e10df60f7437b88bf03c20dd445e85c91162090c195c5c51171090e45d856b07b61c2c1f086fb07ba1bdc45f81e11146129c4ad8375112a109c1f9824308460cbc1968591106e2354117832b0ce222d2195c48f182e1b9434142bd8b9222c2121c8bb0ad60f6c38583e10df60f7437b88bf03c2228c1ba8895084e108c33888b508360cac27089b10dc61cb440141e5845e23a460b86e90b4907861a288bd112a0ca41c888ad03c209741be87bf0f7a1e040f2841717b5079660f88b5091e097418d83a3113a0e9444c8c21068a129c45d893709c2306445c8bdf0ad60fcc0f2834303d22b5c2c8851f0a2624ac383827f0bf218f42ee41e58ad6138420d80a717aa26c458281d51006090c47482bd0b4907861c8831b03c205b635b8417068605b45d38bff020e308c0f2416d9472226c18d83a3113a22e40fd84a717be105c1a186b707220e9444c842707e62c5c21088b5091e13840b6825504a623fc115801d028105b6555835f168a041c1eb85050c9216d42b4868d0b221b8441f85f111e2277c497816d095d141629b852b0dba11242528aec882f1adc5ea834104a615fc61241e187220c6c25381e1060b06fc1a18bff0b860c6c1a18225042a079412c807500be2fda0f2c10706360d0c1d28aab06ba1a243428bd9014a29b42828158837f18743d5831b01b60d042e18a710b3a108c5368413137a1b3c23e81bf0585078645d889b072222b418d83a3113a0e9444c8c21094e22e45ef899f0ad607ec45884830586150409a8beb184e22d403b848f0aaa13cc29586cf0dc217c45218837108222141ea879d0de20c5c18c82a70c7a019403388ca826b0d045ea831b09060b0c1c881350d72043c2a78aab18360d8209ac31b17aa036c24182c30a82226c1d1889d117207ec610842503c2079434381e7060a24cc4f98135082e10f2182c5370a561b7c2248555051617ac03983050cc5079618d8aab168a04bc2aa852b12650786241823104a207940f088ff126614dc29586dd0dbe105c224843d0bde00b431b82630f221bc24cfc31b0746227445c81fb0ad6129c5ef83f30b2220dc4748b1f116a1ae4087899f07223072614c04d1225300e1ed8c0292eb0fcc2b5888f11121f2c41c8765053324d414c8590868f123c270834690cb21fc4958934865713841f9832a8ce31ae408789bb0ce225d4251800d049a23fc594432b963e0cbc1958864974f1adc18d8c27068609545d38bfe984b0c6c6124c2791fe04ec0a0810b0ce9308e6118360984b0e445b94c2397b209541eb4c218d8e0e4445642c38abe159429b852b11fe112459086470d9a198c16282c705860d7c34385ee983f0c6c35c810f17d625d45ea4c1d97d62aac1b0854f17aa306e12883d6837f159c0df8554926f24dc4584c198b8a22f24cfc6b9021e28ac5558419133d305e24784e117590dd644d83751145305625c889a982715ac5214c11885a12da4e3c6b7138d30060da873493bb033c44c493b817a24ea333c5bf0c9d065e18d8343043a083c25c88570226128c4b680a5059a065a24cc66713b90aee15d85a6861b0c3424c83d4927700d409647a386ee0b640fb83e31276274a0a9c4910926054a172c7a305c911561878c0088a3114422a858e95831a940598ac1151524fe49f8b98902f00fc5844347883615ac3cf8817108a0d1a607c32101960d0a5e1c57917852f4e38b876895730d0c10f8bd295632ac4579480b818e0ffc4058ab8980302cc6004ab9818e2ae2545c6a501662a2a606c0cb0946042409e8059106116560fb82608b1f163c334859496271a8c589444f889e1842605c69f117d30262478493020121d635280b310e9300624989ee946708f45194855847a213a100c2011801184642a8610969b1a2c5a64c07818a234a602c6cf081a1312012c025082913d622a84f514f5300e44d836f915e0dbc4534c0187fe16423f6c2390fd92f7e5ef88b297ff089410a800c97fb2cec01584c297f708141984bf989be22ca4d8c6a113610e1e12589a50af62dcc1c381e697ef032c083813c97eb106c4584bf381ba00325f8c7430d0529de1858a768eb31a8c33d86770eb12bde2bc85ee9567127455944e59102139420d8af697df1a8c4bf4b178636043c5f58b2d17a91db63b6830f162d2fb62b58a9e97d71ae4087813d027602244b34be98f421f1256fc6a5018a2b7a5f3c7090efa090a5f2cb33117d2f8e37a88be97c3129c4ad4ad78ad60fcc56b859097bf1a8445c4a7795a225fa4b0c6a5118a23444b042c9859229da5eec74d01fd2f6e35b824f1556041c18d84b90685285628c80c514291e963d28282971b06940d887248edb1db45c68332965b1adc5964bd980e6)))) (q (q (ReplayFast.packedGroup 6 0x2c8442488c882c7118425f416180b2013459d40a58652029437b8895116622fc06f83db178a14cc56688490df622f459086e082bf036c1128342814b029435486ad1146225452688bb162e229a052c76b1146029445d86f7117e1bec45e815f018716fc44d400186221d941c1827b04fa09fc0a48147029600041f181b1171a058448f877f0e1a182c1638207054e1e6c3dc400186221d9413e827b0f9e1f4c47182e9058e1df43c1870900e2030c032820707fe000438e415f91761c2c37d88bd074622741c888ad074a2264610889507b6097416c816d114e16dc188889d05b222ec3858557023e1bec2538bdf1172057c3e287c90f821f0c3db83c902a21f3c44482e9109e233c1f181a503622e3439c80710e9620ac42d8c090f4215b432186f102c6052405880fd082e150c289854a82c73024584810101860ffc26584b482bf227445c81fb094e2f7c18882d9023e1d941c1827b04fa09fc0a48147029606fc33e82c303622e340af816302c2247c38683fb0c16251425b42c3913a0b6437d88bd07c61f3c3e887d311c61e2c4278a3910a21c5440b41bf86220e0c0a381490eca09f445c81fb094e2f7c16c811f037e0f8c0d8885c837f0c443e787d111c60f54174848d091e302407688b50e92248c3848715116105b61c8831b02d9029637b88bf0df622f41d1889d072222b41d288991842225408f84a7014a229c18881bf113617142e48bdf117222c42b583f3016a1ed4174884f048208fc16187c512561e842c889350922124c103860b137d0b0e05a87d1023e1d941c18149028e0b0c1f181b1171a24bc103870c858715ac16f82970e7224d43a6883718120f520dfc391115a0c441d1889d074a226461082d9132e1f343da87b90f861c8c3b2838304f609f40a48b8d0e1a07e44ca40a58dee22fc37d88bd094e0c6c052889b183e24dc2e288b517be22e4270841b0ad60fcc09a88d110722b6c19e4135908a20442d286e915e902962cf86fb117a1c2c253825d037e2f7c38586fb117a0e8c44e83db094e167c12e81bf117207ec2b582d906360e44456811f060a164454483f31162120c09a8c27014a0b0c5f58077062e0c642aa84f3107d02961d1889d094e167c12e81bf11722a240fd856b184202943e2878b0f4209842488493046e20fa182c3a3113a0b6441b8841065e1f520dfc31b07220c12052c31b0b3e0e8c44e8391115a0e9444c8c21094e1d941c1827d04fe050c0a4814b107e22e40df899f0686072c5ff8107014a1a244b3483f8ad607ec2c8820111990cbe37d88bd072222b41d1889d05b220fc3e0859f074a226461084a7034206940d8899f117215ac0fd885d0d020c5c18c832e933f0c6c0df834317fe041c09d492f8ad6217241fc27b04761904160432f83f61c9438680c307fe0194100892f107e182c2fc88f1065e247a42ec765070609ec13e827f0292052c0b087350e12247c1fd860b125d20be3c2885c8fc3181c2c5476b91461b0e599875a8d6f060c04c8b74832b1adc0ca42c786221b1c163884e8a8706945c687df0a861b0c48f84910ed5150e2a18719105e1f8448f45438922151c2a184b707e613c23f0c54b07f2123c25b415b891e1f8205ac6a102b5006605a8018870f08441c34873851221ca31cc5f50c711e463588a3289bf137c3c847818d6e1e024ccc6b9178d1f8633987e092eb1a8c58d45898512162200cc3f700310e1e192838692a70c945b9493f8d4624fa4a1c28914ed22063508ad690171a84405487389be2b7a272c6af09c9215e35b8bce906b1ae442b481b8d6e2e52403c6a3173520163578b5a8c731b2431c44eb8d5613aa3d9c2890f651efe14488348f7b0c3c56042018d4208023c8c6a514290d9635b83648f030c9452a477b8d4a2e22396c6af182d1c1e35788808dcb0c945cb436986d22aea371c1c916d5084e2bd82128d070a2440d446385121dea012c4630049177633e84b68a0b1adc45d44178a3e019c0b943e1835a02e409343dd8d7226621e9c4e10d42234c48189b086fb13b40d680b9100a26c21b7c1a918010d1e1848872867b13844d841b787e61a9416c88510c160f8c01f817f036e247c062832f8a2612da196ca21099d0bbe3aa878b14810b1e1c0824583ae0912133c04104cd0a7e33e85a6823f04c41bd889b12a604c41bd889b06ee228c1b888a70eb60e8c44e86d50636129c1ed86fb117a30842e288b917be2f941d28391113222b40d6811f068607a460a85bf01720fcc27688bb0ad600642c8829f107e25b447889b11169047e08e84a7023e1adc1278298823f02e41f984ed0746227408e84a7117615ac00c829f05321ae445a841b1362200c404822f0fce280408f84328033019410380370032291214fc3f304620b1c2b582ef1006203440488e90ece235440389350b2218f4305829f02ea05bc289814911950bbe1f98231058e12c425a851f0a261a04249815b0e2e21143fa863d100d0b1e2b581f3110e2d9a14cc31b06be0d8c5a2809f09720e441d283d701d20b1c121c01b04ed078635c89a510ad04c637d88bd03c2300c2df86fb117a078460182bd026222ec0f088a70dee22fc4608c03112a0e444568311074622741d2870b0df622f461083db06de0f7425384270846171445c8bdf068e22d426e898302b61ed41218299182a0cf42518c0d0212) (q (ReplayFast.packedGroup 6 0x1d6c0218895014a0f6c4a78bc50a6624040b6813101b2037434686850da200341d4824b041a254a0d8c75b02fa225402180a507b62f1429989010362003437d88bd090605b449980d911fe04bc128835d07a225a416783a90c4a198a0dbc25106b906c606e8b4e834b14cc48080c3036200320bec895008602941ed8bc50eb614cc480817d018600340d286fb117a06c60b68a6d01b20ea436686cf042611220d2c04307b62f143ad853302fa1b440cfca6d129d030e20880c282fb02941ba804311460f6c44a8bc50eb614cc36a88b90d46067c0be88ad0d8e0c2c37d897f058622f43d387ad0ada05b409887c111aa03641d4868f0d9a1b3c1c18899052612fc224814b07da112c308858e82fb1d6c02183db02fa2f120cfc04307b62f141d888ad02fb1b444a781318a660cdc0d288c881870374263409580560032021c0a511460a241ed8895178a22cc4ad86fb026222f402186f7117e18743d5809503d217142e1859d0b6e226c1f688bb03ee07f444e8393074e22b444c83b10d8e0c2c06288ef0f4e1ebc3d888e30f8223c450e8383114e052c0a480c30fe612dc28f88e4818722cc246848f02fa22d204ac0430df622f42e180430df622f42e280a511460a24459895b02621bec45e86f7117e150c3d388e30086226c04a80c3114e287407fc5b71175030e04a88b1014a228c44a828907b62f14459895b02621bec45e86f7117e150c3d3822f0f82010c30e85850aae0d14061867f0cee067c28586e10d1e1b3436786d102fa112445688b508960e0c1c084e109f2176c0ec87ef0e261d2c2ba88250e5a106c29385491402052407f419f8cfa19dc45887ad0e461ebc47887a7110a22cc144819f116a05f434785b714da22ec2118539145622642a080c50de212dc25985a1085a09920cfc67d0f5e23c43d3822f09c2115425783ef07ea16dc45d872d0a8e2392061c0a51146225414488b312b604c437d88bd0dee22fc021861d0186142c370868f0da205f445688b5091e1c52061c8b1112a1bec45e8043018622d40be88b1014a228c14483db178a22cc4ad81310df622f437b88bf0a861eb439187af11e2010c246868f0e2a29b445685390726226444e80c505b212dc259842d04d105f64dd85b70845030e05288a3051222cc4ad81310dee22fc2a187af11e2123c2708715099612ca04ac8b1014a228c14488b312b604c437d88bd0dee22fc2a187ad0e461ebc4788043076222b41c986d1072a22742db8a6d11320b6445d850b018a09a41308039007e08dc1db870d0926304443a40698e222f72021c6fb117a010c45d80c3008622ec37d88bd14720294451828907b62f14459895b026222e40ff86f7117e150c46387d30f5a235439187af11e21e9c3e088e30aae0fcc3b1858f06ce19fc33e856d0ade01a445383b308c60da411c81b7113a0e4c4568383070202640c1830480d322e405288a3112a0a241ed8bc51166256c09886fb117a1bdc45f81ff07e60d9c2b7856d0cfa19fc2a187ad11aa163c2f88763118e1f4c39187af11e21fa43d38885045e1f0402188bb068a141404a810f033e22741c988ad07620e0c034841903ca15b433e83f303fe163c062814b029212dc2278451086200e453d4069937626f451584dd02fa128c175823104a60954370800d04ca23fc03c855900d223b20cfc3f30df60b644288261005a00fc0cf83e3034204e405384b70a16159c2b084870a82153c03c86f1055a190c4178246833f0ed452b417d937a2624597819e812b15bc2b6867d0cfe0fcc2c78289112a22d4270833d0f7a12bc40580c50e1a1c44285845109ea22643f7874d124e071427980950ac205f42aa404391721bec45e81b10dee22fc02188a70b9202944518895051222cc09886fb117a167c2b581b107b62f144ad88b108460fcc1e9893f116a081426e889d130610ac3d388d3018a0792215c8b30df622f431280a511460a241ed8bc5076604c44ad88e311d22214231836901da135c2a085d70b4a1bc433c86c70996234c2d187af11e210ac25a45d789ae153431b866308fa156422486cd0dc1168e312828911a61ebc3f485d70b461bc4363871c8baf1694218863717790f4e1f9893f07a608140628425913a07961d3889880871bec45e88b90362172444a81b104ba167c05288b311460f6c5e288b108460fcc33888b5163e138420d81e5041207d43f1880300862a2c38241e5883615ac14481e486cf164446b854283630294451889b0362229c1d982068363225405288a305120f6c5e288b312b6226c0ff856b0b3e1bec45e81310dee22fc2a187a70f5a231c3e0872311aa1f4c1008ae30b220fb41fc83f3116210944be8895021e1ae444c86fb014a228c14488bf026206c41498393115a0ec4363830b07060e040a585d70c2106c644c83db113a0ea416c832304d20984118823b06ce0eb41f181b117522e32212c0a511460a241ed8bc511661bec45e84830262256c45a8425091e10f4016826905b2227438a871d872622b238ac6c71285150e4bf8331099722b406283fb872a2262197c40d097d0c16182826905b20b8c3d243058072205a161c6a3128612344ba41bf83fe15ac3518207115206fc29988ad12ea1b1c2468942840f23dc4198a1c837f22a43688533119225d40d2c6230c2a1274224404981ba01220b6cacd0a66) (ReplayFast.packedGroup 6 0x22f419a855f155a1e9c2a0854f02ee074444286f1075218dc17d40e18e1603843ad86d1016a14cc0cf40e18eb61b4405a86fb117a04c438540b580860004451837711621d6c1ed88b312b62f1437d84ed017e22f405a889b01c222b41d886c7061624643d387af0f5a231c3e088f111aa1f4c1c18381024e22741d38899035a051c4f583e3007a0abc1724127915a155c45188b31162256c36a829304fe0ea40ae832b017e13b410283f3144612c433e84910b26182c53040e1816a226c3ad8001114622cc37d88bd1162010c1c9889d065602fc2768377040a0fcc19887af0f5a23c446a89b2816b00044518043116602fc45884ed12b60ddc144809709921d6c02089c1016a22b41d886c7061624644f587a70f5e1eb40d681a9036a238c3e087570e4622641c0838302520e9c04c889d04fe09ec13e836f16ea2a844a4877502a60f5205ac393072a227444c81f716050006385875b1162010c59983a3074a227444c81ad0df622f400081350c3a171444d82d907c61f4c3aa8a99116614cc19788c880031bec45e80430eb60e9444c81ad074622745998097116204741ed88b9024e065444d80010a66126c59284bf088a11f4230883b00ea0c0433386628003010c458875b16660e4445683a3113a0e9444c81ad1172049c0ca889b0df622f43638097023a0f6c4598bdf09da0fcc05c800105ae0b7c0cb850b0962200c40687c10ece236c18b80e0800302e41f984ed035a065436383e30f9e1f443e987c111a21d5425a83e1025a1a0401b8383016a0e040a3800104fa29720cbc8b911660fcc5ef8391115a1b1c1d288990746227459982d303b21b842f88b210c2a12842a685090286065c453831107061f143e483c91256054425a816f0cfa0a742c9419786361ae40cb86990532093c125858283b30e9436686cf0db6112423e86630b7e193c03a883a832b010418241358eb60e4404b804307b60dc41bd88a71136098435c8387116626040cb41278eb60e4404b84c900860f6c1b8837b114e226c13086b9116619b40cb8533068202941258857184a1a3409885ca812f1bf445b819511461d6c04b804306ce227431583a7113206b405b86fb0f5622f4093853311921b343678449081a11f42ce82a908d5049e09388ad032a228c18581351162010c45a84e712b607644f5804111350d9e0ca81270eb6025c1ed8293075214e437d88bd14da1b34367844908fa157c569856683b3076404b41958e1604d409388ad07621d6c04b88b1008622d427383a3074a227444c81ad0df622f430e85c51136010416c83e30fa61d5454c812d1166029c29988c90d1e1b346024135812e010c1bd81d91135049e385836911462934093875b0da2025c4588043116a139c1ca8899016e1bec45e861d14da232428588b30b6e123c4b088bb13de106c33f8134824f1d6c02183770722228a04bc70b0eb6010c45888b51172025c4518127115a065445986c707621a8c1bb8367149a1bec45e837505ee18941d388c911321b3436780b7089223bc23e87a70cc623a42df88bb0c6e273a1bac8b1116a22e445188ad06161a8c1bb889d040a25fc3d387c1070209fc13e81bf0d4608144bf87ad11aa15ac4af894316be182c5544195891e2b1c48c41279172025c45188b5032a22cc3ad86d10d46010c1bb88b109ce0e4c1ca889d113208140d680b706621ebc3d6875711aa049c07c88a706461bec45e88c90be22c844af849d0a0a24542b4858c832b010c1bb88b10eb6123c511880d0f62203c102811f8726227204bc70b0eb60d9c4588043116a139c08e83db06d222b41d886c7023e253c1d183a5113a22640d68195114e0dc418880f9075e1acc16b82df0f6e1eec3e287570eca0e0c095812704fa051c04b8abe832b14cc18d8195167a0d0c262821d082a188c4f9847d04da0d7c5a2898317020f5a0cac31b074603940698341001a26a412586870d0a079c46485e50cba0a3c5858276823f1d6c1b388b91162010c45a84e7149a22cc08f83a5113202e41be833d01da03e446888a70636065445d856b083604d21b3c75b1162010c44d804106f622e445a84e706ea22b41d883b511461bfc351836716060b6421243b580820dec1d183a5113a22640d6830486eb1d6c45c88b11136010c02088b509ce0da445186ff0d462c0c1fd436987221d6a197c68f0d9a1b3c197436783fe29240ff8bee860b0b645678850858702dc156c9d106610aae30685fb0fe90a1e369882c84c31bec45e811f0d5206fe2df88ba834b1ca43fc847882fb02dc3df40a58e022ce2021c3db014a22545e2804302fa1bec45e875b034a1bfc0df82138b92226a0d2c533034906fe0b681b101ba14cc0f488a311721bfc098820511361a3c36686cf113a12fc22482f7139606fc14388fe83fb14a45dd41bf804a105423082aa836303345f9417d82fa06fc4a881b0837f07640be41b182fa029445181b1114e0c241d9889500860f6c5e2875b0a66240445c86a30df622f40b6813101b203745cc868f0da21b6c00687a7097e22b41d4820d0f82009417b876504f20aaa0bec04307b62f143ad853302fa06fc45c81e591861a3c0cf41bf8086029445183db178a1d6c0be889b0362229c46083b30daa1bec45e81bf038b16f445d41a594da1b440d241b1836225440d881c503b317144a741c58362))) (q (ReplayFast.packedGroup 6 0x115e167864e88a314844b0444f80b2043c502896f179910c625e8140885701fc21a442583fa1fba208c30b07090c36144830c858713bc02082c2881b0c84498440985ba2682202c14910f90fee019872085b30b6443843e38f6a1aca1f0c83910f626721efc289061629621ebc1f705ba0ce44a382a68213128c08484da876b1a6c1da8bec87530ea4378867d10250f4e36383830eca051c0a4886687a306641e1cb2916550ede54f83b58c122d8a1d9c6a310721e7c5af83ae876310e426143af892e12545548b470fc10ea644686f0874f1a8c102837506720fc41fb87a715522d22080c34f0696061c08043a58642034c55c417d969603e40be43a38452077449643958ad60dd21c9c6930b0203821c8c697091a27dc1b14387847616aa1bec6a311f10dde20d823d06120a2419987a70f5a238c4748723132e0d3c2d48993078a0f0c07e85730e1d0dd6351897285f707dc17d437195861b621b7c7db0ff50da6369869886cf1514269430583ee0c241b5823d142e2642180c30b11f10bee02082ac85cb0ce449588fc85c7058c31842df8886111c31942d992e20cf216bc18f02310b0641e858e8313062434142af86360d7a0c0c181155d0aa640c884d15e10a7605b88d285331824130c20512bd097e2b583ed0b25049e09388d283fb082458a41eb81f21eca0f2c75302550766283855483a308dc3a241b581721a7452541ad82ea115c36c41a9840a26e20cfc309061622920cbc27b058100be360802e83270c2c4f74177892212ca0b6c1eb026b08dc44341318892112c48f412781f21f5a08fc371114d023e53d859080870c5c399402f86162b4451a4001805e1d6c0b6802f0002010c45c81e50eb5010e017875b02da1c2c09888a30d46049c453875b005e0004021811f026a226405b8a5f0df603e437088bd116a120c0474131805e1d6c098816d8a661c2a098c70b00861d6c1d28899035a0e4445683a3113a049c453802f0002047c37d86e1117a120c04788b50b920ebc16c889a824f010c08e80010eb600bc093870b081214cc57c81311186131c34b8689093e1274591859d004e00340ee8a3e824f1c2c3ad86d5005e129c0938bb3026a22620a9c67f0b2504d6000802f0eb61bec45e816d02ee24ca093c70b008606b40ae88b90eb600bc000811d07b614cc08f86fb117a05b424180a7119224cc41d855f011e17c45908625032601d424e889d097e1c041f68a1b024e228c09a83a90d46274c3d688d50b2615a42b585051229049e021811d147a1d6c00083db16660e442e483d711360d741bd82d903f608c446e83e2823f14cc34787eb13fd00be00086fb117a170c45986fb117a1d6c000804317be00bc453837107661c2c241811f113214e41d3889d074a228c09a8b99118e1f4c0a98566823f1bec45e8001114e1c2c241875b0766010c1b888b9035a02e408f88a3026a0c245cc893d0f4e0b4c47481a9113a189433185c90b7a18dc44d87911175047e02181ad0df622f4000875b07220e8c456889d0b9216f444d87cd1175023e59086df131500be45986fb117a1d6c0008043024e00bc04788a30e16120c09a880f118e1f4c08f88990a720e9c2b3889d02a706840da411f808622cc04788a3024e0a243ad870b0df622f40008483026a203c46387d30f5a23543d781510eae1e9c47480bf005e0d145ef88b9035a0f8c08f85bd117615ac0a98b030246172415a8591113612b417186b702e1054e2b582d3051206a444e86250cc6172431b85a704be226a08fc04309c6047a047c75b011e0e9444c408f8e1622cc02180b9035a05743ad802f024e2f7c37d88bd000204741ed848318420e441d188ad113a067c0cb815309c622d42de88bb011e142c29b852b089206a42e983e30f9e1f4444287610de205c40ba8a910c82052c0e84153808600043ad88b30df622f45ef8127005e0e4445683a3113a065c241819f184202e40d6815d117204741ed8153116a16f445d808f0a1614dc29584490ba606a41f187cf0fa222143b088d10de205d454886cb0c8207460318a8e811f157c2b3883b0a9a01d40478b210cc61b84366864e832f120c0d681970fa206d61f181a985b2084a0cfc6a90389065e46887610aae02e42a0855f0a1614dc2958a93152205c40ba84490296019c2e9891c805f22cc09386fb117a000402186c3114604d4407804300021d6c45986fb117a0eb41d888ad0d86228c38580bf090604d4191839511321bb437583df024e2f7c45c84270f5a1c8c01784e30b7a22ec3978212805f1ebc47887570f4e08bc09a88b3114602fc1448bdf16060f8401680ed005e22d44aa8af507da065620c843c823f123c021880f0f5e23c44d383ff0ef602fc53188c70fa61d5c3ad8001084e06b458183e10a260f8c07980f714f61c54456811f01021e8c16b804682a71bec45e8001024e1d6c610839107460e94456889d1132084c02180b9035a123c000842705b20f8c3e787d10fa623445428755096a298c36583e1104224ec0798481080629ec13d85f90c7e1dda09ac6ff042504c6349857903fa230a093c04306f6098444d40e1897e02d62028448812f01f40ba40018e1602d43ad853300020cbc0cf40018eb602d404b8635014e126c29984bf0002228c07088ad06161b1c1d8804306ee0a2408e83db11722c9437d86a308b6) (q (ReplayFast.packedGroup 6 0xde438889ab138622f40d083fa83bb16bc0e481dd09be1c5445a41dd88fe159a0ecc32f0736256c45186d1115a0c2c09681e90742226445980c506721ebc47887a711d208bc36686cf0126097422486dd0d1e09640ec88b1084626ec45a84df0e5a07342a0856308fa128a0ecc2890d1e170c45e863b03b208c40ee85ab079a0b1420c89bb07d622d426f81cc83b31a143488b4507ba0d7c45a81d914160f9c26f847b0ac50966197839b12b6228c36888ad061604b40f483a1113222cc06283390f5a1c8c3d787570f4e1f041cf889d01261a14348889506f2031412c88b109da0104337425986f20c2c2e188bd05ba16544d08269046208dc01d835f075a0f4a0eec1dd04b10fee23e85668127024c44d41e1800e002c1134093873627fc1cf83a108960cbc4ad812d03d21b3c36686d10d761a1434882210422003404985c50b8e22b4459889d1146226445e88b106160a2406283390f4e1eb43e088e902620eb41de88a706be20d42a18231116a18ec362413187060e040218147029609ec13f81311196018c1fa83fa825b078436888ad0c8a0c2c1948001065e1b3c36686910d1a22cc59189ff115e226c4ad859d07da101c20788b108be0eb41df83bd114e188c1cf83a1113a22640fb80c506721ebc3ab88f1025a22542d689ad09be22d2096c0c506f213b4020895514d21ef409646238da222b422f83bd114e0eb44ff868d0d9e2c8c2ce84071162103c0f0889b000222bc19788b30c8a1a1434880ff117a0e8444c839f018a2274388889506c2041c2dc445f93fe1a343678b230b3a101c45883ed08961914194832f12b6078444d88b30da222b435d8001115e0c2c1d0839f1132227406281f706721e9c3d687c107060e04021814b029209fc465806500721c820f0c64505120ca436888ad065e1b3c35d868d0b8a1ca44598b2313fe256c45e859d0b8e150c225846907da116c22f840f0c760e8444c839f018a22740f088a7077a188c44786f10df21bb2311c30b0f621f2c19c83830702010c101814b029221aa0f0c8b3018a18ec458832912b60a2435d8623112a13b437c8733102222240f086f10ddb15042af41e1875a1bb40f0872d11691cce18588c511a20ce454589a7040607c433e8491119609fc2fa87768e5f0e6c394c001115d191600088a3073622ba2d6c1cd0e5216b407546238c461a1434886448e531a44346813b0216041c00681410e52017c0f38075051d1ca6129835909460bc41f54069830601a238ec84f069e22ac449471587ba168c4dd40e782ba039a389cb230b391c461bc870f85ba07dc56a8ba4865f1b74197470b838201e2382c31b041e092c4d28b451416257402b82768dfb073409d46fb89362ac237bc47d0a62157a070c0e10da6185437046e5839a159a1bbc36b06ed0ebe34d83ae858f0ef4163417d865205f2159c6af05650b0e1bc82c2876f1a6c1db412786da049a1f0c69b07c10aa635782a8805f0a2401746e38d5e2eb21b3c6ab06cd06a630081a88c47072431146db8d3e25fa180c6a30601155e1b68b8e868f0db41a341d38aae074a244c557091115462ab85508aa7155c2a945658aca22da2b1c563116d15862b088b68abf157c45b45678ace22da0e5c1cb116d073e0e788b68383070445b454d8a9a22da296c52d116d14ae29588b68a5314a445b41cd839a22da2aec55d116d11fe23f88b6890f121c45b4485890a22da241c483116d156e2ad88b68ab3156445b454f8a9e22da23ec47d116d14c629888b68a6f14dc45b45358a6a22da299c533116d071e0e388b68da71a3c36686cf01c1183e3c6859482ff1094307412d825a04a40bf8b748d87002c00480e68cf7278433d4133979a0934099896e88ef14145ab440192da0f3412c436f889a10041b784768d6f0c6c4b786e3179a282c4f3813685331a7c14c46b58ad62da44af46b38af6003226dc4db0d311a9e34f894c8d27042c1e1467b8e3e0ce233cc14b02e119c61b988548ccf14845bf441f83f621c2084c41f0211057e18d815e81c316cc070457f8d9a13742bf85ee8c9f02543f2464b80860f4a324c6970d1212ec321814100a6191650589768c871a2434b8bcd03920f344bb463f8afa141419286988c6b282c1f5459585ba1652315c10b06b918961c788ac8a2f2a2c0638a7a87531a8c13042b38d8e0efc32083a8830f08bc4748516810308f41b5830905120d3c50e8187132a2e7c15980811745188e17e8a0282c711940b14611893615d434c45db8a421a74062859f06721ebc46388f110fe175e24c86d88b3f19ec34083ca88af167c22b43a3874622ea2e7c9c71175173659688ba8b972c5c45d45c1976222ea1b2c365117516fe3c088ba8b7b167c5e045bb8d4e22ea2dcc81b117516de49688ba8b6b1b9445d42c98b3e0b222d8cb2f117516be4c388ba8b5b167c470425584aa22ea2d1c5b11175094e12988ba883f107c45d45a18c9222ea2c1c5af117515fe32288ba8afb15fc45d424f849e22ea2bbc5ad117515d635a88ba8a8716ec45d45398b8222ea293c59f0b99141e2dc88ba84b3167c12c425b8b3e096a27ac5b5117513be2cf864a89bb15f445d44db8aee22ea265c59f0c9d12b62cf85ca8847167c21144a38b3e173a1bec37313ad05de1be88d7136905ae2888176825705ac09544818082264a235c69f1145) (ReplayFast.packedGroup 6 0x24005827707360c6c44a870516ae0abc4d4805d079a02341cb839911320d8c517828f06860bcc24d80e886c7227426488b1117e1af418d88b9095a0bb4459866d05e6115c33181630c650bce2c087a90d310bb6276866684e31ca444d830f049e09c445882ed05e6227417f88bd112a0e6c4518925065226d41028841071e1ec425c88ac85db22fc17f8b9084e3093c18788951136109c39482ff05e6257417e88bd113a0f3c17688a304e204441ae80ed022a066c0c788b509ce113c5a2868706c5113e44a88b509ce22f4213869506c7268c31d86f9100a20dc4da88b901aa15945ae848b0c521672176c89b0e520bfc25288bc85c7260454a424f8e5210bc328889b061e113c29c88b10a8611dc45c862f08ce0bb41b1849b049e16cc171424f8ca20bb4282824f0b82286c27284c500561f921b1c505049e0d8c2ef85e10b6d0d8e31785b30c621184262836314fa246a262ca1b103e009c12142ed8a0a093c4ae82ed079e2d141ae8695022a214c2db447791360c3c217844f08ee141412785431172119c26284cf0636173c54a83cd01ca034c51f800d093615f40f3863f0bda0a3a267c44f113a150c44a862d1172228c10284cf0b9e1a4427286e0898b226c2a188b908ce10bc28284df0b9e269434b83271436025401384c509cb2a5c31644df83d2226c1878543085e113c44e8895094a133e23b88ad0d8e0eb445c860111460c2c351862d09721e9c3d687c111aa010c1c18a530b1e0e841f883f70d1a226225cc8a30d460c2c19c80b70dcd119e187889b085e113c44e8477115a119c45184a5873618b2242c7af0f5a23c446a8abc88cf22cc350830b040a04b44b181a8889f0e7c316442f913606fc45e436789be031403641db84fa076a09bc6a3026d0c3e44d80590e5105e621084f4825f072c0298091028204bc0bc8566841b121410642758f0a1fd2137c14b028e247a135c67f0cee0e0a110c487012108462438566841b121c25641c3879e18aa09bc30b168104ce0e68a28825f119c2b340c987e2182c21740a1839a050202cc0a1116208440e1805901b228a202cc21104ba04cc0978c151146035445c86a3026e15ac05088b1089e22d4459848f0442032410685c9113a22f44da883700b20f1c1ef88ac80b304dc12e8133025e305445180d51172084445982210192083444e80a11162172445e89b5106e08bc22788b5091e16f44b58059134a03b45fc8b31099d084612e8133025e305445180d511721a8c09b856b014222c422788b503d2226410888ad04d622cc24780c513f60f7c3d3426b84ba04cc0978c1511460c2c06a88b90d4602844588137094e08840538365041a172444e8b411179088605088b1145225ec0e6405980b207342524211814222c42e4838f134504be05088b1020e25bc5e6864c81430284087826a814309bc05081c9141609ac097864303860734083813303d204dc12e88b5182a2264451827512ee269450d80950442130c10888b884eb106c2138b3110e61be445988bd0b8a2ff2137c2750265084658f88b28143028450584a4814302840a081370b7a04cc01380a704d6041c0768427084607a41a2825d116a0cec60a800d0836228c0ea820d042215141b3889d1172204440a856b09ca1a8c41c87ff0b1a2d7c2d285d50c820e9c1878be681430504135810b12ba041c252835904de121c050856702f6119a137c133004e09ac0838427026e003410884ac84d725bc5e6813f026609ac0298a0b06b904ce09984b9027e1924099805304de18d2326c059027d12e6324824d097119263c0895d07ca18aa25cc10b06b2263c03c41338ec204ca252c3eb163a25721b2c1b1116504de1278365026e09dc02680530747286c2d7413784ea04dc35b84b8826f1e2c0e480750a8606fc1278505026e0f741b181070f0608342be83a30c9a111c2ef85e9094a192423b83ab01b20502324c5050b82192437044a5894a18fa3c1c24f026e14141b181070f1607240068357804e050216cc0c505b104de19283270f1607243c18357026e009c006478b94161e0e1b281bf07d6252c0e6478184ee04cc02986348eef131c5ae808d0281102e24f840b00191dd624185668ed70b6c0dc47638a6624023b0c2ed17991d6e13f827b123d1d560e683ea88ef093c23b474d88fa104a38fc71f11ed1d263da88628e671ae45058a1116a11c5633181bf0c6e106c572895e8d6f032c08386b68e2314cc3704111879e04441ae410580be0412376c1c10a9e1592368c5370dc11b164ae83ea8d271f04325468d8292052c46542eb85d6198a337c1c10c8b073c03c46238a9a157a2d6c09314d911fe11e80410902099c42c81f905aa276223dc8d705310d2e11e831106e61204490834a88bf1b0447a440f80e61a4a203c10f039a04fc4b28055141626b2197c0df02750b1606f8bfd02822f244f24259893a14a446141dd816e1c420ecc31b0a0a1a62098c48f09c212ca049c0930e5104b65c988b28127024c197839b12b604b40f486cf0d9a1b4435d83a1073e112422588ad1166227445188990616031419c87a70f5a238c3e081d914de229c42a83bd0a0e0e0c458814902610766197839b12b6228c36888ad061604b40f483a1113222cc06283390f5e23c43ab839f113a1b34367809308921b74347869103b2141c45881dd112a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c45f88951146093437a80bf0cde0fac1e385c50b9222b445c88b1061615ac27683f300ba035c290806f82fe227202ec30b0175012e4518895009602fc1c780a280af22e42b583f301ad012e312824d00960eb402b404b917a18ec451830b17c2225405f8289049a08c40ab88b90126012c45884ed00ae0d6c1aa8a0b00f60e841cf8899113a02240f4820303e20f4c3e283c9108e169c2d585690cfa106c34c84b5116a12841f6871280af252c028c20d0e160faa025c8a3017e055c492402b8e5209c4127830f112a226c02b88a3005622cc096895b009601441e388ad00ba03540ab88b91252226c1388729061e093c02b802b1166228c096895b00960144505889500ba0eb41e388ad073e227403d806f0113228c18583390f4e1ebc1d087c11132192c03283f5006e1c6a037c89b049e09c43948057114600ac459830f025a256c0258051112a017406a88bd09da0eb41e388ad0c761b1c1858a0b00f60a241a281e904ee0224046839f113a080c0f8894b0742226432587c50f860f2444486f10a82158c037850b0cfa1dea037c8470f42169c247849109261c345f3882900de152a0abc8bd114604dc47340d5878e028e456830b0b8a172445c88b10ad60fcc06b88e680bb228c1e388ad061622fc22788b109da061410c405191460a2444a835d06be03b435c88b509c601441cf88bf073a22640da88030de608bc45e8a010b922fd2028c35f0d7222d4247889509c6028c451889d00ba0fac02881a10a161dec1d0838f1006203444c88ad07be1ec43b385730ae227ec0ba81710406033e033868c80bb0d7c45f86bd06ba03b445188950d7222d427583eb113a22fc44a88b509c6071c44c8b43051e180c60c88b880a31ae4342868906ba228c1f5818f05ae0e3c37080510b5a033c59085530a110146456800b113a22f409b88b916461864284829109de154c16886448097015c015895b11460c3c09688b311361ca4138824f112a1a5418386910d2e0c9c1918325143622b43278051116213b40258a0b06ba017410c80d50b8a16744d18b2307420fac0c782d703a6055c2a68508843322c445c856b07e6035c44e839f117e02ec290817f873a226206bc20506e9012e50d83070436012c45c81e90ad60fcc1ba405d8a162254459812d00a222c42768327064a286c3278323115a0c1c34a835d01da017445f86c10176035413b859d005a17c436c88830e562c3409240bb8d8222c445c84ad0ad62ddc1f986510b122a741ba8491092617dc303817e80bb0d74096805108460c9c19188ad0d2e1a2c1f5818f05ae0174506855109a9014650d8323115a171c02885c9117209dc45e8219026e227202ec55b073e135444e84230b8e172445c8137117900ae02b889b0e5209c4127830f112a017445f80bb06ba00ac06b8327064a286c10f81150c9e13141f5853d03a614ca10fc327023308b41ae40d786ba0d7c399868907d6063c51e80d70a66130206bc18f0742074a015c8950176228c106897b117e01cc03d835d094e2254458821f117215ac351811916ae0d7c456830714362d54025802b113a07a4262850b07d616cc5d981a10ba602dc19c837501ae1ebc1f883bf0782054433c891e82331a2435c8a3d0232001c59d421f841a17144a5421b864e286c06a804a841b073c1f540bb917e228c1d68a0b078e01ec45680bb129617241d088b111320e7c44e832b01af02dc185856b0d46081419c80190d261e9a05dc3c7115a282c0e7853307420e7c44c889d016e02ec13b8211117a04dc45c80930b321c4205dc533011a159a02ec05711361ca4138824f061e02ec44e805d1416035c37a81cf0ace0234421820c81af227437a8a0b079e14c429481cf08922d5450d86f3117a121c30b856505d615542f585e712da035a02ec0bb113a01741af86971436086413b801b003e130a02ec8a3017622741c588ad06160d7444a8689073a226405b821f09860fb410d801f0872017404483ea843709dc0f4821b072a22e2116c2d707d5087e361809f001a086412142178e022ed426040bb817622e40c2c6f3183102ee451846b094e0a2444a856b0c12085c45a86b916ae22b418586c1043e20dc420892b0f820f543d8887f17061b6405b80bb015613dc18687690eba2ebc13e8184843f098445142178dea228c10284c90c121614149846b0daa0a2437988bd019e0f3c50583c707ce172424383ab116214d42b1871505be1552067c35d07d60b5c0e78007001608b413b85c900b9015e44d8729049e015c0f48217043e3054107889d117215ac06788b31302127c1c4839b115a22fc363869b0c120d8c36c887f1256164c22bc3ed09850d8e24f850b0981033e44d872900ae30544b688b5043e22e410b889d061e2254271848f0732226405c80ce851f138c3048b42819f0e241cd88ad117e14843638b3680af1ca418d889b04e2093c1878277051e0d0c17188b3073622fc44a80cf13ba006c074896d0222027c45a896f09c6123c0da80791006015c044808d045e22c437186f50a821592147c72907360c6c44d8271049e0c3c00583630d0e1ae40f383970712115c1478077023225ba22bc6b90012002c138889b0e5209dc22385e50bd6115c4b583cf14160f9c2aa808d0cc622f437c856488af1ae4138889b04ee0c3c08c807300ba113e2e489a286c7) (ReplayFast.packedGroup 6 0x10941fc8a7b1196071413e87450b9208dc44d43698616031414485d307d20ce43d387af0f5a0544478872315221b2c25884b30cfa03fc2e285c31136092c458803b032e2a8a10bc04b0c2a1b3438888b31146256c06282171172239c1b489fb07d307dc2e2889a86d31b3430a86e10a161e9c3d788e311e212cc246848f01fe22d42e285c3084626ec44d88a714de215210bc04b0c2a1b3438885d311ce228c18588b3018a256c102833909d61e9c3d787ad116223c446a83130d9626cc28585c907f20ffc212889b0fde1c3453d827d0e8a08dc0e2404b9642112429b804b039a0fea025c5370b5a22e41cd88a30d460e3c456830b11ce08141d088990896225405b83390f4e1ebc3d687c10eae23c446a8535042e22cc1b480bd0d9609840aa83bd077e0f04453873500960de453443698a6e239c2d688b9040a1a8c18583390f5a235429a87a7089613b41b488b107be15ac0e2421787420e6c29b85ad13e611f438886d30d1e0fec20a821707d2245c33184230aed14ee0158b4a8a6b15b42fc858c84df0e041c1827b04dd145e13f826089f70a24356889e830f106c0c344f7820e04f2277c2f10ea913ae1f986a306720dd43d7867d11e22d62272c0c517f5137e3d889fa813f11043cb405380a6027c5b044dd847a16543c3878911d223144858a0689b7159c5b7856481b3036444c44d58a560dc200bc017173d133e29a8898898b1a7c29080c50cf512e616e81f717a1071e0e38898896b22b40ff897e895b125448f44a5952a130c24f8bfe83030eb402840ad80820dcc0568180890307ec30483e088ff024450544778a521bea103c3bd040d0df605b80f900820df20cfc309112e067a05fc0bf0a4212c4481834688cf0ef44564415882a12fa0dcc23b0371118628b83de882b1c0420a844308fa1bdc569856688bb18241f9869d017e08140a98a230d0219f45df8b3e82a70814304880d10121ec446a8153167d0b0e0fb82c288a70c0445642c3835e0b0a227c02d13d910fe30383f90a3a2c442c94439800e017c04f43d180e60f420dec1cd05e219840de8564885715ac20d87070b4a08dc2ea8aa8884b124c05884b2817b0ffc05e89b288171a6c2c841d383a61302149c3d3181d04be149812e85d70bac44e4223844622720f0c29303c10b7e14982de87a70a4c46f43b995962272035c29300d50ece30d889c87570a4c319422b852608aa113c293044d0a36149828c84530a4c114439d85260eaa1b6c61711390bde17b889c83f3106c11788e90e5a1ba42d5403b807629aa0cbc8e915060b5411d826d032d060611e8041090211fc133885903f22e8416d82d50e1a060439240ad815a27d2093cb3d0589011e54686d8802b123c05c8311068a049c0be89070356068c1dc8015008d092635286c10a4212c440683c90f6221fc12489fa81530e7444e409d863205240548497013a2064268428b816e0db434f87be84e315942b0845d0915092612485870d4d09261e4887f100607d410486a505121b0418586a707aa17dc303827083171604124828b03cd00160fa8209000906260c58188875f2bac09e439f892230243a787f4827f0e7c1d7860f1139027e09f809f02810ebe1cf88fb11390b9e03882e681c314cc24d80e0819311bc06443978fee13321cac2e1054d0e2e18883d486e315342b043698cfa12a42498491084a0dd21b3c7b5118a301a06bc30b01ad0d8e310889c82131ce43b881ba809f141445888b5140a043c084804f0b9a00321adc1cd09360b121aac31309fe159219bc39711390c4e24186e4861f1a6c5bd430d8a5614dc22442f98ae218e2042c08508550bb618883bd0ec90386241862301c10b8e36383bd10aa243c37842bf8d5a0f145328b0906250af617c889c857714ec4f8429b871622720dec073037a066c1e142918d4a0d9a147c0b717f50a062fc860b02a909c62498491119509b615f82ba84c31b1c1c180430d19093e241874c827b04ec5b2813c82f315f41298505038a05e2126c7b110722c9a125c32916a62252121cb4b112908b61d088ae843f00ac453421b840a163a10cc67d075d07f6488883083e3024c26d41e9979a19d450241d38816131a0c7c4dd06d1061629786cf093a0cda0bfc52f130905be16989cc82af019403180d58622192a05dc0bb070613e427d837081771f143e087a110f213dc36c40a38c7a09fc3bc87cb0ec900ae44d802b04da1ca444d802b0096092c187889505c622cc1cc8899072e22741cd88bf0d7a1bcc45e85c50b9222e417688b0811327ec456404b91360c3c12782710e5200ac025889501121714451823111721a8c05188bf07420e7c1c78899113a22b405b82050d8e27ec3d3888701760af2067c065019d02ee05b86a3040a27ec3d688d50f5e05443d387c1061615ac1d4801901ae17e4229868d070a0e0c14d83ad161a05ba051c8b3049a172445884230dea08c433783eb075a0d6c1ac8a0b078e01ec24388ad0146226405b80bb122e22d205dc30b0d7a1a8c2b582890e0e213442287b10f961e7c51b83830eca125424b81f503fa051c140843f0765028e29a85668113226c187824f04e21ca40158b91117e0e7c0258b91117e22f445988a3112a22744a5824d0a6601441d0838f06b60d5444c88ad016e04dc45c80930dc22c8c24e805d8b2e1a62025c04b1346)) (q (ReplayFast.packedGroup 6 0x247c1408a7e89b3036400944d583fe1c9c58944b583fe1c7a254c41b09ce10ca250c0d9099e131a242c4e713f111ee285848082c7126c0b186fa874f13b40208a8113550e7614483a682bb05741ce40e982ba03a2075c15d01d501ae0ae806a82b305740ac44618a5a2262071c0e3113105ee0bd889881a3034444c40ad89da02b200ac4e3002902060ff808082b719f40ad442b8ce610aa22ec36b09b902ee35f80ba81471b2405144538cb2136a0fcc6a903f10016102800488a31a8c580444b8d3a175a1c8c6ad0e390d9e344839082fb0d140be41af800e06ba171c6a506cd061e357818681e71aa4171409d81e602721a5c6b10695110e2718b42887f2cf455c42178126085a216c69f11a50f463578ae0832306441e844178d4612d2034c09900d110560628450874b127c1d244038d4a301a017c69f005d0e7e1bc839e82d71a740b543518d9a0d42111c5790445091615b8244823f047c45743518c322bda15cc8a71166228c4ad80c506a106be06684f6835b0ae443741978a4606b208ac6b9022a153c26c4135818202bc465404b86160a24018825d112a092c05b81af073e1e9c3d787ad0f8204d40a8872311aa033c2d688b90ad61a8c54488070c1600ec0cb85f111b61b8428786bb0096247a067c50b0b6605c40ba85d3019d0fa6294895687330c441de887f0f8a0cdc1cc830f05da22642918516876727841f08748875308144ed88f3061d0d461848a6f03ee0b741a84355890607341aa43a1816e08b61168898873f02dc5d2438d9146229c5a588d2820b0bc418181048397000419b88ae80ab01540e5814086ff142c187437d91320e8445f433d92262ffc19e436786ce213a1b4cbb911310cf6517800c866b238c338428f91462d4c147431787322262111c3b304450bee0e7822085070a9c15180670eb5097e06f8ac484932a24465421796461c420fec50500b207445e681c904aa16bc34a869709ea19942d085d083a3037402481410b5e007c4f141538a9a07f428440e18a62263204fc38107060a0c0a5809e817f085c36d40bd840a11ec4ed40a9817a1e9c05f80c511321ca4054838d08a502fe40187a7116200c445f8a35067a22b445a80bf112a1174000829b115d02fe250854d006222fc34d8831021e234c45340bd91620fcc01888bf11c602f444a80bf0a1614b428084ff113203140708729053622b412484e1116a20c4076810f05d2229a070c0c50d36182410284e502a61eb425b88d515cd02fe05e8895045e02fc4568729039a03840b9c38d1131038632880c50ac215042a688b5091e1cb42708afd085d02fe394830b006222fc34d80bf06020cd4062806e817f02f444a81cd006222fc36087c111c60fcc1948585118e21fc07086ff0056226c4538169040a0bfc05f41698d36147430386d881c3231c43f87ad11aa1ebc4788031117e0fcc279869b087e15842a688b5091e0cf42708460817f231c43f87af11e2073418586c10d360fac05483ad11320e0c3418521018a1a9c0a384b70bee0e7a05ec3f3006222fc22e8001138213b4457802b114e02fc03740318ca21b5401884f30a5616b439483db11ce22e405e81d10502224438140bd82d2225405e88b3006214ac394839b114603840b988ad14ce1e9c2d688b912b6120c0e2856b07be123c31188b483a300c42958729073605a444a88a301c202f409688e70b5a22e445988b107e613b42428bfa8377198c29385a082ff02e405b88a082e70e3c3944169806214ac3948313039a0e6c05e88e70b5a13541d0889912b622e445188b5116222cc10280c5067a20343d88089871e022205ec729006214ac2d680bd0626061205ec0bd0e5200c4367838f0742226438885f10a560e6c47385ad112a22e445188ad116a081435180b713f61eb446a80e102d222c40bf825f038905a605b86a3040a27ec3d688d50e461ebc3ab84e7075206fc44d804105f629a41be885104ca068c0f782d5175503861bc853a817b00c429585ad0886038437d407f84fa21aa018c0310e51015e18b827d046e2fc2018c3a100622262025c3c104dd00d6337855d150d00c602586150d9a0e6c45187111166031405e80310056226c45381bf0b920c2445888e70b8a015a018c15d0c2a1b341cd88a30e2222cc4ad825d02d222e4473857900620fb42ce80ff0b8607844588a0f09da13842168aa5112a22d445381cd142500c630a86cd0736228c38888b3018a05a447381f712b60e3c45689fb0f5a1e6c39187af11e205443d387c106161b8428588b90af2174c1ed84b70cfa123c2488493116a00c403f864b006a0efc1e08417123d01fe0fb86cd0c2a01ec16d806302ea0a840d081ab00fe09e444a82690bde29bc323896516a100d60a387c111460c2c0fb864b077e0dfc39280ff03a21c32018c0650e4205cc0ba8039006a00c40a381bb09e21f7c3b741698c2a1b341cd88a30e2222cc062828912b6174c0ff838f115a1b1c18589fb0f4e1ebc3d687c111e223541b4867d0ad615bc2bf827907020e141df83c1029605241f484b70a3e05a4346891f00621c821f4c3f307f20ffc201436987be12a42c840bd817a189210bc7a70f820bb205ec04b0c2a1b341cd88a3042e22541858711116603144ad85d30dc2239c28583691172081419c84eb0f4e1ebc3d688b111e2235405e86cb1366) (q (ReplayFast.packedGroup 6 0x1c2f8850b0e52008c0218025114502a60038729004602ec02188b90152228a05dc023006222fc00385f10a160d8c17a852908c222cc05d8043114502ee34e80c500ee231c43f8b7880ef234c5d2821e8047170c01888bf004611ac45180070be2142c03b852905be0d54096845f015b0a6c4564077917200c445f802308d6228c00385f10a16189c012c2051411008e0118077004902a629480a9116501de2e18042804b11940188025066d008e2e480230a1600c429485c3113622fc31386bd076a22e202ec31b13f901362418031039a0c5c2b2811b09fe155429f849b01be0ec405040438086013427f8228809b010c026889b0046142c0188076809b0cdc2328031062e017429f804d0c26047a02ec0310b8a0b7a021c0230d52001c23285f10a1600c402e88b30a5201dc0ac86bd05ea225445c88b1089200ac313869b0ad6174c45383890db222b443c887f077a0c4447187c112560d3402180bb0b1603c45a34077917e1af417a88b9076a189a02ec0230d52001c2f8850b0062024403b83630b8a22fc17a88951162226c34e86bd08c2010405c805d07961b640d784430f6a21143a987890cfa124c43f80ad02520e9c53488a716ea1ae415a82ee80ef02442f8850b006222fc45c88b10d7a2df2011c4650062008c03b8447029102465b6889480ef03fc018846503c5009616f81488047008c19080d3004a172421f402582f6008c19080d306da184c1e983428047008c0bd836d0c2600943448575037e071403b81cd058901de1c4889b114e00c445f88ad06220ef40038895117222d423d83e2804b01dc011817b0bca17841b685e30c26195c00385f10a1600c432e865b038a06fc2d1842106b6126c30886ed114e045c418831f0d5a156c006800f01ca130c5e58025012201e416883ad117e225444d88b908f607ec1d98789007501de011817b0bc20db42f186130b62197432d81c5037e01dc12b8a3b027901de1188077059a1d5408b8917000e142c01888a702f21a64183831d07221ed445f889b090222e20bcc52900ee155400385650342129c01888bf112a226c33688b9116203e4273847b00820792011c17b0bc2178c32b831b0a0a076430884bb093e05e41a1800d003a008c050891b04aa197432d866f08fe01420bdc465023d056601888be823f14a4224405d91a221ec225400780ba17240bd811f00ba00c423280070be222fc22488b1114614a423088b30d7a1a9c43f892b126a0caa08fc03108ca01740038729066e17141d5400782b21194018844703fa090c08f83170a7e01740ac81fd023e0bfc12185c9000e17942f0836d08ca133c1d2806b001a0c7c10781e70316196c13980510cde02442b2819d00f107f6232805d088e184c2e4817b06da07f4394804d8062073402641fd8a1600c4093c8bf1172228c187883d0531013618b853f01be049a003c05d0b921ca40bd84230cba001c1b68613088e056402e84650a1600c402681c10ab6071c0e681170a7e135c12180e5167a08745e58277046222fc44a88a7116222e445a830f01f2139c0c38878809b00240ac805d07d60a0412d804d0012056412d8613088e0174232803103f90a06309844702b201742328031059a01340fec243062e087429f81fd04ed0136026835704ed047e08f889483fb039459e8bca82f706fc02e415980ba0974015411b839a159427f819b065e14fa024c1cd0062282c1e784870aca13fc2aa896517d605ec29f84bb039a282c1e783c7090e01240ac85650aaa101c4b289bb07ba208c211825300190176394889b006222fc02e84650a1607340fe834506d6228c1c481cb115a1b0418b822909fe0bd429f832f11720a4c0cd83b5023607141ad4229839a196c2b241fd839a229c0fe8a0b090e159401888bf03fa1af41e383cf039a142c27f862705ea15544b288b917d60ed40bd85cb02b907f60e68031117e142c3aa84ef057a0c0c32f810b0aca13fc17a8b290d7a22e41da83a280bb17c401881fd0a0614042948461112a2d4c44d88b306f60dcc45788a706360cdc0d782df0d7201720fec465006211240fe853f112a2d4c44d837b062e22ba0fec5e106da178c30985d3049617c42858031099e22fc45c88a31136225434d81fb06f60dcc45788a707120c6c45686c1076a1b6428281d90c2221e4441887f093e1f043ce892b123621dc0e28255116227842c783f10cba060413741e387560cda0d7c8bf116a225435e8442829314fc18b413d863e04f425d834281130714044413d8afa078a044c08909d5023e01f82db08e50226044838f115a0c2c36380ff1172239c10286e70d4622c419484a70062194404788a7085e09741618229112a052419c87a70f8204f41b283250afa094c48285b48293022407f88b91162023c45386e711ce00c4328842f0586225412e80a7027b052426484210a0a03fc56681fd035e2cec09e85b90d1e0d6415d85b10891052625388b50cda043c1d784c2811f0e3c456830b11ce081437386a3006200cc50381bf113500ce1de86c70f4e1ebc3d687c111aa0bb41c180430a6a09ec0a4814702962d1c2c7860b052e023c140803308e513d6184833880db0814062806d135d13ae1cd88a289c703143734089873622c445188b301fe2f7c45c88e700621b9c4db880d0f620314102808889bb146437342818e6a) (ReplayFast.packedGroup 6 0x172444d8483003a047435e88b90c121a6c36a83b517da142c28a8523106e1dd42af88e9038219bc178805d0aaa0b7c1f48663130228f431b82cf11d606dc453405d8906157c21384c909362bcc2a680a5016a0e4c2e9864702aa198c3ee85e3083a01744e488a680db071c267877480bf00cc35e88b9009a14840e283b5042501363948317000500760088729000622540e6806d015222cc06f832f0282083c026835b058a1a5c1a1808b003a1d5402f81990499013602683128153000c03683170066226c45c81fb0d7a1824290830f076a21fc495858f07e60714458406d800600440e680a91166037c0368140815317244588003062e00cc45c86090a420c3c43f892b126a06fa036c0df167a0582033c2110785015e363838a809701fc1764033800222bc4ac8002802300445f14025815222e2008c001115e0e6c001c0030d7a22e430488a3004a081435188bd00220974019804b112a092c14787a70f5a231c47187230f36235443f88770db2145429181c5116201040f78a89043609944288b470fde0b543bf891f048e068c1e2818901ea051439f404b800222bc45e88a3004a000c00886f500661b540e680570096229a02bc505027a0f1c0ae404b8d7a22e430482050d460a241b58a07096a008c3d387ad0a16145429187991116238c46a856110ee2a242a0815514ca118c3f686f08067097445e86bd117218243518001115e2fb41da80ab1082142c28d88ad0f620e7c5038895114e0c4c0e68148802322f444d81bf11720094001889b117a1b5400088af04ae0bfc36a86f50021000e03688bf1146009445c82050d460a2400088af117a22cc0188089071e15ac45686c7061600cc0258067114e015c4588423154e0cec45a8545083603241cb8495015617e405e800304fa08dc3a0842a817b04d41ce40ab917208143518ae3017a137c420405791721b1c2b588b3040a1a8c14480ab13f6029c06080af017a182c2fc80570b2220dc0b683df091a2aa457488b514362faa02bc42707da1f64261848d00ad02f605780c106161b1c45c820515c620dc42087c102da1e740b2870d10ee09ec32583c10e4902ae45c830b0d8e15ac10286a30f4e1ebc3d687c102da0f7c0a888d5091a304c544859115d2182c1f68a1b098612fc05381b10b661b740678581034e06cc34c826f0d720efc25688b480cf081c45c4033917e0004457806d071e22b4459821f077a000445788bd1136228c18586c7117202242b58031004a081435182890b9222c401984f5014e0304033860b0bf209843e2892b0f421644246845680cf1b1c45c856b0146257c41b892b0f820e0c130816707e2019a036c8bf1146009400088af117a00c4044806d0c4a22e42b580c5040a1a8c4fd80d70f4e1eb41fc83ff02da0f7c28688d509260922036c8b9117a00c44518025000222bc044806d042622c2012c1271146060c45c80bd04ba000445788bd11661bd40e384cf0eea22c40ec8895049605a41a2819f02de1a8c30480250082081426a88fb07ee0fc43d387ad0e46235401d826510a22a7c54481ef05aa19f42928bab170e13e407780ab0e75067e304880702df0c2c1b44169912a010412e88a30496182410286a30512229c0cf8a0709aa1e9c3d683f711c61c8c01d885102de218a093c8a303061af445c8609017a1a8c00088af117a049c0b988ad038a22c41f98b13106e210449587b110fe2e0c0b486d90166031c255851114f60f7a13bc56502161552093c001115e22f445180bd03061bd435e88b90c121b5412e8bed076a210428587b104ee092c1898173116222b4185812684ef0c041b4418380020df445740bd9146000445788bd043e00ac11688bf04ee071c14088b3030602f41b44183899e1dd412180d9041e131c4ea8140817b0ef418488b9040a26441d480bd017e28c43d384f904f6238c3e082c705d21df404c81830fe10a0600088af04ee071c45e88a3045a22fc35e88b90c12087c184889b00560a041218173115a0a4c51488b1037e049e45c83f31146081435182890ad6049c35a84ab01ad0a4e45180a7167e1eb446a8299037d0a0600088af11720ea4288851d06d222e4102830913221e9c47183bd05d202fc518827f0132060c3af427797c608b6000822c81c7038c006427383fe0a241b58463119e08d426a858d0eb20fe42b6809e84b7291c3f742579146087c45f802b048602f2036c2050d461464036868104ad019e033846f08b1059615281650709095e2748880839f226c45e88a303ba22c2029c1cf00a5093624384da808f1a6c05c852109da0fcc023424587020e0c13d8245028e2c62114c48309b508762ac8662841f14c41fd41fd80820dcc3c4878f09021d5c095c0f9090a139c09541e5917a078e0ff85fd0989076626781c701b212842b380a108b610dc4ea418b90320934408417b840a0b620bcc8b90d4222c41f985dd0815052620783c709dd04f6277815d021625e2097c51f00ce0fbc53184710792116208fc52b039a0dc2045c08b17ad046e2b180070cc5045e0e6800700b2043c4b283dd081e0f0c08b89ad059a0bc424380490cc6111426580fe822f073420782f109de012451285270b060f7422940bb838613ba054c3bd01aa0ff413740118eaa05740088487025d008e463892b08a1001e01888bf01520bd445c869b0c4e)))) (q (q (ReplayFast.packedGroup 6 0x1ebc0a887a711d20a241ed82bd0906016c28580070cc6071431b856b0b4a169c205841904760fb421e805f089d016e24181ff051209740e287750ad62b8c20585f107da198c263863700b606542d24055800601540e588a280ab0154008406d8916159a02ac8b9000a07fc02e86bd0d360f6c0018047112a22c41bc80b700820cc43d387af0f5a1f040a8872311aa27b413282b100aa0d1414d88ad00be148c28a806d0ad6257c11b8b5f0bee1a34220886d082101b628a8523117207fc34d86d70b1a07bc2b68275048d017e54882e70356025a02ac005117201740238895116201041bc80b703fe0cc43d6872313da099415888c710fe23543d781510f4e1f0447182890d7a1a6c1ed8003114e0c2411a8055115a0ef41dd82e7035601f40cb8175013e1b5c528405d800600ba02ac003053501361a78349062a0afa024c0cd020e1bf2023c003008b239c31640058002000c0028033915e00be47388be800b1bcc002402581a2038a011cac9176e2bca002c005113500663aa8a0b00920842008c00300dd001639488bd002200642e4821f116206fc45c800300de0cdc14d88ad0622172445182f7039a0fac1d6805909f6083c35e869b0ad6108c01188b50836001441b887916be009428586d90bee181c017870706a62114076879f027608640ea81b0805f0c44120823f013e2aa45f440258ac206745598554800b106c45c856b06221af434d80030f8223a41ea87650e0e169424b84950bb2090411f81ad000a2d1c0608374804717240e6820f00060bdc1f5829b00b2126c23b86270892008c012890910622dc408683d8804b000c0ce855907b20b3c1754023841e1bea00cc8bd0006004410f802b066e172445881bf114622545a584a7003222e42b583090d7a1a6c001806f0536002405b88ad0f4e1eb401783bd11c61f0446a828b08c60e0c5af80f1047e052c5e9401991721a6c001806f0536119c0be401182b222f2004c29d00dd000e00186f3000222bc45f839b000222bc00c88bf00221b9c299802304ba002445c80030c02194445181cf112a07343b18561030a0e3c2a088ad01560094453840f03a2155450d800d04a60f72012c8b903f6000c300801d11ed008e00c88bf001222c40018001115e22e4300821f00561ab41cd88a300221a8c10283090a661b9c0118895048602dc199818b0f5e1eb43ab88d50b1e16341f6867d15e622d427380f9090a10a426840238a66000445783090ca207341c785670ac222b42a0801d0672029c3bb401d877a1b1c35687a70f5a1f04442879b02ae1bc432982a68033000c3798001115e22fc27580091162000c45c88b30032107c42087b103f622fc5ef8001115e270444a822d018a13940bd89fb14de22d44cc88ac803322fc00088af07360004457821f17be22cc00488b1000622e4451820503520c2442087b109c60ce2004c0030de6000445788bf0736007445f8019084e000445788b9000618044518045094e008c4538011071e14cc45680ab004a029c05b81d3112a002402a83a2804b0c2c45c86a300060b740fd8601006627ec1eb87c510be1eb403280630c96235458986eb06de1952011c8b90d46000c16e81fb0c020dac5038309004a008c26a87ad018202bc3cc8723097229d43ec40458032228c00e88bf000222bc4598011008e18942138019018a009445c80030c0207ec16e80330f320a9c03282a310ee12e43e286a30d8e0c2c4fd827b04fe09f432587a70f5e1eb43d8868d078223c43918bab123e1c6457f84910a261b2c3b9881d06f2151c27840259172000c30081fb05ba00cc3cc82a700ca0a8c43b84b90f8a1a8c1b58a07061228643ac84d50f4e1eb411c823511c61c8c46a89ed1512009414287950f2e1e4c398870d00e21104532804501f605340d181890319011e00188b90c02228c00088af01561892019c6a3118e0b9200ec8bf000222bc1cd802b043e226c45f8001115e000c45c88a3061200441c788ad0a7205dc09b8243014e04ca00cc0030de6060a008c6f9000722f401986bd1172182434d80030a161b6441e801080070064019801d00ba22c40268003008e22cc0df889b00be22d403688a7023a16fc4c08a9507a60254263401191720174458800300221ca402388b3003206fc44d8033153e19fc34d8a89003a013402f88b500da229c18d8505023a16fc4c08a9507a6246c12a82310456003c1c488ad0c121af40fd80a300821b6424088790f121f04131826105a60602036c8b90c121af40fd80a309ce1aac020837303fa03e40458851007601b433e856d05aa0cb2051c69b0a460fc416086d881170dcc0208a9f076e2104395812a80db2064408872b02560f8202fc05d000600443948047116600640df889b117207ec019804d1162007435e86090d36126c2ba805f0a1614a4298847b076e1b644f084490f6a15b443c888310fe1f043ce892b10ee163c1f683f107ee130c4c0831f031e22b44348261114e0eb412982ae80bf058c37d83fb08fa070433782f10375006602e8527009a22e4019869b00ba22c42b5801d00321aa4001804711661ca435e860904ba087c1c488ad06220ef41cc80a312561e844af858b03e60fb41f8821904c222d43e08af310f20dfa023c05d1162007401986bd11721824023804c80bb071401980110e52017c459806d0006) (q (ReplayFast.packedGroup 6 0x90c45382b9071a00543d387ad118e238c3e08885080a1e6c17c884f077618ec36383bd048208fc37881570706052c2a58829104e20ac38681550e72080c3028394807b020400e809301de0294388402f8002100441a4019812e252a00bc05d0891000606e872900e600640178031007a00ac000895b117a08b445988a3018a0b740fb8093071e22b418589fb0f4e1eb43e0879b002e1b842f880a907ae21dc27980650c960f041414017914600f4015807303ee00044ad8019005e00c406b88b1045a22cc062825d039e22541c788ad13f61ebc478801d039a142c1868131002e22d2017c729114600f4015807303ee0064000895b1166022445e82dd01aa0e3c456830b010e031428c829113f600bc3d387af0f5a13a43e088f10f361b2c24c8425096612c425c867d07ea01fc15182a1070a17d403181470d1a293c119874281ab01cc01e802b0032022412e8895010e035c0e740878dce0062027c80f0f5e23c429085db036a1154155874f0205012e16a876a805f00f445a804b009d005e0178001021e173459480168097043c2dd403d914e05340008729003200c447386e7117a00741cd88a312b60c2406b88b1007a11241c785d3115a00bc1de86c711360dac16e81f711f604fc3d387ad046a1f04391879b070609a425c80390d1900f606b88b1029a1ca400c88e70dce0e6c451800111660314453803d12b600c445e809309e614ac08f838f0dc222d445685f1091e1384097804b005e0dac44d404b877a138424780c508061efc3d387af01fa1f044788b07009500f644a814d00321ca401888bd0dce239c45380011166228c1218309068e1e9c3d687c10e46035c4588137071e22b41de86c705c6055c12281ab007a11d41708086810322fc37980971179007604980810da100461fa8010802f104c11380bc80030064049800101aa02a40a687108003000400c80dd029a14cc4518017117a01cc45380930e521c440e686e702560e3c2f8856107d222b42a080a7005e226c0fb836b003a2e9206ec72f00310356282809300021274297863f01e20c9c00680dd020d01ce39488e7003100de039824c800300dc1a28019112a00bc10f80010e52035c1cd80891162228c5a988bd11ce0e8438740378032024c09e88a700021ca444a814d0a66035c38886e7073622c4054838f0486228c1d08145115a22d41de80f909ce155c0f588610f6a06ac01b87c301a9053600c87290112252a052c0a50891051624e8152827b239c394405580aa22f209bc1f715b1000e3598002826b16b4001413384be000a070c0e1000504ae10b8002824f088c001410d86a2000a083cb85000503fe19e800281f7129400140f58772000a078c1f10005024e049800281df096400140e382be000a06bc5070005034617a8002819f250400140cd94e6000a064c2870005030e0618002817f2ffc00140bd9786000a05aca71000502ae234800281532c8c0014005800a296a052c6190005028e1128002813f085400140978b86000a045c61f00050206314800280fb166c00140718b3a000a02fc57b000501762bc800280b70d8c00140558b8a000a023c61d000500ce2e38002805f150c0014019917e1bcc45e801781fe000a002c5850007000c39488e70009004601c8432800b22fc37a8004800f1ae418d8a0b16a209441574005800e001445940078022001c00088af0006005c01583370485005e0088895000e0004457800304ba0cdc5a94011800222bc001802f0006072c45188b90d7a005c10f889b0612004406285210de622f42e488b107e606fc2b5858906ea124424981f5041200642fb820a8033219435340178006072c4518001115e073400388b90d421bfc537829b115a01bc06281e50a4227ec15e87550f5e1eb450583cf11e223542438179080e136a003c003000222bc14d8003000222bc0378003000e072c45680330dfe228c00088af039a22e406284170f4e1ebc3d688e30f8223c446a8017114e239c45f81e50a420af43aa8179079a0f3c0f48228802f00cc00181cb11460c2c45c86a1077a005c13988bf003200c445e40338006072c4518001115e087c47388bf00de005e45c86a1018a100c29087a708be1f042fb8607002d00460008011115d001e0018001115e01bc0018001115e0a6c45c86a1115a011c00385210066228c06281e3082e117c44a87a70f5e1eb42f885f70c0e270447888d5036a22c400088af117207fc3508003117a0af40e284830ad6198c10083df0c6e124412d404791721a8400385210066228c0628a3508be1e9c2fb86070f82005c10f40338006072a00cc8b90bfe17cc00bc30b0d8e000c1de82e305da0adc02d40078006000401940058e52004400381cd000600bc37988bd057a083c00c8007000a000c01786f3117a0cdc37f88a3023a22e445388f70f4e1eb4471872311aa011c21381c50ad608f404080170815011e45c80050006001c01783371146073445388f70f4e1f04471830914de1af435182890dfe22c402380550a1628242fb829b115a0ef405f884f119e016e0eb809e80ab22e447b87a7110a1f0447183090d7a0a2400185610a820a6c45683bd017e213c46786f103ae176404f40478c0e028a003c00300de011c45e800300aa0cdc4518047053622b402e8005112a0de445c81ff016e0cc43d688d50e46) (ReplayFast.packedGroup 6 0x1c2438b83830e6a053c47282ab0a3a0fbc58740238002138424786bd0a8215242a386e90ac6046c28584cb095e1b642e983ef1536247c03f87c705aa08ec3a3401d839a1d5405d84ef05a608c4085808304c5006600084e108360a24117816d0e5a28042a48938802f000445188a7003218ec022845d0002005400288b10012073445388a3002e006437988bf003a18ec328828911360e3c45686c7077a008c459895b018a009424582710a821bc4444802d0ace234445a850b026100b61c7801d039a047c22486ed0d8a0f6416782cb0219009617e8a1f0419008e00e81cd000a00fc299805300d9006600080151146002400b88a70612073408e8289000a22c41ed88bd006222fc60586bd0032015444d8a6f047a0c1450381f7154a0b6c16a87a70f5e231c1bb802d0072238c0a8887f009a287407683c502721c940848719014e1d2c0cb81010132026c0b883d50a2a15c43fa4019802e22f401888bf1816229c00288b100aa226c53780ad00021af41848855077a1ed446287c3085a1db44bf82ed07060304057882903da06b40a3814b01e62adc20d854a802f1b9c45f86f300de009c00086e71816229c50387a711c605cc53788551159004e37388bf0032036426783e901861bcc0e68005117a15842b38555090e06740cd873d1715002600288b11146005444a80090056004c45f803111ce1b9c0ee88bc80271bcc2358895000a22c4004802b0082228c1bc8345002a22f401180b7002622cc04884150ea60e9c094801703ee01dc02787af11e205aa00bc00100820de405b84150ea600f409483a7108a148422a834505120a6c01988ad16ea064c320823b053d004e00088a30046225405b88bd08d60014458802b00820de421180250342004c0fb8077055a1ebc2738757116a048c35c88d88027000400a81c105e206844518895016e0014458802b00820de42118013116a139c4f5830b0159004e35c849b173a245c070854d0226112400b8012804b00044518023112a02dc45e801508d61b5400288b1005601041bc8025116a106c273803303ee01dc15687af0f5a068c0d587e90e4612a421a8265089a08ec0d240338002139c20d80b700820de4144805b057a0a6c456830b146a27ac3d387af034606ac47487e9095210d4236844d0cc6069431b8386804b000400a800508461ae424d8b9d122e083c08a854d02260bc42248017002600cc0ae40138a9a034424d86b9024e03d450d80e700e2033c00985e90439008e2358895000a22c4015804111460de400a83db004622cc096809100de07dc156880f0f5e1eb43ab8723074e012c134402380020014458802b00820de41ed8023116a106c273806f03ee009415683310f5e1eb43ab87e90e4604a4042826501ee06e2012c00103ee139c20d804106f205cc456899b0f4e1ebc3d6816d0fd21c8c5d784a9086a00ec3fe844d08f1008e00084cf038e22f400284230d72126c5798013173a008c2b3820f022a00942a6848700f20944224807d05e50026000889511460a2400288b1002a108c1ed88a70486002445f80930062239c37383a1117a0e3c31d88ad077a0174334895b0a661c440548145116a106c2ab8ab50b49017600083bd0d8e18ec144807702fa1efc3d388b501da2214378854109ad00260008895000a22c402e889b008211ac12188a711462a9414d8009115a0cd43d3405d8de60152023c1cd000a043c08b8066807f047c095403d835629e200cc4cf09b1005637c80010032001445884e911462f8c5f086a911ce1b9c26e838f018a22b418586c7002a00ac0fb89fb0f4e1ebc3e088e90a1a05b44788425096212cc1f783f50cfa01fc3868411011e0e040a3826d0e490056000838f115a1b9c4538055113629bc00a402780aa226a00cc8b300022f8c0138345000a108c00c8aa7114622c410f88b506761be420d8545117a04d4373838f11ce16cc45681f706160acc01e863705521ec43e5803f0fc627a4023805d13f619a433583d110961b8a02ec30b018202bc325870907821cd2023c001046e15cc0ed403f800208bc47486e30cfa0f4201ec00101260aec09a804700b2001408682c903860bc43318489011a01d40e48431051a077c05e401997c6009c1a28005112a228c4588019043d00ce19180c8804f00045f188a3004e001445888a711360c2453786e7071e239c45681f7077a21543da87b9118a1f0c3918ba51326030401f864a804f1be402a40198dce0b0c473400581020e6c0028019039a00f404086e711ce256c45188b3071e0314456803300b2101c01588b503ee123c4fd87a70f5e0f7c478856900ba142c29586df096e0fb403881e1004e028409d843b04ed009e01380ea80bb0004451808100321b9c01e895b116603141c788ad11ce00cc01581f713f61eb44008031117a18ec16e800501261b9448686e0806700040408019006222f401e86e711ce00cc15c889a802b08f4171400581020e6c0008019007a020437388e7112a00c4049842712b605fc45188bd11660e3c456830b002a00ac1bc81f705ba2e9409f87a70f5e1eb4463823b046e23a40a888f10e461e6c17c8409007609a425c815b0d1a0014548850b0a261b842f88736800b001439a81210e761c2200ac0011146020400c838f115a0c2c37388e7051200f44598031117a22540bf895b084e))) (q (ReplayFast.packedGroup 5 0x1f041178367001e0d044c0805f03ce09e400c802706ba03b457784d309a21bbc34087648033002400c833680370464009400f803e00240098337000a2a5405f811105e2130402185310a5201ac2248027006a0faa006c00100260d1410f825d000a018445a801f001222540208337001a1f8c25483ed001e0d044c080d3019a022c32e806b004e01441f582d7036d003e00480fb00250036000841b0012007c0098389115a1aa400287c1045e23a40c385a90b5603b42b4867f0cfa13342a086ef04d61d940a18279081a03fc05f800d04a22a54337800f008612f4038400f803e1582005c0010012004c1c488ad00460d1410f88950082005c18d83370d72007454a80a7000e22cc005800f003600840148027145a0d7c1b082f1046203b41f581a1024a1d440b68024804f007c0098a0b07ca0f9c1104025800223a43e085210d3a004c0048a95014e0cdc35e86a9004a167c36c83cb10fe19f41e485a7096218f437583ef04c1009600088e90f821af43548009066e17c430685fb00e21a342b485a70dd61ba41308681063213f4465400b8026002400e8a95068a087c12e80e9001600ba003c0130012007454a8345043e097400f8337000a126c4c080e5022a0384003806105e201ac17d4023800a22c200fc0090dea256200ec013068a087c12e8009013e028c01780be803302ac0354013802600564ac800880271bcc00a825d0dea00240028013039a0e2445e801901460d0405f81050eaa287c21c40198002002400986f50266001400a825d002e22c445388bd047a22cc00c80db181e000c5ea833f071206f43aa89c503220f6200cc009071222b41a186951226006445a84e10002123c00785210d3a1af4354801d07da0fbc03885f101a21b641e584f310f202c44728056803b0004247869d095e07e44014019800200241a189130d2a07340028423169a05042a6801f01a201c200bc3170011004e00a8009000a22c44538895002e0e240094017866e002200ac6f3004d004e0008373047a22b433883bd0f6a1ee41a587c30e460bb414a8266801300040028009002e016400986510945004e004801700b200540e688a3000a22f40188013003205240ae401980b2011c0e682bd0eaa00dc5054013800200144588059117a011c45a841b006222fc35e8c0b00560d1408e8289002601bc0b988b303ee22b4270830b003228dc3d387af0f8208bc474816d0fd21cb4500801100d20e0c1d686ef15f602ea00cc00106161384247806f03ee106c35e8345039a047414480a7018e02cc00c8787100621e400e83ad079a282c1f2807b090e008c37182b3072e206440885730f96) (q (ReplayFast.packedGroup 3 0x2f541a083cb15ba000c2f88541019a02d41278562801b0024009805901c6001454a84f7017d002e00f80090026037c099804901f6027c04a40078046005c44a8b91001613b427388b3000e22d2005c0010046004c1a2821f112a002419b80170d521b541c488ad001622d420d809d001a22cc34e81af017214840da8add0c1a17ec40188090a8e1fbc0b687e700221c32006c0130012003405180e51529003600088b5083600240098345043e2254020825d000a01840068231003a1f8c25483ed001e0d044c080d300be033400c80270cba006a007c01300122a54007849f017d0076000800900260e2445686a90636) (ReplayFast.packedGroup 1 0x1ca400a8b9100021af435480070016004c004801f000a016400b81cd01c6011c459869d0a4222c445a841b091e138400680a70196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h116 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R u1 Z5 1),(R u1 Z5 1)⟩,Z880,(R Z1734 u33 33),Z2766⟩,⟨⟨(R u7 Z340 7),Z3877,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1038,Z2053,(R u57 Z2928 57)⟩,⟨(R Z515 u3 3),Z1227,(R u101 Z2307 101),(R u64 Z3284 64)⟩,⟨(R u7 Z713 7),(R Z1469 u30 30),(R u121 Z2532 121),Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2792⟩,⟨⟨(R u65 Z421 65),Z4025,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1097 u30 30),(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨Z555,(R u121 Z1271 121),Z2348,Z3334⟩,⟨Z758,(R u94 Z1542 94),Z2607,Z3540⟩⟩,⟨⟨⟨Z161,Z3783,Z161,Z161⟩,Z935,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 Z2824 63)⟩,⟨Z457,Z1151,(R (R Z2166 u108 108) u122 122),(R u57 Z3112 57)⟩,⟨(R (R Z598 u92 92) u108 108),(R u94 Z1331 94),Z2382,Z3397⟩,⟨Z794,(R u63 Z1569 63),(R u116 Z2683 116),Z3589⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3829,(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z992 u52 52),(R u101 Z1937 101),(R u116 Z2904 116)⟩,⟨Z483,Z1198,Z2225,(R (R Z3205 u122 122) u128 128)⟩,⟨Z654,(R Z1390 u92 92),(R (R Z2484 u108 108) u128 128),Z3452⟩,⟨(R u65 Z849 65),(R u64 Z1624 64),(R u101 Z2732 101),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,Z1752,Z2771⟩,⟨⟨(R u71 Z365 71),Z3882,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1053,(R Z2059 u103 103),(R u121 Z2937 121)⟩,⟨Z523,(R u57 Z1239 57),Z2325,Z3319⟩,⟨(R u7 Z723 7),(R u94 Z1527 94),Z2560,Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R u65 Z70 65),(R u65 Z70 65)⟩,Z912,Z1822,Z2796⟩,⟨⟨Z441,Z4048,Z441,Z441⟩,(R u94 Z1119 94),Z2119,(R u63 (R u57 Z3010 57) 63)⟩,⟨Z570,Z1288,Z2356,Z3338⟩,⟨Z764,(R u94 Z1547 94),(R Z2618 u52 52),Z3564⟩⟩,⟨⟨⟨Z178,Z3789,Z178,Z178⟩,Z944,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2839⟩,⟨Z467,(R u71 Z1167 71),Z2170,(R u57 Z3123 57)⟩,⟨Z605,Z1362,(R u63 Z2401 63),Z3424⟩,⟨Z801,Z1581,(R u116 Z2692 116),Z3595⟩⟩,⟨⟨⟨Z285,Z3837,Z285,Z285⟩,(R Z996 u52 52),(R u101 Z1941 101),(R u57 Z2916 57)⟩,⟨Z488,Z1209,Z2234,(R u64 (R u63 Z3219 63) 64)⟩,⟨Z661,Z1395,Z2488,Z3460⟩,⟨Z864,(R u94 Z1646 94),(R u101 Z2740 101),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,Z894,Z1758,Z2777⟩,⟨⟨Z386,Z3888,Z386,Z386⟩,(R Z1074 u69 69),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨Z531,(R u57 Z1248 57),Z2335,Z3323⟩,⟨(R u71 Z739 71),(R u94 Z1533 94),(R Z2565 u52 52),Z3515⟩⟩,⟨⟨⟨Z153,Z3763,Z153,Z153⟩,Z917,(R Z1841 u52 52),Z2802⟩,⟨⟨Z447,(R (R Z4111 u60 60) u124 124),Z447,Z447⟩,(R u7 Z1135 7),Z2139,(R u57 Z3014 57)⟩,⟨Z574,(R Z1309 u30 30),Z2366,Z3353⟩,⟨Z772,(R u63 Z1557 63),(R u116 Z2630 116),Z3570⟩⟩,⟨⟨⟨Z183,Z3805,Z183,Z183⟩,Z954,(R u37 Z1910 37),Z2859⟩,⟨Z473,Z1177,Z2194,(R u121 Z3138 121)⟩,⟨(R Z620 u5 5),Z1366,(R (R Z2432 u103 103) u127 127),Z3432⟩,⟨Z805,Z1590,(R (R u116 Z2699 116) u124 124),Z3615⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3854,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u116 Z1003 116),Z2023,(R u57 Z2920 57)⟩,⟨Z496,Z1217,(R Z2248 u60 60),(R u63 Z3237 63)⟩,⟨(R Z675 u30 30),Z1400,(R u57 Z2499 57),Z3472⟩,⟨Z869,Z1724,Z2753,Z3666⟩⟩⟩,⟨⟨⟨⟨Z61,Z3724,Z61,Z61⟩,Z902,Z1765,Z2784⟩,⟨⟨(R u1 Z398 1),(R (R Z3977 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1083,(R Z2086 u33 33),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z541 u67 67),(R u57 Z1254 57),Z2342,Z3328⟩,⟨(R u71 Z748 71),(R u94 Z1538 94),(R u116 Z2580 116),Z3530⟩⟩,⟨⟨⟨Z157,Z3776,Z157,Z157⟩,Z922,(R u116 Z1860 116),Z2807⟩,⟨⟨Z453,(R (R Z4155 u60 60) u124 124),Z453,Z453⟩,(R u7 Z1145 7),Z2143,(R u121 Z3041 121)⟩,⟨(R Z594 u108 108),(R Z1313 u30 30),Z2371,Z3386⟩,⟨Z782,Z1564,(R u116 Z2676 116),Z3577⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R Z966 u67 67),Z1931,(R u116 Z2891 116)⟩,⟨Z479,Z1193,(R Z2219 u108 108),(R Z3183 u30 30)⟩,⟨(R Z649 u69 69),Z1384,Z2463,Z3439⟩,⟨(R u1 Z830 1),(R Z1605 u127 127),(R u37 Z2716 37),Z3632⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3873,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1023,(R Z2035 u39 39),(R u57 Z2924 57)⟩,⟨Z503,Z1223,(R u37 Z2285 37),(R u64 (R u63 Z3272 63) 64)⟩,⟨Z696,Z1408,(R u121 Z2519 121),Z3486⟩,⟨Z876,Z1729,Z2760,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R u1 Z6 1),(R u1 Z6 1)⟩,Z881,(R Z1735 u33 33),Z2768⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1046 u5 5),Z2054,(R u57 Z2929 57)⟩,⟨(R Z519 u3 3),Z1228,(R u101 Z2310 101),(R u64 (R Z3290 u60 60) 64)⟩,⟨(R u7 Z716 7),(R Z1470 u30 30),(R Z2537 u97 97),Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,Z909,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2793⟩,⟨⟨(R u65 Z424 65),(R (R Z4031 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1098 u30 30),(R u121 Z2106 121),(R u57 Z2955 57)⟩,⟨Z567,(R u121 Z1274 121),Z2349,Z3335⟩,⟨Z759,(R u94 Z1544 94),Z2613,Z3545⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3784,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z938 u3 3),(R u101 Z1891 101),(R Z2829 u39 39)⟩,⟨Z458,(R u71 Z1158 71),(R (R Z2167 u108 108) u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z599,(R (R Z1338 u92 92) u122 122),(R u63 Z2385 63),Z3401⟩,⟨Z796,(R u63 Z1571 63),(R u116 Z2685 116),Z3591⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,(R Z993 u52 52),(R u101 Z1938 101),(R Z2909 u128 128)⟩,⟨Z484,Z1199,Z2227,(R u64 (R u63 Z3213 63) 64)⟩,⟨Z656,(R Z1391 u92 92),(R Z2485 u128 128),Z3454⟩,⟨(R u65 Z851 65),(R Z1627 u30 30),(R u101 Z2734 101),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,Z1753,Z2772⟩,⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1062,(R Z2060 u103 103),(R u121 Z2938 121)⟩,⟨Z525,(R u57 Z1242 57),Z2329,Z3320⟩,⟨(R u7 Z725 7),(R u94 Z1528 94),(R Z2562 u52 52),Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,Z913,Z1827,Z2797⟩,⟨⟨Z443,Z4057,Z443,Z443⟩,Z1125,Z2124,(R u63 (R u57 Z3011 57) 63)⟩,⟨Z571,Z1290,Z2358,Z3339⟩,⟨Z769,(R u94 Z1551 94),(R Z2619 u52 52),Z3566⟩⟩,⟨⟨⟨Z179,Z3791,Z179,Z179⟩,Z945,Z1905,(R (R Z2853 u103 103) u127 127)⟩,⟨Z469,(R u71 Z1169 71),Z2177,(R u57 Z3124 57)⟩,⟨Z609,Z1363,(R Z2404 u39 39),Z3425⟩,⟨Z802,Z1582,(R (R u116 Z2694 116) u124 124),Z3596⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3839,(R Z298 u69 69),(R Z298 u69 69)⟩,Z999,Z1957,(R u57 Z2917 57)⟩,⟨Z491,Z1212,Z2236,(R u64 (R u63 Z3220 63) 64)⟩,⟨Z665,Z1396,(R u57 Z2490 57),Z3463⟩,⟨Z865,(R (R Z1657 u92 92) u128 128),(R u101 Z2742 101),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,(R Z1760 u97 97),Z2780⟩,⟨⟨Z387,Z3944,Z387,Z387⟩,Z1076,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨Z535,(R u57 Z1250 57),Z2336,Z3324⟩,⟨(R u71 Z740 71),(R u94 Z1535 94),Z2566,Z3519⟩⟩,⟨⟨⟨Z154,Z3767,Z154,Z154⟩,Z918,(R Z1842 u52 52),Z2804⟩,⟨⟨Z450,(R (R Z4137 u60 60) u124 124),Z450,Z450⟩,(R u7 Z1137 7),Z2140,(R u57 Z3015 57)⟩,⟨Z577,(R Z1310 u30 30),Z2367,Z3382⟩,⟨Z773,(R u63 Z1560 63),Z2636,Z3572⟩⟩,⟨⟨⟨Z184,Z3809,Z184,Z184⟩,Z958,(R u37 Z1911 37),(R u64 Z2868 64)⟩,⟨Z476,Z1182,Z2195,(R u121 Z3149 121)⟩,⟨(R Z621 u5 5),Z1367,(R (R Z2433 u103 103) u127 127),Z3433⟩,⟨Z806,(R Z1601 u127 127),Z2700,Z3616⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 Z1006 116),Z2029,(R u57 Z2921 57)⟩,⟨Z497,Z1219,Z2276,(R u64 (R u63 Z3266 63) 64)⟩,⟨(R Z677 u30 30),Z1402,(R u57 Z2503 57),Z3477⟩,⟨Z871,Z1726,Z2754,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3727,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1773,Z2786⟩,⟨⟨(R u1 Z402 1),(R (R Z3996 u60 60) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1086,(R u121 Z2093 121),(R u57 Z2951 57)⟩,⟨(R Z545 u67 67),(R u121 Z1265 121),Z2345,Z3330⟩,⟨(R u71 Z749 71),(R u94 Z1539 94),(R u116 Z2583 116),Z3531⟩⟩,⟨⟨⟨Z158,Z3778,Z158,Z158⟩,Z924,(R u116 Z1863 116),(R u63 Z2811 63)⟩,⟨⟨Z454,(R (R Z4159 u60 60) u124 124),Z454,Z454⟩,(R u7 Z1146 7),Z2150,Z3105⟩,⟨(R (R Z595 u92 92) u108 108),(R Z1314 u30 30),Z2372,Z3388⟩,⟨Z783,Z1565,(R u116 Z2677 116),Z3578⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3824,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z969 u67 67),(R u101 Z1932 101),(R u116 Z2897 116)⟩,⟨Z480,Z1194,(R Z2220 u108 108),(R u94 Z3193 94)⟩,⟨(R Z650 u69 69),Z1385,Z2465,Z3443⟩,⟨Z833,Z1606,(R u37 Z2719 37),Z3635⟩⟩,⟨⟨⟨Z334,Z3874,Z334,Z334⟩,Z1025,Z2050,(R u57 Z2925 57)⟩,⟨Z505,Z1224,(R u37 Z2294 37),(R u64 (R u63 Z3273 63) 64)⟩,⟨(R u94 Z697 94),Z1411,(R u121 Z2523 121),Z3488⟩,⟨Z877,Z1730,Z2762,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3708,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z882,Z1749,Z2769⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1049 u5 5),Z2055,(R u121 Z2935 121)⟩,⟨Z520,Z1229,(R u101 Z2311 101),Z3317⟩,⟨(R u7 Z719 7),(R Z1472 u30 30),Z2541,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2794⟩,⟨⟨Z436,Z4034,Z436,Z436⟩,(R Z1101 u30 30),(R Z2112 u97 97),(R u57 Z2956 57)⟩,⟨Z568,(R u121 Z1276 121),Z2351,Z3336⟩,⟨Z761,(R u94 Z1545 94),(R Z2615 u52 52),Z3550⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3786,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z940 u3 3),(R u101 Z1892 101),Z2833⟩,⟨Z459,(R u71 Z1161 71),(R Z2168 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z600,Z1341,(R u63 Z2388 63),Z3408⟩,⟨Z797,(R u63 Z1572 63),(R u116 Z2686 116),Z3593⟩⟩,⟨⟨⟨Z264,Z3833,Z264,Z264⟩,(R Z994 u52 52),(R u101 Z1939 101),(R u57 Z2914 57)⟩,⟨Z486,Z1205,Z2228,(R u64 (R u63 Z3214 63) 64)⟩,⟨Z657,(R Z1392 u92 92),(R (R Z2486 u108 108) u128 128),Z3456⟩,⟨(R u65 Z853 65),(R u94 Z1634 94),(R u101 Z2736 101),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3715,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z891,Z1755,Z2773⟩,⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1070 u69 69),Z2064,(R u121 Z2939 121)⟩,⟨Z526,(R u57 Z1244 57),Z2330,Z3321⟩,⟨Z728,(R u94 Z1529 94),(R Z2563 u52 52),Z3512⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z915,Z1833,Z2798⟩,⟨⟨Z444,(R (R Z4062 u60 60) u124 124),Z444,Z444⟩,Z1129,Z2128,(R u63 (R u57 Z3012 57) 63)⟩,⟨Z572,Z1291,Z2359,Z3341⟩,⟨Z770,Z1553,(R u116 Z2626 116),Z3568⟩⟩,⟨⟨⟨Z181,Z3792,Z181,Z181⟩,Z948,(R u37 Z1906 37),(R (R Z2856 u103 103) u127 127)⟩,⟨Z470,(R u71 Z1172 71),Z2191,(R u121 Z3136 121)⟩,⟨Z612,Z1364,Z2409,Z3427⟩,⟨Z803,Z1584,(R (R u116 Z2697 116) u124 124),Z3613⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3840,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u116 Z1000 116),Z2011,(R u57 Z2918 57)⟩,⟨Z493,Z1213,Z2238,(R u64 (R u63 Z3221 63) 64)⟩,⟨Z670,Z1397,(R u57 Z2493 57),Z3469⟩,⟨Z866,Z1712,(R u101 Z2746 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,(R Z1761 u97 97),Z2781⟩,⟨⟨(R u1 Z389 1),(R (R Z3957 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1077,(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨Z538,(R u57 Z1251 57),Z2339,Z3325⟩,⟨(R u71 Z742 71),(R u94 Z1536 94),(R Z2567 u52 52),Z3521⟩⟩,⟨⟨⟨Z155,Z3769,Z155,Z155⟩,Z919,(R Z1843 u52 52),Z2805⟩,⟨⟨Z451,(R (R Z4144 u60 60) u124 124),Z451,Z451⟩,(R u7 Z1139 7),Z2141,(R u121 Z3039 121)⟩,⟨Z583,(R Z1311 u30 30),Z2368,Z3384⟩,⟨Z775,(R u63 Z1562 63),Z2646,Z3574⟩⟩,⟨⟨⟨Z185,Z3816,Z185,Z185⟩,Z961,(R u37 Z1913 37),(R Z2882 u52 52)⟩,⟨Z477,Z1183,(R Z2217 u108 108),Z3158⟩,⟨(R Z625 u5 5),Z1378,(R (R Z2434 u103 103) u127 127),Z3434⟩,⟨Z811,(R Z1602 u127 127),(R u37 Z2703 37),Z3619⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3866,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u116 Z1012 116),Z2030,(R u57 Z2922 57)⟩,⟨Z499,Z1220,(R u37 Z2278 37),(R u64 (R u63 Z3267 63) 64)⟩,⟨(R Z678 u30 30),Z1405,(R Z2511 u33 33),Z3479⟩,⟨Z873,Z1727,Z2757,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3732,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2790⟩,⟨⟨Z410,(R (R Z4014 u60 60) u124 124),Z410,Z410⟩,Z1088,(R u121 Z2096 121),(R u57 Z2952 57)⟩,⟨Z546,(R u121 Z1268 121),Z2346,Z3332⟩,⟨(R u71 Z751 71),(R u94 Z1540 94),(R Z2592 u122 122),Z3534⟩⟩,⟨⟨⟨Z159,Z3780,Z159,Z159⟩,Z926,(R Z1866 u108 108),(R u63 Z2817 63)⟩,⟨⟨Z455,(R (R Z4162 u60 60) u124 124),Z455,Z455⟩,(R u7 Z1148 7),Z2161,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R Z596 u92 92) u108 108),(R u94 Z1319 94),Z2374,Z3390⟩,⟨Z790,(R u63 Z1566 63),(R u116 Z2679 116),Z3581⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3825,(R Z189 u67 67),(R Z189 u67 67)⟩,Z970,(R u101 Z1933 101),(R u116 Z2898 116)⟩,⟨Z481,Z1195,(R Z2221 u108 108),(R u94 Z3194 94)⟩,⟨Z652,(R Z1388 u92 92),Z2476,Z3445⟩,⟨(R u65 Z840 65),(R u64 Z1613 64),Z2722,Z3644⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1028,Z2051,(R u57 Z2926 57)⟩,⟨Z509,Z1225,Z2299,(R u64 (R u63 Z3274 63) 64)⟩,⟨Z705,(R Z1418 u60 60),(R u121 Z2525 121),Z3500⟩,⟨Z878,Z1731,Z2764,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,Z1750,Z2770⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,Z1050,Z2057,(R u121 Z2936 121)⟩,⟨Z522,Z1235,(R u101 Z2316 101),Z3318⟩,⟨(R u7 Z722 7),(R u94 Z1475 94),Z2548,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,Z911,Z1818,Z2795⟩,⟨⟨Z440,(R (R Z4047 u60 60) u124 124),Z440,Z440⟩,(R Z1102 u30 30),Z2117,Z2999⟩,⟨Z569,(R u121 Z1277 121),Z2353,Z3337⟩,⟨Z762,(R u94 Z1546 94),(R Z2616 u52 52),Z3563⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3787,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z943 u3 3),(R u101 Z1901 101),Z2836⟩,⟨Z460,(R u71 Z1163 71),(R (R Z2169 u108 108) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z602,Z1349,(R u63 Z2394 63),Z3410⟩,⟨Z800,Z1580,(R u116 Z2689 116),Z3594⟩⟩,⟨⟨⟨Z267,Z3835,Z267,Z267⟩,(R Z995 u52 52),(R u101 Z1940 101),(R u57 Z2915 57)⟩,⟨Z487,Z1206,Z2232,(R u64 (R u63 Z3218 63) 64)⟩,⟨Z659,Z1393,(R (R Z2487 u108 108) u128 128),Z3458⟩,⟨Z859,(R u94 Z1635 94),(R u101 Z2738 101),Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3716,Z35,Z35⟩,Z892,Z1757,Z2776⟩,⟨⟨(R u71 Z368 71),Z3886,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1073 u69 69),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨Z529,(R u57 Z1245 57),Z2333,Z3322⟩,⟨(R u71 Z736 71),(R u94 Z1530 94),(R Z2564 u52 52),Z3514⟩⟩,⟨⟨⟨Z152,Z3757,Z152,Z152⟩,Z916,(R Z1839 u52 52),Z2801⟩,⟨⟨Z446,(R (R Z4076 u60 60) u124 124),Z446,Z446⟩,(R u7 Z1132 7),Z2138,(R u57 Z3013 57)⟩,⟨Z573,Z1302,Z2361,Z3351⟩,⟨Z771,Z1554,(R u116 Z2627 116),Z3569⟩⟩,⟨⟨⟨Z182,Z3803,Z182,Z182⟩,Z952,(R u37 Z1908 37),(R (R Z2858 u103 103) u127 127)⟩,⟨Z472,(R u71 Z1175 71),Z2193,(R u121 Z3137 121)⟩,⟨Z615,Z1365,Z2415,Z3430⟩,⟨Z804,Z1585,(R (R u116 Z2698 116) u124 124),Z3614⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3841,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1002,Z2022,(R u57 Z2919 57)⟩,⟨Z494,Z1215,Z2241,(R u63 Z3231 63)⟩,⟨(R Z673 u30 30),Z1399,(R u57 Z2497 57),Z3471⟩,⟨Z868,Z1723,Z2748,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,(R Z1763 u97 97),Z2783⟩,⟨⟨(R u1 Z392 1),Z3963,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1080,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨(R Z540 u67 67),(R u57 Z1253 57),Z2341,Z3327⟩,⟨(R u71 Z745 71),(R u94 Z1537 94),(R u116 Z2568 116),Z3524⟩⟩,⟨⟨⟨Z156,Z3775,Z156,Z156⟩,Z921,Z1857,Z2806⟩,⟨⟨Z452,(R (R Z4150 u60 60) u124 124),Z452,Z452⟩,(R u7 Z1141 7),Z2142,(R u121 Z3040 121)⟩,⟨(R Z593 u92 92),Z1312,Z2369,Z3385⟩,⟨Z780,(R u63 Z1563 63),(R u116 Z2674 116),Z3575⟩⟩,⟨⟨⟨Z186,Z3820,Z186,Z186⟩,(R Z964 u67 67),(R u37 Z1915 37),(R u116 Z2886 116)⟩,⟨Z478,Z1184,(R Z2218 u108 108),(R u64 Z3172 64)⟩,⟨(R Z646 u69 69),Z1379,Z2435,Z3437⟩,⟨(R u1 Z823 1),(R Z1603 u127 127),(R u37 Z2710 37),Z3620⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3868,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1017 u92 92),(R Z2033 u39 39),(R u57 Z2923 57)⟩,⟨Z500,Z1221,(R u37 Z2281 37),(R u64 (R u63 Z3268 63) 64)⟩,⟨(R u94 Z690 94),Z1406,(R u121 Z2516 121),Z3483⟩,⟨Z875,Z1728,Z2758,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1799,Z2791⟩,⟨⟨(R u65 Z415 65),Z4017,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1095,(R u121 Z2100 121),(R u57 Z2953 57)⟩,⟨Z554,(R u121 Z1270 121),Z2347,Z3333⟩,⟨Z754,(R u94 Z1541 94),Z2594,Z3536⟩⟩,⟨⟨⟨Z160,Z3782,Z160,Z160⟩,Z932,(R u37 Z1876 37),(R u63 Z2821 63)⟩,⟨⟨Z456,(R (R Z4165 u60 60) u124 124),Z456,Z456⟩,(R u7 Z1149 7),(R (R Z2164 u108 108) u122 122),(R u57 Z3111 57)⟩,⟨(R (R Z597 u92 92) u108 108),(R u94 Z1320 94),Z2380,Z3395⟩,⟨Z791,(R u63 Z1568 63),(R u116 Z2680 116),Z3585⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3828,(R Z190 u67 67),(R Z190 u67 67)⟩,Z976,(R u101 Z1936 101),Z2901⟩,⟨Z482,Z1196,Z2224,(R u94 Z3204 94)⟩,⟨Z653,(R Z1389 u92 92),(R (R Z2482 u108 108) u128 128),Z3449⟩,⟨(R u65 Z843 65),(R u64 Z1615 64),(R u101 Z2729 101),Z3645⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3876,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1032,Z2052,(R u57 Z2927 57)⟩,⟨(R Z514 u3 3),Z1226,(R u101 Z2304 101),(R u64 Z3278 64)⟩,⟨(R u7 Z710 7),Z1461,(R u121 Z2529 121),Z3501⟩,⟨Z879,Z1732,Z2765,Z3701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
