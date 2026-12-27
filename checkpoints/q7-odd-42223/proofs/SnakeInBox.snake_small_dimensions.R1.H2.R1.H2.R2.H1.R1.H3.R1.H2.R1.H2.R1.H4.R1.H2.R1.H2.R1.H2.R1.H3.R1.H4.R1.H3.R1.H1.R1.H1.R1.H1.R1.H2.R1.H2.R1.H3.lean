import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (lf 15503646887) (lf 1044949476249747652) (lf 139104127590605)) (node (node (lf 1302663) (lf 102265050841116) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 52232641470487) (lf 16443547829)) (node (node (lf 1253401) (lf 12482936890) (lf 1253401) (lf 1253401)) (lf 94902964506261946789871642) (lf 69825364418591) (lf 141304358772929)) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956063) (lf 61029942616163) (lf 3359035))) (node (node (node (lf 4630814725) (lf 11543085063) (lf 4630814725) (lf 4630814725)) (lf 129204361732267) (lf 1794243) (lf 140203773485287)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 794709) (lf 8255135803)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 9224218816401005428890) (lf 6510338081) (lf 3490053)) (node (lf 106113677893785) (lf 140200551833775) (lf 9076870068535266164902) (lf 3195211))) (node (node (node (lf 1237127) (lf 14362001415) (lf 1237127) (lf 1237127)) (lf 59926672416805) (lf 14832738445) (lf 15906513073)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 12148170915) (lf 14967070931) (lf 141304224768189)) (node (node (lf 121506572230797) (lf 16913031292) (lf 121506572230797) (lf 121506572230797)) (lf 68723839311917) (lf 1153045214430625952) (lf 3162395)) (node (lf 11476983971) (lf 9445602264933595480224) (lf 15638241481) (lf 3490145))) (node (node (node (lf 112711552868493) (lf 105563317338136) (lf 112711552868493) (lf 112711552868493)) (lf 1433647) (lf 15101206673) (lf 2007267)) (node (node (lf 810733704834072708) (lf 13087719478) (lf 810733704834072708) (lf 810733704834072708)) (lf 1396149973036711974) (lf 105181121517887267174711324) (lf 14093884496544365527102)) (node (node (lf 4228128799) (lf 15301640271) (lf 4228128799) (lf 4228128799)) (lf 106115557073053) (lf 59930430971941) (lf 3178801)) (node (lf 11611185285) (lf 112713432342661) (lf 68726792429645) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (lf 11879637157) (lf 1044949476249731208) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 1108007568553951430) (lf 16577781975)) (node (node (lf 10330320810210796666888) (lf 126456320278586) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105016045559987) (lf 123710025195679) (lf 1157564759124213952)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705567) (lf 13208364209916567371846) (lf 3350935))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (lf 102816082649251) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 109962706092076) (lf 1812127763) (lf 1812127763)) (lf 12953460881) (lf 794649) (lf 16980598971)) (node (node (lf 18143888236565) (lf 13423370312) (lf 18143888236565) (lf 18143888236565)) (lf 35738222026797) (lf 123710025212113) (lf 3162383)) (node (lf 123708011454621) (lf 9371810785588751548574) (lf 57731273498697) (lf 3457357))) (node (node (node (lf 9731907717) (lf 15301640199) (lf 9731907717) (lf 9731907717)) (lf 97318390292621) (lf 909391) (lf 1071986469257216176)) (node (node (lf 29139004465157) (lf 12080242740) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 1810525) (lf 9445872513900345131228)) (node (node (lf 121506572181645) (lf 13893173320) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810909) (lf 6913024035) (lf 3326235)) (node (lf 29140078338083) (lf 811075) (lf 7315742763) (lf 3457381))) (node (node (node (lf 918820095555379332) (lf 10201194520) (lf 918820095555379332) (lf 918820095555379332)) (lf 3154468903) (lf 102157552558725185994768402) (lf 2023651)) (node (node (lf 47832447000599) (lf 12214501430) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 139103322218701) (lf 140204310257855)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 139100905971869) (lf 13134550210374361710628) (lf 3326257)) (node (lf 99517413499013) (lf 1026930679425286276) (lf 15906726117) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 1908903) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 3288604689) (lf 117658213859356) (lf 3288604689) (lf 3288604689)) (lf 11879702701) (lf 1108007568553853078) (lf 2056315)) (node (node (lf 720660063086346376) (lf 13087801408) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911276699) (lf 140202699612375) (lf 3252619)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117047) (lf 13208364209366475784230) (lf 3506497))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 100344827939109294114897932) (lf 16040960177)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 6241869907) (lf 16846250171)) (node (node (lf 85835946946058649289785356) (lf 14362001475) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 33539064504349) (lf 141302345490593) (lf 3293455)) (node (lf 7084274890716363292816) (lf 35738356260913) (lf 15638257893) (lf 3178845))) (node (node (node (lf 10268844169) (lf 16912539772) (lf 10268844169) (lf 10268844169)) (lf 130303739125901) (lf 1958095) (lf 1007715)) (node (node (lf 83418980732527781374738436) (lf 123157382692916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661720085) (lf 68725987057749) (lf 9335178535360133824700)) (node (node (lf 8117288054694580748428) (lf 125357748158536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472891) (lf 15772475619) (lf 3293473)) (node (lf 55528357404677) (lf 1859779) (lf 15906726059) (lf 3228009))) (node (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (lf 11879702699) (lf 6241820755) (lf 2056403)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 1581239) (lf 1135030266232520908) (lf 9445881521099733975230)) (node (node (lf 10671579287) (lf 15301640276) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 130307497435301) (lf 3473717)) (node (lf 1368103) (lf 127008023060679) (lf 130307900350637) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 32438613270563) (lf 12175328519692063703106) (lf 16040943791)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 12953460909) (lf 5839167513) (lf 8389615675)) (node (node (lf 102815008792731) (lf 12885590080) (lf 102815008792731) (lf 102815008792731)) (lf 7010609527555859234970) (lf 9371950412022486253726) (lf 3350935)) (node (lf 123705863954589) (lf 105015911309471) (lf 9076870068535266394310) (lf 3227973))) (node (node (node (lf 188423) (lf 1105999) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 14832738501) (lf 17248936113)) (node (node (lf 1220629) (lf 138550008840236) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 14967087323) (lf 1711436586065690684)) (node (node (lf 103914654638235) (lf 15301640259) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977645) (lf 1013431976714698912) (lf 3211543)) (node (lf 2885984291) (lf 11806208975238779502624) (lf 1908967) (lf 3244383))) (node (node (node (lf 7379382255801213173892) (lf 94568200896536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707655931444491223180) (lf 14027432081) (lf 679987)) (node (node (lf 86321931657349) (lf 139650057355316) (lf 86321931657349) (lf 86321931657349)) (lf 11363464594523139899412) (lf 51132995575837) (lf 1720444884832075870)) (node (node (lf 8117414157133615890572) (lf 688207) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021037) (lf 59930430972003) (lf 3309863)) (node (lf 15369281699) (lf 55530236715013) (lf 9224444023324234498218) (lf 3244399))) (node (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 6241820693) (lf 1728691)) (node (node (lf 118209782145171) (lf 13087752250) (lf 118209782145171) (lf 118209782145171)) (lf 1482905) (lf 1135030266232406172) (lf 17249067261)) (node (node (lf 14966579351) (lf 123159664394326) (lf 14966579351) (lf 14966579351)) (lf 35738356211759) (lf 9003056068993060733092) (lf 3408183)) (node (lf 10847144907794593103878) (lf 1646665) (lf 15906676909) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 8560226109437932765320) (lf 139104127590573)) (node (node (lf 1433735) (lf 105563585773596) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 135804653068487) (lf 17114783975)) (node (node (lf 1677910037) (lf 117660227125306) (lf 1677910037) (lf 1677910037)) (lf 94905178124558541550665770) (lf 105784551419033653416149022) (lf 17249050849)) (node (node (lf 35736342749209) (lf 125359358771296) (lf 35736342749209) (lf 35736342749209)) (lf 34638576148527) (lf 57731273482279) (lf 3391803))) (node (node (node (lf 78582687194285503361908741) (lf 11543830572) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 1925315) (lf 131407411994799)) (node (node (lf 1543675923) (lf 105564659515436) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 696393) (lf 17114833147)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227823600260169882) (lf 6510321697) (lf 3514795)) (node (lf 123705863938201) (lf 140200551833759) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (lf 90673421238059478307602444) (lf 8707854109071898083468) (lf 17248886993)) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 16846151899) (lf 141304224653533)) (node (node (lf 121508719730843) (lf 17046683715) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311901) (lf 1859683) (lf 3195163)) (node (lf 12013854883) (lf 565315) (lf 1908937) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 10201096216) (lf 95118293049477) (lf 95118293049477)) (lf 3288719403) (lf 1728595) (lf 2007251)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 139103322218715) (lf 141304358985967)) (node (node (lf 6375612447) (lf 15302516836) (lf 6375612447) (lf 6375612447)) (lf 139101174472877) (lf 57731139018789) (lf 3244337)) (node (lf 15369347237) (lf 125907571875973) (lf 68726792429613) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 1368229) (lf 647245) (lf 1957999)) (node (node (lf 2214731789) (lf 10469629980) (lf 2214731789) (lf 2214731789)) (lf 1369121227842879504) (lf 999917328870719638) (lf 16577781943)) (node (node (lf 10805780631) (lf 138550948364346) (lf 10805780631) (lf 10805780631)) (lf 105016045559979) (lf 140202833862871) (lf 3162371)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 13208364209916567371814) (lf 3375425))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (lf 129205167055019) (lf 6241755205) (lf 16040960233)) (node (node (lf 10134659219) (lf 11543371820) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 598041) (lf 17114816747)) (node (node (lf 51129505521691) (lf 1597519) (lf 51129505521691) (lf 51129505521691)) (lf 35738222026781) (lf 123710025212065) (lf 3211535)) (node (lf 123705863905425) (lf 9371810785588483047582) (lf 7047274569) (lf 3342675))) (node (node (node (lf 10268778629) (lf 15301927012) (lf 10268778629) (lf 10268778629)) (lf 103915460059301) (lf 1712335) (lf 1153052362329948336)) (node (node (lf 46731190509573) (lf 13893009460) (lf 46731190509573) (lf 46731190509573)) (lf 6863008549520194945170) (lf 68725987057755) (lf 9445872513900345131196)) (node (node (lf 121508719730837) (lf 13422461000) (lf 121508719730837) (lf 121508719730837)) (lf 68723570745373) (lf 15504023779) (lf 3522845)) (node (lf 55528894275619) (lf 1614019) (lf 7449960547) (lf 3539301))) (node (node (node (lf 918828892453707908) (lf 13892780056) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468971) (lf 14698602707) (lf 2023635)) (node (node (lf 84023517438318590189256710) (lf 117659958689846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953510069) (lf 123709890863261) (lf 140203773386943)) (node (node (lf 10805829783) (lf 17047347326) (lf 10805829783) (lf 10805829783)) (lf 139100905906333) (lf 13134568224772871192612) (lf 3375413)) (node (lf 125906229502117) (lf 1026932878448541828) (lf 16980484331) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 1450149) (lf 876623) (lf 13503584176538449985582)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 12953460911) (lf 9076798001593970114710) (lf 8523849851)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 140202699579551) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117039) (lf 127008828350631) (lf 3522881))) (node (node (node (lf 13221666949) (lf 1597575) (lf 13221666949) (lf 13221666949)) (lf 1053944578930204834) (lf 14027432133) (lf 17248936169)) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 6241869851) (lf 16846119099)) (node (node (lf 85837127663780156267462668) (lf 14362894422) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723570860085) (lf 141302345474257) (lf 3326223)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 128108608659657) (lf 3244381))) (node (node (node (lf 110511187435657) (lf 17046683655) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 123709085556937) (lf 1007699)) (node (node (lf 86321931657363) (lf 125356405981236) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125476) (lf 68725987057741) (lf 9445872510601273245884)) (node (node (lf 8117414157133615939732) (lf 126457259802696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 15504007331) (lf 3178789)) (node (lf 55528894275589) (lf 1613893) (lf 16040943843) (lf 3178861))) (node (node (node (lf 385055) (lf 125354526933016) (lf 385055) (lf 385055)) (lf 12819243183) (lf 5704933397) (lf 2056371)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (lf 12953510041) (lf 1008927827197264028) (lf 9445881521099197104318)) (node (node (lf 12819095707) (lf 15435874388) (lf 12819095707) (lf 12819095707)) (lf 35738356244527) (lf 9003074085041039229124) (lf 3506485)) (node (lf 56628540137507) (lf 7896134315035445444742) (lf 139104127639725) (lf 3449251)))) (node (node (node (node (lf 4630618117) (lf 10201653272) (lf 4630618117) (lf 4630618117)) (lf 58827831877675) (lf 1679555) (lf 17114718439)) (node (node (lf 14027071633) (lf 139648446742556) (lf 14027071633) (lf 14027071633)) (lf 11879686289) (lf 794711) (lf 8523833451)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 9224227824150620029098) (lf 1843297) (lf 3416479)) (node (lf 123705863954585) (lf 140200551866551) (lf 9076870068535266394278) (lf 3342661))) (node (node (node (lf 319495) (lf 1695879) (lf 319495) (lf 319495)) (lf 59926672416811) (lf 15906480325) (lf 17248919785)) (node (node (lf 29138736029715) (lf 139649520484396) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 14832853203) (lf 1711436586065559612)) (node (node (lf 121506840682651) (lf 15302418532) (lf 121506840682651) (lf 121506840682651)) (lf 35738221977629) (lf 1153045214564941984) (lf 3227927)) (node (lf 2886000675) (lf 1441187619047604256) (lf 15638257865) (lf 3277151))) (node (node (node (lf 86321394720901) (lf 98966247473176) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488486540) (lf 15101206729) (lf 1666398938913718322)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 68725718556701) (lf 1720444884832075838)) (node (node (lf 1302559) (lf 1695828) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 57731139264549) (lf 3326247)) (node (lf 125905692565667) (lf 97926090784102505085681668) (lf 1941613) (lf 3285391))) (node (node (node (lf 1187975) (lf 94568469331996) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 5704818709) (lf 9224480056518695862450)) (node (node (lf 118209782210711) (lf 109963645616186) (lf 118209782210711) (lf 118209782210711)) (lf 1581209) (lf 1826911) (lf 141304359002337)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (lf 35738356211743) (lf 9003074083391570215076) (lf 3424567)) (node (lf 11745419427) (lf 114912455614661) (lf 16980484301) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1044945627757707400) (lf 130307497500845)) (node (node (lf 1433759) (lf 10469531676) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 122609976533143) (lf 17114783959)) (node (node (lf 2214797335) (lf 123157785346106) (lf 2214797335) (lf 2214797335)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 17249050817)) (node (node (lf 53330676293663) (lf 126458870415456) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705591) (lf 61029942616103) (lf 3440955))) (node (node (node (lf 10000343173) (lf 12080021511) (lf 10000343173) (lf 10000343173)) (lf 129204227498147) (lf 1925339) (lf 140203773485231)) (node (node (lf 1812111379) (lf 11543273516) (lf 1812111379) (lf 1812111379)) (lf 1581233) (lf 696345) (lf 16980599019)) (node (node (lf 981886983952621714) (lf 139650862661696) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 6510223393) (lf 3547567)) (node (lf 106113677893777) (lf 7084410014100092207262) (lf 1908841) (lf 3260747))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 97318390292645) (lf 647239) (lf 1153052362330144976)) (node (node (lf 29138736029701) (lf 13087703092) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 14967070875) (lf 139104664527069)) (node (node (lf 121506840682645) (lf 17047249022) (lf 121506840682645) (lf 121506840682645)) (lf 33538661785629) (lf 6913040483) (lf 3244315)) (node (lf 8338730055520019054755) (lf 581699) (lf 1925227) (lf 3391845))) (node (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 3288719399) (lf 5839167571) (lf 2007219)) (node (node (lf 30238247673875) (lf 12214460470) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 123709890977949) (lf 141304358887647)) (node (node (lf 2080595991) (lf 16912449615) (lf 2080595991) (lf 2080595991)) (lf 103915996946589) (lf 13134568226422340206660) (lf 3260721)) (node (lf 15369412773) (lf 125907840311429) (lf 68726792233005) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 11879637129) (lf 745549) (lf 69826438324327)) (node (node (lf 3288473613) (lf 13892812828) (lf 3288473613) (lf 3288473613)) (lf 11879702701) (lf 1108007568553951382) (lf 16577650871)) (node (node (lf 10268893321) (lf 139650460008506) (lf 10268893321) (lf 10268893321)) (lf 103916399648939) (lf 123710025162911) (lf 3195139)) (node (node (lf 35736342700049) (lf 138553766936676) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405471) (lf 13208337187768711561254) (lf 3408193))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (lf 129205167022243) (lf 7315497029) (lf 17248936173)) (node (node (lf 10403094675) (lf 13892943916) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 1794139) (lf 17114816731)) (node (node (lf 51129237069845) (lf 688195) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311931) (lf 141302345490641) (lf 3244303)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 7047258185) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 15436144742) (lf 110511187370117) (lf 110511187370117)) (lf 95119232770189) (lf 1695943) (lf 1153052362061512880)) (node (node (lf 46732801187861) (lf 12080283700) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 68725718605909) (lf 9445872513900345000124)) (node (node (lf 121508719730829) (lf 117661166649416) (lf 121508719730829) (lf 121508719730829)) (lf 106115557187757) (lf 15772459235) (lf 3178785)) (node (lf 29140078338053) (lf 1630403) (lf 7449960491) (lf 3359079))) (node (node (node (lf 253969) (lf 10201235480) (lf 253969) (lf 253969)) (lf 7449468967) (lf 14430134419) (lf 2023603)) (node (node (lf 84023517546408279781031942) (lf 123157516910646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499317) (lf 139103322218653) (lf 9445881521099734106334)) (node (node (lf 12819112095) (lf 14362001492) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 130307497681093) (lf 3391797)) (node (lf 125905692565637) (lf 1630279) (lf 15906726061) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 1044931881714614408) (lf 745539) (lf 16040943847)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (lf 1450159) (lf 5839167561) (lf 8389615723)) (node (node (lf 10404368998033204142098) (lf 12885549120) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 102816351084699) (lf 8265145767599913156766) (lf 3293443)) (node (node (lf 88521357631641) (lf 139654889193596) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117023) (lf 131407143297191) (lf 3547567))) (node (node (node (lf 13221798021) (lf 13422362631) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 14832771277) (lf 16040927409)) (node (node (lf 14161207443) (lf 125355869110316) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 6376087635) (lf 2072701)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860077) (lf 141302345375905) (lf 3178773)) (node (lf 1335331) (lf 1441187619047702576) (lf 15638257893) (lf 3277149))) (node (node (node (lf 13490069641) (lf 17046757502) (lf 13490069641) (lf 13490069641)) (lf 6936768500368374268044) (lf 14027432137) (lf 1007667)) (node (node (lf 99516071190675) (lf 126455917625396) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 68725987057693) (lf 2089087)) (node (node (lf 8117414157133615939724) (lf 138551887888456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021045) (lf 15772442787) (lf 3211559)) (node (lf 10773348923200854310916) (lf 55530505183301) (lf 16846282987) (lf 3342701))) (node (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (lf 16040468655) (lf 51132995624981) (lf 1859795)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 1499289) (lf 1135030266232520860) (lf 9445881518900173848766)) (node (node (lf 14966579355) (lf 16912449620) (lf 14966579355) (lf 14966579355)) (lf 35738356244511) (lf 9003074085041039229092) (lf 3522869)) (node (lf 56628540203047) (lf 8486430125394151096454) (lf 16980484325) (lf 3473785)))) (node (node (node (node (lf 2483200005) (lf 10469212167) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 1794253) (lf 16040911023)) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (lf 1450157) (lf 712777) (lf 8523833435)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 6510338141) (lf 3449251)) (node (lf 123708011454623) (lf 140200551866543) (lf 8781695141208057757862) (lf 3227975))) (node (node (node (lf 581639) (lf 688135) (lf 581639) (lf 581639)) (lf 59926403964965) (lf 13758931085) (lf 15906709713)) (node (node (lf 29139004465171) (lf 100067638165556) (lf 29139004465171) (lf 29139004465171)) (lf 3959840787) (lf 16846135515) (lf 14020088513050138345532)) (node (node (lf 121506572230805) (lf 15436636262) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311925) (lf 9445746397716005126304) (lf 3277079)) (node (lf 6644097059) (lf 1441187618913386528) (lf 15638241481) (lf 3318163))) (node (node (node (lf 95117487743109) (lf 100065759117336) (lf 95117487743109) (lf 95117487743109)) (lf 8707709974640019669132) (lf 123709085524113) (lf 2023669)) (node (node (lf 99516339626117) (lf 105565330604086) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 68725718491165) (lf 1720444884831944766)) (node (node (lf 2214846491) (lf 14362001487) (lf 2214846491) (lf 2214846491)) (lf 106115557138605) (lf 59930162520101) (lf 3195179)) (node (lf 125906229436579) (lf 97926681115941660810297348) (lf 68726792478821) (lf 3309935))) (node (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 12544200348022960848916) (lf 16980549861)) (node (node (lf 6715326495144419672198) (lf 12482895930) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105565331554456) (lf 69825498701855) (lf 17249067233)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956087) (lf 9003074085041038983332) (lf 3473719)) (node (lf 15503515811) (lf 110514274869385) (lf 16980484269) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 1044949476249747592) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 13087506460) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 135804116066455) (lf 17114783927)) (node (node (lf 2214797333) (lf 125356808634426) (lf 2214797333) (lf 2214797333)) (lf 94905178124558541550600218) (lf 140202833862875) (lf 17248821441)) (node (node (lf 35736342732825) (lf 138553498501216) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705583) (lf 61029808365607) (lf 3522875))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 11074084997) (lf 11074084997)) (lf 129205167038635) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 5570207763) (lf 13087637548) (lf 5570207763) (lf 5570207763)) (lf 1450129) (lf 794697) (lf 16980599003)) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 12986944728738600452128) (lf 3383707)) (node (lf 123705863938193) (lf 9371810785588751548590) (lf 7047274597) (lf 3342667))) (node (node (node (lf 84122371432581) (lf 15033491552) (lf 84122371432581) (lf 84122371432581)) (lf 103915728511147) (lf 778319) (lf 1153052362330144944)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 12550824099) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 103914386137229) (lf 13422420040) (lf 103914386137229) (lf 103914386137229)) (lf 68723570810925) (lf 7181492323) (lf 3277083)) (node (lf 1351717) (lf 680003) (lf 7449976939) (lf 3424613))) (node (node (node (lf 112711552966797) (lf 109961363914776) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 5704933395) (lf 2056439)) (node (node (lf 30238650343447) (lf 13893025846) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 139103053766813) (lf 141304358756543)) (node (node (lf 4228112407) (lf 16913129596) (lf 4228112407) (lf 4228112407)) (lf 139100905971885) (lf 13134568226422340206628) (lf 3309873)) (node (lf 15369281669) (lf 918844288368394372) (lf 13429720636300764741676) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 1368201) (lf 876621) (lf 69826438291503)) (node (node (lf 3288473609) (lf 10469670940) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 1108003719927611542) (lf 3080296)) (node (node (lf 10268876937) (lf 12885450816) (lf 10268876937) (lf 10268876937)) (lf 103916399648923) (lf 140202833862815) (lf 3227907)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 13208364209916567142438) (lf 3440961))) (node (node (node (lf 13221601413) (lf 12885426183) (lf 13221601413) (lf 13221601413)) (lf 837765199746654370) (lf 7315628109) (lf 16040960209)) (node (node (lf 12013707411) (lf 11543412780) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 6376104027) (lf 17114816699)) (node (node (lf 51129505521685) (lf 1597524) (lf 51129505521685) (lf 51129505521685)) (lf 33539064504365) (lf 123710025113761) (lf 3260687)) (node (lf 123708011454609) (lf 1581121) (lf 1621353597059760200) (lf 3490133))) (node (node (node (lf 13490004101) (lf 16912449543) (lf 13490004101) (lf 13490004101)) (lf 130303739125925) (lf 1827023) (lf 1153051262549885104)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 29140480991253) (lf 68725718605853) (lf 9445872513899808129212)) (node (node (lf 6936696433977169445004) (lf 123158724870216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 15369789603) (lf 3277089)) (node (lf 55528894341157) (lf 1728707) (lf 16040960235) (lf 3457383))) (node (node (node (lf 385041) (lf 117657945423896) (lf 385041) (lf 385041)) (lf 7449600047) (lf 14698569875) (lf 2056419)) (node (node (lf 87421443301523) (lf 125356540198966) (lf 87421443301523) (lf 87421443301523)) (lf 12282405017) (lf 139103053652125) (lf 9445881521099734106302)) (node (node (lf 14966595743) (lf 15033172052) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 134706081079493) (lf 3424565)) (node (lf 125906229436549) (lf 98530627489893313900199942) (lf 139104127639781) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438747504683) (lf 876635) (lf 17114718443)) (node (node (lf 14026940557) (lf 126454307012636) (lf 14026940557) (lf 14026940557)) (lf 12953460911) (lf 712789) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 13893107776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 138001260044443) (lf 9371954918371161129118) (lf 3326211)) (node (lf 106113677910173) (lf 105015911309487) (lf 135805189808295) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 13422878792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 15906513101) (lf 17248936145)) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405347) (lf 6376087579) (lf 1711436586065690716)) (node (node (lf 88521223397517) (lf 15033983072) (lf 88521223397517) (lf 88521223397517)) (lf 68723570860061) (lf 1153045214564942032) (lf 3162391)) (node (lf 2617548835) (lf 1441187619047702560) (lf 15638257865) (lf 3211615))) (node (node (node (lf 13490135177) (lf 85772107743256) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486564) (lf 15101206733) (lf 811059)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 8117414155484147122316) (lf 139651399532616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399599773) (lf 1876069) (lf 3227943)) (node (lf 11611185315) (lf 55531042054213) (lf 16040943787) (lf 3211631))) (node (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 11745452199) (lf 6241820741) (lf 1859763)) (node (node (lf 118208171532435) (lf 105565599039546) (lf 118208171532435) (lf 118208171532435)) (lf 1581237) (lf 1135028616763637916) (lf 9408965512754617893054)) (node (node (lf 12819095703) (lf 17046683732) (lf 12819095703) (lf 12819095703)) (lf 69823350956091) (lf 8707908163813707907236) (lf 3359031)) (node (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 15906676941) (lf 3506553)))) (node (node (node (node (lf 4630683653) (lf 10470088732) (lf 4630683653) (lf 4630683653)) (lf 102816082665643) (lf 1925325) (lf 17114718383)) (node (node (lf 7674638256168252833928) (lf 100067101294636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 712729) (lf 8523833403)) (node (node (lf 102815008776339) (lf 125357211287616) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150619963546) (lf 6510338129) (lf 3482023)) (node (lf 88521223381137) (lf 140200551866527) (lf 9076843046387410583718) (lf 3162443))) (node (node (node (lf 1122439) (lf 1106004) (lf 1122439) (lf 1122439)) (lf 26941055082509) (lf 15906611405) (lf 17248919729)) (node (node (lf 46732801122323) (lf 102266661453876) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 14832853147) (lf 1711436585126035516)) (node (node (lf 103914386186381) (lf 16912449603) (lf 103914386186381) (lf 103914386186381)) (lf 35738221912093) (lf 1153045214564843680) (lf 3522841)) (node (lf 11476967587) (lf 17248559295) (lf 1908965) (lf 3342687))) (node (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488437388) (lf 14027399313) (lf 2056437)) (node (node (lf 810731505810817156) (lf 12214362166) (lf 810731505810817156) (lf 810731505810817156)) (lf 1499191) (lf 105180088500219139439820828) (lf 1720444884026638398)) (node (node (lf 2214846487) (lf 15033172047) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 59930430971973) (lf 3522861)) (node (lf 12148121765) (lf 125907840344261) (lf 68726792478765) (lf 3342703))) (node (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 1761367) (lf 16980549813)) (node (node (lf 7896026205551422750854) (lf 13893058618) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 69825364451415) (lf 17249067201)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 69823350956079) (lf 1892455) (lf 3522871)) (node (lf 15503581351) (lf 114912455598217) (lf 15906480301) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25bc4cbc49b12d9 0x126c253894c9333 0x139c27784269337 0x108e2118016933b) (w 0x267e0d38199010d 0x26861ab831304b5 0xa2c39487fb0ec1 0xa7432349a380f2)) (q (w 0x269e401876c934b 0x200c3f749a98fde 0x26b634789ab9002 0x1a6419689af8d72) (w 0xc38c87169363 0x26ce34c86b88e2f 0x26d64a684971295 0xb4c4dbc71d0edd))) (q (q (w 0x26d24dcc78f055a 0x26f637689bb8d0a 0x13da4dfc1af0a7d 0x270e30489c1884a) (w 0x106438787eb0f45 0x13a421349c58006 0x12844a549c789c6 0x271c4e5c94f1393)) (q (w 0x185c2fa86c9139b 0x25444948949137a 0x26f430d89530b4e 0x27463928792939f) (w 0x25424e9c2ad05a9 0x17f42fa88a9039e 0x2224066894a93ab 0xb544ea86c9133a)))) (q (q (q (w 0x1fbc38d876d05a6 0x23ec15783270d1e 0x24a41c8839b1226 0x26f44e786171292) (w 0x252449489cc8723 0x275e3f087c8939b 0x15142b389d98ee2 0x2754192895105a6)) (q (w 0x1b2436685db0bea 0x238c4eac2ad139a 0x186c4a986170722 0x1c3a1c8c9cf137a) (w 0x231a387c0030e22 0x1caa1c8c6f10722 0xc03c870d0ffa 0x1fc43f9878e8e23))) (q (q (w 0x185c4e649db876e 0x27764078776939b 0x278617089df8f16 0x272a3e6c80f0f99) (w 0xb7c1d2816d0a7a 0x2796237867a93c7 0xd544f182ed11c5 0x1b24366862f06be)) (q (w 0x187c3788391139a 0x127c4334391937a 0x231a4e6c94d05f2 0x1a1c47189cd13aa) (w 0x185c4e783910d0a 0xe464de861b12a6 0xfd424b84891299 0x198c41b89491252))))) (q (q (q (q (w 0x19744de861b1296 0x118429e43918722 0x273e4018800939b 0x278e1db89d58f1a) (w 0x97c12d81bf0469 0x27a615782d493cf 0x20124f5c7230f5d 0x7ac2ba49ed936e)) (q (w 0x8ec1da49ef8bf2 0x1fe24f8c3030d72 0x1fb434749f38e4a 0x6740d7808693eb) (w 0x27e60f8821493ef 0xb4a4fdc1c1040d 0x27fe1a389fd839e 0x1a3a500c05f013d))) (q (q (w 0x280e3b6871b0fde 0x1c6603c87190e65 0x1afa399c05f04bd 0x2532502c5db0992) (w 0x196a503c867093e 0x1c9c2318a098fc6 0x28360d580869417 0xb8c07184911369)) (q (w 0x23ea4dac36f0eee 0x21c35d839f0d32 0x14fc29d84610992 0x1e2c3ff83b702fe) (w 0xdbc4e589b50e4e 0x252449483f50de2 0xbd447182ad106e 0x244c17c88c7067a)))) (q (q (q (w 0x26f430f861b05f6 0xe464dd839112aa 0x25324dac4db0d75 0x203c3ff49bb892e) (w 0x26f632d86bb0fc6 0x109a4e5c7250ee9 0x193a507c4eb09ca 0x17e4151825f012e)) (q (w 0x2846407878a812f 0x204c3bdc7f30ef5 0x285627d86d89427 0x3f60b880b301f9) (w 0x285e2a585b50b35 0x204a50cc7f30fe1 0x203c4064a1b8fe6 0x1dfe392877e943b))) (q (q (w 0xeda508ca111019 0x1f0c3e04a1f86fa 0xdf44f083b48f83 0x288e4ea83bc9443) (w 0x106439587fd0f41 0xe1436e4a2580f2 0x28a60ba8122944f 0x193239bc7fb0e6d)) (q (w 0x19fc4ba4a2b854a 0x28be2de88d2945b 0x5a518c5850db5 0x1f1a519c8f9105a) (w 0x116c2a047c78fe6 0x20fc4ad8086946b 0x15142d38568946f 0x28ee22d84069473)))))) (q (q (q (q (q (w 0x1a3a497c92f002d 0xbec4604a3d8b4e 0x1d72520c2f9147f 0x269c3c6475d8ffa) (w 0x78c2e082149487 0x19f430186ca948b 0xa7415288a2948f 0x1ce43fe87429493)) (q (w 0x1e4c4f9868e8e87 0x27ce22d864e8f27 0xa8422d87070c9d 0x10cc1f54a4b8bf2) (w 0x1b2a526c407080a 0x12844b84a4f8bfa 0xf2c1e6840494a3 0x295625088cc94a7))) (q (q (w 0x21a52bc8030f89 0x1c943a542938526 0x296632c847c8e97 0x296e225844d080d) (w 0x2976139816d010d 0x21a52fc38d010d 0xab41704a6183f6 0x29964ec856894c7)) (q (w 0xb5a533ca53002d 0x280c16b4a69855a 0x7ec10a4a6b855a 0x29be0eb828d14db) (w 0x21ba403c7e1100d 0x194c35d4a71892e 0x1a6435d4a7388fa 0x1e4e3c983bc94eb)))) (q (q (q (w 0x29de34985e30d71 0x29e638d878d0779 0x29ee1f88689091d 0x1f24347871f0fe9) (w 0x1fd630d86ee8e3f 0x1db253ec6a30d91 0x1b2253cc2db14f2 0x6c253fc43b0872)) (q (w 0x2a0629b854102de 0x2a0e14e85fd0c9d 0x1922542c5f50ae9 0x180c2ba4a878bb6) (w 0x2a2e2a585729513 0x5a546c279010d 0x22e2547c2c9058e 0x21da548c339067a))) (q (q (w 0xe540434a93867a 0xc9c4504a958726 0x68c51a4a978672 0x1a9c2134a9989da) (w 0x150254ec6a51537 0xd6c3664a9f88a6 0x2a8e14680869543 0xc74190816d1519)) (q (w 0x297e1c58a5e951b 0xc82552c1a30221 0x19c42464aa78446 0x2aae08c80869553) (w 0x1bc2556c3851249 0x2472557c50b0d0a 0x116c29c4ab18942 0xe741cf80869567))))) (q (q (q (q (w 0x2ade194890a956b 0xc6a128c25102a9 0x1e8420c4ab9872e 0x2af62a785749577) (w 0x2aaa55fc4a110e1 0x87c55c4aab843e 0x4641cc831c9573 0x2ae655c80871583)) (q (w 0x293a561c6550d75 0x197c3694ac58e06 0x1ebc53946cf8d9e 0x1dcc38e8723100a) (w 0x1fcc3d646d38ede 0x1aec23e88050e3b 0x1b4c16c86550cb2 0x6840d1891c8e47))) (q (q (w 0x187c14a864c8f5b 0x29ce381896e8f5f 0x1b724ecc9d905a5 0x1a7c1814ac78caa) (w 0x5d426285169593 0x171c2e585649597 0x29ec33a859e959b 0x17ec54d4acf87e2)) (q (w 0x2a6e36786cd0bd6 0x1ae2568c7f31009 0x1a4c44d4ad38d26 0x2b5638186fd1132) (w 0x2b5e1fb85bb07e5 0x159a56cc7fd0e19 0xc9c1694adb8a8a 0x9d40434add855e)))) (q (q (q (w 0x117c0434adf8132 0xa4e154829295c3 0x1fd2154c5c30c9d 0x19bc37747f58d46) (w 0x186c100859a95c7 0x2b9e250888e95cb 0x193a574c2010b3d 0x116c3818aeb8426)) (q (w 0x19b405b4aed9126 0x12fc391848d0172 0x226427b83470972 0x21f443d80f115da) (w 0x7640f281e3002e 0x223c40f8575038e 0xf8c1ef83d3110e 0x224c22d80570812))) (q (q (w 0x1b4c16a47238992 0x21f41a382ad15db 0x2dc43f80b901aa 0x3c4246866d0d1a) (w 0x6b450f888281ab 0x3841a3811102fe 0x1c6c3c682f910fa 0x226c34986b71002)) (q (w 0x1234346868510fe 0x223c1e9887b01aa 0x116c02b840907c6 0x18fc085853e943f) (w 0x121c33d81c3042a 0x12fc06a8017143e 0x13dc43d84b9097a 0x17d42fc85711132))))))) (q (q (q (q (q (q (w 0x207c26487230bb6 0xf4c2038887111e 0x15c20483e307be 0x85206ac89308b6) (w 0x18fc0cd81ab14c2 0x109c28285370a72 0x70e0ec85750bd2 0x1ddc4068a3105c1)) (q (w 0xcf41db878b0e4e 0xbe41be887d055a 0x226c44c888310fe 0x1c1c56a817f0d1a) (w 0x14e424686fd0e06 0x21a243c45b0a6e 0x6ac327863f852a 0x175433d45318a62))) (q (q (w 0x44410980af0c92 0x109c2f485750a62 0x121c28685050906 0x3540e1801701e2) (w 0x101c4468887103e 0x15c20483e307be 0x2be2d2889308b6 0x109c07885050919)) (q (w 0x19a42a7854d002e 0xb8c4ee87fe81ab 0x220c19e837d0d76 0x1c1c56a84c91136) (w 0x42c29f85390dfa 0x38c07a887f055a 0x1daa0e1c45b091a 0xb54241c80d101e)))) (q (q (q (w 0xcf41be82ad0dba 0xbd405c888310fe 0x1a4c2a081110e0e 0x121444d853109ee) (w 0x13ec285850d0a0a 0x15bc44c887d0386 0x2bc32e867d0d02 0x221c446881f01aa)) (q (w 0x10241f183df080e 0x1694449845b00ae 0x17a40ec8574815f 0x11ac2368427002e) (w 0xf8c05786630cea 0x215c02b840907be 0x221c40f888f094a 0x169c44a85a5111a))) (q (q (w 0x223a057c89308b6 0x2bc44880d5892e 0xdf41da40af912e 0x141423584888387) (w 0x129402b8856890f 0xfc422d8407111e 0x169405780d51122 0x17ac32240af9126)) (q (w 0x1a3c57380ae81ab 0x14c630b80d4815f 0x175633e85f50d91 0x2bc44484a3111d) (w 0x1c8e1af86cc815f 0x34438587fb0e69 0x26404340d18006 0x12fc091472782de))))) (q (q (q (q (w 0x17442134735815a 0xd1c1694a1f887e 0x2b5606382da94c3 0x2a72577c9a905a5) (w 0x2a6e54d86cb0872 0x288615683391441 0x159c578c6510d71 0x25cc24b897c95e7)) (q (w 0x167a57ac68b0d1a 0x152c34483f10b66 0x28360cd8a0c95ef 0x2be61ac822704b9) (w 0x1b2257dc3e30af1 0x19f4337854d138e 0x5c60b8812495fb 0x1e9257fc06704bd))) (q (q (w 0x1ed4389c4190e26 0x1ed638189888f4b 0x2c064e381ad153d 0x2c0e35184a10f69) (w 0xdc4582c2f511e9 0x2a7c492817f076e 0x21e44ab89c71602 0x128425284a31312)) (q (w 0x25ac54e86a51606 0x1db438d878d128a 0xcc406682af05aa 0x226c35486a3121a) (w 0x56238dc6a311b2 0x16d42ba476d80ce 0x1a8c2518956938f 0x2c062e08574953f)))) (q (q (q (w 0x1502581c66f0cbe 0x21e422981a30e06 0x2a7425084a51312 0x1a944b5871b133a) (w 0x1c6e54f86a3128a 0x1592059c0b302e1 0x61c1db41718a8a 0x1e8e3d18418933b)) (q (w 0xb7254ec32b1339 0xbe443c4a9f83d6 0x1a8c38d8b07894a 0x2c26219864e8e37) (w 0x1cfa395c72b00f1 0x1c6c4bb47258e4a 0x280c16a473f8d46 0x2c361b88a9c9617))) (q (q (w 0x21a3e4c8070f91 0xb8a403c29f051e 0xf5c0b840e981d2 0x27a619989e882e3) (w 0x39e07380e50e21 0x109a587c2ad14c1 0xfc424385990aa2 0x151c2a489c49623)) (q (w 0x2c5602b84049627 0x5a3e4c7c90acd 0x26ca58bc0d901a6 0xccc53a4b19865a) (w 0x2c6e15682e494eb 0x2c76157832705a9 0x2c7e15f835305b9 0x1062590c9df076d)))))) (q (q (q (q (q (w 0xcf449247a78f4e 0x2c9626a86ba9647 0x17ec3644b278d32 0x1662594c6670cba) (w 0xb82595c6830c36 0x1fac3cc4b2d84ca 0x1fec38580028f33 0x17c0cf8158965f)) (q (w 0x2cce34986dc9663 0x2ba632e866115d1 0x19840ff861d0b35 0x88c12a4b358cba) (w 0x79c2ba4b3783ae 0x175c1184b398cfa 0x152c2a686288baf 0x78c2fc825e9677))) (q (q (w 0xd1c44188a300be 0x2cf615383250692 0x13ec3b78a1b0db1 0x132423c853905aa) (w 0x38c27d848c9437 0x203417286d9167f 0x1aec3ff880f0eee 0xbd446e82ad1436)) (q (w 0x129448d8861141a 0x7c44928693092e 0x192410a86fd0c16 0x1541538b3d0c9e) (w 0x116c418891700fe 0x15d448c86630cba 0x2e45764b3d8b82 0xab40798a1b0222)))) (q (q (q (w 0xf4c46e8087141a 0x85420482f504fe 0x129448d886100ae 0x1a4c4188917092e) (w 0x89c3144a1b8c16 0x23dc2fc8257043e 0xc941a383331146 0x2b4435d4aed922e)) (q (w 0x20b4043476f8ede 0x2b462a58b2a905b 0x13d23b7c76f05a9 0x15ca27ac4f9083a) (w 0xbec43844f98b7a 0x2d0e252891d1683 0x2d160ff86270b35 0x15f62be86610aed))) (q (q (w 0x2d1e228844b0c99 0x1bb25a1c4a11685 0x142c29f4b498cba 0x107c4e04b4b88b6) (w 0x1ebc506853e9383 0x244c48d85c30a16 0x245c37e84a3092e 0x128c4894b4d9062)) (q (w 0x21845a6845b169f 0x219a5a6cb43094a 0x2d4e17d8b518946 0x27dc29f4b5588b6) (w 0x2d6630f86fd16af 0x1bce37a86670de5 0xa0a37ac6fd16b2 0x1ebc3258211143e))))) (q (q (q (q (w 0x12e428780870c3e 0xa0e15286fd0dea 0xa0a37ac50b14e1 0x206c43286fd137e) (w 0xe4c5ab428390d6 0x206c43586f50506 0x27a141cb550dfa 0xbec14146f580a2)) (q (w 0xa0e5a184a5169a 0x14fa4dfc0f3010d 0xe8c0434a1f88ba 0xa045064a718742) (w 0x142c378853f0dda 0x244c48d845b0d0a 0x20c448b84a3092e 0xf342004b438dfa))) (q (q (w 0x182c50a4b4d8796 0x10e421a8400942b 0x188c4df849096ab 0x2c44213852908ba) (w 0xfc42438b55080e 0x12e424446238d12 0x6b427a49bf8976 0x173c2134b118342)) (q (w 0x2d66326864f087e 0x217255fc2fb157d 0x33417882d5055a 0xa945ac84e510ae) (w 0x1dd443588650b86 0x1a4c35d880b0f2a 0x2afc22d87070992 0x2d4c1a382fb10f2)))) (q (q (q (w 0x2d4e07a848c957f 0xa0c55f82f510c1 0x160c1724b5b894a 0x2a9431180e31242) (w 0x246c02b865b1106 0x11cc0668913123a 0x128424b85a50172 0xab434782d50946)) (q (w 0x1fbc3ba8b5b11ba 0x200c3ca87770fc6 0x1ffc400880b101e 0x218449286930d76) (w 0x2afc48889171062 0x13241a384a50506 0x249459e8a1a8507 0x2bb413f86290ba6))) (q (q (w 0x291432786490dfa 0x247c22d81e30bf2 0x188c49085a71492 0x247448d886100ae) (w 0x24442508497094a 0xa0c4518831122e 0x152c2bb45838b4a 0x14cc37645d383c6)) (q (w 0x15c21384090b9e 0x218427286850a16 0x125c252891d1236 0x159449283d30942) (w 0x1a4432886931106 0x1f1435f86b70692 0x1fbc3f98803100a 0x2444264868f0fe2)))))))) (q (q (q (q (q (q (q (w 0x170c21f85db122e 0x188c2fc891e8c47 0x1232311c2831146 0xdbc18d47c581e2) (w 0x109c071822705c6 0x220c2728357154a 0x245c48880b9019a 0x2a3c1904a1b855a)) (q (w 0x97455fc0630282 0x13ac2728427044e 0xc941a481c71106 0x245c48882d514d6) (w 0x1e543ba82ad1062 0x201453a88f70ff2 0x132434787f10fe6 0x18c0f0825c94d7))) (q (q (w 0x286c1138aed951e 0x13941ab8057084e 0x31c441886109d6 0x1abc5588a6b019a) (w 0x228c41889171222 0x203c3bb86230506 0x201453a88f70fda 0x132434787f10fe6)) (q (w 0x1ac45768a1a967b 0x13ac2728427044e 0x15c41889171222 0x228c55880c710c2) (w 0x203c3bb86230506 0xc9453a88f70fda 0x1a4c35d83491106 0x1fcc4028b3d124a)))) (q (q (q (w 0x13242c1868f0fe2 0x1ac42134a1b91ba 0x29ac27584e515db 0x220c50d84a1123a) (w 0x249434986bb0692 0x201453a88f7167a 0x132434787f10fe6 0xa0c45189171222)) (q (w 0x160e46e85830c46 0x1a142858aa90de1 0x185c2f6864a8c47 0x286e2e18b588fe3) (w 0x2d1a535c055013d 0x13da59ec2a10b86 0x186c3264b5b824e 0x2a9440d4b5d8b6e))) (q (q (w 0x2d7e020803f103e 0x23e647c8a0f1101 0x2d861a6838f0781 0x286a5b1c4971161) (w 0x14fc25c850d0526 0x129445888591622 0x229c41188ad092e 0x286e22d87070d6a)) (q (w 0x2d965a683eb0811 0x2d921f5c3cb07d5 0x116c2e1864f087e 0x12e413f8b5696cb) (w 0x2c0f08b59042a 0x19345258b65000a 0x116c1508b3d0b86 0xc7c47c4a4b8e0e))))) (q (q (q (q (w 0x23e619283490666 0x1e54156877505a9 0x1afc252880b10ba 0x27dc140827b11f2) (w 0x12f425f84b90a7e 0x19342648b4d16b2 0x116c383864f0bb6 0x2194507885691f3)) (q (w 0x15c47c80cd018e 0x193c2f68a4b007e 0x2cf4150845b0b86 0x2d345ac48f98e0e) (w 0x292e2ff864a93ef 0x53a47cc8f91435 0x117c5004a1b80be 0x12f425f831c9403))) (q (q (w 0x53c0318a8e967b 0x96a5a6c4bf167a 0x125c4bc4aab9556 0x71c10a4b578942) (w 0x1284252887096b3 0xc7c339831896cb 0x186c5718b2a8633 0x23e417d8b64863f)) (q (w 0x1cbe3ed872e91f3 0x88c1248b17029d 0x21c571c1190632 0x1a241f8849096cf) (w 0x2dae34986ba96d3 0x122e245866b0921 0x1dd405780cd13d1 0x202c40187950fde)))) (q (q (q (w 0x14fa248ca751002 0x1dba225c44f0896 0x1bba335c349019a 0xe3c557476f8c42) (w 0x23e42c14b6d8e02 0x78c2be45838506 0x1fec3a648f98bf2 0x160c5a74b6f8e52)) (q (w 0x128c250894e96e3 0x4425bac58316e7 0x2dbc03c4b778172 0x96c1ab8abe96df) (w 0x17b450782270d62 0x25244948a0f106e 0x297c5b34abf8946 0x252455f828f053e))) (q (q (w 0xd342518929106e 0x1a4c5b68956957f 0x2afc444866b0d22 0xab435a8b110992) (w 0x2afe2518497129a 0xa40a780b30221 0x17c42bb83e700c6 0x196c2a1855b12a2)) (q (w 0x169405c8473038e 0x1dd434789e905a6 0x200c3ca87e30fde 0x13941b08a0f101e) (w 0x1ffc400880b09d6 0x1a641998a750922 0x25244948abf11f6 0x160c26482ad0946)))))) (q (q (q (q (q (w 0x1ad45b88b1116ea 0x11ce25188e28167 0x219a059c5830166 0x160c2bbc4a3094a) (w 0x19b418d40b38166 0x1ac42e785d10dde 0x283e25188a89003 0x2ce14185830166)) (q (w 0x5a141c5f90af9 0x10fc32545838446 0x26ac35b4abf886a 0x2c4630b86ee9357) (w 0x2d9e35882270635 0xd5c5b34b6d858a 0x19225bac2c516e3 0x20b2299c6470a66))) (q (q (w 0xbd4059482d91fe 0x192a5bcc4a510c2 0x129442f4b7b8c3e 0x110412d4b7d8922) (w 0x12e43784b7f887e 0x12944374b81897a 0xbc45bc4b83892e 0x129442c40b38166)) (q (w 0x150422d891296f3 0x2e1648e87ad0946 0x1d963b287db0e9d 0x1f6e05984a11709) (w 0xd5c0aa831304a9 0x2e40e38a68970b 0xd5c02f8b31170a 0x24842dc859c970f)))) (q (q (q (w 0x119432d85430b0e 0x245c488891b07e6 0x2e2630581f11062 0x1a2424686750b35) (w 0x122c29c83f50c86 0x20c448b89111712 0x1f5a321c60b03e2 0x106430887a10ffa)) (q (w 0x13ec55986428f43 0x24943498b330db6 0xb8c5c380e3156a 0x1f8c406877505c2) (w 0x1fe440787950eee 0x20c448b80b30fda 0x24743ed836f055a 0x2c5a321c4d10f5a))) (q (q (w 0x12140438aa514de 0x2acc500840702f6 0x244c48d805708b6 0x1a3c25184970b4a) (w 0x245c48880b30c86 0x1eb448e88dd1062 0x2141d3464389a2 0x190c37e83a78752)) (q (w 0xea63ed84d1123a 0x1a3c35b85a5150d 0xa0440787ed0ffe 0x5ec36e83ab101a) (w 0x244c22d8ab309f6 0x2cc49286930946 0x1f6c55886fd06de 0x2ad438443a98752))))) (q (q (q (q (w 0x1ad41d481a3033e 0xea63ed8831122e 0x244c48e87ad1565 0xe9c37384a30942) (w 0x292405987db0752 0x14c50043a9846e 0x3bc23780b689a3 0x5c213811901a6)) (q (w 0x88c1138a8f010e 0x95c57f8063043e 0xc6a077c35704be 0x17c07746438d62) (w 0xc62077c35704be 0x17b4213811d04a2 0x2bb2128c3570bfe 0x2a3c18c831b023a))) (q (q (w 0x34c06c85828eef 0xd5c02f8b3104b6 0xd5c55581548b07 0x18c12687768fb7) (w 0x3bc2c187db00ce 0x88c18d40ef86ae 0x2cc12880ee8b07 0x3be41889171222)) (q (w 0x3be07784a10f59 0x1ffc4f4847914e9 0x20343ca880f0eea 0x24941c28b33102e) (w 0x246c55984fb0a16 0x2cc25184971226 0x12843d684a1123a 0x3be077825191ee)))) (q (q (q (w 0x2b8c3bbc2a31545 0x20c4077891106ae 0x65455147ad922e 0x20c407787ad0132) (w 0x203c50440ef922e 0xea407782508f5b 0x116c29b40ef91ba 0x129443042518a16)) (q (w 0x2492077c0ef0753 0x1a44349891d1686 0xab426d866b0942 0xea446e80ef1106) (w 0x1f4c2f340ef85ea 0x106620c879f0ff6 0x75438587fb0ea5 0x46c06f470b8006))) (q (q (w 0x2e140ac81550062 0x195c2b3479f80be 0x1f8e337859a8fb7 0x712077c0ef0751) (w 0x26452e480d8a9e 0x1e0640787809403 0x1e1a407c3050ed6 0x202c18287878f2a)) (q (w 0x11e40a98a750226 0x3ba504c3330172 0x13ec37b4a5d85f6 0x896112825694df) (w 0x1e7e1b0879f14bd 0x2d9211ac23504a9 0x1c1c1e04a8f94ba 0x2cc166879f1547))))))) (q (q (q (q (q (q (w 0x2a3c52e80ef06c2 0x1b7424189e88f3f 0x217c27d86931412 0xefc252853b10f2) (w 0xefe1b782ad06c2 0x109400481e10469 0x564056812501be 0xe541c9805f02aa)) (q (w 0xd8416683bf152a 0x8d63868002824b 0xd8405981251545 0x1e7c5478a5d01de) (w 0x494252885c824b 0x1294435412594ba 0x4960928a5d077f 0x49609282f101dd))) (q (q (w 0x28d2241c6ff16c1 0x255c4c4870d8e0e 0x2cc24184a30942 0x136c335448381de) (w 0xc56c87388cd7 0x1cbe39780788f3f 0x19ac444870d1125 0x12842518693055a)) (q (w 0x29761f88b149413 0x2824471870d11d9 0x2cc24184a30942 0x1662241c12501de) (w 0x120a386c68907e2 0x27a2241c0ef05e2 0x12443ca84790eea 0x1dd605788810ff2)))) (q (q (q (w 0x2826380850b0a75 0x19ac15682f311b5 0x240c504890d0d26 0x136c2488b7d120a) (w 0xbce25084970eea 0xbca248c45d010d 0x3bc05981250906 0x3f602080fc81df)) (q (w 0x1cd2092c44f1595 0x9ec2eb413d827a 0xfd61e683f485e7 0xfca241c4510c51) (w 0xf341fb43f3879a 0x1456227851487ef 0xfa228cc44f0a31 0x113c28b43e98796))) (q (q (w 0x175e5ab89988a2f 0x27ea103c043040d 0x10407f462984ee 0x16601f805881ff) (w 0x1c9a1f3c3cb07cd 0x114456f444f889e 0x11462288b3a8e4f 0x27ba39ac5b91669)) (q (w 0xe407547758d02 0x3b601c80ec81d7 0xf721f7c03d07dd 0xf0c1ed43dd8786) (w 0x140e223850287b7 0x184a308c4490c21 0xf1c23446138892 0x7e601d81f888d3))))) (q (q (q (q (w 0x2b5a0fbc03b03ed 0x169c56d4999879a 0x14c637c853093df 0x174a4fdc5f315f1) (w 0x1a0c5a245d38b6a 0x2a3e3448ace9413 0x2932551c3d115f9 0xf2c54d4a4d94a6)) (q (w 0x2a6e1e48b1294a7 0x2ae23d0c4490f41 0xe40734aab858a 0x27de5a389f681cf) (w 0xa558c4211699 0x1c8401140038e2a 0x1c5639680788047 0x1e2390c72900f1))) (q (q (w 0x1ea421840798e62 0x11a63d584688863 0x196a394c7e50cb5 0x1fa432d472d8fce) (w 0x1cc63f087ce8cb7 0x8a218c7e10861 0x200c3c140238f86 0x1ca640187288f07)) (q (w 0x1d7a396c7f30e59 0x1fec3a0475f8f2a 0x1c863fd87208e83 0x2aea11ac7fd0469) (w 0x1fac3ce47958ffa 0x1cee3f5873a8f3b 0x1f423abc7eb0ead 0x1ef43a847a98fd6)))) (q (q (q (w 0xe3de80028ea3 0x1d2203cc7bd00f1 0x1e243ad47498f12 0x1da63c487688eb7) (w 0x5a1e8c3d1002d 0x106c00b43cb8796 0xf3e1e780168837 0x5a1e6c3cd002d)) (q (w 0x24ac00b44218842 0x1eae49480168f13 0x5a3dec8a7002d 0x24ec00b47c3928a) (w 0x1f4644380168f9f 0x5a3f0c93d002d 0x231400b47e59266 0x1fa648880168fcf))) (q (q (w 0x5a3f5c8e1002d 0x250400b47f390ca 0x5e49b80168ff7 0x109a009c013084d) (w 0x54213400b8016 0x109e4198426802b 0xf1622283c507dd 0xfca1f7c44d07e9)) (q (w 0x11341fb43f3889a 0x10e021862887eb 0x1e221e6c0450799 0x20ec21343f79072) (w 0x11362268998884f 0x1ef2314c8370f55 0x21543e147899046 0x1ef642587ce8f57)))))) (q (q (q (q (q (w 0x1f823e1c81f0fa1 0x210c3f247cf909a 0x1f8641f892e8fa3 0x1fa23f2c8270fcd) (w 0x20ac3f547e79062 0x1fae40d87f28fd3 0x5a3f9c8510ff5 0xd5c5554017908e)) (q (w 0x1ff61ab8ab08ff7 0x1d4c3d185e103a9 0x1a20eacb2f0e1e 0x4c3f04753805e) (w 0x88c113800b1007 0x484210481f92b6 0x167433485a09047 0x208c16483208b3b))) (q (q (w 0xb8a411c6b30842 0xb1c1904827855a 0x12fc35988231067 0x21c08c83189047) (w 0xd34147829f14be 0x126024809e851f 0x20e615882b30e1d 0x20ee029845f013d)) (q (w 0x20fe16482c70841 0x122c246868907dd 0x1274255886e9097 0x1acc2634865940e) (w 0xb544d38778910f 0x4a453c2ad104e 0x52462c2c916ce 0x2dda321c2230c86)))) (q (q (q (w 0x15442ec48e181c6 0x1c643df49118c42 0x58c25785030122 0x2ccc1db83b50d76) (w 0x1fbc50e89d1139e 0x24a634987ed0ff2 0x442495c3570e65 0xb94071892f841e)) (q (w 0x2114388493383e2 0x260c0e5893512be 0x43e0878214926f 0x24ee1ab805f04a9) (w 0x24f634186210b31 0x2506195833f1141 0x250443d83291101 0x200e00a8802928b))) (q (q (w 0x1f0e00a80130f85 0x181c00a80131465 0x1b3436786a50d4e 0x5400987ea9333) (w 0x2aae50e86da940f 0x1664558c6750911 0x1d0c0754ab987e2 0x543c44743822a)) (q (w 0x181c00547898026 0x1b3436786a50d4e 0x11b400a83ce9577 0x122c246804508d6) (w 0x2b3e33a85989597 0x2b3a4cccabb1331 0x1b96245848f0dca 0x266255dc0c705a9))))) (q (q (q (q (w 0x284c36d48ff91fe 0x4c00587e69333 0x2c3f24acf802a 0x1ef256bc0150026) (w 0x2c3c44ad98026 0x2b6e45685fb0f13 0xd8c56fc5fd0d9d 0x2c00987e895c7)) (q (w 0x2b5a473c8e7002a 0xe0438a48cb9196 0x290c1db4ad786fe 0x1f0e00587c295db) (w 0x2bb658e837715d9 0x1b3248bc917159d 0xddc54e4acf86d2 0x200e005880295f3))) (q (q (w 0x15ca57eca4305a5 0x13e2589c3df0b66 0xe2436e44f987be 0x37e05680de8713) (w 0x2bb2508ca11076d 0x13f41c44aed864e 0xf243d643898d3e 0x111c36c43c7878e)) (q (w 0x58c36e4b158892 0x1e7c076416182c2 0x2c5e3db850281db 0x2cd6301867d0da1) (w 0xeda59dc70312bd 0x1d525a1c18306ea 0xf4433d4b45846a 0x1be43da4b47879e)))) (q (q (q (w 0x35c06e87ea8f6b 0x2d5e0c583b6969b 0xc9c1824b618656 0x1a9c5034b67855e) (w 0x1e8a503c86b0d4a 0xabc55d4b779072 0x2e162fa889496fb 0x2b625c3c5f51169)) (q (w 0x258c2fd80150016 0x2b6622b853c92c7 0x258a5c4c5fb122d 0x2c50349638bea) (w 0x21ae35386a510d6 0x1b72401c95b1005 0x287429d8a0789f6 0x2c00987f29717))) (q (q (w 0x110a4b3c967002a 0x18c01b4b8d80ce 0x2e462de83e6971f 0x1c8a5c9c18d0e29) (w 0x16cc2ba47238cfe 0x1e9426f4b958a96 0x2e5e255894a8f4b 0x2e664c186fd131d)) (q (w 0x23025cdc3850db5 0x3ba5cec32d0666 0x1aac3764b9f8542 0x99c3d04ba18c2e) (w 0x2e960ae83049747 0x2e9e06e80d70fc1 0x1d763ae87d70c21 0x1f5e1ba8ba5076d))))))))) (q (q (q (q (q (q (q (q (w 0x1cca5d2c4fb1665 0x152c3ba429f853e 0x253c1f889788e67 0x2eae30586d89753) (w 0x19125d6c36f0de5 0x198c2b94baf87f6 0x3e42368a7a9763 0x4543a487a69767)) (q (w 0x1d2618183050b92 0x1b725dac54f0ee9 0x1bba5dbc69306fa 0x288c35f46258c4a) (w 0xa8c22c8a4a9447 0xadc15c823488b3 0x2ee611681c49497 0x12425ddc6550db5))) (q (q (w 0x124629d85410a1e 0xb8a5dec45b0811 0x229a5dfc2ad06fa 0x18fa5e0c33b06fa) (w 0x704118463f854e 0x2f060668bc08383 0x2f0e164811b0639 0xb5a2c1c2c70b05)) (q (w 0x9dc0e042d783a6 0xcf419688be8383 0xdec0c283b684ef 0x2f1e3968804978b) (w 0x17525e4c5bf1509 0x13ec4254bcb8e7e 0x152c2cf4bcd81c6 0x2f4621c857c979f)))) (q (q (q (w 0x1b2c529866f0ae5 0x23fc4504bd38bea 0x2f5601a83e691ff 0x193c32282750905) (w 0x2f5e2a8867a84eb 0x1a6e34d869d1449 0xfaa34ecbd50ae5 0x19bc2ba4bd58872)) (q (w 0x180421c8bd98da2 0xd041da4bdb87ce 0x2f7e1e9856497bb 0x2f86569837d13c5) (w 0xb4a5f1c5dd0f45 0x31441c47db8fb6 0x2f9e16d82d317cb 0x28925f4c6510ac9))) (q (q (w 0xef45e283790322 0x132c3d14beb876a 0x2fb635d86b9085e 0x132c5f7c6970d75) (w 0x182c4cc8a6297e3 0x26662cf859903e2 0x2fce36d8a1305cd 0xa2a372c3f10dc9)) (q (w 0x1a5434b8a250bca 0x1c843b086bb0d7e 0x1a542ef86b897eb 0x134c3d3828b17ef) (w 0x1c843b08bf50996 0x1d861bc837b0e32 0x27da5fac2ad05a5 0x170c3264bf98b86))))) (q (q (q (q (w 0x1bb40bd86ee97f7 0x1bb25fec61b0d06 0x1ae25ffc50b0dfa 0x16c45684be997d2) (w 0x300633e86cc95a3 0x2b865ae8bfd15c1 0xf9a5e9c67d17a5 0x97c601c02f087a)) (q (w 0x174e2fc81e30ba6 0x240a602c197010d 0xa7457f4c0795ee 0x18542a8859a9813) (w 0x18542a8870c9817 0x6960d28c04981b 0x301627785fb0da1 0x15ca399c5b10e65))) (q (q (w 0x16c42a58c0f8cfa 0x304e0e5870e9823 0x15a616986570ad1 0x20e411a80bd05a9) (w 0x2a0a60ac1cb03a6 0x1a0c3fa4a838e06 0x9942c547f58df2 0x1a142444c1784ce)) (q (w 0x1d5c38a4c198a16 0x189c1c986ee9837 0x2cbc3cb83da8c4f 0x133c26e8be28f2f) (w 0xac4561870f0d72 0xb4c05e80c90caa 0x2fba597c34905b6 0x1a0c3134be3899e)))) (q (q (q (w 0x1a542ee86b88c4f 0x109c1658b4697df 0x131a165c0130016 0xb2a237c46f015a) (w 0x30643e842cb802a 0x4c00a83cf079a 0x9f40e24c19884e 0x1acc4b34c1d84f2)) (q (w 0xfc42d04c1f8d52 0x2b3a2d0c6890b76 0x22343e14acf8cfe 0x22363498b248f87) (w 0x2c961a4833b1245 0x308606680c110d9 0x1bc2611c02907d5 0x1c42612c5070d5a))) (q (q (w 0xecc18181b904c6 0x173c24143b38322 0x30a630f86ee984f 0x10ec1f54c2b8726) (w 0x30be1a08a76985b 0xc72542c1e51509 0x30c635482bf06aa 0x1b6a619c43b0c9d)) (q (w 0x1222307c37f0c1e 0x28561f8870d142a 0x100a61ac1c90e1d 0x1452201c04f07c6) (w 0x145637786ed02f6 0x218261bc05b029d 0x30e643b885b067a 0xf561ea83d91389)))))) (q (q (q (q (q (w 0x55a1eccbef17d9 0x166a5f6c3570236 0x122261dc55303fa 0x1141f94c3d8cf2) (w 0x30fe2f786ca87e7 0x2f7a5e7c5b5179d 0x1a2c5e74bdf8bb6 0x19742ba4bcf8402)) (q (w 0x6fc1184c418cd2 0x145a0dfc38b0642 0x48a260c17b0982 0xc7404f84430276) (w 0x9c1258245049e 0x9e02e8007006a 0x25ac00a80130f55 0x92e4f686be80bb))) (q (q (w 0x1b2a127cb2114c5 0x89c19044438be6 0x310e13c83aa9643 0x1764b5800b00b9) (w 0x54c031811b0f55 0x17624b5c35702b2 0x199c33482790502 0x8960ed8224988b)) (q (w 0xfd21f7c04507dd 0x11422643f5808a 0x1d4e21e8752889b 0x1e2260fc6b1183d) (w 0x154449e4789915a 0x24f63828ae2915b 0x2e1a488c6ab1221 0x36c5a64ae38bfa)))) (q (q (q (w 0x2e1e2fa8c10969b 0x2b6a606c5b71819 0xd8414f4adb8bfa 0x30462fb84f8853f) (w 0x2ee2589c54b1625 0x19f45e44bb9858e 0x271e2a589c69793 0x30aa5ffc68517fd)) (q (w 0x17042014c2b8dfe 0x5c62d481708807 0xc7a112c5f10449 0x19f45ec431f8d06) (w 0x2f662ff8c088b53 0x190a593c337164d 0x1a0c3724643858e 0x1e5e1e187968dcb))) (q (q (w 0xfa2225c44b0921 0xf0c1ea43e997b6 0x12463448a1487ab 0x2ee21d8c3b10ec1) (w 0xa742e947618aaa 0x285633a8bb08ba7 0x1762443c11d110d 0x2ec611385ed0c2a)) (q (w 0x2ee62ff85ed12cd 0x310a5edc61f0c8d 0x64a604c32102f6 0x17a44b34b6f96de) (w 0x2f941ec4c438bee 0x269c4e782db05a6 0x134c35f4be5867a 0xcf45f34c478bc2))))) (q (q (q (q (w 0x263c1be88ee97cf 0x1f1623687c49893 0x2172625c5eb0d95 0x313647484a505f6) (w 0x1acc627c11d0639 0x314e10f825498a3 0x315642e84a511d1 0x15d262bc4a111d1)) (q (w 0x1ac44194c598bd2 0x2c463558b109067 0x316e36e826f0db1 0x1bca62ec06304bd) (w 0x1b3a62fc6ff0c2e 0xa941e04c618bd6 0x319608e815498c7 0x319e4db880514ed))) (q (q (w 0x191a634c9d713dd 0xc62635c64d086e 0x2e442ba4c6d8716 0x31be33a86630af6) (w 0x474359883f154d 0x32441c4aa786ae 0x273c56182d498e3 0xe141704c73934e)) (q (w 0x1b2c21f86cc98eb 0x3040c38a7898ef 0x181c2f9801498f3 0xa0412985d898f7) (w 0x5cc3fd83ab183a 0x2ad42aa88330d62 0x19c02f801514be 0x245538357058e)))) (q (q (q (w 0x3a2129c223001e 0x1ddc59b4555855a 0x31fe08c8c7d801e 0x2bbe34782ad15dd) (w 0xd5c03382530c85 0x94e0078009154e 0x972321c33d11b9 0xd5c111825303ae)) (q (w 0x320463d8bb89903 0x31ee0078009154e 0x28745df8b3f0db9 0x195c1704b3f93ba) (w 0x320e21f81549903 0x2462642c8110db5 0x20145794c878166 0x32263b889b713ae))) (q (q (w 0x94c00a8c7f1065 0x3c0048aa70446 0x31fc18c483386ae 0x2a9e1ab822304a6) (w 0x320a63fca4313a5 0x75c63e825d0232 0x94c5538b371402 0x20cc1ab800f0446)) (q (w 0x1ddc2ff825a83af 0x2f744ea8a7684a7 0x2754569425d8682 0xefc4ad48338386) (w 0x169c38f89ee877f 0x2a9e63487708e3f 0x159a38fc1cf0e3d 0x272c56e49d993b2))))))) (q (q (q (q (q (q (w 0x31a634285d6966f 0x31f6156837d05c1 0x320e4a484a312b5 0x296a645c2891449) (w 0xcf45694a5b80ae 0x31d615a8c74991b 0x1b6262ec1e118b9 0x178c4d74c8f8a06)) (q (w 0x320e2e18c829923 0x2c7a558cab10b45 0x2d5a649c68103d6 0x77c58f4b578676) (w 0x13b41ad86ce992b 0x128c52d8948992f 0xefe1df8c8312b6 0x5624a4c1e51791))) (q (q (w 0xb824adc06301b2 0x31c416d4a5b856a 0x6fe0df831c98e3 0x1afa54fc681153d) (w 0x18c0ab4c8389ba 0x1c4264dc0dd1933 0xdc41da4711836e 0xeda64fc329193b)) (q (w 0xef2650c377064e 0x17e445c4afd95fa 0x116c2004ca395c6 0x11ac4434ca58b6e) (w 0x2ec2654c4e5194f 0x2ba25d8c5510d62 0x2d1a574c5bb07e2 0x2cf4009800b084e)))) (q (q (q (w 0x2c8c4ca4427877e 0x226419e88829647 0xd1c4514b25964a 0x56259eca911246) (w 0x19c12a8b7f0062 0x22ec1a38994968f 0x190e32188f29957 0x32b64c8833d1241)) (q (w 0x21a4cfc3bf133d 0xefc52f4087877e 0x1fee1df87fa94bf 0x2832546c3bf1519) (w 0xefc5514a0d877e 0x294e1df8a529547 0x1dda149c3bf0525 0xefc54a4777877e))) (q (q (w 0x2ad61df8ab4952b 0x2802538c3bf14e1 0xefc00a4a01877e 0xa3e1df828e802b) (w 0x201a565c3bf1595 0xefc4624807877e 0x4e1df8012918b 0x18fa005c3bf0015)) (q (w 0xefc5e9463f877e 0x6961df81a497a7 0xb2a570c3bf15c1 0xefc60c42cb877e) (w 0x31ee1df8c7a9833 0x75a129c3bf04a5 0xb2400b41d7877e 0x1a8c1b58a46877f))))) (q (q (q (q (w 0x291e4ba88af111e 0x22a2657c61b0b35 0x200a658c955149e 0x1b342f98cb389ce) (w 0x25bc276888e996b 0x104022848e996f 0x32ee37c85d49973 0x18a25c4c5eb1711)) (q (w 0x16dc5954cbd802a 0x25b41f88ad09657 0x186c2db8644997f 0x191402287269983) (w 0x25ca661c4010c9e 0x32241694cbf997e 0x331622d8cc09913 0x5a663c60114f9))) (q (q (w 0x3326009800b002a 0x2c00980150fa1 0x19f42748cc69997 0x33362888886998f) (w 0x15ea667c6f90d99 0xcc44414cd18bde 0xc9c480433191ee 0xc9c5194cd39232)) (q (w 0x246419e89749467 0x335e193890a99ab 0xcc419d83271101 0x335e66b89228663) (w 0x335c5ce833d11ed 0xe6c5574b9d859a 0x1f8e3f18bfe99af 0x11362d1844d0b35)))) (q (q (q (w 0x2e5a2d1c5b90fc5 0x186c2d147e3894a 0x1a8c37d86ec8b47 0x336628886f0972f) (w 0x2daa549ca9310c1 0x171c5d14cdb939e 0x337e142864899bb 0x14b6323852d0c91)) (q (w 0xeca670c053010d 0x80c2cf4185830a 0xfcc1fd8cc08407 0xece56885f5170e) (w 0x276322809d0c8d 0xa8e151819f09a1 0x30621fdc0030fb9 0xd6436544d18016))) (q (q (w 0x1ff63fe88869833 0x1ef2488c2271221 0x1ef60058013002a 0x21a671c0a501a1) (w 0x304c38a4ce5833e 0x20d4493894712a2 0x33a600987ea99cf 0x2a2633e81e31511)) (q (w 0xeda5c7c0d9171d 0x14443764ceb86de 0x16e44d24ced8d5a 0x33be21c84f0934b) (w 0x1bda678c6af1785 0x1ae2679c6ad0a22 0x144c04347c98f92 0x1dbe355876e99eb)))))) (q (q (q (q (q (w 0xeca66cc6ad19b1 0x67c08843b38df2 0x2a023c0d9008e 0x546744cf789de) (w 0x2940c24ce98016 0x33d667a86f0830b 0x80a67cc11b016d 0xcec16d42038aa6)) (q (w 0x33f61f2803699f7 0x33fe06980d90fc1 0x340606980d90fe5 0x1b62521ca4315b9) (w 0x271a62dcc5b0f42 0x2e1c2fa83e7006a 0x9dc5ce88d69a07 0x13bc032815884ef))) (q (q (w 0x28ce51987e49a0b 0x2a5c45f83291139 0x235c1a0889c952f 0x18c3f04a919522) (w 0x31c663882d29a0f 0x34260c081890e29 0x1c62685c0d90fc9 0x139c0a94d0d8312)) (q (w 0x344619d887a9a1f 0x2c02689c33f10f9 0x17ec4654b018bea 0x46c50d80869a2b) (w 0xfc6704a1b801a 0x345e14483bc99c3 0x33da68cc4a112d9 0x17d43684cf789ce)))) (q (q (q (w 0x53a68ec67d1a37 0x1aa460c4d1f832a 0x34863bb825e9833 0x17ac691c4e71991) (w 0x18343948c849a4b 0x8ec2b345478a8e 0x32160ca8ce48c1b 0xc1465081850769)) (q (w 0x1fb43fc878113a2 0xc9c15783770d3e 0x34c00b4185803a 0x8d43aa81f699cb) (w 0x339606c8ce49a4f 0xed4048828716dd 0x290c6504d29876e 0x34ae60f8a8c9487))) (q (q (w 0x1e5a696c521076d 0x46468f442d885a 0x1306260831c9a3f 0x272c58e818515b9) (w 0x12844b941858ff2 0x34c622f84069a5f 0x2762699c54d0bb1 0xf9a4ecc6550ca2)) (q (w 0x170c6984d358016 0x34de25089189a63 0x113269cca191479 0x7b45c7444d8c16) (w 0x73c16d4b8f87c6 0x34f625089889a77 0x34fe15882b301a1 0x28e267cc46d19f1))))) (q (q (q (q (w 0xddc46d4d4187ae 0x12fc6774d4386fa 0x18c0ac814f006e 0x35163018c1899df) (w 0x351e009800b0c51 0xeaa687c11d1a1d 0x3c467c4d4982da 0xec1734cf98592)) (q (w 0x278c5b54d4b8072 0x353e06689d29a9b 0x33e26a6c3431a99 0x19b461e4cf981a6) (w 0x2e3e0268b8e987b 0x130264cc0d91931 0x2da453d81250cf2 0x13ec3058ab08983))) (q (q (w 0x7c432a8ac70db6 0x2ac634482e705c6 0x2ac2563c26d05c1 0x27741f88b6901c6) (w 0xa241dd4ab1943a 0x31fc1db41918322 0x354e19d80cd1aa3 0x9941338bbb05c1)) (q (w 0x7b44fd800a9777 0x2cd427384ef00c6 0x4a59ac6a906b6 0x3556164811b1642) (w 0x4a6abc5eb15b5 0x53c0a9806709ce 0xc84113821f1a92 0x34c164811b1786)))) (q (q (q (w 0x200a6acc6a906b6 0x1b2c2738d5b8bd6 0x27926aec6cd18ee 0x284c36e49e58592) (w 0x122a6afc69f18ea 0x5cc0914d6181e6 0x35961b58ade9ac7 0x1eb463e81f50d35)) (q (w 0x3aa6b3c2ad13ba 0x15f2233c46508ce 0xcb44504d6987c6 0x13546a64d6b9172) (w 0x2f345994d6d8316 0x2f364ee8a1d05c6 0x35be0c58343076d 0xc8259fc37d167d))) (q (q (w 0x1b6a6b1c31b1ac6 0x1cec0754d718ca2 0xa361468c529ae7 0x31026bac2f518ad) (w 0xd6c6874d7783c6 0x7c41428b589a1f 0x272c63e83b517ea 0x1fb43fc89dd13a2)) (q (w 0x78410a4b5986fa 0x111c36f4d798096 0x33e43f244478892 0x7940f381d9117e) (w 0x35f606782d69af7 0x282e1568a0b167d 0x1b7405484b70e85 0x28745df83050712)))))))) (q (q (q (q (q (q (q (w 0xab41be89dd0f02 0x4421c4c3270d3e 0x152c542474380ae 0x21c1428c52950b) (w 0x4440bf81950776 0x12c0f08063008e 0x31ec3f08cff000a 0x286451e8970808f)) (q (w 0x11c3f0878f166a 0x2d62023c6b518f6 0x1f820cac3390b86 0x2f2459c8b3583b2) (w 0x301427388030a9a 0x25c433e8d1d0bea 0x6543478a3d0b4a 0x13044b98047115e))) (q (q (w 0x233402b891906fa 0x3262023ccf90d52 0xf84401811d09ce 0x784031803713f6) (w 0x1ad463d87e119fe 0xf74218419580ae 0x1b7438c869b0f36 0x14842918525050e)) (q (w 0x7340e78241047e 0x2fd45e283b7076a 0x65445783390322 0x1dec4d3878b1026) (w 0x209c3bc877d13ba 0x20f467c804701c6 0x35d41be8959125a 0x129c4a585d71232)))) (q (q (q (w 0x357a023c4a1119a 0x71c290828513f2 0x2b746508c9d0b4a 0x6143b5878b0d1e) (w 0x240466981918712 0x20f4080888f008e 0x35d41be8959125a 0x252c02b849b1232)) (q (w 0x11e25088cd094e 0x264075815b0365 0x44411a82150e72 0x740db80b90b4a) (w 0x1a3c07180a3038e 0x28645df8bf513a6 0x1e3c0f889dd134e 0x2d5c127878b0f1a))) (q (q (w 0x404093818b0676 0x644480409986fa 0x223c023832506b6 0x20f408088cd0132) (w 0x35d41be8959125a 0x252c02b849b1232 0x11e17c84a1094e 0x26667c81d70fc9)) (q (w 0x2cca0c8c2ad0cd5 0x202c50e89d11a5a 0x284459941958ffe 0x1aec28e8523047f) (w 0x656349837d032a 0xcf4120c2f91199 0x23a448c8975032a 0x11e17a80470942))))) (q (q (q (q (w 0x6566068a3d11e1 0x1cac38a8c1518e1 0xf762dc8a848713 0x244a218c5a715dd) (w 0x319c4ff44c1894e 0x15342f78b388a4b 0x1ce62a68cd08d37 0x1e043c787d71a51)) (q (w 0xf9a3cdc76b136e 0x2dcc4b749f99672 0x2e3c00b4a11808e 0x224c4598d5903ae) (w 0x2a1648e833b0672 0x1a6c2ba81d9002d 0x13bc66485ef0a9a 0xd6c67c8d1d09ce))) (q (q (w 0x3aa34dc67d0d52 0x79c39d80e10142 0xa1413282151a12 0x1e3c63e83b503e2) (w 0x1dac4db811113ba 0xb54071817f0302 0x224c0668bc11aa6 0x2a1424b85d70d36)) (q (w 0x21144af81010b82 0xb344b7891d06fa 0x1a6e02b88ed055a 0x332408e84e702ad) (w 0x18c4fd803707c2 0x75c672801703c2 0x2a161ad80571ab2 0x209c1db815f1a51)))) (q (q (q (w 0x1dac4db89dd0f1e 0x2cfe19c81cf17ea 0x4040938a851166 0x23b41be884512be) (w 0x2a16023891d05ea 0x169c547ca8f1309 0x31f434781f10b4a 0x1dac4d389dd0fde)) (q (w 0xcec16a80e30bae 0x2a1444980cd1782 0x25bc48e869b1306 0x284417a88ed055a) (w 0x17d42be469b808e 0xb2a542c5c107c6 0x31042a684e709de 0x17d458085a91606))) (q (q (w 0x2da165c5c10cfa 0xf4407887c5024a 0x310433a86770a9e 0x2e454285f51602) (w 0x1e6c5fa82d5038e 0x211c422895f0202 0x49c34f82ad06fa 0x16a619385c10cfa)) (q (w 0x22cc1b581e30595 0xb3447685d70b52 0x542165c91d120a 0x1e2c09283b702fe) (w 0x3324505848909ce 0xbc01985430cea 0x3034526899907c2 0x26145d4868914ba)))))) (q (q (q (q (q (w 0xdf416589830b4e 0x125c347869f07f2 0x15c2e18b590bae 0x1a6c48283271422) (w 0x25bc48e82f511da 0x16145474125808e 0x287463e86db03e2 0xb54071876b13ba)) (q (w 0x49444980cd1782 0x170c5ac868f0bae 0x1a6c482869f064e 0xdf41568a1100ae) (w 0x25bc48e82f511da 0xbe44684125808e 0x49602381250597 0x57c0b08a13177d))) (q (q (w 0x16a61be83b71a52 0x277450e8a3118f9 0x11e45b5469b86fa 0x1dac3ff89d31333) (w 0x261434d868e9417 0x9b427d8ab11252 0x287463e8b330db6 0x257c19e8a0b13ba)) (q (w 0x125c349837d108a 0x25bc2eb82cb16e6 0x161c36d4a11930e 0x277450e87ad18fa) (w 0x31f22c3c2ad06fa 0x2a6c0db865b0efe 0x2fc26684d703aa 0x16a46468b6b003a)))) (q (q (q (w 0x1e2c3ff8bf513a6 0xdf42a385870ed6 0x1a4c156866b067a 0x1b6c0f8844c8a8f) (w 0xdf44ee8a1d18fa 0xbd450888ec889b 0x11e0238125123a 0x183c34784811251)) (q (w 0x1a6c2c388271666 0x1a4c1be89dd143a 0x9943884125867a 0xed41db8a630122) (w 0x25dc0238d3c8903 0x12844bb4047808e 0x209c05184808b0f 0x322c5f54481803a))) (q (q (w 0x92a32dcbc517ee 0x21b2125c9ff0bc6 0x11c388c4a916ca 0x284e5b2896e9423) (w 0x2d92508c0471422 0x12a44b74a31808e 0x13bc30386d0950b 0x2a6e2a68574951f)) (q (w 0x95a5c7c4e718c9 0x108a5d4c5f3044e 0x33246aa89fb00c6 0x27ee35481d7108e) (w 0x2fae354835b1ab9 0x31cc16a84cd16ed 0x136c6a64b77934e 0x273c5fb8b76980b))))) (q (q (q (q (w 0x30565fb8c8a96ef 0x1b42550c6a91541 0x182c32446018c02 0x319e2fd86ce98cb) (w 0x120a63dc4e7194d 0x16fc3244c8b84f6 0x15ac49c4c998bea 0x23fa653c3c90786)) (q (w 0x97a47fc6cd0d52 0xfc44754cd1887e 0x180627786009a3b 0x110455f827b13cd) (w 0x75c5a649e796fe 0x21d45748866957f 0x2aa2574c5a70b5a 0x2aa61628ac101f6))) (q (q (w 0x1232543c60b150d 0x193a07cc46d01f2 0x35c1e84ac18bf2 0x75c649877501ba) (w 0x2a7c33b877496ff 0x9941338bf2953f 0x1b541d78a3097e7 0x2af60ee8abc9463)) (q (w 0x273c564823b0d71 0x2ef2696c6930f06 0x25fa69ec0570b86 0x133435d4d4d892e) (w 0x17d45518bc89ab3 0x26d61a189b49abb 0xee26bac5c31475 0x19a42ec43b98512)))) (q (q (q (w 0xcfc0c483b89aff 0x1be03781928773 0x15ca685c0d31a15 0x1c0c2df85f51546) (w 0x1c0c6ae4d818cfa 0x2ae63448ab89abb 0x35726c1c61d010d 0x57c2404d8583ca)) (q (w 0x355435880129b0f 0x362627284eb1aab 0x11d64e984750d75 0x259a6c5c0211071) (w 0x11f2627cc1f189e 0x71c32c857907a6 0x272c38e82db05aa 0x363635d880b100a))) (q (q (w 0x54a6c7c6b31785 0x1f926c4c11b1b12 0x5640a980630236 0x267c0aa4d9183ae) (w 0x15926c9c319043e 0x7e21e4c3c30792 0x365e1818d958376 0x2dba5c9c1831725)) (q (w 0x138c4654d9982c6 0x36762768aa09b37 0x23fc63b85f31b35 0x227417f86a91832) (w 0x1f0c19f87889b37 0x1b3463b85ef09c6 0x138c3e145ef8d96 0x13b41b586ce9b3f))))))) (q (q (q (q (q (q (w 0x368e274886a9b43 0xd9c2fe8ac50d9e 0x369e2718ce89b4b 0x1b2c3668c770bd6) (w 0x22a26d4c6a906aa 0x344c6cd4dab86ce 0x239a689c3251b3a 0x1b2c63b84bf0ba2)) (q (w 0xafc618831b0d9a 0x17461b78d430d52 0x30c627486070d9d 0x366e35286a70f85) (w 0x32f6009800b1979 0x22a435286a71862 0x17ba658c6b51962 0x17be19286a91b3a))) (q (q (w 0x1d563ca875503f1 0x2a226d6c5fd1831 0x140a301c6031546 0x178435b4daf895a) (w 0xbb442d4db189ae 0xebc17c82769b67 0xed413389289b6b 0x2744518851b092e)) (q (w 0x1fb450e86db0ff2 0x361c5fa49298d26 0x272c5df83b713a6 0x1fb43fc89dd13a2) (w 0x31c46c582d49b0f 0x10407d80869b17 0x369e2748da681f7 0x2fc6dbc2b305a9)))) (q (q (q (w 0x180633e8600817f 0x2f0c2c1895b0fd1 0x256e2a58a888b07 0x2ee2621c5f51885) (w 0x155c6514bb98bfa 0x80e34582029947 0x33b2345c6830edd 0x1a14679476f8d0a)) (q (w 0x331e37d8cc699db 0x9da39cc67d0e71 0x1a0455e4277875e 0x1c4628d8710957b) (w 0x342a07cc68d01f1 0x19f46a24cf381b6 0x326e1b28c9a9a17 0x333a662c6fd1989))) (q (q (w 0xd5c6aa4d458d46 0x2c0633e8b009aab 0xf72698c0551a61 0xd645d443dd8cfa) (w 0x2e3e1ad8b8e9753 0x287a547c36b151d 0x10746374a1f8356 0x168e34285a298df)) (q (w 0x3622681c67d1a05 0x75c4b54d8986ae 0x31e619d8c7892d7 0x92a50dc3571435) (w 0xe146af424b868e 0x2aa63468aa89abf 0x36926c8c3571b21 0x1c0c6d44da58e06))))) (q (q (q (q (w 0x32c63818cb09b53 0x362a2f7cd0b0bdd 0xd5c2c14d8b8786 0x9e03e80268b07) (w 0x305232dc3410cb5 0x10dc3674c158682 0x16ec52e4db9886a 0x297633f8da48b77)) (q (w 0x17ba6d2c67f1b51 0x107401345ef8cfa 0x2dde1a38b76804f 0x120260ac2871829) (w 0x2446cc42d185a2 0x21ea240c3b7076a 0x256a6ccc35b06b2 0xbe445e45b58b6a))) (q (q (w 0x33419d89d292b7 0x1a7c6cb8c749b53 0x19541714d97856a 0x21f26ddc15f02c2) (w 0x36ec5b743318662 0x241c60388fa9b7b 0xcc16e49079212 0x6c0994c078e72)) (q (w 0x292c08b80cb08fa 0x140c23289bd0572 0x1f7430884170b96 0x1e439587bb0e8e) (w 0x1b740e182670e5e 0x27443a5871d0db6 0x1ffc4058805143a 0x136c4da81810312)))) (q (q (q (w 0x28c428d8343180a 0x1d6c3ef401b8d26 0x9b42e68d970c22 0x287463a8ac90db6) (w 0x32e15a89dd0f02 0x119c0fc81bd0e59 0x1cbc03c873d0eb2 0xf401d858c80f3)) (q (w 0x16ac2d38950807b 0x217c64988588267 0x21aa0dec32d0682 0x314467444658bf6) (w 0x119e162835716ea 0x290c3b5817f1715 0x172e34f837d17ea 0x2a396c5fd1b41))) (q (q (w 0x1e239ec4e509d6 0x298c5df8dbb04ca 0x201404889dd143a 0x32344198be10ffe) (w 0xab41be8693067a 0x1b6c136848080f3 0x28743c78a630dba 0x19ac3b589b713ba)) (q (w 0xcf41be82ad17ea 0x1ffc23a47478d26 0x1a4c2318bcd0ed6 0xf8c5de4463855a) (w 0x36f223ac5bd009a 0xedc531809104ca 0x1e343bc88110386 0xd41e5475b867a)))))) (q (q (q (q (q (w 0x1f7e38185d48fbb 0x3162419c8e113a5 0x170c54149bd8a9a 0x2e2e0eb8ba69497) (w 0x2e3622b85ff1719 0x2fbc5f182b303a9 0x269c4e782d5191a 0x72c0e981cf067a)) (q (w 0x30419d8d50977f 0x2e9c6494bcd830e 0x3045764c5983ae 0x177c3d34aed830e) (w 0x10bc3d24d518bca 0x365e5698b6b17ee 0x2dac21784af19b9 0x17dc2be4cdd95a6))) (q (q (w 0x124c07e84c69b43 0x17461aa85d08927 0x274a56fc36715bd 0x34c45404dbf8172) (w 0x35543e74a8188b6 0xb8a6e0c8b703ae 0xd543684dc39586 0x195c2b546d18d52)) (q (w 0x7d40f980e69b8b 0x26ba073c2e105c6 0x252c34985e30b5a 0x128c47441f592ea) (w 0x128c4aa4dc791c6 0x372e17a88e29b93 0x68c0eb8cf31b21 0x316a679c89d10fa)))) (q (q (q (w 0x2c5e58a8795162e 0x25b262dc2f516a1 0xbd44364d91893a 0xdf46e38c5b1b9b) (w 0x235c1a18cf298b7 0x33ce548823704ee 0x371e4a884a312e1 0x1faa6e7c2ed10b9)) (q (w 0x2e345a68bed07c2 0x215c23381d700ce 0x373e1be8dce9ba3 0xb6c32b847b0ad5) (w 0x20144e587c713fe 0x178c53b81cf1016 0x11f42b1868e9ba7 0x272c38e8a1905b6))) (q (q (w 0x19ac40588050cb2 0x30844da84db1bab 0x46c6c94dd78d26 0xf843f5800d1b27) (w 0x75c1ab8067171a 0x21646eb885708ce 0xdbc6e7885b1ba6 0xdf442e837710be)) (q (w 0x21626ebc86d10ee 0x30e41a083431ba2 0x217c42e88771bae 0xdf41bb836f075e) (w 0x125c68e8d749ba3 0x34762d388f100ae 0x375e34985e3135e 0x376662d82f91ba1))))) (q (q (q (q (w 0x26d426d80cd1ba9 0x34c3f44dd58d26 0x19c5c6815907c2 0x160c35886b311ce) (w 0x21fc0d181d706ae 0x23cc6eb889f1baa 0xdbc17a88bd1a86 0xbd4474458386fa)) (q (w 0x37441be85831baf 0x1db22c1cdd918b6 0x68c0eb8c4f1a02 0x190c5928b6d058a) (w 0x9dc6798a91067a 0x37446ec8583064a 0x316c1be836f075e 0x21cc17a88ee8b07))) (q (q (w 0x21b22c1c37d0b06 0x1b541d780471462 0x215c27584668edb 0x30e46e98dd510b2) (w 0x217443b8dcf10b6 0xebc436887310be 0x160c1be837706de 0x313e17a8b6d8eda)) (q (w 0x23ac471819511cd 0x128c27284eb1432 0x1aec43f8805092e 0xbe445e833d1baa) (w 0x313c62488f30d26 0x160c264837d0daa 0x2db46eb8b6d0eda 0x13b4630419586fa)))) (q (q (q (w 0x325c62885fb19d2 0x21622c1c70306b6 0xb6c0e785c31506 0x128c433845b1396) (w 0x369c5404b6d8676 0x21d4540c3f1181a 0x1fe434785a71706 0x3084251886716da)) (q (w 0x1c0c42d858310ae 0x21cc42f8da5058a 0xddc1b7876d075e 0x318468a4583832a) (w 0x13b41ad8c9718a2 0x2a62627c87d0e06 0xbd42c14a998e06 0xdf433f85d08b07))) (q (q (w 0x2a0c44f45d19a86 0x272c16d81cf0b86 0x35d262dc45b0676 0x23ac02b8d1587e2) (w 0x1fe468e868e9b9f 0x33425188e318b6 0x199462888e698b7 0x325c6ce8c610bf6)) (q (w 0x316c43f84ed06b6 0x350c38185d1117a 0x1b542c1885d1892 0x6541be836f0eda) (w 0xdf46e688e8832b 0x143f54195832a 0x13c1e54583801a 0x101c6528203007e)))))))))) (q (q (q (q (w 0x219c5d983f108b6 0x169c2d68b8310ea 0xcf4494868f0b4a 0x21a443988771b66) (w 0xbd40ca876d1032 0xa2c3b28192809f 0x99c04881610407 0x174636d83b5076e)) (q (w 0x29fa3b2c2670901 0x167c6748ca50cde 0x80460683f1090e 0x21d457a886715d2) (w 0x16942d385ad1706 0x2db2473c7030d1e 0x582574c76d1842 0x34a41db82d30caa))) (q (q (w 0x216419c81cf16db 0x2ba442b84ed1aca 0x1fe450e89d11396 0xbb442d88e70fda) (w 0x206443488730e06 0x13c0ca876d0a36 0x19fc6d58cb0809f 0x182c6ab864a91cf)) (q (w 0x14fc27184fb0dbe 0xedc142817f146a 0x312622d8703076a 0x2fe2658c5eb1b3d) (w 0x2fe651a845b09c6 0x22a267dc0cd19f5 0x347638188890e5a 0x312436d826719cd)))) (q (q (q (w 0x73c32a81890302 0xedc05f84a303a6 0xcec67d82d5076a 0x325c6cf4c49819a) (w 0x36646188ba90d9e 0x13e17a804e9753 0x339e54c84a312a1 0x1a3c2d380cb0035)) (q (w 0xd0c4da89290ffe 0x14346c1401b8d26 0x5fc14285390c92 0x2f626a1c3b7076a) (w 0xc941a0885903be 0x28745d28ab09b07 0x10ec6c18d430f16 0x35d4674803f09d6))) (q (q (w 0x116c6988487194a 0x219c3448c0d07e2 0x169c2d68b8310ea 0x221a5d2c68f0b4a) (w 0x17b435b8ce90992 0x116c2e186490bb6 0x2c7c33184a310ce 0x75c14e81df169a)) (q (w 0x217c42c84fb0c16 0xd046c18b330db6 0x24a450e89cf065a 0x216c5d287ed0fde) (w 0x21a400d88570d26 0x5a6c81910c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(13,172884213632004722101894395497123261161478),(17,129659803073003585993244677),(19,340316931007193313763440874919893052563589),(30,1612345848116297735),(33,126456052408487),(35,139653010686105),(36,7674638256168252833925),(39,8412539526168057487384),(44,900803498022609028),(46,1144042962843959422),(55,87046200998802779254521880),(60,172884213774023681404854697573622250405894),(67,95668115996806),(75,77379812776014148785176721),(76,532370740816387577713446125620),(78,1153052362330144913),(87,25234210844),(89,995364242830393397),(95,1387155418501259283),(101,1022576860345961826778983391287),(104,1703885825068828578298268649308164),(106,9445872507302671352016),(111,810733155279609988),(115,51509674117993261889263145027350167556),(116,11437373172956055093273),(117,10256777031044749778962),(118,1744450650320982405170890815881220),(119,435807185773713844138603446325),(124,122060220588179),(125,968374536876777616),(126,100065961246871),(127,963870386419851410),(135,8560081975006121369749),(146,68623971457932088904129204874903986182),(153,125357748199527),(158,121506639339669),(176,1720444884831445023),(184,13134568225872584286281),(194,7646782886665987351421507783270406),(200,4612235504314862706717),(202,1026890538391429144),(210,869290396399935622),(222,567031247494518527750348185624),(223,5071181815188910778404036479852698),(224,128654404575399),(225,11806488200064943972400),(234,1393944955634238029669111417706056277599240196),(235,102815948365981),(250,76169705905363805478027309),(251,1324087980348203042),(252,1324114368627269666),(257,1947232653978680715647880444182544),(259,1035927981531652258),(274,8671001142324062691491),(282,14499438098204019703812),(287,38388006882157006946795552),(288,10268344372),(293,4612140932570844381229),(295,19647332235249081842450464),(296,9445881507354093740233),(297,61964385010237664622903430),(302,38388006913682204338290733),(314,77380624464303882124443856),(315,1135009372758876221),(321,1044961020786090148),(326,6936818041063988297868),(327,58337570675921678262050950),(329,106114751643782),(335,8707732492637753811089),(337,905318643394617489),(340,1153051260939215024),(357,123155570753588),(360,3568541194861193425228125765881074310231269382),(363,11363649242107861958661),(377,131403183644834),(396,855787295844155546),(399,9445881511203122495678),(408,7084387492801674715164),(452,419244659132234346855631746457575073382406),(456,77380661420835825108852808),(467,1144019871287689398),(468,105563317510208),(472,517249968874847473924858459855352206852102),(473,1148557008704413910),(476,11806208975237772714001),(479,8264983616569360810080),(482,179226167279687),(483,227057338966066),(484,1603340847951945795),(485,887298196832829572),(486,109412279795844),(487,950348591616016516),(488,1022406185653944452),(490,2150185509078721673959301611405318),(492,8032775075259351700320075597234236),(493,11953868503918762827780),(494,139103724937397),(499,112163609419908),(500,626471412913588989919833129092),(501,125358017388676),(503,15436677319),(505,14362935495),(506,15436792007),(507,89070240825423),(509,13540207406371123019780),(513,1031438677367636101),(524,269902968788186869195566759980),(525,923326993851793540),(528,986377388634980484),(529,1058434982672908420),(531,340323245631296215656538201988285179773090),(534,269896318663066720822047588356),(536,3800484175735572308004),(545,77380587633871627247648941),(547,210015244378174),(549,633902377437140868958155702406),(550,68626385327155390604015731837491404853),(551,1004400035360940166),(552,1144045712361414830),(556,1153052360249286801),(561,292676068970059062916695264249134012882997),(562,1139548710340067352),(563,505136966904773384462115471384),(564,15052948535398095282194),(567,9224371956933029175443),(569,109963377287222),(570,1031448023216103557),(576,435577382321772702863963788039392172638214),(577,1144045712696983726),(579,1108009218089869510),(581,122060220711062),(584,7748454942596971497850936837005434),(585,41543364890752995782598201984075350168),(608,109964048474176),(616,9408893443614365548630),(634,138553499295900),(636,9003074083391570288841),(641,12913153249393756520478),(650,633902378359595186578265948374),(651,1144037465621479582),(652,1144036915530088606),(658,38388006913679454955257901),(662,8781713156156256149680),(664,1148557008972873936),(665,8781713156156256133296),(675,11602063183101237708772022332786254805539244670982),(682,11437373172956055117849),(692,881506399096678750456002289700),(699,13423018069),(702,1062977070777794724),(705,89070643503128),(707,17046683745),(718,1071984270166769830),(720,1071983719337238694),(721,1148544913673740454),(724,29231449010011912434199472758891694962189831176198),(730,139103724937389),(733,1040449724913057945),(741,42539859952010132637454277491590340644),(744,520004628351193474856918355803376974004248),(745,1040457421427277997),(746,1153060609606852828),(747,1835222),(759,77380587539285586490171453),(768,9335178527111715979421),(769,9445872504003733758125),(774,881444743769184418680585674788),(775,14093884496543895527471),(776,1648378493627318318),(777,1648386740300103726),(785,9445881507353757991062),(786,77380661420849021597499567),(787,9445881521098727104687),(788,900808995714924616),(799,11879563398),(801,9298023804337721360437),(813,34714232175998011382568290275386300969195655241734),(821,4612235504314728464413),(837,1153061708111863998),(845,1022576860345975360118189383733),(846,604186074354943536046485864613),(871,1153060608667254972),(872,9335151509363249078453),(873,93394131665626430660116500),(882,77682892794679637919211670),(889,1153061708313116862),(890,7674638256168789745804),(901,247607956756579826726766428164),(902,8781695141208057897161),(903,14647012050793696116740),(904,1245281),(905,14794766178158820032578),(906,14610172612439680614406),(907,15089733908562725355524),(908,15089787958356128956422),(909,139105066270805),(910,3449173),(911,486445391383273517),(912,14351918195407746891782),(913,9445872513898734166197),(914,3547417),(915,1076457628526428294),(916,1878068121400131634),(917,14462598659850004201478),(918,1153060607928672413),(919,14794640053176776130566),(920,3481959),(921,127008962420909),(922,16443564207),(923,3186967),(924,1139539913710534820),(925,3252503),(926,1053966022695166085),(927,16980598910),(928,3186971),(929,905311496300576916),(931,172884213530592674083599104848294234488838),(932,234973840395912376422046390803157348393671558875545618),(933,3547421),(936,3318049),(937,108312365498509),(938,2150187984958800258229001829802018),(939,3252519),(941,4638727885507900188778423330226171651278700550),(942,1346637318593495086),(943,3547437),(944,1058448727910678691),(946,3568270333088475570793123506239965924172169222),(948,3350833),(950,123153825669144),(951,1153061708313092311),(954,1044961022799421613),(955,97318390186118),(957,3449143),(959,3547447),(960,3383611),(961,3416379),(963,3547451),(964,1053962173263740972),(969,468410099401359392),(970,14499618272979467206722),(971,207996898847158477818741964804),(972,3252549),(973,28226610847091563164929716848638708675310220673030),(974,3252551),(975,10293580449398241935364),(976,33551602663466231138893870),(977,14610298737421724516418),(978,2150173130585465956269840052797468),(979,15053020595190753755202),(980,3252585),(981,1144003375592931454),(982,1860053722890649650),(983,1153061707910348975),(986,141304223744096),(990,1053967671761666148),(992,3514721),(993,1053962173263609884),(994,1108007568553484435),(995,3449189),(996,309521886043808464729033637924),(998,3383655),(999,1035916984536039526),(1000,963859390498111574),(1003,792376530320781445275872280607),(1005,881506399244266231986502672420),(1006,887299847174111366),(1007,1139548160047980764),(1008,89070240825428),(1009,1638425),(1010,810737003167514676),(1011,864780198695960640),(1012,819744202422255670),(1013,729666712316706840),(1016,9445881512850846253229),(1017,1134996176338190460),(1018,140204712976574),(1021,75564763632451740893315206),(1022,36890519250726862565056394988616843398),(1024,77380661362296176107815099),(1025,128657491853396),(1027,869292046472691846),(1030,8449410519962276364451),(1031,93394020850040255082283034),(1039,8043699253277296517204),(1041,66801232054392092378579076),(1043,1396149973036736534),(1046,837765198806908986),(1049,762619426877895043598334205975),(1052,14647012061241271173124),(1053,7416383839136856023180),(1055,986391134744920196),(1061,8191322758109069492358),(1074,14362935448),(1077,1139548708125474840),(1091,8191345281055680061597),(1094,14020097521897922068509),(1107,2287666511357753344020),(1110,1148547113166889158),(1122,65893984296366659362726035),(1125,1053962173263806516),(1136,720660062145798165),(1139,9335065921176501551148),(1148,127558718357677),(1151,77380587606836832188710956),(1155,56221175390534871540105274),(1160,9408902456312050704557),(1163,1053962173263904832),(1172,7646782895128726397184139669766150),(1173,71333523232275341860118673),(1175,752189108969980052),(1177,93697912953314442981335090),(1179,37887541377321827859103476480848560132),(1181,56523776100114064710279313),(1182,139102986444973),(1184,837764093053476893),(1186,837764099160416317),(1188,139103590695093),(1197,100065826226228),(1201,1139541013557887076),(1203,1135035763589218428),(1205,628940037776913478527738871934),(1227,14362091604),(1228,14020097521897116762133),(1229,14362935393),(1230,11806208975238779346969),(1231,1013405584475791494),(1232,584365431650461100515561529484),(1233,23575861470594266571079686),(1234,1153052362330136749),(1235,3416373),(1236,3088693),(1237,1697925787183579228),(1238,3121256),(1239,563017030879215676),(1240,563009334029066299),(1241,1711436585125773371),(1242,14020088513048594620445),(1243,3449141),(1244,1445688469426184228),(1245,117661166641224),(1246,1099007517265797284),(1247,1108007019066613958),(1248,138554237493404),(1249,76171071419354801100914844),(1250,2150158270771006118228631549427716),(1251,1099008066954502308),(1252,13422567496),(1253,3547445),(1254,9445746397716004733073),(1255,3416445),(1256,3547457),(1257,1387141674270367764),(1258,3121473),(1259,3481957),(1260,37178453918299658996064292),(1261,1697892797807820832),(1262,3383607),(1263,2629943),(1264,1445689568937787430),(1265,1715907196317302816),(1266,75566940623001157109244051),(1267,5192881236963685159697925245632685),(1268,1387177408666705940),(1269,3514709),(1270,3121461),(1271,1603340847884836900),(1272,517282373208643998530327267998798855946285),(1273,9445795942809799827632),(1274,3375208),(1275,77379812740001846789742768),(1276,626468995062080380994670100677),(1277,42041379166252701736802048373454774368),(1278,11363649245956354228269),(1279,11363757354887399489581),(1280,105015240040582),(1281,2531432),(1282,1711498165360762940),(1283,1720497661725851710),(1284,1148545463832297647),(1285,124524045456298213913321525),(1286,1013405584475758726),(1287,109962706198572),(1288,17047486656),(1289,15033630816),(1290,1062977070777917636),(1291,1108016365720871078),(1292,3449209),(1293,463042169349179571497212215443),(1294,3383679),(1295,9445746397714729607313),(1296,38385793097221178323738662),(1297,37782916774043986845630496),(1298,2150158270771006118235229424582662),(1299,14093884496543291498551),(1300,1004422574141300882),(1301,1153052362061512897),(1302,134702322122836),(1303,1049449226176331828),(1304,123153825833025),(1305,56221692169610204904169533),(1306,1153045214430568608),(1307,95668115996756),(1308,1603338098971279396),(1309,1044958822098583688),(1310,25233776741),(1311,98966314680372),(1312,10268180532),(1313,4685765761137155276832),(1314,8449514106052710547592),(1315,77380661326206349078790172),(1316,11878793260),(1317,1139534414743150765),(1318,8560316181430479683716),(1319,9445872513900344737965),(1320,15301640289),(1321,9445872510601273057468),(1322,12080390196),(1323,3416421),(1324,12544200348022021185556),(1325,1396149973305188390),(1326,9335065910730604871704),(1327,869299743993495686),(1328,11363757328498919055396),(1329,1396149973036736550),(1330,11400556267445663858724),(1331,70125113858429536483459204),(1332,1387138925356941332),(1333,7674750854956036792460),(1334,8560081979953923776648),(1335,9408965512754617630815),(1336,1148522920622030982),(1337,141304223498324),(1338,1711436584052023349),(1339,14020097521898190503981),(1340,19647258416743740181053460),(1341,1040449725517078678),(1342,9445881522748867313884),(1343,9445872513900344877253),(1344,42540427886743339965743375261814161432),(1345,1139538264174756013),(1346,15033073689),(1347,1044949474571313261),(1348,1139538264443338925),(1349,9003074085041173471428),(1350,619026846056096037842839535750),(1351,9335178535358053064861),(1352,1135006073687121981),(1353,9298023787845046935576),(1354,1148524020670529670),(1355,837768498280669245),(1356,1139534414273028249),(1357,9003074086690508021924),(1358,11806208975238712238105),(1359,8560320677882140926100),(1360,9445872510600199233693),(1361,9445872506202757030113),(1362,8301741982433502462088),(1363,1391671665398423588),(1364,67103315935343160868462749),(1365,1860056473280561214),(1366,9371810715761507786807),(1367,9445881521098324631742),(1368,1022608296107129605057883390007),(1369,1013431976714641568),(1370,1148522920890466438),(1371,9297996750854388424749),(1372,8781695141207789461705),(1373,11363577188362316300313),(1374,1062977070777671843),(1375,6899897530218219479064),(1376,9445777926760881848493),(1377,1711436584052031539),(1378,9335178535359395365037),(1379,11437481259347111985199),(1380,94905362591999278646181930),(1381,74357571982443518782259332),(1382,13134581738870691110980),(1383,9445872513898734067869),(1384,140203236565190),(1385,1711437685778645052),(1386,11363577188362316185625),(1387,119688341966159519812812806),(1388,9445746397716005101728),(1389,1139541013557887020),(1390,1387144423317872676),(1391,1153060607593193645),(1392,633902378359527612239668691078),(1393,139104126533676),(1394,9408947490659057287351),(1395,10469777436),(1396,71949597097860454557689328433220526104),(1397,1153051262549885093),(1398,4685765761137155219481),(1399,468407350286786596),(1400,1711436585126092860),(1401,940942028867007175288410308644),(1402,16577388646),(1403,1040457422434017446),(1404,11806488200064876650521),(1405,73753035317191153861034117),(1406,19647258416744840498020384),(1407,71334187369106840803901597),(1408,1139536614974365860),(1409,1130533264211648676),(1410,139648245415990),(1411,139650124464213),(1412,9445795942808457617584),(1413,468407350152544276),(1414,11806208973589176360985),(1415,11363757329598632009764),(1416,1153061708850094270),(1417,9003074084491283243209),(1418,210015244730447),(1419,519972560624343503476501620839113801875486),(1420,1711436585125814331),(1421,1396146124611698710),(1422,1387144423317872660),(1423,9002853380617992962196),(1424,75566534542408513138040986),(1425,9372081002112122069045),(1426,1135012669683114037),(1427,1711436584387567645),(1428,1153060609405452493),(1429,1148544913740734662),(1430,11437260579116744581167),(1431,63144577091456966753701091441725644806),(1432,66497856833785376866992273),(1433,1720444885033271358),(1434,1031415034176110676),(1435,1950094376739184676),(1436,9335115478367811158149),(1437,141304223498319),(1438,1135012670756855861),(1439,137490028554197458259995164181161608151046),(1440,123158255108120),(1441,11806208974139200626713),(1442,10883876259756947587076),(1443,507612242114560930430376452229),(1444,9445881521099666997470),(1445,9445881507353758081184),(1446,306279388136940065720718992462744027299864),(1447,109964048375872),(1448,109961364021272),(1449,9076798001593969991833),(1450,1044956623343788230),(1451,11806353092076257058845),(1452,933476912336800756705901600821),(1453,1135028616763637789),(1454,9445881510651823202480),(1455,1013391289078743064),(1456,11806353092076257107997),(1457,117659287593004),(1458,15033630805),(1459,94905178138070439944429594),(1460,1040453574143320214),(1461,1711437685778513980),(1462,2341892667006661217327050808308505054047612962339421356038),(1463,1947304454500553425822304321011718),(1464,8670825501388973645981),(1465,15034024021),(1466,8670825501389309190301),(1467,567611758935757454295969254151111464501252),(1468,94568201232428),(1469,9445881513400602067119),(1470,11363577188362718978073),(1471,70126146988706898839314566),(1472,9445881518899032973502),(1473,14362542165),(1474,1139541008322428956),(1475,139103724937412),(1476,1139541012483932224),(1477,6899897530218219479124),(1478,8302025737800416338077),(1479,9335038892430503157900),(1480,1049464620950528132),(1481,119686534126683053747281926),(1482,9003074084491283210404),(1483,9408979023553500029150),(1484,1157550457016320096),(1485,14093884496544365240375),(1486,1135012671696379957),(1487,477897147109416773485173669941),(1488,1153061708850094302),(1489,33551602663466231138893873),(1491,815240603533221972),(1492,42540427899122739325466909447561773084),(1493,1720506457818873950),(1494,1153061708313116735),(1495,77380034168492421826535621),(1496,129208119943341),(1497,1040449724912951443),(1498,1044961019779457187),(1499,14093884498192558989367),(1500,130306759041148),(1501,115463853326514027334344751),(1502,1044958822098567304),(1503,4649878258107266912397511789840967672558419974),(1504,38386531012021222826549270),(1505,9224227824150619857043),(1506,11806353092076122857503),(1507,1715938534814793778),(1508,139103590695076),(1509,1153060608197492862),(1510,2398355982999265452057),(1511,127008962560183),(1512,8707908163813372436644),(1513,1153060608398893244),(1514,125359158239364),(1515,75566940623006105717063858),(1516,923341289315139741),(1517,9445881513402212679855),(1518,11806479192865823391789),(1519,13135149241901763043426),(1520,38388006945207401595723808),(1521,1711436583984922653),(1522,4649875535349871093515808937756015044008812550),(1523,8052879221495280078494403244793862),(1524,940942028867007175288410374204),(1525,9445872510597984395348),(1526,66497819940297229112336524),(1527,1711436585059000380),(1528,1711436584387829820),(1529,38387896057571878182969366),(1530,1387141674270367780),(1531,1711436585058664493),(1532,9445872500153563611296),(1533,1153052360450842800),(1534,1153061709118496927),(1535,1148555359906701527),(1536,9445872513899338367164),(1537,13423386765),(1538,38388006841624610300231709),(1539,5132053815495885240754276031299717),(1540,42208060020751284890425981485664583834),(1541,1108014716520554662),(1542,129208120172745),(1543,9335115478367811158212),(1544,1099004218328064201),(1545,982954919004746136508650536964),(1546,517249968732870609721648218416342255255558),(1547,13208337187768711389231),(1548,9445872510601272975533),(1549,10883930309550351187974),(1550,8338788606713825362083),(1551,138002401026172),(1552,83566440718357),(1553,125358017388681),(1554,9445881518899301408958),(1555,1144045712898310318),(1556,9445881521099733713071),(1557,1148555360443310255),(1558,130307430326404),(1559,14020097521898190544941),(1560,9445872500153832145069),(1561,9445777915215808602288),(1562,982944340424173133789904551940),(1563,56825417187140972093513861),(1564,9298023803244316696600),(1565,1108016365787996323),(1566,122060220711091),(1567,77380587633871627247984828),(1568,1112518865903722660),(1569,130307497607292),(1570,1112518866104737967),(1571,14020088501504527933500),(1572,34896920129776989578725007084763655779096289779741),(1573,9445872513900345123004),(1574,12953501750),(1575,626465668966360762097974280220),(1576,8080529691580627828893),(1577,56826413396900891879309452),(1578,12215058486),(1579,12214607926),(1580,8449451058406706356308),(1581,42041399359515205545532110637527113757),(1582,8707709976289488380037),(1583,1148547112495489214),(1584,1153060608600146108),(1585,1153027620231151776),(1586,1062977069368344687),(1587,1153060607593390268),(1588,17114783968),(1589,1153052362061488304),(1590,7121289991997915218074),(1591,8707894647516260761732),(1592,983017480915942727563134345222),(1593,15385147558008749203476),(1594,1396185707433091110),(1595,9445872513900344877244),(1596,2398315446753187569689),(1597,9335052420825262547101),(1598,11437553318590417379366),(1599,1445688469426184212),(1600,1396170314471628838),(1601,14020088505351476314141),(1602,783714856385847430),(1603,995401079154278453),(1604,309517654655852327595355291684),(1605,1144045712696983723),(1606,14020097521898660306997),(1607,7748747065010334141907482415120414),(1608,4612235514763310235693),(1609,1031427131153162388),(1610,1098981125563719828),(1611,9445872506202488266909),(1612,1139541562978074800),(1613,8117382639083049926789),(1614,11806208974139200823344),(1615,11806208973589176516653),(1616,11806488200064876847136),(1617,130307496837164),(1619,1603406818917769252),(1620,8302034752697527656605),(1621,9372080991117005791285),(1622,9298194946623871098933),(1623,9408947490659057287334),(1624,76473302860747659512348700),(1625,9335106465119564177492),(1626,42540427933790804667901243040780755028),(1627,1139532208202743836),(1628,135254360342663),(1629,1148557009979482332),(1630,1053962173263970376),(1631,9408870912414303567956),(1632,9445881513402145833161),(1633,633896635297698073307457527966),(1634,1148547662855545033),(1635,1148557008570163405),(1636,1053965472738410592),(1637,1053962173935091798),(1638,77077138554231572078747805),(1639,9408979025752925896892),(1640,66800715545551981398753420),(1641,864793388674162741),(1642,1135012664851275829),(1643,77380661420837475383206071),(1644,9445881518898898723006),(1645,1878070871991222332),(1646,7707630123940640747250698320052273),(1647,1071986469257216049),(1648,905319193217540233),(1649,1703885825068828591810717000187908),(1650,8264871014483444801632),(1651,76472970819319144945320021),(1652,1053962173263577112),(1653,1441256888481579040),(1654,1148548761561784510),(1655,41875225592493814834898921095703888005),(1656,9408695264887715373203),(1657,623989789994563105922367332404),(1658,5192928283521803664847668568522886),(1659,1139539363417530501),(1660,968376734759198867),(1661,11363577191111095255069),(1662,69218567076679453313663109),(1663,729669461565677652),(1664,9297888682611179692156),(1665,1139537714687344840),(1666,76472122102460217629507717),(1667,6383303118964600709204),(1668,119686534126683053747314694),(1669,1153060608197222573),(1670,1012658528587207463445446500358),(1671,9335038892430503157908),(1672,6346382558636177530924),(1673,5192923329947482904547234968739892),(1674,1040455223410761864),(1675,11806208974138261110801),(1676,14362091606),(1677,9335178535359664062652),(1678,9335065921169186455580),(1679,56826413320329801267052684),(1680,71333560112247742191992966),(1681,76473192175779617627676768),(1682,76473302856244059884986464),(1683,163424407381511107640194809860),(1684,435577381976939552254095751695084300730374),(1685,4138077081123561902506967917707388),(1686,8458079279273944582846546448883757),(1687,15435874401),(1688,13490503825),(1689,9224444023324234522794),(1690,1053962173263970501),(1691,12885696576),(1692,28253675621),(1693,11363649245956354187284),(1694,123708548612249),(1695,1703885830812074789711195846787076),(1696,13134545706773861965860),(1698,1148557009576755388),(1699,8634058123378446057544),(1700,9371810785588483047585),(1701,170428463505415),(1702,138552827412565),(1703,11363577188362450542621),(1704,123315045777652445849600045),(1705,25692072022793869227982877),(1706,8043699253277296402579),(1707,139104127500332),(1708,14020088513048997437500),(1709,1139541012484030548),(1710,139103590686884),(1711,572008833682432038),(1712,999917328065093785),(1713,619035913036677177452637946002),(1714,1153060607593128093),(1715,309054892041311503551920894333289334871327381810970630),(1716,8707908163812029923461),(1717,9297996777242667491372),(1718,4686035998006323953693),(1719,11806479210458210877469),(1720,1720444884026679358),(1721,14647102120587623063570),(1722,123708548628616),(1723,1112518865903722669),(1724,8560081978854546284677),(1725,69218936016069475806167092),(1726,11363649259700249575429),(1727,9224484556820459643050),(1728,139103590686916),(1730,139103590686901),(1731,62642445360522420075634699030449528838),(1732,68008977214817165452148883),(1733,983017481026623192004921819142),(1734,332154142371945088817990629115374682415124),(1735,8080529691580627656851),(1736,14361985097),(1737,37388999982037603634740726622982340742),(1738,1324114368627302439),(1739,517250301749798462151743692890155155562524),(1740,1139514622123278364),(1741,1139548708125507612),(1742,9445872510600534778013),(1744,1044961021390258340),(1745,9335183028513393541144),(1746,9335065914029676625944),(1747,9335106467319728242712),(1748,11363577191111229612061),(1750,1153060609203855533),(1751,12913707192698014449694),(1752,14020088513049668526157),(1754,1135009370946936893),(1755,1387141674135879699),(1756,1153060606855192764),(1757,115463853326514027334213663),(1758,34896808379660474132667542121431612862468431413254),(1759,1387190602873364533),(1760,569518312055557765267955957804),(1761,940928126220009526366367571990),(1762,13134568224770857787428),(1763,15302459492),(1764,138551887888469),(1765,109961431023670),(1766,12281610264),(1767,69823768022901595065466934),(1770,314474552636974691581897908253),(1771,10268344374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269c4e7899905a9 0x2d343ad82ad1526 0x146c1d788770036 0x266643488631032) (w 0x2e0c43a8a8110cd 0x1c0c34785a70b5a 0xed411c860c9503 0x32c56485450b4e)) (q (w 0x250442c869f056a 0x1e046d28a5d10be 0x295c3fc89d10fda 0x26640938a810fde) (w 0x2ba442d460d875e 0x49c54087f90c1a 0x18363b68999075e 0x2b3c232c4650d9d))) (q (q (w 0x2cfc42d494186d2 0x13b46b288591282 0x2664381860d10ae 0x146c40c886910ba) (w 0x1a4c4da460d8eda 0x1d3c03783ba9283 0x14043898ba30f42 0x111c3fc89d109fe)) (q (w 0x562037c7ed143a 0x2ec431480630e7a 0x68c06d81d71b12 0x231c47d88a912a6) (w 0x239c46340db9112 0xd0c6ea895a8777 0x23cc62d895a89ff 0x373c47144ff89fe)))) (q (q (q (w 0x14062d6849711e2 0xebc494864312b5 0x190e479882911ca 0x140634785a70a01) (w 0x14043218a9908e5 0x18343b684ff10fe 0x235a27fc195009e 0x190e6c3850185f2)) (q (w 0x111c4ee8d4b067e 0x250449f87ed143a 0x1c4e34787ef139e 0x6240c08bbb1345) (w 0x111c6a583b5076e 0xbe419d88d68e7b 0x2504389873d0e9f 0x277450e89d1139e))) (q (q (w 0x1a3c3f687f90fde 0x1eec20a85028e27 0x111c599872f0036 0x1ffc4ee8a1d1a96) (w 0x25fa00dc941092e 0x255424b80571a2a 0x273c4a084159322 0x99c555472f8f1a)) (q (w 0x1a4c4a0801b0ffe 0xedc0c48181082a 0x6e397851b076a 0x16b400d83430e9d) (w 0xed200dc7130b4e 0x111c59986db0eca 0x277450e89d11a96 0x1c4e34987ed0ff2))))) (q (q (q (q (w 0x28746a584471b79 0x29dc14387ff13ba 0x1cbe1da83b70122 0x1b6c0b082670405) (w 0xd9406d42038122 0xb9a3a7c8c71152 0x1d440fc819302be 0xa2c3b187670eae)) (q (w 0x1cdc3a647518122 0x1cc5f9819301d6 0x1ca415b82b90ea2 0x2dac56984710ab2) (w 0x205c408877f139e 0xedc048872f0406 0x1a3c2d38693076a 0x1d3a0c9c713092e))) (q (q (w 0x132423c8ab313a6 0x2ccc6178b6b09f6 0x287406589a7139e 0x68c0c9878b0f1a) (w 0x1a3c05785a70b5a 0x64e28d86930e26 0x213c49f89650c85 0x169c2d68414856f)) (q (w 0x64c15b84158d1e 0xade17c88c68327 0x85417c829d1139 0x163451c81f1038e) (w 0x35d45de83ed07a6 0x128c15b85c300ae 0x1f3419e83410a8a 0x1a3c3f78a570fda)))) (q (q (q (w 0x2ac45d88cca8ab3 0x235403784e509d6 0x230c43e889d19e6 0x2ef41e98acd05f2) (w 0x36c2e180571b6a 0x36c427d85590946 0x295c4e78b330db6 0x1a3c3f687ef143a)) (q (w 0xd0434983250a36 0x1be0c9833d065a 0x13942758bb11195 0x21f444e8cf311aa) (w 0xcf41a08db505f2 0x1be0c9806f0b4e 0x36e11b82f91521 0x75c6808d890fe5))) (q (q (w 0x97c03182f904ee 0x5c46a085db038e 0x2a922acc1a3064a 0x209c0eb80e31a02) (w 0xbe402b88d704ee 0x1fca2c6c8b91132 0x7c46808d891af2 0x235c13b8c7d03ae)) (q (w 0x15644c885b905f2 0x22e414e858d12aa 0x1fbc4ee8a5701b6 0x226420a81a30fda) (w 0x1db400d819300de 0x13fc0ca804f0c1a 0x28743c7873c8037 0x1be3b589b713ba)))))) (q (q (q (q (q (w 0x27da06dc0cd13a6 0xa140bf8a3509c6 0xada0c9c3b5076e 0xedc142817f17f2) (w 0x27444e58c49076a 0x1a3c3f687f9143a 0x7e220ac7030b4e 0x1cec3ab80eb0002)) (q (w 0xb841da82651a12 0x26dc24b89dd0f1e 0x2f044e981810ed6 0x231c15680cd1aa6) (w 0x64a3883505f2 0x64e22d87030325 0x156646a83f1119d 0x125c2ac81cf19f5))) (q (q (w 0xbe40c9878d134e 0x116c2e18057080e 0x1db425184150002 0x13fc0ca804f0c1a) (w 0x274439e40018036 0x1fe420ac9dd143a 0xfc4458458d8fda 0x15c5418407116e)) (q (w 0x1bc6a783bb08b6 0x16942d385ad092e 0x1db4000858d0d1e 0x13fc0ca804f0c1a) (w 0x116c52540018036 0xbe444e84a3118e 0x1db4000833b067e 0x6c0ca804f0c1a)))) (q (q (q (w 0xedc6dd8d288003 0x1fe44ee8a1d13a2 0x28746a584470fda 0x351a1ddc7ed13ba) (w 0x7fc30e8c0b1876 0x118422b8689010e 0x253441b85050a1a 0x2a644a9853b0a82)) (q (w 0x16b424b81a309da 0x1a3c05785a50b4e 0x1db428d87030776 0x13fc0ca804f0c1a) (w 0x2dba2c6c0010036 0x80c6dd8655165a 0x111c1da83b70122 0x277450e89d11a96))) (q (q (w 0x3472101c7ed0ff2 0x1a3c05785ad1532 0x1db428d858d0406 0x13fc0ca804f0c1a) (w 0x221a101c0010036 0x313c465811d1812 0x19943318c610bf6 0x344c27686a9192e)) (q (w 0x1c0c17c887d152e 0xc941d782370672 0x21f4396889c888f 0xfac69e44ff8e06) (w 0x2ea425181e11a3a 0x22042fe829d1862 0x13fc193832510f6 0x1834223870305f2))))) (q (q (q (q (w 0x436a804f032a 0x1636101876d0036 0x4744438c0918a1 0x2b6c332865f0cc6) (w 0x318436788ff1142 0xc9c2c684ed1aca 0x111c38182f909fe 0x6c0008203064a)) (q (w 0x1db436a83af0c1a 0x234a000c04f032a 0x1a4c0c8801b85f2 0x417c88728407) (w 0x1e3c0c98950888f 0x1a3c4db84a30b4a 0x111c4698d871a9e 0x1db419f8203131a))) (q (q (w 0x24e44248873032a 0x402788ef12c2 0x138c35287bc888f 0xd9c56f8ac51862) (w 0x36a27fc7030cfe 0x263427f88d30676 0x1db422388b50406 0x13c4778873032a)) (q (w 0x49450540db8002 0xfc44c582f911a6 0x25ec4a880571aea 0x21cc28d84970946) (w 0x6a092c9611092 0x6e4398125067a 0x225400d8ce71319 0x443988ef01b6)))) (q (q (q (w 0x270a000c76d009e 0x2ef43248ab30876 0x170c02b828502fe 0x7d412e83b708b6) (w 0x2ccc36d84fb0c16 0x1ffc4058a1d13a2 0x1a4c4b8823714ee 0x12744a5401b92ea)) (q (w 0x4bc5df404f92da 0x273c1db8b2f16d6 0x1fe43f789d11396 0x11343ff40db8686) (w 0x85464685970b26 0x1bc5fa81c70ac2 0x35d41f882f511d2 0x16b44b9894b00ae))) (q (q (w 0x36c34785a50b4e 0x22bc14e82f9119a 0x25d434983430036 0x25c4496883d12b2) (w 0xa1c684401b824e 0x272c1da83b718e2 0x26e4474406f93a2 0x16b44a582f50326)) (q (w 0x1bc3fc868f0b4a 0x256417c88cd039e 0x25c400d892d107a 0x2a0c22d894a80df) (w 0x23a206dc5a50b5a 0x36c34782f51b0e 0x1bc45782f9119a 0x25c4496883d12b2))))))) (q (q (q (q (q (q (w 0xcec120401b8036 0x21b40ca876d0036 0x3624683401b8002 0x1be0eb8cff02b2) (w 0x2ccc24080731a51 0x1ffc4058a1d13a2 0x6543b6851b14ee 0x6c4b8883d12b2)) (q (w 0x174206dc00112ea 0x1fb43fc8a1d13a2 0x4be2b08ad2824b 0x1d6c4d389cf17ea) (w 0x49434782f511d2 0x146c06d82f9119a 0x256443681950eda 0x1a4c00d8971107a))) (q (q (w 0x90206dc00112ea 0x21b41d780db19aa 0x272c5b640db8002 0x1fb43fc8a1d13a2) (w 0x2a644a585ad0d1e 0x6543b6851b039e 0x23344b8883d12b2 0x6c44780db05f2)) (q (w 0x35920c9c00110da 0x146c0c988af14e6 0x223c3b680db09da 0x22ba0c9c0010036) (w 0xce4669832500de 0x13b417c88cd0326 0x6c44781a301b6 0x1db41d7800110da)))) (q (q (q (w 0x6e6848d168003 0x73411a870f0e56 0x19ac67d80bf0562 0xdfc42e82ed10b6) (w 0x218c40c837d0702 0x272c4e8869310d2 0x1be43b89411016 0x1efc21f8daf09ed)) (q (w 0xa1c38c85390c92 0x60427d860b050a 0x1b6c1da83b902fe 0x146c0378c051666) (w 0x49c34988691032 0x27443ff8a1d092e 0x1db422d89411016 0x21dc25188670b7a))) (q (q (w 0x2964335406f8002 0xbb41e9885b019a 0xdf442e81e30506 0x201438e84db0d26) (w 0x128c43385bd1282 0x182c66f40db90ee 0x17e406d86db076a 0x116c2de806f10b2)) (q (w 0x202c4338a1d13a2 0x1db44a084a30ffe 0x1be43b86930002 0x2e42968b5f0c7d) (w 0x272c12182db0bb6 0xf7c6d040db8ebe 0x71c4de8ce90327 0x143436c860b01b6))))) (q (q (q (q (w 0x36e2df84fb0a0a 0x19ec0f381d9079d 0x2d7c2a686b1137a 0x1394275814b19d2) (w 0xb1406d853901f2 0x215c176885b0b7e 0x33a206dc45b0d1a 0x182c29685f70bd2)) (q (w 0x141428686d90c7e 0xc8a07cc5bf09f6 0x50c07d8ce90456 0x14e424684e509d6) (w 0x197c3318cb901f2 0x1a34162885701b6 0x7345bb40db88b6 0x2dac2f2847905b6))) (q (q (w 0x106a0cac9cf15a6 0x2e3403383e51b26 0xd5c0eb846709d6 0x72453041f59036) (w 0x652101c70f1072 0x186429942359396 0x33a431f80870bd2 0x14e46288aa909d6)) (q (w 0x22404580f901b6 0x6540bf8b6f1022 0x146c4e889cb077a 0x16fc16286931036) (w 0x128c433845b1706 0x7d442c82ed10b6 0xdbc42f837d10ba 0xdfc000806f10ae)))) (q (q (q (w 0x21a443b83770702 0x22e3b6881910c6 0x140c31f8c650db1 0x1e5429c87b70332) (w 0x176c2f284c9099a 0x2b4c5b58bf701f2 0x218c28d880b102e 0x16fc349881b10d2)) (q (w 0x33c0e682da81b7 0x2b5c07cc203019f 0x272c04580bf0512 0x128c433845b01b6) (w 0xbb442d84971706 0x217c42e81f510b2 0xdbc1bb837d0702 0x218c40c80010eda))) (q (q (w 0x1bc42b887710d2 0x34a44e880da8117 0x2e0c24b88570002 0x22c251886708b6) (w 0x1bc434881910ee 0x582037c76d0a36 0x272c1db81951022 0x1b6a06dc69313a2)) (q (w 0x202c40b8ad3150e 0x141467441f58d26 0x13242be853907be 0x273c5698b6b0bb6) (w 0x1a040f28811137a 0xedc42d817f02c2 0x18fc0fa89d101b6 0x206c000806f02b6)))))) (q (q (q (q (q (w 0x2e0c34785a50d26 0x24a4251886708b6 0x218c40c88770116 0x33a2037c76d10d2) (w 0x14e420c85050b8a 0x2dac26484cd09ae 0x5fc40889cf15a6 0x274430583b70db6)) (q (w 0xa0c0fa864907be 0x1a4c2ab81e3053a 0x116c5c1868f0b4a 0x22c49484a310ce) (w 0x21a4431881910ee 0x1bc42c85f90eda 0x764211406f8002 0x2c042368a15006a))) (q (q (w 0x1a34433867b0b7a 0x1f7c6d38b830946 0x217c42e86a9058a 0x19f440d837706fa) (w 0x1db438185f51546 0x2b7201ac06f0002 0x217c34882af0f36 0x215c2768d9d0fbe)) (q (w 0x19f443488190a36 0x35740e38d8510b6 0x2a8c2df8a8910b2 0x43b687030bea) (w 0xf9c14289f28117 0x1aa43c78a7f076a 0x49c67d836d136e 0x294c54481c70116)))) (q (q (q (w 0x16fc6ae8b3910b6 0x19f41d78d851b02 0x1db438185f51546 0xd601a806f0002) (w 0x215c42c8abf10bd 0x6f41a18341065a 0x1be1d788771872 0x1c0c3678da30d95)) (q (w 0xc94037867d0bea 0xd6000876d006a 0x18fc30585e90c91 0x141428686d9002a) (w 0xc8a037c5bf09f6 0x1ac4116831b0286 0x22e16384e5002a 0x1bc40b82351021))) (q (q (w 0x33e43f4808b0a72 0x11417a88df11d6 0x15c5de8d7507be 0x1a4c2df845b08ea) (w 0x236a06dcdcb0346 0xbd443f414385ea 0x128c0a180db037b 0xd4000876d092e)) (q (w 0x8d61be837706de 0x2b5a121c2f51051 0x1c7423e8d8b0036 0x201432c89d11396) (w 0x2504066866b1016 0x90c1bf823509b6 0x6e349803506fa 0x256a11ac2f511c9))))) (q (q (q (q (w 0xd411a801b05ea 0xbd4479401b86fa 0x976251894c846b 0x143409143b9892e) (w 0x10944e083231566 0x10c00882c703ae 0x2834103848307ea 0x35d4522827f0b2a)) (q (w 0x116c02b8b030c92 0xa740f185f90b7e 0x20ac44f8473088f 0xdbc00086d505ea) (w 0xd41be82350036 0xddc1be81430eda 0x1c7423e401b806a 0x33433588050cb2))) (q (q (w 0x36c43f84db1282 0x1a4c41482f9117a 0x2ef41e984a3092e 0x310206dc0570b7e) (w 0x282c22681c70bb6 0xbe4467874700f2 0xfd4420857f0a96 0xd4000876d0a36)) (q (w 0x65203cc4970d26 0x352c3ad8143934e 0xab450583c713ba 0x16420cac6930322) (w 0x1cc40f8860b1902 0x17a43b086490efe 0x5431f8817102a 0x2acc282850d00de)))) (q (q (q (w 0x35ec46a87e50116 0xbfc0d182f919f2 0x2ef41ef847508b6 0x2ba037c5bf00ae) (w 0x1efc6d7408b8776 0xa1c559871909ee 0x8d659983b509f6 0x277450e89d11a96)) (q (w 0x1ffc405817f0312 0xf1e4a08c050302 0xfc40ca806f0116 0xfb402280db00f2) (w 0x15c5de8d7507be 0x16fc17a84970d26 0x146c00d80350002 0x65415b406f8eda))) (q (q (w 0x128c037808b91c6 0x146c00d803505ea 0xbe4464406f8eda 0x239450e8a0b01b7) (w 0x3632226c693162a 0x136c066856f0ada 0xa1430584810c92 0xed459986db0c1e)) (q (w 0x22f40a1878d1022 0x23ac1f888f105f2 0x125c349882911be 0x35d45de845b089a) (w 0x42df82f500ae 0x119e3b6851b006a 0x2acc3c684c919b5 0xeac0ad850d1a52)))))))) (q (q (q (q (q (q (q (w 0x1f94163854f183a 0xbe467c8d7b104a 0xebc1dd80af0346 0x35d403c84750daa) (w 0x119c0ca82ff00ae 0x42df82f5089a 0x13de3b6851b006a 0x119c27b8127078d)) (q (w 0x125c02b8bbd07be 0xbd428d844d00de 0xd400085bf0036 0x128c226808b0eda) (w 0xd43b6851b05ea 0xbd401a406f8036 0xedc0b08d28878f 0xabc3c688110cd6))) (q (q (w 0x236c4ad86930286 0xd4226882911be 0x50e3b6851b078e 0x183c2c289e10901) (w 0x119e3498b330db6 0x20444e88d2d0769 0x156415a8467102e 0xeec34782f9117e)) (q (w 0x274411a44678a36 0x202c0bf8189143a 0x250460281810ffe 0x35d424b8467024e) (w 0x16fc02b8bbd07be 0x1bc0a181950002 0x6c1e38035089a 0x209211ac76d0a36)))) (q (q (q (w 0x50c0ca823505f2 0xf1c28d844d00de 0x22c3b680350036 0x146c1e384a3089a) (w 0x1be00d80350eda 0xc8c18d813f1075 0x7ec02183ab010e 0x34a4142815b042a)) (q (w 0x15c36a83af076a 0x20cc413408b858e 0x1e2c3c689dd134e 0x33e453381d90116) (w 0x6c28d88990346 0x11d4428884f12ca 0x16fc5de83df183e 0x125c4bf83f10002))) (q (q (w 0x35d403783c711e6 0x22e3b6803500ae 0x194c23e84d91acd 0x60434d89eb0ca2) (w 0x354c3b587730312 0x1a3c04580cd1a9e 0x24fc4b2801b16b2 0x16fc5de83d3109e)) (q (w 0x25fc1f889910002 0x35d41e388f3092e 0x1bc3b6803500ae 0x372403780350a02) (w 0x353c2d4408b80de 0x1a3c34d876b0f16 0xfc44c8850116b2 0x35d4479849712fe))))) (q (q (q (q (w 0x1db428d805705ea 0x259400085bf006a 0x22c485869f109e 0x1be0378dc900de) (w 0x9640eb807d00d1 0x9f402182070756 0xa7422383f1042a 0x227c47585f903c6)) (q (w 0x2ef41ef82f508ea 0x15c6ba80450b7e 0x370427d8ca88117 0x2bc50e869b1666) (w 0x2d640c88a0b0d1e 0x26444e413f8d26 0x146c17c8125015e 0x202a04cc0350eda))) (q (q (w 0x2644a087ff082a 0x22c03c83f1027e 0x1a4c03786d5075e 0x2ef41ef8d7508ea) (w 0x113424b85bf00ae 0xd400082f50036 0x98c5b740798eda 0x1f5c564866b0122)) (q (w 0x1e1c15783b5076e 0xbe40fa88bd13a2 0x20a446d889f053a 0x7c4483408b8d26) (w 0x277434d8c7d0196 0x1a4c5ac8a0b0d1e 0x1dfc1704099892e 0xad410a81f503e2)))) (q (q (q (w 0x227445f81e3053a 0x22c04c82f90b7e 0x15c17a844d00f2 0x1db428d83f908b6) (w 0x42df80350aae 0x174a03cc06f0036 0x151c057895306ae 0x1a4c28d84630322)) (q (w 0x20d44a389271252 0x441b82f511c6 0xd415b876d006a 0x282c2a380ca8117) (w 0x146c17a88e308c6 0x20dc24b894d0d26 0x128c41a8947124e 0x22a404588fb056e))) (q (q (w 0x1e424b84a3129a 0x1bc00d80350eda 0x204c6b8859080f3 0x26443be877b0e62) (w 0x182c2ca83ed18fa 0x35d447988d703e2 0xbd417c8a450c92 0xa742df845b00ae)) (q (w 0x1e465188b91b92 0x43b6801b00de 0x75c3e7401b806a 0xbd454c887e80df) (w 0x1e2045c37d00f3 0x1db428d808b0776 0x27e203cc01b006a 0x17542748d810b7e)))))) (q (q (q (q (q (w 0x1c0c2fa8aa30d52 0x1aa41ad8d1a8117 0x2ba04cc4ed0cfa 0xd400d80791532) (w 0x180c43d40798eda 0x1e42e087031532 0x6c01a80010eda 0xbd42e588e280f3)) (q (w 0x13b447d88c7038e 0x2643818d851aba 0x1db425180791112 0x1e600d80350002) (w 0x2a8c32782130ae9 0x17d4381845b0b7a 0x6c000876d0cfa 0x180c1b68a528133))) (q (q (w 0x19f46c28d810b7e 0xebc04587030bea 0x49c00d80010eda 0x15d200dc09900f2) (w 0xd0455b40798d3a 0x844174408b9ad6 0x18c0f48d208133 0x19c6aa4125800a)) (q (w 0x17c695413f97da 0x50e0ab815300ce 0x1b6a0adc6b11641 0x17ac3e1418984da) (w 0x7160fd81c4832b 0x1b3463b8d9d1961 0x7ee38186a90d96 0x86615d82191591)))) (q (q (q (w 0x1afa11ac6971ab1 0x9f626b826d8bca 0xade49888411449 0x49215dc1df05b9) (w 0x131451442e98bfe 0xf1e31f8a6a8777 0x10564cf84eb1399 0x1bcc29e861f133d)) (q (w 0x188a223c45709d6 0x1bf428584470082 0xade4ae82b6888f 0x261a226c2351389) (w 0x29f2231c89909d6 0x23b2233c5fb09de 0x359223ac90506e2 0x119c664447d8df2))) (q (q (w 0x185c26844678c2e 0x267c4e684e5082a 0x13de2758ad889b3 0x191227fc9e30d71) (w 0x452280c5f70b7a 0x1bf45a542bd857a 0x94637e82508a5b 0x258a0b6c16d0749)) (q (w 0x17ac66445338bd6 0x11ac28884928a8f 0x15662e185308927 0x15f2154c45f0551) (w 0x17d453f843515d6 0x30a22b6cbcb09e6 0x53a2b7c087156a 0x1444246458d898a))))) (q (q (q (q (w 0x1be4527459188d6 0x55c04a81528b27 0x16a614d893a8b2f 0x21f22e5c6170bb1) (w 0x22722e8c33f0672 0x1eaa301c5d11a22 0x304a06bc0dd01ae 0x277c41340dd83a6)) (q (w 0x1e2c4f8460d876e 0x1de44ee8783139e 0x80a311c6990682 0x32ea321c2d50176) (w 0x73c5fa46538d46 0x190e41c86428cb3 0x1a7653a89ed13d1 0xdc459389d51add))) (q (q (w 0x1c7630b88028e27 0x2a6a395c4e51005 0x17b4005472d8be2 0x2a3c65a86ca8e5f) (w 0x2814154473186d6 0x1e344e787e30a6e 0x13644478187076e 0x28dc03d82a708c2)) (q (w 0x2ffc1b7839d073e 0x1abc252850b155e 0x127c4b644d988fe 0x22bc1a084d90e6f) (w 0x1366252896f12ea 0x94626482510fc5 0x1cee3c689cf0d76 0xfbc35684e50925)))) (q (q (q (w 0x5fc27b852d1006 0x1cec54e83b7111e 0x1a1428585a31742 0x3a4170896d03e2) (w 0x1a6415a83710c46 0xd0408084d91202 0x25bc4748975115e 0x335a249c4a9094a)) (q (w 0x1cac4e644d98d5e 0x124a20ac1a7082a 0x94434e44f785da 0x3094223880284a3) (w 0x1052223c50b1742 0xe841d18a3700f6 0x944610888f088e 0x142c34381011742))) (q (q (w 0x193a128c4d91202 0x94454243a18bee 0x12944ba84f7119a 0x94625287370926) (w 0x94425486fd12dd 0xa1c5ee4251894a 0xdc4074441586f2 0x7345f340e9856a)) (q (w 0x40c63f44478c86 0x229a249c60d076e 0x124e2498105020e 0x1366131823b1345) (w 0x274418187d7076a 0x26bc3f687f90f02 0x1ae227bc6990d1e 0xc0c3eb83b509b2))))))) (q (q (q (q (q (q (w 0x1fbc3c089d1139e 0x136634c87ed0ff2 0xf3a2d1c6ab17ad 0x2bca311c1ef03ba) (w 0x16e457246438bc6 0x16fc560469d8d0e 0x1cde3588d628e57 0xc7239dc6a90d99)) (q (w 0x1534119823104f2 0x17c400942318cde 0x1a0c65742338c0a 0x1b6a39ec5b90be3) (w 0x9ae1c3830304d6 0x28421c3c22d0635 0x371416947478d46 0x202c40289cb0f8e))) (q (q (w 0x2e5a3a6c5e314ee 0xcfc1de474f8a0e 0x87c63647518316 0xb4a3adc357034a) (w 0x1d7e15781cf065e 0xb4a01ac03510d9 0x4be3b587ff025e 0x2ccc36d8cdd0769)) (q (w 0x1fbc50e89d1139e 0x1d8634987ed0ff2 0x193233dc6b10cf5 0x299416c476388be) (w 0x1bc40ba831c85b3 0xc8a3b2cab50ade 0x14923b3c31d048e 0x464129476d868e)))) (q (q (q (w 0xd5c0338157062e 0x1bbc13c85d884a7 0x1df634f8b9a8ee7 0x32244ec86570f91) (w 0x1e6e19c8d3a8f2b 0x18923dbc1f114c5 0x18c41f46258d56 0x55e08e81570286)) (q (w 0x1eee23680f1091d 0xfae017843d07d5 0x11a21ec5c11ad1 0x11ac24484870a22) (w 0x9f411a87a2890f 0x2f463947c997ee 0x72c34781d50fde 0x1a545f1856103a6))) (q (q (w 0x75635f85e30d76 0x36da226c0bf0899 0x3cc08847cf8176 0x1fa62de8a9e8fbf) (w 0x1a4c1ec80dd17c9 0x3745f34815939e 0x12c625887289067 0x1ca62f485f70015)) (q (w 0x55241cc4a50035 0x3702420c3570eb6 0x1d7410e4849823a 0x25cc2528874843b) (w 0x25f429689528ebb 0x6c4c984970946 0x2fd416882d4909f 0x1e044e889cb0fae))))) (q (q (q (q (w 0xad43f687f913ba 0x24460d8d9490eb 0xb8418187d704ca 0x1dfc3c38c9d076e) (w 0x229e1b882b513a2 0x268c5b78be31829 0x244082815f0a46 0x10bc64e83b704ca)) (q (w 0x1a6419686b90d76 0xdc415a82e105c6 0x6ec2e4875491b7 0xc1418184b304d2) (w 0xb8446d878b0f02 0x1aec2178371056a 0xcb4453880b0d72 0x4ac3d247558d32))) (q (q (w 0xedc25985c90a46 0x1e0c3c583050606 0x10bc3aa877913ba 0x229c40586bb0d72) (w 0x1a641968371056a 0x213e252884e91bf 0x23960c5833b0779 0x2fa2473c01b12e5)) (q (w 0x289a478c3410bc6 0x132c35b49078d3e 0x1be453e490b8d2e 0x24e617c875c9253) (w 0x1d6c10f813704b5 0x309c154425b834a 0x117c03f85c30c9a 0x1fb4097868e9277)))) (q (q (q (w 0x32e1c280ca825f 0x24fe3428a9519e9 0x1abc332865d0ec9 0xabc19982d29283) (w 0x34c06c806e92b7 0x4d609a875a80df 0x1f224b1c0dd0f45 0xd8c221498b8406)) (q (w 0x133c63987ee8887 0x74c2b089c50d1e 0x1f3c16a82db0562 0x266606085dd0bc2) (w 0x239a4cfc2810905 0x2354193875d0202 0x187c5ff48e79272 0x213c24b8a0d12fa))) (q (q (w 0x1d746978985109a 0xa461488bda936b 0xc9c35189b512e5 0x239c4c9893911aa) (w 0x18bc506853c91cf 0x138c283874f0c3e 0x239e47389088e9f 0x264c47386a91369)) (q (w 0x25cc3ae81010036 0x24e446a8339136b 0x270650f8ab49373 0x54c03380631091) (w 0x68c276806f02b2 0xd643ae8d2f130a 0xcec4da406f916e 0x239c4dc806f112e)))))) (q (q (q (q (q (w 0x2aba037c93911aa 0x254c4be850b1382 0x6c4c984a3092e 0x34bc4c2884d12e6) (w 0xebc656875d0202 0x1bf4037893911aa 0x25cc00d89930d5e 0x1d740808d2f130a)) (q (w 0x235403783af195a 0x13744e248499272 0x32405e81d50396 0x2fbc5f189d317ea) (w 0x1d360e7874c83ab 0xebc656884f12e5 0x68c49c88d500de 0x213669789850eba))) (q (q (w 0x213444b866b12e5 0x1a6449c88d5055e 0x1bc4c888491212 0x19ae05f898a80df) (w 0x1bc49082fb0eb9 0x438185ee80df 0x343f084a50036 0x28da00dc00f000a)) (q (w 0x1ec17a8583094a 0x20ac00780830102 0x1d7625287e08b07 0x128c4238a3b106d) (w 0x1694022803f0942 0x1ec3478a37007f 0x20c2415c0830102 0x20b400d883185f6)))) (q (q (q (w 0x13ec2858855120e 0x210c423881b0916 0x1f8424b84a1094a 0x3441587ed143a) (w 0x11400780050082 0x160c041808100f6 0x2ccc1be88308037 0x13ec2858a1d10aa)) (q (w 0x206c347848b0fda 0x129401f8843108e 0x343f084970942 0x11400780050082) (w 0x1600d88510b06 0xb5a006c2ad1615 0x18dc37b400f818a 0x57c1db401b8de2))) (q (q (w 0x1062f48644807f 0xab44fe81cf154d 0x1ee2f48d32808b 0xfba040c5b100dd) (w 0x15fc24140838afe 0xfbe2bf83f485af 0x1ba1fac54b00dd 0x186c03744838aa2)) (q (w 0x15462cc806e8a97 0x1ba2c1c59f00dd 0x167403745998b36 0x81e2bf82068b37) (w 0x1ba021c57f0085 0x16cc037459d8b6e 0x16c62dc806e8b3f 0x1ba2d9c68900dd))))) (q (q (q (q (w 0x80403745b78d06 0x154e2a9806e8403 0x1ba2dcc61500dd 0x187403746158c42) (w 0xfc61f8806e8c37 0x1ba0fec1fd00dd 0x7fc03745958b2a 0x816102806e83ff)) (q (w 0x1ba30eca7b00dd 0x2d74037462195ee 0x1a26504806e8d07 0x1ba39ac73500dd) (w 0x2e54037481b915a 0x20b6589806e9057 0x1ba418cbb300dd 0x2ff4037483795a2))) (q (q (w 0x211e5c3806e9087 0x1ba3fac7f500dd 0x302c0374849938e 0x213e606806e909b) (w 0x1ba372c6e500dd 0x1c34037431f863e 0x2146570806e8e1b 0x9d22e9c5d300dd)) (q (w 0x1ccc03742758afe 0x189e313806e8e67 0x1ba2d0c5a100dd 0x2ec403744918922) (w 0x225e5b4806e90ab 0x1ba2ddc5bb00dd 0x2cac03743b38766 0x22de662806e915b)))) (q (q (q (w 0x1ba46accc100dd 0x1a2c03748e79516 0x241e4d2806e8d17 0x1ba484c91100dd) (w 0x340c0374911942e 0xf761ee806e9243 0x1ba2dac5b500dd 0x30ec0374939979e)) (q (w 0x25ce55c806e92a7 0x1ba2f8c5f100dd 0x1cf403745a38b46 0x1be34e806e8e7b) (w 0x24ea34ec57f1915 0x15fc4cf493b8afe 0x187c1c986f28aff 0x26163ae87ea92fb))) (q (q (w 0x25124c5c34913a5 0x1b3c2f781eb09da 0x14cc19287030af6 0x1f8400088390aae) (w 0xf441e584210cfe 0x1d743f586d5008e 0x28ca299c005075e 0x19f4192833b03f6)) (q (w 0x11c3f080011072 0xebc3ae87eb0daa 0x23720fdc5330fca 0xe40764533989a) (w 0xc54013808681db 0x97c4d0821f062e 0x46409d8807168e 0xd5c21a843f00c6))))))))) (q (q (q (q (q (q (q (q (w 0x7f42cd4027800a 0xc5e26d86be8277 0x21a149c0050525 0x1452f4087800a) (w 0x1fae00287fa8bdf 0x28323fdc0051519 0x142274991800a 0x1c9e0028726889f)) (q (w 0x2a523bbc0050eed 0x1455a4993800a 0x26960028a70933f 0x3ba4dac0051401) (w 0x1442540ef800a 0x106e002841a9097 0x208a147c005051d 0x141e74823800a))) (q (q (w 0x108e0028422879f 0x10824dcc00514cd 0x141e84421800a 0xf2e00283ca87a3) (w 0x20fa403c005100d 0x1431f483f800a 0x112e002844a8c7f 0x21420d2c0050349)) (q (w 0x143fe4851800a 0x27060028b7e8ffb 0x50a1e3c005078d 0x142b74143800a) (w 0x270e0028b9e8adf 0x32123eec0050fb9 0x143ad49c7800a 0x55e00281568eb7)))) (q (q (q (w 0x1d92311c0050c45 0x141294765800a 0x2106002884084a7 0x24fa12dc00504b5) (w 0x144a0493f800a 0x4d600281349283 0x274a002c0050e9d 0x27744e588270206)) (q (w 0xd1c56987ff1016 0x88c0eb8d628e9f 0x8a40e249cd8022 0xd2444641c5858e) (w 0x22364e5875e8453 0x1ed201fc03f05a1 0x27564b789871462 0x24721dfc2c7077d))) (q (q (w 0x27564c389d50e0a 0x30fa4eccd230d99 0xd1469d49df8cfa 0x278e2f7831c93c3) (w 0x25ba0e0c1c10641 0x27b65a089eb894a 0x267c13989a50749 0x1bb4323809d02f6)) (q (w 0x30dc00b409d8dde 0x176467c8313045a 0x185c0cf86ef0a2a 0x181c4ec45158eca) (w 0x175a3b2c5f306d6 0x152c2f58cc90ede 0x1dc44eb89ef0bf6 0x28c44c481cf0ebe))))) (q (q (q (q (w 0x22ca4ecc5db12de 0x55a4ecc9d90bfa 0x181c3b28cc90d8a 0x55e4c3835b0be6) (w 0x332408e85971281 0x1d9421285468ecb 0x1cea362c6c506b6 0xd6c2fd86c51a4a)) (q (w 0x17d44c189d9120a 0x28c44c4898713aa 0x224c05c89ed123a 0x213a362c96f019a) (w 0x175c5b9847b1472 0x73c3af877113ae 0x29f427784e71992 0x241448e8a311312))) (q (q (w 0x224c3a386cb06b6 0x8ba3b2c96f019a 0x191c0ec85d9052a 0xd6c2df8bc908ce) (w 0x139c664854d0d96 0x260c4ecca7d09de 0x28c44c487470eca 0x25bc0668893123a)) (q (w 0x16c404e47659166 0xbd447649f18a96 0x27e619c865913e7 0x1dc44eb847b1471) (w 0x260c0e789f113f2 0x22cc3b2865d0cfa 0x262425288710e8e 0x1d964b7891d1462)))) (q (q (q (w 0x5ec17a82790749 0x2e8428a86ef0bb2 0x78400b45158c2e 0x13bc28a8cc893f3) (w 0x1984332865d09ce 0x1d941b586cb0d9e 0x2e406688930d8a 0x21c44c389d50e8e)) (q (w 0x24745188989094a 0x27ea28ac96f13da 0x139c2778cf913f2 0x27ca362c35903ae) (w 0x12e42b64765855a 0x76400b89d90f8a 0x129443881e703c6 0x15b64c48a7d12de))) (q (q (w 0x29fc3e284b91991 0x10f42be854f07a2 0x21c453e856d1602 0x27430b896f094a) (w 0x13ca2b6c9890b86 0xfb42438b5508ce 0x260c2d385450b12 0x1dac30587cd0ada)) (q (w 0x1d942e182d5013a 0x21c453e85d716e6 0xc9463489f1094a 0x25bc48e8a311312) (w 0xf8466444678e8e 0xfb42438a4d080a 0x27430586170b12 0x128c4a780570b86)))))) (q (q (q (q (q (w 0x1d9416a876b0f9a 0x15142d384a510e2 0x28c44c489f11306 0x175c1f6c96f123a) (w 0xc9463484670cfa 0x247451889890e8e 0x1b14459446792de 0xc9c19c8893120a)) (q (w 0x125c4bc83ed0676 0x1b2c367865d0cfa 0x1294438874708ce 0x55a1f6c96f123a) (w 0x241445981d719ca 0xcec19383391126 0x247425288710e8e 0x27b428a83ed12de))) (q (q (w 0x152a0abc98713aa 0x260c3b781cf13de 0x22cc2fa85fb0a8e 0xb543b889d70bfa) (w 0x262425288710eca 0x175c2ed896f1462 0x247428a83ed02ae 0x55e4c389d513da)) (q (w 0xdd61ba8181076d 0x1be435185b713e1 0xdcc60b83b487db 0x27444e583750712) (w 0x1a3c3f687f90f9a 0x280c3cd43898a8a 0x16e42ec44678b4e 0x32a28ac6a50906)))) (q (q (q (w 0x2be43c5878f1a72 0x153c4a440cb8d3e 0x152c2d0894e8a8f 0x284a2b6c5a70b5a) (w 0x55e0ab88d105f2 0x2122362c54b0dd9 0xcac64e47478bea 0x1e6e1f887ba8ecb)) (q (w 0xc5a3ddc3331365 0x46442043178692 0x92614788070492 0x2f8c3d38d511905) (w 0x57c08287191a52 0xedc20a8bf70122 0x25ba4c3c347076a 0x24d4422866b8cd6))) (q (q (w 0x27560ab834712be 0x27662db854b0ddd 0xab453081cd13a9 0x269c4e781571166) (w 0x10bc3d049d58ef2 0x2fdc5b58ad3095e 0xd1c3498b330db6 0x2041fa85f08f43)) (q (w 0x1bfc615885093e7 0x16b448e894f054a 0x1e3c4028567130e 0x27fc3b889b713ae) (w 0x150c33785e3039e 0x16dc4f9873d1306 0x55c4af8935108a 0x6243d04543855a))))) (q (q (q (q (w 0x62634988051026 0x21c42b3c2fb008d 0x6244db82d50206 0xd1c49a85431312) (w 0x40e0f882ad02ae 0x1120c4c5ab0d1d 0x21a022c3470bc6 0x31ac66445439856)) (q (w 0x187c3b786250c3e 0x261c4f6891c93f3 0x2c3c4db878f100a 0xb8c4af8935108a) (w 0x55c45982ad13aa 0x19c4289848c930f 0x27e4342893f010e 0x24fe37f86851326))) (q (q (w 0x332424786631379 0xa402c83df07fa 0x3544620857d095a 0x24fc4c4874f0bb6) (w 0x39c4bc87170112 0xbec438855501ca 0x211415285bf042a 0x7c4071895f126a)) (q (w 0x40c022898303e6 0x55c15682e314c6 0x269c4e7866a80b3 0x257c49a88450f1a) (w 0x253a072c157068e 0xbf458580570b56 0xa140af821505a2 0x247407283b5076e)))) (q (q (q (w 0x71c0e685bf00b2 0x40c0228983130e 0x27541718a6303e2 0xb344af8935108a) (w 0xb7c0ab88b3068e 0x153c1e84059855a 0x305468683bc81cb 0x1e9448e837b06f2)) (q (w 0x10ac23b86ff0f4e 0x1a5c4c4856b13b2 0x149412586910ca2 0x24d44228bf70d72) (w 0x1e3c3b889d712be 0x27fc02289b7100a 0xdbc2f181cf055a 0x1644c18157068e))) (q (q (w 0x10d420440e79166 0x53462841038872 0x271c1f1883b077e 0x18e40798409010e) (w 0x2e042c8801b0c3e 0x40c27884b919da 0x11d402386af0d0a 0x1ad405984f5075e)) (q (w 0x6e4b7836f02ae 0x24740238ccd08e9 0x1b4a081c2fb08d6 0x353c066814d89b6) (w 0xb7c0ab81031126 0x117c115808685a3 0x18fc48e864908ea 0x1bbc2ec85130dfe))))))) (q (q (q (q (q (q (w 0x1a1430b86ab0dee 0x17a42a6856706de 0xf7c16882fd9992 0xdee2df82df07a6) (w 0x16fc204845505f9 0x18dc37842fd80ae 0x1a1467685110d5a 0x26dc4028b6b1312)) (q (w 0xb4444984771a9e 0xdec20482fd0206 0x2d945b980570036 0x55c1a3896f0bae) (w 0x22cc02c836f05be 0x1e5200dc0e70b7e 0xd1c2f181cf0b4e 0x23b417a8a1280b3))) (q (q (w 0x1674248401b8036 0x40e149885081cf 0x2bea00dc01b0595 0x7f439e42d18b82) (w 0x169c64842fd8aa6 0xefe34989ae86f7 0xdea00dc01b1425 0x26644d7437b8d26)) (q (w 0x2c2c3fc86551396 0x3041a185a70d1e 0x11de13f820687a3 0x2414476847514b5) (w 0x269c23c89e8891f 0x237c40587790d76 0x124634c88a70eaa 0x273c4f484790d75)))) (q (q (q (w 0x7c42478779134e 0xa7402b896f148a 0x16ac2d3894f1306 0xbd446888ed0922) (w 0x24d4422868f05f2 0x1a646da801b12be 0x21c40ab86b5120a 0x11d443a447993d6)) (q (w 0xbe417a88d111da 0x257c49a884508f2 0x1ad44f588711b6a 0x11d60ab89050d32) (w 0xde405183fb0c25 0x298c172858b17de 0x72c4ee87cd139e 0x2c2c3f687ef003a))) (q (q (w 0x169c2a2868f15de 0x5a1fdc2ad067a 0xd5c4e38cf119de 0x272c4e781d51126) (w 0x2c2c3fc87ef0172 0x257c49a88450d1e 0x21c4023833d0036 0xab40ab86b5075e)) (q (w 0x6cc04489a288f3 0x5fc4e3816f077a 0x21144db878f1266 0xebc00d823712be) (w 0x55c19e89eb10e2 0xde415682e502ce 0x24ca0d9c1f114c6 0x24dc044808702de))))) (q (q (q (q (w 0x28c0d98bf5003a 0x298c172816706f2 0xfec0ff82ad067a 0x11c36a898303e2) (w 0x55c1d789eb10e2 0x59e05c8845126a 0xa8c4978179010d 0x273c0ea8893138e)) (q (w 0x2e40b38779134e 0x7fc19e801b12be 0xbd447681f107f6 0x27ac43880470daa) (w 0x211449a8157075e 0x59e4c185ad129e 0xb9407186e50bad 0x59c16a876b13ba))) (q (q (w 0x1bdc23c85ad129e 0xbf42a589d903fe 0x83c10883fb0b6e 0xcf449a884503e2) (w 0xebc02386af0daa 0x23b4156815708ea 0x27ac438898305ea 0x85402b894e82cf)) (q (w 0x1220d9c5a50b5a 0xa3431e8087138e 0x18c62e82151a3e 0xd5c67880170096) (w 0x273c0ea889303ae 0x1fe43f780b91396 0x59c0d9868f1616 0x11d44af8935108a)))) (q (q (q (w 0x11c19e801b053a 0x23b41568157075e 0x27ac438898305ea 0x274401f82e282cf) (w 0x2c2c3f687f913ba 0xfe156868f15de 0x1de44d389cf03a9 0x7c41518a631126)) (q (w 0xfc2d681b3129e 0x21140b3836f133e 0xa7423a895f126a 0xebc023833d0036) (w 0x260c17a88ed02ae 0x175a0b3c9eb10e2 0x71c1058aef0ada 0x260c17a88ed02ce))) (q (q (w 0x21c40238157067a 0x33c20b3c3af13d6 0x6ce1ab892b133e 0x536066814d1b51) (w 0x6cc00b41d5867a 0x23b40ea889303ae 0x25bc5b983e305ea 0x16fc14185f907a6)) (q (w 0x55c023816703c6 0x11d44f58871075e 0x21c4165801b053a 0x1fec0a9401793d6) (w 0xbec48e401b8b2e 0xc1200bca13002e 0xcf42484047825a 0x55e122828e825b)))))) (q (q (q (q (q (w 0x65c0d2880718a5 0xa3c12a4167869a 0xcb464e4197869a 0x82e4b1841883ab) (w 0x83e22284490b11 0x14b2108c4a512b1 0x116c37e87af1322 0x259454c888a848b)) (q (w 0x256441c833d0676 0xa0c17d89148507 0x101c1f7824512d2 0x9162df805708b6) (w 0x21a41228189128d 0x12844ac41898422 0x624147c0170507 0x84610888688313))) (q (q (w 0x251c1478245848a 0x1fb43e6820f0b56 0xd144fe41898312 0x83c3e689f48597) (w 0x6260c489610b4e 0x251c107c4a312b1 0x15144b0824505cb 0x30b20c4c28f0312)) (q (w 0x17ac00285fb0016 0x21a402b88b7177a 0x6242db859d094a 0x251c4ac89690df6) (w 0xfc42c14005841e 0x40400042458b66 0x84417d8915000a 0x2c1fb4005851e)))) (q (q (q (w 0x1342108c0150026 0x125c4ae83f11036 0x21a44c8844b09c6 0x331c3448959094a) (w 0xfd410789470b3a 0x2562107c0050312 0x11164b483fb9072 0x16d44558339041e)) (q (w 0x1112107c189000a 0x22ac19c820f0df6 0xa3c0c480050b6a 0xbec4344005922a) (w 0x160028959094a 0x83e37c87031421 0x2f4206ac5b901a9 0x6a400b428f887e))) (q (q (w 0x111638080168353 0x5a224c703002d 0x13b400b444b8e0e 0x69e0d3801688eb) (w 0x5a0d1c1a3002d 0x114c00b44798dfa 0x123e274801688a7 0x5a248c4eb002d)) (q (w 0x142c00b445788ae 0x13a6283801689a3 0x5a275c509002d 0x143400b44ed8a1e) (w 0x141e294801689eb 0x5a284c52b002d 0x117400b445b88b6 0x142e29a801688bb))))) (q (q (q (q (w 0x5a286c52f002d 0x6b400b446188c2 0x138e2718016835b 0x5a272c4e5002d) (w 0x67400b45058a0a 0x66e0cd8016833b 0x5a0ccc199002d 0x6ac00b41af835e)) (q (w 0x143e2a080168357 0x5a292c537002d 0x14f400b45298a76 0x14b629c80168a57) (w 0x145a00bc53f002d 0x146c27845178a36 0x13ce28d84f289e3 0x83a28dc51b0e11))) (q (q (w 0x16fc47c420f8e0a 0x14d637f897c8a5f 0x140229bc3390cb1 0x1f41e3445588aa) (w 0xcae195837480fb 0x270a1bac03b1a4d 0x1a7c13543c7875e 0x14061a3874c84d7)) (q (w 0x13da29cc6931921 0x6b428744f7865a 0x14f630d864c8a77 0x84229fc0870526) (w 0x14a426186a51b72 0x130e1af87230a1e 0x8422a0c4d10dd9 0x130c24784e3109e)))) (q (q (q (w 0x125c43482b7035a 0x1c41418959094a 0x1044205807700ea 0x1c1400288c90826) (w 0x155627182108987 0x319a2b3c6cd18ee 0x15b63538211091e 0x125c15b83f11159)) (q (w 0x1dc03a80710cea 0x160e20984110816 0x1bb410884a109d1 0x1be42a5809d0bf6) (w 0x25644b486a30986 0x1014219800a8b13 0x168c2c44597880e 0x25a44ac85830cfe))) (q (q (w 0x14441f082108b13 0xfc4244881b080a 0xfdc0268497056e 0x160c2c482c30582) (w 0x102c03b807500e2 0x21a44b484130822 0x912108c959094a 0x1f72160c55303fa)) (q (w 0x211c15b81dd0f36 0x125c43483f51602 0x1d403884a50002 0x104c208840b00ee) (w 0x8444ac84c3122a 0x257424b895883bb 0x772161c5b30423 0x23220eec2c30b3a)))))))) (q (q (q (q (q (q (w 0x1617281dd000a 0x193a0eec4a510d1 0x312c2b342c388b6 0x624464835f0cfe) (w 0xf861418705000a 0x15b21fbc48f0d9d 0x23241af83e10d4a 0xa0c38280050312)) (q (w 0xa0c247855487c3 0x149422d82e4880b 0x23f2261c2831676 0xfec19283290e76) (w 0x22ac26184d112d2 0x624464867f15be 0xf8448a8211000a 0x2e82261c2831676))) (q (q (w 0x25a42a9c68509a2 0x17ac365832507f6 0x2cec26184050d4a 0x140c488c90cfe) (w 0xf8448a82830422 0x14a404d8524800b 0xf8623089928137 0x166a202c1e51379)) (q (w 0x112a106c64d041a 0x15564ac84c38942 0x22ac47e89c11115 0xcb41a185bd1192) (w 0xfec000833d0682 0x1294002896512d2 0x24544ac84a3128e 0x256425084790aaa)))) (q (q (q (w 0x101c250845c800b 0x225c079808719c2 0x101a1fdc3f112b2 0x13d40438ce108ba) (w 0x1c3413f83fb0506 0x167c1f8862107ea 0xb944ac81dd0422 0xfc422d840083bb)) (q (w 0xa0e1f884008423 0x125c2508211056d 0x102c03b807500e2 0x16744ac84130822) (w 0xb9622785248423 0x1c9a1fdc4d10a49 0x143c322864f09ea 0x308c21c843b0a4a))) (q (q (w 0x167422d8211080e 0x128c15b894707e2 0x1d403884970942 0x104c208840b00ee) (w 0x160ee800512b2 0x5a038c45b002d 0x36a03ac45d035e 0x129443480050312)) (q (w 0x1344244400592b2 0x36e2df8bb480ef 0x17ba0c4c77704bd 0x2c0fd41dd80be) (w 0x7ee48b8013002a 0x215a108c66f1791 0x26a415bc88f1576 0x143a205cc21015e))))) (q (q (q (q (w 0x1c141fb441182fe 0x104e10786ce87ef 0x19bc2df8c0f0872 0x16fc2b9443b8bea) (w 0x19f400980150fba 0x84435386a50cde 0x80448845558bea 0xa945848c0e8acf)) (q (w 0x1b042fa866f0b7e 0x143a21dc5550876 0x31c447455588ae 0x2a5a063cc2110ae) (w 0x24042b6c83903c6 0x1a3c2d5894a8b07 0x20e44d387ef09f2 0x19f42c1832715ba))) (q (q (w 0x8440e386a90cde 0x1a9435381fb0bea 0x1c522c4c73f059a 0x143d1459b800a) (w 0x175e00287208b47 0x1e9a309c0050e31 0x143d24621800a 0x106600284188cb3)) (q (w 0x2b5a335c0051449 0x143a446c1800a 0xec600283b08dcb 0xf5237dc005165d) (w 0x141ec43d5800a 0x1bf60028b6e87b3 0x612380c0051a11 0x146944185800a)))) (q (q (q (w 0x196e002865a8e07 0x3052383c0051345 0x142404709800a 0x1c560028b928903) (w 0x271238cc0051b2d 0x146a84721800a 0x136600284d88e4f 0x1f2227bc00509ed)) (q (w 0x14226473b800a 0x1d2600288da889b 0x1d523a6c0051029 0x14453474f800a) (w 0x1e8e00289988eab 0xf421c4c0050711 0x1401f43d1800a 0x4b6002812c807f))) (q (q (w 0x2e8a002c0050415 0x1b6c1da84b70b9a 0x1e3c18183050dba 0x26dc4968781143a) (w 0xc9c56e88390ed6 0x71c2c182af06ee 0x1aa43488589059a 0x1a9c0fd84290422)) (q (w 0x2332105c73f0d4a 0x1aa410581e50ada 0x82e39f843b0422 0x19bc33e84f9169d) (w 0x1a9c39f81fb0bea 0x10ec10589190d4a 0x846387859a8417 0x1ddc1da84ed1759)))))) (q (q (q (q (w 0x1b2a214c479050a 0x1e642d1443b9692 0x16dc36244b787b6 0x1062dc804089f3) (w 0x112c0d7819d0a7d 0x101c5aa8c228a7f 0xfc429f82830a1e 0x14fa2b6c45b0b3a)) (q (w 0xcf441c458388b6 0x233439988ae8b13 0x200a362c33d0682 0x123c0fd47a589c6) (w 0x47400d47a789c6 0x584383401b8d66 0xed41db809104ce 0x205634989d10f93))) (q (q (w 0x206e21785c70831 0xed404882670e0d 0x32340b1880b13a2 0x1b5c257881b09fe) (w 0xcf4349883d125a 0x1b5e3f18dcc82c7 0x191c474851b08b6 0x2ccc14e837d0c92)) (q (w 0xefc3ff85a5143a 0xebc35a86d5191a 0x21b2422c5f9067a 0x33fc60888478fc6) (w 0x1fac129866f0cbe 0x75c5ba80891006 0xe0447489010bae 0xdbc1be837706fe)))) (q (w 0x99c1454869907a 0x27441db83b50122 0x1da443486dd102e 0x133c3e987d5111e) (w 0x171c40d85e7095a 0x13240b18845085e 0x182c3498237125a 0xb1c557067a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125352848924696),(1,14942159955973048942596),(2,18112881600839644942529369742768226310),(5,128657491853445),(6,468407350286786580),(7,11363649242107861999621),(9,128657491853459),(10,128657491853475),(11,1153043564357484640),(13,66499000599488435621961876),(17,129659803073003585993244677),(19,547231461933678811951114969221),(26,83571407069208),(30,1612345848116297735),(31,257511477845738724308579426310),(32,9445791439210440949862),(33,100067035111527),(34,4612149944718035689517),(35,6368978701026023118460197177368597),(36,7674638256168252833925),(39,14362935380),(44,563006585048571949),(46,1144042962843959422),(55,140202900643942),(56,1153043563887722592),(58,9445732875370438467680),(59,9408947481311798935648),(60,73753182904656193365049544),(61,1126030764498788522),(62,936859234150260876),(64,15638241382),(65,13423403111),(67,11678236816),(69,1135009372222005309),(75,77379812776014148785176721),(76,9076847527444163739798),(77,1153043565162668128),(78,633902378359595186579071369408),(87,25234210844),(89,995364242830393397),(95,1387155418501259283),(99,85772107948053),(101,314467297753778837210207068185),(103,11363577188362316259333),(104,1703885825068828578298268649308164),(106,9445872505653202387046),(107,9371761230047985442942),(109,125906229502115),(110,119989614136321549866778630),(111,810733155279609988),(114,125909316288644),(115,945854502255884574697599221862),(116,11437373174605591011353),(117,10256777031044749778962),(118,212945636025510547506212257796),(119,53199119357137852752724021),(124,65969186582495076837594343561932980230),(125,968374536876777616),(126,100065961246871),(127,963870386419851410),(129,633902378359392499852666716262),(135,8560081975006121369749),(146,71333560148281487013421189),(150,309515839865008225913460400134),(151,124524045456307010006327346),(153,125357748199527),(154,7121285480700766822549),(157,1071984267951890534),(158,121506639339669),(159,66498963701488990584733843),(161,4462595634781988683334969405374588),(166,309510702004061840584061919261),(171,7121285482900595450013),(173,8670816494189718904986),(176,1720444884831445023),(177,4645100164877832227392630892798005),(179,58337570657902331346264204),(182,7084410014100092207265),(184,13134568225872584286281),(194,933445176594915115363383812102),(196,8707709974639616966796),(200,4612235504314862706717),(201,1044961021390299300),(202,9335119974269178839068),(203,58337570657905630082474124),(204,88521357631584),(205,88521357598816),(206,106113677910112),(209,88521223381088),(210,106114550341789),(211,88521223315552),(212,106113677893728),(213,88520954880096),(214,106113677860960),(215,106113677795424),(217,631420753558776215540413472915),(222,85772175065116),(223,5071181815188910778404036479852698),(224,619040748739955635969471078554),(225,11806488200064943972400),(226,1017916331868324003),(234,11806479192865622122544),(235,102815948365981),(238,7121303502796663005325),(250,1069650319314744444029944447036),(251,1324087980348203042),(252,1324114368627269666),(253,9335106463470297022591),(254,11208515686),(255,11745419366),(256,12282290278),(257,8052879221495280024446808461721604),(258,100617059360870),(259,819750800901554279),(261,16980599013),(262,77380034150464828975685734),(263,2105597),(264,163421989087109479419942584324),(268,94905362591999278646140963),(270,33551602663442039735410722),(274,8671001142324062691491),(276,14020097521897922011165),(280,567045151469744803127403757722),(281,1067479020399337619),(282,1711436583985127484),(287,38388006882157006946795552),(288,10268344372),(289,10268098567),(290,8560307181928007909478),(292,8117436689976502100125),(293,4612140932570844381229),(295,19647332235249081842450464),(296,1148556454987833369),(297,75868212671551152474792084),(301,584366036150313937223810293917),(302,117661166649429),(309,115464000900465517767573551),(310,14020088496555383291949),(314,77380624464303882124263527),(315,1135009372758876221),(318,14020088492707092594733),(321,8560257638483816382566),(326,6936818041063988297868),(327,1044961022464073892),(328,9445881513402212671661),(329,12953460894),(335,8707732492637753811089),(337,905318643394617489),(340,1153051260469248145),(347,93093044179057576098807836),(349,9002857884217955950740),(350,85232590962505042110939163),(352,1044953324540158054),(353,9445795942808189010016),(357,11363649242107862163485),(360,9003042556543233196165),(363,1144045712696524903),(364,2109620692288900978903601092263956),(370,77379369959574740334288992),(372,61964385046268110909448325),(377,131403183644834),(382,17114095718),(395,14020088505352013127709),(396,855787295844155546),(399,9445881511200907837542),(405,1441187618846138397),(408,7084387492801674715164),(442,19949268479188367631859716),(445,4686036001307274739757),(451,75566534551416262752616611),(452,141574580498242929293890299990562004140038),(456,77380661420835825108852808),(464,9445777926760882086064),(467,1144019871287689398),(468,105563317510208),(472,63140865341164277717481730080164151302),(473,1148557008570073190),(476,14362935381),(477,122606016749714),(479,572025879401398332),(482,179226167279687),(483,7121222423156741546037),(484,1603340847951945795),(485,108312768168068),(486,109412279795844),(487,116009349562500),(488,2535556246632363799580266736066566),(490,262473817026188621641226010630),(492,980563363679120080605477879868),(493,11953868503918762827780),(494,139103590326374),(496,1148532816898154592),(499,112163609419908),(500,626471412913588989919833129092),(501,15302434957),(502,1148557009039655014),(503,14362927207),(504,118210990497894),(505,14362935495),(506,15369789542),(507,9335115463521987952736),(509,9445881504604979069024),(513,1031438677367636101),(514,1099007517265797301),(517,5756068731129646432277),(520,1153042464845332513),(521,139104060407996),(522,11806479192865353621549),(524,32947139744651717296799788),(525,112710814679172),(528,120407396073604),(529,129203489095812),(531,340323245631296215656538201988285179773090),(532,792358702945091219879316955196),(534,269896318663066720822047588356),(536,3800484175735572308004),(541,633902378470293665419838079164),(542,1062975419631042693),(545,77380587633871627247689901),(546,141304358510688),(547,65969186582489334403057685925934080006),(548,17249050720),(549,17248559200),(550,4237560836368202573108849644834255883902959620),(551,122607426191521),(552,1144045712361414830),(553,114912724066400),(554,1153052361860161737),(555,14027432032),(556,1153052360249286801),(557,14027399264),(558,114912455172192),(560,14026940512),(561,9298154421375527026716),(562,77380587638362029581074456),(563,3800484178484217094164),(564,15052948535398095282194),(567,9224371956933029175443),(569,109963377287222),(570,139103053258848),(571,1076460377708183655),(572,17249067104),(574,1148557007965757597),(576,53171067177946840272970477710533132294),(577,15772442726),(579,9076784490794282647705),(581,122060220711062),(583,139103053652064),(584,121509793472608),(585,2398355985748178935833),(600,15385134050510616879154),(603,262470492258837264976979705860),(608,109964048474176),(609,17248559189),(616,140202699579488),(620,7646777925233833330148119180083206),(625,139103053766752),(626,121510732996704),(628,140202699612256),(629,122610244640864),(630,140202699120736),(632,1135028616763637857),(633,995415378107793505),(634,122609976205408),(635,309516444291011034281410691078),(636,1153061709118423142),(639,37783433354935644885319712),(640,4686036000205548462125),(641,12913153249393756520478),(642,122610245099616),(643,122610379268192),(644,122610378874976),(645,141301271240800),(646,122609573568608),(647,1153042464845856864),(650,1139540463868788838),(651,1144036915529629793),(652,1144036915530088606),(653,1157564759123951713),(658,1153043565163184224),(660,1153043565162791008),(661,9445732885816805687392),(662,999920077515260000),(663,15369535661),(664,1148557008972873936),(665,12214337590),(666,140202632290479),(667,11363649248705267540013),(668,4686036001857030553645),(669,9445723872019474489440),(670,9445777915213862264934),(671,8560226105037402456160),(672,77380661420849021799030880),(673,9408965512751597469840),(675,139103590326435),(677,17114718310),(680,9076870068534930620518),(681,1153061708111732832),(682,1153042464644530272),(684,1148557008972677321),(691,1108016365586276454),(692,881506399096678750456002289700),(694,77379665139018312492826720),(695,77380661420849018376011920),(699,13423018069),(702,1062977070777794724),(703,1144045712696664167),(705,8560194579840010862688),(707,17046683745),(708,572025877857574965),(710,67405694964184562686656652),(712,1148553159608295574),(713,9408979025752925634733),(714,131404995551334),(715,70730720718601240926290053),(716,9076870068534930358374),(717,1783450743219552262),(718,15638012006),(719,128108474212454),(720,1071974922304405606),(721,1783483732595408962),(724,6899861499772402901137),(728,1908838),(729,16577650790),(730,139103590260838),(731,17114783846),(732,16040943718),(733,968384433957838950),(741,9408965507256858460330),(744,810733699196231725),(745,1031434278448504934),(746,1153060609606852828),(747,1751925545827958790),(759,106115691405456),(760,1148545463496261734),(768,9335178527111715979421),(769,810742501396193341),(774,19647332235249081842401302),(775,14093884496543895527471),(776,1648378493627318318),(777,1841997538375368710),(778,140203773485158),(781,16040452198),(782,968389382095683686),(784,1837526928123854914),(785,1031440325292630162),(786,9445881518899972260015),(787,9445881521096176820326),(788,900808995714924616),(799,1450142),(801,940942028866989159237881798692),(809,140204712960220),(812,262472305979671137239836409884),(813,4237577169921632248848063414657918930960883718),(821,262470491963644309505084358662),(829,74357940975877835846017202),(833,9445881498006969516134),(836,1148545463496335462),(837,1153061708111528038),(845,1022576860345975360118189383733),(846,1144045712696500327),(864,14610393299268996825094),(866,8449171791793126645821),(871,1153060608667254972),(872,9335151509363249078453),(873,93394131665626430660116500),(875,13423272020),(882,28683330126454147471867255597749883952221590355986),(889,1153061708313116862),(890,7674638256168789745804),(893,7708078258234492957876059268947974),(894,237698391407338813264566026246),(896,14610114065644726231046),(897,53171067103669531147628411159362863110),(899,1807988108997664309254),(900,63140865323836139518937934852383817734),(901,247607956756579826726766428164),(902,8781695138458540515430),(903,14647012050793696116740),(904,1245281),(905,4612122903329330618397),(906,14610114065644726198278),(907,15089733908562725355524),(908,63140905975317195086882768413532725276),(909,139105066270805),(910,1148549311250399316),(911,486445391383273517),(912,262470491963644302907209203716),(913,9445872513898734166197),(914,3547417),(915,15053106174029839482925),(916,130307497607301),(917,1153047412648313005),(918,9003069581441411424420),(919,1067472972145860741),(920,77380587633871623086645332),(921,125906229502054),(922,16443105382),(923,581897711858115769205664219282),(924,1139539913710534820),(925,119697676230340994650308653),(926,140202900504678),(927,16980598910),(928,3186971),(929,905311496300576916),(931,1139544861512597606),(932,7708108024709140407901392850051078),(933,3547421),(934,4649878258107266959439233282716952111941304326),(935,767560607052231791949409345542),(936,11806353092075317469213),(937,108312365498509),(938,1072092950022066122254306435078),(939,3252519),(941,7121285480700766822554),(942,89070240825369),(943,1387164214527172653),(944,933445177628094913627862581308),(945,9445804950007443751057),(946,11806208973589176516637),(947,75564874330933331781591194),(950,4686036000204541804589),(951,1153061708313092311),(953,5192928283521803768455752859795631),(954,1044961022799421613),(955,11879686302),(957,3449143),(958,1720444884026351671),(959,3547447),(960,3383611),(961,3416379),(963,3547451),(964,1053962173263740972),(969,468410099401359392),(970,37782916828106973583417380),(971,207996898847158477818741964804),(972,3252549),(973,9076766468696171503718),(974,3252551),(975,10293580449398241935364),(976,63478344428853673239700496770534850605),(977,51177813408821173941998197388181970950),(978,9335106465119563677780),(979,9335106465118758625376),(980,3252585),(981,1144003375592931454),(982,1860053722890649650),(983,1153061707910348975),(986,141304223744096),(987,1396207697866973237),(989,1711436585125765173),(990,1053967671761666148),(992,3514721),(993,1053962173263609884),(994,1108007568553484435),(995,3449189),(996,63477127484276547777147238691190964230),(998,3383655),(999,1387141674135920659),(1000,963859390498111574),(1003,792376530320781445275872280607),(1005,881506399244266231986502672420),(1006,108312969625746),(1007,7932820615056929751176),(1008,89070240825428),(1009,1638425),(1010,810737003167514676),(1011,864780198695960640),(1012,8449514112650317242516),(1013,9224214310602019152016),(1016,9445881512850846253229),(1017,1134996176338190460),(1018,140204712640614),(1021,75564800543957035869487248),(1022,4503237213223493965460985716383892),(1024,77380661362296176107815099),(1025,128657491853396),(1027,106114751766686),(1030,8449410519962276364451),(1031,93394020850040255082283034),(1034,71952213466801719564840004401938923526),(1037,33551713334925124348428332),(1039,8043699253277296517204),(1041,8154447272264659714180),(1043,1396149973036736534),(1045,9003074083389892231270),(1046,9003074083390160969830),(1048,968384433085374566),(1049,65969186582499912540895320075426480134),(1051,140203102093414),(1052,69824693149756),(1053,7416383839136856023180),(1055,120409074065540),(1056,66498041364285305107202188),(1057,1153061709117907046),(1059,13423018068),(1060,1099008066819752038),(1061,999917328870736022),(1062,1108014716520022118),(1063,129207046316134),(1064,77380661420824278626320486),(1066,129205167038566),(1074,14362935448),(1077,1139548708125474840),(1091,8191345281055680061597),(1094,1950114167948484653),(1122,65893984296366659362726035),(1125,1053962173263806516),(1130,9445881513400602271846),(1136,720660062145798165),(1138,11806353092075653038109),(1139,9003074085041038983270),(1144,940942028866989159238418833453),(1151,77380587606836832188710956),(1155,1153052362329661542),(1156,9408902456309097799782),(1157,1711436585126076507),(1160,1108016365586137190),(1163,1053962173263904832),(1168,1139536613497962598),(1172,1148557009576886492),(1173,71333523232275341860118673),(1177,93697912953314442981335090),(1180,125907370434662),(1181,9445876990557373472871),(1182,139102986444973),(1184,9445881518347062304912),(1186,837764099160416317),(1188,139103590695093),(1193,1108016365787439206),(1197,1387177408666705956),(1203,1135035763589218428),(1205,628940037776913478527738871934),(1209,8781695136259517259878),(1218,89070643593348),(1221,11363757329598631878676),(1225,140200686117008),(1227,14362091604),(1229,14362935393),(1230,11806208975238779346969),(1231,140200551866512),(1232,584365431650461100515561529484),(1234,140200551833744),(1235,3416373),(1237,1697925787183579228),(1238,3121256),(1239,563017030879215676),(1240,563009334029066299),(1241,1711436585125773371),(1242,12819243169),(1243,3449141),(1244,8560194562796574277764),(1245,117661166641224),(1246,1099007517265797284),(1247,1108007019066613958),(1251,95668317429913),(1252,13422567496),(1253,3547445),(1254,75565907353110007013286051),(1255,3416445),(1256,3547457),(1257,1387141674270367764),(1259,3481957),(1260,1153061709118160998),(1261,1697892797807820832),(1262,3383607),(1263,9445872513899741094076),(1264,11363649242107526488084),(1265,75564985015906321535549584),(1266,75566940623001157109244051),(1267,5192881236963685159697925245632685),(1271,1603340847884836900),(1272,77380661420849021664624742),(1273,140203101831270),(1275,77379812740001846789742768),(1278,11363649245956354228269),(1279,11363757354887399489581),(1283,1720497661725851710),(1287,109962706198572),(1292,3449209),(1293,463042169349179571497212215443),(1294,3383679),(1296,38385793097221178323738662),(1297,37782916774043986845630496),(1301,1153052362061512897),(1302,134702322122836),(1303,1049449226176331828),(1310,25233776741),(1311,98966314680372),(1312,10268180532),(1313,4685765761137155276832),(1314,8449514106052710547592),(1315,77380661326206349078790172),(1316,11878793260),(1320,15301640289),(1322,12080390196),(1323,3416421),(1329,1396149973036736550),(1332,1387138925356941332),(1334,8560081979953923776648),(1335,9408965512754617630815),(1337,141304223498324),(1338,1711436584052023349),(1339,14020097521898190503981),(1340,19647258416743740181053460),(1342,9445881522748867313884),(1352,1135006073687121981),(1355,837768498280669245),(1360,9445872510600199233693),(1366,9371810715761507786807),(1374,1062977070777671843),(1377,1711436584052031539),(1379,11437481259347111985199),(1380,94905362591999278646181930),(1381,74357571982443518782259332),(1385,1711437685778645052),(1386,11363577188362316185625),(1389,1139541013557887020),(1390,1387144423317872676),(1393,139104126533676),(1395,10469777436),(1398,4685765761137155219481),(1399,468407350286786596),(1400,1711436585126092860),(1401,940942028867007175288410308644),(1402,16577388646),(1404,11806488200064876650521),(1406,19647258416744840498020384),(1407,71334187369106840803901597),(1408,1139536614974365860),(1409,1130533264211648676),(1410,139648245415990),(1411,139650124464213),(1413,468407350152544276),(1414,11806208973589176360985),(1415,11363757329598632009764),(1416,1153061708850094270),(1419,519972560624343503476501620839113801875486),(1420,1711436585125814331),(1421,1396146124611698710),(1422,1387144423317872660),(1423,9002853380617992962196),(1425,9372081002112122069045),(1426,1135012669683114037),(1428,1153060609405452493),(1432,66497856833785376866992273),(1433,1720444885033271358),(1434,1031415034176110676),(1435,1950094376739184676),(1436,9335115478367811158149),(1438,1135012670756855861),(1441,11806208974139200626713),(1442,10883876259756947587076),(1443,507612242114560930430376452229),(1447,109964048375872),(1448,109961364021272),(1449,9076798001593969991833),(1450,1044956623343788230),(1451,11806353092076257058845),(1453,1135028616763637789),(1456,11806353092076257107997),(1457,117659287593004),(1459,94905178138070439944429594),(1461,1711437685778513980),(1464,8670825501388973645981),(1466,8670825501389309190301),(1468,94568201232428),(1469,9445881513400602067119),(1470,11363577188362718978073),(1472,9445881518899032973502),(1473,14362542165),(1474,1139541008322428956),(1476,1139541012483932224),(1477,6899897530218219479124),(1479,9335038892430503157900),(1480,1049464620950528132),(1484,1157550457016320096),(1486,1135012671696379957),(1488,1153061708850094302),(1491,815240603533221972),(1493,1720506457818873950),(1495,77380034168492421826535621),(1499,14093884498192558989367),(1500,130306759041148),(1505,9224227824150619857043),(1506,11806353092076122857503),(1507,1715938534814793778),(1508,139103590695076),(1510,2398355982999265452057),(1513,1153060608398893244),(1514,125359158239364),(1516,923341289315139741),(1518,11806479192865823391789),(1519,13135149241901763043426),(1520,38388006945207401595723808),(1521,1711436583984922653),(1525,9445872510597984395348),(1527,1711436585059000380),(1528,1711436584387829820),(1529,38387896057571878182969366),(1530,1387141674270367780),(1531,1711436585058664493),(1533,1153052360450842800),(1536,9445872513899338367164),(1537,13423386765),(1539,5132053815495885240754276031299717),(1544,1099004218328064201),(1548,9445872510601272975533),(1552,83566440718357),(1553,125358017388681),(1559,14020097521898190544941),(1561,9445777915215808602288),(1562,982944340424173133789904551940),(1563,56825417187140972093513861),(1566,122060220711091),(1568,1112518865903722660),(1569,130307497607292),(1570,1112518866104737967),(1571,14020088501504527933500),(1576,8080529691580627828893),(1578,12215058486),(1579,12214607926),(1580,8449451058406706356308),(1582,8707709976289488380037),(1583,1148547112495489214),(1584,1153060608600146108),(1585,1153027620231151776),(1589,1153052362061488304),(1591,8707894647516260761732),(1593,15385147558008749203476),(1594,1396185707433091110),(1595,9445872513900344877244),(1596,2398315446753187569689),(1597,9335052420825262547101),(1601,14020088505351476314141),(1603,995401079154278453),(1606,14020097521898660306997),(1607,7748747065010334141907482415120414),(1609,1031427131153162388),(1610,1098981125563719828),(1612,1139541562978074800),(1613,8117382639083049926789),(1614,11806208974139200823344),(1615,11806208973589176516653),(1616,11806488200064876847136),(1619,1603406818917769252),(1621,9372080991117005791285),(1625,9335106465119564177492),(1627,1139532208202743836),(1630,1053962173263970376),(1631,9408870912414303567956),(1633,633896635297698073307457527966),(1637,1053962173935091798),(1639,9408979025752925896892),(1640,66800715545551981398753420),(1641,864793388674162741),(1642,1135012664851275829),(1644,9445881518898898723006),(1649,1703885825068828591810717000187908),(1652,1053962173263577112),(1653,1441256888481579040),(1654,1148548761561784510),(1659,1139539363417530501),(1660,968376734759198867),(1662,69218567076679453313663109),(1663,729669461565677652),(1664,9297888682611179692156),(1666,76472122102460217629507717),(1667,6383303118964600709204),(1669,1153060608197222573),(1671,9335038892430503157908),(1676,14362091606),(1677,9335178535359664062652),(1679,56826413320329801267052684),(1688,13490503825),(1690,1053962173263970501),(1691,12885696576),(1695,1703885830812074789711195846787076),(1698,1148557009576755388),(1700,9371810785588483047585),(1702,138552827412565),(1703,11363577188362450542621),(1706,8043699253277296402579),(1707,139104127500332),(1709,1139541012484030548),(1711,572008833682432038),(1712,999917328065093785),(1714,1153060607593128093),(1718,4686035998006323953693),(1719,11806479210458210877469),(1721,14647102120587623063570),(1723,1112518865903722669),(1726,11363649259700249575429),(1727,9224484556820459643050),(1735,8080529691580627656851),(1736,14361985097),(1738,1324114368627302439),(1740,1139514622123278364),(1741,1139548708125507612),(1748,11363577191111229612061),(1750,1153060609203855533),(1759,1387190602873364533),(1761,940928126220009526366367571990),(1763,15302459492),(1764,138551887888469),(1765,109961431023670),(1771,10268344374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd4145c0f3010d 0x21b4424896d0222 0x16ac24e80330052 0x11844a583e70fc6) (w 0x10cc28d845b0a16 0xa740f186490c8e 0x286434785a50a5e 0x17e40b18b6b100a)) (q (w 0xebc30586b50daa 0x8044744163867a 0x1a3c1be85a70b42 0x287450c896d102a) (w 0x202c40287e3093e 0x182c41e8b6b0ffe 0x133e0008971067a 0x213c2ff85051005))) (q (q (w 0x116c4b6864912e6 0x252c14e84a9093e 0x182c2d285ad0b4e 0x142e0b1800112e2) (w 0x199c05580990c91 0x1fac3ae845704a6 0x12b40448c5d1006 0xd5c0eb8b75058a)) (q (w 0x240414e86590d82 0x1d34419888f11d2 0x1e8c1b7837d06ee 0x28744e588150f9e) (w 0x17843f687f90fde 0xefc34785db0bba 0x426784c90a16 0x24b419e816312e2)))) (q (q (q (w 0x2663058237107a 0x54c0ac811b1a0d 0x1cbc09240ab83ae 0x1f8464d816905d2) (w 0x2e9c00d80ab027e 0x24040eb8125857e 0xd0c19688cd111e 0xc9435a891919aa)) (q (w 0x75c1ab8124827f 0x58e57a8566824b 0xacc3d680a705a9 0x15aa053c0dd0aba) (w 0x26dc4eb880515e2 0x1d9a129cbf50ee2 0x1ddc1cf86f702ea 0x17a42fb880285d3))) (q (q (w 0x1bac31f864c899f 0x6ac00b450b89da 0x21c395825110da 0x8522b3c45b0c7e) (w 0x134437845a180aa 0x170c16146678d0a 0x24644d889008587 0x11843798993133e)) (q (w 0x13da397c4790c5e 0x27440ea83b70122 0xad434783710ff2 0x192c2ff880283ab) (w 0x14d4274850d0fe2 0x112c0ce80870c3e 0x17b440144f78542 0x8846bf450d8bfe))))) (q (q (q (q (w 0x115c40186ab0c4a 0x14d4274850d0c96 0x886150844b0c3e 0x13b422584f7002d) (w 0x13de4c98221010e 0x252c35686671b21 0x317c22b845b1006 0x264c110808709da)) (q (w 0x5a110c4f70896 0x1d360d784f78896 0x192a3aecba11005 0x2fac447476788c2) (w 0x1f5623080168ed3 0x200c30c85eb0c8d 0x1fc622b8461010e 0x2c3a40ac45b080d))) (q (q (w 0x1be44ba4845839e 0x21c625484e490d3 0x53c43ac711034d 0xd04457832500be) (w 0x53c05b8d069117 0x222c04387fb02ee 0x197c0eb8321043e 0xd0445782bb0cc6)) (q (w 0xcf446682bf064a 0x95205bc32d1202 0x5043f081e90eee 0x2dc18981730236) (w 0x240446681d7024a 0xd04196833d115e 0x28b415d40b7864a 0xaee107873082e7)))) (q (q (q (w 0xebc1d386a30b25 0x23344ba8a2d05da 0xebc4808cd3065a 0x1aa415d43a7864a) (w 0x40443a8b8e8e63 0x181c277841290eb 0x19f400088751006 0xc941d78cd50e62)) (q (w 0x2332209c05f12ee 0x21c209860785da 0xb141cd839702b6 0xe5e1d383250732) (w 0x2de19280b702e5 0x267c02f819f029d 0x2dc080800112ee 0xc9415f8c59174e))) (q (q (w 0x200a05bc3a703ae 0x50c273817389de 0x199415d439982b6 0x5cc0aa42bb8d52) (w 0x11f46a44173971e 0xc8410f83af028a 0x11ba0a2c6a90576 0x1f84043881f02f6)) (q (w 0x18c0a4805f00ce 0xe6410f814502e6 0x1aa415d815b0642 0x2dc466833d19aa) (w 0xebc1d381d7072e 0xc9408d8bc3064a 0x31dc2f587a4816f 0x51653986cb0d9a)))))) (q (q (q (q (q (w 0x28744e887c90db5 0x246441e87ff1016 0x57415e41738d26 0x17243a083070606) (w 0x148c26f86590f62 0x57621788170f0e 0x5842e382670cd5 0xed4048815d0db6)) (q (w 0x1a4c41e892d076e 0x147432c415d885e 0x287459986db0b8e 0x1aec217815d0f16) (w 0x2464496817315a6 0xdf4249415d8d26 0xaf62fd8d5a8577 0x29e43f182850585))) (q (q (w 0x73c0c380c10952 0x1aa42ea89710002 0x1b3c19288cd06da 0xe5e11b8127075e) (w 0x115c50e8a070a49 0x40457c87110f16 0x82c35280011006 0x28b448086c906ee)) (q (w 0x25d415e86cf06aa 0xe9e10585d48733 0x41cc8aed1199 0x24043538691074e) (w 0x10421ccc9750d52 0x73c2548a4308ae 0xdac1b488af119a 0xaf43678399111e)))) (q (q (q (w 0x1a9435389011006 0xe9c00089710d52 0x116c208439992ea 0x12a44a58a430823) (w 0x240445784ab039e 0x44b8835b06d6 0xd64457436b874e 0x223c57683971202)) (q (w 0x1b2451688cd06d6 0x25d41d380010d9e 0x1414292436b8732 0x12a44b6845b072f) (w 0xaf41ccc49f0fc6 0x25d41d3800106d6 0x25d41e8888e86d7 0x24b41cc84e309ca))) (q (q (w 0x13a21e8c4a9107a 0x152c27c876f132e 0x40438844138d5a 0x116c14e872a88df) (w 0x11bc45784ab1296 0x25dc20983d112e2 0x25d4273836a87a3 0xddc576815d111e)) (q (w 0xc9c25683af07a2 0x324c05683ba82bb 0x7a42d443bb98b2 0x1d9a0f4c11b0fc2) (w 0x27446b784290a1a 0xf461a1868f0ff2 0x1b2c63b85f31005 0x252a214c975145a))))) (q (q (q (q (w 0x169c2d682e910a2 0x223c4b886af07a2 0x1ba4189891903d2 0x27341dd836f071e) (w 0x1abc214807f057e 0x207a03fc4c506a6 0xafc03f831b08b2 0x1fe26283530d5e)) (q (w 0x1840c4c50d0311 0x89c401821f010e 0xc7426281750636 0x7a61a986af057e) (w 0x48a174c6eb03be 0x2b609e80ad024a 0x87c18d865f1929 0x5d405682bf06a6))) (q (q (w 0x6bc1e04123898a 0x1aa4214413d900e 0x18721e8c35312ea 0x3f433187e31276) (w 0x77c3bb82ed05ba 0x408082bf06a6 0x21c09e891912ee 0x2b41dd83530246)) (q (w 0x5d426285170a32 0x1ddc2868256815b 0xd4c056831303be 0x7a2056c4c502ea) (w 0xba40ef807f133e 0x6bc043407f815a 0xbe438840ad833a 0x48e254800081fb)))) (q (q (q (w 0x23fa09ec7770c95 0x25d451683d10972 0x5d61a982ff046e 0x13ec2748b3312ed) (w 0x1fec22c880283d3 0x56c35782e909d2 0x3f415f835300fe 0xba411f897685d3)) (q (w 0x223c1a1817f09f6 0x246407e8509024a 0x23a20bac17505ee 0xba61be823f85da) (w 0xdbc18e86af12ee 0x1fc15f835302ea 0x33420bac2f71232 0x1ddc229850f0882))) (q (q (w 0x25b428284f51006 0xbe4436849f0fc6 0x5d415f835302b6 0x1fe03f80fd03be) (w 0xbe40c4887110d9 0x4941cf835303be 0x164a0bac99f00be 0x21b20c4c975145a)) (q (w 0xf460c383bb85f2 0x16942d3809712e1 0xedc3c78a190d1e 0x223c1a181df07a2) (w 0x267c1c7891902ea 0x62403f84f906de 0x21b204bc3530d5e 0x1a144b682f9093e))))))) (q (q (q (q (q (q (w 0x1fc35780970de2 0x25d41a18ad280ff 0x211a04bc5db0bfa 0x25c14e82f90586) (w 0x223c1a18d6d02e6 0x2c7c4748b8b06fa 0xebc11b81df05da 0x267204bc07f12ee)) (q (w 0x75c3f041758686 0x1adc05b85db18ba 0xd4c09284c916d6 0xba40ba40b78d26) (w 0xa7405b8189911e 0x1fbc4e889cf016f 0x42d3868f0ff2 0x25c32f868112e2))) (q (q (w 0x36b204bc07f12ee 0x25c174c975145a 0xe3e092888e812f 0x176c1e8cbe1047d) (w 0xd0c0c384a90586 0x2f6443888028853 0x252c214888f024a 0xd4c2d681df053a)) (q (w 0x1ccc42a800112e2 0x10a604b807f12ee 0x77c05b865f05b9 0x27445c582bf06a6) (w 0x1a3c3f789cf0ff2 0x1a3c3fc89d10312 0x25dc39980010852 0x1fe174809700fe)))) (q (q (q (w 0x1fc04bc2f71231 0x2de25483ba80ff 0x2b4c26482f7027d 0x1a643f789cf0d6e) (w 0x26fa09fc07f1202 0x169c4b685b307e2 0x1a3c24f87e30732 0xeec2868971027e)) (q (w 0x62619681d4827f 0x62448c874d0441 0x13a427c85a70e5e 0x1ab403f8901107a) (w 0x129c4a542218a1a 0x25dc07e822085d3 0x4fe11f8971027e 0x4fa110c71107f5))) (q (q (w 0x17f44ba413f8bf2 0xa744f3413f827e 0x1a94353880300fe 0x19fc1fdc6cb0d9e) (w 0x241a214c367027e 0x1c4416144538a96 0x16ac17a894b08b3 0x11f614e8453135e)) (q (w 0x2464196837702e5 0xbe4082886c82e7 0xad41b882e3076e 0x5cc4bb847d11d2) (w 0x1ffc4ee813f046e 0xcb435c880b13a2 0x25d434c82f71232 0x41603f89010852))))) (q (q (q (q (w 0x1724291812b0cb1 0xc141db842f0966 0x1e0c3c586bb0606 0x1d543bc89dd1016) (w 0x1a6419683710e9e 0x20f40828097056a 0x4ae03f8901125a 0x20f417b81891231)) (q (w 0x1d4a09fc07f1202 0x14bc06d825f174e 0x25c414e82a90fd2 0x4fc2d585a71296) (w 0x77c09581050bb6 0x4fe19b8be281b7 0x106206dc0db11d1 0x1a3c2e4842f0b4e))) (q (q (w 0x2864181813f0d76 0x1e343c78781139e 0xdc415a86990f16 0x193c22d894a866f) (w 0x20f40ea85a50b56 0x1c4c19b8765050a 0xd941ae888f1232 0x23a409580db064a)) (q (w 0x1fc4808237125a 0x1fe17681050bb6 0x36e1d184ed0de1 0x20aa095c0b708b5) (w 0xfea0eac68103d6 0x28b41b381050bb6 0x21b203fc07f12ea 0x2be448041058956)))) (q (q (q (w 0x7ae1b48355111e 0xd544478b0d1201 0x10d400b435d86d2 0x11ac08588030a52) (w 0x13445d084890916 0x21b400089770d0a 0xfe404184ab094e 0x26ca1b2c49d12da)) (q (w 0xfdc4014335866a 0x51435286a7057a 0xd961b2809686cf 0xe8e2e182a513ed) (w 0x5121fbc9ad0d7d 0xdac0f587a70d4a 0x273c6178975145a 0x1a3c3fc87ef13a2))) (q (q (w 0x169c03f88af075e 0x25c17c886d12e2 0x7ae17c871112ee 0xca419f87691201) (w 0x13b465b852a8653 0x5fc0c7818708b6 0x94433f83290f26 0xa1431f82a51232)) (q (w 0x25c42d3807f115e 0xbe443683651296 0x13a4292418f83d6 0xb0c0a282bd0d8e) (w 0x63c1b2894b08b6 0x1fc128873f0cfe 0x7ac36a82f910da 0x63e04b82f90e22)))))) (q (q (q (q (q (w 0x6740f5c4f5002d 0x138c24788028653 0xfe6247875c86cb 0x13a4285863f0fe1) (w 0x1a8c3fa84f91086 0x8042cc43fb8b62 0x23a424185b915ea 0x24041b580cb0f4e)) (q (w 0xda41aa8919111e 0x16c44b8832506be 0x63c4ba83fb12ee 0x1a943d3836a8197) (w 0x32c1b381451232 0x63c23783fb12ee 0x32e1dd8a2d12ea 0x2d5436c84fb0a49))) (q (q (w 0x101c1068c230c16 0x127c4b683f10506 0x28744a584a908b6 0x14e43ff85a50b5a) (w 0x25c40008c2f0d26 0x9441dd41458682 0x24640a289770d6a 0x1fc45780cb05ee)) (q (w 0x2ebc47340cb831e 0x63e2a588370102 0x1ab442186270205 0x30440c785e91006) (w 0x40e06583f50d02 0xe644b684bb01cd 0x1ffc50e849f0fc6 0x1a4c1fa86c515a6)))) (q (q (q (w 0x212426785db012e 0xf744ba868103ca 0x40c1f940978196 0x152c128876f1232) (w 0x1fc04b8977106e 0x79442484cf07ba 0x13e204bc0cb0d02 0x25c1dd40e789d2)) (q (w 0x223c0c383d0812f 0x21b4388839909ca 0xd042ed84cf05f2 0x1fc45785f512ea) (w 0x412081c0cb1232 0x1b2a0c7c94b05f2 0x836340820b06aa 0x7944de812b04e9))) (q (q (w 0x16f436a80970d02 0xbdc08180cb031e 0x4ae35a82508207 0x3a44ee878b06b9) (w 0x82c365820d1202 0x1fc09589750bea 0x40c4bb80cb0d02 0x83203fc2f71232)) (q (w 0x1fc1dd40e98bea 0x138c26883f880ff 0x5dc2c8412b8d0a 0x13cc30f8b81074a) (w 0x7942df828f013a 0x1b2c1b480e90256 0x1a042fa820b0ca6 0x1a1416f82f70196))))) (q (q (q (q (w 0x40c4bb807f12da 0x134c265865a81d3 0x133c31185748257 0x1a0433a846b08da) (w 0x200c21c8cc282ef 0x187c2b3418f899e 0x14940b5818f0ede 0x1234041845b002e)) (q (w 0x13445d081770912 0x3a405b80cb0d0a 0xbdc48c807f12da 0x16fc04b810312ee) (w 0x191203fc23f0196 0x21a04bc5730866 0xdc441340cb834e 0x34417a80a311d2))) (q (q (w 0x240441e892d10da 0x40e1b88dd681d3 0x1fc4668b1d1842 0xc9c2d3838882d7) (w 0x24b401f8dd682ef 0x2c746108327107a 0x5c27484ce831f 0x16ac4a5845b0586)) (q (w 0x5dc4b88285031e 0x24b441e807f119a 0x1c0461a870682ef 0xc143c188110c1e) (w 0x4a40bb89770d3e 0xed41db817f0122 0x7405e816b16c2 0x20f44968add163a)))) (q (q (q (w 0x23341958327055e 0x12e4267416b80fe 0x116c16180170a1e 0x1c220bbc17f0316) (w 0x25d453a813f09ba 0x1c1c11b836d17a6 0xa140bb83b706e6 0xc9c1d7883d125a)) (q (w 0xcac093807f119a 0x13b431f413f9202 0x5fc0bb801712ee 0xed41de845b06ee) (w 0x1fc466832711ca 0x83617a8710831f 0xdc42fc88e90586 0x5dc14483b7115e))) (q (q (w 0x25c40c78285027e 0x16942d585a71296 0x269c40287ef0d1e 0x2404193816b136e) (w 0x93a09fc07f119a 0xbd40f888e906e2 0x23341938177042a 0x11a0b5c05700fe)) (q (w 0x23a434c8a7506e2 0xdb45e982f512ea 0x252c4b8816b053a 0x30842d285ab0b4e) (w 0x2b7458e868f038e 0x1e044d389cf1432 0x4fc3c5878d0f1e 0xc9c1d782af024e)))))))) (q (q (q (q (q (q (q (w 0x11e03f88cd1202 0x116c0cc81eb12d9 0x4fe4368711093e 0x269c41388e11639) (w 0x32743c5878d13ba 0x15c17a88e906e2 0x233409f8327138e 0x18fc14a828500fe)) (q (w 0x327436b88e8827f 0x16ac34787f913a2 0xc9c142813f1296 0xfa09fc07f119a) (w 0xbd4474816b86e2 0x16ac3f1886d02ef 0xc9c41e892d1296 0x5da0c7c07f119a))) (q (q (w 0x5de193883d125a 0x8e40e48ce30601 0xb0a0f5c01d055e 0x291c2fc8a750a46) (w 0x2c741da81eb115e 0x269c3c189cf0f16 0x298c127877913ba 0x85417a81f111d2)) (q (w 0xc9c41e892d038e 0x15c2df807f119a 0x209c47441eb90da 0xcae08882f501c6) (w 0xbd410a87b711d1 0x5fc1958cff03b2 0x26dc4ee878f076e 0xc9c0f58add0ed6)))) (q (q (q (w 0x16fc447807f119a 0x21b4081886d00ae 0x2fcc29084808207 0x4440f880e31abe) (w 0x71c05c817f042a 0x2b7458e83b5076e 0xfc34d876b0f16 0xddc34f82f511d2)) (q (w 0x21b402b810312ee 0x2334193883d125a 0x223c09f85bf00fe 0x13941cc4103831e) (w 0x40438882c3099e 0x223c09f818f0206 0x57428684588207 0x1d7c457829d0202))) (q (q (w 0x240434787f91396 0x21b209fc07f119a 0x24044b8813f02ee 0x233209fc07f119a) (w 0x4fc3f1807f01d2 0x272c56e801d0396 0x2c2c3f687f913ba 0x40c4b885a70d1e)) (q (w 0x23344808327055e 0x192a023c04700fe 0x19f403c40e98c7e 0x120c06a800108b6) (w 0xd942d88aed057a 0xdac65b848f09c6 0x233435a83fb12ee 0x8ec383410380fe))))) (q (q (q (q (w 0x1f5c3dd809104c6 0x273c1da8ca11592 0x205c40889d10f0e 0xddc34c8327055e) (w 0x58c0a288ae827f 0x4fc36d860b0132 0x24b41bb812d11d2 0x1a6403f88cd107a)) (q (w 0x94204cc10312ea 0x21b44f884130a1a 0xebc03782f50cde 0x25dc09688e90b6e) (w 0x24b408189750132 0x1be03f88cd107a 0x27415e876f132d 0x4b42d289750d46))) (q (q (w 0x20f44968371007e 0x1fc4668327075e 0x2662a585b700de 0x1bc04c820d11d1) (w 0x2761f187e08133 0x9143cd85bb03fa 0x44a585b307ea 0x1694253871112da)) (q (w 0x614347849b0952 0x24b4037809912ee 0x1be03f88cd107a 0x6e438a801d0e1d) (w 0x2b7458e87cf04c6 0x272c18183b5076e 0x1fb43fc878113a2 0x1fe204cc327055e)))) (q (q (q (w 0x11c0374103911a 0x316448040479202 0xd04196888f115e 0x128c4bb406f8686) (w 0x36406987aa827f 0x3e605f80f8828b 0x7e010801f05b5 0x21320aec4971301)) (q (w 0x10220bbc5b10402 0x1720c7c5c308b6 0x2c1c4bb41b989c6 0x7f62f186be83d7) (w 0x21e4100c4a512ed 0x265405989768477 0x912195cb8f048b 0x2364195805d09de))) (q (q (w 0xd340a7884101ae 0x17206bc1d7124a 0x46c08e87ab168e 0x201c1a680d70626) (w 0x17c1c581a5071a 0x6960eb89250bde 0x26dc402831712ed 0x23d417a8878848b)) (q (w 0xb4c16d82ad0182 0x1a3a122c349048a 0xb6c3f786d30abe 0xd2406684db18e6) (w 0x272c6a789768627 0x2c1419d868f0ff2 0x1654324432b8476 0x73c2f1824486bb)))))) (q (q (q (q (q (w 0x23d40a6897686cf 0x8042b1887905ea 0x9144ca83490656 0x2f4585414d932a) (w 0x273c5f180050566 0xd242b0868f0fde 0x1bea100c5e10bba 0x1fe43f789cb139e)) (q (w 0x8041898976848b 0x250c4298367029a 0xf543cb414d932a 0x1afc18b80bd0856) (w 0x295c4e78b0b0aca 0x195432886950d2e 0xd2434789af0fde 0xc5e17d823a8627))) (q (q (w 0x1ad418b814d1249 0xc5e0d1850e829b 0xcae2c3845b0476 0x11d218bc45b062d) (w 0x255c19589770942 0x16fc03c432b827e 0xcae107832a86cf 0x1e521b4c3f50b31)) (q (w 0x363c02e436b839e 0x95c03182270f56 0xdce0eb8aff04be 0x75c08d80270f55) (w 0x96c1d780d6804f 0x1720abc34d02ae 0x55a013c11d004e 0x9c1a68319049a)))) (q (q (q (w 0xdca0abc3af034a 0x55c14f85ef0532 0x52406b4157869a 0x35e013875b075e) (w 0x35c3fe81dd029d 0x10fc02e84bb0972 0xd34013875b02ae 0x59c0f087aa804f)) (q (w 0x25ac3ad81370236 0x21a06bc02703ae 0x97c10f8437013e 0x1eac0188b47004a) (w 0x19c0aa811b0232 0x20fc4f1402583ae 0x474420805f00c6 0x4d4012805d0d66))) (q (q (w 0xd34013824901ae 0x18c0f08196804b 0x10941138d550f56 0x960eb8025083e) (w 0x226a013c5f9120d 0xd24655890d004a 0xf9a012c6b50666 0x178c1b5406788ae)) (q (w 0x4d61078dac81af 0x4de17b82f910c1 0xb420a4c3f50ae9 0xac0aa415783ce) (w 0x116c322402b82a6 0x1e432e855082cf 0x191422d845707e6 0x65e1fa80810bf2))))) (q (q (q (q (w 0x21f20d2c37d0ec1 0x112c63141dd85f2 0x93622d850e8493 0x85212dc67d0001) (w 0x16cc1b442999266 0x7c42d2860b0b0a 0xe7c0cf8a1a853f 0x34c5e1899f073a)) (q (w 0x5aa168c6af06ae 0x804189416b864e 0xa24143859a8403 0x6ac22e80168627) (w 0x267c140816c8633 0x1bb43788369934a 0x8dc1b6436b8cba 0x26c1b4852886e7))) (q (q (w 0xda634286670dda 0xc9419c8ae30d95 0x441c825b0aae 0x82c0004389894a) (w 0x1cea1c5c4a50e36 0x272c07cc9cf01f2 0x8021c6c7f90fde 0x272c37d81d30396)) (q (w 0x21a100c68f0ff2 0x234a1ccc1ab0336 0xddc5b343a58b7e 0x20e44b643bb8d3e) (w 0xeec0948b1c87a3 0x27443f687811942 0x1202094c7f91396 0x27440c286dd04d6)))) (q (q (q (w 0x1fb43fc8781143a 0x61615783770d3e 0x23621ddc9db0d1d 0xc1a1eac8cd1072) (w 0x2052180c3010caa 0x138c295430780ae 0x170c18343f989d2 0x1f622f807c87f7)) (q (w 0x2de2209c4830cf5 0x11e44ec441985ea 0x10de23c86668853 0x1492160c59d0581) (w 0x1064457445988b6 0xacc00f842c8833 0xb4c2b487db0562 0x9bc13383b4885b))) (q (q (w 0x9be23c868284cf 0x2faa22fc6af0851 0x11d453e446f841e 0x22c223ec67d0df2) (w 0x2b429544818936 0xb0a241c6ff0a6a 0x82c60044cb8896 0x1a5434b85a2899f)) (q (w 0xc7c26883f289cf 0x11e42a585b10de6 0x13be25188ae863f 0x22a228bc20f074d) (w 0x36441f452189de 0x11d466745239a1e 0x22bc17c8b788a6b 0x32742b1ca970abf))))))) (q (q (q (q (q (q (w 0x159e20c889f05fe 0x13a41fc862f0dd9 0x15a6367865d1aae 0x14d623a85350346) (w 0x283a2b4c5691a89 0x22bc1b68b79062e 0xebc36786c90cfe 0x164e37c86a305fe)) (q (w 0x22bc1d7836916c5 0x1a8c2c98d5709d2 0x129400045938df2 0x11241d388af0b2b) (w 0x192a2c9c5931176 0x14846ab861708b6 0x251441c88bb0df2 0x123c23a8789115e))) (q (q (w 0xa1417f859309c6 0x128445745218ace 0x1c2290c5210acf 0x22a445884d108f2) (w 0x128425184971176 0xedc0bf88af1072 0xdc429082ff0116 0x1b92045c419113e)) (q (w 0x2a419b84b3085e 0xc1435c86bb02ca 0x1e0434c832d0e9e 0x2774171878d139e) (w 0x2a61b882b50f16 0x128417c847d06d9 0x1be45e988af16f2 0x2b8c45a877d1176)))) (q (q (q (w 0x1a3c2d285a70b0a 0x286450e82ff075e 0x2a445c82e10f1e 0x1e2c4ee8821114a) (w 0x227c1b882b50116 0x26d400b41658832 0x17340dd821c85c7 0xad43be826b1592)) (q (w 0x13a43b784808377 0x152c27c83ed1aae 0x6ec45d86a30df2 0xb8450e8781075e) (w 0xdc415a878b13ba 0x227c04580a91172 0x59441088a50832 0x22c17f85628117))) (q (q (w 0x5961ad85348117 0x35142b481ab1281 0x1e242a988b08377 0x876271848f092e) (w 0x2de4135c2f91139 0x128410e4337915e 0x1aa410783891176 0x22c4508517115e)) (q (w 0x8764578b7904d6 0x33446a85a70019 0x138c43d86031aae 0x159c22d81650376) (w 0x22843548419113e 0x1be445a8b790116 0x129410e80011176 0x59619b82cd115e))))) (q (q (q (q (w 0x2354458876f15b5 0x169c24b85310a96 0x33422d800d0b4a 0x5941928d990942) (w 0x1be445a808b1142 0x129410e80011176 0x106444f8337115e 0x2b1a0b2c8af141e)) (q (w 0xc644cf41bb86f2 0x154a135c667043b 0x125c457433788f2 0x1344135436d9162) (w 0x22a445d86af08f2 0x128c5bc84a11072 0xd0c04588a1115e 0xdb40b288b910f6))) (q (q (w 0x5942af8a9084d7 0x143c373852c82cb 0x125c19b88b086db 0x139424888af0f12) (w 0x159c0d3845d06da 0x9ac04588a1133e 0x22c20d3c4ef1152 0x22843578497086e)) (q (w 0x159c45781a70116 0x59441c88ae8117 0x168a045c08b1176 0x2dac053855d0962) (w 0x17844e589cf05a6 0xefc3fc87ef0bba 0x29e09786930d1e 0xe8a0b2c5830499)))) (q (q (q (w 0x116c28780170a0a 0x22c425188a90896 0x129442c81ad092e 0x22c45188af0942) (w 0x69e22d83a28117 0x9ae35882c7070d 0x277a082c2fb0209 0x41448c436d8d4a)) (q (w 0x18041b68cb2820b 0x1c421c3c20b099e 0x6a412643ed85f6 0x252c38283ed08ea) (w 0x19a082c919020a 0x664065406788b6 0x27c414986468197 0x210c2db854b0b62))) (q (q (w 0xcd62f183348333 0x22a20cc0c113c1 0x1674141436386c6 0x5744bb443788b6) (w 0x57424d83d082bb 0x117613986ee87a3 0x22a10ec21d0de1 0xa84045447d9832)) (q (w 0x12c6252885a8903 0x12ce357899f0ded 0x2b22277c4a51199 0x235a290c2b5070a) (w 0x134c13645358d76 0x2332136c4150cb6 0x16b446344d3892e 0x1ebc1cc455391a6)))))) (q (q (q (q (q (w 0x128423c845b002e 0x1a3c2d288cd07aa 0x5a2afc4ef10b6 0x128c46645638732) (w 0x13422afc55f118e 0x157c46683d50942 0x157e46788c10682 0x57c15c8d730625)) (q (w 0x17c40f882e705c2 0x20945ee83b7074a 0xae61fa85570682 0xae41b78a55063d) (w 0x1fe44e887ed13ba 0x157c1a081a511b2 0xae608088c31182 0x19442b283d71199))) (q (q (w 0x295c2f185ad0d72 0xd042af87ef139e 0x94442d42e79182 0x230c0d288d90572) (w 0x23041a082370d6a 0x231c17388d30abe 0x17942578708834b 0x70c5b583b702c2)) (q (w 0xdf434983bf1666 0x27443f68a1d0682 0x5863f789cf0ff2 0x38c1b784c91b85) (w 0x11e424586f106d2 0x273c3f689dd09a2 0x233c34280830fde 0x157c0b088d90d5e)))) (q (q (q (w 0x6942d58189117e 0x23041a088c3118e 0x69646384a7104a 0x1bc400b89b50c9d) (w 0x196c23c845b09a2 0x1a4434b8685145e 0x23642ed85e30bca 0x20945b586bf0a6a)) (q (w 0x10541a086b51186 0xb9e23c85248573 0xd0422d83d509a2 0xb9e22d82e6863f) (w 0x273c15c84c9063d 0x4ac3fc89d10fde 0x273c20a81a50572 0x157c3fc87ef13a2))) (q (q (w 0x23044618825119e 0x6961f783fa8257 0x1882095c4d30255 0x184c5f187271906) (w 0xa241a08bf70e06 0x11d43e142b997ba 0x123c231431f92ce 0x78c045431f863e)) (q (w 0x21bc252896c83c7 0xf5e3ba808a874b 0xf32231c4a510e5 0x122e00a800b0026) (w 0x22a0edc1db0115 0x116c29d41d583aa 0x13ec1c286e089a7 0x134c25c80168a6b))))) (q (q (q (q (w 0xc7a29dc45b0a7e 0xd341e0455f89ca 0x16fc6bb42a18542 0xda62688368869b) (w 0x233a2b1c45b0ac5 0x9a41804567892e 0xe0c4ee878114c6 0xe0e2fc808a8603)) (q (w 0x6122b4c4490ba9 0x1922094c129064e 0x1d820c2c2a708c2 0x2874349860f06fe) (w 0x17ec0fd43278fda 0x167438645838bd6 0x11e426884f88b27 0x17262478ce88b53))) (q (q (w 0x172204bc5f7012d 0xce421645c989c6 0x272c2d384a7039e 0x28f43f78a570ff2) (w 0x1dec3ff87488b9b 0x1c1a2f8c7850f02 0x17c418187d704c6 0x2a41db8c9d0122)) (q (w 0xad41b8832d0d32 0x128c17388668153 0xd443c84e904c7 0x17ac2fd8ce90d8e) (w 0x199a2f9c86d0942 0x17222fcc4d105c6 0x11245c18221066e 0x1254433422190da)))) (q (q (q (w 0xcdc43785c30c03 0x3a2301c86d0b92 0x1274433461d88ae 0x17ec30e86350586) (w 0x13a4276886f19d2 0x21b230ec44909a2 0x98e301861d04c6 0x13b4043863f0ecd)) (q (w 0x17645d086ef04f2 0x185c53e86610cba 0x112430182630bd6 0x26d429542638d46) (w 0x193c31f84ed0de2 0x1a8c1318a7d0cba 0x116c5a842798892 0x9e643682790c07))) (q (q (w 0x1bcc4c985f310c1 0x13a422484610c5e 0x17ce2fd85eb19d2 0x13a42f984490a49) (w 0x9e42fd85eb19d2 0x1bb431782208be7 0x13a42f986cd0cba 0x9e42fd85eb19d2)) (q (w 0x1802110c6a30892 0xcdc298886f08b6 0x98c11085c910da 0xa941618b508443) (w 0x21e401a88610892 0x17242f5886d0442 0x1c8c1af846484c7 0x6fc0e085a084f3))))))))) (q (q (q (q (q (q (q (q (w 0x131404383ad10ce 0xf04295817b0946 0xa9417887350a7e 0x24f46308ce90b62) (w 0x88443c803510c2 0x21ac366886d0cca 0x112413186cf0bf6 0x217c00d885682f7)) (q (w 0x29a43af82cb0172 0xbc40e7885d055a 0x5ec4f787cb1396 0x73c6308ce90bb6) (w 0x24f404584cf10e6 0xd4430827910b6 0x1b34332822110f2 0x98c36785fb10d6))) (q (q (w 0x6e43686030892 0xbc4295853510b9 0x176c30589ef0a7e 0x116c2e184cb0c9a) (w 0xd443082a50d3e 0x219c251886c82f7 0x1dc450e89d702f6 0xd4442f875f0ed6)) (q (w 0xe9c43981cf0036 0x9e442d893d0116 0x21e401a886104c6 0x14fa00dc4490442) (w 0x14a20bdc45b0b3a 0xd443041bf8a0a 0x98e03f88cc8383 0x2cc44183171225)))) (q (q (q (w 0x116c2de864e84f3 0x246405985288597 0xdc455643518346 0xeb6277885a86bf) (w 0x2c8a1c7c38f0115 0x163a012c6b5004a 0x1e743ab83c503ee 0xf0617a88dc83ef)) (q (w 0x22a12ac2550115 0x135c2d1421f843e 0x1af40688203099a 0xc1410d823d014a) (w 0x73416a86990606 0x22a052c2d30392 0xd1c1c640d1878e 0x86e4ee8b1a8407))) (q (q (w 0x22a11ec6850a81 0xd8404542d586ae 0x77e0ef808a860b 0x22a14ec29d0115) (w 0x7b4045429b8536 0x7860f0808a83db 0x22a1a9c3530115 0x17f4045435786b2)) (q (w 0xd862ff808a86b3 0x22a1e2c5ed0115 0x97c04543c79342 0x95e12b808a84bf) (w 0x22a232c6050115 0x964045406180c2 0x8be11b822e84b3 0x22a111c2230115))))) (q (q (q (q (w 0x8dc304406380c6 0x89e113808a898b 0x22a035c23700d5 0x17c0454247848e) (w 0x1336522808a80bf 0x22a267c7eb0115 0x2cc404544ef95fe 0x14d65ba808a8a63)) (q (w 0xbca29fc7770115 0x3bc04542f3846e 0x1506495808a81df 0x22a2c7c93d0115) (w 0x89404545a1918a 0x16f65dc808a844b 0x22a0ebc1d70115 0x8dc59e42a38546))) (q (q (w 0x17b66aa808a8b93 0x22a2dac5b50115 0x317404545f39a16 0x17fe6b2808a8bfb) (w 0x22a0adc15b0115 0x14bc04541438286 0x1806396808a8a5f 0x942146c28d0115)) (q (w 0x1cac0454251846e 0x8ce119808a8c07 0x22a118c2370461 0x241c04542378ba6) (w 0x1816484808a8ba7 0x22a148c2910115 0x2dc404544438886 0x6ce0d9808a8c13)))) (q (q (q (w 0x22a30ec9cd0115 0x114c0454197832e 0x4d609a808a88a7 0x22a055c0ab0115) (w 0x143404542d185a2 0x4f609e808a8a1b 0x22a013c0270115 0x279c0454125824a)) (q (w 0xa86150808a8c43 0x110a045c34d0115 0x2c4c2434d8d4a 0x118c4b844438026) (w 0x46429f83c688c7 0xafc0ad86090282 0xf1e0198bd48283 0x110a304c5bf1379))) (q (q (w 0x10ac2734443802a 0x15142b286bf135e 0x169c34787ef14ae 0x90e12188188c47) (w 0x189e43384a51295 0xc6420384d107dd 0x13b42b1405380a6 0x12944ba4319810e)) (q (w 0x111a329c8770c8b 0x311c27344478682 0xab429943d987b2 0x31442214533875e) (w 0x5da29ac53505aa 0x295c216417795ea 0x115c1d0465b9396 0x186c0ff89108743)))))) (q (q (q (q (q (w 0x6b41a48ae68cd7 0x19d4068888e8ceb 0x215a33ac349068e 0xada33dc2fb094a) (w 0x2bc3fc89cb05f6 0x272c17a82b68d07 0xcbc15780af0ff2 0x1a5624b8890856f)) (q (w 0x21f234bc44b09a5 0xcf40ee469b85ee 0x19ec44184a510ae 0x1abc23c821c83bb) (w 0x128426884a31112 0x77441c889b0d0a 0x129442b84971122 0x327a10ec67b1106))) (q (q (w 0x1fe4054828913a2 0xdc415a80af09b2 0x87444082f510fe 0x215c442881d03ba) (w 0x77633d8883094a 0x215a10ec4a31111 0x36a26cc4a5037a 0x182418f40db8d0e)) (q (w 0x2fd433e81c709c6 0x136405787f91396 0xe2c2ea81dd1132 0x226441c889b0df2) (w 0x175633d888303ba 0xd64358c29d0585 0x175444a89fd043a 0x2bc3fc89cb055a)))) (q (q (q (w 0x20e444d86f909b2 0x77444c867b1106 0x1f0c19b869489b3 0xe2c36484e3091e) (w 0x220c41c889b0df2 0x136443e867f0cf6 0x222219bc1dd1132 0x5c427184e905ce)) (q (w 0x17ac2fd8b850f86 0x20e444d81dd1132 0x220c05787ef14ae 0x128419b85db0cf6) (w 0x2504154821c82e3 0xc941078359053a 0x215c17c81710ba2 0x220c252825b1136))) (q (q (w 0x4d40ee88990cf6 0x129442b82f90ba2 0x19ec44181dd1132 0xbe419841dd82e2) (w 0x215c0b881dd043b 0x8720b8c67b094a 0x7762528857075e 0x1b2c63b84b90329)) (q (w 0x65637c84f91a8a 0xe2c0ee88391136 0x1a8c0ca41dd82e2 0xbac441419582e2) (w 0x366c365421d83ba 0xd3424083590c42 0x21f212dc7050b1e 0x96c440821d056e))))) (q (q (q (q (w 0x365210ec1dd1106 0x33c05f8217168a 0x272c63a85210432 0x1fb43fc89dd0f02) (w 0x221440e832f015e 0x21fc34d838502e2 0x65444d825b043a 0x6560ee88831102)) (q (w 0xdc417081f10e79 0x1fb44ee82f510fe 0x165442b889b015e 0xabc33d8883094a) (w 0x198433f867d10fa 0x6564408171032a 0x9a408a86a10605 0xb840fc80730602))) (q (q (w 0x1e044ee82af06e2 0xc3a28759037a 0x2b7405f81cb01ba 0x1fb43fc89cb1afa) (w 0x220c2528857015e 0xc940b88885103a 0x2ba001c881055e 0x220400183630206)) (q (w 0xc943414003832a 0x1ce44082af032a 0x225403983730b69 0x6540b882cd0006) (w 0x129417c88568007 0xe001887d00e7 0x662081c67b1105 0x226c08ac20f06b2)))) (q (q (q (w 0x5c42ab85370b2a 0x2bc3fc89cb0d52 0xc42b82f910fa 0x21220cac103094a) (w 0xce416981c7170a 0x65444a867d0b6a 0x215c17c887d055a 0x272c0b88103094a)) (q (w 0x215a081c0af0ff2 0x40c43f84a505de 0x6661788882832b 0xc354820f0711) (w 0x1fd20cac19510fa 0x5c40ca889b0736 0x664001810310fe 0x2c92001c10310fe))) (q (q (w 0x115c09e41038cea 0x1f0c2768361027b 0x276434586f30d5a 0x22020cac4790a96) (w 0x176c2308b19133e 0x654229854b0c9a 0x226c23c89cf053a 0x20e425087ef071a)) (q (w 0x1cc43e8103015e 0x19ec44184a510ae 0x5c4442881d0b62 0x26e2001c0031132) (w 0x167402b82c10f36 0xe001888e80e7 0x4a434f83770131 0x2be1c188488133))))))) (q (q (q (q (q (q (w 0x166a081c6a30229 0x4a637e8115888e 0x168429f806104bd 0x87c090811f010e) (w 0x186164831b063a 0x206a08fc1830e0d 0x1a4c36d8b33095e 0xd045fb412195a6)) (q (w 0x12dc3cc87b309c2 0x7f20b8c42b07b6 0x170c3b141958682 0x6f63428cd88333) (w 0x256c3dd8561014d 0x1f52053c333055e 0x6a400141dd835e 0x7e60bd824c8353))) (q (q (w 0xa0fecb050475 0xb2a082c345020a 0x182403c82138426 0x138c247805d0a9a) (w 0x83c2b485f50b7e 0x85e105867d0b0e 0x25da039c5b300e5 0x7f40f588d91b52)) (q (w 0x6e210cc32b0006 0x18fc29e41b98872 0x1494287816f0732 0x116c0c780d50372) (w 0x169c2d6895700ae 0x269c3f7868f0b4a 0x1ed410b898f0432 0x4fc4ab41b98b0e)))) (q (q (q (w 0x6e417d8924827f 0x2964e780a48373 0xfbc0888041078d 0x17431f84f502f2) (w 0x143c21c84b913ee 0xc1c22d818f002e 0x161c09f80570b86 0x15c413f8214842f)) (q (w 0x116c0c782c30c9a 0x29b210cc5bf00ae 0x86409f421d83b2 0xc31f814d131e) (w 0x85c0d1819b0732 0x23640dc89950b0e 0xf8c2dd419b83d6 0x2e414e8298842f))) (q (q (w 0xb4c4e989ff038e 0x1fb43fc89dd1396 0xfc40ae4219855a 0xc1c10c868f0b4e) (w 0x68c01280570b86 0x6e44ca814d0006 0x161c0fe81eb11b2 0xf4c0c7413f827e)) (q (w 0x136c4ab86d300ae 0x9425180cd1b52 0x26540f588d903fa 0x66c22589250372) (w 0x51c135414d8b0e 0x21c1d5805d013e 0x13d428281c50c7e 0x13243a4852d121a))))) (q (q (q (q (w 0x1b4c4ee878f100a 0x7642a7876b136e 0x214c05c814513a6 0x125c4c082df1286) (w 0x53400181a308b6 0x15c0c783df07a6 0x263c4bb84a312ae 0x112c49281fd027e)) (q (w 0x265401285870336 0x5160f588d90372 0x273c067827d0899 0x17144998779134e) (w 0x21c02e82150546 0x87427281b503b2 0x3c431f852d0f56 0x51408880f3090a))) (q (q (w 0x63c0d183df07c6 0xc02b830708b6 0x125c0a689571302 0x214c2df89770946) (w 0x161c0fe82ad1286 0x23640dc8995004a 0x9609f898f03d6 0x6fa02ec3390209)) (q (w 0x9411d40cf89c6 0x4161828002804b 0xa09fc33b0005 0x3344f041458346) (w 0x272c42283c0829b 0x248c2e48a771016 0x155c01285950986 0x6441e0415d841e)))) (q (q (q (w 0x128c13c419b8d26 0x202c4e5814d0942 0x165449185c914ee 0x121c2cb41b58aae) (w 0x213c2d983f100e6 0xc5a0dcc0570b86 0x1284251891308ea 0x155c2ca81b50006)) (q (w 0xb620dac02502ba 0x10242d3854507a6 0x170c02b81b9055a 0x125c22d891b0782) (w 0x3341a28b4f0942 0x155c0128595036a 0x14ec1d141b5839e 0x39e0738024837f))) (q (q (w 0xedc0ba81810571 0x27744e7878b082a 0x9ba0c0c3430ef2 0x12dc2b241c588b6) (w 0x1ae426e81d10ca2 0x295c2f181950c86 0x7464e78be317ee 0x23ba0f5c619138d)) (q (w 0x34da0fec8bd0e3e 0x68408087290002 0x7ac2ec84250346 0x271c11586730cee) (w 0x4ac02c8a508433 0x263438f88d68477 0xf1439481fd0476 0xa320fec5db084a)))))) (q (q (q (q (q (w 0xb140fe423b83c2 0x19dc2ec81a1057e 0x8ac0d181eb0ce6 0x267c31286f9138e) (w 0x67c3368219004a 0x18c11d41fd938e 0x16c42cc421985aa 0x7fe336867703fe)) (q (w 0x7ae4e381eb03fa 0x4ae45e812b11ad 0x2a820fec4651005 0x7ac3328cf7041e) (w 0x8ee0328cfc8457 0x19ac04184871335 0x2c0ab89c70cda 0x36402581e70476))) (q (q (w 0x19dc33281a103d6 0x186c0ff41eb8346 0xafc02c812a83ff 0x10c4479425b858a) (w 0x4ac2e481cf04b6 0x7fc52882c5057e 0x271c0d181a103d6 0x6864e382190456)) (q (w 0x68e29f81e104a9 0x6840a783151a3e 0x7ae16a806301b2 0x267c1848311186d) (w 0x564187815083ff 0x199440086ca8433 0xfec489422b8ce6 0x5e407f84a3090a)))) (q (q (q (w 0x12c06c81111232 0x68416482c51a6e 0x9563828aa082f3 0x2ce20bcc2fb02f1) (w 0x1be401280010b7e 0x341400585eb0d96 0x19dc080835b0a46 0x68406c86730cca)) (q (w 0xbc2c6425b82f2 0x8ec30485790016 0x40f385bf0096 0x9a601280d90202) (w 0x2c01784b902a1 0x12c11d86090af2 0xc3c00081e70b7e 0x19dc080802504d2))) (q (q (w 0x5e40d080d90cca 0xbc2df85788477 0x16945774269805a 0x19dc2bd8573038e) (w 0x172c69a426b8cca 0x1ca413583e307ca 0xc340a884b904d7 0x5463398677061e)) (q (w 0x53c25c831504d5 0x19cc33b815102b2 0x125c26888ea82a3 0x542135c8e90942) (w 0x364332867704d2 0x8ec13585c90342 0xafc0bc83af0256 0x54616281eb04b6))))) (q (q (q (q (w 0x128c08880571299 0x242c0b84269892e 0x94c4db88050852 0x1142f1824b0b5a) (w 0x25c406b81cf13fe 0x19cc1558975125a 0x9a2022c3af0b92 0x128426884ed01fe)) (q (w 0x49c1358151008a 0x8ec0ff80190592 0x96c09580d90342 0xafc0bc83af03d6) (w 0x55c17440ff858a 0xebc2e480011072 0x1341f1840882a3 0x129c62b894b008a))) (q (q (w 0x18cc31b80190942 0x940ff86f10dee 0x49c080812b02a2 0x19cc33686650cee) (w 0x68406c82bf058a 0x661d780ff03d6 0x2c0ff86f90455 0x148c06c835b1a0a)) (q (w 0xdb2022c1a10032 0x1140128001041e 0xd6c682800b0202 0x68400c852301b2) (w 0x9430b84b28033 0x2c02d866d0002 0x19e4443821900ca 0x1142f4857a808b)))) (q (q (q (w 0x194016802f0016 0x19dc08088870432 0x19e407f81a101b2 0x79c30440458cca) (w 0x7fc23c86f0809b 0x1994026405b804a 0x11427284910016 0x402d40458032)) (q (w 0x19b40808019008a 0x3fc0d080d90ce6 0x7fc30b86f68033 0x14b2022c6730cda) (w 0x246428d80b30c6e 0xafc17d88c11246 0x68407f8019008a 0x12841a8404d81b2))) (q (q (w 0xbec46089231232 0x6415f804d00b7 0x6402d404d81fe 0x25c202dc2bf01fe) (w 0x54625088cd0eda 0x235c4ba815d1319 0xc542ec85e902a2 0x13c428d834f02a6)) (q (w 0x107c33982ab0cee 0x3fc0228025084a 0xafc06c81a103d6 0x248a0a8c05b009a) (w 0x54402d80190896 0x1db4059897080b7 0xbc2bd8a3f02a3 0xc54015814f005a)))))))) (q (q (q (q (q (q (w 0xaac33b85d9061a 0x9415f86730cca 0x7ac07f8019008a 0x16c02680d90342) (w 0xafc00c8a3e8057 0xbec304891e805b 0x202c4e582d3038e 0xb41a3876d15a6)) (q (w 0x9402d86650556 0x7ac07f8019008a 0xac2ed80d90342 0x864032800a8057) (w 0x157a016c679110e 0x321c4914045824e 0xafc17d804d9182 0x3fc015802d0032))) (q (q (w 0x1b2a015c0d90342 0x19cc332820f1712 0xac0d0852306b6 0x1f8200cc2fb0032) (w 0xb2416380190942 0x1f442688c3c8057 0xac3f083cd092e 0xb616382c90032)) (q (w 0x1fcc18f825503f5 0x106c2118421024e 0x18a4225831680b7 0x1f841d780b30946) (w 0xac02d82bf0fca 0x6401680250cca 0x1f9a032c2c9058e 0x9402d80650b12)))) (q (q (q (w 0x1f9401587e1005a 0xafc16382c90032 0x1dc3e840198cca 0xae1e783cd092e) (w 0xb648d84971231 0x27da02dc9a701f1 0xedc142836f037a 0x169400b817f077a)) (q (w 0x1e3423c82e708b6 0x128426886270d1e 0x2e0c251820300b6 0x9440c886310ee) (w 0xc62032c5c91072 0x71432680530c3e 0x113a029c47908b6 0x192c2aa8b2908ba))) (q (q (w 0x1de22485fb091e 0x3e6271848f1995 0x8f427480771995 0xb9c22d84490d46) (w 0x1124351823d01f2 0x8f412e845b0ab2 0x1dca07fc4490d46 0x24a404386610cba)) (q (w 0x1a8c224850708c2 0x13b407484ed0bd6 0x3a62f586170892 0x8820aec0471231) (w 0x1764185815d094a 0x1bcc21d86ed0cd2 0x112435185eb01d2 0x12541c841798c2e))))) (q (q (q (q (w 0x5b400b845b02f2 0x57407f8c450d0e 0x1bb433485d90616 0x185c2f586f30876) (w 0x3fe351844901d2 0x1bcc07f81dd1325 0x3a630b844901d2 0x29f207fc67d06cd)) (q (w 0x1bc4379865d0c5e 0xda44b6416d8d46 0xe4424e84a306ca 0x1a8c22487e30036) (w 0x127465e417981d2 0x13442748ccb0343 0x5e62fd80e902f2 0x332c0dec4971005))) (q (q (w 0x1f420eec4d109d2 0x4c24b802b0d0a 0x138c1b280150016 0x5e40ee82e703d7) (w 0x24a20bcc5fb01d2 0x776294809b06d6 0x1a8c22484e909c6 0x11240ee41ff82f2)) (q (w 0xaa0eec1790d46 0x200c00580150026 0x3e2015c0e903fe 0x7740158685037a) (w 0x192a015c0e903fe 0x332a07cc61f08ba 0x200c01584d1092e 0x2192015c1ff01d2)))) (q (q (q (w 0xe6404383ef1a62 0x3e40b784d10a96 0x2ca42aa81dd00ee 0x5e4015848f08ae) (w 0x2dea015c6a30892 0x13b42a14077852e 0x1124494816d0cba 0xac23089930d46)) (q (w 0x3e4252836481f3 0x128c65e40f981d2 0x123c1b282a50586 0x1dc05683f901d2) (w 0x88407c84490056 0x3e403b80ad0a1e 0xbec01584490442 0x3a40f540778056))) (q (q (w 0x5b207cc0770bf6 0xac224848307c2 0x134c0d0416d81f2 0x13a4665849f0036) (w 0x17ec07c816d09a2 0x1124074802b00ee 0x128c1fd8cbc8057 0x2c00983cd057a)) (q (w 0x4c4c285fb002a 0x2e2fd80150016 0x1de65e84a31005 0xb0c17d87e30035) (w 0x2c22480e9854a 0x116c2ce80d48017 0x107c2a680fe81ab 0x17ac07440f98bd6)))))) (q (q (q (w 0x352005c00b0892 0x16544b840d58892 0x129400d40e9923e 0x1f8c00040ff836a) (w 0x16545a7416d9232 0x5b4005802b004a 0x5e601580250016 0x3a42ca80ff1181)) (q (w 0x30423340ff804a 0x3fc48c88cd0002 0x17ec2e182748343 0x94005844903f6) (w 0x6f60bc845b0056 0xd6c2338101018d 0x24640ae88cd0002 0x94074844901fe))) (q (q (w 0x31e22486b10056 0x17ac22486b102f1 0x11d400181a1037a 0x17ac07480c70d9e) (w 0x940058449037a 0x158a0d0c1790056 0xb0c14a863f09ea 0x129400d81a50892)) (w 0x16545c4844900fe 0xac012800b00fe 0x5e60d0844902f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,125352848924696),(1,1277980),(2,18112881600839644942529369742768226310),(5,139102852227168),(6,468407350286786580),(7,11363649242107861999621),(9,128657491853459),(10,128657491853475),(11,1153043564357484640),(12,102816350970009),(13,139098422247448),(15,1387146622408237061),(17,129659803073003585993244677),(18,2080894),(19,1153052361859317804),(21,17114832992),(22,14362869824),(26,83571407069208),(30,1612345848116297735),(31,257511477845738724308579426310),(32,9445791439210440949862),(33,100067035111527),(34,1053963819376672864),(35,140749971292225),(36,7674638256168252833925),(38,1135028615018610752),(39,14362935380),(41,9408884423218152284256),(44,563006585048571949),(45,1032479774832113869522515369990),(46,1139456889307177005),(47,86321394720812),(48,619041353276656928125789298732),(49,86321126219820),(50,623979813847366200863259729944),(51,114912186630240),(53,918820095353978925),(55,8449424006016643113021),(56,1153043563887722592),(57,968384431071985766),(58,9445732875370438467680),(59,128657491853512),(60,73753182904656193365049544),(61,1126030764498788522),(62,110511657197708),(63,17181352020),(64,15638241382),(65,13423403111),(67,11678236816),(69,135805525598252),(75,77380255538428507475165389),(76,113945944268946835436380166),(77,1153043565162668128),(78,8449514117596844277844),(82,312065130980814628342494330058952328862162805944680454),(83,7708078258839841469032047242027014),(84,37781367125941306433830918),(85,544750443698892154356173013036),(86,106114550341728),(87,1099004214166470700),(89,995364242830393397),(91,12147499092),(95,1387155418501259283),(99,5132034006338603490694945544396896),(101,95668317429856),(103,9445872496855968120928),(104,7121163857117447626796),(106,1139539911830716512),(107,4612154448317998604333),(109,9445881521095505600608),(110,119989614136321549866778630),(111,810733155279609988),(114,125909316288644),(115,9445858986051112845408),(116,125357211508836),(117,10256777031044749778962),(118,212945636025510547506212257796),(119,53198639584143957704482860),(124,139103993372872),(125,968374536876777616),(126,1482849),(127,628950012927643892646555590701),(129,140204711919660),(130,106115556016156),(135,8560081975006121369749),(138,419248646572830308363473398784606215471110),(143,160947016145688346252779061254),(144,63478344428853673166035119865262997548),(145,125352849186881),(146,8117409665078860087340),(148,28135300445874185686460734323897903348879397617670),(149,9298023804345707298861),(150,309515839865008225913460400134),(151,124524045456307010006327346),(153,125357748199527),(154,139104597008428),(155,12147228696),(157,1071984267951890534),(158,77380034168477575533035564),(159,85766269542453),(160,584378731088909509342453276716),(161,4462595634781988611275725697155116),(162,88520954478620),(164,9003074085041038721126),(166,11363649259700249534493),(168,564567455751703093479479853101),(171,1099004218328031365),(173,8670816494189718749228),(174,140750374781012),(176,7646782895129427319415744634396678),(177,130857253134438),(178,77379812735488900306092128),(179,9445804952208547586144),(181,31434506572964503266697222),(182,1026930679089193044),(184,517244651820902324129812893113608726347780),(185,115157268440043611149000748),(186,11806479192865823236121),(187,15772082278),(188,1139536064680878176),(189,905329638778912864),(192,51676273875043498235111130035552231430),(194,1071986469256700000),(196,4612154428526722211846),(199,110514073043040),(200,4612235504314862706717),(201,1044961021390299300),(202,14020088501504192290861),(203,77380034136957322185670700),(204,1153052359980875921),(205,475415221184222276536383217693),(206,106113677910112),(209,6936741470522259316780),(211,9445728381117197197408),(212,106113677393948),(213,88520954880096),(214,106113677860960),(215,106113677795424),(217,631420753558776210592141303852),(218,76773873784359531091238957),(220,968384433689403494),(221,11437481260996379426863),(223,5192871329513882329550612840890464),(224,105563317854232),(225,11806488200064943972400),(226,1148528417710063712),(232,567611759321180184425231178414690419449885),(234,8707894637618642337836),(235,102815277228076),(237,125905155678252),(239,12148056108),(240,11074052140),(241,15369281580),(244,115460644007411004958474302),(246,125905155432492),(250,1069650319314744444029944447036),(251,65970200665842802005373467656886534178),(252,9445723868171183374432),(253,9335106463470297022591),(254,8744810659159843962924),(256,7707625165833253955718643559145478),(257,113945870567539482871308294),(258,100617059360870),(259,819750800901554279),(261,16980599013),(262,1499233),(263,2105597),(264,163421989087109479419942584324),(265,9445795941158921478240),(267,8449577170190046634086),(269,1860016886230859798),(270,8560320671284668424328),(271,102816082649132),(273,102815814148140),(274,8671001142324062609452),(275,129205167022124),(276,14020097521897922011165),(279,837765199679471661),(280,567045151469744802577043898413),(281,1067479020399124524),(282,1711436583985127484),(283,1031434278447923244),(287,12147392566),(288,10268344372),(289,3624075271),(290,933444572279579254039859404806),(291,103915728494636),(292,869299194304921696),(294,1153042464376094816),(295,19647332235249081842450464),(296,1148556447807021081),(297,309517654545023244365528997924),(299,8707709976289287110700),(300,8707655929794820931628),(303,8707709976288884260908),(305,17180557364),(307,1441212908016468015),(310,517282369375199249126591926659286647021574),(315,1135009372758876221),(318,14020088492707092594733),(321,8560257638483816382566),(325,968369587665166480),(327,1044961022464073892),(328,9445881513402212671532),(329,12953460894),(333,11879456812),(334,1450028),(335,1031442519617773607),(336,9445602264933528240172),(340,1153051260469248145),(349,4685765761687045447705),(352,118210990202982),(353,1153051260469248096),(360,9408681737044121247788),(362,103916399468588),(363,1144045712696524903),(369,9445732879218595209312),(370,77379369959574740334288992),(372,13422567508),(377,131403116462125),(382,17114095718),(393,14610114067294798987270),(403,113945944534659763609763887),(404,9445701354021337686112),(410,1711436584656003117),(425,103916399665196),(427,139100906020908),(428,16980484140),(430,71335183583371458252169318),(431,1144019862696714295),(432,15906480172),(442,19949268479188367631859716),(445,4686036001307274739757),(449,15906676780),(451,9445872502351714295892),(455,8117409665073960812572),(459,9445723878068265287776),(460,95668317397088),(464,9445777926760680521824),(465,9445728381117667025089),(466,14362542166),(467,140754468774108),(468,105563317510208),(470,12080840756),(472,63140865341164277717481730080164151302),(473,1148557008570073190),(476,14362935381),(477,468410099535675424),(479,572025879401398332),(482,15906725932),(484,1603340847951945795),(485,108312768168068),(487,116009349562500),(488,1144031959606370364),(490,1144013265761173556),(491,1044961022799421484),(492,119697676230349792823754812),(494,139103590326374),(499,112163609419908),(500,626471412913588989919833129092),(501,15302434957),(502,1581153),(503,14362927207),(504,118210990497894),(505,14362935495),(506,15369789542),(507,563009334029287484),(509,110514207400032),(513,1031438677367636101),(514,1099007517265797301),(517,5756068731129646432277),(520,1153042464375570465),(521,74357940975869038209417318),(524,11363649242107526488089),(531,340323245631296215656538201988285179773090),(532,1148555356684468320),(534,59156893052108737706391653046831841286),(539,968384433957421152),(542,1062975419631042693),(545,128657491853464),(546,141304358510688),(547,8052879221495280078494403848773638),(548,17249050720),(549,17248559200),(552,1144045712361414830),(554,1153052361860161737),(555,14027432032),(556,1153043565163126880),(557,14027399264),(559,1148522371134308448),(560,14026940512),(561,15302066276),(564,15052948535398095282194),(567,1139544858693967956),(569,109963377287222),(570,139103053258848),(571,1076460377708183655),(572,17249067104),(574,9445872510601272975404),(576,12953460780),(581,128657491853511),(583,139103053652064),(584,121509793472608),(585,2398355985748178935833),(600,98966247743540),(601,9408947493956987871376),(608,109964048474176),(610,9298226494919463764013),(613,1062960025931481184),(614,8449514106052240539692),(615,9224214310600945303596),(616,140202699579488),(617,9445723868171183792224),(625,139103053766752),(626,121510732996704),(627,1783494180170465346),(628,140202699612256),(629,122610244640864),(630,140202699120736),(631,71334187369106840199864364),(633,995415378107793505),(634,122609976205408),(635,999913479438860384),(636,1153061709118423142),(639,37783433354935644885319712),(640,4686036000205548462125),(641,12913153249393756520478),(642,122610245099616),(644,122610378874976),(645,77380661339771582109180000),(646,130306758311980),(647,1153042464845856864),(650,1139540463868788838),(651,16980418780),(652,1144036915530088606),(653,1157564759123951713),(658,1153043565163184224),(660,1153043565162791008),(661,9445732885816805687392),(662,999920077515260000),(663,15369535532),(664,66497856761725583470239788),(665,106115086327859),(666,505136966904773387210894540844),(668,4686036001857030553645),(672,71333523232270393587933228),(675,139103590326435),(677,17114718310),(680,9076870068534930620518),(681,1026930678283706420),(682,1153042464644530272),(689,9445732875369163464800),(691,117659824463924),(694,77379665139018312492826720),(695,77380661420849018376011920),(699,13423018069),(702,1062977070777794724),(703,1144045712696664167),(705,1139541012483932287),(712,1148553159608295574),(713,1071980970558169190),(714,125352849088577),(716,9076870068534930358374),(718,15638012006),(719,128108474212454),(721,1783483732595408962),(724,1148555358362189920),(728,1908838),(729,16577650790),(731,17114783846),(732,16040943718),(733,968384433957838950),(734,130306758639660),(740,1135012663307706413),(742,255046177048780294421918097414),(745,1153052362329079852),(747,1751925545827958790),(758,8043699253276222578732),(759,106115691405456),(760,792376832662921319723829747718),(761,1153060608197222444),(764,77380661420831977355223136),(766,8707709976288414441516),(767,1153060607592996908),(768,9003069581441411350572),(769,1153047412648312876),(770,9408902456309097218092),(771,12281610292),(772,134156191047844),(774,19647332235249081842401302),(775,14093884496543895527471),(776,1648378493627318318),(777,1841997538375368710),(778,140203773485158),(781,16040452198),(782,75565907353110007013204012),(785,980563363679057031310474756156),(787,13423018056),(799,1450142),(802,16912449561),(809,16912679036),(812,262472305979671137239836409884),(813,71952923294185351015167006252420333574),(819,9445881521097653338208),(821,135255299580006),(836,1148545463496335462),(843,990902431893364832),(846,1144045712696500327),(856,1153051260468592684),(864,14610393299268996825094),(871,1153060608667254972),(872,9335151509363249078453),(873,93394131665626430660116500),(889,1153061708313116862),(890,7674638256168789745804),(899,1807988108997664309254),(901,247607956756579826726766428164),(904,1245281),(905,4612122903329330618397),(906,14610114065644726198278),(907,15089733908562725355524),(908,63140905975317195086882768413532725276),(910,1148549311250399316),(912,262470491963644302907209203716),(914,3547417),(915,15053106174029839482925),(916,130307497607301),(923,581897711858115769205664219282),(924,1139539913710534820),(929,905311496300576916),(931,1139544861512597606),(932,7708108024709140407901392850051078),(933,3547421),(936,11806353092075317469213),(937,108312365498509),(938,1072092950022066122254306435078),(945,9445804950007443751057),(959,3547447),(960,3383611),(969,468410099401359392),(971,207996898847158477818741964804),(973,9076766468696171503718),(975,10293580449398241935364),(976,63478344428853673239700496770534850605),(977,51177813408821173941998197388181970950),(979,9335106465118758625376),(980,3252585),(982,1860053722890649650),(989,1711436585125765173),(990,1053967671761666148),(992,3514721),(994,1108007568553484435),(995,3449189),(998,3383655),(999,1387141674135920659),(1002,1153043561136136288),(1005,881506399244266231986502672420),(1006,108312969625746),(1007,7932820615056929751176),(1008,89070240825428),(1009,1638425),(1010,810737003167514676),(1011,864780198695960640),(1017,1134996176338190460),(1018,140204712640614),(1025,128657491853396),(1030,8449410519962276364451),(1031,93394020850040255082283034),(1037,33551713334925124348428332),(1041,8154447272264659714180),(1043,1396149973036736534),(1045,9003074083389892231270),(1046,9003074083390160969830),(1048,968384433085374566),(1049,65969186582499912540895320075426480134),(1051,140203102093414),(1052,69824693149756),(1053,7416383839136856023180),(1055,120409074065540),(1057,1153061709117907046),(1059,13423018068),(1060,1099008066819752038),(1061,999917328870736022),(1063,129207046316134),(1074,14362935448),(1076,141304357945428),(1125,1053962173263806516),(1138,11806353092075653038109),(1139,9003074085041038983270),(1144,940942028866989159238418833453),(1163,1053962173263904832),(1168,1139536613497962598),(1177,93697912953314442981335090),(1180,125907370434662),(1188,139103590695093),(1193,1108016365787439206),(1203,1135035763589218428),(1209,8781695136259517259878),(1221,11363757329598631878676),(1227,14362091604),(1231,140200551866512),(1235,3416373),(1237,1697925787183579228),(1239,563017030879215676),(1242,12819243169),(1243,3449141),(1245,117661166641224),(1252,13422567496),(1253,3547445),(1255,3416445),(1256,3547457),(1257,1387141674270367764),(1259,3481957),(1262,3383607),(1266,75566940623001157109244051),(1271,1603340847884836900),(1273,140203101831270),(1275,77379812740001846789742768),(1279,11363757354887399489581),(1292,3449209),(1294,3383679),(1296,38385793097221178323738662),(1297,37782916774043986845630496),(1301,1153052362061512897),(1310,25233776741),(1311,98966314680372),(1312,10268180532),(1316,11878793260),(1320,15301640289),(1322,12080390196),(1323,3416421),(1329,1396149973036736550),(1335,9408965512754617630815),(1337,141304223498324),(1339,14020097521898190503981),(1340,19647258416743740181053460),(1374,1062977070777671843),(1377,1711436584052031539),(1381,74357571982443518782259332),(1385,1711437685778645052),(1386,11363577188362316185625),(1390,1387144423317872676),(1399,468407350286786596),(1401,940942028867007175288410308644),(1406,19647258416744840498020384),(1408,1139536614974365860),(1409,1130533264211648676),(1413,468407350152544276),(1415,11363757329598632009764),(1416,1153061708850094270),(1419,519972560624343503476501620839113801875486),(1420,1711436585125814331),(1421,1396146124611698710),(1422,1387144423317872660),(1433,1720444885033271358),(1434,1031415034176110676),(1435,1950094376739184676),(1441,11806208974139200626713),(1447,109964048375872),(1449,9076798001593969991833),(1450,1044956623343788230),(1451,11806353092076257058845),(1453,1135028616763637789),(1461,1711437685778513980),(1470,11363577188362718978073),(1472,9445881518899032973502),(1473,14362542165),(1480,1049464620950528132),(1484,1157550457016320096),(1486,1135012671696379957),(1491,815240603533221972),(1493,1720506457818873950),(1499,14093884498192558989367),(1506,11806353092076122857503),(1507,1715938534814793778),(1508,139103590695076),(1510,2398355982999265452057),(1519,13135149241901763043426),(1521,1711436583984922653),(1527,1711436585059000380),(1528,1711436584387829820),(1530,1387141674270367780),(1531,1711436585058664493),(1533,1153052360450842800),(1537,13423386765),(1539,5132053815495885240754276031299717),(1544,1099004218328064201),(1552,83566440718357),(1559,14020097521898190544941),(1561,9445777915215808602288),(1562,982944340424173133789904551940),(1568,1112518865903722660),(1569,130307497607292),(1578,12215058486),(1579,12214607926),(1589,1153052362061488304),(1591,8707894647516260761732),(1593,15385147558008749203476),(1596,2398315446753187569689),(1597,9335052420825262547101),(1606,14020097521898660306997),(1607,7748747065010334141907482415120414),(1612,1139541562978074800),(1615,11806208973589176516653),(1619,1603406818917769252),(1630,1053962173263970376),(1631,9408870912414303567956),(1633,633896635297698073307457527966),(1641,864793388674162741),(1642,1135012664851275829),(1653,1441256888481579040),(1654,1148548761561784510),(1660,968376734759198867),(1663,729669461565677652),(1664,9297888682611179692156),(1676,14362091606),(1677,9335178535359664062652),(1695,1703885830812074789711195846787076),(1702,138552827412565),(1703,11363577188362450542621),(1712,999917328065093785),(1759,1387190602873364533),(1763,15302459492),(1764,138551887888469),(1765,109961431023670),(1771,10268344374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c07c82130c11 0x5e41d3867d0bea 0xac012800b0892 0x1e9c06a807881f3) (w 0x17d41fa8081091e 0x9422483a70cfa 0x1e607c800b0056 0x254c09d85b307e5)) (q (w 0x91c07f8355045e 0x16e428a864704e2 0x112407c80d502da 0x2c03c802b004a) (w 0x3e435286cb0b62 0x3fc2e9413b8892 0x5b42dc813b0cfe 0x112403c80f901aa))) (q (q (w 0x1e601580250016 0x3560e78c790005 0xa5422b82e50aa9 0x1e40fd87a70892) (w 0x3fe01580250016 0x115c07f85b10c9d 0x3e4224807903f6 0x160c01580250016)) (q (w 0x2e01580250016 0x131c32086630d91 0x18fc0b4816f0a4a 0x112400584e30d4e) (w 0x40424f83a480f3 0x24640da829c81f3 0xe9c07480011182 0x94224800b09c6)))) (q (q (q (w 0x18fa07fc01b0056 0x190409dc52b09d6 0xf541ad80d482db 0xc940128595008e) (w 0x244c22d813a81ab 0xa1406a89190946 0xe9c07480ff00f2 0x94224800b09c6)) (q (w 0x5b436740d58056 0x2c271807901aa 0x1b2206ac29d0892 0x1e406a867f02da) (w 0x112400584e30d4e 0x3561668a4080f3 0xac01283a70002 0x6c005844909c6))) (q (q (w 0x1124252807e81ff 0x26c0d840ff81fe 0x131c224852902d2 0x138c28286a708d6) (w 0x166204dc1010016 0x1b3c366863d0cc2 0x116c041861b040a 0x149424480cb0272)) (q (w 0x131c34684490a52 0x138c28286a708d6 0x6a09cc09b0016 0x11ac346813916a6) (w 0xb209cc00b0a0a 0x2c27183a70002 0x4e401580250892 0x31c2ce864e8277))))) (q (q (q (q (w 0x2c27183a70d9e 0x116c07f80790892 0x4ec09c80f880f3 0xe942828c7a818f) (w 0xdf45e6849f0006 0x11c08088cd11d2 0x203a09cc0010b2a 0x1a7c1978b7d06be)) (q (w 0x31ec2ff811311ee 0x1414235809b098e 0x237415689190d4e 0xe9c06381391182) (w 0xac012800b09c6 0x246a04dc0ff0892 0x246400d809b0932 0x138c1d380ff0272))) (q (q (w 0x112401580250016 0x1e45a7409b818e 0x246404d81b506b2 0x3fc07481391182) (w 0x138c1d3802b004a 0xae06384490016 0x134c06783b9009d 0x2c271802b035a)) (q (w 0x304466402b8892 0x1744e9404f8186 0x6a03cc8cd11d2 0x116c1cb802b01f2) (w 0x1f8c00584e30892 0x1fba005c02b0036 0x852015c7f90cb6 0xcf415d409b8c7e)))) (q (q (q (w 0x30e00589548183 0x7e2063c9cf1919 0x112c2b640cf8896 0x42e085883a81ff) (w 0x2542089c1590005 0x129443984a309a6 0x3a405984a10896 0x2a09cc9710b2a)) (q (w 0x4e44c6813b8942 0xfc449c413992e2 0x920acc96d11d2 0xb54055416989a2) (w 0x162c58b40ab9202 0x1b641c08375095e 0xc9c06086db16d6 0x11e430580250d26))) (q (q (w 0xa742e186b10c92 0x73c252849f125a 0x1f8c22d81cb03a6 0x15742ee85e10bb6) (w 0x273c3f68a1d0f9a 0x1fe44e587cf0fde 0x5b619e85610d1e 0x2ec01e88330c45)) (q (w 0x2c2c3e689cb139e 0x19543f687f90fde 0x169c2a289af0d1e 0x99c308403d867a) (w 0x15ac16781088177 0xab4158879701da 0x31400f802281db 0x234011c0ed03a6)))))) (q (q (q (q (q (w 0x1b0438a83bd011e 0x2ec36d837f0702 0x1f3c252840d082e 0x103c01140c58fb2) (w 0x23c04686d90c22 0x941c086c10a06 0x1f1c25487e3038a 0x201440485ad143a)) (q (w 0x195435c89af0ffe 0x1f643dc803d094a 0xedc4e587cf0e4a 0x274438a83bd050a) (w 0x1eb40974023867a 0x2f1c35c408f8d26 0x1a44254842881db 0x11a4047802501da))) (q (q (w 0xb4c00781cb0e2e 0x1f3c01e84a50046 0x1c541db836f1396 0x26ba007c33d13a2) (w 0x195c32882d30ab6 0x714128829c8047 0x31404740ed8d6a 0x1b641bf800f096a)) (q (w 0x2874404803d0db6 0x1f1c39289d10ffe 0x8c3e78833100a 0xcf435c880b1396) (w 0x184420b800e811f 0x1f64012808f04ce 0x1f3c419802301da 0x1ae440589d11396)))) (q (q (q (w 0x12ac3f1883d067a 0x3e252803d093e 0xdbc1cd849311d5 0x942d484291206) (w 0x3c34886930d32 0x12a401e833d093e 0xa140e28024801f 0x2ec25783bd0db2)) (q (w 0x139c2d181070b4e 0xb4c2168ac30fb2 0x273c3e7883305b6 0x28744e889cb14ae) (w 0xcf43f687f90fde 0x20f40b685dd0bc2 0x12a425587e3001e 0x12440554023894a))) (q (q (w 0x16e430d84430196 0x12b41de82850c92 0x168c05c81070006 0x20cc16d8add0f46) (w 0x4044e889cb0f9e 0x17842f185db067a 0x20f40b6845b0bba 0x129425487e3001e)) (q (w 0x8c34785a70b4a 0x19245d58024807b 0x2c5a047c45b038a 0x2dac0478381095e) (w 0xa74012869303ea 0xf4405881701da 0x8c34785a50b4e 0x178c2f085dd08b6))))) (q (q (q (q (w 0x127c3f1800f0bb6 0x24b2007c33d0952 0x1c1a007c00f094a 0x105c2f34023822a) (w 0x11e4012403d881a 0x24040ae8099011f 0x2ae496883d075e 0x139424881410885)) (q (w 0x23a205dc353024a 0x27440ba837d0c0e 0x98c23c80250ff2 0x2ec001800b12ea) (w 0x10da05dc8cd0202 0x89c34e81d507d6 0x77c324825f04ae 0x3e42d2845b053a))) (q (q (w 0x11e405d868f0fc6 0x2ee466835304c6 0x9405d82f90069 0x2ee466826308f2) (w 0x1adc1a184c9071d 0x14144b940c58d72 0x1a3c3f180f90b4e 0x406288051432)) (q (w 0x18ec1c1850d12e2 0x233405d85db0c5a 0x9400589750d26 0x2c6205dc26308f2) (w 0x3161d785db02e6 0x27443bf87491bad 0x42ab8121102e 0xddc496883d006a)))) (q (q (q (w 0x1a7c19681730d76 0xf5a076c3af1202 0x984466864908a2 0x16943838b1d08b6) (w 0xa1404881070fc6 0x2d0c1da83b70d1e 0x204c4e889cb1432 0x20f42ab8121102e)) (q (w 0x1b5428d8377125a 0x1a7c19681730d76 0x3b41d7815d1202 0x2a411f41078d6a) (w 0x2334480892d107a 0x41c4b880ed001e 0x574107897481db 0x301a083c3af05fe))) (q (q (w 0x1cdc11687e103de 0x19f43d384e308ea 0x2e42084c2bf06aa 0x153439c8575000e) (w 0x1e9c24786c30212 0xbe438881e500fe 0x41c48083af0da2 0x1e7a084c9750cfa)) (q (w 0x28c06480eb0392 0x13f41be860d17ea 0xbd429388e900f2 0x1e4424d89a70f82) (w 0xd40c588e50f1a 0x13241ad84a90006 0x11f436486cb00ba 0x1aa4496883d041e))))))) (q (q (q (q (q (q (w 0x23344ba81071202 0x25d433e81090016 0x2a02ec9750bea 0x3ae08080798e22) (w 0x1764ba805d0002 0x10c11883ff0999 0x208c25f83e91932 0x109c27980330afe)) (q (w 0x31045d3828f0afa 0x151c2df8d1b080a 0x29cc2fa894907ba 0x19f416e82630d52) (w 0x7941768355057e 0x41c48086d5119a 0x17ca084c975050a 0x15fc1914115841e))) (q (q (w 0x2f243a386770d3a 0xf42092c67d0d52 0xc8c2bf89210372 0x7640f382f3107e) (w 0x13cc21284bf024a 0x193c3238035086a 0x83c23784a90a2e 0xce400585f50b7e)) (q (w 0xebc33e8109022a 0x41c48086a90daa 0x25d2084c28512ea 0x42400080eb81d6) (w 0xa7c36f405d80ba 0x25b4474837d1442 0x1e4c24d851f05ea 0xcfc0c5805d119a)))) (q (q (q (w 0x4543a8878b143a 0x25d40838901006a 0xc25480010212 0x176254803505f2) (w 0xd6c10783870245 0x41c480805d12ea 0x252a02ec9750016 0xbd401a410787f6)) (q (w 0x98c28d80ba8213 0x1a3c480803f02c2 0x424474818906fa 0x1b54496883d075e) (w 0x842084c05d0d6a 0x740af8265036e 0x209c53180910146 0x70c1db89d317ea))) (q (q (w 0xdf44e889cb0efe 0x6ec2c287a0803b 0xdf436d82ad14c6 0x60432c40918d26) (w 0x171c25780910a3a 0x1b6c599842f0242 0x202c40b8c8d0d76 0x76349837d003a)) (q (w 0x174496883d1bae 0xd408482410aae 0xcf403788cc8123 0x1f8c2c980f880df) (w 0x4261fa88490c5a 0xc0f484e50a59 0x1ffc0bf8187143a 0x24434986b909fe))))) (q (q (q (q (w 0x1922091c05d00de 0xff431f821508ee 0x1414565848901ee 0x31bc3f0845b01f2) (w 0x2af421e857d1882 0x64c40181230bb6 0x4242d5894b08b6 0x24430388e906fa)) (q (w 0x10140f2851b00de 0x1ad436a82630b7e 0x233434083af00ba 0xdf40b0812081ef) (w 0x273c35d87ed143a 0x426349868f0fde 0x24b441e80f7047e 0x174466806f0aae))) (q (q (w 0x146c05d80ec81ef 0x17435a86d504c6 0x60c0944123875e 0x28741dd812102ea) (w 0x1fe44e589d10fda 0x1a3c3f789cf0d76 0x61c26f41258d26 0x1ec43e98793007a)) (q (w 0x1b042eb8023088e 0x1fe44e581250702 0x1fbc4e786bb085e 0x8e34989af0d1e) (w 0xb1429a82d509dd 0x5640fb8744807b 0x1f8c40d82b1022e 0x2c2c09884ab093e)))) (q (q (q (w 0xf4001804f17c6 0xa24046836f03c6 0x6341de83bb050a 0x1f3c35d802300da) (w 0x27444e5874b139e 0x2642ed88e90f9a 0x1fb43fc87ef0156 0x1a4c34789af0212)) (q (w 0x3dc16681010aae 0x24b402e806f0122 0x89c34e4023907a 0x14bc324875304b2) (w 0x16fc1c181e3053a 0x2fdc217872080db 0x31cc3e78c8d17c6 0x7340e489a7139e))) (q (q (w 0xa241de8a790f1a 0x1f8c0ac845b00da 0x1b54093804f093e 0x20f449680f7059a) (w 0x1bc048818d0112 0x13d40be404f80ba 0x18fc07d80cb0232 0x182c324806d852a)) (q (w 0x1c642ed84af0db2 0x273c22d8c8d0d76 0x1e343f180f9143a 0x1a4c14483bd0f16) (w 0x22449680f70b7e 0x1740378091031a 0xa7401e408d8006 0xc046838303c6)))))) (q (q (q (q (q (w 0xdbc1bb8901009e 0x17403780910202 0x111c2d1404f91d2 0x171c257842f0242) (w 0x273c36d8b330d76 0x1e2c3c68a1d134e 0x63402783b709fe 0x155c349892d107a)) (q (w 0x3dc02e806f0122 0x1aec25785a2809f 0x269c4e78b33088e 0x1a4c3c5878d143a) (w 0x1f8a046c5df0bca 0xa144e581f508b6 0xed40ba81830252 0x24407b85bf076e))) (q (q (w 0x20f4496805d00de 0x1e3404680c68133 0x244496883d0132 0x23607b805d00de) (w 0x182c324818500d9 0x2f8c36c845b0006 0x1c9c25787e301f2 0x201464686bb0bb6)) (q (w 0x111c3b589b7143a 0xe0436089010c26 0x1a4c046836f06ee 0x1bc04880f70b7e) (w 0x1b641e892d00ba 0x19245f1860b191d 0x1e3422d8a1d139e 0x61c1de87e30f16)))) (q (q (q (w 0x1c1c00187bf093e 0xdbc1c0803d0c26 0x3b42df81010d26 0x1b414e81e30706) (w 0x8c00e88e9009e 0x1bc04880f70aae 0xf641e892d00ba 0x2361db811f0769)) (q (w 0x1aec090881713a2 0x23204cc693139e 0x1b401e80990f1a 0x8c00e88e9009e) (w 0x1bc04880f70aae 0x7641e892d00ba 0x78c2a08b03099d 0xa1c00185db01da))) (q (q (w 0xed40ba8c8d050a 0x205c40889d1139e 0x1f8c47481590c1e 0x1a4c1bf80c1093e) (w 0x174037809101ee 0x244254801c8047 0x76011805d00de 0x122447484fb176d)) (q (w 0xa43f0846d1062 0xa0c1f882c1080e 0x252c22d80f90b66 0x1ffc2d285ad143a) (w 0xd04617853906f6 0x25c400782630a36 0x1ad436a801d0002 0x2402011c3af00ba))))) (q (q (q (q (w 0x8c05d8123018a 0x400782630a36 0x17435a801d12e2 0x11e2000c3af0daa) (w 0x98c00080250952 0x3e0758971001e 0xa740e281b9132d 0x760008025075e)) (q (w 0x3744e783d908bd 0x2bbc3f7890106de 0x33543478189007e 0x20f41d7810312ea) (w 0x8e0008025125a 0x86a01ec2fd0fc1 0x8543f680a303e2 0x12c0f0868f001a))) (q (q (w 0x8c08187e119aa 0xebc14e85b105fa 0x23a400e894b0b5a 0x2334000802505ea) (w 0x3c436897105f2 0x13c0508022809f 0xbd447482f9119a 0x25c400e894b0b5a)) (q (w 0x18200ec00f10da 0xfc1ac835706de 0xc100833b12ea 0x24044e786af05a2) (w 0x20f4347816b0fde 0x8e0008025125a 0x71c168813f15dd 0x20f40b580231202)))) (q (q (q (w 0x9040008025125a 0x12ca011c5a71bae 0x13e34280870a26 0x97c5c0844109e5) (w 0xdbc0e386cf0cba 0x1be41ac813506ae 0x25d401f8aef0016 0x9400182010676)) (q (w 0x1a3c3f789cf0002 0x24b441e816b1202 0x17f45ef803680bb 0x33fc02581e100c6) (w 0x1740eb82d50fc2 0xbe4466816b1202 0x23a434787ef14ae 0x1514011829d05ea))) (q (q (w 0x24b441e801d0b4e 0x3e4b8800f10da 0x7616d8d3f05a5 0x12741f7810710d9) (w 0x8e23f849f0936 0x21b4388800b04a1 0xde17a8001004a 0x11e44ba805904c5)) (q (w 0x25c400080250016 0x840b84059801e 0x2bcc0ca8bf103a2 0x295c1a085e311e2) (w 0xdc0074021939e 0x6642d6894a806f 0x267c19c863f007e 0x98c023884306de)))))))) (q (q (q (q (q (q (q (w 0x20f435186f90fea 0x23a44b8800f125a 0x4012854b006e 0x15c4cb818e808f) (w 0x16b41e9894b0372 0xebc0e780d704a6 0x25c44ba85e30682 0x94023825110da)) (q (w 0xdc474800f0002 0x11c128886d0482 0xde0078001004a 0x1fbc131802110d1) (w 0x1642538a3d0b9a 0x24b441e80370b4e 0x25c40078001004a 0x8623c815c801f))) (q (q (w 0x239c21982090c91 0x27cc04085f70292 0x1ab40ae88030dc6 0xebc32f86ab0d5e) (w 0xde0078001004a 0xba441b85a907e5 0x4012800f008f 0x11fc65f4059806e)) (q (w 0x3c02c8001004a 0x2d4058811080bb 0x240402b82c90826 0x265c096886d0732) (w 0x24b441e897504a2 0x58c474868900ba 0x16dc30a89530fc2 0x55c2cf8001004a)))) (q (q (q (w 0x18602c800f07ea 0x167c415860103f9 0x20b4302880280db 0x7b40ed87e10466) (w 0xecc030406d80da 0x4012800f00ba 0xfd40ab803c80c3 0x16dc030880313ca)) (q (w 0x1641fa8c11006e 0xf60008025001e 0x239c0ed89e50fb9 0xf41c180af00da) (w 0xfd400080250b6e 0x3c02c859f006e 0x57424d8478807b 0xebc02e896d007a))) (q (q (w 0x11e201ec001004a 0x942a58593132e 0x16400783f50002 0x13e201ec03d04c6) (w 0x11e4214845b0a16 0x269c6df893280bb 0xab43c5878d13ba 0xdc4cb805c80c3)) (q (w 0x3c00080250b3e 0x1e6c160809c80bb 0x944436805d0b76 0x19f400080250b6e) (w 0x94023800f007a 0xde00780370002 0x164c24d8479032d 0x40128cbf0a96))))) (q (q (q (q (w 0x16401b800f07ea 0x941d78020806f 0x11e413140218002 0xa01ec001004a) (w 0x8c4b6404785aa 0x1abc01f836f0cce 0x24b423c8cd50042 0x2c41e803d006e)) (q (w 0x8e0008025075e 0x116c02985f907dd 0x8a01ec47907f6 0x16fc01e894b0b56) (w 0xdc007825110da 0x401280210d5e 0x81c10a40238016 0xe841f380090052))) (q (q (w 0xa7429786b10522 0x78c2df84790706 0x401282df0046 0x200a011c037001e) (w 0x1bc431f84e90742 0x16fc23c8b1101b6 0x8c47486870736 0x401280210d5e)) (q (w 0x8e1068021801e 0x176c293808b14dd 0x13541d886bf0126 0x4012892d107a) (w 0x62c01188e9001e 0x1fbc4e7836f0042 0x25d2014c7f70f82 0x162c3058029022a)))) (q (q (q (w 0x155c385854903e6 0x401286af001e 0x239441e892d006e 0x32405e89d116ae) (w 0xcec4e58bf513a6 0x1fb43e688cd0006 0x8c47480210d1e 0xf661a83128053)) (q (w 0x133401fc04304b1 0x14bc04480570ea6 0x16ac383894b0706 0x3240e3803d0052) (w 0xa141bc840b017a 0x2d5c5e289d317ea 0x3c4e889cb11ca 0x2334001833b055a))) (q (q (w 0xdc010802311d2 0xef2014c83d125a 0x22404a83b100c2 0x9641ab806912ea) (w 0x7c4021824f04ae 0xa742668193087a 0xcec00781e30706 0x15c34785a51016)) (q (w 0xc0c584a71296 0x1c4441e892d119a 0x23a401b80290ff2 0x1bc201ec0210046) (w 0xe7c289804f0c72 0x1abc14a863f054e 0x3cc2c8404f8d0a 0x187c30b80871006)))))) (q (q (q (q (q (w 0x1ec40140538d0a 0x1ac085405999da 0x81c40180090b22 0x16430f861700a6) (w 0x7c4021824f06de 0xdc0078193042a 0x840c5802311d2 0x9434280030676)) (q (w 0x15ba004c0570002 0x25d462186f90552 0x14442898b570762 0x26dc14487c50f1e) (w 0x7645fa8afd0fc2 0x13c00481c703ce 0x25b44a58685007a 0x126c25387110b4a))) (q (q (w 0xa43fc880b0d1e 0x20f4001818b0676 0x1abc010800f125a 0x23341568001004a) (w 0x2cd2004c02311d2 0x240078cf903ce 0xf633e846e8053 0x12a44368029132d)) (q (w 0x164438e40298042 0x2c6c1b780e300b2 0x9b2029c68514c6 0x27744e7878b17e2) (w 0x12c3f040598ef2 0x14c0f88215101a 0x8b400a40538b7e 0x12c08687e10b22)))) (q (q (q (w 0x23a40298043042a 0x13c34285bf0d5e 0x840c982e8809f 0x164027800f0b7e) (w 0x265c436801919f2 0x94496883d0952 0x335401080370002 0x8c4748975075e)) (q (w 0x2334004803d0052 0x17f43f04037801e 0xa740eb82d50366 0x9401480370706) (w 0x6004800f0002 0x26254824110d9 0x601080b70001 0x2616680090041))) (q (q (w 0xc0c4058239166d 0xad42f88c9f0e92 0x292007c69906e2 0x1e2c3c68781134e) (w 0x1c4c0548059001e 0x334c10789750952 0xad41b88009119a 0x23a4000890102ba)) (q (w 0x20f449680210046 0x262508001875e 0xe401d8b1b1051 0x8e22b8c328043) (w 0xa606480bd0e41 0xde3f980630345 0xda01cc33d0ca5 0x89c0ad85ed0232))))) (q (q (q (q (w 0x75c192841f084a 0xe400c833d0672 0xebc5ce833b0006 0x47421a8966806f) (w 0x67c14d814f013e 0x340402f80510a62 0x87c0d1403b83ae 0x4643f9808700c6)) (q (w 0x11201ec1d70236 0xec01e81430012 0xe46808019006e 0xc941d78b9d03ae) (w 0xcec001833d0672 0x64004800a8033 0x1294004801a8033 0x129400040378002))) (q (q (w 0xee27480248073 0x246201ec00b1245 0x20e400040458002 0x1462ca8000809f) (w 0x180a029c1e70879 0x2040204059853a 0x17615284ca8083 0x2bba030c2c70c39)) (q (w 0xd1c02d40698032 0x1b6357802480b7 0x92037c6850049 0x1ab4012407b8d56) (w 0x2262db80248103 0x92045c6ff0049 0x152c012408d8dd6 0x24e30b80248123)))) (q (q (q (w 0x9204ac61f0049 0xe4c01240998a22 0x27e1ca8024813b 0x92050c39f0049) (w 0x111401240a3873a 0x2ae2768024814b 0x92057c6f30049 0x1bc401240b18dde)) (q (w 0x963768024816b 0xb5a05bc6d50a31 0x46c00140bb8daa 0x30608c8002817b) (w 0xa062c11d0005 0x52c00140c781a6 0x32e0a380028193 0xa069c0d90005))) (q (q (w 0x17c001406380c6 0x35e272800280bf 0xa06cc4910005 0x55400140db82a6) (w 0xe0a7800281c7 0x382035c12700d5 0x273c05340e1824e 0x29e3fc87ef1396)) (q (w 0x2fea075c0950161 0x8c20440ed8c7e 0x116c043863f00aa 0x31c3f340558b86) (w 0x2ac04340f781a6 0x40e05e815a81f7 0x88c03080c50641 0x16740b34061808e))))))) (q (q (q (q (q (q (w 0x38e02f80e2818b 0x1d8a083c4a910b5 0xbec03c41098b3a 0x43624d8d188217) (w 0x1ec08ac48b0aa1 0x45e044866f0102 0x45208cc095015d 0x23c08b80e70112)) (q (w 0x116c2258a2a822b 0x274043411b8b86 0x27dc65e411d813e 0x47e25180170972) (w 0x702090c0950732 0x33ac05a4123894a 0x2e0c08f806f02fe 0xd0c35f880b13a2))) (q (q (w 0x18ac21f85db0992 0x18bc31885cf0c5a 0x48c32983a9023f 0x12e425e80d700fe) (w 0x18b421f800b0886 0xcfc1c141258b9e 0x492093c051009e 0x46c092c2f705f2)) (q (w 0x1a4c4d5868e8253 0x4be2518974825b 0x112c28481190159 0x5a403780248233) (w 0x4be0978954804b 0x18bc230811d015d 0x1140d68169002e 0x1274251886d12da)))) (q (q (q (w 0x32f2098c08f0fc6 0x48209ac08100f6 0x18ac2e786310c5e 0x125c2bb894d004a) (w 0x10fc09a894b011e 0x1bc24441218262 0x1002098c48b02d2 0x122c00a80130796)) (q (w 0x27408c40138e52 0x170c090409d815a 0x2ac17180ae8233 0x193422d808f01da) (w 0x464090845b011e 0x4fe24b80448233 0x48422d808f13ed 0x50608c86310c56))) (q (q (w 0x116c026809d002d 0x50425c800b024a 0x27604781190242 0x274000811f0ca5) (w 0x12e425e80d70ac6 0x48408c80950282 0xd2000c00b011e 0x4a442d409d8072)) (q (w 0x48c25288770166 0x276000809d0016 0x272c4c582f111d1 0xd246108ad31016) (w 0x274131804512ea 0x35c00085db0016 0x4662bb8846813b 0x2c097409d813a))))) (q (q (q (q (w 0x4861a1804e823f 0x64446382f71226 0x253442580f511c6 0x47c34984a3092e) (w 0x35c25d84b90002 0x49407640f5813a 0x40058121009a 0x6b42b1808501ae)) (q (w 0x3d425c845b002e 0x6b4038411f813a 0x2c4ba892301ea 0x406b81270972) (w 0x19ac14540f5813a 0x25b42d989711096 0x252c24e85ab0b5a 0xefc00b846108b6))) (q (q (w 0x98c0228349035a 0x176c04e80f5023e 0x35c25d84b90002 0x3d617c8122813b) (w 0x2742258045009a 0x400580d7024e 0x4e2f48012813b 0x245c48d85a7109d)) (q (w 0x116c009805101d2 0x17a4028411f8b4a 0x125c08f8913197a 0x14ca08fc0450946) (w 0x4cc2a9815102ee 0xbdc03b85e9078a 0x2864347811f075e 0x132434986b7100a)))) (q (q (q (w 0x10fc000809d0bb6 0x10fc08f844b034e 0x201450c868f013a 0x176c26486930d6e) (w 0x112c1d140778002 0x4ba08fc45b013a 0x47e08f800b00ee 0x310c08f80511245)) (q (w 0x2c000809d00ee 0x14402e8922813b 0x47e2ab800b013a 0x2543258273015d) (w 0x21dc4bf81690ac6 0x116c00584a5092e 0x47e04e811f011e 0x192c25c80b70119))) (q (q (w 0x21da046c09d002e 0x85c03940b78952 0x11b40ab83ce80e7 0x87c18d41258cc6) (w 0x24404580b0824f 0x154401283f28163 0xb2416387e48253 0x4ce2528044825f)) (q (w 0x35820a0c1690169 0x45c05841438156 0x2c60448091023a 0xc720a3c1ad09ed) (w 0x49a0a4c0470182 0x522093c06d0146 0x118a0a4c06d0142 0xbd4231414b85f2)))))) (q (q (q (q (q (w 0xe643ea8086829f 0x31ac23080b082a3 0x143a0a9c0910c9a 0x4e4469408d811a) (w 0x294400541398296 0x186163806082ab 0x1c20abc4610de9 0x25ec4a88169011e)) (q (w 0x29440a284970946 0x2940a9407192e2 0x118a0a9c2a50b62 0x158a038c13900e2) (w 0x2542b141398156 0x128c0b4802512a2 0x125c0c8897b0d22 0x21cc0aa898d00e2))) (q (q (w 0x5660a588d30072 0x25c20adc0770a49 0x14a20accb9902b2 0x2543de80ad0076) (w 0x46c03b83c506c2 0x5544c68dc700ba 0x5760ac891f014a 0x2b402a80ab0a55)) (q (w 0x1dc2e78095098a 0x371c02e811b08b6 0x56448f80a502ba 0x53c0aa898d11de) (w 0x1a4c0c8897080ab 0x5544c6805500e2 0x1c6477814b11a6 0x1c417880e900a9)))) (q (q (q (w 0x42463580b080ab 0x3aa038c08b0b3a 0x152045c06d0146 0x284043405594a2) (w 0x1b403040a18502 0x6e00d887680c3 0x92042c0850271 0x288a055c07b0126)) (q (w 0x176c03b82850822 0x2442ce80c50c9a 0xec29240b188b6 0x600085bd0077) (w 0x16f409880f30279 0x943388081091a 0x2ae055816900de 0x31626e85e107ed))) (q (q (w 0x1c8401482b31615 0x72c0e98be317de 0x3143f78245139e 0x2442e940298d1e) (w 0xd8401d8916818b 0x116c3588077078a 0x23c02284a31226 0xa61a480288077)) (q (w 0xb0a01dc03b0079 0x18fc0118093098a 0x116c042818f01da 0x128c48980570b86) (w 0x11401e803b0d6a 0x28405a4023811e 0x5a4037806d004a 0x24404280ec804b))))) (q (q (q (q (w 0x4cc430403b88b6 0x139a011c02300db 0xfdc4d780dd09ae 0x1fbc52b83c90fb6) (w 0x1a3c3fc89cb017e 0x24c400280688127 0x24c2f0849711d6 0x8405f8bef046a)) (q (w 0x272c3f689dd0032 0x1a3c3f789cf0ff2 0x51402f8156800b 0x49c0434021853a) (w 0xa034c0470292 0x34c03180870182 0x1a4336812f0116 0x22f40c488bf008e))) (q (q (w 0x840a28005104a 0x39c65e400385f2 0xf141b0824d026a 0x169c2d680c500ee) (w 0xb0a001c1450006 0x141fb88c70bb6 0x26ea002c29d0946 0x128c00285a70162)) (q (w 0xbe4001834309b6 0x116c00082c28007 0xc6a64001853a 0xe92001c04505ea) (w 0x23c0018005827e 0x116c0ad82c28007 0x18e0d587d48043 0x20d449380a911f5)))) (q (q (q (w 0x18c01284a311c6 0x5a4022829d0042 0x1a6001808f05ea 0x24404380830285) (w 0x40558063012a 0xc034808f02d2 0x15da000c0550046 0x6c14e808f0042)) (q (w 0x15400181690002 0x60118045094a 0xfec07683ef0121 0x23c1dc845b010a) (w 0xee047803a8007 0x1a6440585a70ea9 0x20d447d83350312 0x158a034c34111c6))) (q (q (w 0x940348021052a 0x154251808f00c6 0xc17a81690046 0x23c08f8458804b) (w 0x5a401284a312aa 0x402280550006 0x288a002c0050007 0x1494142817f0992)) (q (w 0x23c22d8021002e 0x129400d83410bc6 0x128c313800502d2 0x11402a80010006) (w 0x217a000c00b0046 0x5a443240038152 0x143c294845b000b 0x9604a811a8047))))))))) (q (q (q (q (q (q (q (w 0xa4c05284610119 0x5a408e81af013e 0x2943ea40638002 0x18c000811d035e) (w 0x2cc02e884680c7 0xebc1d68023013a 0x417d82f7014a 0x9400280ae8047)) (q (w 0x29401180ad012a 0x16031800105f6 0x194a011c06f0281 0x6000800505f6) (w 0x1607180df0225 0x164a000c00b0001 0x128402240638122 0xb2408140698002))) (q (q (w 0x1a3c250802a80ef 0x1a617d80688057 0x1c42043c4a71391 0x25fa000c00100d2) (w 0xa9403840698932 0x26405a40718122 0x112040c06f0102 0x402889230276)) (q (w 0x6e4260408b85f6 0x4028849b1236 0x2c17d8922811b 0x25625481c08127) (w 0x191204cc08b0e21 0x22c04c801b0016 0x7c23d801c8117 0x202c4e5850105b6)))) (q (q (q (w 0x29dc40287c7194e 0x178c0e783470002 0x2c3c080824300aa 0xd1c53b880b1396) (w 0x7602a8001039e 0x73c0e08ad50089 0x453b880b1396 0x14ca00fc055068e)) (q (w 0x202c4e589ff05e2 0x154000834714ee 0x76045801d003e 0x7446b8a550015) (w 0x4ac17a83ac803f 0x7452a408b8d6a 0x112c0df86968133 0x154c22d82f50256))) (q (q (w 0x27e02a85a50b4e 0x27c1df8341147d 0x1542f186b50002 0x26400f801d075a) (w 0x1542d3808c803b 0x7c253802a803f 0xd1402a81cf105e 0xbec0008051003a)) (q (w 0x25408580b6803f 0x25200fc001003e 0x2c3c62b82f505e2 0x4114880b1396) (w 0x7400f8055039e 0x230408588d6803f 0xae00f800100a2 0xac08382fb0115))))) (q (q (q (q (w 0x144049401f803e 0x112015c01f0002 0x29dc40589cb029a 0x22e0008055068a) (w 0xae00e802b05f6 0x176c04e89ef019d 0x2c4aa805500ba 0x12ac3b889d7039e)) (q (w 0xf400d80550832 0x7400f800100a2 0xbc442e408d8056 0x272c587808b0832) (w 0xac0468a771016 0x15400081cf068a 0x27c347402b803a 0xd2c53b88051432))) (q (q (w 0x154000800b11ae 0x7400f802b075a 0x21b200fc0fd003b 0xae254804505f6) (w 0x40e082f90039 0x22e252801d05ee 0x22c131408d808a 0x234225801d059a)) (q (w 0x182c4b9401d803e 0x1a4c59986db09f6 0x22e13d80ba803f 0x110a015c4a10055) (w 0x841b083c50a0a 0xa82010c29d0d62 0x4cc0e0408d8bde 0xf204ac0010127)))) (q (q (q (w 0x11406a88c10336 0x25604a800100a2 0x129400d409985f6 0x5ea050c099013f) (w 0x216c06880290b4e 0x7402a88631032 0x2640508577012a 0x129409b4099894a)) (q (w 0x264050c00100a2 0x254225807e8133 0x3e4436407f8132 0x16b44a582fb01fe) (w 0x1fc46680290b4e 0x24b441e809500aa 0xa604c800b12ea 0xeb203fc2fb013d))) (q (q (w 0x284068809585f6 0x1fc01481a9003a 0x4028803d00ff 0x3bc0a28122807b) (w 0x2304014801d1492 0xf4050805100fe 0x1743f1403d8002 0x14601e80450bb6)) (q (w 0x1fe01e82f70089 0x3e450e836f003d 0x9242d285a71296 0x1eec34784ab0ffe) (w 0x240403f88cd014e 0x414496883d00aa 0xa402281a9003a 0x144000800b12ea)))))) (q (q (q (q (q (w 0x1200fc03d10da 0x234230805f0092 0x12040d481050896 0xa409684c9000b) (w 0x114028800112ea 0x2c00f807f003a 0x172000c03d10da 0x252c0028049813a)) (q (w 0x7c03f80010b5a 0x114014801d00aa 0xf402282fb007a 0x162ab80018056) (w 0x200ec5c10001 0x19f4000401f87be 0xf634080008053 0x2028c1e50001))) (q (q (w 0x16fc00040558bea 0x1fe1c1800080bf 0x2002c0050b5d 0x15d4000408d8afa) (w 0x27e2fb80008133 0x2050c3e30001 0x304400040a783b2 0x2ae20180008153)) (q (w 0x2058c2250001 0x2c0400040b39886 0x2de2978000816b 0x205fc4550001) (w 0x14c000405980b2 0x30611b800080a7 0x2062c3f50001 0x58c00040418082)))) (q (q (q (w 0x9e0138000819f 0x204bc0970001 0x145c00040d18416 0x3560f1800081a7) (w 0x206ec21d0001 0x4c00040df8742 0x1ce03980008027 0x2071c1250001)) (q (w 0x244067400181ca 0x1c440398086819f 0x7c0464087821a 0x39e043805c81cb) (w 0x16c4225809d02c9 0x852073c08701ce 0x116c1fd829d06ba 0xd406a807f00ae))) (q (q (w 0x16c4460812b094a 0x640274035808a 0x24c039802c8033 0x21c07380350032) (w 0x159a038c071006b 0x114252885b00e6 0xfc4071848881d3 0x2e0c04480c502d2)) (q (w 0x2182030c04500c2 0x18425280e380ca 0x18601d80e9008a 0x218443188190005) (w 0x246a001c045094a 0x38c01c849900c6 0x31462a86530006 0x3a4030803b008a))))) (q (q (q (q (w 0xe043803500e2 0x30201ac2fb0232 0x9dc0274061808e 0x1140308b4f00c7) (w 0x4ac00c8b4e80c3 0xc01a804500c2 0x2440478026806b 0x2440478128804f)) (q (w 0x45a030c089018a 0x314048808f012e 0xd4030c0610cbe 0xe04385b10006) (w 0xd606b80d91195 0x235c09080951181 0x21c0a940718006 0x22409580268113))) (q (q (w 0x211a038c071010e 0x644239408985f6 0xc07380890d26 0x64446e408980e2) (w 0xc3498089008a 0x1a2044c0710032 0xb0c04e80b3072e 0x6c22582a508b6)) (q (w 0x248c6e4897505f6 0x64043808912ea 0x54c022406980e2 0xf0c3d485a28113) (w 0x2f8c13e84a3000a 0x33400686d317ee 0x353c4db880509b6 0x1604480270692)))) (q (q (q (w 0x23ac42e807311c5 0x23a424b84a50946 0x194a002c087000a 0x142d880610076) (w 0x1a40388003010e 0x2fc02081148007 0x16c4047806108b6 0x112002c0c50122)) (q (w 0x1400182f701ea 0xe043800b010e 0xa002c09305e2 0x2302002c005019e) (w 0x12006c8d70242 0x392001c00305ea 0x1606a801d06c2 0x9e337865f0151))) (q (q (w 0x143a01dc07f00b9 0x17422d844b013a 0x4a020c3ed0352 0xa4c661839701be) (w 0x143c200819d07de 0x741f6844b08b6 0xa4c16140618006 0xe5c194801300d3)) (q (w 0x74030801f01f2 0x21b41f6845b0896 0x4e02084c909b6 0x6741498bab0c99) (w 0x112c292850f09f6 0x2dac3ff8a1d0092 0xec22d801d0696 0x4c34983ed0082))))))) (q (q (q (q (q (w 0x1224013848a8027 0x204011867100f6 0x5a40378075023a 0x3ea00fc3ed014a) (w 0x27c035852b00fa 0x9402e80ab015a 0x116c01d80a50082 0x274034402587da)) (q (w 0x27401240278652 0x7c1f783ed00ba 0x9a009c0130006 0xfb434b845b0896) (w 0x51c25c8b5a803f 0x1a5c22d801d16aa 0x7c1f783ed0082 0x4e0098003003b))) (q (q (w 0x25d400984a510ed 0x1e4001801d0026 0xc4070401385f6 0xbec0098118803b) (w 0x7e0a181508027 0x1bc24486710045 0x18c404c402582d2 0x8c057866f0c6a)) (q (w 0x4c049402382d2 0xc6009806c804f 0xe9408c808f0041 0x12c400d8065092e) (w 0x11401c80370012 0x6e0098031004e 0xb0c4da80510045 0x116c00b8525013a)))) (q (q (q (w 0x2e0c08c8169011e 0xf401380450e22 0x372c00bc0130036 0x8600980448037) (w 0x12c017803f0429 0x8e00b800301aa 0xf9c05d805701b9 0xc00b841d084a)) (q (w 0x96420f808a804f 0xbe0018c0307ce 0x1214027804d0a59 0xe640588111064a) (w 0xfec06e801507de 0x9c0178057000a 0x19c02c8649011e 0x2dc01580230796))) (q (q (w 0x1fc02f80d5053a 0x4ec00180170026 0xbd400b40058042 0x63a002c005002b) (w 0x840258b4f0142 0x26a011c0170026 0x15c3ef87791266 0x2d3c016805b028a)) (q (w 0xab4417890f0336 0x4c010801711ba 0x14940b483ee804f 0xc047845b07f6) (w 0x9c5a7802f802e 0x17c01187e7014e 0x8400984a1000a 0x14095804d1246))))) (q (q (q (q (w 0x28c47d40278026 0x3c0b48025003e 0x1e343bc89bb0036 0x64047805b0946) (w 0xc01080170106 0x842518834801f 0x3c25189268037 0x30a007c0210036)) (q (w 0xb0a007c00f0946 0x214017863f013a 0x3c00dc017011e 0x4c01080190b92) (w 0x4ac0138009001f 0x1a3a002c013000a 0x84417890f0406 0x54002401f8026))) (q (q (w 0x9609d8020800b 0x43f380a70169 0x2d3c009805500a6 0x2c00480130042) (w 0x32c12c4001800a 0xcc02180e104ae 0x35414e80b7021e 0x1600b800300fe)) (q (w 0x11c436c85810f59 0x1a4c00f8b6b09f6 0x244c22d801b0a5a 0x287440281450946) (w 0x8c3b589b701c2 0x17c00285c913a6 0x248c02680010172 0x230446e82ad0056)))) (q (q (q (w 0x4c00b80210006 0x12001c01705ea 0x4aa002c00100be 0x24002800b801e) (w 0xe00a80130006 0x74019805f0119 0x83c36580c901c2 0xa4068805501a6)) (q (w 0x1d0a000c0010006 0x2d3c0a280f701e2 0x2304008819b005a 0xe0108013002e) (w 0x4001801b169d 0x248c01580130042 0xd406d40038026 0x2f403b8145018e))) (q (w 0x64031800d008e 0x162002c013002e 0x1404780b700ce 0xc0048001000e) (w 0x4c00180090016 0x5a000c025002a 0x105f2 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h59 h60 h64 h84 h92 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z952 84),(R Z1865 u108 108),Z2796⟩,⟨⟨(R u71 Z327 71),Z3964,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),Z2183,(R u121 Z2981 121)⟩,⟨⟨Z546,(R Z4056 u106 106),Z546,Z546⟩,Z1468,Z2401,Z3300⟩,⟨⟨Z761,Z4146,Z761,Z761⟩,Z1563,Z2595,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1053,(R u101 Z1898 101),Z2843⟩,⟨⟨Z387,Z4001,Z387,Z387⟩,(R u120 Z1223 120),(R u60 (R u44 Z2235 44) 60),(R u57 Z3124 57)⟩,⟨⟨Z644,Z4074,Z644,Z644⟩,Z1498,(R u44 Z2442 44),Z3336⟩,⟨Z796,Z1597,Z2645,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1089,(R u101 Z1940 101),(R u120 Z2901 120)⟩,⟨⟨Z452,Z4019,Z452,Z452⟩,(R u121 Z1270 121),(R u101 Z2313 101),Z3188⟩,⟨⟨Z687,Z4100,Z687,Z687⟩,Z1515,(R Z2487 u108 108),Z3441⟩,⟨(R u65 Z849 65),Z1656,(R u84 Z2689 84),Z3762⟩⟩,⟨⟨⟨Z289,Z3945,Z289,Z289⟩,Z1129,(R u120 Z2057 120),(R u121 Z2932 121)⟩,⟨⟨(R Z491 u106 106),Z4037,(R Z491 u106 106),(R Z491 u106 106)⟩,(R (R Z1363 u28 28) u59 59),Z2354,(R Z3237 u59 59)⟩,⟨⟨(R u7 Z713 7),Z4120,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1540,Z2554,Z3545⟩,⟨(R u84 Z902 84),Z1751,Z2770,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z997 84),(R Z1870 u108 108),Z2804⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,Z1196,(R Z2217 u108 108),(R u121 Z3039 121)⟩,⟨⟨(R Z567 u28 28),Z4060,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1474,Z2412,(R Z3313 u124 124)⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1569,(R Z2615 u59 59),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1060,Z1905,Z2858⟩,⟨⟨(R u1 Z398 1),Z4005,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1228 120),(R u60 (R u44 Z2242 44) 60),(R u121 Z3138 121)⟩,⟨⟨Z653,Z4080,Z653,Z653⟩,Z1502,Z2463,Z3382⟩,⟨Z800,Z1602,Z2650,Z3675⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3927,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1105,(R u37 (R u7 Z1974 7) 37),(R u120 Z2908 120)⟩,⟨⟨Z457,Z4023,Z457,Z457⟩,(R u121 Z1280 121),Z2329,Z3205⟩,⟨⟨Z696,Z4104,Z696,Z696⟩,Z1519,(R u57 Z2503 57),Z3449⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3780⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3949,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1141 7),Z2086,(R u121 Z2936 121)⟩,⟨⟨Z503,(R Z4041 u106 106),Z503,Z503⟩,Z1393,Z2369,Z3256⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1545,(R Z2565 u58 58),Z3551⟩,⟨Z907,(R Z1762 u106 106),(R u120 Z2780 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1005 84) 92),(R u37 Z1879 37),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z342 7),Z3972,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u120 Z1212 120),(R Z2221 u108 108),Z3105⟩,⟨⟨(R Z594 u108 108),Z4066,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1485,Z2420,Z3322⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1586,(R Z2620 u59 59),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),Z1931,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z422 65),Z4009,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1244 57),(R u37 Z2281 37),(R u121 Z3149 121)⟩,⟨⟨Z673,Z4087,Z673,Z673⟩,Z1506,Z2471,Z3388⟩,⟨Z805,Z1608,(R u120 Z2674 120),Z3742⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3936,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1112,(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z462,Z4027,Z462,Z462⟩,Z1305,Z2341,Z3209⟩,⟨⟨Z700,Z4108,Z700,Z700⟩,Z1530,(R u121 Z2525 121),Z3473⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R u101 Z2736 101),Z3795⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3953,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),(R u44 Z2118 44),(R u121 Z2940 121)⟩,⟨⟨Z523,Z4045,Z523,Z523⟩,(R u92 (R u84 Z1425 84) 92),(R Z2376 u106 106),Z3260⟩,⟨⟨(R u71 Z742 71),(R Z4134 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1554,Z2586,Z3568⟩,⟨Z917,Z1799,Z2786,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,Z1028,(R u37 (R Z1888 u5 5) 37),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1219 84),(R u44 Z2227 44),(R u57 Z3112 57)⟩,⟨⟨Z628,(R Z4070 u106 106),Z628,Z628⟩,Z1494,Z2434,Z3328⟩,⟨Z788,Z1591,Z2641,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R u101 Z1936 101),(R u120 Z2894 120)⟩,⟨⟨Z440,Z4015,Z440,Z440⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z681,Z4091,Z681,Z681⟩,Z1511,(R Z2483 u108 108),Z3424⟩,⟨(R u1 Z817 1),(R Z1630 u64 64),(R u120 (R u84 Z2680 84) 120),Z3753⟩⟩,⟨⟨⟨Z189,Z3941,Z189,Z189⟩,Z1125,(R u120 Z2053 120),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4033,Z477,Z477⟩,(R Z1313 u58 58),Z2347,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z704,(R Z4114 u106 106),Z704,Z704⟩,Z1535,Z2542,Z3505⟩,⟨(R u84 Z894 84),Z1728,Z2748,Z3821⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R u44 Z2130 44),(R u121 Z2944 121)⟩,⟨⟨Z535,Z4052,Z535,Z535⟩,(R u92 (R u84 Z1434 84) 92),(R Z2381 u106 106),(R u120 Z3292 120)⟩,⟨⟨(R u71 Z749 71),Z4140,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1558,Z2591,Z3574⟩,⟨(R Z940 u20 20),Z1818,(R u120 Z2792 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,Z1867,Z2797⟩,⟨⟨(R u71 Z328 71),Z3965,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,Z2213,(R u121 Z3036 121)⟩,⟨⟨(R u44 Z550 44),Z4057,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1469,Z2404,(R u120 Z3304 120)⟩,⟨⟨Z764,Z4147,Z764,Z764⟩,Z1564,Z2598,Z3591⟩⟩,⟨⟨⟨Z61,Z3902,Z61,Z61⟩,Z1054,(R u101 Z1899 101),Z2845⟩,⟨⟨(R u1 Z389 1),Z4002,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1224 120),(R u60 (R u44 Z2237 44) 60),(R u121 Z3132 121)⟩,⟨⟨(R Z647 u69 69),Z4077,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1499,(R u44 Z2448 44),Z3337⟩,⟨Z797,Z1598,Z2646,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3924,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1102,Z1957,(R u120 Z2902 120)⟩,⟨⟨Z453,Z4020,Z453,Z453⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3198⟩,⟨⟨Z688,Z4101,Z688,Z688⟩,Z1516,Z2488,Z3443⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1666 1) 37),(R u120 (R u84 Z2692 84) 120),Z3763⟩⟩,⟨⟨⟨Z290,Z3946,Z290,Z290⟩,(R u7 Z1132 7),Z2064,(R u121 Z2933 121)⟩,⟨⟨Z493,Z4038,Z493,Z493⟩,(R (R Z1364 u28 28) u59 59),Z2358,Z3239⟩,⟨⟨(R u7 Z714 7),Z4121,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1541,Z2557,Z3547⟩,⟨(R u84 Z903 84),Z1754,Z2771,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z998 84) 92),(R u37 Z1873 37),Z2806⟩,⟨⟨(R u7 Z336 7),Z3969,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1205 u20 20) u56 56),(R Z2218 u108 108),(R u121 Z3040 121)⟩,⟨⟨(R u92 Z578 92),Z4063,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1475,Z2414,Z3317⟩,⟨⟨Z774,Z4153,Z774,Z774⟩,Z1581,(R Z2616 u59 59),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3906,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1064,(R u37 Z1910 37),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z415 65),Z4006,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1235,(R u60 (R u44 Z2243 44) 60),(R u121 Z3142 121)⟩,⟨⟨Z656,Z4083,Z656,Z656⟩,Z1503,Z2465,Z3384⟩,⟨Z802,Z1604,(R u60 Z2655 60),Z3706⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3928,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1107,(R u101 (R u71 Z1988 71) 101),(R u120 Z2909 120)⟩,⟨⟨Z458,Z4024,Z458,Z458⟩,Z1282,Z2332,Z3206⟩,⟨⟨Z697,(R Z4105 u106 106),Z697,Z697⟩,Z1520,(R u121 Z2516 121),Z3458⟩,⟨Z873,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3783⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3950,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1145 7),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨Z515,Z4042,Z515,Z515⟩,(R u92 Z1421 92),Z2370,Z3257⟩,⟨⟨(R u71 Z736 71),Z4131,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1546,(R Z2566 u58 58),Z3563⟩,⟨Z908,(R Z1763 u106 106),(R u120 Z2781 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1007 84) 92),(R u37 Z1880 37),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1213 84),Z2222,(R u57 Z3106 57)⟩,⟨⟨Z599,Z4067,Z599,Z599⟩,Z1487,Z2427,Z3324⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1588,Z2636,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1074 u69 69),(R u101 Z1932 101),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z424 65),Z4010,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨⟨Z677,Z4088,Z677,Z677⟩,Z1507,Z2475,Z3390⟩,⟨Z808,Z1614,Z2676,Z3745⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,Z1121,Z2048,(R u57 Z2924 57)⟩,⟨⟨Z467,Z4028,Z467,Z467⟩,(R (R Z1310 u28 28) u58 58),Z2343,Z3210⟩,⟨⟨Z701,Z4109,Z701,Z701⟩,Z1531,(R u121 Z2529 121),Z3488⟩,⟨Z884,Z1712,(R u101 Z2738 101),Z3810⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3954,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1163 71),(R u44 Z2121 44),(R u121 Z2941 121)⟩,⟨⟨Z526,Z4048,Z526,Z526⟩,(R u92 Z1426 92),(R Z2377 u106 106),Z3261⟩,⟨⟨(R u71 Z745 71),(R Z4135 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1555,Z2588,Z3569⟩,⟨Z932,Z1813,Z2788,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3896,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R u101 Z1890 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z369 71),Z3979,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1220 84),(R u60 (R u44 Z2229 44) 60),(R u57 Z3116 57)⟩,⟨⟨Z631,Z4071,Z631,Z631⟩,Z1495,Z2435,Z3331⟩,⟨Z791,Z1592,Z2642,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1080,(R u101 Z1937 101),(R u120 Z2896 120)⟩,⟨⟨Z443,Z4016,Z443,Z443⟩,(R u57 Z1253 57),(R u101 Z2307 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z682,Z4092,Z682,Z682⟩,Z1512,(R Z2484 u108 108),Z3425⟩,⟨(R u1 Z823 1),(R (R Z1631 u28 28) u64 64),(R u84 Z2683 84),Z3754⟩⟩,⟨⟨⟨Z284,Z3942,Z284,Z284⟩,Z1126,(R u120 Z2054 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R (R Z1314 u28 28) u58 58),Z2348,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z705,(R Z4115 u106 106),Z705,Z705⟩,Z1536,Z2545,Z3506⟩,⟨Z897,Z1734,Z2753,Z3823⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3961,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u44 Z2132 44),(R u121 Z2945 121)⟩,⟨⟨Z538,Z4053,Z538,Z538⟩,(R u92 (R u84 Z1437 84) 92),Z2382,Z3293⟩,⟨⟨(R u71 Z751 71),Z4141,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1559,Z2592,Z3575⟩,⟨(R u84 Z944 84),Z1845,(R u120 Z2793 120),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,(R Z1868 u108 108),Z2798⟩,⟨⟨(R u71 Z330 71),Z3966,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,Z2214,(R u121 Z3037 121)⟩,⟨⟨(R u44 Z553 44),Z4058,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1470,Z2409,(R u120 Z3305 120)⟩,⟨⟨Z768,Z4148,Z768,Z768⟩,Z1566,Z2601,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1056,(R u101 Z1901 101),Z2847⟩,⟨⟨(R u1 Z392 1),Z4003,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 (R u84 Z1226 84) 120),(R u60 (R u44 Z2239 44) 60),(R u121 Z3136 121)⟩,⟨⟨(R Z651 u69 69),Z4078,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1500,(R u44 Z2453 44),Z3339⟩,⟨Z798,Z1600,Z2647,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1103,(R u37 (R u7 Z1971 7) 37),(R u120 Z2906 120)⟩,⟨⟨Z454,Z4021,Z454,Z454⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3201⟩,⟨⟨Z691,Z4102,Z691,Z691⟩,Z1517,(R u57 Z2490 57),Z3445⟩,⟨Z859,(R u37 (R u1 Z1672 1) 37),Z2700,Z3776⟩⟩,⟨⟨⟨Z291,Z3947,Z291,Z291⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨⟨Z496,Z4039,Z496,Z496⟩,(R (R Z1365 u28 28) u59 59),Z2359,Z3245⟩,⟨⟨(R u7 Z716 7),Z4128,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1543,(R Z2562 u58 58),Z3548⟩,⟨(R u84 Z905 84),Z1757,Z2773,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1002 84),(R u37 Z1875 37),Z2817⟩,⟨⟨(R u7 Z337 7),Z3970,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1209 84),(R Z2219 u108 108),(R u121 Z3041 121)⟩,⟨⟨(R u92 Z580 92),Z4064,(R u92 Z580 92),(R u92 Z580 92)⟩,Z1478,Z2415,Z3319⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,Z1582,(R Z2618 u59 59),Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1067,(R u37 Z1911 37),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z418 65),Z4007,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1239 57),Z2276,(R u121 Z3143 121)⟩,⟨⟨Z659,(R Z4085 u106 106),Z659,Z659⟩,Z1504,Z2469,Z3385⟩,⟨Z803,Z1605,(R u60 Z2661 60),Z3710⟩⟩,⟨⟨⟨Z182,Z3930,Z182,Z182⟩,Z1108,(R u101 (R u71 Z1997 71) 101),(R u120 Z2910 120)⟩,⟨⟨Z459,(R Z4025 u106 106),Z459,Z459⟩,Z1288,Z2335,Z3207⟩,⟨⟨Z698,Z4106,Z698,Z698⟩,Z1528,(R u121 Z2519 121),Z3469⟩,⟨Z881,(R u101 (R u65 Z1698 65) 101),(R u37 Z2716 37),Z3784⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3951 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,(R u92 (R u84 Z1422 84) 92),Z2371,Z3258⟩,⟨⟨(R u71 Z739 71),(R Z4132 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1547,Z2573,Z3564⟩,⟨Z909,Z1765,(R u120 Z2783 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1019 84),(R u37 Z1882 37),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z362 71),Z3974,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u120 (R u84 Z1215 84) 120),(R u44 Z2225 44),(R u57 Z3110 57)⟩,⟨⟨(R Z621 u5 5),Z4068,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1490,Z2430,Z3325⟩,⟨⟨Z785,Z4167,Z785,Z785⟩,Z1589,Z2639,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),(R u101 Z1933 101),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z428 65),Z4011,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1248 57),(R u37 Z2287 37),Z3158⟩,⟨⟨Z679,Z4089,Z679,Z679⟩,Z1509,Z2481,Z3412⟩,⟨Z811,(R (R Z1628 u28 28) u64 64),(R u84 Z2677 84),Z3746⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3938,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1123,(R u120 Z2049 120),(R u57 Z2925 57)⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,(R (R Z1311 u28 28) u58 58),Z2345,Z3211⟩,⟨⟨Z702,Z4112,Z702,Z702⟩,Z1533,(R u121 Z2532 121),Z3500⟩,⟨(R Z887 u20 20),Z1724,(R u101 Z2740 101),Z3817⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3955,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),Z2124,(R u121 Z2942 121)⟩,⟨⟨Z529,Z4049,Z529,Z529⟩,(R u92 (R u84 Z1428 84) 92),(R Z2378 u106 106),Z3262⟩,⟨⟨(R u71 Z746 71),(R Z4138 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1556,Z2589,Z3570⟩,⟨Z935,Z1814,(R u120 Z2790 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z370 71),Z3999,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 (R u84 Z1221 84) 120),(R u60 (R u44 Z2231 44) 60),(R u57 Z3117 57)⟩,⟨⟨Z635,Z4072,Z635,Z635⟩,Z1496,(R u44 Z2436 44),Z3333⟩,⟨Z794,Z1594,Z2643,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3921 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1083,(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨⟨Z446,Z4017,Z446,Z446⟩,(R u57 Z1254 57),(R u101 Z2310 101),(R Z3183 u58 58)⟩,⟨⟨Z685,Z4094,Z685,Z685⟩,Z1513,Z2485,Z3427⟩,⟨(R u1 Z827 1),(R (R Z1632 u28 28) u64 64),(R u120 Z2685 120),Z3756⟩⟩,⟨⟨⟨Z285,Z3943,Z285,Z285⟩,Z1127,Z2055,(R u121 Z2930 121)⟩,⟨⟨Z483,Z4035,Z483,Z483⟩,Z1339,Z2349,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4116,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1537,Z2548,Z3519⟩,⟨Z899,Z1736,Z2758,Z3824⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3962,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R Z2142 u58 58),(R u121 Z2977 121)⟩,⟨⟨Z540,Z4054,Z540,Z540⟩,(R (R u92 Z1443 92) u124 124),Z2392,(R u120 Z3298 120)⟩,⟨⟨Z754,Z4142,Z754,Z754⟩,Z1560,Z2593,Z3577⟩,⟨(R u84 Z947 84),Z1848,(R u120 Z2794 120),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R Z1869 u108 108),Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3967,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,Z2216,(R u121 Z3038 121)⟩,⟨⟨(R u44 Z559 44),Z4059,(R u44 Z559 44),(R u44 Z559 44)⟩,Z1471,Z2411,(R u120 Z3310 120)⟩,⟨⟨Z770,Z4151,Z770,Z770⟩,Z1568,Z2607,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨(R u1 Z396 1),Z4004,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 (R u84 Z1227 84) 120),(R u60 (R u44 Z2240 44) 60),(R u121 Z3137 121)⟩,⟨⟨Z652,Z4079,Z652,Z652⟩,Z1501,(R Z2459 u64 64),Z3341⟩,⟨Z799,Z1601,(R u60 Z2649 60),Z3670⟩⟩,⟨⟨⟨Z178,Z3926,Z178,Z178⟩,Z1104,(R u37 (R u7 Z1973 7) 37),(R u120 Z2907 120)⟩,⟨⟨Z456,Z4022,Z456,Z456⟩,(R u121 Z1279 121),Z2325,Z3204⟩,⟨⟨Z695,Z4103,Z695,Z695⟩,Z1518,(R u57 Z2499 57),Z3446⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨Z293,Z3948,Z293,Z293⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,(R (R Z1366 u28 28) u59 59),Z2365,Z3247⟩,⟨⟨(R u7 Z722 7),Z4129,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1544,(R Z2563 u58 58),Z3550⟩,⟨(R u84 Z906 84),(R Z1760 u106 106),(R Z2776 u56 56),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1004 84) 92),(R u37 Z1876 37),Z2824⟩,⟨⟨(R u7 Z340 7),(R Z3971 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R Z2220 u108 108),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u92 Z586 92),Z4065,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1479,Z2418,Z3321⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1583,(R Z2619 u59 59),Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1070 u69 69),(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z421 65),(R Z4008 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1242 57),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z665,(R Z4086 u106 106),Z665,Z665⟩,Z1505,Z2470,Z3386⟩,⟨Z804,Z1606,(R (R Z2670 u20 20) u56 56),Z3713⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3935,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1109,(R u101 (R u71 Z1999 71) 101),(R u120 Z2911 120)⟩,⟨⟨Z460,Z4026,Z460,Z460⟩,Z1296,Z2339,Z3208⟩,⟨⟨Z699,Z4107,Z699,Z699⟩,Z1529,(R u121 Z2523 121),Z3472⟩,⟨Z882,(R u101 (R u65 Z1703 65) 101),(R u101 Z2729 101),Z3789⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3952,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,(R u92 Z1423 92),Z2375,Z3259⟩,⟨⟨(R u71 Z740 71),(R Z4133 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1553,Z2584,Z3566⟩,⟨Z910,Z1787,Z2784,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1025,(R u37 Z1885 37),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z364 71),Z3975,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1217 120),(R u60 (R u44 Z2226 44) 60),(R u57 Z3111 57)⟩,⟨⟨(R Z625 u5 5),Z4069,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1493,Z2432,Z3327⟩,⟨Z787,Z1590,Z2640,Z3632⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,Z1076,(R u101 Z1934 101),(R u120 Z2893 120)⟩,⟨⟨Z436,Z4012,Z436,Z436⟩,(R u57 Z1250 57),(R u37 Z2291 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z680,Z4090,Z680,Z680⟩,Z1510,(R Z2482 u108 108),Z3422⟩,⟨(R u1 Z814 1),(R (R Z1629 u28 28) u64 64),(R u120 Z2679 120),Z3752⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3939,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1124,(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,(R (R Z1312 u28 28) u58 58),Z2346,Z3231⟩,⟨⟨Z703,Z4113,Z703,Z703⟩,Z1534,Z2541,Z3501⟩,⟨(R u84 Z891 84),Z1726,(R u101 Z2742 101),Z3820⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),(R u44 Z2128 44),(R u121 Z2943 121)⟩,⟨⟨Z532,Z4050,Z532,Z532⟩,(R u92 (R u84 Z1431 84) 92),(R Z2380 u106 106),Z3263⟩,⟨⟨(R u71 Z748 71),(R Z4139 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1557,Z2590,Z3572⟩,⟨(R Z938 u20 20),Z1817,(R u120 Z2791 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1051,(R u101 Z1892 101),(R u120 Z2841 120)⟩,⟨⟨Z386,Z4000,Z386,Z386⟩,Z1222,(R u60 (R u44 Z2233 44) 60),(R u57 Z3118 57)⟩,⟨⟨Z637,Z4073,Z637,Z637⟩,Z1497,(R u44 Z2440 44),Z3335⟩,⟨Z795,Z1595,Z2644,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3922 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1088,(R u101 Z1939 101),(R u120 Z2900 120)⟩,⟨⟨Z450,Z4018,Z450,Z450⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z686,Z4099,Z686,Z686⟩,Z1514,(R Z2486 u108 108),Z3439⟩,⟨(R u65 Z843 65),(R u92 Z1639 92),(R u120 (R u84 Z2686 84) 120),Z3757⟩⟩,⟨⟨⟨Z287,Z3944,Z287,Z287⟩,Z1128,(R u120 Z2056 120),(R u121 Z2931 121)⟩,⟨⟨(R Z490 u106 106),Z4036,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1341,Z2351,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4118,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1539,Z2553,Z3534⟩,⟨(R u84 Z901 84),Z1750,Z2762,Z3825⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2170,(R u121 Z2979 121)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1447,Z2394,(R u120 Z3299 120)⟩,⟨⟨Z758,Z4145,Z758,Z758⟩,Z1562,Z2594,Z3579⟩,⟨(R u84 Z950 84),Z1857,(R u120 Z2795 120),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
