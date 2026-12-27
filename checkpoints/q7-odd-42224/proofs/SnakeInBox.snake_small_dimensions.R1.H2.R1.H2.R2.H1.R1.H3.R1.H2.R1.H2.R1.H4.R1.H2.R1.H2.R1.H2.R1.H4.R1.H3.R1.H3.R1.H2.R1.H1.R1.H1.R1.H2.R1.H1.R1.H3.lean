import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2484982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 62125695672361) (lf 9224371956933029675162) (lf 16980549861)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 141302345474257) (lf 140203773386943)) (node (lf 14966579351) (lf 1441187619047604256) (lf 16712016103) (lf 3195163)) (node (lf 819750800968704162) (lf 16174948557) (lf 13503521126143666995246) (lf 3244369))) (node (node (node (lf 11342585993) (lf 139648446742556) (lf 11342585993) (lf 11342585993)) (lf 132503030833321) (lf 123709890978005) (lf 141303956283625)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 12953428125) (lf 15772475619) (lf 141304358772929)) (node (lf 123705863954585) (lf 15369674949) (lf 7449960547) (lf 3408169)) (node (lf 101716705222793) (lf 14295916691) (lf 1974385) (lf 3391845))) (node (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 9298167940976811278492) (lf 17114833147)) (node (node (lf 10404368998033204142098) (lf 139654083887216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956087) (lf 13208364209916567371846) (lf 3195139)) (node (lf 1466531) (lf 127556637982856) (lf 68727060930637) (lf 3424567)) (node (lf 11068532859376786292748) (lf 122609976631495) (lf 141303419117745) (lf 3441009))) (node (node (node (lf 1237139) (lf 1966192) (lf 1237139) (lf 1237139)) (lf 135802505322647) (lf 140202699579551) (lf 16980599005)) (node (lf 2214846491) (lf 140200686117039) (lf 66527500755045) (lf 3326217)) (node (lf 56628540153895) (lf 6241755149) (lf 132507057823917) (lf 3178821)) (node (lf 12819243183) (lf 6510256153) (lf 2007251) (lf 3375485)))) (node (node (node (node (lf 1327250) (lf 126454038577176) (lf 1327250) (lf 1327250)) (lf 62126769446953) (lf 68725718605909) (lf 16712130791)) (node (node (lf 10256632915856673923090) (lf 136352327729216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1531963) (lf 1153045214564941984) (lf 9445881521099197104318)) (node (lf 35736342749209) (lf 12953575585) (lf 16175145189) (lf 3440925)) (node (lf 57727649128487) (lf 16175079633) (lf 140203907735787) (lf 3424597))) (node (node (node (lf 9887797121270329483268) (lf 116559507521576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751733905) (lf 121510733455517) (lf 1121531563521933496)) (node (node (lf 10805780631) (lf 138552827412566) (lf 10805780631) (lf 10805780631)) (lf 105565599924380) (lf 1876069) (lf 141304224686305)) (node (lf 123705863938201) (lf 21878194247) (lf 16846266603) (lf 3195179)) (node (lf 32438613270563) (lf 1744981) (lf 62129722695729) (lf 3359079))) (node (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 1499191) (lf 69825498701911) (lf 17114816747)) (node (lf 1286173) (lf 34638576148511) (lf 13208364209916567142438) (lf 3285391)) (node (lf 11611218083) (lf 181426532859980) (lf 68726792429613) (lf 3391803)) (node (lf 1450157) (lf 999917328870719638) (lf 9445818464107209818288) (lf 3359091))) (node (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 9076626847213796245654) (lf 1144036915530088606) (lf 16980484317)) (node (lf 2080595991) (lf 140200551866551) (lf 66527500754985) (lf 3211535)) (node (lf 10847144907794660253730) (lf 14832738501) (lf 139104127590605) (lf 3211591)) (node (lf 16040452267) (lf 1549304248956256280) (lf 2023635) (lf 3473789)))) (node (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (lf 97318524526761) (lf 68725987057741) (lf 17114783959)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 12819325099) (lf 1859683) (lf 141304359002353)) (node (lf 53330676293661) (lf 17248559289) (lf 15638241449) (lf 3178785)) (node (lf 1333122667527872520) (lf 1080987069898653840) (lf 140203907735727) (lf 3211615))) (node (node (node (lf 253969) (lf 126455112319016) (lf 253969) (lf 253969)) (lf 7084346957107568115856) (lf 139103322218701) (lf 8523849851)) (node (node (lf 12416458905) (lf 131956697071716) (lf 12416458905) (lf 12416458905)) (lf 138551351410844) (lf 13134568226422340206660) (lf 141303956250817)) (node (lf 123705863905425) (lf 15637995717) (lf 1941613) (lf 3457325)) (node (lf 129205167038635) (lf 134705007206597) (lf 13577312605488510795824) (lf 3539303))) (node (node (node (lf 10805715081) (lf 1490998) (lf 10805715081) (lf 10805715081)) (lf 1396149973036711958) (lf 123710025195735) (lf 16846119099)) (node (lf 10478164982626875817996) (lf 69823216672815) (lf 9076870068535266394310) (lf 3350935)) (node (lf 11544101026) (lf 15705260236) (lf 132507057873125) (lf 3350935)) (node (lf 4228259887) (lf 9076798001593970114710) (lf 1007699) (lf 3375481))) (node (node (node (lf 14295474329) (lf 126456051843126) (lf 14295474329) (lf 14295474329)) (lf 106115288719513) (lf 6510338081) (lf 69826438225983)) (node (lf 10805829787) (lf 140200551833759) (lf 66528037642281) (lf 3326223)) (node (lf 127004935774371) (lf 14832738445) (lf 9298226494919463764140) (lf 3162443)) (node (lf 8781505959783715651750) (lf 6241869851) (lf 2056371) (lf 3383707)))) (node (node (node (node (lf 22541666230281) (lf 125354795368476) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849705) (lf 51132995575837) (lf 16577650871)) (node (node (lf 118209782210711) (lf 136353669906516) (lf 118209782210711) (lf 118209782210711)) (lf 16980123835) (lf 6913024035) (lf 141304358969569)) (node (lf 87046200935750735069642768) (lf 55531042021381) (lf 16712016041) (lf 3227943)) (node (lf 15637749927) (lf 5704933395) (lf 1144046262788374758) (lf 3490145))) (node (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 121510330736797) (lf 8523833451)) (node (node (lf 32437539397651) (lf 131956831289446) (lf 32437539397651) (lf 32437539397651)) (lf 35738356244511) (lf 15369789637) (lf 9482770506747171569856)) (node (lf 8265006124671624773776) (lf 15637979273) (lf 68726792478765) (lf 3260721)) (node (lf 59926672416811) (lf 1761367) (lf 141303419363565) (lf 3309935))) (node (node (node (lf 14027071633) (lf 1753174) (lf 14027071633) (lf 14027071633)) (lf 101717107957911) (lf 123710025162911) (lf 208915598884956)) (node (lf 10805813403) (lf 140200686117051) (lf 9076870068535266164902) (lf 3514795)) (node (lf 30239321546787) (lf 6241755205) (lf 130307900350637) (lf 3473729)) (node (lf 7449468967) (lf 8120967255) (lf 1666398938913718322) (lf 3473785))) (node (node (node (lf 14228357272) (lf 125356808634426) (lf 14228357272) (lf 14228357272)) (lf 136901614297241) (lf 6510223393) (lf 1720444884026638398)) (node (lf 10671579287) (lf 1441187619047604256) (lf 128108608659625) (lf 3211543)) (node (lf 100617059360931) (lf 62128917192721) (lf 69826572574823) (lf 3293515)) (node (lf 62125695688745) (lf 16846135515) (lf 9224480056518695862450) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 116558433779736) (lf 286725) (lf 286725)) (lf 35737416605713) (lf 1810525) (lf 16980549845)) (node (node (lf 30238650327059) (lf 123158187999296) (lf 30238650327059) (lf 30238650327059)) (lf 864792845495894168) (lf 141302345375905) (lf 9445881521099734106334)) (node (lf 14966841503) (lf 175926222913568) (lf 136904835915945) (lf 3277083)) (node (lf 1035923583082487970) (lf 14027432081) (lf 13503584177088541573166) (lf 3342673))) (node (node (node (lf 11342651529) (lf 94569274638376) (lf 11342651529) (lf 11342651529)) (lf 106114751766673) (lf 139103322218715) (lf 136905641238713)) (node (node (lf 2214797335) (lf 126458199326806) (lf 2214797335) (lf 2214797335)) (lf 16980123821) (lf 15504007331) (lf 141304224751857)) (node (lf 123708011454623) (lf 125908377247941) (lf 7449960491) (lf 3424553)) (node (lf 8560118009301034123400) (lf 14698602707) (lf 62129856946281) (lf 3424613))) (node (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (lf 12282388627) (lf 9298154428528259072156) (lf 16980599019)) (node (node (lf 10404369013426501148690) (lf 138555109113976) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823350956079) (lf 13208364209916567371814) (lf 3219847)) (node (lf 1859747) (lf 127557309087880) (lf 68727060930605) (lf 3473719)) (node (lf 1351139265060642828) (lf 135804653068487) (lf 9445818464107210014928) (lf 3457393))) (node (node (node (lf 1269907) (lf 2031736) (lf 1269907) (lf 1269907)) (lf 7010591510958326464662) (lf 1008928926708973726) (lf 17249050861)) (node (lf 2214846487) (lf 140200686117023) (lf 57731273498665) (lf 3178765)) (node (lf 56628540137507) (lf 14027432133) (lf 139104396091597) (lf 3195205)) (node (lf 16040468655) (lf 8120868889) (lf 2007219) (lf 3391869)))) (node (node (node (node (lf 872488965) (lf 136349643374616) (lf 872488965) (lf 872488965)) (lf 62125695639569) (lf 68725718605853) (lf 16712130775)) (node (node (lf 10256777031044749778962) (lf 138551351017536) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 67623924883483) (lf 9445746397716005126304) (lf 9445881518900173848766)) (node (lf 53330676293663) (lf 17248559295) (lf 132506789388457) (lf 3473693)) (node (lf 1333122667527872550) (lf 15101206673) (lf 132507192090799) (lf 3178841))) (node (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607913) (lf 123709890928845) (lf 1153058410315186360)) (node (node (lf 10268893321) (lf 139652339056726) (lf 10268893321) (lf 10268893321)) (lf 138551351525548) (lf 59930430972003) (lf 141304224686273)) (node (lf 123705863938193) (lf 15503909063) (lf 16040943843) (lf 3375405)) (node (lf 58827831877675) (lf 6241820755) (lf 13577312605488510992464) (lf 3408231))) (node (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 30239992635415) (lf 69825498701855) (lf 17114816731)) (node (lf 51129505521691) (lf 69823216705591) (lf 131407143526599) (lf 3293443)) (node (lf 15369314467) (lf 1794253) (lf 59930162339885) (lf 3440955)) (node (lf 1941677) (lf 1108007568553951382) (lf 9445818464106941382832) (lf 3391859))) (node (node (node (lf 10537345171) (lf 116560447045686) (lf 10537345171) (lf 10537345171)) (lf 9076653869361651826838) (lf 1843297) (lf 9445872513900345131228)) (node (lf 4228112411) (lf 140200551866543) (lf 66528037642341) (lf 3244303)) (node (lf 10847144912193109418018) (lf 15906480325) (lf 130307497500845) (lf 3227975)) (node (lf 12819226791) (lf 1794139) (lf 2023603) (lf 3506557)))) (node (node (node (node (lf 13745036271621) (lf 1277980) (lf 13745036271621) (lf 13745036271621)) (lf 106114751783085) (lf 53332555702301) (lf 17114783927)) (node (node (lf 118208171548823) (lf 125358553464916) (lf 118208171548823) (lf 118208171548823)) (lf 9224227823600260169882) (lf 6913040483) (lf 141304359002337)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 16712081641) (lf 3277089)) (node (lf 11879653543) (lf 1728595) (lf 140203773485287) (lf 3277151))) (node (node (node (lf 385041) (lf 131952670539816) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 123709890863261) (lf 8389615723)) (node (node (lf 101715631349897) (lf 136354743648356) (lf 101715631349897) (lf 101715631349897)) (lf 1564735) (lf 1603338648727339076) (lf 141303956119745)) (node (lf 123708011454617) (lf 15638077639) (lf 68727060930667) (lf 3522861)) (node (lf 837765199746654370) (lf 14832804037) (lf 13577312605488242360368) (lf 3309933))) (node (node (node (lf 11879456905) (lf 1523770) (lf 11879456905) (lf 11879456905)) (lf 1396146124410372118) (lf 140202833862875) (lf 2072701)) (node (lf 1279072873855819802) (lf 69823216672799) (lf 9076870068535266394278) (lf 3416479)) (node (lf 15302230178) (lf 5436448837) (lf 139104396091627) (lf 3375425)) (node (lf 7449485359) (lf 6510272597) (lf 1007667) (lf 3408249))) (node (node (node (lf 10470228114) (lf 131953610063926) (lf 10470228114) (lf 10470228114)) (lf 136902151184567) (lf 6510321745) (lf 1720444884832075870)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 132506789404901) (lf 3457297)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1957999) (lf 3195211)) (node (lf 1450033) (lf 6107586587) (lf 1859795) (lf 3408255)))) (node (node (node (node (lf 1188963496839159812) (lf 131951865233436) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 132504104607919) (lf 68725718556701) (lf 2039929)) (node (node (lf 819742003801809042) (lf 138552693194836) (lf 819742003801809042) (lf 819742003801809042)) (lf 12550774941) (lf 15504023779) (lf 141304358969537)) (node (lf 88521357631641) (lf 1459212463857246212) (lf 1925227) (lf 3260711)) (node (lf 12416589993) (lf 12470404365078758055954) (lf 1080995317913796782) (lf 3514795))) (node (node (node (lf 1433745) (lf 1409068) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 139103053717661) (lf 8523833435)) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (lf 69823350956091) (lf 9003074085041039229124) (lf 9482770506746634698944)) (node (lf 2886000675) (lf 15638077577) (lf 68727060930661) (lf 3309873)) (node (lf 59926672416781) (lf 5839151127) (lf 132507192107217) (lf 3342703))) (node (node (node (lf 14027202705) (lf 1835104) (lf 14027202705) (lf 14027202705)) (lf 105015777091751) (lf 140202833862815) (lf 1711436586065690716)) (node (lf 1286299) (lf 106115691372719) (lf 9076870067985174806694) (lf 3547567)) (node (lf 56627600613411) (lf 7315497029) (lf 139104127639725) (lf 3506497)) (node (lf 7449600047) (lf 6510272537) (lf 2023669) (lf 3539321))) (node (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 12986944728738600452128) (lf 141304358887647)) (node (lf 12819095707) (lf 175926223028272) (lf 136905372803303) (lf 3227927)) (node (lf 127005338427555) (lf 1513271053890756684) (lf 62129856897071) (lf 3342667)) (node (lf 62126769446959) (lf 14967070931) (lf 16980582645) (lf 85772107743256))))) (node (node (node (node (node (lf 141839281831940) (lf 117657945423896) (lf 141839281831940) (lf 141839281831940)) (lf 62126769446957) (lf 68725987057755) (lf 16443547861)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 1116998273120780456) (lf 1153045214564942032) (lf 9445881521099734106302)) (node (lf 1318945) (lf 12953575609) (lf 15638257833) (lf 3326235)) (node (lf 1035927981531652258) (lf 132506252353741) (lf 13503584176538450182190) (lf 3195219))) (node (node (node (lf 92369178460297) (lf 1376296) (lf 92369178460297) (lf 92369178460297)) (lf 132504104607917) (lf 123709890977949) (lf 1153058410315284712)) (node (node (lf 1677910025) (lf 131955757547606) (lf 1677910025) (lf 1677910025)) (lf 16980123805) (lf 15772442787) (lf 141304224751841)) (node (lf 88521223381137) (lf 125358554316997) (lf 16040960235) (lf 3457321)) (node (lf 1400875) (lf 14430134419) (lf 62129856946225) (lf 3457381))) (node (node (node (lf 2214731785) (lf 117659287601196) (lf 2214731785) (lf 2214731785)) (lf 12550824099) (lf 1826911) (lf 16980599003)) (node (lf 837756402579759250) (lf 69823350956063) (lf 108202919607636519910162470) (lf 3227907)) (node (lf 11476983971) (lf 127557309071496) (lf 62129722466349) (lf 3522871)) (node (lf 11879686315) (lf 122609976533143) (lf 9445818464107210014896) (lf 3482023))) (node (node (node (lf 1466515) (lf 2064508) (lf 1466515) (lf 1466515)) (lf 9076653869361651925158) (lf 1144037465621479582) (lf 17249050845)) (node (lf 4228128799) (lf 105015911309487) (lf 66528037642343) (lf 3244301)) (node (lf 56628540203047) (lf 14832771277) (lf 139104396091565) (lf 3227973)) (node (lf 11745452199) (lf 8120967193) (lf 2056439) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 68725987057749) (lf 16712130743)) (node (node (lf 100615582834835) (lf 139650862661696) (lf 100615582834835) (lf 100615582834835)) (lf 11585104751532957909034) (lf 1153045214564843680) (lf 9408965512754617893054)) (node (lf 35736342732825) (lf 12953526449) (lf 16712016101) (lf 3490077)) (node (lf 1333122667058085896) (lf 16174948497) (lf 140203907735783) (lf 3227993))) (node (node (node (lf 94568470151309) (lf 123156577386536) (lf 94568470151309) (lf 94568470151309)) (lf 132503030800529) (lf 139103322218709) (lf 1153058410180968632)) (node (node (lf 12416393367) (lf 139653010145376) (lf 12416393367) (lf 12416393367)) (lf 138551351525532) (lf 13134568226422340206660) (lf 141304224555201)) (node (lf 123708011454621) (lf 15436792007) (lf 16040943787) (lf 3391789)) (node (lf 10994736874783114616866) (lf 6241820741) (lf 13577312605488510992432) (lf 3424615))) (node (node (node (lf 5436088337) (lf 131952938975276) (lf 5436088337) (lf 5436088337)) (lf 34638307581975) (lf 12913153249393756520478) (lf 17114816699)) (node (lf 51129237069837) (lf 69823216705583) (lf 135805726941383) (lf 3318163)) (node (lf 15369347235) (lf 1925325) (lf 68726792233005) (lf 3522875)) (node (lf 3288719403) (lf 1108003719927611542) (lf 9445818463007429755056) (lf 3539315))) (node (node (node (lf 14295441555) (lf 117659958689846) (lf 14295441555) (lf 14295441555)) (lf 9076653868811560468630) (lf 6510338141) (lf 2089087)) (node (lf 4228112407) (lf 140200551866527) (lf 62129454227497) (lf 3260687)) (node (lf 96218610196643) (lf 13758931085) (lf 139104127393965) (lf 3260743)) (node (lf 16040452263) (lf 6376104027) (lf 2056419) (lf 3539325)))) (node (node (node (node (lf 22541129293829) (lf 100066027552796) (lf 22541129293829) (lf 22541129293829)) (lf 132503030849709) (lf 68725987057693) (lf 16577781975)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 12953542829) (lf 7181475939) (lf 141304359002305)) (node (lf 53330676293657) (lf 1613893) (lf 136905372803241) (lf 3293473)) (node (lf 12416524455) (lf 5839167571) (lf 140203773485231) (lf 3318163))) (node (node (node (lf 385055) (lf 136350717116456) (lf 385055) (lf 385055)) (lf 8855301943827497320592) (lf 139103322218653) (lf 8389615707)) (node (node (lf 828750302635278472) (lf 138553766936676) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738356244535) (lf 1603340847750594628) (lf 141303419248833)) (node (lf 123708011454609) (lf 15637995657) (lf 68726792478821) (lf 3178801)) (node (lf 1053937981860438178) (lf 16443416773) (lf 13577312604388730732592) (lf 3211631))) (node (node (node (lf 14026940553) (lf 1572928) (lf 14026940553) (lf 14026940553)) (lf 1396149973036613654) (lf 123710025195679) (lf 1711436586065690716)) (node (lf 1279072873654468620) (lf 96114251522628260181950494) (lf 8781695141208057757862) (lf 3449251)) (node (lf 15302230184) (lf 6241787981) (lf 132507057873069) (lf 3408193)) (node (lf 3154468903) (lf 8120885333) (lf 811091) (lf 3424633))) (node (node (node (lf 14228324498) (lf 138550679928886) (lf 14228324498) (lf 14228324498)) (lf 101717107875993) (lf 6510321697) (lf 1720444884832075838)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 136904835916005) (lf 3490065)) (node (lf 127005338443943) (lf 1712209) (lf 62129856929895) (lf 3244363)) (node (lf 35737416622125) (lf 14967087323) (lf 1859763) (lf 3441023)))) (node (node (node (node (lf 92919001391241) (lf 136349911810076) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 68725718491165) (lf 25233924200)) (node (node (lf 963857191877664914) (lf 139652204838996) (lf 963857191877664914) (lf 963857191877664914)) (lf 16980074669) (lf 15772459235) (lf 141304358904033)) (node (lf 123705863954589) (lf 14295867589) (lf 7449976939) (lf 3309863)) (node (lf 15637815465) (lf 14430150867) (lf 1144046262788374702) (lf 3539297))) (node (node (node (lf 1433759) (lf 100067101294636) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 139103053652125) (lf 8523833403)) (node (node (lf 50029859659795) (lf 138553901154406) (lf 50029859659795) (lf 50029859659795)) (lf 35738356211759) (lf 1892455) (lf 3162371)) (node (lf 1368227) (lf 127557309087940) (lf 62129722662989) (lf 3359031)) (node (lf 1351106279510458380) (lf 5839052823) (lf 132507192107185) (lf 3375473))) (node (node (node (lf 7674638256168252833928) (lf 1867876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015777091735) (lf 140202699612375) (lf 208915598770268)) (node (lf 1319069) (lf 106115691372703) (lf 1908841) (lf 3383707)) (node (lf 30239724216359) (lf 5167947789) (lf 139104396091621) (lf 3522881)) (node (lf 11879702699) (lf 8120885273) (lf 2056437) (lf 3187075))) (node (node (node (lf 30238247673875) (lf 131953878499386) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184553) (lf 123710025212113) (lf 141304358887615)) (node (lf 14966579355) (lf 175926223028256) (lf 16175145191) (lf 3277079)) (node (lf 127005875298467) (lf 1513262256791060496) (lf 69826572574767) (lf 3178833)) (node (lf 35737416605737) (lf 16846151899) (lf 16712114405) (lf 92369177608216))))) (node (node (node (node (node (lf 1335443) (lf 125354526933016) (lf 1335443) (lf 1335443)) (lf 35737416572945) (lf 53332555816989) (lf 17114800375)) (node (node (lf 47832447049751) (lf 126456722931776) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424628641944) (lf 1013431976714698912) (lf 9445881521099733975230)) (node (lf 35736342749213) (lf 12953575601) (lf 136905372803301) (lf 3391773)) (node (lf 1384489) (lf 132505178579089) (lf 132507192090855) (lf 3391829))) (node (node (node (lf 15944059559941) (lf 100066832859176) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833297) (lf 139103053766869) (lf 1153058410315284664)) (node (node (lf 2214797321) (lf 136353804124246) (lf 2214797321) (lf 2214797321)) (lf 16979959965) (lf 1053968771944571042) (lf 141304224751809)) (node (lf 106113677893785) (lf 1630279) (lf 15906726115) (lf 3522857)) (node (lf 32438747504683) (lf 14698569875) (lf 62129856913457) (lf 3539301))) (node (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (lf 12550824083) (lf 69825498701915) (lf 16980598971)) (node (lf 981871590655615122) (lf 34638576148527) (lf 13208337187768711561254) (lf 3252619)) (node (lf 15235080355) (lf 876635) (lf 68726792429645) (lf 3359035)) (node (lf 1417387) (lf 1108007568553951430) (lf 8892402629997261095088) (lf 3539313))) (node (node (node (lf 1728659) (lf 2080894) (lf 1728659) (lf 1728659)) (lf 9076653869361651925142) (lf 1144037465621446814) (lf 16980549869)) (node (lf 6375612447) (lf 105015911309471) (lf 62129454243881) (lf 3162383)) (node (lf 10846928735012546469922) (lf 15906513101) (lf 132507057627309) (lf 3293509)) (node (lf 12819226795) (lf 1549291054145634328) (lf 2023651) (lf 3441021)))) (node (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (lf 91882494582086001678942224) (lf 53332555767837) (lf 17114783975)) (node (node (lf 118207768879251) (lf 117661971955796) (lf 118207768879251) (lf 118207768879251)) (lf 11585104751532957909018) (lf 1153045214430625952) (lf 141304359002361)) (node (lf 35736342732817) (lf 12953526433) (lf 136904835899561) (lf 3522845)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 132507192058031) (lf 3277149))) (node (node (node (lf 112161730035853) (lf 125355600674856) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607889) (lf 123709890928797) (lf 2056315)) (node (node (lf 10805780617) (lf 126459138850916) (lf 10805780617) (lf 10805780617)) (lf 138550948757660) (lf 1603340847951945826) (lf 141303956250849)) (node (lf 106113677861009) (lf 14027382981) (lf 9224444023324234498218) (lf 3440941)) (node (lf 10994736881380318601250) (lf 1531274456545771588) (lf 111225344864161882050265136) (lf 3457383))) (node (node (node (lf 82209907429036952849055752) (lf 136350985551916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396149973036711974) (lf 12913288357382577635358) (lf 16846250171)) (node (lf 1279039888305635340) (lf 69823216705567) (lf 131407143297191) (lf 3326211)) (node (lf 15369347241) (lf 1925339) (lf 110016382146554406048989228) (lf 3277119)) (node (lf 3288719399) (lf 1108007568553853078) (lf 1007715) (lf 3252619))) (node (node (node (lf 14295474323) (lf 125356540198966) (lf 14295474323) (lf 14295474323)) (lf 106115288719529) (lf 6510338129) (lf 69827243663455)) (node (lf 6375596055) (lf 140200551833775) (lf 66527500738601) (lf 3293455)) (node (lf 100616656707747) (lf 15906611405) (lf 8855504637150434525356) (lf 3342663)) (node (lf 16040583343) (lf 8255152219) (lf 2056403) (lf 3359103)))) (node (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 106114751783081) (lf 68725718556749) (lf 16577781943)) (node (node (lf 118209782145171) (lf 131955623329876) (lf 118209782145171) (lf 118209782145171)) (lf 12953542813) (lf 6778806307) (lf 141304358969585)) (node (lf 53330676293649) (lf 55531042086981) (lf 16175145129) (lf 3211559)) (node (lf 11342766217) (lf 6107603027) (lf 140203773452463) (lf 3342687))) (node (node (node (lf 148437157003280) (lf 138549740404776) (lf 148437157003280) (lf 148437157003280)) (lf 3959873587) (lf 139103053717709) (lf 8389615675)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 35738356244527) (lf 1603340847951945796) (lf 9482770506747171700960)) (node (lf 7084274890716363292816) (lf 15638077637) (lf 59930565189677) (lf 3244337)) (node (lf 1417261) (lf 1098999269653364932) (lf 132507192107241) (lf 3285391))) (node (node (node (lf 11879587985) (lf 1736788) (lf 11879587985) (lf 11879587985)) (lf 105015777091763) (lf 140202833862871) (lf 208915598884972)) (node (lf 1279072873855819788) (lf 106115691405495) (lf 9076843046387410583718) (lf 3482023)) (node (lf 1368103) (lf 7315529805) (lf 139104127639781) (lf 3440961)) (node (lf 4228243495) (lf 5839167513) (lf 811059) (lf 3449251))) (node (node (node (lf 14228357266) (lf 117660227125306) (lf 14228357266) (lf 14228357266)) (lf 136901614297257) (lf 53332555735073) (lf 1720444884831944766)) (node (lf 14966595743) (lf 1581121) (lf 15638257893) (lf 3162391)) (node (lf 127005875314855) (lf 62128917192781) (lf 69826572574827) (lf 3260747)) (node (lf 35737416622121) (lf 14832853203) (lf 1728691) (lf 3473791)))) (node (node (node (node (lf 10268844169) (lf 138548935098396) (lf 10268844169) (lf 10268844169)) (lf 97318390276241) (lf 105180088500219139439820828) (lf 141303956299961)) (node (node (lf 963870386419851410) (lf 123159664394326) (lf 963870386419851410) (lf 963870386419851410)) (lf 16980074653) (lf 15369789603) (lf 141304358904001)) (node (lf 106113677910169) (lf 15369609413) (lf 7315742763) (lf 3326247)) (node (lf 12416524425) (lf 14698586323) (lf 1144045712696983726) (lf 3375461))) (node (node (node (lf 11678236816) (lf 102266124582956) (lf 11678236816) (lf 11678236816)) (lf 12550856883) (lf 8265136760400524181660) (lf 8255135803)) (node (node (lf 10404224882845128286226) (lf 136355548954736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738356211743) (lf 57731273482279) (lf 3187075)) (node (lf 1400995) (lf 114362498449544) (lf 62129722662957) (lf 3408183)) (node (lf 1351139265060642858) (lf 52232641372183) (lf 132507057660081) (lf 3408241))) (node (node (node (lf 1812127763) (lf 1884262) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 122610245099679) (lf 16980599021)) (node (lf 1810589) (lf 140200686117047) (lf 62129454243941) (lf 3227913)) (node (lf 56628003282983) (lf 7315628109) (lf 132507057823949) (lf 3547567)) (node (lf 11879702695) (lf 8120967253) (lf 2007267) (lf 3219847))) (node (node (node (lf 30238650343447) (lf 116561118134336) (lf 30238650343447) (lf 30238650343447)) (lf 136902151184537) (lf 123710025212065) (lf 141304358756543)) (node (lf 12819095703) (lf 1441187619047604256) (lf 132506789404841) (lf 3293463)) (node (lf 127005875364007) (lf 1513271052884082704) (lf 69826438291503) (lf 3211601)) (node (lf 26941055115281) (lf 14967070875) (lf 16712114389) (lf 1245208))))))
set_option maxRecDepth 524288 in
private def p2484982 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x215c4ccc06d0e37052c00446ff90c610644b9424d816a047c01f82170497068c09e81528383152420d81c1038506b60d6824a81130224126800300020c043ab86d50faa1c6a366c6cd0dfd265e1a1834106c60c924cac41501ad264626e861c92f3127c1dd49738bfa143431686290d621824305832d06860d041b183908383035c39887c50e1506b60d680310066004c00a8089049a055c03d8047008a0104006800b002207044bc87ff008a011c018803300260054044824d02ae00444b989199232145c28c88631322218248cc91912e220ec4c888610292002418087570daa1f544ca806d10ad26561ef861d10b613841ea838910be21641958342932718441e549199232068a4c8c4eb0c3a23e41804919839220ea3aec75d123218724bcc011001600340208013002a0114023807b02ae00c40198089049a06b40e089788e37187427081690e361b2437e83d90115263e275861c930f1be43ef870092f31ffc4c389788383070417c81bd0eaa1cbe3f2872c83831ffc4c8872f0a2e146443081c110c51cbe42a828b131d070629f84eb096e1cbc0e049918516217442a8511131f068c4c5c21712f700fc08f80b4835b06b4125c015104906b600987ff049606b44bc490f921e1e824bcc83b02920eec42b41ad80660054125897b1316055c03d800d0022000c4c3898f096612d426e851f035a1ca4361871702d2138426f8971034625e441d498f806200cc00980150112093402380450f421b4c3aa82f8931b1b0c37c808a9317000c249849502d206b44c087169313001c03b4987851620ec42a821d0346146443183df016a04ce099885a930b26140a7814b0776210a4c2c8491126260e0a483ba93031f7c394497f921e1c1a4bec6d50e12035a4bdc24b002a25cc4124979844221824b9c85d12cf053c41d428b84f621520b3c03300061ca44b38166849701ec0ab80310066004c00a8089049a00041458047008a002c12582f90eaa1b4c383872d01ae070c1f8851f06921ddc364870301860a244b9497789c218724b9c1b712e525d61c4834292e70bdc06482a892e30a04431496f8d4a18b24b6c28104f622224b5c4e50c39220e3028321097617cc1db46f78712123a2a2c32d06850eee0368008849701ec0ab80310066004c00a8089049a0004125808b05160ee40238045001a002c008800307760fc40b386c30e2e05a425e854511061bdc258c4930a7e137c0e1872f0961220e412885d10ae0cb43e4c3210a220d022a2c01500f6055c01880130002092c04580110016003402280470776103c2a2472f8e5e1e2e3eb87a28f0b1a4c44143bb8772035c384870b0daa1b5c3c4873103861e141dd853f0ded0eee29883bb0a862094432885d10ae180c190851109760d0424d832c8f0b0e541d7428b808e011400a80130016004439586d30eaa0be4145472b8e0e1cb406b835f03850a2e14581c30e621b5c38580d70826151237bc7ff073720944308517073515163ff8855104a216c13d8419826602d2145c54b0a8a0eea125c0310066005400180010dee1be437e86bf0d861b2438087290f0a1c6c0b489670186059c14580310066004c00a8089049a011c022800b0022092c06b87070e161b4c36b87550e620be40e1854b0a8a055c1ddc3bb07d32174284886087771ffc1cdc855104a218413d822b0345092e3c580310066004c00a80890496011c005800106be104c20c81c30e561cb436e86d30f921f4c1f483bb073525a642a88650d4e218a25fc22b0b950fa61f485d9097e18724b3c347017606ba0b3c7730e0200c400080c303560d22044c003000202240b386fd0f6e1c6a4a5c94b05f5259630484f50c49258e3ee86f6894b12942fc49618c16189a4afc7f10f792576165867692b715ec2ba8959806e0d2437487df0ee523fe47f825092af141c3124955921a0c0a3ccc79b0f31254e3aa830292a30e741e6494f92161efa4a6c9450f79252e495867492930c04495c92b0fdd1eb63eb87ac8e8b1b6c3a2494782220bfa4a2c7f10fdd250e3d687d70fe925063eb87d4927f126c27c84d2927b24043e8493b821a0c0a49cc4450ce524de0a0893584860022499c39d079524c63fa87418fae1d02497c39f0bf124b60b084c292571fc43a94929873a0f1a493c5d90cb21f243f887e0924b106c32c4923826200fa490c7c90bb1175e26185d704a5247e20186548de31dbc368c0370da21bc248ec02b00b9246e298865a92331b6c3ed4917822a0bf248ac421122710ac1a84911921a0bf2487c7e50ea924363aa890b8fca1f8a484c279120f17fc31349058926058425784c312071e7c480c7f10f5123fe3a988fd8fe21cf247dc2fd11f31f54372c7d70ead1b1e00280370d821f7c37440b981ae034c01480b90dca1b1600286c70d8923de3e287a491eb1b6c3ae48f3884e10dc1a848f185be0ba415448ef8fca1e1a476c42308620d42475c493095d23a600283490d8a1f3c3ba48e7869e110a472c6370cad238e27084930c3a1f4c36987a1095d238632b88df8c3a23763f188db8fca1f4a46cc037041e1b9c3ee873491af04ac08e803e91ab13fc0bb81a291a7058426188d18bae093a467c1650af6130a466c88f07b22242438c87109ca21ca465c321076d232646488af09ca22c2464c4eb09c222e2463c86f09d621ca462c20505f5) (q (ReplayFast.packedGroup 6 0x6b62248676823706b440940d180220344064811b0db51bfe17482668db701ec4e1411b8022002c0068041008e01ec068811b10c5070636e87ef0ced046e14080710a32032408d81c08c5b05cc17282628b830a0411ac5190961034605b807b008a01040058011046a270c03d896d10c6215428c86ff083212c44dc885d10b625a4358869b10ae103c430886701a214ec318870f0caa1b6c3f6423580f6011c020800d001600444bd881d0a320a042e0862d0469170640e82810a3217040e0497b816e011c022800b035b06b406740b7802a02dc41241bd837a070c28f81ae92e3144c312478781ba02d205bc013016e1ffa2a2c643017f19141a840b7816e01ec00880bf10aa204c1458127824e02d205fc54512e209d442880b7102602fc1f9c07110ad02fe05b8047008a004c01883f30f0e1b4c3aa80be8e0310d409486f6817f000418082b507aa25ec05f43f3816e004c018800d00020f5404586f90d861c0406083f307e20eba4b8c545001a25c426e85050a22217c42e8167049925c603d80110a8a02dc024804700820034409897100d600240a4883b1316052c42e4545816e01ec00980110a8a271a4e5c9450fc1272617082e3007d257e09e81a28f53257c3d449c793861ffa4e2c2d704cd270e4b680b510aa049c40949c182e600fa2a2c0130a8a1ffa3d1c5fb0c0e1a3c31245458f4615124bec60d0c5118b614089708a8b151405b807b0082004431649718236204a316c9710c59046e05a806b0236002401f816d0432068a316c8630b8302d431685fd10261704035811b034625f4004462d902601ac08d8009007e052410c824a8a8b02dc03d80410022151411a82810c5701c440e423580e208d440e4545816e01ec0238041001a002c00881c0896318ac2ed862c890704a405a41c192e2070417b8863016a120c2588860890717f410e862d0c0e1aec2418544896321744cb89ab0c52177c409806b0236002401f816d0292068c41d81e30962266e269885e8383266c0e0881d137f01ac38d41c192de06540e0499b932e06544314983893612ea05bc015016e2092383c7e50e0d08d62ff80b50eda18b41a083430642120c11a40b7802602dc3ff497f844215942e64953890a123c07b81369233184c1788266921f0dac1b4866a8fc71904335476d93561c262ff8628843b17f431441c186820d0c18f8390835b25fc18141958bf626ac31440b7835a004c018800d000202dc26e85050a22217c42e849309661e7c36e87a9098e0ef404583290dfa1edc3b641678f4a18740a1c6d70fb102de0a1821d035a02dc03d8047008a0104006801102ce1c240ca81c08e571934149419584ea21440db8149032a002448c82b3056a0b044298867048e19340e382928e1b0cac30a83cc8e1302d40a7898310ba215c4cb83df064e216c090803f0422068c0ba870d10bd059e0a1821d008e0114020800d0016004441d872b10ba059c42d890f10c20e244a98345007e1f8c3844953921e218410c899b0da6254a4cdc72d0f42070c126853110be163c2e347e382420ecc181848f0eaa1a7435486d310ce21943f1898d8c62152432b490f89d614fc181890f096d059e0238045002600c4005800102cd1c260a1883b043a1c2442b472b828620ec10e899b0e13011c02280130062002c000870882cf0c0c3aa86d30e5a1cac0de816707b226324dbc24d108225da386c4e10926093448184c68e130c0c3aa86d30e5a1cac0de83d5131a059a36cc75d0605050e3d181428dab18dc32c4143808a003400580110286218c4b881c1095205241dd8857132e26ac31485fb10ca106c06b87090e1a1b5436c87890fd60ebc2e8865893571824305832c846b26dc4cb41c1829e21720a1c01100160034020804500f608744df897105ee0324023883b1382218c2548193038208d40f1815310c2050c25889ab10bd27064b88863016a21742fe85c10c5a18a411a86090c1600f4196813909060d0a0e0c1c110ae17fc2e041c18b8217ec41d81c110c9170631686290b8215124dfc97105ee03241258971034604f443185fd016a18b431486090c1618341968185068600f42418138843b004c10e87fe937317fc31686290d661ac430489b8937b1f143f4421d843a21524ddc16f048209a24dcc60b065a26de1a18341063a0e424b7c5fb12dd093624984e109650876126807b0022261c10e49b585be184c342498784f610640a4899f10b525f60b6803e92f7261c045421d802201ec126804500820034005821d0f471464431421d84f6106410e81a3029e052442e885b10c60024036897b10ae07b40ba840f10be26d44be87a2936b124c25a84b30a62137c43086b10b8926a60b989a905b626ce2f5826a936305bc1208262935f07844d6c0f5007d26ae30484d28a8b1824305854493530b6c131498b90c214fc27589a8930b047c01f4973842e05cc0d148db8db61c3a126c07b00820034008898b049a137428b85050a221464426884b1092213c24984b312d6210646d87a0849b210413d8419108e25cc427824d09520f7c4c2424d908209ec126497384f610644b9824c9347085c01f498b80f601240238041001a00441458855134621744c5824b09ba145c430853f135316d425b89a78f7e26963f287a093471bfc20c885b1343052c4cfc00900da26761ef88569337) (ReplayFast.packedGroup 6 0x102c20e86330ee9135626a85e709b11de63228a0c8ea307bc53f46cf8ea21b3a38fc7510e3d1c163a887048dc31d4437043498f2a0d2201bc795006d00163ca80048ecf1e543b347158f2a1c523b5c7cf0f191c663e787188df71f3c37d47638f9e1daa067c7df019d1b063ef86c08ebf1f7c3b146e78fba1b9a393c75f0e4d1cce3af87328ddf1f9437746eb8f361baa027c7c5009d1bd63e287c28de71f143d745d98f9a1762377c7cb0bb10d263bc8348809f1bcc02746eb8dea013a01bc6ef006d1b9e37380368d971bac01b40058d960012367c6cf000929fe33e85250b721672522c4f71489270613a89c0920b138c4824a2f8a2e28ba511c60b079528361cf8a0c8bd717ac511498b8d22262a53ec4e111d518b611f862c824f08dc093497384de25ca518c4ff146129be1748a6e94f71abc50349658bfa2592466c5ff12c1227e44f88cc94f30e2c01f4a778af229d624984c294e7115c2444a718c2a0cac26846ed8dda00da537c6130c9a1a32360c6c100091d263a487e50fe51fc627784f111611d363af874c8e8f1fc43a349af80ae26ba0e0c445038129b622b8389090924863f8892094d7089c10a803e923b007c48e47b78712121a39cc9450fa11c4e39c87b70e2529a622283c6900b0f541f1880494cf186404c826694cb16442e44a63812a0f22530c0370dce1f7438843cf812611641e4c3c90bd20f3a394c6150e511bb63db86ec94bf0efc263489f87be0f5444f491d871a247252ec5670b91296e192834494b313f42c685ca94af03242214a5586560f1a529c6310cb1294604783ca947328e430e49c184ce099404889c086e31a2c1b8802e949f172c2e68a4d86de14941a84a4b856615cc33a43f787ee0fd41e3480782ee274c4034a49804602d2523c36906ca0cf2522c6150656126c26883cf148715cc49c42db85ba0b6c01f49a38452268a520c2ef05e200fa51fc38b091928f604a80b48d17007402e46898d16179434448e7869a239a51dc5490a8622c251cc8dd0cb928de278861c946b142425d4a2589362892519c07b088a0f2a518c5db0bbe05d42c784d2945f08b4516c02103451f5e2ed85df0b1a13f426947d58c6219da3d0c7d50fa61f5c3f287e70f42271a35ec7dd0d7a00123b2c7cf0ec928ae0bb8a298046068a36fc7cf0dbd289e28c802306892896307858d09a1288e2f882570d0928862f285db0ac619aa4d4c26f1351287e1e683cf07461192057c051015e009250ec4b10d7617ec3144a1b8a2a1a8c2584a198c6e285e20a86588ef71dec1a44a158a4a172a509c6290c4e144c35d49e38bfa278a508c49309c6270c4f884ae941f17a41db4a0d884e10024d6c26904ce07ac4d64a0b856609b2504c51900460d02503c5130961281603f807d0d8d280e32b8a01929e16d24ffc08104a126f61118213007d1e964de87a493fb14ec32b46e98dd200da4fdc493098127e63ab874113a11c9628086248287050c39246d78dae1c924fbc17704c91b9637281908e471f5c39146e58dca1c8a4fac09704d11dd63ba834893e7043417e49f1934a1c824f7c157031527b6249853f095d27ae104830293d3190443349e7812a099a4f2c2b304c9278e286862493c309e431349df812a09d413349dd845617323b8c5450c8617bc2ee877093b705bc13247778f1e1b261a486c90eed27660ab84c693af0574163824e8e7b17bc2ee873c91db18042f6849d11da19aa491c1211245275604a826893a7126c30a832b09ee135a361c6090a021b0a4e8c161049d273e31b82b50cae243417d49cd8c2e186444a83d51145271e25785cf0cad270e27181610315252e2e9894a8efb04544aa86568e9f04bc114827b06251afe01b86e70d7e1df41be42d5806e0b5437687b70e9d26e62f789b886470c8c1db49b9876e190c32289a186460d424c5c5890aa6170a4c3c45107460f1a4bdc091007d25b616082fa8fdf0e7c1db478991fa1f8210cc219007d1e1e2a88773893a12ea3b8c8f30e7b0c741db4731845e086c01f472d871a00fa394c32b079d1c3e35f877106911c2e04a832b07991b762bc84490cf11b6e282832c8da718c432b46c386561c342f984d688330b042bc84e711a50f4631e828c8737174c33b428b8b2208642e541bd83da078c0d1416d8fae1e22093c2cb04a1047e2e9865880070054001882482370c8425d40d18af216aa009c32b07a1000e00980030ffd033e3b983488023184c133400380f6004406780030516049c42a408985d60bb401f40338d2600c622b86110d0d002e165888c8007002c022804701a2033c0448853002600cc0188003000201c442b83030eaa1b4c39683d501161be43618729037a02de14d883a811303440678011008a011c03d80b70112219431b811b0906216c038899c823709d418188510ea608dc15a86dd0e8e0a3a044c0d1019e0044022804700f602dc00a8013006600c408d885b0112214413a8786811308dc15a83030ea61b7439e824f0112268442e411b8252120c21a807104ea215c18188510ea608dc15a86dd0e8e0a3c1ea863d10b2219c22b86930911033e409800b008a011c05b811b051600440058041008a011c03d80b701a2046c00a8855130e20ec42a841910b6033c38586d70e62070c1ef80b5023e00fc42a821710ae01b4004816d12be0e6c288853f10b9))) (q (ReplayFast.packedGroup 6 0x1f342028411175e1dec10785398c6614e432b47cd8dce1cd432c865d0c6618d43e689590a9a083a5eec11506052f6e30386990c492b3e26f8ace97b3181c34c85190c492f5e3ea892b122d2f5610687cd8a821f325d5c5ff17551b1e0ae81590d8d026e080809a97a7182456e4bd191fa240412984c700f60c9c1e64a8d86562a325e7c6af07120d0c012805100a62d442468bcd87ea293a5e5c39d0c162e725e4c3f508c924c633a893104a92f1e3578aca978b1fcc4d284ac96df14ec5b74bc38a762842567ca9f0af22b3a5e0c60b17552efe287821c977b10145ddc6350cb12ee62da8a0114061f1c20284110c6623d45db47df8c121f7a5dbc2fb06062de415e811712b12e5630484f5043927e61038b9492970b044fc85790412252a484c60d121125c62ff89709403280432e4bb58a8619725d9c25d13252ec63c587e70da523ae26f88ea975b0b0c16289588a6714cc5d64baf83f61f344ac8bad8c66195a2bbc57d0aee256233ec67d03de0bd25d5c5190c512ea61e5826903d6040c17a4ba789be15e44fd4a7789be29da5d2c6d3058224425d1c2410c2e05f41364ba18fe6242c3694b9d879a2e741e34b9f86d20c925cec1011737018404d4a67953e173c2604a1f87920f3450f85f70206299a5ccc061013d2e4631c8b90972f08240c54b95822e0c0a5c9c39d076d2e4631d8958971f01ec1e44a8b86f22a2a5c6c50709760d8c2e685c303c6167a5c5c51315952e26088847a970f14fc2d649f984120b044fc896c970b2dd42d64b83848209925c0c6a515952dfe30386410bf12df6347868496f7053400446e58dca0c0a5bcc2bf02160bf25bbc0b5024a01da5bac6f50eb11da60f581ed0d091b061ca8399098e1b043b48328836b07940da492f8bfe24ba0dac14503690866116821896e71abc4b84ac18c1a2b025b8c20516df269c25649c5847e27125b6c445020a12224f2c15713c92dae19487630ee91bc626184c102be1bc41944b6987120d125b3c5d30ce925ee13882db04ca099c0bf897a95ab14dc56a4b65840214fc5084b63847208ec3604a5d844e0e1c52e4b6188ae24a24aac9550cb916562ca868496bf0584261857315f2093a5aec6d316b7253c2d64b5996aa152447bc8f70fd2195a5abc4490ce52d1629d8b4496ab15242574b538c12135c268818183da06025a8c6af0ded1c16147805f01830a34147851f01821c143bd4b4f8c162b6a5a6c097074a1c325a5c6070d32278a49dc2091275256e2da85ad06f20ddc4ad4ab78656134426b8ab703da0d3c2ce4b498a02217a5a3c237059627444988ab2858f0b2416386ca968b18dc5a1c2090ef92d061f187fe967f178425d4b3d865e170a59dc5730ce522b637b88ac967307f43be4b3787c6215a070c2b901c20bf259ac23d07321bba599c1d903a6062a598c63712490386070828e93af08dc4eb4b07846e01fc5834b2f8b1219243414b2d83ee0b0c17d4b2b93021ba2594c4fd164f185c251817d09a52c9620d8b2390760a8440947b3846e27422a7c2cb0ce90d262a783490f652c861038b1f82260c0a3bbc777083d004616f8010963b03a41474b1b882e150432a4b19892e12ba58bc40912b12c561028822802718540094b138aea1302588cb0f15da1b12587c15903152c3608986ca9617042417e4b0993de134a583c2c904a12c1622286769607082417d4b018c0215743354aff856a214257ec83b15f715b42ad835095f30acc34242d385a60b443744aa18b6a2a841bc86e895ef044417e4af589e20824579c61d0fb62bc647a82fa911b0aec54044998932131a356c6950d5a22b23c2c78511192bbe0fc81d703152bb600b8190955b185427b8aac856f07dc15b82fa95d71ab442d4ae98f221132573c81315cb0a9c41d42cf8c7a03bc1674ae381ca039c33b4aa18b6a16b41bb8aa0859b18f4166857d0ce92b8615d8ab295bf24ac17e4add8a0218a256dc50d043905ae38c816a95b3111456bc5790ce52b5624a84ae859f0b3c33b4a35863e28d2569c31f09ee12ea568c4af031612440ab84d2959f25342d64acd857627ca371c70f0dc52b2e30586249593182c4f14ab7956e0f32563c2c3058a1b2a562c3d710b12b0e24984e3095d2b061398626957f15a42ab8350957b24dc2fc4abb8c7a0aec0d64ab980c202724d3c9a70b592ade04c8465078d2ad60f58182956718f454f4ab1874a0022557c4d109ae07b42ce4aad8656126c4e98aab89a207b4554c13d03012a9e31e82bb154b0bec4958a9e95470dd42454aa18aee033a54fc5790ce92a6e0b084e315352a760b08a9b8926131a54cc3750b692a5e28084d281f703ec0818400952b111c22589589527005c0c649058ae62412548c84d0ac60d42547c2a510252a361e483cd0cf617cc2684a8b86ee2562544c445064e0f22543c9ff10b11c9630487248d87093c42c86c310bd2a1619584d1150717cc1e34a8183fa0bea53fc5fb10c928363438866919708042da47e58c1217ec35187df89f618923eec03904651b0e03d81570d851f3e20a811101a51f360fd853312b11f2e1c7869d0b991f1631887d10fb61f4c4a288f512161f5417e82fb0cb2039c1f6844d00961b443cb47c38b26128429747af8c0a12742fc472b847e0ba4395479b848e09140044795803e0e3402e478d8c0a232a26cc65d0cae) (q (ReplayFast.packedGroup 6 0xe743854a0b8ae6133c505867896ef18a42f185e11916099c1e581eb0206060c01f8007003e2dda624c93718911b6e32086930d05136e26d86db09a52a0e282832b1506135a544c07b151131fe1ce8c7e8f0b0c8424d84f70f0a046c4528abf073a109c3c64cf1845e0e3452746ff847e1bfa677c99319db01840394ceb8c9a08fc2fc4ce98ac60e042e14ce785660bf2672c20517b9338e22b83c68137026c1e34ce1885e337e1ce878c99bb126c2b0811a970317ec5c04cdb80aa016c0d14cd984ee2eaa66bc50312f90ff61fe85f88363128432781b084bf333c12f46c1873a1b0212fc32b12a2097c26b4cd589da12ba12dc5fd0a0e2f1a034c32b172a274c12d80688d83333c3604cd385760bf2668c23f04d1333e25185f3186e1c32666c5030c120a04314497d84ee25f2665c2b505f5277e30c823f13bd012602485b29993242c5294cc78b520bea662c74711ea242c14782fb01c219641f88ab696bb08142a18b5c998718dc47b4cc18a82197265fc541197b107432e4cbb8d8e094a65cc5430cad32de0b08a76996b2f7448686d49967183413c8ada9963100c52943a187420022657c10505f132b6046826893cf18644f34cab856a2bda654ca8309b5329e0fe8bdc994b058412a4c7b846e31ea3d0c7a10c39328e0fe8c9c99431f9c3c58a7c993f080c4ac4c9d92da2434369407d847601f41294c9b89ca059c6174c99840a269e29f8c2f09be269a64bcc27187600fa64ac50114e120ce41987f1117d324e42e882509de218a63bcc7711d52f0e5e18850992310346034c8189da0c646404ba38c2e05f45d180ad04c9323e414889309de226254bc609152d29a64808945174e2b5c1938a68991b28cc33b459d83c61672645c60d04f227520b5c16b158d20e64178837106620e45d888308ea31404589875109a532261a2833f0a020cb2643c861190b08244124c8390c22a7c42f48b9990622e445784e7116122e627184ed1171320e417883309be20c2640c53b096d31fe18e8439076d31f64338bdb10b531ee165824e98f3250451b4c778af2269a63ac5cb06ce1712639c0370f7129461d28a5098e3151c208865c98df144c3844c6d8aa20d42635c01b0dc21dba634c27104cd2986530811898cf0acc15a868718cb19344294c6387362742630c29b10a506c60d885550b0e14ba628c28118a12cfe2f98b3e982b314c3124bf18c06109c33548e78076239a5c6c55f17191c2e30c870a975f26ac5b942898c2e0a2255bc20d175d290e30a8a428d83186455b45d58baa1b025c6c5fd17192bbe2768aee951b183c546418189ee06025e7c513179d1dce302877297d31a7c60a428984ee0a225bfc61117d12bee2fd8b7e95a7126c5694a358abe28d2548cafb152126ce30c89b297cf13f45f34b138bfe1c923c2c55d17e11ab635687848f8719243e143998bca179c0f381ef0a5d0e5e1cb83990d9e2c4a62fc14503052c4e3b7877b06522c4a5cbc4e7172d17664ff87450bb131761fa846898b7018405a4c598a2a12c262bc50d18ab0c8419e834100aa00923c4c637056a1e22629c60710cd314628a86af0961313e01c801d189b027c05a4c4b8a8630aa473c59b07161234242812b11cd16c6026804b0b6131261338097001124d630b817704ca276c49a4c4785ae08fc1324c45829200225b5c449088e2daa621c51109751dce19085110ee531064ed8008987f14ec29f8c3510c930f63d687f5156530ee11f817305ca099261cc17d001130de0308008986b0a8c41d4c33934a3042618c2650bee0f1a617c53f11d530b630587089857242c32e4c2980de0022613c26901fe0992604c5cd1812172a612c64d05d21a1247bc53b11ee3042611c52b0bf1276e12089da8f531ea42d64c218a5a0a4a60fc29f102530762a186d28cfb05dc269826504d203fc33e4acf8af214ec26f8acf0b5a0acc3de82651202055c602494f8a7610342d6894f0ca9290e1958a7114860f1a60dc2c30afe19d2567c6310a762b3a60cc53b16b9305e1b58324910f221c102884a976314ec5d88c10982b0b84609c5910d09304629d88ea85a70b4c374844b0ced303e1a984b4981b257c0c24c078a7618c46034c0b92162cc2603cc070ca93026292859e980f15e43f08901180b124c26f84c2980717fc42b4c01840a21ca5ffc4530c961a1a3c4c23713a21e2432c4a17848205f4134430b864a0cf2144c4d10bc6140c2ef817704ca134c0f7826901fe00fc25885fb0512214c16b82b1043e28b2144c28902ee13442f182650a06177c269826901fe0c2c33e49f58c62285a4d9c24313e91346281862880d308fc304849b09ea17f426b8aaf09a205f4327852d0bf20a4c034800884c726cc1314bbb8ac6154c1a843a7874e018c200426b8c6614d432b421784f608a410b82db007e0244135440b88162eea5fec5d30cad25ee30b897a8d7b1af43b0831a97f7187446e86d297f309d404880b497ef1c643654bf580460d0a4bfc6a912fd2fce2b282a897e313cc5f7c49b17db180425d4be78b0e12845384a598b0e128426941818936274c0c08a708e5b29645f3872c97d7011c02485b4944b13cc5124be988ae1a74341411b8c0a046a5f3c58d0c1e1a0c081868497cb13a430e4be3828606325f0c753122d2f7e11085c48f9b17fc5ec4735857a0afc36886e70e6a) (ReplayFast.packedGroup 6 0x172c2fb887a84d304941ad8067024a213c1968269112a0f644518d2900461f243f388a1128225da134c269109f049413a8619012a26ec4cf406780ce0ed64448125076a0f64440478593760eea1dac2750c3202544dd83bb07be21fa033c06710c604941adc9b31a3d0bd61e98cfe84d301c444f4067824a019c2f185db0bc2180c30082f5076a20742e88899081e044445d88b3092609d404a87850796345c1338269064e040c232815702e6008c01f834b016a010402c835b14b50ed630188990bb604e41e988a685eb019c30086030bb6178c092827510ba174404a878504d20c9c0ab893c827301ac1da4067824a09d40338619065a287c4f28abb1176229c17a8139011a024447788bf0af200240a48c99109d23be01188ee8273008c13a806d016a00244d880f5029204e442781eb117e15e464c4abb87b2019c30c885893cb019c30c832d024a279445988a705ea2a5601187c893cb019c30c832d024a279401187c9131127964f28066943f019c038886313cb186444f49918432068a033c0671a3e218a4a3c51710c107ae28b81ea91df145c36ec21912be00222e8c85908df0f6417ac3d31131019e09282750dba025401180b500ce12a44dd846f05ea3122237c275012a26ec14e815286b7137428b84c7117e1ec43d589010f5a15e447a88ef0f7a1fd433a867905fe174431c846f03f60ebc54a835b01a124f642f849309c2187449e84c68dbb049403583b500e2227c4314067824a1b74033832d128e22cc4c4c3d91141251e01182750a22052c1a18009126e023405a887b80b226b2033c85d04ea008c04a80b509720bd4033806d1a5912e613a8095126e099a033c51104ea008c04a80b5047e191c4d68059068a01dc25c80670bf11b7609289bf10b90ed613a809513760022092c12510b5051e24e852e824b21540a3860d04f2049448483b518de1aea280c07110250ed60a38125076a1b740a382790c1a140438446dd92121a8c64386dd10a6264415d87f911ea01c44a388128dbb183413c870912121a8c42f850d10ba21842bc8c8710b2137411f86dd0f7a16b440fc53f1a5d1b762bc8901128a30144f286dc876b09e40368d2d0769049642b8c5f028e0494195881e824b051c43d8125112907ae1c68342824b183413c809516ee207c13c80950c1a144c19a86bb016a189c2f18c8b04ce26b40f581251312060a43dc14704f221ec30685fb15b921ee43d889492930824553489598be215a43dc60d04f217ec31386a30c520254690881f10a60cd431e82bb016a041464389491905207e30682790f0b025450f414790b621544318825028e1e1440f83df07b2187426e887b00e2204c0888859126e225442f481f903e282e1ef892b87e6204a44ac06d0c3202544a8839d00120f2c2228b271746282c1598ade90f7227c49588948f0b051c43d8785157621ec3e8894513212aee43d814715761e1644f8ac707b2187427784f10f0a2282563c3d911452aee0a387db11ea2aec038806d10be08fc40980090222339c5d14abb913e21ee0a38619012a2674038806d073a24dc00483cb088a2aec43d881315ee1d4c4a286770c7a214a43dc2b305762e8c43d4abb9a3a2ad6251885e911b2234572499190a62aec42c492b97be323a40fc7d3121627d44324147828e216a0e0cb2d1a120bf45638302828f21540e08d27028e207c42982bb00e220741da892b114d207e0a38d270382347c1dac619012a0e7449b8ba904cd051e4318d27038212f46998d1f00e208fc30c8095073a33441338ab50796051c0bc82b305ce1114232803f19ee194405a85f900b20ed41a2881f132134ce693806d038234b468f4d319a2234be14e883a9a5b08fc30c8095073a334400481471a392d5624984e316a934ae1908509067934a645489f5102d349e4ce88629a4b24444fa4d239a36215a690c619012a2ad409e8cd09a370f5442c41c190aa218c68c8d1b015a215c42980710c7a0aec1ec881310b22bdc30c839d0ea607041e54d1b9a32209442b80ad00e201b440980091a3621945f287d3121627d268dc1111a36347e1ec88589a37180c323823f0c320e742fc8147093e09b468d885c9a3b191c30185f89a3725dc15988fa903f1f6c47a87d1128a1f5417e8111103d2f260818bc89a330f7c4314cf9827a09b2238c47105f930ae3e9853b18551ed63da858285eb03d467c82f49a2f0acc15d89df10a5317e1e988588cdf173c33784c2956b08fc6688ab504cd07960f28c5e9a2b0bec17e820714c1344e0c88045808a2982688c1fd0605343e6868860936709d40bb80951366285c0044d0d89d62172685c44902ee185c0d68673056615cc13285f509b52b1e1038ac69a13041c08786ca9a0f0aec4294a178c2e285a58ec4d709aa12842ce492b95ee24ac55d4705963a1c1221cc42908720d4267ec4a319f930e604a872897bf2d3461c89d29233024448c4a8d845e173210bc177042e068a4c2c12f130915ae27f8bde89f313e44e98a8d02e2023c00445598ad615641a84d05857a07ec17d4d0381260bca33dc67b078d2df63208b7c91ab086446a491d844e049448e4d018b86016c2e24cff80e2226267ec17d09ad33ee52089c099f300ec09c4cf7803e00fa5adcb5b0cad33d61a68325144d33ce0bb850304ee335c50e85e31462309c517803e8e17)))) (q (q (ReplayFast.packedGroup 6 0x68c2ce8c9700b633d2316c62d0551253e1ba833e928718345df4899821e226249ec5e70a5d24c628b8974923b0c9c4ec49118812196245fc063052522562bc84df1831223629f8c7690d326342a48ca09037150c40d481d95aa2c640df8b2b035d1f9630b89f68eeb1dd442d411382261ba2382c75311fa1d1c38281268f9308dc42947758cda0bdc3ba47858c16284a3bdc1cf03a624c2370c6310b9617342b985310dc219d23bac0150df30f843ff4097874a025c1e546e19396195236ec3e110b5130e0eb84c28d9f1b843c146c78a72327a362c41b103915de3b2831a894714644be44718ef618ac3674015802a219a224cb790a72327c5db44138d4625c21b1c51318290bfe0b08b96802b005442d41958a922e92033c57912022514533401590aa019c00a886506c6214200ac2ff002a019c301819500ce005417f860310a2218c16084131026044420c82fd10b21d4c3ab839d11fa25144a0844b10be25dc42e83210f1a25e46218427157d10661ec8862882701c417f41958502333450d81950502008c28c8a0906860c7420942ff85fe215a1b1c63105820d8c32c846d08ea2b7c3ea42ff90aa005468c82ff00ce170435d8865081a0f4c52987e1128a214416087d5088a216414085190046182c5e08a510bc20f2c04986dc86c71f843f6894511ea11c43ea43018ae607cc2e541958a32065217fc0151a4e0a040338a1b05fe0c0419680230a3228241a1836308270e4401d805b181a336a180c0150602349a1cdcbc110b10c0614085fb17810bfe2818609143906b627089fa810f15e44d34015802a216a042c2090a763272013c2c109d22f943e887db0d8e1c9c134401590aa005420c806710a20b0443286c31025005641284a305fe0c04033885910a2112416080710f0a204c3a987590eb6044447e8945076a1e641cd81ad0cf21f9412782510c7218ec2be820902b202140438a8b08f6104c2bb87750d8a009c00a44a3860201c417f860b073a019c42882c10f0a1d4c47e89450df2217c03680090946214c31e8c8d024d1e1657b88128df323f41da8a331949128e25186f88e53143408d46f9848a347217fc86305fe347a361c1111a49112e386832b10d10bfe412886300ce0c0442882c10a020bfc2258c930c390bfe42880a105fe24f2225c11111f51066038830085ff0b0417f8be50d8e1f42207c4ef0c390c061808854824b15e40924301904a349c22587c90602215c1608111081e207443243018832112422281110d861ca4160885f10b2321c37c83008e530b0439488608d8710642fd86a308922e2c42c441990ae1e1420c88610582044410483010ea623f44a2839b07a61b0c1284419883221823c2c2c10b421e141da87e48f0b04443a982fc8e53244448e85d313a1112e409844b10ad1be643d8752889722343e48d27117e112442c894310c2112c43280670582182c2228631081a217c394883b0f0a1962225c9430892112c2238445058202844328631081a218437c885d09c6225439f874312161bcc32a8a9d0a6a151c5b546f98f12214c30580a10bfa1be4664873e8df30b044e88ca5047601ec04583cb0df217cc1d18a3506a2146c14d80cf1076153465149438896111c16085a104121aec4328631081a2474477885d09da14ec4a786550afa1fa437a8aa0923b15e42738a9f1222250c469472989f60cac48e8729078e024c2f9803f16a605ec26b49b181260f2245fc7c9111a0b0445f8864933f14ec42e48ef92ca217a446cd270f9223bc14f8853133e08dc160888d13a21f924cfc44910b2214c4468b47024e01ec222872910bd223647e8753111924f6556885e92231d043fa87430de60584273866f153d23be3e482c1053e214c31e86770ff223d444647e590be1f944304419858215e433c87f90fee1d1437984189187154c54848bf881a1f5466487f29177058427484c90bae0c9c5c748b382c229d2453c16118f5227e0e781d3009f2d9c1274015802a013a44cc2030601225624984e302c20ee44e88ca5047601ec04583c90df20c9c5b184c7120618aa43dc94511fa0cac394886980f621a217fc2ff17c921a630a825504a2055c2e9839b0cea11142b98ca8909f081c0878300903b244452947c980ce21423c2c7ed11ea2a0237ecaab09ad01360268a608d8f240447e816109d20ed465288d114bd09a648088fd058205844e883b5194a234c11d80ef0afe09a235cc24f04a20214363462b863212ca1dac8fd128a318a17fc4e905820bfa1adc2c1057621a217fc7db0e4e1f444a2890111fa05844e88ca511a608ec1cd857f089609a604586fd0dda081c0c5406780ce219a092c901128a130c2e78ad680cf049403382690c1a33ca17ac60d04ea2eaa134c1250046049413a80670c1a2eac092827500ce18345df82f5065a09a217ac2750c1a2efc04a80b50a3218a42f185e1135a0f2c01c805908ca289c1a5832484d314644cb406780ce216a09cc2750c3202543c24067876a019c35c812504ea09a44618631027226cc45383d31a1622643f9890b13ea18aa09cc8c30c6222ec09c832d114e112417a881d022227d420a87e10fd625143cc8ad708f6008c45f83750a2e0d0a09cc8bb0c6209d430c80950272345c40e8023022227d405a87e10fda251447a87d5153e19d417f8445117e15cc0f983cb0a2e) (q (ReplayFast.packedGroup 6 0x228c42982b30ffe277c68d49d58b5a16cc1ab837c9383081469748a38576214c0cf8c8705661ffc412823f07aa13c430e87db0e4e216404a8619114526ce10688ef821e0c0a451c9ef04d90fae1f588649073008c4e9832b068605d41e78a788f8b139430e87d10fb6019c47a832905fa34143b18d0887d70fac43045e58c621f444a286750fb623d43ba846b07aa0bec0e987c48a072a7c2498bc487d70fac204c3e3033d0fae318806907d6218c20485030cae179466345038fc21fb44a288f50cea169c17d40b7816e204a204c6310c3a1f444a286750c3a1f6c47a883911c10fae1f582b305760b0416182c5033e23bc451885110a618743e9890b14a610243e9890b0c622c6c55b823f0fb623d43ba846b0a060c0c53080410ffe27044b7c61710bd23be1f5819f05820aec1598631124a1f9c4a0861d11471394275885310a220261ea83a9047e2734403827513be09940bb88a2900f202440388048bcb1d4c3ab8945128219d42d1861c8bb3025452245038c621dd4235857909ca18743ed87d30fb223d448586f50606249402685b287d72194430882507d608240cf8a370fb61f4c47a890b05f60b1416186311636294c2998b21162d0fae41287750412067c51b84f10fb61f4c47a872712160bec23582c5058618c449282091a260c0a0cfc06910c5044e30c89d480d31dd408980690d5e067c4774069833e1dd428180690226219443085d910a2053c41d82051435096e1f5844c833f01a43ba85e5022612f412d832d14f6067c49845e580d2044c28787750bca2e0442c83d70a1e13444b745e580d2044c25e85d910a20b0443288610c62320c3f9890b183a259a2ecc5fd0945044e089885c89a71a942e041138eea044c26985038d4a17ec52f44d38eea044c35285fb00d20ea425e84d30a0614545c0832d07122dcc19e85e513ed140e3ba80690a06167628c8b808a07140c42c8395092612f443088510af2137c160859d0ba618f44ff885311fa34bc3a988c48b3b0b044308c830bb21fdc11b86f51286214a281c5fb094601a2269c77500d2044c35285c10ffd044e432811309a61dd4357806910a2140c1608a13102618c428a838914b61d4c3aa8945121619d436985730a62170a281c0690eea31443ff44d38eea01a413b8a7a8227218442e88650a76044c50e859d00d2217c53a85030c62176c2f185df04ee05dc13284d3056615cc4d9459d90ca287442f82f7075219b43ba80690ffe0a042ce88510582140c29d86310bb6177c32b87e1128a19d42b9802313b2134a50ecbb110c9044e089886088e31ffc666885e82272174432847100d2287413b8a74821304240894a75976214ec36987e1128a299c3ea844510be214443d8ac494cf0b044284a1d976222365e9885e88e301a423884d185021ffa238c865176201a442f860909a101a641280690bf61dd4352872505ee11c44f1850d135622341c483010aba0d0c2e185cd003e07240f18230911b183450e44718eea01a42fd83a9111a0c045d78470911b01a43ba888d10a617ec352894990c2252452f46cf80361b3c1be488d8d4a17ec14e885d10c2321c41d84ed111a297e5a4885f0c121892034c06910c9131e1a68b8c88e30e242898a7b067a0d0c0598325148e2d421dac60d13c101a6034882486032ebc5e740698eea01a41da80a106022f3c1958ac486030ed4050877500d22f3c193832d10be18c43ba86af15922174271849316b220ec1c485130602204c4fd829b10a6296c3a98755120226944858b35098e1b4c529826b02b6151c204847094b70bf45138105084a2d42513c3890a261abc17d82fd03e604145278b5093f70aec6304301821a24943f087ed120223d4260830106051b863a2807b19490ed603486e10a0e289c1da46e180d2289c4fd84fb076b1dd41c487ff0d5e11ac3708813076a04a4529840316a11b86318841b124a1b843f681f315e127ee0348a270eea1abc4fd885f10a22174271826905f60bf40f9810516a2144c1c484030dc128ce0738a60944f0b0442889fb8eea27ec53d4a1f82122c32034c86500d221821dac7e10fda251447a83b50fa901a603488249073169417d43bf851a029e09d816880d30efc50f8839077e0b04428866d0576214c25e80a710ba01a456240a78a76082431886570fda23d41818b210fce1e2c39382c3058213b458c80a702d6063a41cc825077e20e450fc2090c620bec3a987550eae251448587230cea1b4c2b9853b0b46217427ac60909ea126c58448398582214441c89fb84f21ffa41cc2bb10a608fc15983bf0c12099c132817d0ffe023400443bf90ca2094430885f10720efc13c8209154e27ec42946bf89ce08245cb819102be006435f49fb8ffe139c2bc89fb16ba02da41cc8251072287643083bf90be252c42843b5965a0bf40738d1484d30b043a9875711fa24041da8723194a2a741df82689437150c64e4a13821a1b12504c4e7111927ee31888131276243449248399072183456d48398cda20e4432885f10c218341048aa710a608fc567885c8b3f0824552419382e6064c2cf49f7921e0c922cfc5cb0b9a154c2cf49e58c2a2a124ecc17502e2248c61b80b493672e8433a49a7865a24c24bac2191246024c05a49439a5e19f61028b868b3b185c0bb8c511286140c66b84b10bbe178c0118a970cfa) (ReplayFast.packedGroup 6 0x68417b85a10d7602141348b1305390a7e17b82ac853b219442e8bb110bd09a6093889b1126224441486310a762d0a0fdc4df0a0507ae48589fc8343021405082f7098e17fc0d086a5085a07ec430838906022ebc37b81eb01ba254a0fdc4c703421a94589885f075e217421685ff010a15e426f81fb0b3a128c42c885105821c1417388530f7a250a0fdc5a1010a20944a48853053a0a7c69788130cfa2dd42be41a1898e17fc0d081fb10c20e245d78d2a83f7131c0d082f703f6053c0a58c29056107ee26381a10a1a219431885ff08d60bdc4128269085e07ec4e081cb055509a62d08c87104a2194318808505ee204c158893b0ea62514225885f19060b14134444b8642072c4c142698eb21bd43ab87230af2139c2d685b30a821afa0fdc5ff04d210bc3c689c101b601bc2f985f7001204fc09e829305661d442cf885e834321942ff8085014207ec43083890a261abc53d8301175e2f1c1a184a310b2068442885cd0b960b0429885730da60b9c3f041fb90ca217431885ff010a27f43f087ed11fa1d1c47a8709030e128c5d888510582185c68281fb0896214a384c63110ba27f43f3878b0fda1ccc47a853b0b4202144128c87127613b45908b2d05f6204c15d82c513f6207441d47058d4a1c1411b8a868e0b18f447e87410ea61fd433b8b6d19a51c0e3698a530a720d7c3bb46e58c9e1eba366c237057618c45d282fd0a8e1c12328c55f0975185e160896d05fa081408680b684d3193c328891304d1159e2b385cc8b4707f4372452390b20f6c42d452185821b0a283c0c900e513d62a38bac83f714ec64e8ba503f6287a269c5491671131e0348856810b021443144718a2e08644af43d182422fe21dac17904c50a063548b00833f081c477416b84ea008c4ef87e5134d02ce161816a810b1ffc0cf808501660a04287876d152902ce042819f01661ffa1d7c42d0d4a278c2f4878c84d317bc327865113420eda059c5ff05ee19b441280150166217c3048b9512ca0ebc13c86a5190e218442888650c620b044b687530eae251439186750ae632742d184f4816712f433682f7002a20942ff80b310c21abc28383af0bce17a4263878d08420ed41a840b3929632cc4284085833e1ffc17b866d10ba0054042886509a619b417b8015010a219435280b31626217a059c2f70cda00543528909104a214421685ff129621845d78a7b0a261bdc1c480b3068502162ff808518a211c40b6cbb110c102162ff882502da2144134885f010a218435787de84d320940b688510582252c271826910c21abc17e81050dee1084513416d8752183413c816d0e12321c43088951691067e0cf8856876b154408d43af8d5e255a0ecc35f018105b660186af076903565f287d3134a13a4249862b0fb61c9c47a81fd1a220644087801a818708dc47e8747128a31ec1e8867503b2148c1df85810e3e1eea007c6310eea11ac09386c508362494083810f0fc21fb43f3894511ea236c0b686750cee25b40e986ed006e1ba43c987030f7216041a38521089a0e54493823b16c6030c1d7800f01a9049e20481268bb3185c0bb826c80f3032403c457d821a24ec58a830288971c641df42e791fa25145b389fe841b33dc19f41278b4221b441381270ea61d5c47e89451282067c1ea844b0c39049e2be812705ce1dd423585a110da08341f542a78b4e2982106c813118a0a9c17d82fd107e20f410681fb046e18f453085d90e91169e0718ae3059f174c12841278b4221b42be819f1002209c2d3875311fa1d1c4a283d50f8a214c11b863d024e0b341df82cf0e3a1b34147805f0115169e400857d0b4221b417d82fd1a0a214c08388271002067c2d0886d046e18f441c87d107aa187427285a70cea1fe43a2874d024e0a3c1df805f0e3a1b34045483991fa1d1c4a28d090e322b841dfc2370c7a0efc63d4827833e16844368af490030b9c428457d8b4221b443887530eae23f44a28941033e0f5430e84f108971394275857d10ba2164412885f13a6112c0b88ab08afb187427882e70b422002027c94511fa15f40ae804e9003200441c882690e31684436887107d51d2641f863d143517663a480e085cf1ffc2d0886d00d20b9c2ec87530eae25144a088630c3a0f5442984e50c7a19dc222880990b230e442f45d98ffe17642d082e710da0bdc17d81f3033e27bc26e84e51016053c40449ef8c3a1f444a285a110a618f433b8c83088a05dc1ea89ef10b117662d087ff05ce21b40cf8c8505f61d4c3ab8945128218741ea885309e21394275882b0c7a20c42ec882e943719dc509c2fd05f6012c5194397872a0e5a363c1f50d8d064e0cc819284bf185c12f4a098402282210bc617042d27de3098cfa832705dc0c944b98c3212e210bc26f042d1d4630487509167138c45949ef8c2a2a0a4ecc131147d07ae01081ea9383143444149238c2633aa463c2411745228e2798cdc812f186404b48878c0e2df237fc6130dfd201e30b8cfc85cf228c03488c7100e218c27284eb05cd202e13a84dd14562322404c1f304ea28ac44342e784ea1dd41ea880905ce0b9401f8923003a02d404a8858900f01a440584e509d6201a463c06910c613c441248a387d621b403488630c3a1f6c47a887193820bea436c8a314cd20e63ba861d07aa13744638871107221b2451c19f0576))) (q (ReplayFast.packedGroup 6 0x212c1958844806f20c401b882a82331f443ed88fd128a23d40ac4035855a003c0598193000a1ffc0318015006a04641c4851700460d0c1ea816b90be0cac42c41198d52018c270861d0fb623d417d82fd03e604141c48517023100d63548063071200d426e84e1106200dc0aec3d51055046637b8423149d00de1c486a90c2a2f9c19583cf130e0d0c1a88cf70ac6163c2e1403580c618743e887db0fa6251447a89a505f60bf444c81f5020a041c24680371609003e01380b3032600143ff801507d6003c1f5886508d6204c09480350ea61d544a2890b0faa294c22284030f6d00d6031808307aa18742708631024e0bec17e804b02ba05ac3fc87f30e8a242c52986d3075612ac37782390476070401a877b0232022c4b187108383012c10787370e761c6438a81690232038c12a416b809619d457181d30555057617d82fd009626340fa87e111fa251415340838c621f443ed894511ea1f5433a82ff05f5003e031808309c2018c0078837117a008c498832b0601056617d82fd021e041c44f88d88107018c30e87d31216030c43240378b9e2e4418b854b0959009e0c98850800b1ffc031801508d613bc30e87d10fb623f44a288f502d600141a0812710e6035440a4005802a018c277861d0fa225143e989a50fb623d447e846b109e214401380050cea19e42e985cf0c760944127862b01de057437687930d721132002c03700c613bc30e87d111fa1f6c47a884f0fa6269409385d30b9e18e4128824f0c5605740ac85810f761ee43688083000900de03184ef0c3a1f444a2846b0cee018c277861d0fa223f43ed88f5109e1f4c4d28127165a0bf408386ed006e1ba43c987b90b020d1c24a844d0c5607020b5c33102d6018c277861d0fa2251447e846b0fb623d41a04027804e018a1a0cb2d05fa169c68a416b80c613bc30e816b10e90cc603184ef0c3a1f4c48580c30fa2251443a8027117a1f6c47a884f024e2cb417e8107006e1ee419884450cee19e431c8580866321ec180c3d5115107065b186b8818718c4492400f8c62018c09389250bca1f8430e84e10186003a0c9c85d0ffe07040318127016600543368193055a0c0441282750712145c011897f07a211c40a943018fb623d43e88945024e2a041c486a905f60bf40f981050dee123421184450cf215cc46185c8855b049c43041938c3a137427084ef07aa273415681931062068441541938d52137413a838900460f440c98990855b137430d883311922294405817706562c72134c5170b95070603180b3002a1ffc0e082ad116a2064094816b0c3a13741ea88a1012a06844578be504d220ba156c1c10ffe02cc15642ff83a6284a156c06307d6005415682e782d62192156c61d1026138427783d5104a09d44048859004624c41e284828557083c389811883831ffc03183eb0166005406481c1116a18c43628925020a0f543f087ed0fce22844a288f51282186404a83890cea19dc17d861d0ae611140f984dd0f6e0f2c2e383a306de110a134c2751491070603188650c6224941ea87e10fce25144a086770c3a1114270880883432d341958807001105ae2f280628167215c16088510576214c42e801503421ffc0598c1e81ab1aa438040b3847e0acc09380630c3621840b58825192634bc031861d0fb623d40e086df033e1c9c05981fd0632006c0c840b380c618743ed88f5033e070436f80630c3a1f4c4d287db0e4e0b040fe80d50966062c24b80b28343068400ac66d05ee00543ba8802834321743ff8857058221441f581a110ca0aec42982b3047e05ac31880630c3602dc64988df1249068603183eb05760acc432861b0c62152447088531926065611f816a81bf1c8c17f409789be097a031c06310c502161db8069863a0d42021c04301ad018e04280a10342018c2fd809701be14644be8acb00d21a8c331866510ae27045e583270656216c42e885110be218416084df00ce2f8206fc09700c617ec04280a105ee01a442b819501be0a0c5e588cd185a19941988b9281bf018c04b860b034201a442b841301be0214336826910a60aec43089170ea62514570885f16921b02134c39d010a08fc68e8ccf11722174697885f10c233945ba825f8af219f20cacac90cc619944e0414f87b6216206fc1a110b5018e432806305ee131c04b819519be037c0a782b0832b068428c85ff12fa216c042811510a22174160819517ae1b0c22380b70d9a214a04bc0850342148a031c25f03420214050866d05ee131c1348b4f19be2b2435d80df05060ab4158823f0ac21ca40e385ed00e6018c04b8bc9052509a6263825f04d2021405082f7064214342fe886105560cb4451849b13060ac451a855108720d441cf878c85570c846958341071a009214ec0431329097e12f81a1098e17fc134885b10c22e2c14e885884bf219433681a105ee1aec04284c70bfe09a4050885d104a216c14e885904be0a0c3c2425f8342216c042829d10b2144c3068c6f04be217c155891717ae1d54485846d14a50aae2718493010a18c4269829d022a0aec16282c310a602dc4fa84150fc21fb43f387eb120223d43c5879916421bc436886710f0611ec1bf8547181d0a761ed808484d319b40d082f70b421aec1348ac90a460212134c08504d2146433681a105ee168435d812718062b2c29142698cda) (q (ReplayFast.packedGroup 6 0xe744c98a73090a03cc13b40838fda23d4409810d13e60c0c15a8c0080d71fb447a8813021a0c0c17e8205056601ac43e406f904a218c12d882510c609543368c5319b209540e08865038e01bc1598863038219b401980a110a2072442c808107b6216c041869904760a6c287881310ba043429d822683930bb43368c53073a072433f8b9b0795071e12a81c1038e01be14f806f1889071e0e080a1053601cc32681c7048e22fa0e4c5ff03910aae181840b17aa32f455b4285856a28644868af685032684328427780b204da12dc5190f4508c6308845705022cbc48a422785fa1d4c3aa88fd12160b3c32b41c1904a0704431825504ee184c5d541d386aa1dda0e0c1c110c61a3c17b882503a6216c0a785fb0391074e2fd866d03a50706428883b04b6218c432811503820bf43a9875511fa242c12a8231050a217442c8549044d0a163aa890b0bfe269442e85490cba195c20185cf050a2e4a118c2ab05e621641188860855717fc08a82fd0eaa242c66f84030cba150c41282f910c1070612a882505ce053c41285ff057e19b462980a1073a0be41558861055a28ec3ac8205080a1bd45ce832b10be070442e42f98cda314c34b85150c490b9e28782e7029d0bce3368c530d2e25c2173c5ff0cda305434b8cdf08060ab6155886118961d52155cce510c10a9e2a1865d0cae030c1b081c2850b0c5425a425b80660bdc0508863050a20a4416828304b50a1642d87cd04a9096e3368c530d32241a12ac03310ad08ee2ff8c148107300c42d88610a2a2f6a019c40910ce2b141f180830066056653f886281ff00fc0448c128107020c30d825481071b7411d8653006617842ee85db0752115c43180830d32288c07f868303de00fc0ac88e684771b7401985dd07521a7422b8b7f0062164411d80ff10c600fc2fe838f091a144c4d78051068a305c3e5423b8bc2176c1e5419b921a19720acc5e10bb62952019c6dd04aa1a6439283d710b2095434c82ab0812314c313827716e62d2c5ed84dd02b20434019828508ae0c9c0cd88650db615cc42f8c8710ba0be42498753120213020d0c5530f85056612d81590d1e1a4c43183df10b5056636e881304b60aac12a8ae50c260684430820500660bec57286130342218410284350fc614c43aa8759134a1bd4251882502b20a9c55f885d0476297a153c613086a114c5ff86db05de15cc46b8aa30b5d068621a87e30342154c1a88453054e1b6a155c25508120bdc0e9c0a118a6074a153c5910b76235c24540f581ea0bca12dc8650dba066e12d825503361a6452f8861054e1d544d2890b094620940ac8b4b10ba14ec249865d075a12b2153c03305f6128c643419b83360952142c6990c26258422b8ce3079217bc12e808285031a74536425b84aa102462982f701421b740e9c69917b6074c313425587c6218a11dc4e713d908e61748264846308142a182fb0ea61d5447e890b044f2ff44ff420f8abe14242e140338066102443341e9921e15a45f741d38a320a0a0e4c5191595070626f895a836b1f0433e403387ae00ca0d0c563087a1f8a0cdc61316e5035629681e90b3500ce06a82b308120f8443289e910b200cc42d40d5881203544334195920612b20c9c387044e159a06ac6dd07c6035208cc0b710a5035606a82b310c604642ee862f03262b142d0869908ae2b2c5ec868909ba321c2b98b5b1696267a0c9c6130bba2dcc430415989da2d2c42e40d587c62bfc06a86dc82330acc08c40c38c6a18cc061411990c6020c56240d590a60acc06a869910c5035632680311589030e4ac8ab7163d02ce29681b481071a64018406b8c9a00c201ac4171981009e31a8910802b01ac0c380350ffe018c0938005002a186c33682f710c218042ae86a9004e0e2428488ed0b9a170c0e481e3046200e4098801f13b21bdc1a184690cc20f041e283c3016a17e449b828480d71ffc0938015000a00d4430855d0d520e2428485c30b9a078c03183d5104a2164011819b12e900d601a8864806f02dc68340358c6200d403183eb000a00541c48509006e01ac1ea808301861f843f687e7128a23d44a087d50cea0bec222857303e6171c2b08823108a2f944f2884a8107018c00a87ff07d601ac1ea80050a120e2401a846b104a02cc124808317ca216442f816b01aa274a059c3eb000a142442c885100c60b9c05940d583020f3c1a1817b19ed00de03183eb000a142401a87ff002a01ac1ea80d5071218c423580c901861b1408387e10fda0414087894511ea1f5433a82fb088a15cc0e981f30f6e171c376836f006d03564128a810ea61d544a2890b0faa294c4098445080604a43db406b8576214c160806307d60014284803507aa01ac06187e712822144031882510b202ce5f281a110bd01ae160885105661ffc11f881310b201ac04a861919f2002201ac03512ce001201ac03510c900de221879304b500d6031801508d600d43ff83eb000a142c1ea802316d20c7c4df881301861b1408387e10fda0414087894511ea1f5417d844503ea1edc36884430f2e096a01ac2bb10a60b043ff801510a20acc0ca83ea804f19142118280801f018c275820515e5001642b885d000a003c3ff8015055a03544094005801e009c0598193000a1ffc0318127002a0ab401a81190c3a137427083d5006e0e24011897f0686) (ReplayFast.packedGroup 6 0x8ac33b452d8c320184032826d123a0f32281c4031235087e3c585028137182c195852d000e026a108c21f042200fa351c2431959028e051861c86fb25bc623418f9622063c00c86ca85f30d4c18d82f906f91a2e27587a08b2b12cc2c04239874a1f4a10bc4b30046085a045c23f0471006e0bb826f145e0b6c2ca400180360004045467784f628a22bbc4d3092a1a1226cc2090a7624ec4aa87550eae10744d2890b0e4612b426c8aed0aed19d60c3806e8ce30cac0474663892a1a0a330c8f9131d143e2b4850e8ca30e7419584cd1739021630188f3010918ee321847709aa14ba31ccab512de09042fc462b8c26309215cc2b9020e0bf230bc9c90d0d18560488262882709ec209460f8e7225aa304c2750b3d17de18f850d17d917960b089d10e861b5c5cb45d982fa141452582648b5f25143058a69169216042ef888c845308a434544998652126225ec2010b59026e04d83cc866312f419840d5897a0352123c24710bd06860d0885e83d307a442f45a98bb2217a2d3c9e510bd167e3f2885e8b3b1bf442f459b8e16217a2ccca1710bd13e627c885e8b2f24fc42f4595926a217a2b5c56b10bd164e46a885e8b1f260c42f4217842e217a26dc4db10bd163664a885e8b0f231c42f41e5897a07922c1c4bd117106c60d8885e8027004c42f45819486217a144c28910bd15f6396885e8adf29c442f4567955e217a0c0c18110bd157e5f3885e8abb296442f4551972a217a2a7ca2510bd14b65a9885e8a4725ec42f4515969a217a287cad310bd142e594885e8a0b2c9c42f450395a2217a27fca3110bd13f63eb885e89f7274c42f44f78e1a217a0bdc17b10bd05fe0bf885e82eb05d442f44cf899e217a0b8c17110bd05f60be885e86570cac42f44f58b1e217a279c59710bd135e2c9885e89ab161c42f44cb8996217a0bbc17710bd134e307885e899b185442f44c78c12217a25ac4ff10bd12ce282885e895713dc42f44a789fa217a0c1c4bd0305128e25e859a830b12f40c244a189aa217a24dc4d710bd125e25e8598892b163442f4483899a217a23cc4bd094d11de250885e88eb126c42f432d897a0cb2239c4f310bd11b627d885e889b2e4c64440e385b21934071444b8aa2170a223c4eb0b65110e27288e0887b1e944fe44398a762382022c8f5008a0c0a214c6371971104e0118095147a26a44c244098bf6189a1e8c40d0da90ebe239847912a90dee1048bdc85a309fc50342858fa6242c3ed88f5075d093e34887e283ab142408d41cf8c6a101432a41898a86232a027c2d1009d05a631e895c827700e40298c4c81c7184434240cd8a922382065c315096d03060368b7a814f18dc15a82370fa21f6c3e988fd0e8e23d4053890b04a20a3c07082fd11c2196402f83f101960762001c6370c3a029c3f686570cb20d7c15a823704a2093c05187530eb61d1c147828d01d2017c1f881d50276147c06088e9019e256414280cb019a1c5c3bf800302d228dc0c4837b0dd5028e15a8237049e094431b86570cb20d7c66582fd039e16a40c4804b0146038c23a88d914c2102c36340a7856a08dc47a87450e9a332c17e824f051a03840e7804b03122fdc05341d798a61a6c3434015806600520e9c61d0fb21bd43e9890b0a8614cc470865d0b6a18d423b81d2808b1c9c47a82fb0316064407281d700890f3e3aa83a5934a242c12a436d86da0c92047c3a5011e0f321e2c4151769022e129824f01da022a1e1c64918461a121e0c29510a50ebe6828cbf075a0afc16743ad8a66102c65f8959156e23ba1d5c5db141d0e1e324859486bb152c0e1835d096d030e2b98a6f07fe030a1bfc20b031d0d6631e854e86ab09e404a86fe868f247c1db41e78d0a079c2974341846e2c1c65d433180a600ec1c68c0886032be465242ff8c6614d432a42f98eca1e02179c38d0b9501ce003807285cf1e340a583a08473184c11c404d8b5a16d42bd804c859f102c17d82fd020e2ada156c29103ce06ca0a1c1430315036e06d872a8557315c4d589e2854f0d2c1a7856e853f13b44a0861c84ef24044a28a77174e2a7c56b8157064e0acc2228c3084b713bc30e87d312161f6c47a8631033e102c27a88e084ab15244e342478c1e1bf211dc2b50f6508c64f884b6838f18dc30e87d10fb633143e941b98c6e1f443ed87d30e8e23d4485828d01c20bec0dc8656838318dc30e88e10fa21f6c3a388f5051a038417d81b9839a06e446c40f3827a2e0a061c68d0d32118a018c8510062020c037403184aa01bc01881c101860f9442340c38c221a745b0884d0656212c272861d0fb61f4c47a89a5121603cc68281c71022338442489fd0a76124c061865d06b212b20e3c10d0555070612a806f0062071c0e0422798fe0e743728cdf08520d420facc730b05071e30883b90d3a2d840e38861040a05ac17d84e50eb9071e15e82bf038e21840fa87db0fa61ccc48588f5054d07d63088b610772072630e84e502d5071e102886081e70afc585403180de00c407941c180de03ce1f2885a8063219412a806f0062020e1ee885880d70af40fa82fa806308c441d80a100d600c4082810d14e6100c217881b0cb900c617b84570c222184102854312aa195c201862f14e60704018868303de235a035c0a101e610bc041806a81e7115c1ce899314e603cc5cd41c188ae))))) (q (q (q (ReplayFast.packedGroup 6 0x9d4036813307160b6c3b2848107563102114c27505be184c620419980da145c2098199033a002419b831d027e052411482630826347a114c21702662fe41d98071091e121c01786a108d208a41a782db007e125c0f8414184ea104c288888f08de04cc5248141012224dc19b836d064a08a41a5836913ee16ae234848688df11bc131414184ea085c20985170a220cb426e81331492023419f8009071605040a489f70b562272237c61b08dd16ae19688971126210c2bc853f185e1e2c3e0894f0b551a9e1b8848e84c7098c43144098d4e1022131c60d042e09d401184130a322eac56d832d132d065e13a8197003a0b6c131476584ea0c4c5fc89a28ec722944558ab310ed1d8620a865c8ebf04c4090803e8ebb0e2c01f475181ba04da3a6c131071612323a4c38b091d1d0e04486f682e32ad40b8849a8e770e2424745c38712170a39cc29710251cde54788548e5b17dc58046cb90a60a6442a449990ae1ffc4128a9510b90dfe35a8133062501fe040807f0d9628143b18498803300641bf470f871204a424746e78a2e0e241a2455d896a05dc2ae46bd819e1ed231fc603085a19aa2d1c18b02ae266a2c2c1b70551101630e87db11ea074c17d43ad8af22b5c2d5844506ea12121c3c12b007d0d7620884050891050e0fe84e902c2050c5f2431b88a60eb211ec4950a9e11cc59e858e8247048c22c848c8357145c14541a983c2077449e8386834f145c1158a4e81a310c433540bd81a22534559401789da081429f811517ba168c3a987550eb2006400b87470e5e269437a81bf06ba12dc33e81a90356069c35e831b0ae608f43b088870e1e1b9c159863f017a0a3a169cb65040213ac29f861d053e0be43ed87d30f821c9c4d285b50b5a06445998ad5096e0ddc006858506361d9c3dc404f840213ac29f82f90c3a0a7c3e887db0fa61f043fa804f0e4e26942da8191095e12dc1bb8379001a173c18d875f05a5147e31b88e085f313ac30e829f0fb61f4c3e08727134a14fc1008191096e16d45f5800d05f10d7e15d800e86930ad411b86370ea61d543ab874712162504146840b0cb225ac30e851f06be13841a44729846e0ad42f2472591f6187238fc209160614ec2768b848e3b29ac2e44717824604d401f47158a7631e43f386550b9e263c4208cd48e270a144c7411382262c0210fc723043d1c462a488e28e1b0e241a1446d871e1232198c34306620092186c46d0d620e2435f848d091e0fd41868a4e838308dc30e82b50fa21f6c05388fd11ea274466582fd00960702382c8df14311b0628b86c08def184422b86868dd708642e54093812600fa307c60f153d13ee1ee888e89f3108c21883508793108c1a8417f812a13ec19583c902fe13e218fc475063d0ff604a8271026602d449b801f05b6279a18fc3210c0a1bda0c0c4a70712157c266832b0dd613ec0c08343063e05ec1a88cf707ee04841fe46bf8d6a04d409186be8daf0f941f183dd0dae1c144478a370c3a2f9444b84dd099a0cac1c4855f0dd60c7c1a883a308a20f1a382c6d707ba0f94050818717ca28dc30e84dd08ea18141908c550656229437bca350f0e0d44372c39f08421e3236bc3e3030e1b945f286d68dcb186c647861c8daf0f741f2861d09de1fc44508663873a133419583c7094e1b92225c4d508950eb62698662840f13341ce86d681cf1f5417d82fd07da039c103895883a70c0c07285430fa61f6448586f50b5a074c0ed83ac8c8f10841a845f78c8a190c1a881130cbe17b42fb4151827a2152089c11310aa27a437b813d802a215a089c8630c861914382818705460d4437b89e90c8e17c42f6860110a6215c2878a3510c22d1c4288b41027a09c40898d1a827b04f40a8470b870a123a382c70510491c2600381508e0b151432f85ed0c020c7c621470185b631a237ec03d0fb91bde3008545086e26e2378c38b067d0ff622a848687f70fec1fe46ed871604d424646eb86560cf227cc459007e33dc1c58342848f0cac27c84ab08ea091a372c38908a20cac2af806906791b761fa83fb076d1b6e255847502351b5e19583c680b3122402c84848d9b184422b8b2e8d8b02143b885530cd51b0e1c484848d830e242e646bf807e1cc435dc4f50b951ade099848e8d1714ec34543bf85960efa066c631019900c60c3803085030d2c14046778a2e19da114c12f0451075e33681d6841f0e0410742d18d620b42235c46b0d6d11062358440887f11ac21f439188d60e42232c46b08c9118e235846288cf11ac233448d891a216a243c48710b5122e245885a8913122442d4485890a216a247c48f10b504c6098885a826b04d442d411d823a216a090c12110b5048e091885a88a3114442d4425884a216a211c42310b51086210885a8903120442d438f871e216a1c5c38b10b50e261c4885a88ff11fc42d447d88fa216a22cc45910b5116e22d885a88ab115442d445388a6216a22bc45710b50e161c2885a885710ac42d44338866216a218c43110b51a7634e885a885f10bc42d41298252216a095c12b10b510d621a885a8d6b1ad442d442d885a216a354c6a910b51a4e349885a8d671acc42d46a18d42216a096c12d10b51a6634c885a888f082422346b98aae046a287c6010a1d126e266832b0935026e5a48acb0bbe178404d46af92021a963e8861c8cef) (q (ReplayFast.packedGroup 6 0x2742ed85e10bfa300c42e840d0a7619543f0894514d22d5c42c409d81321a6c43382f70c3625a4359801110a20274430885907362d3c412858310ba0584249853b196e301c3d58403081a269442b84ad062a2e4a04ec86101321a6c433857905ee186c4b486310d66004442883b916ae0cb43f987f7134a1bcc04e86290bce17a408d8c110d6607b41ed87fe83db02841e98498823715e43188b570fee1bcc04e87f3121632dc42e82290f1a140c08d41d787ae215a04ec5190a1a209465b885c81330044428886109622d2404e8859013212c428c88250a1a217442c862718a6038c4328cb70f621d1414c88a710a5038e65b87ad0fea15e43188b5704990266258850d10ba146441284dd10c2186c2ed85dd02b2300c29d8099072a219c071885305b2241434240e3892618dc11b86ef0e7e1eac5af409d89622d24286885d092600444288519104a058426e88610c3625842ee8159180614ec04c88670826103404e88530c6e08dc32a87e10fce2404490878b163232042ea409d920a038a04cc16119220932008c8610c1a09cc204886501322d2428c850d104a217429d821d1582178c2ee85e11806004404e88670c622824534883b0fc20a8432a841b1025027613982df0dee279c37c401190c2026428c860d04e61024286885d043a2b042ff85dd0bc60cb450e886705be26d400881d704ca07b4080803f0306128c003834d069e0274192846319ee1bc210ec60d04e6102443284dd0d361acc31088670c6215e410e885916ae30cc3f9421d8c62124c29d82770f3e1f842568655062a100c2068b9310ad02663068273081221944308629096208742ef85e118061a6c359885d10ce103429d86310caa1f8420c83d310b205ac27b83c70ace02641a7846488330f4c5348858872f1ac4503431789260c5c1cb43878d962192128c5450c7d045e29b854b019d042e08581170dd1076e0ed84c2823b04741c3404f809e0b4a092c90111fa13c42bc81610249019e272894511fa15e430785d300ce094454486788827115c37b86ed13910fc646e8a52875f10ac1db43ad864212ac2c743ab8e2e1224247845b0eb90e4634e870e86e330ac4c7436d891e19fc2434349820e2562147c3890d3a0a2c3af873a83b31a7436641c7850a28da0b2c74d011103a648088fd119e059415e88d080bf162429782910d09000e15a82370ea623f4128875712821d5448587470c6e000c14786570cb203a402f834907e207620e0c637056a08dc0e088e10a82071a1b4c38909190cde0198004824b049422288ba848b127c12285f8863b1f4447e823b014d0bd62228486833b13a4496417782ee12cc0ce42d78d6a1b020eac49d03a90b0e0be8ab5094e126a0afc57f02be0b0c60d866f0cf10aa62598170851317fc446426384fa316211ac27d04690986319857516b5097e1d78a00849b058429d84ed0c6232dc60389010f5a100c3de87f50759090e21387ee845b19743f3878b11d5084635a8717062507c607c8400837b2ad4004419d84de0b7416d89a3145905ce28b821082db18dc5ad41318846122a065c2b30e49021e0cb808710ae04c413a8235019504c60de80a1010e0014433885702e6065c34c80cb87aa218a043c1bd10ba05cc0cb83b904ea01b40388009004604c404880a9029220ec04380cb092607c4270819d071608b44ed861310ce05b4432842d091e0eac354831510c214fc2bc8b70845b0e2c42e84e109260cb441d8243045a218429f833f062a0ecc2568487091e1e2c33f87c104be219a121c05d06e21a9c0178487069619fc23441f180c6218c4338699121106760cb83b901960cb4043806d05ad032e043802304ea01b400481310122052441d816f00e205cc0de885d032e0ee44b782890b262ad426d886310c215cc275853f0cfa1efc4d2838b0966032c1a2408782620244036800902de065c1dc803f010e25bc55a858703de136a043c27500da00240988091029201c401f80ab010e30ec154408782e606f442e802300da00240988091029220ec12089f710ce00fc031808702da2194216816f04c20eac18a84dd027e067412681f10f1615cc3e0867d128d04c6011806d001201c40b980ab04ea04c405a8121007e0524316416d8a2e05b425941bd837a052c004806d02790846011870c837b05cc13a8867037a05bc0048243011a04c44fb41bd84ea219c30986a30e3505ce0cb82630831021e0b98197077209d40de81a303e6086410881e110c220ec043896f09b617d430442d7803a09d41a1800902de336a131c2f510ae0f4c0cb422987a6215a00ac857002a219a0cbc8590272098c4ce88590c3209d404a89bb00122944114819700c6218c2e0867f10cd098e42c8619012a09d449b8131135a2922098c01d026202d2114c4b910b1065e055885482a706dc0a9414189be124c29d8637087a12b2055c1410156065a0a0c413028106661c7848e8283216413183d50282066442b421785ba18520ccc06d12e6261413a8bf90012268c4af4141842e09d426e84130a2e1444196814100da066419f8375063a08a419b800904c6085c0a4836905660b5c1b683911312218429f83d910890e4653e88b7116202f443c436d8f3e25141ec876286d3098c30d82750e9e276c235866507550cde16d839100120d941d589da863b085c209832d067e) (ReplayFast.packedGroup 6 0x2e4c1b38463191202bc24740e388ba24dc55c826c80a3186c008885500c627a4629807f00de27843ff803310ae278c42e8c150c4e219c06f8861013a2094443862b0bd61a0c52082f104ba214c02880e306a2114c497801708f22b9403940e3921e10dc1c1844c80a30cec19c8051066a1b744a8835108c610dc1b6406f8022215430d806310ce01fc04e882501be2184428806f0e52214a037c61b002221540318c5310ce01fc06f886100de219434789e310ba02744288825190e207c50840df8d2e0d8a037c01110aa186c031886700fe02742d08c870c36004442a885100c6219c03f809d104a1ca44298c5300de2174286862918fa0a0c071854310760a6c40981110606037c3ab40e389ce03a4394826101c503a668280e90ea5038e06a8813053620ec071840d07e5038e32e89550fda042c399872713022c3c0d781be81ab105404c409d8c36018c62985190cea1344314406f8022215403f861b00c6314c433809d0c522f0c412806f09a1027629d88510a322844412407f8c36004442a806318a6219c2ee85fd02b2217403f84dd0c462d2428c85130c42209464388610a76035442980e310a202742b986850566179458185d301fb07ac3aa40e3811618ac0ab85730f52301206ac07f0c46186c008885500c6314c2f185dd02b217f442e8c0300661ffc5a485130c4214644128c8701aa007c430853b09ba219c31b81410e5227f45ad8a03062a21443f6857306ea23d43428c89056632bc51e40d590c2018c43380e3007e035442987291232214206ac0890d0e1a1407e80d50525038e29d806310ce1da408d88510e52038a08dca4104c903fe0468091001205e467b407f8c3605642fe885d00222154031886700fe1a5c4308c030d3210342f085df18a603fc1e9885902d619ec2c640ff8a7608b204cc11112a901fe0088855180600cc3ff85fd10ba186c0ac85dd00c6314c43384b10b8209e4412885100fe103404c803b007a1da407f8861190e14ec4e780e381c6214a07fc5dd09fa03fc3c488528133004442a861b02b201fc601840d00661ffc258827910a2170441285dd00c6219c04c8853056a1e241e887ed11ea2c0c17d886103e615f204cc01110aa300c01987ff096209e442885c1104a17f442e85e10bba186c0318c5310ce0264341868718ce15cc044801f02360e3424a834311660cb44c986e10f61046e30d801110aa018c4338c530bba02643418573180600cc3ff84b104f2214463381590b8220942fe885d0e3e218204cc01110aa186c0ac807f1806103401987ff096209e42e088250bfa21742fd85dd0bc6018c62988670132059400f811b05661a040c988610a7619744868b02832700e41c68d01068a172c1b58a6b0ae1046e42886850ae6046c14983ff032a0d4429d854910c2064c41d411b8ae621440ca85310a761524430883b071a046a0cac8250cba1f843f489010dea22cc2bb8861190e13b42d64165807e118462f411b838a173204cc5dd0bc6186c008885500c6314c4338099011200fc34280fd184102661a7807f0bfa217430d81590022215403188670072118c04c85310a7621842c48d008133004442a8c0300661ffc00f84b104f221442e088250bfa217408d8861071a157c27180988237004442a8c0300661ffc00f807f096209e442885c1104a17f442e861b02b213b4104809906ea2ee204cc343068a0c9c19583151536124c0ca407f8022215460180330ffe12c413c88510b8220942fe885d0c3605642ff85dd00c6314c433809910c2321c29d89cf10a6038c3af811b08ae116c67b803f071601fc247411b82ca1a1a071c4ed05d61a142b984f3013b1ea445940998bba186c008885500c6314c4338389013216442e5809b83c21a1204cc3890022215460180330ffe17fc2fe861b00c6219c3af848d091e115c22d8cf700ff2e7c644401180221ac4289807f0c4a177404c809b10ce2fa408d83ab08b6114c678803e81370e24358807f13c6217428982f7013a0e5c139885104c62094168866d01360cc41938a9b0f6224043a288a710a60a543cf8b551075026e186839681330044358807f0a26189460182d10df101fe358826305a21ffc289860b098e181c4d5885906620f6c1c44011813209fc13e87ff0022217403f8ac90556075c42c407f86220262008c09904fa2094430809b0022214403f886505462d9441d407f8136026413e882500222144430807f0c3e182c62980e310b101fe430809904fa209404d801110a22d9441d853b0926139c13f87ff043a300c42b807f134a12b418a83c1121618dc11b86ef07260d1a03fc49309ce058439f87ab0e4201f465b88cf00322a4c433807f0d360d0463281ec843b218404c827d104a026c008885116ca124c273816104fe1ffc5928c07043a219c39f87ab0e421a6c03e88cf00322a4c0f6807f0c9a0d04429421d921614ec0b08c0710ce1a6c10e862f0cb508761f083d7082621620f6c49309ce058439f87ab0e4222cc4678019152615cc03f830082371bb430b409d8c3629fc4b486248137026413f87ff00222d2404d84c707b61acc31283d71805026e13e827f10b20c4404d409990c20bdc30d80990d3625a435988670c6202741448551111a215c42e85e1081a14ec32a87e10b5e317a04ec0990d36219c17b861b12d218c435988610af2))) (q (ReplayFast.packedGroup 6 0x30a205cc603085a2e4c30884570d2624a41978484813b004443183e310ae0f7442c83e5006e215404e88670d42104c324864b06a210ac39e409d8022218c43283e310ae0f7442c839d07ca18c404e885d0c0a0c84372878d080610ac52983510fc21f9c24e894512821b5c41285110ee616543c385310886218204ec01110c62194318803710aa0f8c42b83dd10b20e741f280af013a124c05c88610d6a0e240918731017614c416b85c9104a15cc36b87d11202251445984c10ce6214419384450c320f1a05dcca10da502e6318853b08850276008886307ca0f7442c83e310ae02bc43286310cc610e443040378022218c43280bb10ce0f941ee885907c6215c04e8813085e337c42e80af0c3a1f4c48587d1128a18c401b80b910762fec29885350a8e14ec43086590712088428b87770b8e0fb459d40af8022218c27080ae8173004405c8862806f004443183e310ae0f7442c83e5013a204c2178cdf10ba219405d88670c62209464986d7019a2fec3e887db0fa614d42a3894511ea242c5968659006e039a04ec01110c602ec433886507c6215c1ee8859021a030c66f885d013a2094649872517f614d412d40c38176219c432801110c60f8c42b83dd10b20e741f28403084210ac52983510fda1f9c47a894113e62b3436b82c110a62094428823f0c9e027430c87af10b902ee008886307c6215c1ee885907ca02843088457125205ac05d839d08ae33ba05dc01110c6184422b8929064e21942178cdf10ba1384249861d0fa21f4c480890b098215cc05d80c310a618dc0e089fd10a22184520869d0d11030e32680890d1902ee095838b090d02e643480cd015f198c2758860813b2194318801110c60f8c42b83dd10b20f94086868b10c20e24331851709c2238430e86d90e4a14c429a85470fa21f4c0f982c5128a242c2e3840b0ae6033c57486728133204c14b842910a5022e55f863e80ff215c037c0330ffd0146112883a808317742ed868705d602243af846c805310545c44017852a20ea008c01110aa186c031886700fe027400b888d00520a0c5a48c7d0082215c0288c5f048e297a028c61b00222154031807f002e2d2463e88670f4621940208857081a027406f8c8710c2209442e84ed0a76097a020c01110aa186c031886700fe027400b888d00520a0c5a487a310ca31f406f8c8710c2010442e853b01aa1402020c01110aa186c031886700fe027400b888d00520a0c5a487a310ca31f406f8c87075a14c402080510132204a028c017005201fc30d801110aa018c433809d111a01c41414041882a1402014c61b002221540318867002e2d243d1886500fe223463e809d01be321c430882518a609e43ff803310ae00a41d685310082214c31b877c8083005c008885500fe223413c87ff0066215c30d806318a6219c04e882501be21846438b490f4631f44328029075a14c423a823f0c9a24bc1bd87550e5e242c2ac883b078a06fc40981a501b500a6432885d09da14ec1bd87570eb21bd42d68573043d005e00888550c36018c433807f013a314c037801700522174286862904f21ffc019885718ae0cb41ce80410cfe2eca020c61b002221540318867002e1a64347886500de314c03f802910ba143431482790ffe037c430803310ae027462b832d19be100c4128c87008232d442940418066215c196839d09ce08fc3268227048a248c409849112761d4c480852d001100a630d801110aa018c43380170d1e219434c807f013a209406f886109ce124c02080290ffe00cc08a84d910260a6c41d83cf194d00a630d801110aa018c433806f00820ba4326823f0926005c34788650d3201fc04e882501be21842738c8718a609e41aa808b0dfe0794048872b00a20dd4014831501862dba028c53b0b6a28043df8415074a02da020c61b002221540318867002e1a3c432807f01be21846618852805309e430d801110aa018c62989e704ca099c07f8c88802f01bc30d801110aa018c433807f01be218404e882518a6278c4f0885d0ffe00cc42b801710ca00a42f7864d0c92192c429806906a22d141d740298022186c42a806310ce01fc06f8861013a321c0378c5313c6217400b8865005214ec4f087ff104a139c34285730b5a1f1c3df88f5134a24ec5aa881310760a6c0b688528053215430d806310ce0acc17488530c6e03f417d40178022215430d806318a601fc03789e10ffe00cc42b862710ce27a402880170d061a1c295852504ae2bec31f839d029d005e028851b0022215430d806318a601fc03789e10ffe00cc4f1885d10ce027441280df10c2139c05782b305de2904174804110a600a43f1855b107623c400b811d0e9100a6222861b00222154031803310ae219c03f809d01be321c4308825080610b421d8115002e204c17d87550eae1d6c38387230f322bb423d837701a6035c05d86e3005102be028861b0022215403189e918a601fc03789e10ffe00cc42b89e310ba124c3138867013a209406f886109ce321c44385730a4a1f8c31f8403087604541bd88130ea61d543ab875912021c1c39186f515da16b433e85b30a7a207c1bc83db10a621641ce83c304b20f3419384c502b602e2028c61b0022215403189e918a601fc03789e10ffe00cc42b886701be027402884a3007a1da40f7868701c601a41a884370fc6) (q (ReplayFast.packedGroup 6 0x1f4448085d701da1f6437a804909921f6c393818b03f21b443b783bd065101261058048825713a40b080e317c628da071c859065a05340958861071234ac071415b871214242e641598ebe1c2a04ec42308a602720a6c14d120206742e789450282347c45d84450ce6058427485d7099201ec19383df10ae25440a7c61110cd053627486a48287050427486af11a505062748140814b13a430e87ff02c213a43e887db11fa240439380a50bad049609287d0828323f435240a5814a0632095c4e90c3a1f4448088b310b902161378084823b14fc46540e1840a13ac36c40a38c06090a025c22b0d81000e11b82b50c6e000c17e8ccb009606e4051828d01c2073446c40a38e961d1c3a087e10145046e52e883a822b0a7c0da410d8ac220ea085c4e10e49030e1c480c28213021c42840a78382139405340ff87121afc06f83f5091903f6031885481d32f3424640df87121ada069c14d107502ee1b78350815f0044431409382c213b454980190a762c6450281f90af616b2044cc5b189d021649b81770b3d01ae4af81848083150c2d6403588b61232018c3c11075009e008886310aa00d41ec83b9006206dc32980270fc21f9c4a289410c3a13741ea8857008201ac21782b080d7004443180670ffe18740428861071201ac43382c1174a1f5408282f4810b00440428862804f0044431803507b20ee401880270c3a137403383d50ffe215c02086d30cba219c201806b10c202164c78a3710ba0b9c412406b89ba0044431828f104a324c274831e808314c42a4854310ba21841d6832107120cb419e40278022218c42a8539006a0f641dc80310ca61f6c47a806b004e294c32e808510ce14c42a485430a9a18d442e8861019e02ec34e8109047a02bc3ff40278fb61ccc42a801110c600d41ec8403004e010420b841d0a9a0d8440987030cae23943178853011208140e1408990ce1f6c47a88550022218c01a83d910c20e2434e8089091e15dc08e814303562092013c403004e0fbc42b86570a6215242a1885d07d2220a020c40310aa004443187db11ea01ac29c803507b2033c364878f017604243ff804112b21b1c087896d1026219c049839110c10106083804081770bf418182bf0d8d024e29c86c90f1e0f64142804187aa107a01ac85510b201043ed87d311ea242c035809306ba1f6c47a87d31216024c201801110c602ec369865710ce18bc3088457013a21841028035080a215c2758cdf10b902761c4809c817715242a1885d10c2337c1c4801508ae027634e8484812701ac3298a530cba021443385310a92150c2a6862f0c6a18441f4886108921a741c484570d0e12344d785cc80830044431885510b2024c04e80670ffe187402084e117ca034a04ec01110c6215c00a83df08ad0106008886310aa00c442c861d00ce1ffc06f809d10c21374338816b0176010464940bb8abe11d42a78a35002a0d441fb8cde813b004443180670ffe187426e896b146e02ec41240938022218c42c861d00ce1ffc06f8093013a218206fc01110c6133430884e117ca0054069c85d13322092061c75f09190276008886300ce1ffc30e84dd013a13845f2885d104a266442b801507be1a741c4848d05161d7a04ec85902d6169c49484950029024e008886300ce1ffc30e84dd12d628dc266882514a201060b880088063004443188550ca6176c2ee85e10062168406983eb10ce037c01a83d500820f1c42c4035840a150c3ed87d30fb223d448586f500d60bec1818539006a009c15982bf0d1a25642b985b0808300440e488628063215404e85e10bba176c008886310c200c430e80670ffe010442c80c3002a115c34e868307961d342c8809281871814061404180ce1ffc26e809d0022218c1ea88570712181442e8c9309c213fc011875f0dce0ec4147848710ce1114160898d13961f52018c86110aa02742ee85db0fb61f4c47a890b0082039c302885d0a922634472865d10ce214c201869d011200c434340898566022417e838f020a0db2073c8590022218c071c3d510ad02be196814302e62092020c855013a17842ee85db049202bc42e860510ae005401984570d3a1ffc37b86830b220f2c0208d02815f1f4c485809d0bba06dc2a480af131a239432e886710a6100c34e80590e850276008886307b221641ef88570c0a21742a480e30fb61f4c47a890b00d6073c04e865c81c71814008886307ca187406187fe815f194c3ed87d311ea242c057403181be21842ee801110c609240db865308ae1a742bb832d0286209401881730ffd037e008886301a60f7c06dc4571a35034e102801110c6215c20286051a19030e2ff886310ba176c26e8c9309c202ee0b880b98ce20022057c865107626342a4806b0cba219c32b84570c6a02762088448810b196443240678142004443183e507ba0f8c42c8857013a10b466f885d015e02e443380bb15d61aa442a88610c3a1f444808067010a0c9c5d3816a80cf00444318619099a214416080668177004443183e507ba21641f18857013a10b466f885d015e180c5c983150ee20284335853101760214266849302ce12b205dc6030ee210b4335853110b202e44338cdf10ba02bc5c98315073a0c9c0b5832f0926121425684510f3e1b144808ba710c102163018771073a0f1c4a88b9d08a233b449b8085094a) (ReplayFast.packedGroup 6 0x219209bc4e903fa1b62094c1fd09e21012089c7db0c3903d608080b481e70d4c1ab84b681e31a7443340598c0a1b9419085090f0e0d4414085f300b1037e22b886681bb008c13d822b03c9036634985aa81730e3454640b1926e148a054c3d902d501ce4b782c3017101c613880950b320eea02cc60508560c8a01ac019190d005627a85c4800f0f8c27d4005800a1aa400a842301be002a002c00b10aa001c433800510a20b043548011002a108c089885d042a00d41c4873b020a1d7c02c8724800b1aa400880150846044c1a58005014201c412881250e760374039815280e3001c43380110d52005421181130139016626e84e10d75001600380110d52005421181130ffe0164038800480b3005406c84550ffe016400380110d52108c0898645071207ac3af800500da082c17280a901620ed40044005800a219a06cc6a9002a108c3614059802a11441d1861900b21ffc04a83ca80b3016400a842308a219141d184010d52036424440598142005421184510c8a0e8c20086a9091203c42448059026d015e19b8856806b1aa400a84230e7626bc01a875f025205b40ee80570b090016002885480af1aa400a84230c8a1e6c14983ff0d8500d635480150846191401a80f101ee121420085bf0bc219aa01ac0570ea100560038011006a1aa40798113085a005442a40f3806a1aa407a834d0aa6094407940f5806a1aa41a88563013603ce0038867013b215c19b885481371dc431f4075910a0cdc449405f89c213a44174035806a002a025c19501e6002201ac133006a0a9461a8553069a1aa4025838902461cc42e4858b007e00bc3ca404b806a0a94409804b0aa6190c0e68d2280971aa401a85530022017c025883480bf03242a98643039a061c61a819500ed00d61a8800b0d5210c406f4007800e00d42b1805e806b1aa403a8389013a026c01a409d8436299201ac03f0e2e00d204dc0750d52001c01d84f9075501d632086a9013a072c03a8431070a2884385809b0ebe1ffc42b803310a9026e2c8809b0b9102762b18075800e017e04e8350800f162435480070d12017c0e789c880bf1aa42a985890c82001c34186890bce14bc14883990c2603d41b440078c82154c2c481d90d52116c0f385c9035200fc029800700be0684297832d093a087a02fc05f08b61aa42c4855303ce172432081a9131600fc029800709a607641968509043d017e22d86a90b12154c0f3864103561a1409f8184800f1aa42c4855303ce172422d86410e6206ac0e5824f0bbe176c297868500be06142c280070e1e01d20f3c45b0aa61904354847d071e093c01f85df0bb6079a10fc1b3067d0876428802710c90856031888884271cc41bf420b8d522fcc31f41f98636219a0f6c00702a504ee62d813a811304a4409401d803a02220f5c48f18ba12320b8c02302e1079628b817083c310bc409412d825a204a0ebc16910a5074e13d8824839f04d423641cd95d618fa0e5c6930c7d07263ed88f5150207f427881d2838b0e7427b41c38cc2332a0dfc0e30d8106e635a80de836f07bc3af40ef81de113a0dac10d12f212ea0d1c80d0066226a035c06b034506ce1d98b9e83630c6418b41af836e0a9a0d5c71d10750306060883a833b06dc37e4195836e1c220c9c1b11075063e2b5883a830b06dc15640b3836e02ca0bcc9bd107505de535883a82e306dc125402b805620ea0b6c2151075059e109883a805f06dc01741658ab620ea016c1b7005905560db8232829b06dc0d941498ada20ea0a1c1b702a905060db82ae8257155441d41258aca20ea076c1cb1075038e110883a81b7088c41d40a591be2cc2049c0430e69020661e8a7680f70cac2ce4047899a19c415480088033052441d400189d2000430e400b80ce1ffa000c4e902c21f6c393818b00f605843e888fd046e274400c800b008e0b1c36f86fb07b2000203dc4e902c22f8a00cc3e500171f4447e816118f6219c3e888fd0476058463d82370016274415980490ae601ec344845301b6006203ec8e310b9006603d8857003221944308641177618fa03dc6ad0d42222a00cc8550d42215c43286410116217415182d31075002e3e888fd02c231ec4eb87d312161f6c393804909d218dc052800b1256050432b85a50315002e05287d1046e23f44e882c902c2094c63d89d70fb21bd43e9890b134a1f6c393804909d201ec407800b113a01f4410840b028214cc00c812480fb0204455842f00fa23040498cdf116d01f609686b5115901ee3e88161046e23f4129807b13a20b241598c7b13ae08ec3e9890b0fb61c9c2b9812b02821ffc03e808101da038c41d8539031e07fc0fa41418c6e102c32b86590a3a107435e412b8ae605842ba87ff085220ec03d8081003203b4071840b024b32fc4ac40ed90fe22041ce861108ae0f2a071c6a10d12115c15087fb0102205a052c7d1046e23f44e882b3047601242b980a510aa1a8406d8688814b1f4447e816118f6219a005c2b5001501260a080e310aa03b4052814d026601240a182b3024a219c22b86f709121234324864b06ca0d42092c04917ca1f444808945033a22ec2e7893881db053402484e90d6a1a844308867024a1872071c14d009205040a1823b05660b0442988670c9a115c37b88bb0d3a240443087d1146d0126071812b028605040b084e9146e)))) (q (q (ReplayFast.packedGroup 6 0x13ac30e87db11ea214c15d80350ffe2b345734035800a01b4004803505f502ee03180bb02170f943ff40bb80c602ec42e8d1f00ae018c28081110c060ee4095897702161f6c0cb88f51a622092095c05d040e0764266879b037a0fea085c05700c6214416085010222042a05dc85d00ae018c05d812b03961872095c05710a60aec3ed88f515ee1402074c977081e0f642cd882a8177021c280806307b20d6c088872509c202a60238858811f011c3284079806e082a03ac4a90285017e06f848c806f0194016c07503c200b40578531080618c432a87e7128218743f0894500f20dbc0028059011e02a4270805f110a306c05d80370ffd02ee02c83a9014205cc19683b902720f9c437876b1a122e92054c5310c6219543f389410c3a02a400283510256077410e40a980b2072a047c07500b20e2401680af0a62100c31886550fce250430e80790d6a069c0e54075805a02bc29884030c6219543f389410c3a137403c836f000a004452b80750d6a04b41c48a4f18da069c2468731191e116468d407590ae0f54636805700ea0d4444084e10abd01e60168421027a01e435a885480f301e41fa8389091a04cc2108151005901e6144842100f100b6057800501e200b412780a907ea0fe421080c3011e215c07481a2811f03c405483f507122154047848c81532934016c0f106de00b401280fa805b00b421080e680fb02fc3a6800a805b21640a6838901e202ec03e85cb005a08bc39880bf04e609da016c12b0a5202bc0028531015200b40bd88e3116905ee05784e902f500b61c480f10b9607cc293812b0a5202bc2988403000a08c44cd827f04f2055c0ef8273056600fc029802d062a062c27788b5110a066c540418b8a6200140d9818b116906ce057817b8a62100c51c40a9815e03c42988403000a05ec0548837105e085451c417b871203c42e580af000a0cb40d9817300be05ea0d9c38901e206cc134827304ee26bc24641b387ba1ff203ec4a7015e0534298807c82f720dc41782390c39023e38b825d011d05361b78c6c828b191c42b40fb81be053c13f40f9844e0a9a047c6b508fe023c38b40f7846209e2074c5bb0b7a16e42db8531080619743f688f5100a03a40a7810519ce283205fc25f04ba00fa05cc51707121ad425f40ad804606cc37340a9896a08c413f827908fa040c375408f849e09da032c00510c9018635a813305b60e3c24683f502661ad412882db05ba0e3c24683fd050100e61138251141900b61c484a706890096116822906a1004e00982310d5627a4125827904be1cc412e801b858600fa009c6ab094e006c6748013000a0d442af82c68027006c25386ab00261cc416185cb007e0b4401684a102f602e461b81c4802b267400240138c8a005400280110026040407c80250ef20e8c2e8401380260e8c05c402d865e028a009c0b908be004a012c10103e1006e00a86ab003616ec1c084d505622a3c61a802503da01da012c603017e19aa00dc4d5002a2a3c25380050d56004401685630cbe16f4047801b01520d441cf8507074e018403281c5050600e407d80f7004a0c4c1a182870906133c13640a9811e00b42de865f0ac613d426a8015151e30d43558985005e0d443ca839f007e03ec18980ad038a02e200dc08f005a199c32f8563151e129c0548bf50036194405cc2c7000902a626a83510906133c265839f0cee17e40328506811f00440168563002a0ac4253800506160cac2e8402d89aa00541588a8f186a129c00286ab017200b404780a90615023e35584a7186a2a3c00a84d501720b140168005144202a41638343004a023c03b402d8c0619ac322806906a200b41b94015894e1aac3348145043600520a2c2d1186a0a640a2814d039e23ca0a2c2d1084e10dc253835109aa073c0a284a1000a02a605480ae85a3215c00282c987be02ba163cd1f015d01760e2805d040d0b1625a89dc8587129c17942b18d561cb2157c7c1128225aa156c4eb0cf90aae0a780df12650aa625385c2854f090c13c405d82020a12015c02b00b90a961c5805c854715cc13f4269843209a2150c12b03550a6e1278278852f0e2439d8517090a03dc0d08219142a01a2064c0c90b090a56064843e852303242204077819201da017c0c9005d00b6064802c818f032406340c581920312147c43510250a2e219881285131094409402b8056204a142c66d08c90a0e3368466850319b4234427f8d06219a13cc68510cd09de344886684e7116c433426f8d42219a133c4d710cd098e175886684c30bb4433425f85c6219a12ec2e110cd096e177886684b31174433425789e6219a129c2d910cd094616f8866849f1644433424d8b12219a125c49510cd091e340886684870ba4433423d8d3e219a11dc69110cd08ce34a88668463134c433422d8c96219a114c64910cd089e3098866844b1934433422384b6018a110c2410bb1036606c848e836b18140da40ff8d6a03fa10fc4f10979085e278851e830301cc0c0408b8bee022a10ac4ef10490476276811c82ff12ac0bf41e98c0207a2105c22b05ad07ae239844a83cf127435c41478c86051a0f2c271042d07764b7855c83b3133433841cf8aa618ea0e5c0111925051e2ab81468353001443041a188a6219a0cac69310cd062e118818a828303240a041858c0a0d34140413f9a5e) (q (ReplayFast.packedGroup 6 0x9ec00e402d80ce217403a802d000609bc07387ff10ea04cc113825104e20c4c06d817902ce02c4048c09103ca060c1208c6881cf00b43ff80af0006217407380f901f72144430805103bd03e629d813304de21441388017012e214c06d81790c6e110c29182730be200e2073c25110a100b60a1802d10c902ce118822904ce09e2016c82510ba000c057802d0166039c1d4826f10c2062c0d98277085606dc0a240e784de097c05f8179026a039a059ca370a761f4c48588e5006100b641280af005a000c07c80b310ae09bc430818b041a09da059c017016503e6001826f04a6097c05f8179026a02cc073c86103160e3c08d82a1037a03860d08350818f0e2c35b40b3946e1f4c42b8c0b10a50236137813304e20944189822703da05040ce8225047e271405981c5011a031a03fc231017e04aa029c053027500b6591800390ba000c42a802d015e01fc4f481950c7e14c407380f9000a2184216820509d6263c07087d9020a1bd454c848e81f3002c024c9e9032a18fc0a481651a5e0122073c00510c22b9c60f820510a6070c062c109001501fe03387ff10aa000c0848249043a219442a80af10ba01fc06280f10e262182062c85500fe02bc42e802d00061c4c0df886080ff1404016404986a206840248778805b00b4002886110aa217442b80af00661ffc073898f032a037c4f480fb029e28340f7857307721f44480874d007e029c19381ad02d500b642a885700661ffc0168855000601a6043821c80cb2e64524402d90ba000c42a8857005a03c443080af10ca019420d8370805b01fc42b8087015e2194016841b06e2218403484e1022901a61b8886101c628e429886c0805b0224032886100d2138401e802d0e7501a642881c10231019629d8103131d0126216806d018900f6125818e80072094005885d015e2154001803d00920194430404989de0ea41048a3705f21f6c3ec88f50dea012443289e9032a18fc2988afd10a216b40d08227054501261048ccb027e214a015c41d0a8e28e2001c855015e00f4015885d02ee2184078885d09de18743ed88f50fa6242c024800310a2076407c824b065a01a2024c853057209ac205819f10a60adc36a841d12b1000e277861d0fa6242c13587db11ea067c1d2818b0006214c11281ab03ee056402481f5020e0afc3924159844a08c40fc819304160d4421581588357067c36c82fb020e0acc15e827903ea0124118417789de18743e9890b04d6102c3ed88f5033e1c9c58189eb197e2bbc1a4403d90aa215c019803d0ffd04561c4824b094e0aa42e58531005a07cc4aa81050e7500f642e803d032a219407880af01b31a2c430403d90ba215401580e7029e037c01e80af10ca27a40d4811501f62834218842303de0d443af8267055e05da01ec0df10ba215c20d80af09de28e434585310a9200f443040b3844e089407c824301660a4a061c0c3049e036201ec389007a030c12781aa83bb0a8408d8350836f0934139847d054100f601e81dc822b06544f480df01f612240db8a0c805700ac00541038fa6242c472811881b3096c13b402b904a00ac03281fd015e084c4f48195051e2174277808910c214fc42a8115053e238c2b987c1046203ec13c827f023a040c0d0837501b1084e015886483fb00ac573886482ef037c24680fb06ea15cc223404584ae00fa015c0a110ba02bc42a802b042a20940fe80450f4e1fb412a402b92562094044821301e20e24247848d006e09cc0bb81ab049e33dc015803e8437000c08c40f9844a03e2109c089015e2154430885d0a760824277871518f2100c3e085b506ea121c106c0df1a35082e11282630535081e11e84a7058631d401240ad815a06e20f8c6b3046906fe0df8023005a0a5c37341ed84e2084c0a080911389077e138837e82db05b40bb81dd84e6030a034c389044e089412180f9141a093c1268273034201a410641d9812a0aaa090c0df14c50316244812101890176301839d00ba191431c800883ab008c62d8076839f19145f841c5834200e20dec48b005a17220c5c5730092092a059c0b304c905ce1d48573000a219431886b5037a1114339817309ea135438b81450e7505ce196805910ba002c0b9818b104906f61d486b5037a1c5c2c581450d8506f635a8368836706e400541a38182215a0cdc1330d6a12320c5c0af0fea2504207417b8daa214a05dc34f069a0a4405d8013052a0a64429817b0002214400583d910b2186404a8937126631a416e828482f70d3c1a682910176154c32186ab049a05560aa8279029e347a0aac0bf060e0e342e440cb84a2089c13c40bb869e0d341488553052a075442a8111069e0d3414886430ca6061c0e5800f07b208ec1268859029e032c13c4025846202fc01280ba814f09cc4d8402781be2832001c0af05ee009c18e80a7000505361258278827308bc11e8312825702ec13c831304ae055205dc24b047a09e204bc25104de0c4a007c00f10c9018e03188610c3a1f6c47a87d1128a1d1c47e885305760b345708acd0e4a0bec68487ff190e082438c8087077e214201ac5010ffd003e05d8035000a218402b885d1a5e018c275861d0fb21bd43ed88f507520be404b82ad104a15cc2598205001e25b41598851047e141461b85a8806b0014430803510ba0d7c429403580ae2174031800510c2) (ReplayFast.packedGroup 6 0x1872009c0af10c2004c085885d000626343f38941005a033420784dd0396074c01e4013801621740578003001e215443088650026138430e87d3134a1aac014805110a202ac4128ac3136e14c418a83df07b2215c42c8603073a073c03a83b680a3028442e80af0006003c42a886110ca004c270861d0fb61c9c3e8890107b2014441281611536270c4db818d065207fc0068c6a80a3000c057885d001e215443088650026138430e87d111fa0e1c63d81570ced00f61158170805300c4057802910c2002c42e85490ca6000c5fd801d90ba137427081cb0712007410e86b5037203fc0d340318016282c057402d800618c442e85490ca6087447083d90016065c0e540298006003c39b8864803b09d44b78023007a054a00dc14f045a0964506400380ce000a008c4ef0061000e00e885d015e13bc001802d0036004401480318e0a00c200ec0af00a21ffc00d8011006200b442e80030022006c412801d10c218dc1ec885911ee011a00ec0ab0039014600881d30ffd007611e80510046145c00e80ed00d6093c2e24039846211dc133899a805b219400d8c35002100761258051040d006e01c885d015e00b40088003003a13bc00d823313d2004c430853f053e1f0410f8573019621441ef82d2803b00e4057802d00062174412801d10ca152420a865d0fce250442e8011131e014c430401d805a0044005882503a6007201cc0af0022217401c805b008613bc43285490a3d016e057803910ca2174008882500b621844c7805f8fa6242c04c405b805a0044029c24b0456081a01fc829015621aa00ec9e9046608c40118047003a02fc02f8a0d130a03d401f402d805a002a021c73910a500b642e80af193600440168043015e016c03b8861047a014a03bc85d09c20044001886110a201dc00dc8650a92006a03bc161031608cc4f480770a62055203bc4e1092612bc3cf83df07b2215c42c814f073a0a643e48bd080b700b44124053844e014c127820b019627a40a0405384e2094411389850272024401f4043815e217401c871110c900e65478010803b02ac097801c805b21740168861193602ba016c0dd0023004442a401b882a28e2008c029002200b4001885d015e00e400d8069021500e6275820500a9006e005802d10c208ec4f48029002203240218231049600e410582610432006a021c0af005a0424001885d0052004408884e10e4a1b6415e82bf04061ba44bb87db11b6044447181bb022e101c06b40298052002a01ec16f0482309c2384029815e282c0014011805a000c42e801110aa00a44308125047600f457380af12ee34bc3ed885311ea32ac1f281090ffd00a642a802d018a2154001801110ba00a40888d2f10a60ad405784eb0e4900a657380118006014c4328855005a000c42e805b002201dc05787ff09c2137428081090222218412580e3030e01e429885350a8e171c1ba802900861fb2014c41507b22ef408f80cf0f2201fc3ce8029089e03bc5bc82bf11fd01fe088841511ea236c57b8093060501e606a87610fda23d446d8af716f2074446c8111053901de00887ff015e061c28081090222044c021c8f506062bdc0e888db082a2de402188d880b7000c42e80af0ffe2674280841506e100b60168824807308c40a6402d828600e401688570c0621544f4800315ce02bc02d8861024a08ec0e7866b00eb10dc05d835080b7217427780030412015608886d8805b0ea401640398072000c029c3e5015d00e6412886510aa00b43ff800310ba02bc277861d0fb61f4c47a88db1216140420a811115ee102c17f830313f231c40fb895901d61f3a016c00300232674057400380ce00e4008802d000609bc3ff80ab02660154216805309110156001802d015e09bc4f48055004e348a02ac02d00061ffc5478055029e037c528807680ab000c008803904be1ffc09980ab00c9014e524827301be2e6201cc02d13d2000c1378055004e01e4001826f005a27a4029803904e6032c0088133012e078c01f805b00ea000c137802d015e015442b89e9004e346a03ac42d091d017e12b80f680a7014c001802d04de27a402a802700e9014e001826f0022015401687ff02660c4c0f9800510ba27a461a805310a201fc4128861187e284202ac02d00060044137825104be02fc18480af00aa020c06f86ec80ab09bc3ff805501be1d3202ac7ff04de348c216806d091e027c02a80b480a7016c001813504de017c3ff8003026a014c008c00304de00b44f48305004e004413d87ff04fa020c4314011805a27a4001826f00220944138802700f31ffc03ac083015d004603a8011050d01d601680b9000601e44f4826f10ba01d40588a0c80eb08c403a88508163214442e802d000602e44f4826f04f209cc03c80750166095c27c80c7007d01e60168c35000501d60d48b6503a500b60168864804f053c013402d81b200b4001807510c208ac058802d00ea2184001830f000609bc03c873a816302c4108407581b601d206cc0d9000602fc09a802d04de039c1c780790915039e03a886101b71a2c42e40d98006094c06d8141048e068403a800310ba036412f80bf04de0e3c0ee40db800602fc137807501be04d406d800703c21d2206dc003017e00b405c825f01be094409a80650ffd02e618280028163093c05c4075800600b40f88862803b))) (q (ReplayFast.packedGroup 6 0x8e0c38022803f09c430c8095147a007c49b870080471ce400040218bda177402d4001800e2144412800110a5003601d8350800f02bc0128007001a215c04580851a35001e057806b0046001c010800d10ae065401983d5008900b6047802900960342010c06b0046001c010807100f200b405f825d026a0e2c554802d032a08c403a803913360d44123813080432a3c61a8195011e12cc03b80730e2e00b412f80bf134600bc01082a4805b0654118808f141a02cc0704007801a01ac0118005000e215c430812710a9001e0358023005a001c3ff813300f201ec4288aeb000a003442b829910c201443e88853128a1d1c11b82cb0c7a0d640b4828d0ae611140d2848901360f22003c07b001a001a016c06b00462a3c012813304f600340ea40258ffe0f8c04e4023804601ac4288865008200b4412802510aa08740e3805310c10096012800d10ae106c2788a37014a1f4c429890b176a005a020c02310ca01ac0168825001a215c20d8a530fce002c1ea894110b228dc040886080470104011806b10ca2094021821d10aa21440298861043628da029c24b01e200d41544043904a2c8c0218025804a2182021c543042e010a022c07100ea21640b580df0ade029c3a6804480830104006815080832c8c03580710046003403a885710ca2094005805310c228dc27882010fb21bd402085730ade346a029c0710d6a06e41c480ff01060a2c1a84051946e0572019c06f10a9008e011800d10ae215401980510ffd008e035800b025a09ec0118c5b00a500b60068857030e002c1ea802c80d7022c0574025849608f4103806b045e009203bc23104ae01da04ec00d10ad022e006899c80f7133403d405380a6002203fc09d01150036006801d00e201e403f80a306a101ee03a807100f501de0ba8076807301c401c409d83421084244405780ae0d42001c1a30005022e045800280b30164001409b828e000a04cc1b50005025e0ad800281271e340014091848a000a047c5f70005021e3728002810b05fc001408383d6000a040c181000501fe0f3800280f3143c00140778b2e000a03ac475000501ce0f4800280e312ac001406b841e000a032ccdf00050186069800280bb2cfc001405b946a000a02bc5570005014e0a58002809f1424001404b8ad2000a01dc49d000500d6086800280531804001401d8642000a008c6050005003600688650022002c00c800310aa021c41280af075204a44308059015e0f6403988588033000c060800a80232194006800b00220064128808504e225bc0254019800601c4138896f0c620064036800902fa0df4429801d10c210a43f089450956088200ec00308ea11cc0c281730a15006603882c6801b219403387ff001a0874008400d802200640018231015e11d40098825001a21841008a3709e21f6c3ec87270dea12ac02085730b4500663188013104a006400180af00b21b6c430853109e2238200cc003015e18c423a83d910b20e7428089f50fc2251425585808027266400140118182000a007c96700050036001847508e60614118824b004a266c01d8aa8800702bc006801d00062174009800f00ae0f943ff89f50fce25040278011032e03a2008c8510006003c009852100390036014885710aa003461a8053003a004c006885d10ca004400680191049004e0018013006a03f2029c10b0039013e1ec801c806b00a442b803507ca0072023c12f135900b6054882480530b2400ec0af000600a402b8855002600740148856803b0f8c3ff885d005a13bc00e402d805a007468780ad1049007600e802d001a18743e9890b002e00f65988852803b0074016c003013a00a6001802d01fa00a4015c501001500a601e8029005a000c42e84ef10aa18745fd802b0fb61f4c29a88f512162cb40cf840b10ba13bc00189590446041c392403d807a00b6057804f008e003400581330492218407d86b50059013e001801d008e00a442e84ef0c3a1f443e98851128a242c4308cb10d6a003400581330006122400b844503ad011e00e802910ba14ec00184ef17f500a60148824805b0b6c030819880530034005801980320eea00ec865001a30d2009cb23001b003400985a1015e343c00e400d8006003c00980af10ba00a442a802d05f2003442880af07c61ffc01fc3fd1a350036009820110ba02bc2d08d0f0a7e013c20783e3053e1f6c3e987c10e4e269408e8191096e03cc006402d8006003c42a8029002602bc2d08d0f10ba14fc0168857008e214401f800a808f2154432829910a610b44128aeb00160b2c12481d3004604cc35b80b509120dd408080bd008e0192016c8250006003c42a802d10a202ac005402d8006003c432800b104a2154057829910a600b4028c0471a3500365f5800d0d9d00fe00985a1000600fc055827102660ff441b8aeb085a026c0638489035e0b6c140819d062500a6009800310ba0144504886500a62144164885700b600a442c405b87b202ba029c85d002602bc164804e80a3014401e882510a202bc055810a80a302bc1ec82490592215c4128859011e004c0578c9b10b900f6001800f10a900b600182cb10ba004c26f8493046e000c31e853f156602040fd87f30fee058c37786f3036100a628a805c803b000c066885c802702bc009886100162174001800510ca26343f38941003a) (q (ReplayFast.packedGroup 5 0x3400a84e50c3a1f6437a87db11ea26742d088650006209464380110016150c09b80131501002e005801790b20f540044011800e0024001882510ca003400a84e50c3a1f4c48587db11ea1f444808127038e249465f82cf136627ac08380108017001c00a84e50c3a1f4c485800b080602dc0bd400b801200140058007001a26740448015024e053c06f84e50c3a1f4c48580b7090e00044298095002e23941e58333065e14c402e40038006002c0068069001d00560028861002a003400d8003043a0014006899d10c204f400c401b800a04f44ce886100160024078820d0185006600580f1006a05b404b40178242002a004c857000b02bc003800b002e0024216800d003a006c2748501146e00143e887d9026e24044a286f5020a041c087801f000e082400b857902be16cc2d6837506ae121c5c88ad88013002c03680090036003400e83a90032018200fc19500fd00160058017000a34bc0318048803b005c0104019946e07244324017815e001c00d84e9002e00ac00c820100aa003200bc0070036003400b802b022204da00dc0310015005e005801d10c1004e072804c8023001c2e7863703b60b52006c855000702bc00680170022000c1fe8d228007003400b801f000e000c00d800d815e004c4ce8003001a347a009c99d0022000c00982990001004600880ae803f007c691401180221ffc00b8b36803f000c575808f01be01f4013401b8352139430e87d1128a0a6442880070af20d64429401780062bac016808f010e015c0e64011821602ba006c08f00520e740328619084e10dc0068abc80072194005801f015e001c001801b09ca0044011861d0fa6242c00b80ab011a00ca00bc90b0036008c012885708362ed400b8000804b0044099802304f6075200dc00700360092001c0070022016443084e50c3a0ea4137803100061f6437a87d3121600445da8189080600ba018c0131049007e00580af0046007c018800712d61f4c4858c1d0067005c01e88568063001c00f896b0fa6242c60e806114a6100c1d08092803f001c0088021003e009619688610022008c0dc8389009e291c0cd83f514ad007e008886103720e2435a801e80430164430401f824600dc00f401b802209bc06f86ed017e006c013822906a20084430401f8e62025a008c011015d007600e801e8023347c0088864803f013c04c4011815e002c011899d002209c400f8619012a24dc0234011873a004c012814f00220eec0008225012100960038415104a0fc45f24023815e2194018800b1256009401f8022805f0dd435b402596460094430800700be25aa012c1b907121ad414481a71049) (ReplayFast.packedGroup 2 0x2bc00a800d001200140018195011e000410280070c3a1f6c47a82fb0566009c00b4001802a0034003861d0fb623d4001800515ce00240ca89b31a5e023c3ec86f50b42214c15c800f104a321c00082b705f6089c36882b304f21e0c2b989d4800b00144ce4009824e0022003c4e5000d000e002800700ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484982 : (runProg 6 (evenMask 217) (s2484982,get4 s2484982 0) p2484982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h44 h58 h59 h64 h74 h82 h94 h100
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2484982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1195,Z2325,(R u121 Z2977 121)⟩,⟨⟨Z503,Z4071,Z503,Z503⟩,Z1440,Z2475,Z3257⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),(R u100 Z2681 100),Z3443⟩,⟨(R Z964 u67 67),(R u100 Z2049 100),(R Z2829 u39 39),Z3691⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3979,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1221,Z2356,Z3089⟩,⟨⟨Z546,Z4141,Z546,Z546⟩,(R u94 Z1540 94),(R u121 Z2525 121),Z3300⟩,⟨Z791,(R u100 Z1752 100),(R u37 Z2712 37),Z3509⟩,⟨Z1013,(R u121 Z2100 121),Z2859,Z3776⟩⟩,⟨⟨⟨Z334,Z4002,Z334,Z334⟩,(R u121 Z1276 121),Z2379,(R u121 Z3132 121)⟩,⟨⟨(R Z621 u5 5),Z4164,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1560,(R Z2615 u59 59),Z3319⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R u100 Z1868 100) u108 108),Z2767,Z3575⟩,⟨(R Z1099 u18 18),Z2207,Z2905,Z3828⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4030 u26 26) u90 90),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1386,Z2427,(R u94 Z3194 94)⟩,⟨(R u7 Z707 7),Z1588,Z2649,Z3359⟩,⟨Z926,(R u37 Z1914 37),Z2792,Z3632⟩,⟨(R u71 Z1163 71),(R u44 Z2236 44),(R u121 Z2933 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3955,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1200,Z2335,(R u121 Z3027 121)⟩,⟨⟨(R Z514 u3 3),Z4076,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1447,(R Z2484 u108 108),Z3261⟩,⟨Z764,(R u94 Z1635 94),(R u100 Z2685 100),Z3454⟩,⟨Z977,(R u100 Z2054 100),Z2834,Z3710⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3990,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1225,Z2362,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z573 74),Z4145,(R u74 Z573 74),(R u74 Z573 74)⟩,(R u94 (R Z1547 u90 90) 94),Z2541,Z3304⟩,⟨Z797,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u101 Z2734 101),Z3519⟩,⟨Z1028,Z2117,Z2872,Z3784⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1341,Z2388,(R u121 Z3142 121)⟩,⟨Z652,Z1565,(R Z2619 u59 59),Z3324⟩,⟨(R u82 Z891 82),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2771,Z3591⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2218 u108 108),Z2909,Z3833⟩⟩,⟨⟨⟨(R u65 Z431 65),Z4034,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1391,(R Z2434 u103 103),(R u94 Z3204 94)⟩,⟨(R u7 Z716 7),Z1592,Z2656,Z3384⟩,⟨(R Z940 u3 3),(R u101 Z1936 101),Z2796,Z3644⟩,⟨(R u71 Z1171 71),(R u44 (R Z2249 u36 36) 44),(R u121 Z2937 121),Z3877⟩⟩⟩,⟨⟨⟨⟨Z141,Z3961,Z141,Z141⟩,Z1209,Z2343,(R u121 Z3037 121)⟩,⟨⟨Z525,Z4133,Z525,Z525⟩,(R u94 Z1475 94),Z2488,Z3292⟩,⟨Z774,(R u94 Z1645 94),(R u100 Z2689 100),Z3469⟩,⟨(R (R Z996 u18 18) u28 28),(R Z2061 u103 103),Z2841,Z3752⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3994,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1229,Z2369,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z584 74),Z4154,(R u74 Z584 74),(R u74 Z584 74)⟩,(R u94 (R Z1552 u90 90) 94),(R Z2564 u18 18),Z3308⟩,⟨Z802,(R u100 Z1847 100),Z2753,Z3531⟩,⟨Z1058,Z2160,(R Z2883 u64 64),Z3792⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z4017 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1364 u28 28) u59 59),Z2409,(R u121 Z3150 121)⟩,⟨(R Z674 u10 10),Z1571,Z2641,Z3328⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2780,Z3613⟩,⟨(R u7 Z1137 7),Z2222,(R u57 Z2924 57),Z3858⟩⟩,⟨⟨⟨(R u74 Z479 74),Z4045,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1426,(R u44 Z2442 44),Z3231⟩,⟨(R u71 Z733 71),Z1598,Z2665,Z3390⟩,⟨Z947,(R u101 Z1940 101),Z2804,Z3661⟩,⟨Z1177,(R u37 Z2285 37),(R u121 Z2941 121),Z3881⟩⟩⟩,⟨⟨⟨⟨Z158,Z3974,Z158,Z158⟩,Z1215,Z2347,(R u121 Z3041 121)⟩,⟨⟨Z538,Z4137,Z538,Z538⟩,(R u94 Z1530 94),(R u57 Z2503 57),Z3296⟩,⟨Z780,Z1732,(R u100 Z2693 100),Z3501⟩,⟨(R u82 Z1000 82),(R u57 Z2074 57),(R Z2853 u103 103),Z3762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1250 57),Z2373,(R u57 Z3116 57)⟩,⟨⟨Z605,Z4158,Z605,Z605⟩,Z1556,(R u82 Z2577 82),Z3313⟩,⟨Z808,(R u100 Z1860 100),Z2762,Z3548⟩,⟨Z1080,Z2170,Z2887,Z3824⟩⟩,⟨⟨⟨(R u71 Z369 71),(R (R Z4026 u26 26) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1370,Z2415,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u94 Z681 94),Z1583,Z2645,Z3337⟩,⟨Z919,(R u37 Z1910 37),Z2786,Z3617⟩,⟨(R u7 Z1148 7),(R u44 Z2229 44),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3862⟩⟩,⟨⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z4059,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,Z1430,(R u44 Z2453 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z742 71),(R (R Z1627 u28 28) u30 30),Z2677,Z3424⟩,⟨Z954,Z2031,Z2811,Z3668⟩,⟨Z1189,(R u101 Z2310 101),(R u121 Z2945 121),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3951,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1196,Z2329,(R u121 Z2978 121)⟩,⟨⟨Z505,Z4072,Z505,Z505⟩,(R Z1441 u90 90),Z2481,Z3258⟩,⟨(R u71 Z751 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2682,Z3446⟩,⟨(R Z966 u67 67),(R u100 Z2050 100),(R Z2830 u39 39),Z3696⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3980,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1222,Z2358,Z3093⟩,⟨⟨(R u44 Z553 44),Z4142,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u94 Z1541 94),(R u121 Z2529 121),Z3301⟩,⟨Z794,Z1755,(R u37 Z2716 37),Z3510⟩,⟨Z1021,(R u121 Z2102 121),Z2860,Z3778⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4008,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1277 121),Z2380,(R u121 Z3136 121)⟩,⟨⟨(R Z625 u5 5),Z4165,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1562,(R Z2616 u59 59),Z3320⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R u100 Z1869 100) u108 108),Z2768,Z3577⟩,⟨(R (R Z1102 u18 18) u30 30),Z2213,Z2906,Z3829⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4031 u26 26) u90 90),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1388,(R Z2430 u103 103),(R u94 Z3199 94)⟩,⟨(R u7 Z710 7),Z1589,Z2651,Z3372⟩,⟨Z932,(R u101 Z1932 101),Z2793,Z3633⟩,⟨(R u71 Z1165 71),(R u44 Z2239 44),(R u121 Z2934 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3957,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,Z2339,(R u121 Z3028 121)⟩,⟨⟨(R Z515 u3 3),Z4077,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1467,Z2485,Z3262⟩,⟨Z768,(R u94 Z1636 94),Z2686,Z3455⟩,⟨(R (R Z992 u18 18) u28 28),(R u100 Z2055 100),Z2836,Z3725⟩⟩,⟨⟨⟨Z287,Z3991,Z287,Z287⟩,Z1226,Z2366,(R Z3103 u108 108)⟩,⟨⟨(R u74 Z574 74),Z4146,(R u74 Z574 74),(R u74 Z574 74)⟩,(R u94 (R Z1548 u90 90) 94),Z2542,Z3305⟩,⟨Z799,(R u100 Z1799 100),(R u101 Z2738 101),Z3527⟩,⟨Z1032,(R u44 Z2118 44),(R Z2880 u64 64),Z3786⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1355,Z2392,(R u121 Z3143 121)⟩,⟨Z656,Z1566,Z2632,Z3325⟩,⟨(R u82 Z894 82),(R u101 Z1891 101),Z2772,Z3593⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2219 u108 108),Z2910,Z3835⟩⟩,⟨⟨⟨(R u74 Z467 74),Z4041,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1392,Z2435,Z3205⟩,⟨(R u7 Z719 7),Z1594,Z2658,Z3385⟩,⟨(R Z943 u3 3),(R u101 Z1937 101),Z2798,Z3645⟩,⟨(R u71 Z1172 71),Z2276,(R u121 Z2938 121),Z3878⟩⟩⟩,⟨⟨⟨⟨Z152,(R (R Z3962 u26 26) u90 90),Z152,Z152⟩,Z1210,Z2344,(R u121 Z3038 121)⟩,⟨⟨Z526,Z4134,Z526,Z526⟩,Z1499,(R u57 Z2490 57),Z3293⟩,⟨Z775,Z1657,(R u100 Z2690 100),Z3472⟩,⟨(R u82 Z997 82),Z2064,Z2843,Z3754⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3995,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1231,Z2370,(R u57 Z3110 57)⟩,⟨⟨Z589,Z4155,Z589,Z589⟩,Z1553,(R (R Z2565 u18 18) u58 58),Z3309⟩,⟨Z803,(R u100 Z1850 100),Z2755,Z3534⟩,⟨(R Z1070 u69 69),(R u74 Z2161 74),(R Z2884 u64 64),Z3816⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z4018 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1365 u28 28) u59 59),Z2411,Z3158⟩,⟨(R (R Z675 u10 10) u30 30),Z1572,Z2642,Z3331⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 Z1906 37),Z2781,Z3614⟩,⟨(R u7 Z1139 7),(R u44 Z2224 44),(R u57 Z2925 57),Z3859⟩⟩,⟨⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z4046,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1427,(R u44 Z2446 44),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u71 Z736 71),Z1600,Z2674,Z3395⟩,⟨Z948,Z1957,Z2806,Z3663⟩,⟨Z1182,(R u37 Z2294 37),(R u121 Z2942 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3976,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z1217,Z2348,Z3052⟩,⟨⟨(R Z540 u67 67),Z4138,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u94 Z1534 94),(R u121 Z2516 121),Z3297⟩,⟨Z785,(R (R Z1734 u33 33) u36 36),Z2700,Z3503⟩,⟨(R u82 Z1007 82),(R Z2086 u33 33),(R Z2855 u103 103),Z3763⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z3999 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1251 57),Z2374,(R u57 Z3117 57)⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,Z1557,Z2588,Z3314⟩,⟨(R u1 Z823 1),(R u100 Z1863 100),Z2764,Z3550⟩,⟨Z1092,(R u44 Z2174 44),Z2888,Z3825⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R Z4027 u26 26) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1372,Z2418,(R (R Z3183 u30 30) u58 58)⟩,⟨(R u94 (R u74 Z684 74) 94),Z1584,Z2646,Z3339⟩,⟨Z921,(R u37 Z1911 37),Z2788,Z3618⟩,⟨(R u7 Z1149 7),(R u44 Z2230 44),(R u121 Z2930 121),Z3864⟩⟩,⟨⟨⟨Z493,Z4060,Z493,Z493⟩,Z1437,(R Z2459 u64 64),Z3245⟩,⟨(R u71 Z745 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2678,Z3425⟩,⟨Z956,(R (R Z2032 u36 36) u39 39),Z2813,Z3670⟩,⟨Z1191,(R u101 Z2313 101),(R u121 Z2973 121),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3952,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1197,Z2332,(R u121 Z2980 121)⟩,⟨⟨Z509,Z4073,Z509,Z509⟩,(R Z1442 u90 90),(R Z2482 u108 108),Z3259⟩,⟨Z758,(R u94 Z1633 94),(R u100 Z2683 100),Z3449⟩,⟨(R Z969 u67 67),Z2051,(R Z2832 u39 39),Z3699⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z3981 u26 26) u90 90),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1223,Z2359,(R Z3099 u108 108)⟩,⟨⟨(R u44 Z555 44),Z4143,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u94 Z1542 94),(R u121 Z2532 121),Z3302⟩,⟨Z795,(R (R Z1763 u66 66) u97 97),(R u101 Z2729 101),Z3512⟩,⟨Z1023,(R u121 Z2106 121),Z2863,Z3780⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4009,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1279 121),Z2382,(R u121 Z3137 121)⟩,⟨(R Z646 u69 69),Z1563,Z2617,Z3321⟩,⟨(R u65 Z849 65),(R (R u100 Z1870 100) u108 108),Z2769,Z3579⟩,⟨(R u94 Z1104 94),Z2214,Z2907,Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4032 u26 26) u90 90),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1389,(R Z2432 u103 103),(R u94 Z3200 94)⟩,⟨(R u7 Z713 7),Z1590,Z2652,Z3375⟩,⟨Z935,(R u101 Z1933 101),Z2794,Z3635⟩,⟨(R u71 Z1167 71),(R u44 Z2242 44),(R u121 Z2935 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,Z2341,(R u121 Z3029 121)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,(R Z1469 u30 30),(R Z2486 u108 108),Z3263⟩,⟨Z770,(R u94 Z1643 94),(R u100 Z2687 100),Z3456⟩,⟨(R (R Z994 u18 18) u28 28),(R u100 Z2056 100),Z2837,Z3727⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3992,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1227,Z2367,(R Z3104 u108 108)⟩,⟨⟨(R u74 Z575 74),Z4152,(R u74 Z575 74),(R u74 Z575 74)⟩,(R u94 (R Z1549 u90 90) 94),(R Z2562 u58 58),Z3306⟩,⟨Z800,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2742 101),Z3528⟩,⟨(R Z1046 u5 5),(R u44 Z2128 44),(R Z2881 u64 64),Z3787⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4013,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1358,(R Z2404 u39 39),(R u121 Z3144 121)⟩,⟨Z661,Z1568,Z2637,Z3326⟩,⟨(R u82 Z897 82),(R u101 Z1892 101),Z2773,Z3596⟩,⟨(R u7 Z1132 7),(R Z2220 u108 108),Z2911,Z3841⟩⟩,⟨⟨⟨(R u74 Z470 74),Z4042,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1393,(R u44 Z2436 44),Z3211⟩,⟨(R u7 Z722 7),Z1595,Z2660,Z3386⟩,⟨Z944,(R u101 Z1938 101),Z2799,Z3647⟩,⟨(R u71 Z1174 71),(R u37 Z2278 37),(R u121 Z2939 121),Z3879⟩⟩⟩,⟨⟨⟨⟨Z153,Z3963,Z153,Z153⟩,Z1212,Z2345,(R u121 Z3039 121)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R u94 Z1528 94),(R u57 Z2493 57),Z3294⟩,⟨Z777,Z1712,Z2691,Z3473⟩,⟨(R u82 Z998 82),(R u57 Z2067 57),Z2847,Z3756⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3996,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1232,Z2371,(R u57 Z3111 57)⟩,⟨⟨(R Z597 u108 108),Z4156,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1554,(R (R Z2566 u18 18) u58 58),Z3310⟩,⟨Z804,(R u100 Z1854 100),Z2758,Z3545⟩,⟨(R Z1072 u69 69),(R u74 Z2163 74),(R Z2885 u64 64),Z3820⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z4019 u26 26) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1366 u28 28) u59 59),Z2412,(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R Z677 u10 10) u30 30),Z1579,Z2643,Z3333⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u37 Z1907 37),Z2783,Z3615⟩,⟨(R u7 Z1141 7),(R u44 Z2226 44),(R u57 Z2926 57),Z3860⟩⟩,⟨⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z4048,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,Z1428,(R u44 Z2448 44),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u71 Z739 71),Z1603,Z2675,Z3397⟩,⟨Z950,Z2011,Z2807,Z3665⟩,⟨Z1184,(R u101 Z2304 101),(R u121 Z2943 121),Z3883⟩⟩⟩,⟨⟨⟨⟨Z184,Z3977,Z184,Z184⟩,Z1219,Z2349,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z541 u67 67),Z4139,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u94 Z1535 94),(R u121 Z2519 121),Z3298⟩,⟨Z788,(R u100 Z1749 100),(R u37 Z2703 37),Z3505⟩,⟨(R u82 Z1009 82),(R u121 Z2093 121),(R Z2856 u103 103),Z3764⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4000,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1254 57),Z2375,(R u57 Z3118 57)⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,Z1558,Z2594,Z3317⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R u100 Z1865 100) u108 108),Z2765,Z3572⟩,⟨(R (R Z1097 u18 18) u30 30),(R u44 Z2179 44),Z2889,Z3826⟩⟩,⟨⟨⟨Z386,(R (R Z4028 u26 26) u90 90),Z386,Z386⟩,Z1373,Z2420,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u94 (R u74 Z690 74) 94),Z1585,Z2647,Z3341⟩,⟨Z922,(R u37 Z1912 37),Z2790,Z3619⟩,⟨(R u71 Z1158 71),(R u44 Z2233 44),(R u121 Z2931 121),Z3866⟩⟩,⟨⟨⟨Z496,Z4061,Z496,Z496⟩,Z1438,Z2463,Z3246⟩,⟨(R u71 Z746 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u100 Z2679 100),Z3427⟩,⟨Z958,(R (R Z2033 u36 36) u39 39),Z2815,Z3689⟩,⟨Z1193,(R u101 Z2316 101),(R u121 Z2974 121),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1199,Z2333,(R u121 Z3026 121)⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,(R Z1444 u90 90),(R Z2483 u108 108),Z3260⟩,⟨Z761,(R u94 Z1634 94),Z2684,Z3452⟩,⟨Z970,Z2053,Z2833,Z3708⟩⟩,⟨⟨⟨Z258,Z3982,Z258,Z258⟩,Z1224,Z2361,(R Z3101 u108 108)⟩,⟨⟨(R u44 Z564 44),Z4144,(R u44 Z564 44),(R u44 Z564 44)⟩,(R u94 Z1546 94),(R Z2537 u97 97),Z3303⟩,⟨Z796,Z1765,(R u101 Z2732 101),Z3515⟩,⟨Z1025,(R u121 Z2109 121),Z2866,Z3783⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1280 121),Z2385,(R u121 Z3138 121)⟩,⟨(R Z647 u69 69),Z1564,(R Z2618 u59 59),Z3322⟩,⟨(R u65 Z853 65),(R u37 Z1885 37),Z2770,Z3589⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2217 u108 108),Z2908,Z3832⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4033 u26 26) u90 90),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1390,(R Z2433 u103 103),(R u94 Z3202 94)⟩,⟨(R u7 Z714 7),Z1591,Z2654,Z3382⟩,⟨(R Z938 u3 3),(R u101 Z1934 101),Z2795,Z3639⟩,⟨(R u71 Z1169 71),(R u44 (R Z2245 u36 36) 44),(R u121 Z2936 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3959,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1205,Z2342,(R u121 Z3036 121)⟩,⟨⟨Z523,Z4132,Z523,Z523⟩,(R Z1470 u30 30),(R Z2487 u108 108),Z3291⟩,⟨Z772,(R u94 Z1644 94),Z2688,Z3458⟩,⟨(R Z995 u28 28),Z2057,Z2839,Z3746⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3993,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1228,Z2368,Z3105⟩,⟨⟨(R u74 Z583 74),Z4153,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u94 (R Z1551 u90 90) 94),(R (R Z2563 u18 18) u58 58),Z3307⟩,⟨Z801,(R u100 Z1845 100),Z2748,Z3530⟩,⟨(R Z1049 u5 5),(R (R Z2142 u10 10) u58 58),Z2882,Z3789⟩⟩,⟨⟨⟨Z360,Z4014,Z360,Z360⟩,(R (R Z1363 u28 28) u59 59),(R Z2408 u39 39),(R u121 Z3149 121)⟩,⟨(R (R Z673 u10 10) u30 30),Z1569,Z2639,Z3327⟩,⟨(R u82 Z903 82),(R u101 Z1901 101),Z2776,Z3610⟩,⟨(R u7 Z1135 7),(R Z2221 u108 108),(R u57 Z2923 57),Z3854⟩⟩,⟨⟨⟨(R u74 Z473 74),Z4044,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1425,(R u44 Z2440 44),Z3225⟩,⟨(R u7 Z723 7),Z1597,Z2662,Z3388⟩,⟨Z945,(R u101 Z1939 101),Z2802,Z3651⟩,⟨(R u71 Z1175 71),(R u37 Z2284 37),(R u121 Z2940 121),Z3880⟩⟩⟩,⟨⟨⟨⟨Z155,Z3972,Z155,Z155⟩,Z1213,Z2346,(R u121 Z3040 121)⟩,⟨⟨Z535,Z4136,Z535,Z535⟩,(R u94 Z1529 94),(R u57 Z2497 57),Z3295⟩,⟨Z778,Z1729,(R u100 Z2692 100),Z3500⟩,⟨(R u82 Z999 82),(R u57 Z2070 57),Z2850,Z3757⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3997,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u57 Z1248 57),Z2372,(R u57 Z3112 57)⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,Z1555,(R (R Z2567 u18 18) u58 58),Z3311⟩,⟨Z805,(R u100 Z1856 100),Z2760,Z3547⟩,⟨Z1076,(R Z2164 u108 108),Z2886,Z3823⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z4025 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1368,Z2414,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R (R Z678 u10 10) u30 30),Z1580,Z2644,Z3335⟩,⟨Z917,(R u37 Z1908 37),Z2784,Z3616⟩,⟨(R u7 Z1146 7),(R u44 Z2227 44),(R u57 Z2927 57),Z3861⟩⟩,⟨⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z4057,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1429,Z2450,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u71 Z740 71),Z1606,(R u100 Z2676 100),Z3422⟩,⟨Z952,Z2025,Z2808,Z3666⟩,⟨Z1187,(R u101 Z2307 101),(R u121 Z2944 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z3978,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1220,Z2351,Z3085⟩,⟨⟨(R Z545 u67 67),Z4140,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u94 Z1536 94),(R u121 Z2523 121),Z3299⟩,⟨Z790,(R u100 Z1750 100),(R u37 Z2710 37),Z3506⟩,⟨(R u82 Z1010 82),(R u121 Z2096 121),(R Z2858 u103 103),Z3775⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4001,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u121 Z1274 121),Z2377,(R u57 Z3124 57)⟩,⟨⟨(R Z620 u5 5),Z4162,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1559,Z2598,Z3318⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R u100 Z1866 100) u108 108),Z2766,Z3574⟩,⟨(R (R Z1098 u18 18) u30 30),Z2188,Z2901,Z3827⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z4029 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1375,Z2421,(R u94 Z3193 94)⟩,⟨(R u94 (R u74 Z697 74) 94),Z1586,Z2648,Z3353⟩,⟨Z924,(R u37 Z1913 37),Z2791,Z3620⟩,⟨(R u71 Z1161 71),(R u44 Z2235 44),(R u121 Z2932 121),Z3868⟩⟩,⟨⟨⟨Z499,Z4070,Z499,Z499⟩,Z1439,Z2465,Z3247⟩,⟨(R u71 Z748 71),(R (R Z1630 u30 30) u64 64),Z2680,Z3428⟩,⟨Z961,(R (R Z2034 u36 36) u39 39),Z2824,Z3690⟩,⟨Z1194,(R u101 Z2317 101),(R u121 Z2975 121),(R (R Z3942 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484982 ok2484982)
