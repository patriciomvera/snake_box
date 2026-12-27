import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3326223) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 131956428636256) (lf 15235080355) (lf 15235080355)) (lf 125907840344261) (lf 15504023779)) (node (node (lf 9961593105864873607174) (lf 14362001415) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 468400752277356552) (lf 15906611405) (lf 132506789388457)) (node (node (lf 117108525703317) (lf 12081004596) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 52232641372183) (lf 132507192107217)) (node (node (lf 120407194820755) (lf 1695808) (lf 120407194820755) (lf 120407194820755)) (lf 549473243359428634) (lf 53332555817045) (lf 8389615675))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (lf 99517145063587) (lf 127008023060679) (lf 134706081079493)) (node (node (lf 5436219409) (lf 10201096216) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 101553901350691461298487312) (lf 16040943843)) (node (node (lf 47832446984211) (lf 17047060606) (lf 47832446984211) (lf 47832446984211)) (lf 12282388627) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 8117288054694580748428) (lf 14362894422) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102266662387868) (lf 123709890928797) (lf 16980599005))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 8412526040113556504708) (lf 128106595131529) (lf 131407143526599)) (node (node (lf 12013707411) (lf 102265050841116) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 6107619411) (lf 139104396091621)) (node (node (lf 7896026205551422750854) (lf 139650057355316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 5973385241) (lf 2056419)) (node (node (lf 12819095703) (lf 131954818023496) (lf 12819095703) (lf 12819095703)) (lf 140200551866551) (lf 123710025195735) (lf 1148553160883421374))) (node (node (node (lf 92919001391241) (lf 1409031) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 1925315) (lf 57731273269289)) (node (node (lf 29138736029701) (lf 98967321215016) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 414379549934518292) (lf 132507192090855)) (node (node (lf 119307280490633) (lf 13087752250) (lf 119307280490633) (lf 119307280490633)) (lf 9076653869361651925158) (lf 977398781112287384) (lf 974951)) (node (node (lf 123705863954585) (lf 17047347326) (lf 123705863954585) (lf 123705863954585)) (lf 811075) (lf 123710025179297) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 125907571875973) (lf 15504007331)) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 101716705222821) (lf 647239) (lf 1049465172316979368)) (node (node (lf 99516339626117) (lf 1409091) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 4353854988144777674774) (lf 132507057856721)) (node (node (lf 981886983952629915) (lf 15301640256) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845856923) (lf 53332555767837) (lf 16980599019))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (lf 125906229436579) (lf 1646665) (lf 8707908163813707907236)) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (lf 837765199746654370) (lf 132505178579089) (lf 9224444023324234498218)) (node (node (lf 84023517546408279781031942) (lf 12080144436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482805) (lf 48934106603545) (lf 811059)) (node (node (lf 6375612447) (lf 16107724912) (lf 6375612447) (lf 6375612447)) (lf 138550546104476) (lf 139103053717709) (lf 1139548161054703836))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 8560262138234951729288) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 14295916691) (lf 139104396091565)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581576742) (lf 5973286937) (lf 1859763)) (node (node (lf 1318945) (lf 14228774996) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 123710025162911) (lf 1040481))) (node (node (node (lf 6198790635083801870468) (lf 12214255623) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875364007) (lf 5436448837) (lf 57731139051561)) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446953) (lf 117112149942421) (lf 132507192058031)) (node (node (lf 7969822190145161576596) (lf 116560715481146) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653868811560468630) (lf 6376104027) (lf 7986798679)) (node (node (lf 123705863905425) (lf 126458065109076) (lf 123705863905425) (lf 123705863905425)) (lf 1859779) (lf 1013431976714764496) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 29139809902597) (lf 138553901154406) (lf 29139809902597) (lf 29139809902597)) (lf 8412670172896167502018) (lf 59930162520101)) (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 8560118005452542083208) (lf 1695943) (lf 8255283307)) (node (node (lf 6641530511650192507012) (lf 1695916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 122609976631495) (lf 1085498367919587504)) (node (node (lf 51129505521685) (lf 17046683712) (lf 51129505521685) (lf 51129505521685)) (lf 16980074677) (lf 105181121531399715726917660) (lf 17114816731))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 3837319128084159971336) (lf 1892455)) (node (node (lf 14027071633) (lf 126454038577176) (lf 14027071633) (lf 14027071633)) (lf 11879686315) (lf 132506252353681) (lf 13429734148749317144652)) (node (node (lf 100615985504407) (lf 13893009460) (lf 100615985504407) (lf 100615985504407)) (lf 29140413874196) (lf 5973401673) (lf 2056437)) (node (node (lf 6375858207) (lf 17047249022) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 8265136760400524181660) (lf 140204578693311))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 12175328519692063703106) (lf 1908841)) (node (node (lf 29138736029715) (lf 117658213859356) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 8043744303020015894674) (lf 130307497500845)) (node (node (lf 396334361072549896) (lf 117659958689846) (lf 396334361072549896) (lf 396334361072549896)) (lf 105015777091751) (lf 123709622509769) (lf 16980549845)) (node (node (lf 35736342732825) (lf 15034081376) (lf 35736342732825) (lf 35736342732825)) (lf 1144019321196232862) (lf 8265145767599913156766) (lf 1024097))) (node (node (node (lf 95117487743109) (lf 1105984) (lf 95117487743109) (lf 95117487743109)) (lf 8486322024707295297670) (lf 7315628109) (lf 7047028777)) (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 134705007206597) (lf 140203773452463)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 14832853147) (lf 17114783959)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 1013431976446263456) (lf 3326211)))) (node (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 10773132748219717271556) (lf 139654889193596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1630279) (lf 468429893160960036)) (node (node (lf 2214731785) (lf 98966247473176) (lf 2214731785) (lf 2214731785)) (lf 1342130966160039970) (lf 53331750395977) (lf 7181459499)) (node (node (lf 47830433718291) (lf 15302230116) (lf 47830433718291) (lf 47830433718291)) (lf 12148170915) (lf 8191327264458147414166) (lf 1085497268139327664)) (node (node (lf 10537361557) (lf 1597519) (lf 10537361557) (lf 10537361557)) (lf 12148121757) (lf 139103053766869) (lf 2072701))) (node (node (node (lf 319495) (lf 3244369) (lf 319495) (lf 319495)) (lf 125906229502117) (lf 119311039013063) (lf 4353927054535982366758)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 8707655931444491223180) (lf 1728595) (lf 132507057873069)) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (lf 12416622741) (lf 6510288981) (lf 2056439)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 1826911) (lf 1148555360443678942))) (node (node (node (lf 84122371432581) (lf 10201653272) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196643) (lf 1925325) (lf 7584161895)) (node (node (lf 46732801122323) (lf 131951865233436) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 51132995510293) (lf 62129856929895)) (node (node (lf 119307280507029) (lf 131953610063926) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 123709622493337) (lf 16443416757)) (node (node (lf 53330676293657) (lf 16107823216) (lf 53330676293657) (lf 53330676293657)) (lf 35738289045536) (lf 123710025212121) (lf 925793))) (node (node (node (lf 918828892453732493) (lf 647175) (lf 918828892453732493) (lf 918828892453732493)) (lf 26940786647049) (lf 14027432077) (lf 132506789404873)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 9002984002601856041108) (lf 1974385)) (node (node (lf 87421711769747) (lf 548928) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 14698569883) (lf 16577650871)) (node (node (lf 12013838499) (lf 138552827412566) (lf 12013838499) (lf 12013838499)) (lf 97926090784102505085681668) (lf 7181475939) (lf 3211535))))) (node (node (node (node (node (lf 1106053) (lf 3178773) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 138553498501216) (lf 12013887651) (lf 12013887651)) (lf 112713432342661) (lf 15772459235)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (lf 101716705222823) (lf 14832738445) (lf 128108474212521)) (node (node (lf 99516071190661) (lf 12215222326) (lf 99516071190661) (lf 99516071190661)) (lf 3691421747) (lf 4353854988144777773126) (lf 132507192107185)) (node (node (lf 120409073868947) (lf 14227767360) (lf 120409073868947) (lf 120409073868947)) (lf 549471593488007194) (lf 68725718605909) (lf 8255266875))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 7896134315035445444742) (lf 134705543946405)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 123709085556937) (lf 16846282987)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 12550824099) (lf 1777753) (lf 1007699)) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (lf 138550948823212) (lf 139103322218701) (lf 16980549869))) (node (node (node (lf 1630343) (lf 3342687) (lf 1630343) (lf 1630343)) (lf 1368103) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 14161191059) (lf 10469507100) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 5839151123) (lf 132507057823949)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 6510288969) (lf 2056403)) (node (node (lf 14966579351) (lf 138551887888456) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 140202833862875) (lf 9408965512754617893054))) (node (node (node (lf 110511187435657) (lf 1409159) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 1925339) (lf 7584161893)) (node (node (lf 46730922074117) (lf 100066832859176) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 121510599237843) (lf 140203907735787)) (node (node (lf 101715631349897) (lf 109963645616186) (lf 101715631349897) (lf 101715631349897)) (lf 9076653869361651925142) (lf 1008925627905540248) (lf 974935)) (node (node (lf 88521223381137) (lf 117661971955796) (lf 88521223381137) (lf 88521223381137)) (lf 1614019) (lf 123709890961617) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 138553766936676) (lf 29139809902627) (lf 29139809902627)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 1433735) (lf 16912449543) (lf 1433735) (lf 1433735)) (lf 6789194545579406164104) (lf 778319) (lf 1080992019110232232)) (node (node (lf 117108525670533) (lf 1597612) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 122610110882003) (lf 132507057660081)) (node (node (lf 981886983952621714) (lf 15435874368) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 68725718556749) (lf 16980599003))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 3837319128084159971396) (lf 9003056068993060733092)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 1053937981860438178) (lf 132506252353737) (lf 1941613)) (node (node (lf 87421443301523) (lf 13087703092) (lf 87421443301523) (lf 87421443301523)) (lf 3557179428) (lf 53332287348809) (lf 679987)) (node (node (lf 2080595991) (lf 16912449603) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 121510330736797) (lf 2089087))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 8560262142083443769480) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 10469629980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 14698602707) (lf 132507057627309)) (node (node (lf 48929945346057) (lf 12214460470) (lf 48929945346057) (lf 48929945346057)) (lf 531458844581576726) (lf 123709622509781) (lf 1728691)) (node (node (lf 18144022470681) (lf 14362001487) (lf 18144022470681) (lf 18144022470681)) (lf 860289795624386718) (lf 140202833862815) (lf 1040449))) (node (node (node (lf 7379382255801213173892) (lf 12214919222) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 6715398561535624495238) (lf 7315529805) (lf 7584161865)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 62125695639569) (lf 134704738771141) (lf 140203907735727)) (node (node (lf 7969822186296669536392) (lf 117660227125306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 14967087323) (lf 7986798647)) (node (node (lf 725166411895472272) (lf 131955623329876) (lf 725166411895472272) (lf 725166411895472272)) (lf 1613893) (lf 8302034753247350751392) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 139653412798566) (lf 55528894308389) (lf 55528894308389)) (lf 7822338331541218279556) (lf 59930162274341)) (node (node (lf 927837191354318982) (lf 85772107743256) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123400) (lf 1827023) (lf 7315742763)) (node (node (lf 7822230220957683957892) (lf 14228488276) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 135804653068487) (lf 8892402629997261095088)) (node (node (lf 414348759850500116) (lf 13422362691) (lf 414348759850500116) (lf 414348759850500116)) (lf 12550774941) (lf 123709890978005) (lf 17114816699))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 3837319128084159954952) (lf 4353927054535982596166)) (node (node (lf 14027202705) (lf 131951596797976) (lf 14027202705) (lf 14027202705)) (lf 11611234469) (lf 8265082710607389065360) (lf 13429788193594314408012)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (lf 3557064724) (lf 48934106505241) (lf 2007267)) (node (node (lf 10805829787) (lf 13422420040) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 9298167940976811344028) (lf 140204310388959))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 1695949) (lf 7047274597)) (node (node (lf 46730922074131) (lf 123155772080156) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 1744981) (lf 139104127393965)) (node (node (lf 396334361072533512) (lf 123157516910646) (lf 396334361072533512) (lf 396334361072533512)) (lf 105015777091735) (lf 123709622509721) (lf 16980549813)) (node (node (lf 53328528777241) (lf 15301640271) (lf 53328528777241) (lf 53328528777241)) (lf 35738356162593) (lf 9371954918371161129118) (lf 1024065))) (node (node (node (lf 112710479126669) (lf 1597575) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 14027432133) (lf 132506789404901)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 9003002018649834406084) (lf 8855513644349823500462)) (node (node (lf 32437673631771) (lf 131953878499386) (lf 32437673631771) (lf 32437673631771)) (lf 101717040857256) (lf 14967070931) (lf 17114783927)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 55530236715013) (lf 1013430876934635680) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (lf 10773348921001831055364) (lf 56630687899719) (lf 486445941139210276)) (node (node (lf 3288473609) (lf 100065759117336) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 62127843418185) (lf 16040960235)) (node (node (lf 30238650343447) (lf 15436447846) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 9076798002144061571222) (lf 974947)) (node (node (lf 14832345243) (lf 14227767363) (lf 14832345243) (lf 14832345243)) (lf 16980025517) (lf 121510733455517) (lf 8389615725))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 125905692565637) (lf 128107668906183) (lf 128108608643239)) (node (node (lf 1812127763) (lf 11544002588) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 5839167571) (lf 139104127639781)) (node (node (lf 118209782210711) (lf 126455917625396) (lf 118209782210711) (lf 118209782210711)) (lf 16443187381) (lf 53332287332377) (lf 2023651)) (node (node (lf 10671579287) (lf 123158724870216) (lf 10671579287) (lf 10671579287)) (lf 96114251522628260181950494) (lf 53332690034775) (lf 1148555360443678910))) (node (node (node (lf 92918464454789) (lf 10469212167) (lf 92918464454789) (lf 92918464454789)) (lf 100616656707747) (lf 1794255) (lf 62129454243881)) (node (node (lf 15944596496389) (lf 138548935098396) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 414379549934633028) (lf 69826572574823)) (node (node (lf 119307280507017) (lf 138550679928886) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 119311307448473) (lf 1135041811574325428)) (node (node (lf 87046201075363972919820304) (lf 16912449615) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 565315) (lf 123710025212113) (lf 925761))) (node (node (node (lf 918828892453707908) (lf 1105999) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277372964) (lf 14832738501) (lf 132506789404841)) (node (node (lf 117110136283283) (lf 131952670539816) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833297) (lf 9003002017000365523092) (lf 62129856946257)) (node (node (lf 120407060603027) (lf 1597504) (lf 120407060603027) (lf 120407060603027)) (lf 279255615845777434) (lf 16846119067) (lf 2056315)) (node (node (lf 15235063971) (lf 139652339056726) (lf 15235063971) (lf 15235063971)) (lf 97926681079912863791333380) (lf 6778806307) (lf 3244303))))) (node (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 139653010145376) (lf 15235113123) (lf 15235113123)) (lf 125908377215173) (lf 15369789603)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 101716168335497) (lf 8707854109071898083468) (lf 132506789159081)) (node (node (lf 117108257235077) (lf 12483657786) (lf 117108257235077) (lf 117108257235077)) (lf 3959857203) (lf 4353854988144777773078) (lf 132507192074449)) (node (node (lf 837756402579759250) (lf 14362001472) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325099) (lf 51133398294557) (lf 8255135803))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (lf 99517413499043) (lf 8486430125394151096454) (lf 9003074085041039229124)) (node (node (lf 11879456909) (lf 109961363914776) (lf 11879456909) (lf 11879456909)) (lf 102816082649251) (lf 132505178579145) (lf 16040943787)) (node (node (lf 84022336846697872777953286) (lf 102266661453876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824083) (lf 48934106603593) (lf 1007667)) (node (node (lf 2214846487) (lf 15033983072) (lf 2214846487) (lf 2214846487)) (lf 138550948823196) (lf 123709890863261) (lf 16980549853))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 7969930299079227113608) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 10469531676) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 14430150867) (lf 132507057823917)) (node (node (lf 18143619768341) (lf 12214337590) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 53332287234073) (lf 2056371)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 123710025195679) (lf 1040509))) (node (node (node (lf 110512261177481) (lf 12080021511) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360931) (lf 1053962173398220994) (lf 7047258185)) (node (node (lf 46732801155093) (lf 102265856147496) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 119311307530389) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 12482895930) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076626847213796245654) (lf 1008925627771322520) (lf 974903)) (node (node (lf 123705863938201) (lf 123159530176596) (lf 123705863938201) (lf 123705863938201)) (lf 1630403) (lf 123709890961569) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 139653278580836) (lf 55528088969251) (lf 55528088969251)) (lf 117111747289221) (lf 8634112179769926238370)) (node (node (lf 1433759) (lf 16912539772) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 909391) (lf 1925227)) (node (node (lf 117110136348821) (lf 13423181896) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 119311441748167) (lf 132506789224625)) (node (node (lf 1286173) (lf 16107044928) (lf 1286173) (lf 1286173)) (lf 12550840493) (lf 51132995575837) (lf 16980598971))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 3246987285079943315464) (lf 9003074083391570215076)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 1053944579064430763) (lf 123709085524113) (lf 68726792478821)) (node (node (lf 100615582834835) (lf 109963242962996) (lf 100615582834835) (lf 100615582834835)) (lf 3557179412) (lf 6510288983) (lf 549504032302579762)) (node (node (lf 4228112407) (lf 16913031292) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 139103053717661) (lf 69826438225983))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 8560262142083443753096) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 13892812828) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 14430134419) (lf 139104127590605)) (node (node (lf 396334361072549908) (lf 13893025846) (lf 396334361072549908) (lf 396334361072549908)) (lf 531454995955236886) (lf 119311441764553) (lf 9224480056518695862450)) (node (node (lf 35736342749209) (lf 14362992726) (lf 35736342749209) (lf 35736342749209)) (lf 1144019321196298414) (lf 140202699612375) (lf 8523751489))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486285992611741450374) (lf 6241755205) (lf 7584161833)) (node (node (lf 46732801122309) (lf 11274936360) (lf 46732801122309) (lf 46732801122309)) (lf 11216124826914795094032) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 7969822190145161576584) (lf 123157785346106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 14832853203) (lf 7986667575)) (node (node (lf 1008894837821505688) (lf 138552693194836) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 55530505183301) (lf 1013431976714764448) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3309867) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528088969221) (lf 138554572243056) (lf 55528088969221) (lf 55528088969221)) (lf 8412634141899923931268) (lf 486445941139456068)) (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 1958095) (lf 7449960547)) (node (node (lf 1237015) (lf 14362706006) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 122609976533143) (lf 1085498367919390896)) (node (node (lf 414348759850450956) (lf 13423370312) (lf 414348759850450956) (lf 414348759850450956)) (lf 16980074669) (lf 139103322218715) (lf 16846250171))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (lf 125905424130181) (lf 114912455614661) (lf 4353927054535982596134)) (node (node (lf 7674638256168252833928) (lf 138548666662936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686309) (lf 8855378520966094717072) (lf 132507057873125)) (node (node (lf 118209782161559) (lf 117659824472116) (lf 118209782161559) (lf 118209782161559)) (lf 12148170901) (lf 5973401625) (lf 2007251)) (node (node (lf 10805829783) (lf 13893173320) (lf 10805829783) (lf 10805829783)) (lf 34638576148527) (lf 9298154428528259072156) (lf 140204310388927))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811084653856798556166) (lf 1679555) (lf 57731273498697)) (node (node (lf 29139004465171) (lf 125354795368476) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 51132995624981) (lf 8855504637150434525356)) (node (node (lf 88520954929301) (lf 125356540198966) (lf 88520954929301) (lf 88520954929301)) (lf 105015642841255) (lf 119311441666201) (lf 16443547861)) (node (node (lf 35736342700049) (lf 15302516836) (lf 35736342700049) (lf 35736342700049)) (lf 4362592305) (lf 9371950412022486253726) (lf 8389533761))) (node (node (node (lf 112711552868493) (lf 13422362631) (lf 112711552868493) (lf 112711552868493)) (lf 22542605918217) (lf 14832771277) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 8117540287063797563540) (lf 9372026984762097385646)) (node (node (lf 50031738724379) (lf 138550948364346) (lf 50031738724379) (lf 50031738724379)) (lf 101717040857240) (lf 16846151899) (lf 16577781975)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (lf 55531042086981) (lf 1859683) (lf 3211529)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 10773348927598900822020) (lf 98530627489893313900199942) (lf 130307497681093)) (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (lf 129204361732267) (lf 62128917192777) (lf 15906726115)) (node (node (lf 47830836387863) (lf 16107536496) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 9076770979996205891734) (lf 974931)) (node (node (lf 10805813397) (lf 14228676692) (lf 10805813397) (lf 10805813397)) (lf 16980025501) (lf 123709890928845) (lf 68727664902236))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 125906229436549) (lf 128106595147913) (lf 131407277777095)) (node (node (lf 10134659219) (lf 98966515908636) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 6107603027) (lf 130307900350637)) (node (node (lf 6715326495144419672198) (lf 131953475846196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148056213) (lf 5973385289) (lf 2023635)) (node (node (lf 12819095707) (lf 125357748158536) (lf 12819095707) (lf 12819095707)) (lf 105015911309487) (lf 53332690001951) (lf 1148555360443547838))) (node (node (node (lf 92919001325701) (lf 10470088732) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 1925327) (lf 7047274569)) (node (node (lf 29139004497941) (lf 139648446742556) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 414379549934632980) (lf 62129856897071)) (node (node (lf 88520954912905) (lf 139650191573046) (lf 88520954912905) (lf 88520954912905)) (lf 135802505322663) (lf 123709622395033) (lf 2023543)) (node (node (lf 88521357631641) (lf 16913129596) (lf 88521357631641) (lf 88521357631641)) (lf 581699) (lf 123710025212065) (lf 794689))) (node (node (node (lf 253969) (lf 1695879) (lf 253969) (lf 253969)) (lf 468396903785332744) (lf 15906480325) (lf 128108608430249)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 9003002018649834291348) (lf 4169459615997977296944)) (node (node (lf 120409073885339) (lf 13422362688) (lf 120409073885339) (lf 120409073885339)) (lf 549473243359494186) (lf 9224371956933029675162) (lf 8389615723)) (node (node (lf 11476983971) (lf 125359358771296) (lf 11476983971) (lf 11476983971)) (lf 97926681115943859833552900) (lf 7181492323) (lf 3260687))))) (node (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 117111478853765) (lf 15772475619)) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (lf 128105521160359) (lf 663631) (lf 1080992019110461640)) (node (node (lf 117110136316053) (lf 1409088) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 4353827965996922093590) (lf 132507192074417)) (node (node (lf 981871590655615122) (lf 15033172032) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 53332555767885) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 8486466157489704943750) (lf 9003074085041039229092)) (node (node (lf 14026940557) (lf 10201194520) (lf 14026940557) (lf 14026940557)) (lf 129204361715875) (lf 132506252353741) (lf 15772442795)) (node (node (lf 84023517438318590189256710) (lf 12080119860) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6863008549520194945170) (lf 5973401685) (lf 811091)) (node (node (lf 4228128799) (lf 15302418532) (lf 4228128799) (lf 4228128799)) (lf 138550948757660) (lf 139103322218653) (lf 16980484317))) (node (node (node (lf 22541666164741) (lf 3309933) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 8560226109437932765320) (lf 9076870068535266394278)) (node (node (lf 12013756563) (lf 13087506460) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 14698586323) (lf 139104396091597)) (node (node (lf 13745439023113) (lf 13087719478) (lf 13745439023113) (lf 13745439023113)) (lf 279253416822489110) (lf 6510288921) (lf 1859795)) (node (node (lf 8191210140627843104918) (lf 14227767375) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551833775) (lf 140202833862871) (lf 1040497))) (node (node (node (lf 110512261243017) (lf 12080701492) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 1679437) (lf 7047258153)) (node (node (lf 29139004465157) (lf 11274813480) (lf 29139004465157) (lf 29139004465157)) (lf 35737416572945) (lf 121510330785989) (lf 140203907735783)) (node (node (lf 7969714099905612644488) (lf 13893058618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651826838) (lf 1794139) (lf 8523800631)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 1728707) (lf 123709622460577) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 131956831289446) (lf 55528894275619) (lf 55528894275619)) (lf 125908377182341) (lf 1876069)) (node (node (lf 1695903) (lf 17046683655) (lf 1695903) (lf 1695903)) (lf 8560081976655523119240) (lf 1712335) (lf 7449976939)) (node (node (lf 117110136283269) (lf 1409103) (lf 117110136283269) (lf 117110136283269)) (lf 3691405331) (lf 122610110881991) (lf 1085498367919587536)) (node (node (lf 18143888236565) (lf 16912449600) (lf 18143888236565) (lf 18143888236565)) (lf 12550840477) (lf 68725718556701) (lf 17114816747))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 3837319124235667931144) (lf 9003074085041038983332)) (node (node (lf 11879587985) (lf 125354526933016) (lf 11879587985) (lf 11879587985)) (lf 1053944579064422562) (lf 132505178546321) (lf 68726792429645)) (node (node (lf 118207768879251) (lf 12080242740) (lf 118207768879251) (lf 118207768879251)) (lf 29140413874196) (lf 53332287348761) (lf 2023669)) (node (node (lf 6375596055) (lf 17046683715) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 139103053652125) (lf 140204578824415))) (node (node (node (lf 40133852274697) (lf 3342703) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 647245) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 14698569875) (lf 139104127590573)) (node (node (lf 396330512580509704) (lf 116560447045686) (lf 396330512580509704) (lf 396330512580509704)) (lf 531458844581478422) (lf 119311441764505) (lf 16980549861)) (node (node (lf 18143888220177) (lf 15033172047) (lf 18143888220177) (lf 18143888220177)) (lf 1144019321196298398) (lf 140202699579551) (lf 1024113))) (node (node (node (lf 86321394720901) (lf 524295) (lf 86321394720901) (lf 86321394720901)) (lf 8486322024707362447494) (lf 7315497029) (lf 62129453998121)) (node (node (lf 83418980732527781374738436) (lf 13892911144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11216124835161333678096) (lf 134704738771093) (lf 140203773485231)) (node (node (lf 7969822190145161560200) (lf 125356808634426) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 16846135515) (lf 17114783975)) (node (node (lf 1008894837687255184) (lf 139652204838996) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 55531042054213) (lf 1013431976714698912) (lf 3293443)))) (node (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 139654083887216) (lf 55528894275589) (lf 55528894275589)) (lf 8412670172895966150788) (lf 486445941139456036)) (node (node (lf 1140957193) (lf 11543969816) (lf 1140957193) (lf 1140957193)) (lf 1400875) (lf 1712209) (lf 7449960491)) (node (node (lf 30238247673875) (lf 15033794656) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 9076798002144061571270) (lf 1085498367650955440)) (node (node (lf 10805813403) (lf 647235) (lf 10805813403) (lf 10805813403)) (lf 16980074653) (lf 123709890977949) (lf 16846119099))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (lf 99517413499013) (lf 110514274869385) (lf 4353900032388126785574)) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 8855446076609906966672) (lf 139104396091627)) (node (node (lf 100615985488019) (lf 123157382692916) (lf 100615985488019) (lf 100615985488019)) (lf 12416622757) (lf 53332287332425) (lf 2007219)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 34638576148511) (lf 9298167940976408625308) (lf 140203773386943))) (node (node (node (lf 79791760605864921497911300) (lf 10200743943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 88859811120685952352403462) (lf 1794253) (lf 57731273498665)) (node (node (lf 46731190509587) (lf 126454307012636) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 46734814781461) (lf 1957999)) (node (node (lf 84122774184073) (lf 126456051843126) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 123709622493385) (lf 16443547829)) (node (node (lf 53328528744465) (lf 16107044943) (lf 53328528744465) (lf 53328528744465)) (lf 4362477601) (lf 1843297) (lf 8389402689))) (node (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663433) (lf 15906513101) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 9003002018649834406036) (lf 9372022478413690945710)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716906541208) (lf 14967070875) (lf 16577781943)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 55531042021381) (lf 6913040483) (lf 3162383)))) (node (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (lf 95119098552483) (lf 98531217821735768159698950) (lf 125909316706469)) (node (node (lf 3288604689) (lf 10201071640) (lf 3288604689) (lf 3288604689)) (lf 102815948431523) (lf 53331750363153) (lf 15906726059)) (node (node (lf 47832447000599) (lf 16912842876) (lf 47832447000599) (lf 47832447000599)) (lf 12282388643) (lf 9076798002144061472918) (lf 974899)) (node (node (lf 10537312397) (lf 14362001475) (lf 10537312397) (lf 10537312397)) (lf 16979959965) (lf 139103322218709) (lf 16980599021))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 8412490009117514285188) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 10403094675) (lf 100066027552796) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 5704933395) (lf 139104127639725)) (node (node (lf 7895918115861830975622) (lf 138550545711156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9002839869819446395028) (lf 48933972287513) (lf 2023603)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 105015911309471) (lf 105785658228184424664121374) (lf 1148555359906676926))) (node (node (node (lf 110512261111941) (lf 11275395112) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 1794243) (lf 7047274537)) (node (node (lf 46731190542357) (lf 11544100904) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 396363501956268052) (lf 110621361578709332567638062)) (node (node (lf 101715094446217) (lf 12482773050) (lf 101715094446217) (lf 101715094446217)) (lf 7010591510958326464662) (lf 1008925627905638600) (lf 1040503)) (node (node (lf 123705863954589) (lf 17046683727) (lf 123705863954589) (lf 123705863954589)) (lf 680003) (lf 123710025179345) (lf 3162371))) (node (node (node (lf 385055) (lf 14228185172) (lf 385055) (lf 385055)) (lf 468400752277372936) (lf 13758931085) (lf 132506789388489)) (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 1761367) (lf 132507192107241)) (node (node (lf 102815008776339) (lf 647232) (lf 102815008776339) (lf 102815008776339)) (lf 549473243359494170) (lf 1810525) (lf 8389615707)) (node (node (lf 12013854883) (lf 126458870415456) (lf 12013854883) (lf 12013854883)) (lf 117111747322053) (lf 6913024035) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28142538559170a17a427b815503c22c642ea867b084a14725cac78716d92c263c38b4913de156c5844b9381ba1f925c8c305171f0cb406e8b4a971b13ec5c5c0cd06592e2606e832e970f084c5234b858e861cc42ac85f308e613ca5a4c78716da2d225c1c24d06160eb43b2834897030c2c1d6834896ff098c1b04b7d8b1213725bdc4bb09b92de6339862696ef037c5ac4b7582720d925b9c76512b920be417845096e31f6c50b4b6f852e0df25b6c39b12412dae25d84da96d317dc30a4b67826a14725b2c24304f52d8e075858916bd2d8630c872709bd2d7e29b8b5d87de13825adc13506c52d660e98b5296af0fac2704b558a7e2d4e029815296a31d845094b4d826a0dbc1b14b49969a1e1c5a44b4f81ca137a5a6c78712821e344bb8305145623725a5c8dd16930e7c4904b478d0a1c62584c7871362278456c87890e861cc45844b4584b60d82418c40b0c591fb622887ed10612d0e12483b506910abe16b81fd055d2d060298549029d2cfe1b28b3d822a053259dcb27046a0a44313862b08fa00a42094a6383c2298a59cc13506c92cde3008775084219d43254a418ed6290259ac03700720d32599c4e908252cae2cc8b2a9037039419943bb81020eec3fe884b10352cc611a8290900706e4057809281df000407787df10a6200a597c23b044e0052596c40b09e52cae26384fa9653180420286750c552c9e3aa8235081e18aa592c1330a352c8e3718b218d6e1c3a58fc6e10c0e191258ec5c10996145a58dc5c30f712c660f48719162f0bd40494b158d6a2c4e30186249623098c3254b0f820a13e2586c6e704c6191a584ca4316112c2e1f58a9e95671e1c5594b0987fe13ca415c4af01251f863f0882b08a1287e2fb86168ecf0d2c1a4812104a2093c52746db90aa1f8a34ac4270cfa108a32dc1bd030907be3b383b30db6196c50f41ed83da02140f7468f8d1e1a5430a4b078976141204ec42f013a10aa582c0e50a7e2c0e196872b09bd2c0637582f50e2d2bfe0f2898695fb12e428d4afb880a189257cc77906c520b6416845095ef236c1cd88ba95eb0f0c1e2809295e72624360898c95e30e7c4834aef8b8e1dc43de4aed87722642575c21f05152ba63a1851a95cf16b43a884c509ed2b961c9891e95c71e343c98a1895c30f041b14adf84be0ef41af4add8e8e13da56dc4a30be52b663c4878b08c92b5e255855d0be52b563ee87db14012b4e12f809295a30be41178294959f088c1484acd8c021892565c6cf0c4d2b263b0876311f210844794ac78d5615fc3d44ac585f21b2438c4ac38bd217cc0dc81ea958308ac17c8294957f1dcc1e48362957b11f423d87a89577098c1484ab9916a2ade1cd8896956b1e1c3d44ab38dce1eea558c79307152abe21087750a39190e32187c2955b1d54202862a9557096c18f8364955317dc3298618954f00541f183e508910d9e39f8366954b0b4c551c1b701252a8626384f695171d543a38605151613e254fc527153b12ec26f4a9b8ee2146a54cc0fb15112a5e48382f913192a5625c84de9527156c07a816a9523162429c84e0951f08ac48c499d933a0052546c4ab0be52a2e07a8014951313240654a23932a21dc511496192c221b400a4a8791d626f434089c0950b0dc44734a838c161d32540c1bf030d29fe04084510ff221544164a7d86c20d940e0813e94f7168427b4a798b3e13da53bc4c50a3929d63c6874c94e706ec062813c94e3131428d4a6f837a15f2536c24d0c6929ae2d2859708c929a629a89b894cf131428b4a6581ea132427b4a6383d2024a4dfc65f137d298617087070e0609ec52fc2090c4d29763b586350e520d3252dc963071a2432400c8290fe702043f9880094b307f41384a4985f22432520c24d069128ee1f584de94531b1411c8626936b1dac50f48458d8a189a3f4c2fd00c20a4a309c613145d1f9e109832a8fcb0c1419646b382a6011405a4691896217ba309ca3b0e5e1d443a987bd136e24b430989490782258c182832d01d624341cf88c88c2728ec39787bd0ea624b43a789bd14521b9c4df876107561d444db873510ee26d44ca84250dd61be41818613148226e2309c3030ca61d842fb83ab0f32264c43a852709760d2c1a4872d0242048c128824f0fca1a4419582170c26000426d87df08e21f8442286b28fcb21dc4da89b3132621d430b8615042e0fd400087e30fce1f943f487f9105e020404a8093078a258c3c1878508a128ee51486e3149226d44ca87a9147625f43ee89ba94af133c3a64a558d020bf414a80ad0e31294e002800f047d29460fd860c949f000404087e310aa1fe2526c3050606258c1e08948949700043f487e694931b244864a47860a0caa522c3030659290e2cc85a908c929062908115069528fe181832e947b0f041d04a3b8b2a168c2324a39810a021c1e54a37800211443f38851105d28d62cf87a8945328a44864a3388c616d2518c4b105fa1c5a514ca290d9228be4e18a2d8fa625f2514c7b90e5e1dcc4a48a2912fa1f4c3ee89c313761ea41cf839b0b3e232449689b7145703ac1964a2986160c0c4b1838d1259289e3c7879108c928960f381df0125288e11082310029288633d8263052511862308014943f093431a872906912876282872b0695286e20284f2940f286c50386591411286e3318653141d) (ReplayFast.packedGroup 6 0x1fae42587ea9043214441347ff90aa20b23f1c8550fc51fee42a88208fef214c3fb445190661142040c7ff01011fde3fb80808fdf1fec04040018fde00023f5c7eb00011fc63f880008ecf1da43b34ad386de2b4a317c62f17d12e7e01b8b9e9677002459d4ba387c22e8a5bbc53716ed31b62938b7a95170fa45454c5f8a52319227ec54109f92f4e3428bd29767131c5d94b3387c62cca50fc653143d1a561f2869495bf0c7456f4ad18d022b4212bc03904ad094e01c8252824b00dc09242558072095236fc48d0dbd0fee1ed83fa8b7f122c2df43fd87b60ff21fcc3db07f1015e01a805680ab00d402a441f8076107a20ec03b0839128624384a0825300dc0944127806e049a514c75714512cae1e08c5e96531d5459448038926200a25ac7511655104e1f1841280db00f40364069807a01a2035c03d00d5123e24784b48967123c25944b7891e12da09fc03f027d050601f8140827b00fc09e4a5985ae2962137c04104dd09b6020826c8de71254379426b808209aa138c04104e1174e24985d289a30f9c268441187c6104220ac3e308291bd624a86f494a30fa4528460d87d218322eac4930ba9174624985d0884f0f94213442387ca108a37bc4950ded10961f2842494e700fc5394c6b8bee18d2634c5c70bd9319e3ba84210c89319625d8c63823e14125d2c42117491ff63fe80808db7000436d880498c3163c5e24c5f8ee61e4c3e14c5d86120c1c1088a4a98b712fc3964c5981ca2f6a62bc11f0699315639d872f0c591f8e3f1800098a7016c1454c51849a09f2627c6670cda2822626c5b90f852a960578aa4989718141034c498e82191a623c7290c2d311609c83628fbf000410d87df10a6203a321c64306d1310e394832e98830e4c61fc7e512bd30ee2e384ab0aa217a2615c2fb05e6024a095c12b099e032a1e7c2a1040d0f361e7808d07990e961d2890697e715045e14be78f8a2482513c56f0ad61ef22d9c03f008222443b98368874b1f144c88bf717e6289c61d8c2b0f32134c2d98329074a2f9a61ec6eb0e290e963c983a497cf1ef43dd8aef0ad62f9c4c24c3b8ee62ff2615ca27118630ac4af8c39860a28aa615cbf307822ff2535c1350a3121b64b3886c944f2fcc5fd898112f629ac61585a50f9e289c4c64c2b985630e417d8bf6987321c44c08bf317c62ff261bc06702dd30ae5fb8c2b17f626044bd8a6b0b4a2fcc513c98112f61f144c88773144e30d637187ba98572fec5f98bf7130225ec535887117fa30ac5f14c33912a084c4574c31860a3012617c47509021c52616c6c50c512fce5f98906985712c46074c2981ca29125f9c7c50f9e2fec4a2899106062fcc181898d10e226044bd85a514d6289c371839312be1e046148a9705f60bcc47380930b961efc3dc83ab0ede29044c54c298dc61ae460785db0f7e1ee41d5873b16de1aa2613c53d12c5309626b84da901702043fb88531015308e362822f0c51147e37687ba8a33146439e851e984304540b447fd90961ff25b9c75f16e5307e1098918983b0c0c5204c1b8ec61d944a84c1986060d225f7c6cb0e292fa65f48bee882f0f8c20b4c17978a22ea60ac67918271b9c38b4c118976149c07584dc8b6b06342da4c0f8dc61ae438a4c0d81d62912605c8f318130c0c3f34c0781ca1372602c0e506592ba63b885c70aa22ba43de4c0384122ffa600c4210a2d2ffe181832a97fb1f144c84bfb8fa2261a5fcc213065d2fde3e7898c89af1c9c26b861897eb04bc28d4bf39456230a569c36306c204c45694bf1825a05925f7c7170e32120434d846497db00b40894b518ebe2d425f5c1150a0926fe4df86710cba23e25f4c3e307ca110a4dfc9bf11d52f9e293898112f615fc37184650b4a230c0758b7a8d471dcc3df87bd092a1d14351836104c61bca5f2c35b05152f8e1e383c901252f8625685f097bf04d40b647c180c202d23dfc7c10e721efa519c459146518be24a848f0e2d18a631787330c512f7625d85068b6f19fc31245b38b6e115c2d94b3180be2cc25edc71f06592f663008bcc90db21b40494bd78e9e08d43134bd5853e081a5e9c2fd00ca0a4a588c72f0e662c422ddc4c10b76140a5e8c8530fbe00025e7c3eb09b52f363b786e70c892f2e3b786090e992f2639c872f0d8e1ea25e3c977072a24825e2c0eb17872e641964bc18ea216b427d84f5098a158a41ac83508a12efe34d8716977b0c0c1a64bbb8e7a13ca5dcc5ad09ed2ede06e832c976b13142a684f6976716642be4bb1893e10c2551c36506c60b6c5514baf8eb20cfc3a584f8975b03740a944fd81ca054a27ac4f50e6a13f25d5c73906c12ea625d8525174f0fbc26f4ba580ce11225d1c5fd0bfe28da5d0c72309b92e7e08d8117149d2e761f78b68973712742194b998e5613725cbc24304fd2e561098a0c9723096c53e4b85823e1db41a54b59883618da597c54516b12c6608f814c8ff31fe4040479f8f0e1e7c5b689408f3f1e1c3cf88b70f1a2e444bb4ad98fca25da3cfc7870f3e2642521c5f70c651e7e3c38a430f3e2832521cb950f0e27843c489b1169227bc5218ad911221e343a187410e621b3420584fb0c5a040407a8b2f07411e7e3c38b9512821e7c47f878d170e25da3cfc79f16121e1c4f0878913622d244f78a4315b222443c587430e721cc43ed87dd142e)) (q (ReplayFast.packedGroup 6 0x14626b9c7270c6535c6303874c9adf166427b4d6d880e2c3a6b5c7190e1e0b5437b4b2f81ba2cba652c213194935a601884129acf106c3194d658fe2208a6a4c0e51a91358e0dc85d49ac30c641b58b909a5734ac3dc4d57844e08ec2304baf867e2ebc18d83191aad357e300864a9abb1d2c27b4d5b8f3e3382664ccc912e935662ad84f89aaf103c1f14d55869a0d243f581ad100e049a6a9c2db05ba1eea6a8c7e3104a10726a7c4a50909352e16b8d4a9a9b085c1974d4b83fa0aaa58bc2fd162d35261098c4304261862400c6350c66092c400841c9a8f13cc6a2c4f71a8700bc20a4d418b26170c2f64d3f808e036c0a94d3d862a0db41b24d3b8982130c51b4d39863e0c841f14d37823a0464527430d861a0c3c3f14d35823e0d3a5f7c2fb09522fba699c755080a34bc3154d318b8e299a61ac79507821dcc61a4d2f8e661d1c27c4d2d8dde1eea695c6d70c6534a616e826a9a4f08e46164d258c2a1c9c26d4a298c0a28a2691c0df03a22d52690c23d1059347e09c84cd155d34762948a9c96f714a45bd417382e6072c0c94b37986224f258ec75d0ebe1d8c5a88b73112227844e289fb0c0212ac2a88b370842099c322844b163a110c370802907c610040084d1b940a27144fd84ab0aa217ca4d0c6011451042625f84de81ef042407b885c86230c444d04c5b90460fea189c31318b534662fc861496870c2c5a143b78616046c1db4d17968206945aa4d158e4e18da689c6e30f1e1ee2688c82f0bf6292a67ec5c719f90d161a2827e9a1f19e45b0c7770c12099c323421587ee08545b04d0d84161f8a423c29d0d511ac61858a4088a31ac422888469a170e644834d09813e054a683c4bd09b53416029842e9a0715244db4d0180a610c259ac31b10f921a659a886899ff180433a86269477033451d4cfd8aa217b240bc4cb0e990bbe40b82ee99f730c449f4cf98c0a18b267bc67f082533d639187830f0a1fb441a4cf38eae282a678c8db19df0e6448f4ced850207cc13f4ceb83a605321dbc3b7069533a64ee8013001200444514ce7865a244c06e8ce5873e233a671c9e7170e24ca495c9c9125533863a786c10f51337e3c4878b1915275666889d499bb322c363898c99b7129c2f74c919922336636486d3191d334636086cd191f27640098009002200524eaca0913aa1b1c0098009191d32ee65d8cd099af24f4360893899771b2465d4cd58ec62c1a669c4ab0bdd334648e86c11231333e1748906999b06b40a64ccb84260cca664c39b120932fe0268cbe998f0e7c44945918fda1642662c27b003609fa661c589073a224a660c05304f932fe0ea8152997b0e6c1ce88ba99771b3c5044cb987ce0fa43a6483b8736241a3f6c4dd08da137a2c8c7ed1076164265bc39d118532d61ef83db09bd32ce45e8cb1873e2402657c4bd0ad21372405c80b03b532b626f83f70fc523be47780090026004441945b7880216da655c4010cea1892495c009125532a61218ca7822a0da2645c9811915320e0048c82994b17dc32b8616991b24c46464ca3822a053a650c69b0de5327e05e813e96fb07640e888d2929b25340098009002221f229dc53b01be2df264ec2db04d9326e1cd891699330fac30c4c9787de186264ac5810b0e20d2649c5f70c6d32160048c8483af01340eb81528cdf014c33782809923244448e86c7190f00246434c8f8022212a646c0130022002442a4c8b80260044004887699131e0c1be48158a32146c02184cb099a004c1f342998002205414c4c878022004c4164c85802600444b04c8380260044428492b802624aa640c249048a2e7a63fc62b0c4e11f42094c7d8ede1bb43224c7b8e621d0c27b415f851e057c1464c79896217ca63bc4b10e3131d60b3828502d131ce37686070d512b763998adc98e30c7414f821f04b6081c39d836506c204c41de809300c20bdc1454c6f90fe14d44294be9918e151c43f4bb38f2e15f2599c8b70a922712534cb3314d22292599c5310a9222aa558cab1115a15244dd4ab18a8e150c4524a598a32146c3ba842494371d54301874c93630c741e08ab0935b1d5450d49a9890211f427d49a78ebe2d441338840934b016c05a49a18bf61cb24cec7550c592666398874309f1265639b874b09f525ee45c821311a9251e181834a8c93192439d864c8307060c22f492b80222172485c3e309f5086e5e88a4b101e20bc357821a91d31db462f401591120052463c8851255228e446890a90ff2164451487d90d623a243bc871118d2156433885490bb21fc4ce48539106214a428c85d10a1212e443884a90832244420483390be20ca416c8631059209e43b882690f71e2c5d94695805e2cca248c4910d29119643e8464903b21ec40e43e580860f92439c04114b1109e24884268847124421144258922109220fc489083d1076244841c883f0f7420f441d87ba1072232c87308c9004e00984648013002423240118022119200ac9a9002924ae4d28014921726b400a48a391460052474c9470029231e4bd801490ab24ac00a485393420052428c8c70029212e4d38014908326c400a483391d20052416c90b0029209e4ca8014903b266400a445f88be00521f2c3e500290f9e1f3801488ab115400a43e387c600521f4c3e900291fc640e87f088a32104228408190820202000c8410001) (ReplayFast.packedGroup 6 0x304e3398c129cf319946f6c3ef0a7a37b259ac319166921360268150810302044264cf78c5a189c23d8cf69cef1ad43134e758d92240a5fac6b712991ff62e384cd17e904a63fe8807025139ce50683b312a939c6108820b149539be36186b519d139b62e385530bd939ae368862c9cd3089411b88a297ab0c8c304821f17a9399e181876b049a0d32732c6cb0d7233a2151c2a30d721b843544bb38f2a1a7c1c5417d82fa2eca731c7551a5e1892720c79f1c7b1d442cc87a89c1f1b244904a33810e28ca6b0c7331ac131c60068c709677003459d4a79898a29e26eec7930f1e1e444b34d9b8082010c3244a33808628ca51bc67b1bb90f6e1ed8a36943b1db450e42498072092269ac76d1a6934de01b8d369ae71da46b94d618e8e390269dc7591c1d0fe61ed83f898e3003c6b043df87be34ea5d7c755175d2cee1b78c70954738ac5514b3196622cea466c67711992e460068b9098a714946cd4b9d85ee314a589c7551625195632a8b9c9c3b1a0c70e4e1b8d06386a53cc75114f138a63b98e289b731dc46dc4b678ef22d9a5bcc60116f132ae3008caa8b6f1b0c2db4cd58a4e33524d3c9a716e52dd63bc8b749b931de471e4dc18cf2370266cc6c11b9103de08680f699a31afc66c4c878d763342639c78f18e531f63038c7c990b2444643496792ce32126d1c3171b4512460218490884f010c213442580861092730c7390e760b6416f86a89c9327840048e489cbf07f41364e5d85d209ea64bc5f70caa325a72dc1031cb308c419f4e579bbe050272ac0a900d9394e05680689ca3101427c452f823e14bc6754e4f893a10aa686c32d0656039c6864e4d849a3682725c5930b3a004a1f9c3f3042e1862421c8430b7d39264f0801300222102519c6f3084a12b42f885e903ce28ca6b9cd730a0d391e39d872f0c4d391613187771abd314e1168c528877148421d851a96631a0c5984b13880a1a0c5894bc182162f026afc6771abd29f67158a7c8847010c211406b9bee01ac1484e43863a097c1de83609c8313cc27b802f017a0fa25c8c00f172138fe20a84fa9c7b133409c852096b319542fb8b58893f127c2194a3787da0fcc51b4e3b86ca07041b04e098e32382438b4e398f260f043dd4af195e2230a71bc4d10e99327e0e18c9e9c6b165c2be4e338f761ee40e285d09c631324717874b067d38be110823107cd38b627c84f708f61052715c03f00820d92062c0c5136138a612f83c706c1389e146802705253896350874c97230c7c5c84e2385ee016c710c22d05292d1618f8b449a2b34542834e1f8f021e7270ec05f0812111a09fc26306c90316062813e9c37017c70cc2350529385e23e87189c2b11f420b4e13863e0c8443b4e1188421122707c4f709e603ec1f14e0d8dd61eea705c49509261ee2704c69b0ded381e03382949c0b019414a454583b2151209fc1bb027d29e62a58a789c07170c3c887bc9c03181c370864e9bff0c7c13383649bfb01b40b64dfb82d200940b64b7b8b1e2dea6fcc31f07c935263348d489bef0a340558290990703ac06e88a896eb0c845ba48cd8c0208d411183e50c950d9e4668c8286bf0d9c1af464d8eea19f4210864c8a8b014c2a281529beb0b6416d8206902f1e443b888169be71194008801307ce0f9442985c70ee2148428b855302790c9e00983269be3133c05f857c9bdf00440048110864f00440048465064e32e2546c557151937b626f87270c2934462c48bc28bf317e46884deb825a2a4a6f4c1350ef2153c53b4dd9819a0cc2621c4c71bb5207e27984f707d60334621861887f32f4440f83f88c2f373c30b48e591ca257a6ebc0eb066523966eb8dd912d203ac6f3896d0fa61f6c4ba897311ca12ac3428ac51209239666588e497b703ac5ed4de78a7216245e24abb86de2aea6f2c4211a6137660c683290fba37626f1c36f026205b26f0c36f1441377e0b781b502d537761b78263052605bc0b581b5162d37666ec896c9bb7363427b4dd99bb20e826ebc963120a375c4b487dd12da37663e987db0f9625d44b989770f0e1b2451a4dd781d637561f7853d160528d63a88a3485870b0c15f86349ba71d743b187650ebe25ac4a189770aa6098c1b781350b8e37461b2874b15352ace3b78ab29b9f1ca43f34dcd86561ca430c4dcb841e292a6e4c6731b89371e0758ba89b8b18046e1c74f0c49268633989a09b831b843038c669b7f1b8430386469b7b10646bd482b982a36dc4154dbb839205325ecc67317b136e62e387b895f71d5457d4db78dce1dbc3dc81c50f7536d668a85029b670c0c5db4db18e421e726d7c41b0a0536b626d87230f392c161f78b049b570be43884da983e60caa6d3c3031709293e20d8508907b20f42df4249849209145274da18ed6047c299841b1b41369639486369b470c6418d89609b430d346cfc72b0a0d3676356820d146d366e3b5811f1b33106c5ee40d381a6038c3f14345868a05426cbc73d09f134ae2dc8d2a9b2b03741994c47988e0caa6a4c3ef1a91364e2bf84dc9b2302c42224d8f84120cca6c6c0cd066531761998c5d0659362e012802d0521362626289ac9b0f02e40924d85863e1ddc13383689b07147428b81c3017a04f26c0c47b082d35fe20d86389ad335a43124d7d820e13da6bdc4bb0a0535e626284f29aef01142184d75822a))) (q (q (ReplayFast.packedGroup 6 0x382a546c7630ec2074c197875d1682148c2a08549151a262c4c289831bca25f26ecc8d1073e24525a0c1d3065e2a345a04ae1863a2b825a0ceb90ec626142e3876113161d74262854b14ce2a6c20c8421022a25f402986711682033406e88c30b423a4c2174d8989563b22600c55118012a3662c87d3151935263f389e6951b1f6c3b287630ec2074c197814306521d746c48a8d1a9227b450889f9142a282c262854b0dce084c6dc8d950e621e3c2d58dd89a931d840a183290eba1e1c76887631a9227dc51a8ed38d922452546c7630ec21d7454689ed142227e42ab8de4951b1d843ae8787151a3b462e387b91da23b163a88ec4951b1d8c3b089e3183627d44fb85570b3e19e455984ab0dce2a341e38c150bd2366c4014d899b123a142e38ed313da256c5088a15098a152c30086730dce2a6c3df835b0c8d3b4e2e387870e9e1ee47628ed193d21b9c4f54ec58b8e13142a5859f14f22a6c74785ed017a06740884e85884627d45ec89f69b133b442a88ec51d0a362450a4ec59d8a27a26c4c5510b3e3622768c9e313ee155c742c755080a12ac33f844d08863a1421384c50b8e3a2427c8a9b004a3b3e05e81109d0b2ca460a80271d093b361338a7c9d931b9c33c870e83a71c7c0e98ec91d9730144f24ec983a63b1e3ee8eb89d8b278c4f5842117b1382e3e988fc99bb1c7c3ee8c998fce27f25fcc67917992f0620384f483a7074c5ad8a0317131f4c4c34b5b8fba2abe3e8898e8cdf1e4c33749d18026209a337c31d0e99074e0e984a591ce1f7447a41d383a61d8455741d3894a0cbc4e881d313fa084c6ca88d3073e245a0e9c32f094a27440a18ab10ec61d443c3875d0fba26244c2897d00a619bc4c686e70f7217345648ab50b5a074c4614ac9931a1adc66e466f842619bc5fc8ccf01ba0e7c46149d182862ac43b287630ea21e1c3ae860113a2261c4dd895313e2014c262874d063e0c84463840f16b62f0446949d18c02050c3b287630ea21e1c3ae87dd130a2514262874d063a0c7c190895f10ee103c5c98bc1118523e6338866d13811296197814306521d744e888e711ea1d843b18ac90a8e076447c88f3098a153428e8517022a173470588f7193219443318c7d11f623bc37386c7094a1c3a4e8c76113a22abe4c587dd13fd27463b2832f13a21534262875102860ca438f875d08422abc53381150b9a382c7628ec91d8e27f41098dd90b5a2e244694ec98ea21e1c3ae8989128a084c6ec85a919161bb4303864f06b21d32763c54703b23262762c6510cce313c4aa8ab30dce0d6c3244c99898a1d4438d814d019a037457384f911aa25ec64c4e0b884215342628751080a382c33a84f90b5216b463e8dee93a31c7c3b0876313ea2744761c7e713e5274630786750c02274457d432f8ebe1c7c47f8ec30ebe3b044c8832f172b1f4c50c432f8ebe1d8c4fd854b098a2d445b988910eba1d442cf8a791af23a3c066879f1a721d34197860117293b0e60289ee9d831d7c4c887dd14093afe01f80430a393af65f187bd0f76173c75dc6eb01253ae662c89829d6f00fc020835e9d6b1c7c3f34eb38d7e2482758c9e50b4e233a757ca050b4e2372756c601045e18aa755c0c70af909ae0fa826a9d531b9c3234ea794221dac4ad4ea58a7e2602519c0430b8e2bbc3dc8a3317c5339667289129d471e3c6744ea18b52322a74fcc1f11bd3a763a384e70c593a6e60289ec908b08bc30088449d131684725c4c51c15023e0478e889763023c5d84e11811e392a6f7c08f1bdd37ce0478df2864f023c193482b811e20aa51bc08f146d2c5e0478b168013023c0044011811e004259dc08f1675205604788148027023c0094aa5811e2a925f1c08f17c52bd60478af495a7023c5694c2b811e30aa551c08f1545298e0478a628127023c0494a25811e2892201c6010d8a2bea02fc05f0806384274cc9450ed6262a74bc79306462f2a74ac40d09e93a4e1f584f49d2308b41478029004a13d2588c67d08422c42747c4f3005e13da6a1c4f309ee2af46a145758aea1d326ecc71f1bb213da151c6070f2a0a8a705c54d13592fe638f8bf882fb165c265817c865f1c7c1974d499372278c6a489f296b707445d64b4d89ee00bc69c49e19976247c3628a1493bb101427a49d193e6273636789148b5727b446d85ab0b3633a24e4c5ad0b3216a41b3498187de2d3a498c779063a2d32047c08f1301244606c832c811f1f6c0474495845208f4249c4c907cd11760fe826a83a7074c5d6445b862a0db419f4453825a0d92048c77916b5023e4c08e8f13ba27440478e910f962782047c7cb1222116c048808f08ba124c229849513c21e7c7058db90f7e28d439789cd079627243d48391072e15fc4988c1106cd27464c087dd13a13a463b98e0a93b309341a3491193b2244422d8cd11cca3a3e3e989809d1b02e41a64e0b8f0e382a08bc30f022e0d32745c57f0bd13a2671d8e4301250d3e62788fa868f0d3c38f83469d0f0e944c14e85815601a26c3c7290e360d2236dc0ed01b21b6c6c34bd584ba2f52741c5a10bd53a0649e82e911c120c611386d110612ec635e86d1002501460288bb08f5b1984126841b0eda14c452086370c721c9c3d68502842b038c10a42578fc6204412b4e7f8972137273ec71708ee1c4273dc4250a411ad635a86e30e29) (ReplayFast.packedGroup 6 0x2c3a790c7631e3f1f744f8450d84e6017c2868eb998663ae2286c05f0eca226c3b188ab04e60ca41bb889f04821d74300850d0b8e1f6c45986e70ce636e432387bf06b63c0a58ec7d311691f5e35e899c8a1b017c3ee88ac84831d7c3b189fb00be22dc5b9875d1e42285c58e88ff0482153c2aa855313de271450287d716923c7c30086730e9e3c9c18f82670e9a14343254b1d826a22441b782630cf6193479242418ebe090475a8a0c84831d7c7908a1713221d8c4fd8b730eba19cc7948a05163a10a45ca86011122090466c874f0f3e3c9c55e800708253c8e1b782630c9a3c8a794c75f0ec627ec5b9875d0fae1b043a78f2716f2089c4904f278c0222443608cd90e9e1e7c5bc8031108234e47764f2596ea0d9418f88409e47357c6fc83649e431d7c3ed89909e3f074c50647d78ebe26443eb8a189e3b0dbc131835e961f103c5874c15895e305278dc131157d3c663aa84f909ee289c76b451f8f1e147a78bc40f0476267278ac0f507c9074e10981d29b5719ec6d54f138f2217343dc4f11870a0aa2633c6010ce63364633870f0e222af405984b29e1f07141e54f0d84c2024a565c74f045e2b2a785c01110fd3c260b4816f026601840494f0783c6024a425c0090022004c4254df3801237ca782c59719d13c0e3a2874306c61ec428d4f0184c60dbc76080930e923bce3788e26946704d42a985c70a32109428d84c50e8628cc75e84ab03d217c25f0ca6317c13bae3878ee981661c42771cbd90d82336421184351d913b2e367862c9d8f1e4476b4ec19c562f8c5694acf84b62b3a74dc23500de00ca748ca1b1dad3a0e1d586d71b1716e43df4d6191561da4458405980b205ba62cce2b17c60d841b182690262024a5dbc06301251c7638e83ef0a6e136a326c05d06de098c1af83650c9a362c5528164969b01746fd816b154a00b4145471b8052104a0e9c71b03a509063a7859f169a35e43c4878b1dad074e1f786690c31017e38f805f0ec22edc02f87610eca255c1208b511056171c0e9875d0a9613145338ebf0a36109409d8c590d0a12ac58b85e90b2618ba62cc05f04822d4441587610652050c7628a1113161f545074bb7980a27a202fc71f00be2edc3b28c05129d31263c387b8976f017c5b98329028609043b28c1b128a3b145c7c7d312b52c463738c4880bf2c445c7805f03a6098c38f8bb70dce358474d4bb78eba074c1208c5918922eda681c5411a05358638f832d0f9e03944f54c498cf6312262cc7631dc5017e6b087350e621ccc5c78b1103a6098c120871f0eba3a0c2e3854b1536299c75f813902763a443738c590f9e017a62cc24103a61c7c19680dd11b6316448f4e9183a62e3c1318b111ac21ccc74182410e6236e202fc32d123a037402f88d89d071d8c0e9875d13f2389c37387cf13ed389e32784910c8d35863b18b8f162209040e98e27130a263c2e3854b098a2a6c6b086e717ed35863b1898504c61d746b0867b17ed389e6df87d304821c7c19684c50a96033406e8a7b11b535862a584c51d7e191c5b086071ac238462c98e109b7f1d8c6cdc7d313f1347e33d86e70c9131266248db8971f2c443af8b9513212c4638f8b8f1a3e30145884d1f8ec609040a183290e3e3b147794ce78da62452575c6ed0c0e193a02fc54b098a3afc2e3854b14ce131402f826314b204e409d8c590f860f1c5f18353144a0bdc5ce8e8307ca02b45754c598b421bc431e8093144a0bdc7418e91015a0f9410f828e976f316477489ec8483090438f8ecb04823b1a588c71f19cd2b9e35d862c90571d843b189f48c9b1d24131864b1c4e37e2120c2410c9a2fea3d7c6d71c7119363e98240893b1e3c50d405f84c613142a68b111a3e108433e864d1d7e145c3258c7d0b9a1ebc3a486091972017c00442418eca1d8c3b08ec103a60ca43ae882b131626144a2898f098a098c3c38751139212744c6867b0dce36fc6cd8b6104811276415875d03a61d844c58765128a1d8c4c284c51d82263c3c38751139226244c3854710de25e438f8663065a033407080dd01a2230c2d68ae7065613ec2a6820f07d625f43f8849d10523baa4e4c6770c022c9c4e4874c90571d847608ad5105628443a88bb7156a1b2448d4bb78ec21c7c2d68bb711ad20ae3b2882b1dff1f744a9482b83a63b04415867b0dce366c194875d04c62d846df86470e82180412087dd1405090675e87b905fa173438b87111cfa02b4364800904820a3a415c67b0dce366c3b18c1b13f2098c3c38ab30c9236dc1e38423162e20aa77ec5a91db53bee1cf891c9df30f0418e83689393098c6fc8d5e8b57134c4e485aa9de73bcc1964ef7873e234277ac6ab0c293bce06e8dd89de3097c0494eef9dae18aa5c7c75f0e3e2e3a776c4cd0e9937e61908df89dd7107c2154ee98f9e27aa708c59d0a963844004801107ca299a6f7cdef09f13b9e3e789589dcb014c6514ee398b2278a770c59d0aae2b6a76fc5510be13b7600480110026214a5a6c59f098a152c3a68b4d1af13b6e00880090026231a4bdc97b0655329e1348ca69db319c433389bc9daf103c2058ed588ca3b46008801307c53ae638f832a9d271d542d486cd156937963ec8a14968318143a64a8d88161b44314432f8dce36e20e9ca8d03a6316447841d3951a074c197876311e6239c19481431d8a)) (q (ReplayFast.packedGroup 6 0x35e26a6c3951205290e3298a42939b14e433289cc821303b46a640d981b204227b3c8c301d63d161ca8c3e9b6b03d47a2452b8a56198420d8db49e733ce44af4f65819a2912795c60906463caa7b1c5991dad3d86204862894af04cc28c4325864a295a658c39d196135d6126865f0c72297420c8d749ebf09346354f5d920e0e6c4c74f5b883218da690c2291a41326e64d89369dfb166477e4f59871a241a7abc24d16b120ee41d89269eab00dc01c83469ea70e6c4814f51805610527a7c98f1e9b0e444af4d298c9619140fa8d2894eb0c5c53a4f4b92320fbc4864f49847a08a441949119c5a00c427c44938612244201ec31506de00f47a38f48807b019c02e803d020e1d6419f82210466124c7164f49820e1d640b5833f1cb600fc1108e2f07c613e27a3c0f3025a05aa549ca93020a0f927a2c10510ed2ee63a88bb89e333c644c44abb84c61ddc33b88cd15753d0e03384050d0611225dcc10117713d063428f3c954f019c1b78683159e112c2248409154e34e4096816d01622a8a79fc4b90a053cf6257844a9d4316647504f3b852e081a79cc395120d3cde0d685049e6b15e42684f33871a247a6e7cdcf0c313cc6202867f08853cbe3bc81351e5b05ac0b480a915450fe623783f89e571e343a8874c9ca31d547284f29924a24fc790c395120137e63a58df916cd3c662fb8f158ca618da05cc4c30172141a785c21f05160bc417b80929e0f097c14542538fc620441294f0181e6040c4294ef182060cfa0eec05d01fa078c0b281dd01253b361ca891492170f9c48541e380c2078c0b24ec383ba3c1a75cc39f12093ade75b8ef106bd327664e8d3c9d6b0e6c48a4e5f85ae397a742c7c5131d389e40381249bff16246084dd9872e25b26e9c41b11912ede01e8bb69ba31b1c6464dbf8d8219fc3134d5f81e6040c43b48b191620cfa673c11519a92d7e2c480eb16be2622663c8e512dd319e07e8854984b307c4c887c9130d307e3ee8bf58f9628125f0c03700762f74440447b88f623ea271c7510b3216a427186f10e9a1194004801300220fa21ddc2c907752d461f28520964b1f944b04a338eee37fa4e6c3ef184a2d7a47dccd90d82104c0188b78916302140db8165004e01b21dec0f101fa214a134c77704d20ef41b446f18f1235c2252c00f1d99029e07d810f1971017e0538761094a27fc5a8875d00be22c441585530eca255c09a85c70a32010c2128a330c9b171c09a85530a361d0c28c804318922bbc16f8be117c51296053876104831f744c540a78eca017c3ae8241014e12943268c1b1136238c43587d50de225623eac5530b8e1b9c33d832f162228c43df874305b62c9404946f18eca19343ed89448c9b1294120875d0c9a098c37885c70faa04d41b785531ba11f563ae8241094a193437882631622017c459805f113e23ec3ea88b491f7017c25286f104820ca438f8ec5065a320c66388968de3193425282410ec6017c3ae88ab11f61bc44fb48fb86de098c373867b1c4e28c43a48ec08de31d8c4c286f10faa27e2378c7630e3e1bc44f1832d01d63762378c241094a1e1c3b1875d0c9a098c02f88ab17ea0f046e98c670846357c57585590ea2167c51a8d43098e339c76e464d894a029c120876300be1d7444a88f3026a171c2a98a9b0e860cbc37888fb102a1f3c47e44a58eca129432689cc97eb017c3b18c1f1155193605382410eca1d742528c1b11c6254c32687d912b1193643587870dce19ec6db8b171cfa3c4c5fa8710894b017c74280a70ec61d746c28135094a0dbc1318f1d06ca2dd418f8dbf0fba1f6443b898d000619ec3264e85915a1f7444f4dbf84c60904463800317c62e7448b4c6780ce19f455d8209148d307e3b180a711e6098c1b782410eba3c7475b8b45025a04c44298f01173a24524e6c9530fa2256a286c74f18cd074e00480131e15029e120805f014e074c2868553113e2c743c3832f0c871f6c459450d8a1a261c3218aae92f7230c3fec95f0f630e4c48346438a1a074c053805f113e153c79489828a1b3c7c28681d3014e09cc38f86430a9e0cb41958213183e279c075839f12f5190e139805f1d71143678c81d3814e09043b1876100be26144558f150ab215744f189b903a627cc3ed8e84814f09043b287630e3e1d7428687b1139a26144a285c70ffa04d454d85190e961d0c26284cb00861bc4321898314c60f241e08be3031620544c783a514560cb42f588c3019a029c0d048158b8e3124376881499bb129c2f449cd8eca14344e687b1171e09046df85c7026a2a6c3a1832f17b51bc637883c70f852f6e3e987db142927363d8850d04821d943ae8787139a171c3dc86ed0de2205401f813514c639b42ca85a3129920562e38a9b0a32132c0218a631cda168c0048814939b1d8c4e689e30ec624541cf8bdb11a127363b1871f1d861ec41208787146a1d8c4e647b18f62337475a898899bb33743d8cf21130e2abc3d88f211e531c7c793c32d01d62bc2792c57f179d3c8678a8f191e3f1f743e98a029e3309043c3874f0fba1f6c50086e718cd3c563b18d859e3e26123d8c50d04821d943b1875d1b0a26144a287b1130536167908d850fba27926c2c50d04821d943ae87b11dfd319e3608c668f63131458787550c0204d46f4851b1bf21d343c787b11e32361478a4b0f8eaa) (ReplayFast.packedGroup 6 0x33bc46d8fe90a76280a7f4c3150ee613fc75d80870f7a1eec70185b90dce141408a836306d20dac7fc4cef8fa633ba039ca150ee6223427f84d31d76021c04281e709621ef43dd8e030b721b8c3738ce90b4a01cc63c85611fd2335408a83691ff309b475ac201001e38da1c7c7d312b60eb44ba811f0a523e7c1c748e991d21ef2664c5411ff2332475a89349fff380c76e8eff8d8e168c55a4cc99ff2332477f83ab0f962d245778ffd8fba24da77fc3ab0f962d245778eff073a2df277fc3ab075a0ebc77f83150f9616cc3a98b4915de1dc456a87dd0f7a1eec75e86e3139e173404a8ffb073a1b1c4698ab501be15fc0c980bb1f3d3fee0088f569dff1f2c5a48aef1dfd3fe63e989f91e521f6c3e987910f1e33a41d58a151e3e171c73d87bf11b61b9c39c8ff7822a3e7a7fac8db0b4a280a794c7dd0fa627e41d58aef1405332666487d31e5133263e98cc90fa63cca7f9c7870f2625d27f7cc3112d93eee25482fb1f7509de13b86349e6f122c7f74ccd8a5213fc5f04129863a04a41bb8ae0836306c479b41a7834e33327f8c4a70f761bac3de85cb15de3aec512807318f23fa42b04e7b8b8e1efc73d86e7007e1ce273dc4a70b4a1efc2f786eb14492ba651285a50d211ce62e387390e862ba473d4fef891235ec4e54ebb8f7a1eec2e58eba9fd32c5c7f44fed8ec635ea540c57715013fae36b8b2a9a971a946a548e98b7223a230cc3e10c313fa603280b49fcf0964103417986d605e26cec58307c218646ce86149fcb0e444b94d699ad2189a7f1cfd712793f8629e8bc49fbf1e2c2ca8ce09f8b10047e24fd186e21a147e84fdd873627b2683c93b084224d2238c61508e2136a2c1c5831a0d3f6e3338fd987de373a7ebc39b12393f5634287169fa730e44724fd180ce2b026e7c2131b9d3f3e18a836d01213b561a4834b04a2093c5cf4d338626292a056ce8f09e60ffc76a4025880a112422180ad00d2009c0128d329f9b1d1c3048fb8975b2df45d688d29f9704740a84fc986162e127e3c52114e615f27e2c6c30c513f0e2b38ed6906f1fdc41b84a09f831b0c3124fbf8f2e3b5a7dec5fd0c65367e08f8d9e9f6f3edc27b4fbb8d961c626cfcd9f17093ee67478d3a9f6f13cc74780f907c539de3018e769f6b117420a847d05713dae2028683155a3dac6994bc1820a2f027d9c40f020a13d27d8c03107c5389e3f58e269f5f131c76b84f5020a0f9c418801280b3041402c4e2d80ce01747164fad821e03ec43f4fab820608f419f4f898cba194c4de4f5f807600e431b46a781961cf455141ab8d5e1852094c77704c60da205dc1ab017604a209fc36b0eee04fa102c6a7040a183257cc36b15f13cd62a884248193032479a4f578012004c65c4f55976e1112791c74f0ea624e2565c677159535d63b58d749a870dc46a148158eea20524e4c75513913b063bb8f22811f0c7404746578ed6195a5d2c7731d8112963bb84a4930319f45d248318eaa20c201ac03513011d9e7aa8766916307044584d438e763e22216ce2b085914ae3b4852a902b154c40a45f98ea2350a24ac75509290f861f085f8969b000c5a649c98eee272275ec7731d791f563b887d49e4719dc79140a78eb2029a047ce2b011d077600181dc8caf195c7af4f0b8eda3d5a781c00d1e1523ee3a788fa9d830dbc76044a5863e129262cc77718b119363b9864c9d371dcc781405b80b63a6a588c77116212e962aa8ba49eff017c5de4137864204da7bbc7691efd35b62ad8d6c9e8301947a04dbf8e9e36fa5acc76916b13d1e1b68f469cb70dc472d4a758ea629d274ec7351d39211633988448cdf1dcc3374ead8cee3ab2201c673080520c63028830928f017c4a34c1980be3062633c0ff18cd3d463bc8f769dfb167c77e4ae78e9e2b9a134c31d04d13c4e3b88f129df31dcc77c4ae18ee62b8228fc76f0a3d2bae3b78aea93c3183c4f04e658d923992737c6c11cdd117623f8f5085af0b5c22e4b35862a2cd2565c60115953ea6030828a9f4f0e541cb88ba9d733ae44604fa586120cb27d1c39711253c861c88f209f4300fc09d8092861b0c341a54f9f83a2037c0a64f9d820603cc4514f9b822a2f722c8c7230b213e66654815096731de459c469d8d3a18320eac6ab0ca907360e681d49f2f1b3464249d1802200244e84f958022209a7c9c05304fd3e4648e8237044a00520bcc685162e381412f828c826f04dc0bc80ca9c0b1a1458b8e0501253e3e2d187a898cf03c46334f8d8aba298c0b4816f02622eda7c5c39b12353e2639987410c12396c65c4f8787360e444824f858b1a0fd426d4f838e761aa27c0c42514d626e21eec3dd07c218ca7bfc4bb0a4a36ba7a4c2331e912dfe3bb8b7e90673ccc6644231906608ac1108231105920ce46f8237044a20ca0eac1d50ff13df63d58c1e9e670e447994f7b92b60dac47e4129806e04a27bcc6c50e313dde26681390a350e3e1c788da95cb2b944ba45918b222e82216ce3b162e0a2a20fc42d0866197420f4ab7956e22627bac39111393dce1cb88c29ee31b4c6454f459e8a241a23dcce108f633627b7c6030c4d26063958307061226043f187f500ad12562028b29092a13e27b6c0f3020621027b5c10515153da618d80f3067d2b9e3018ae697af180c35d8bd69adf1d442638d6e9c631d647184d459a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x37644e14cdb971e1e4c6dc86d7065e1dc403981950fa6284476f88fd19b626d276fc79315de223457a84b1065e28446dc86d7078a134c58b8ea306023b7c4e18c3b0aa21a1403287190c5e113470a88169dbf1ca43b285410cba3b6e31a83431f3d3a8e4d589db0b8e150406f81d1032a3e7c08a804f138630ec2a886851536132c317404f8eca15040274cef897233bc73ecf350a3516ce25386e70cf639f43df870f154a16ca027c04f02a5385630e8e15000e1a72677c4b91fee1482039cea319de01cc6188eb99f4e2302751ccef00e60e5c1cf8c31120916463c187850b2139ee6188eb89ceb369c4f84cfd92b2369c4fb4c878ee22bbc2e38c87036e312416f83ca92870c0c1828942990f1dc457785c719fa28e462485ef0e02321a6cfc4cb0b9a3f1a677ccef117a32c40394c8788ee123a500cedb0d6e28024eacc8713aa1adc504476d8eda367a71ac1b7079537b633f8b2299df32f40394ac78cca0fbc6f68ac709c101ce67787d311b63c7c49f8e3517b6050c0398c048f47019422340738df20c041828ff312ea0f0403987a313f138d649f8c2912b5376625585c71dbd36162dc8f769a9730a445f41b1985225420bec5c709fe1e4c0be8aef1b720f140d8404f809e012476a4057812a015a678c1af0b7d07560ea89f2995b0f041b040d381a632b2677c7d319e1336e338865f0cce270c5088a0b1b121b9c58d8e6e99a73f244ba4ccd8b72141259ec68514611fee66985610bd91a963d185c70ee222343dc82df0dc60f2c51281bd0b5e1a9467447a38ee22bbc7018e7b1d451a962658e348b6712042f745af8b4a336a27eca250d22165c57481b18dc637ca0cac1b10f96065427e4529865a0c145e344fd92821f4c50c84a998622f1a233cb4b14310e3e2bf8bc2812f037c04b8152832b06c43e581938fa602ee5b68a18812f037c0e88f9f0326065404b80ba850f168c3698ab4850b169c1d041d9957a1b346e241b183b214a425d87cb1dfe2d241c7805f06520eac0a18c290fba1f6c0d887730f7a1eec2dc8505022a0a0c56a80c9025330c44b940c98b961dcc70184ff09a60c740948ae11df20a1c2138a0f06ee0a14121825f0de6116435086a513620e5c06481870cde00143a78417141212a45ac89c0850712ec02f85290f962d243b987bd0b72141408a84ff0652050c0df82830b863fba141c1430f960ca45a484ff0976017c29487730f7a16e42828115037e1eec371846705063fba233c30118090a0e3b983290b660d8c1b482871d760ddc1418c9118ed06fe3b987bb0f7a0c7477c85b3037e15dc2d741bf95c20ddc77c82830ee60c7414387bb0f7a119c27e85d1037e16be4d883951a9513f663b8eba88cf0c7437187730d8e1e8c1fd41b19dfe0e3c072895312b206c439787fb19de0eee2ca8e75156906c677f83ab12b22acc4ab886b12960e3c294805f097606c466687cb16921eec7018ebb0dae119c04a874f12aa194c2fb863518620eea143c36306d20a1c1bb44a9888e177c22441d98f963bfc5a4838f01ca0eac2a084a903a2076457788d1065a0c141cb896a83b33bfc2a084a903b20e3c0728b7d065a0c146ec44a989521f2c77f8b49071e039419483ab028630a44a887731b0a1f6c3dd8e0313ee1b8c76e8fff0d8e129c39b8b3d1ff112a63ee8ff107561f2c77f8b4915de22143b8838f01ca0ca40a18ad50f7a1eec75e85cd0b9e1b8c76d86c7095213f40a68045022a3fe439b831d0b5e1ea41d081ed090630ac05a4ff986c60da41bb828705061c627f8c3ab0f963bfc5a48aef071e3d4e61489529dff0e3c3e98eff18623fca77fc38f01ca3bfc794c30106593bfe3e98541111a0e3c02f83290756050c77f87731ea6236c7948de70976280c5ed87bd0f76380c75d85b90dc6141467483a9822a0d8c1b48377050e3eec1d44f87986225d27a9c7d31dfe1dcc2a0888d071e017c19483ab09a6050c79484bb17b63c7c3de87bb1c0616e4371850519d204542d28ff106ee0d8a77fc7d312b630a41c74cc9823e3e7a659c96d075a254a626c6d718990ec61d6895a871f332425d838f07623bfc49b853b19653bfe664838f07621d8c7a989230ee6219c3e58b490a5212ec1d581431c061ef43dd85b90a0a04543ed893d1d761b8c77f8c8d0e6e1b1c1b1836906ee0a1c1418c769dff1b8c77f8c8c8b5f1b1c2d78ab49ea733241c783b1075a047c4928529072e3e7c45e4ce78f962d2447443b19ea61f6c3b987530f962d2427f83ab09a63e1c3de87bb0b722b5455986eb19ce0c541b1836906d60ec27c3c3ab0f961dcc5a484d30f7a16e466a87530ee60c541d58e030f760e6c27f811506c60da41b582dd1d6a09b4559891c9ea73d4c1d68f8699df25644a686b7156a32fe2bf8c6c8ff7168c5e4446792b21b8c77f894c87f711947fd43b184da003c100874d0ae613421c7ccc90fa624fc3ed838f0ee614a41d583b10e620fec3b187bd0b722c1a1fdc7d307621d5c5058731142a0e3c18a877306821d8c1d5811506c60da47bd82430cce1eec36b86e718d628421d8c7d3071e1dcc2948ff90ef61e443c78ff319d233bc46d8f9f08ce0ec41d7831506821f4c4d589db11160eac08a83631ef6037c0e887630a5212ec65f87f90ff6348c69f8d1d07f60c4469b4ff98fa628541c78763111a14a425d83ab09a6) (ReplayFast.packedGroup 6 0x3af42d786910b2e212a0bec17d009e1d4c5ed41ed8e6a1cbc600417d809e1d4c78f817d009e1d5c3a98731065e36e436b87d312b623f45058657142105f602787531e3e013c3ab87530e620cbc6dc8aef02fa1b5c3e9895b1d4e22345058a110a8216cc2fb865315ea12c417e8edb1d4505f62e38db915de1bac3e988db0d4a22340be8ae915e9034e4a98e75126d025e06f8b7a80e712bc5a3404f8fb6013c2a08ad5012e065403981d10fba0f64170804f0a822b543e58f1f1692063426980d312a62acc3b786e70eca1ee42dc843b156a1b1c5008f1318ca27c204bc0731e3e07440ca83d90fba10e44e782e106821f2c0398f1f169206340a181ed01be07443d4857f04ee0f044b68c6d012d09de2bf888509a609da069c7cb00e6013c78f8b490a82037c0e8819507b20b843ee8ad508721ea41d4857f06ae134c0c6843b12a61f2c5a4854101be06540a187710f721bac24180d3022a07044a383cb072224da241c57f1cfd10ee3db856b185e16c221cc6c9122d0ea644287cb169206340a181ed01be074426987a90afe09de13b835798da27c213bc7710f761ef451386eb0b9e16c4049847509061aca069ca9b0a420eec2b284390e31013e3ed8277009e1dcc0698357075210ec1e08973123a0e6c59b443b9c06147c64743a981a609dc77f435786ae27dc3e58b4900e6037c65f87cb16921dcc1d487bd0f720f1c65043a98b86334448e43578f962d243b98073031a171c57787b907920f041ab86ed1dfe323c2ca84cb0afa06141908dc90c82205a1abc7cb16922bbc1e387730b8e1ee42a080730de61a6c3d4857f01be2f0c7f142778f96034c5a4804f0ee601cc06f818d09a6348c13b835715661b9c1e383c10f72170c1d486b70c0e27d43d48d890bb6108c38a864f05620d5475a82a886af01cc0c6804f01a61f2c5a482771a4615043b980df03a206542698143084e0d5c2588ecd075216542e18e03156a17a434887b90d921bfc2b080a9147a111c18a83eb1c2a2a543a643a98ee60fec18a8f2919190d5e13b8d230ee62e6404481eb06ae344c3fd859508c90d5e69185c308ca1adc76685db0f5109de69187730b8e2bbc689827707f6004400980090e960d5c5a8427795de0f041e48c6281a701cc3e98541009e285444682770e821d143bd87910f1e3fcc67483a913f212ec3b180d314221b9c21d877317c61efc2dc85cb0a0a329c04940d38fa627e425389ab13b6222c06f84d30286034c50585b713861584636857f1b0a17a2069c7630976150406f81d1032a17dc329831106260f647cf815301a6026c161811d0ff10ea63e987910f1e33a444685c707521b9c3df8be308772fbc48f43a98fa61e443c78ce91fe622343b9834114220ea464386ab1cde120466d43a98b8e2f8c39c87bf0dd63e8213bc0730fa6223450a804f01be07440ca843b13f22e642588d4d04ee305460989c31752282a13bc073009e1dcc2a087d3142a10ec4fc8763111a2e6425d80df031a134c5088427075225d46778c6d003b037c3e9819503a2353400e857f04ee12c44fc84d302861ee43fd85e90dfe02a42b08b0b088d09de2e181199cca247a00ec4b10fa627e43b189db1116150406f81d1032a134c0a18c770e2a194436b87b718da15fc2c2858d0bd20f647cf81531a3a158408c801d0d0a2e8c13b88fc99df1f4c50a888d087627e43b184bb0a82134c7f48cfa97331dcc5f18eba875327e44468a150ee6050c61a83c1063a3fa470187bd1d7633a42dc83a90a0910ee03987d313b622343b98341031a13fc2e38aef065e3af468983c9078225d46778ce9087615fc5cc409789ba1cac5d080969733150406f8b9899df1f4c5088c870d5612043618cdb9876282c664c6551385321e3e984ff13b6150406f8c870afe2e665cc8ba119912e662a080df173133260e8819507b2150404bc1d1032a025a643c4b10b8e150406f8c3b0d221094051848507d63e7c26f811509721482631c59508750af673e8520812f025c15e837c8877132c19785c7187615f42128dc903090eee290843b0849013e3ed80730a82321c0278959199227da027c07319b633bc02789510f962d24691807301be364c1dd894c809f01cc60d8cdb0f962d246918541009e2acc3b786e71b6e31241e585c305b2318c4fac6b718e5013e2a08073009e0c2c664896a809f1f2c5a48d230a8201cc06f81d1032a3e7c08f89cb133e27d402789b909563b3476e85951da62ad2766c6e30d6e1c546a6c2e107b133be0398cdb19de35326c9c6b7197f32fc3d44c6398c612ec76e4c638b72170c6318edc99df15040398f9f023e3b3266dc7d30a8227e4664895a990f01cc06f87cb0ee2171c66d8b4915de312416f83871dbe0f2c0e08cef0dda321c2d18595191d321e6438ab499df1f2c5a4838715de171c3b88c4905be150406f86f319de1a6c6c987a89dbf3b7c4ac4eff850e247276fc391148a24f21c3caef0b8e1dc462482df1a260cbc69183871c6a0f2c6ec81c1084a14843a584cb07f50e1e69187710b8e344c57784ff078a37cc2ca84cb070e15f2691c6c71f1d336e66d87d31429336e0398cdb171e16ce3b885c71a26150406f81d1032a1f4c4468f9f022a3b7c3a187910a42146c6748551138610942d98d2311f93b7e4ba830b1356276c5778db9065e1bac5088e35009e)) (q (ReplayFast.packedGroup 6 0x1f6c48345af8f2215f22c8c1f514f9163630f874c83f307d40fc83608b0f19fc79e458183d2309227ec7630836197431b44d984260a02040c48d01021b7a254c7d3123d120e1858311875a2e120dac54b0b8e131454d87711d7e05246898e11062230ec2f481b5084a12c47868b1087ef1b0c38c43d784c62dfc3a4864a87531af47b743578e8a1f0a1a3c32118890c462a58c68861b1a14117840518590a0e76b8fc084ef098c68f41cd8e92180c1fd41bf84460a320cacbd9065e108a0c9c78719c105f60f987de8293152c6984129842e372a08ec5870b02136430c4119976218b2071c25d040d034e08f89d880af08ac02b8e2e81932c5c17c80578016000c006882c806b334464886b71239007600e87cb0fa6286401a84a9128100d63e58193003b034c56a80d3003a015c01a83c118621f6c4b9404f87820f1c1e487e510d900d60278057003a017c01a80d317b60ca42a087310e5e1ef43dd87db025216e425d814317d60322069c01d1862013c02b801d01a6038c1e0832909a6183c3ad88e51cf5038e027801d0652134c069860f0eb61be401a87dd0506015a069c7d30fba013c06989fd0e9e280a069c01d00ae013c069874f01c60f04618896e81c7015c37c8035003a1f7414140d38fa6007402b80d307823e1a069c04f0e62015c3e9888d173212c400e832909a61d6c01a84bb00be150439787370286380c3de8e6f0b722fac7fc403582fa00d43ed89f6806b05f402787d313f21d3c4f9801d0fba27c4441873100ae2e6404a899f01ca0ca42a087cb0286301440d8c311996085c4b580350782328c0df401d809e07343ee804f003a0c3449b401d868e034c3b184bb00ae15040be804f0e621cbc399819509a6050c3e9801d01c61b9c3dc87bb0b720f1c08e80df0232219c49f88bd1732169c5128c790ac236f45fc41198e5e1cc437387b90b861d8c3a9888d173212c466681451a9a046438a411d8e5e1cc437387b90b721d8c399811d1af62ea420c8bf91259047639787310dce1ee42dc87630e661d4c6bd8ba908322fe44e140e394221d4c49d401d868e1be406987630976015c2a0817d009e1cc40ca87cb09a6050c32985f704ee3cdc5f083c70782007406f80e302921d4c4338929124a22f45cc85a7144a02543fd85b9023a2c1a0a4c0e301be015c02787630976150432985f704ee0f041e3817d17c23cdc3e986f90e621cbc0ca87cb09a6050c4d5888d12ea236c5cc80950292333408ec145023a07b616183d8829322345128d130ff62ba4782411d8bee194c3b184bb023a34dc3f987f90622213c3c187850ffe1b7c1fa863503e62aa200ec057009e034c3b184bb0a820d1c32985f704ee0f040be8be11e6e1cc42698143196a31b454f8ba90afe0fdc00e875310ce24b44928b99012a0d5c0e483d70ff616e43db8b07167a05240f688e086af32d42fb84bb032a05341ec811d05861fcc69b8cf5062100763b1804f0a82194c54f83f718da15fc5d48cb500ae12ec2fb827707820f1c0be8f370c62109c3e987dd0e621cbc0ca84d3028622344ba89c31732025400e88db0b22289418887fb199a1edc69b8b3d058623f41ec814903d90d1e02787d3087506c663c8b9881a705f402787d30579015e0be804f032a034c02b81b10fb633f20d8c347032a013c0be80d300ae06c46d3886b0fa60ea40a1832906ea0394602881b19962ea44a18a4d0412238c1e183c51c090d1e0be8c1b009e034c3e9819500ae06c46d3886b12b60ea40a1832906ea0394398872f0f762acc75d86d712ae2ea432985f7129218d4665824317a6238a0d8c04f02fa034c0d8805681a71f740ca80d3061b1d4c78f405782fa013c3e98057039b2f6c3a9835680af0af425d8c1b0a821cc439781950286015c3a983751246047c67381cd12761b9c6668c48839b047c4338b85068e2764629830b04862384496892517a62bd202bc4bb183615044ad811f11d2120c071805714221b9c66687b880af047c44689ab13b6222c2a08195170a0d1c4ec830d18a60c2c12887f512ea073457a805702a1120e08f854109a6050c62f85b918da15fc6dd87fa88773c8c679893e857b24d43a989f884ef1cc439787bd0f7616e436b872f0e6e1414654863483db33b413f824b1a6d05f613b8ad504ee013c0be854106ae2f6c3a7843b01ca1cd4398872f0b8e2bbc62486d705be120c2a881ed15360af47d084ad1d162f0a241cc050e563a9452642bd832a0af408a803f0382251c0498957012a120a21dc7db14110d5e3ed893c84ef0d5c3ee8277009e1f4c501874f13fa22144d180e50a821cc47a98ebd012a332c602881b042e00d448b839f17590d5e13b817d1ff909de3e9817d09fe013c398872f032a171c1978db90f7a0af436b86eb0382045401f8093012a0d5c4a3827708760f042418c3112e1120e072805f0a82194c1ee8ccb180a206c0a78217006910ee37580930a8213f47cf8d4a84ef171c398832f057a045439787bd1a2615041d483c11f0e1d3c7cf82768753256c3a7895486af150449f8f9f117a28942d38690857b1cd439782bc82fb013c3a98bdb009e1d4c3e98757141605f439a87310e5e3c7c2a0888d0b8e0cbc6dc8b991a26284436b86eb09621d842fb86530c66106429081151f3e236c0f38ae91e0a17ba13bcdb90dd6171c46a8887144a) (ReplayFast.packedGroup 6 0x1ff6006800b00061f2c43b4241931609043fe48d78b1e3042424c1051d290906539824112e10a161428ab4848309043ed8a0e84831f2c5098787048227fc48d884912760e7c36488d7146a30e44f441b19732079c0d84ad9847618b256bc22f1d952b0e0768b0300460cca417c129105d2af62aa8bde9533017470c41bf84b606fa549c4c50a9e13da53dc305070529ce1ca891a943b19fc57d4a1186362a62503c4ab0aae3cc20d4ca730a31069e08d814d034e06a450e484d839e21324f8c7710f75193609a85530b8e14643268424935303cc5f8484993163e2c3fec7d3142113a627d89a90829046626384e902311ec61b68315001e04b464e83628b7b0dbc18f825b1f522e922ddc36f025a0c840f18ba482bb1d542798cf915ce131c0ae452b976233e208cc7550e8e132408c83e68a131f2c3cf42cd8b2637ba090c7610cba106c28440518ce21d8c126841b0a5613f42dd86390b7a1ca42ff85fd1b0e0d34166812100a11b563b785b2824b04946858926824b263c5fd81250f621b523fdcb4f0e5630123d8c0e50fca1ff237ac20b060e0caa36ac983032a263448386d5019a310236ac7fb13121b143aa8125131e1bd4139839317a6082436a8b7907d610144c5897d137e1524029842f08362614262854b14f51b563aa84fb0e8e131c61d899c832b1f3c4c740d181a23e92092c98f0ff61ec4104821104161f3c37a889f0bae2bfc4c6819515ae262c32f86f5113e175c57f89070726257c3c0830500be0634437897912fa1f1436a89850a62106c3f280b901de1f8c25d8f7717ba2014424872d035e04942fe8b43049a1b7c31c4195920e26244c686c516f21cc456b819517f9238e2938fec8f5f1dcc3d747fb84261ec63d88bd28deb0e942d089828dab1f1473689908cfb019c33e82908d67019c2a7836f0ef204d46f48aab152605aa2c8c6831ec11266266812f0a3901460288a7f0ff212643f1804b08610f7e6fd8dfc87b7130c26083df07b606aa294c34d069206b40934441800e08a467b43ff8f1e38943dd434f8e5e2eea143c40707fe3b420c3c78f1a59038e7b586831e862c9c11183e480871e7c6318043030e167c3a8855709ee1cf427a83ff0e96317c51a869b0f761ee42e5869f1ade0a1c203840507d6132456e8a7901c60e441ce834f14720f2c04582db1216081c10483370a5224dc220843718fa1fea294c3eb158610d457588e2869f155c27a840709ee13243a58add078e0d3c19b86b310590d3e2ab84f5080e13dc264873d0e960cfc7158f8d0b22242a071c5570b3e2b743a884f70e7a132427a8405080e0ffc3a58c5f146a1a6c1a7869f0aae167c27a84051ade0a1c20383eb0ea213dc264874b15ba038a1a7c651189e281c63e864707ca097447b8663069d038e48086ab1232186c30a82091d3e17dc41680e31235061e2ab879f0b3e010c27a83ff0ea213dc3a58c5f080e10141f584c915ba318c50b8a0d1082061c3318b6d1282373c6e688ff0412248415083cf0d520b7412e86f4830f155c3a880430b3e13dc3a584f50f3e0ffc7598c5e80872b643cf8c630daa010c4a080cd0a5105763668c64809f10146c7862c8087167c3a88557146a0a1c027810114ca0e840c38c65157a2b6c25189f11af207a40ae8445089a010c213863d15ea1eea0c3cc7903c207a40c38bb298f317cc2f684ad15022ece5d9886315e92ece34d87bb0e7e2eca63bc90111762e4c482404f98ee155c51a82870b3e1d441ba8773009e28f463c4c779d8a155c51a82870b3e1d44066890118ee0cb41818902850f167c3a882870d7e31925f5cbeb120d31e651a859f0ea2155c3de87bb0b961a6c6328abd15b6128c0f5808701523284226863d088931de3b9804f074228f45708c9f0f79013e3b980cd0aae06742f98ee1095a319434d87bb17c6013c4334ad998c62b62634c7470c1602b256cc39b0b611b562cf8557098e26b43a88e8f08c6115c0668c630f3e28d436a839b072a0e7c56c85c31a8221ec6f8811103c2061256ccad91281318e2cf85570f3e1d4451a8d230d6e318c632c4650026002400883e307ce13ca631c5570f3e167c2558a350d9217a42e1892098bf1d446b784f70e7a0fea629c32b06660c1406e8c459ee6257a175c2eb04fd30ee36886bd191530963dd82d90d5130563c0872c98271b9c71c4c018b72293a5f5c6bf1ee1143e287842297a7291c4af4bad8b8e344a5bfcf5912bd2dee3308f928edb02ac04384af1c11142608f876d1ae63a0c28447958f2a3efa59bcb3711392d461568206967b1dd4262874d06323ee259bc395112d2c6e3b98cac962f0c2c1a4837d04863cea36cc6d91f792c463c88b1a961b170c6244b0b8ee60d845e98be295d31d3c3a087430f12337c75086cd09f627f43164a9581be05ca526cc730a3e07dc513c38505b20aa2512c76f1d51280636886bd002127f64fe80cd04120ccc49349fd805a03ec43b8225120d27d62a58d7893e31cf439789d98b3e13ca4e7c25b1e05268e3408f7892af1dcc33d8b0c928719ec5e649379cae05aa474c2611de5238e10487fb92322aa448d4739845220b2348c23d0d2119061ce86408d670f1c1a882070d3e0ab2352c4fb093a3b1c3a6469184520f9a320c3990c3f12a448345cf862a0dac72c45b7965208a411e83e48b671e3c6b845b1923a))) (q (q (ReplayFast.packedGroup 6 0xc7d74ad380063ee2553c003162112560018494954b000c7184a8b80062a9a485c003121529d60018f0894c7000c75e47d580061f524d0c0031341029e00180a694b3000c69d48878006221a4fac0031a7125860018d56918f000c5d741838006060a1f1c00307c50fa600183e888bf000c22f43e780060f9a43ec00314b121460018aa49007000c5f1466f80062bd22d5c00315a514be0018c2a89df000c40144618006298a22ac0031515024e0018092866b1d442cf89f48363153428b414981ba33aa086c00310fa2cd43b98cb881ef1f4c45180158006118400e885d0f961d442d580150fba3bf200ac003003a21743a8884102860f9c1f4833512160de453a866f019a005407b877110fa231c428852f10a50056001887f003a21740a480cd10820f9c1f4845508be11844b38ddd002a214408881d10eb2029c337877110fa214c6378b18802b21fc00e885d0006043442a846108aa117c4b38397114616846ee80cd07ce0fa4196830310fa19bc27781b10f9e00520a4c0cd10820c040a48da312c1052643f8877003a217418080cd164a0f9439f887f003a21740a48853060204441888b34964b04344b0c32d10a90cd600189610f0e115422f84610b5621dc00e885d12162c9419a8f56964b1dcc3b8887d0906214a2d5c8550f3221dc00e885d0b562c94001879910aa21dc00e885d0b560f9c1f487cb108219bc522887c8b57000c23080cd01ba16ac48547a38d0a12bc3d149d98cf61a2c131864a8faf000c43f83e307ce148c2a08be910ba1d444ec464d97421e72120c7d7048118c6318864c8f6318c43d842058c6208123b6c6310ed92db660982409287250c12048e991d2090259ecb3d04811b5636a82408cfb19f412045b78b6e09024abc9570481293652682408b6716cc1204a25944a09025b0c63119410eee31883ba87af0f5c120427784ee09020ecc1d904812d3e6f0824096533f341204b1f963e090234ec6310d392c466a18240827f04fc1204b0d9c8a0902565cacb0481125624a8240960718c47c04aff9e56090223dc47b0481138e271824095772aec1204aeb9a52090247dc8fb048109a61348240946728cc12046f18de20902252c4a504812b6e62c8240905718c4415450d8a1a0902566c6311ac1205640a8240956736ac1204845908a0902539cf1d0481147e28f824094a32b341204a379d920902510cd890481284e5758240939327241204a0f97f209024ffcee304811f563ea8240865f0cbc12049e98c623a624dfcead048126064c0824093433b04120498b8c62397a4b8ce970481100e201824085470a8c120493b97aa090248dce0104812336466824091232684120488d8c6235aa444cdc50481221e51b8240910b3704120488396f20902439cab3048121c666c824090db36dc120486b97b20902433ccab0481218e67f824090bf343c120485996c209023f3cc7304811dde31889be8eeb2f2c120476f979a090237bcb2904810986130824084bb0974120426784ce0902210c42104811ba637482408c7f18fc12046ed8dda0902370c6e104811826304824084c7098c120463d8c7a0902379c76f04811b9e3ba82408cf719ec12046778cee0902344c6310d111a2e3bb82408ceb19d412046798cf20902343c63110e509be318826e84db18c413646738c621bca138c63104e1193e32782408c93192412046478c8e0902325c64b0481191632282408c771b9c120460d8c760902303c63114a11806318860c88cb181c12044278c020902212c631084d066631886f6811718c434340898c62109201fca21048100363398240801718c43454003923621c401f84650f120034001800b0f961f6c420888910b21adc43387530f5100fe23287890006002c00687e710a200fc1a0808b01120664442859f10ba21dc3e587db1082222437186b7181a219c1cd839107960aa47c187ba88cb0034001800b10be24ec2ca85a308c9217e448885f12e2222242fc7870fce00fc1a0808b01120034001800b10ee1f74442885910ce1d4c691839108ca06141e585c31c061cf42be48598006002c00687e710a221dc3ee8885007e1e1c41686c9146a303442e47fd8a8204823f3c86310e21f4c1cf888c8faf1dbc3738b10850b09ec04d827c8107014c62840438ee2367a020c2390c061f5a01fc86b007e1dcc448403f801a000c005803f118e1f7443b403f923621b41bc886b01160224020803f00861d143c383d106d1010e006800b0006010c42e886b008200fc43b801d10b234f4006800b0006010c42e886b12361ff443b801d10b22104436808310ce0c1414287370e9e2e9444387e710bd0a16433800d0016000c021885d10d6246c4b888890ffa21dc00e8859108221b41bc80831a460a145d2885f1316119435b8bad0f52220c2bf85a7182221424c5c595161a3f7c3d486e7110e1aac6528240850b348c4c5800b0e921d2c14284650b2a170c58685af0f52196c38081e50bdd0a1637186b71a261aa43d482850562176c607498b9c061eec371846492e31f6c4384043801a000c00580431277231c0ccc7dd10e1010e48d875110da0de400680030016167c43b87cb0fb621043cf804311122ad46ad8d230d6e105423284b50b86380c26385af0332196a48dc8710fa62232436c86b0112020c045886d007e010477c88919122) (ReplayFast.packedGroup 6 0x3da236ac4c50daa109c40b404b8096276c3e9897e8dfb12ac13085c10842221414384428cc315ac2b984f28c9313146a245b7894e155c2ed44958cea09842db84050dee12542248443046608f40838e528c2f19d42138afa8be7177405885da8bdf1dc42ac8d12859b113c2ed84ab0d821c042fc873d0f71012e02582cd0bdd09062558718809709044d9804b0bdf17bc4974241848225fa2f8c55914d517be1cd890e8bdb15643dc45eb8ed63b52090c5330241094e3b48bfa8107198404140398072094a141c457050502b613080ac8bd31da46d745e78aaa26ea105c261041517963408c228bc7156c5e045d7889e3ac22afc5d70abd15962eb85648ac7175c2b144b38bae12ca25bc5d7096d174e2eb85d28ba3175c2e842fb8be20bea2f0c5eb05f5177e2f782fa8bbb17b417d45db8bd20bea2ecc5f305f507a60f482fa83bf077c17d41e183c20bea2e0c5c105f5165e2cb82fa8b2b165417d45938b260bea2e5c5e505f517262f082fa8a97152c17d45538aa60bea2a8c55105f515762ae82fa8b8f177c17d45c58bc60bea2e1c5e705f512c625882fa895b12b417d44ab89560bea2d3c5dd05f516962ed82fa8b47172417d45a18b960bea2cfc5c505f516762e182fa8ab3171c17d44a7894e0bea2abc59d05f5140e2d282fa8947168c17d448d89460bea245c5a105f507960f282fa83cf079c17d44898b4e0bea243c5d905f511862ac82fa889f167c17d42618aae0bea120ca3505f61f2c3ed89df13ae288412086b70d8e09821c3c6e116410cbe3338213065d0cd635d8afa865f1ea4355861684eb1d3c366886684c3004c00880091039082e3a187890f1602b20dac6e70842192a025c97f0fb628d417d804b11da10a416689d70cf6281c4ef863b146225fc0da84230ede19243a0826110da024a0dac7d5036a232c453404b88520b34244848700be19c45fe88a714f210c4215804b07d6082c4e383ef1e6e274c13a82fb17f221c45804275859a09d443889d70f8e0b3437389df1692171c5778c4907560b7c40a8115026a251c4a54275859a11844ef8275148e25943c9897f065e2f6a13ac5c70aa60b3402f820904f209d419a887d022a04d45de894a866b109c24684870e6a1d0c316832f0d561bf44eb420b80be0fac4cb844f10f2122c24484d3066a277c51a82fb0ab20e1c281872b09860cac109820b18250cd602f8461066a1f2417d43358ea2122c2448559066a167c4e58f3f09e529e6243848917fa229c21482cd0a46150c298853d05f6272c4e386e7098a0e1c4ef84610ea2167c53c8a651d1e033440e8aff0fca25921c3c2cd139613142e3887d026a272c26286e70b8e21f4099838713ae09045d68df31c2233725fec67117f9304e6b283fc97f31f444ed4b018fb2275a465c01d138d0e1e3ed897e859b0b342fb89d3070e25fa166c05f059a274c3298bf8859b017c16689d70cb22fe2166c8cb11da017c5fc865d059a26ca230c7c513b50b3634083291602118445382cd138e00744bf4b0185f628d63ee897e88c31a042ae80670956112c212846113be281e3e5897e88c312ac58084611bb10b363aa82cd080a281c2ab859d1af21092166c755080a281c2ab8b15084a13147258e890599232e02f865f17f118c633f8bf515f50e1e3ed89d70fa61f743e589db05f6277c3c3874f03261b042d38a350afe232c4e3801d1822229c4e58631070d2ff62a48d0097f714c46d74bf9891212343194ae9941625d45c388fc905f1e2c3c48ed715d1013e301804e88a320bc2284bf5880a156c22a4b898e5e365a326c6ab0c990bee5c482fa97e30bdc178809297d30dbc5f1c12d15c12f7e3428e0697b30abc15c44538642114a5eac31506d60cfa5bec30b18292b5630a85f50bee250a558c2d104d5281618e8b1a902f205c76b4a038c0a0fa226ac4d50f3927c6006842714492796213874c87bf04c41ef45b78b6e03ec24a415982b234f24ddc4210931261e3a3862c92db1dcc3d849538d82220a48bc36d062a3eaa47ac54f1e5d234e31d87b885f7280c17d8c9a915b19ec32440ad8ea23bf405646b38e7608041b0450d8f12119437086a881c7156c07142fb85f6261a0e7c153029e073c5cf44af8c121a2c18f874c88731acc0448de885f7279450189f115aa10e448b88f505f60e544b683051efa28143c386f30c763904719850d19310bee3e589170ea228143c38ab5073e390477e88d30dc6254c3b98e3314c60bec38a84af137602246f488ad15622df45e6c0dd16a5254e4a9891693e327945018ad5179a245c1ca839f11a60be4364875112da307c3d58787156a390477e85a9181e1b8c3888685011212cc043808517b227c45ea4bd99c6617443b983cb0f7d27c64f88de914712f565c988ac979b280c56a89170d922fd45e5c78717771bcc31d867b17431eec3dc87111dd6071433782d310060f2a5ccc74f0d762ad233ec36f04c619f24f2ca0313ca245c5d08b98976707745d7c13101252e861ca8a0292a70e544a94b9992da1f94075839f11a5254e4a98cb318390f8606c80ed07c12de60838a92854b0c8c1528fe682331314373874c8007000c08c469180061a4259ec00316790a1e0018286966b000c7614b0b80062c2a594c0031f61038e00180e2964b000c7ab4b1980063eda0bcc00302f12c460018b2895eb)) (q (ReplayFast.packedGroup 6 0x28fa067c245039e272c067815103960922026c04d05d5281e25581e50aba17624aec3ab1839211e06e858f17e504be0978b708df71a0c55646338fba113a040c41b0bee0fbc7bb8bdd16b218cc32a809d085606bc165868f0df6020240fc685095611323b7cabd026a160455144678b1e02ea17ac467017509c6119875706e2001c02e8a99122e0a4417a827088cf1f4c4c84137825a03c40f1813701250086011802106650a263ab83710edd04be3ee87d31432119c47f812f051228346ad86c10d0215fc251844f1d5e16544f780eb1c92180c50342898fba1f4c50c828913de24841cf88dd072a3f4a144c79f0ea2113c70787a8825f119c47f87d314321e7c3ee8523025e248417c86c90482271429e853113de27ec22784c50bf104be291846711fe1f4c50c87dd0e9e356c340857f0946113c757859513de3044724801d0a7a27ec5eb8e77116e271411184ab00ce18bc42080c9051204bc0f0816c88cf1f4c50c879f0fba119c291895d103e27bc3a8844f0f521b1c35b8c431c91207e40f8847141a1f743e98a1908ce257453c88b7192e149c50f8d1b03ca375c46e4a1f8fa628643ee8dd71d5d211e3ee87d31432119c423895d8412084c5068d5b0946113c2ca89ef1c9214f43018dbf1389119e3ee87d31432119c1098a0d1ab615fc2278eaf178a27ba233c7dd0fa6286440f8467141a211e6ad844f1d5e375c4f744678fa628643cf87dd143e119c3558dd71575207e3ee87d314322eb45a5895d14f222dc3cf88470d1628341098b8712ee0c742338dd713de118440f44678fa6119a40fc751089e207c3d48a65098e1b1c35b8b24975b197c333884714192d2e3e98a190f3e1f7449086c9073e23746068abb93de23ee3a8844f0f51211e3cf874f1ab600340ec844f0b2a23ec72484ab070d02665b989331812253a00ac969002a02645fd4479934204b455d40998fba02643e989ec81332dcc4998305175a2dcc49986f30c761e1c23c87b911e215644ff8d48802b244c5a587cb13de1f4c4f687870fba2fec17c86c901321dcc00a871506a71eec2588802802b27bc3b986c905f2090404489b70f0e2dcc499805f0dae1bac3718bc71ab62ad44f387350bee211c5628c1513c6298c5888559077602142ef8dc9026a0d4c1ad80a91152273c5ce8014982b19746b3409997f61f4c4f686c916961f7417c8241136e19743e589ef0f0e2dcc499805f01321b5c37586e3178e356c55a89e70e5e1cd42fb8847182a15646b389e2982b1ef471a85de908f129c258892b012616742be81bd0f7902665fd87d313da1b245a587dd05f21f2c4f7878712d22dcc49983050e2a129c04c8ab50e661cbc3dc87bb0b3a168449588470795026617c86c90e2a2dcc49985a501320caa5a5c7cb13de1f4c4f687870fba2fec5b9896911e233940c68c150d82064c5e386030dc60e8435482b10d6a16945a58b83129d30564b488f116e6338a609c6e31a26168459e4bfb8fb627aa5fcc1e7012511ce31284730e1d2c062ce88d288f319ec3c3887311a621b42ce8b01019211e25e3c595094624aa5e0c3151e352ef616982cf1f06061a5b9cb7312252eb63e589ee97471ba431d83d0973f0f242d087bc968f0be45a34b998ab2145a5cbc63b15652dce7ee87d313052d5e08f8a5c967b14bc38a494792963382228c68b08a11d9e255844a88f3129c258809312561b9435b8710886312c417d4123810e12ca04dc4b10e29026617c87110d02279c34289b71566022438a84970ca208244cd87bf075611e44f1853108362d2c4a78b3d024222a4215843106e2008c4998303128e048c3b3809b01320f625a5c7bf0ee6200c3dc8d1317de1e4449544798f7e1c543b88f130f72344c495874317de11e429082b903820b640494b3d8a62106c5ac82431aee0a2a120c68504812c463b885590f792c062d087b715ff032438b4afb8f96260a577c595094623b2547c75d00be1d8c547894113f607a418a836d026a2a8a1efc08507bd2a3e02f8763128227ec2a98a8e8ba715dc2e94a8f96e60c541b68b39026a3cbc6fd80f3134d29fe3aa8e771ddd1bf62638593135906c626286e7084206c433c86fc94f32d2c5c98bc6946b0c54345874c91a71bcc4694a3196222cf2514c94b0e9e3a4c2278b9907f5288652587ee940f2d5c6e14451825a34f2025c04b08a1073e02581ce87c3012c1f04051809601421edc04b07b50476025811c93bf012c6ce4837809620da30cc04b0c3117ae02585ea93b7012c64a4249809609224ebc04b1a6d200602588009017012c40549d3809629fa3f0c04b0fc11ffe02587fe906b012c41a47f380961fca3fcc04b0ff11fde02587f69397012c64047ef80961fba10dc04b0435271e0258ba29377012c5cf476780961d9a4d9c1f504d9265e25385d892cb0c144b2497f86560c14199896592d203ac460494b905e252c3c68509124e260c4af83051e4d252e3cf839b125f1f2c483482f8f3e1f2c417490f8f161e243a1802d001216a427d48ed8f96322a465c729068618da453cc6d153e16241f5855d0fab12b4222457b8e061f522bac04d029e054c08a809f172e0d922b9c5730ae915e62bc857b0e9921e63408a2890cf225c00e8906873303fc1cc8d0b003a225a40ec5590aa6145a40bc233151d205627785da8fab16843df476f8466) (ReplayFast.packedGroup 6 0x22c03382bb126a2f044e78f01062a0dbc1cd89f90b5e2e943e881e913950aee3ec805b0df2030c0458067092216bc1b7855d088a12b45d28301065a0cac06682091bbe0aea061c5af0f5626141b782d105e22e94042806107ae24544e782f71c460a54429822b01850f5e2d78ba500c20dbc22442f186de0c8418f88530b9e0c8418f8853062a24d416884230b5e1dcc4c2836f10060f5c48a8c9f05e201bc34742d185a2159e4fb87db1309112613187af05250b462d7836f05a22e9458587a3084a098a168c0670b5e0dbc3a483010e6e1d2c18a8321063e255c49a8853084a35b422487a313c615741958de70412234414a829105a201ba02dc05b130a16bc3b9806708f2109454583bd8fba15720bfca471269016e2d7877306de016c007831f04b60b2c71d8f031229016e2118b0d0b5e1eac4c2805b10a60a24061c0c31269016e02d85af0ace24d411a805d08462c344c2836f07a223440bf806f86de2eca02dc05d08462c341b7808700b617c44688b35077a078c0b78423161a17c4468806f010e2cd411a805d0b5e0dbc2af87af052a269434085c717ca1a8a3d7c2f71229016e2b3893508462c342d789851086103c02d868f87a22342059ce1b016638722f8c567126a16bc1e889848b9f388c48a45af930a1f2c4fd43d181120f44260c7dd0873154c2f843d1993a10e43d580c3065a033407589e3065608243ee82cb06de11846ef83d088731d841b783010e520c144b58b1b04861ebc31a43d18596118415d42cb80ba0184260885285770dbc0b781e9012605fe282891480731d8468a8d730a0e0b2c01c872b1b5103be165803881cf0efc04940c3840a32743b0836f028609cc05b8321025a030c5d2888f135e16bc0bf89770fca291c073801f11ba0aec4fd85310b7a07cc3ef808101dd0aee190836f1672133412f813681cf26bc447812d064202dc1b7834104e603ac07389ef08722a244fd85bd048607cc1af8039037a0aec1e845bd89fa2d642ff87de82ff0c840bf45af935e223c05b80cd01ea03c44f788dd0a7a16ba0bfcadf02fe024c06583bf0e7a0d8a061c12d040a0dbc03080c312422f8c2de81650fba07a22dec0cd065a0c1448240c380c204b405b836f04e6030c44789af0b0205940b680cd01ea03c429189ef11ba16be6eb832d1586375418387de81870bdc030812d06de2f8c3ee87db03d225cc0b2816d0962033407a80bf0186148c05a8c0f002a01d45e180110afe16742d7420586de25f41028321025a24342de892d0f961f743e987db025e270c4e08773174a1b243c382f909620d8c38a87b70c2505fe0bf8adf012516f6096832106de03cc115839b1ed2270c397873508a60d8c065825f037a024c0308ca68acf040c3ab85ce8a0b0bc478344c1863e2e92102c97d040a10b63ed89c086b31d642e7420592fa288c102882719420abe18f85bd05fa2e92102ca2312fa10b449686f904e629245438681194225f41b7805d121a0be4145825f0ec232745818c4d1372090c2fb86350dae09cc58389b7020a08140b587dd08c1081608289b90dae24343b980170bee264c43a811502620d641ad809300e200cc1f5840d1b9a1854347820f0d560ae410282af0b72141426185670982086c00485d113861e3c47d4567932621d42b385730ea2086c4e142af8ee61f0c595878f055d2c1e12f8c49022a0d6c6c58b0698930dbc6244c4d86de10e409a89b71893077457088c91872258a581c05d06de148c62489b9160610e42ac8539136d312629185270a5a26dc0828ddf189205ba511cc87190110b65118a4919460c5437c8273150e17dc4be836f189a040c3e5882705ea096c3b9842c989b0c544be8c9d0ec20dbc19f872f0e621d643a9842d136e1f2c4e1824305ea2e946538115026a0d6c4dc8cd5189a18d2653c36f02ca1f440f44ca3862a25f40308ba519431f2c4e2422184b608841484c819902209a524c36f1492243464f882704b6087c1464c9f80ba388264ec36f0ca2196432e8653138226f464e8ad112193276030805d1932209c1908ba5138a1f2c4be4c9b84be024a64cc36f063e096c1118c4b037e0b3c06482f9026238ec1af872f077e39dc1564c958962022a648c22d1201321e10f890c990308b4486484381ea041442946dd927a1a0449c417588361da468a85e909fa18e40d787210dba0dfc3f98175108531f6033855d02d931e6298841b0cba31ce3b08d1498df15ac2e84c6393da04144514c5f805e27d262cc7c7124131462a584c50ee22e62627c1e903c2024a60fc4c907cd2d263e58b4896231dc42a98b110f7217cc60f85dc989307a40494c438b3a00d261bc4ad012525ce5ed8efb186e25cc06687cb17b61e7c3ee88d901d627ac6b78c41806a23ea61bc9730fba30dc46c80eb01ba27ac23088b2986f3bec5ed4c2b8e5e308e3dc87bd183f200c33782df1c6925ce5ed891d072a1f944b94bfb8ab22f5c4018b1097af07a425682fa978b14f45e142ef88c20bbc24785da975b06dc0494b718bbe17742558560969717542ef4abb88c21772556c26114f312ac2ec4a3f88ae129c2ef81c50ba9287e230844f14c9272e2ae8c3692ff12ac38747f7841225fa209c3b3131d049609288c285df156c4d642eb931a2624579874f110509263fb82ee848b129c20941cf86363bb20e5c21101c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c5f881e9025a0a5442a82631c4601c40df80b480f71f2c4a087730fba0dbc5d288030e8a0c8418f87bb0f7a21542d0805d0126097c0bf407986de01e408280f510aa01ec0ba8131052506fe2568c9482eb01ec03c810501ea21543ee846106de05b40f0829280f701e408280f510aa0c7c0308ba5012101e63ee846106de01e4030807b012604c40f0816880f701e402e80670fba1184019836f04be240403d88550992114c3978e2c80f702345f8825f063e087c14d82071f6a34ba03cc7dd08c20dbc0b58ddf025a0af4648836f0fba11846ef816f03d2024c282890080671f741b7807b00ba08d40ba893308c204145878fb302de00cc2638e9d0aae122c0f480090d7a01e20bac175007e149c0f1417582ea00fc03d805d08f21da43ee892906de06fc3288683125a106c29882d11266077425d87cd034607840b280cd1eee1b6416542d188c204140b541dd82ea06fc341892d007e14c403d805d08f2106c32887690fba24a41b7893309761f340ee89411eee1b640d782cb019a05940f488031d6d0b2e3f68caf05771ffc41e41bf80f600140df82cb00f6017411a836f0522097c0ba86f908f21f7404281e102ca00bc31487cd16c225042d082ba82eb01ec11a805d000a183c3ee836f127a1b740df82d1026207840b2802f012218a41e4857a80f71f2c03d40c380ce15743b3407b8fba219401f836f12821dcc1aa824304b6098c42a8321025a2fa455f8ba506c6249404a806103d204fc06183ab18fa148c230818d125a327449984bb02ea24f425880c915a20d5c03d80b482eb106c3b18da502e90d5e307893d0dba03241fb43558fba0dbc4a08773007e114c42a831f1556088c30283551c522e9458d8c4b0d0601840f48295055a1a7c49684590a62078c4998461093a267434a816e86ab0dbc18f82231bee2e920dfc36f153206fc42a42d186de032464c8a9910a90b2e5f88900857b0a4c42a42bb8ee6200c1ab8ba4852b04c4096836f00c22e744e788548527273c48041e3826204b408a803f09fe0dbc0ee80670d0611e4567842510aa08d40598c9b052107763b184ff084624b46cc8b0c82ff0b54648828a823b194c6354033881e08d401940af86f61c941c040918f96250201fc0af012200fc3bc813506de154c08e8df91672097c131813f1546024c63e81c5011229aa09fc061026f07a40b6411d807e154c0488779026a0dbc6fd8b4d03d20d545514091807e1de409a836f01221d2c05785531bf2146c6fd85a303d23ada057c7dd007e0dbc3bc8135155604fc493811d026e21dc07e802f020a230c4c180af12fa05fc2a981dd0fa20244498898f0e921cdc5b1898915ae0e820eec03f023a0dbc3bc8135155604dc43b817f0aa600b43e8898f03ba26241b787c90fb226444c68af314aa200a0eec03f02fe154c08e836f0ef204d4555813710ee04144c1813f124e02bc4be80fd16c6230a0bfc03f06de1de409a8aab026e21dc057897d023a04144c180fd11860174066816d02fe2d340db825f04c6024c04481e916ce14dc2c48e7e82ff04d41b7809114e61d2c0448b66815f0474017802d00ba04d41b78abd0aaa05fc4c48e1b0d06164442880af089a3adc3858477096e07820bfc36f00ba2af408e802f1302155409f8927005a017c09a85f702fe02441af874b04862d9c20c8f1482ff01741b78b4d10a206dc121825f052a024c32880b11eb6111209bc03f027e249c02f8779026a0dbc1908b75099a0d1c1218263026e019c55e85550ede2a8c42884991d3602c420c8f190d060a5422686230b1904de01f813f124e047407a898301e2230c1b78b7504c6097c3bc8347099a033409a897d01122d9c29085230aa607142c480930fa2263c5b1898909ba1cac19887d9041226345798a54823b0dbc3bc81351556047443b832116ea0d1c797825f04c615540448136823b04fc493886f0ef204d41b7801700ba05940b585230aa615542a7897d130605fc043808d04be2a8c75b830105a60a2c1498209046a19444c483ef139a0cc406c811c82ff04d41b7805d02d6153c4c1855512fa04fc2a9892703ba230c0bf89a116bd05fe1b7813503ba230c0f1831d0e9601740b5854f130604fc49380eb0aaa154c0b28779011214840dc84ef0126028c15d817f06bd0aee2c0836f06aa2e7451e41e3826a0dbc02e816b0a9e260c09f892701d615542a981650ef22ce40488aa310a216040518ae102ff05fc11a803307d62a420bfc95f060a0cc41048033120e0aec208413f86de1de409a8aab062a04fc69e8af91abe097c79785530aaa022409b887700b62aba09bc36f1e5e154c09a84cd026e032c6e481bd0aee174c5708188818722f463381e2807f00fc18f825b05a2245202dc7531cb500fe061805b0b5e1dcc1b78915007e0c845f18453174a25ac03082f7057a0aec104822b02fd0af600284151bd6105a15dc45908fa01d45ec403f81862ca448a85af0596159c1b782f9007e2f7c15e40c381860aec4fb867b0d0a245415ec5af07ae26143ee87d313f20af41e88ef687af087c15742bd8b5e0dbc49a82bd062a2e9472d806103d226a442942f18eb22f5215dc9150b5e1dcc1b782bb04c6114c1688749063e23a44298b9d1006024c0988a7285a316bc1b7877308a60b2c5d28e3b173a273c42942bb8df2030c02d85af06de) (ReplayFast.packedGroup 6 0x98c0df4221862a0dac44b80fb021e03dc12d81bf8f961f6c4908b0b1239059630286fa815712ac1308495084a3cc2045c9010ab600f4254805b91be0e4405540279202241c433836d004e1f2c4908bc100b6022c3ee855d0175022e48384d30f9624843b988671a7a045418a836d16722454229861f197a1d4c5e0805b078e2edc401808b04d2162466a855d0b722f5a045c31506da2ce448a827304620cfc33e80cd084a229a02dc61f120e1f2c490890710ce1dcc5a4831506da0d8c08a8fcf122a33542dc87bc804f240402d88df10ce241c3e5892102ca022c19e87d3004d059648087530951022e48387cb1242219c1b68315067e3bc47b48399105a22ec0458915026a28cc04484c081173bc47b4882d067e0334486853d097631b426f858f07d63d2c1f7891f19f21f6c65d405b921a219c1b684d3062a241c139803f09fe108c3e589210c3e38a45d287990ea6016c0308f3302ca3da4416825b04420abc0df808b18960aac156416586da08c419e8f47025a157c627816486bb1f4c48342ab92421dcc01f876309fe14f4269831510c2118c3c782ab0cba020448c860305121d5c71b42ab84c6284a134c753062a244c433836d120e1e6446f8c6d019a0cfc3e58027124102fe483857f0fba122460b4029895e1a2c1ad80bf1176113c2d48599190a11943788a3506020c8418e8901105a24145c584f907d6101c2078029121a24643328b931b9e225c46f88870fb2247205fc4af06b61a2c27b84f315a63a3c62f882d0de203d405e80bf112e31dc13482ab136224bc490435b8b5a2c621abc74f13c90d5627a83eb15510b4635d8f96857b1ea410185950946321214ac5990f16131c2fc42038f4e1e2423186f30a3e1bb43f387b9038a289c101800f0eea07f4509851118de113c26840ab81560a4e3e58920815709cc05586410f320e9a11fc46d0f3903160628ae08453152c53b404b8d5a1abc02542059d1e3b3c27b41898992190418a87590ee61e1c1c8874d0c0e118c0c48a1106b60ffa0ddc1bb0af9078e2a58a3083bb15e42be41cf8d0a030a0dfc60914262d4202cc55b080e364402c41758f0e1dcc3a9839b062a0db419f83410466245c114810d12da04b421380b5146a073c26484cf02062ad4526801104ea157c25141038d9a1aec00840b18b3a16542ef4027841202ac3b9836d062a244c48f8b49020624640138b3906c20d9448a8803022a1f743ed81e91fae12c466a85b911a60bec64b855d1219009e4898b49020624643338a5304121dcc12181f5047e009c72e8fd70162354c4d940b18ee60db418a8adb10e618ec469835b016a05940ba88510162183438b4175862a28d42b9850b09a1040e3b9817512da109c0e789ff02fd02ae3b9836d062a041c3ac833f015608e40ba891f12da132428489e4815702ac1b6831500f63ccc3ac8107067e23d43208773037e040c11b81a3025a284426480b50312156c22b85711c7d040e0fa891f047e1e1c08180311aa612d44d985d111a506fe0bf839b17b502ae1b6831500f61d64083833f11ea1dcc1b0845310060f1c0ba80ab02fe068e1cd8e6882ff1f6c48e40ab8eb2041c19f80ab027e1d043a3860907d235b45948237122213ec271891e82eb245c11c87388157041c3ee846103d212c40b782fb176e02ac3db86890e2d04fe512863b0cf204de211864e8207118450f844f165213d2079c093176e07a43ea816d08323e6a05dc35b05b6024c5db8136816b0db418a8f2c80f71f2c1b68bc10262023418a807b13de041c3ac833f016a06dc45883bd02d102d61af836313661a2a03dc36d178204c4046831500f63f3c1af836313f61cbc34589b3067e033407f8c6d08ce237203dc36d178201ec3e880ba80f70db45e083bf12ee07140db8131062a2a3c03d8b391a7a27ec397868b016a15740b480cd18da15fc2ee40b58a4e12ec4d7888f034627144588253019a3db465782cb0b7e137c0f887830bfa20fc1f88d3280f70db45e081b7016a01ec098831501e628cc4208f6d1bf615744588753172903ce1ae8243151e07140db88ff135e04c40d18085011a09b400380f3138a0f7c036853d0aa605944fd80cd09fa106c25d8d7b0bfa0b2a079c55d0a3605a40b689fb019a011429384bb01e502d603d836d178204c404283150e8e1cd425c873d1c762a8c1b18243038a1f2c47f80b5077a37ec0b4816d134e0f9c0668107008a099c0fa89ef0cbe1f74079852713f629ac20c8437087a18ac6498a0c81e7197c13f84dd05d215fc50b84ab0bc102d61b68bc102620c5439e8363038a02145518e3b09721cd43a389c507be22c429180cd020603fc2728f6d11ba27bc13381f509be0fac1f78a0d09ba31fc316857f0b12002c38485de80f70db40988085062a0014079807b02ca05a41de806c80f702140d986a68073018402e806700be00fc1b787ab0ee62e94401807908a61cdc3a589f506be3274102811502ae056c298841b09f22f7401c407984c61a2c01f84ff06de2e94401874906be23a45d7403980be00fc1b7834104e6266c4f78773174a200c047831f06be25a442e81150fca005c05c803880e300fc63c820480670dbc3ee803300f6240403c8071027d01e603d89010fba07a4030803300f200fc49984bb12720dbc291855d125a01c40b280cd174d01c6030836f010a)) (q (ReplayFast.packedGroup 6 0x20b46c18df1122a16e408f8a4e813b001c48187651212218437987710cba245408f841b1b42093c12881a70a0e053c04e84c300922882063c40f0eaa2a84063818303ea1bca0c1c007120605fc44b87551542152c48a8791098e16742be82290306241418581fe84531d540bf88970c0a1a9418081ff800e240c5c283ab0f79031e3c884c7081e0fac3aa800702fe088421485630b9a1dc42be8d9f0832022436a80c7105a07fc4f8891d0cd6393a0fdc7371ab905fe483817f0c3e251c48c81fb1202041c30f84290c1e08a4118c7dd120d08a637c823083f7187c37c842903f6108c0038903128e24643328c0911be2914066822912421f24118c46118f60a5462042298ea21be455a86ab006a12d41f58ad4844716e412941fb8c3e001c0fd8902844310a429185310a92150c48a8897098a08841ae891f0ea22ee45498107044617e43c683a084471d446bc84c5128e252c20588fb05a217042f982ee8443150c227861e83f71d4454980cd020e05d20fac0071206152c23089150242225a0dfc771045106d6181811f170a04847bf82c904a906ae39384bf0356277a00cc019003e09f20cbc30f1d190626170827e82fb1d9432f8a6c82eb291448040f38ce23302073c94b06ad02fe25d855d010e018c0798a3b02dd02e62a48bcc811f11bc235843281170c7c5a040278f0e310c47d4007920e001c01387d30f961f7409787db123e24743c3808b122623ec3558cbb006a3294580408b920e1f6c48e80070f9604bc3b987d3123e1f7404585950946321468980bf0ab2149c48a408b90ce241c00387d3123e1f6c48e87dd004e09cc4a38e9f011624345038dd71175022e0138919000e09cc74f89070fb624743e5812f0ee6325c5b68b87120901c63a78489156901be7d3891e80b3090c635826280af152c6bc402780b2219c4898027000e241c1ae891f0f1a1f2c3ee812f0fb623ec3b983c100ad0166013831d11be0dbc02c89190116096c03785b1125e24845f18ba5105a0bf454c406f8116090c46f802700b22464037836f0d061a04038891d022a2b8462c408b91be009c02c891906de0c7458d892101161a043e3891c8117016448c88df06de009c045873b0e5e2cc404780b9026204b4049882d04460a9205ccadf01ce0d7a047c8df06de009c18e8b1b1242241c3f487cd1239022e1b78453011e01846fb8acf046a20b2037c36f0d1619dc1318453011e23346fb405991be0dbc013831d120e01bc48681bf120e01641494021865637346238307061200841fc405991be00fc27f84250bee194c037890d00ce0dbc013831d000e017c3b98be307822c6c5d28ae1168a090c08a882d00b2244c66a85b91fd618d2037c00700be237c01f8665068224240458729060e0c241f9806f01672d640778c148117001c02f88df007e14c41a08909065a0cac00f820f00de17dc5ac841b182a02e4077406f91be0dbc013831d120e098c58d8292804f237c483800700be2184482802712261f2c4338921007e13fc293806f011624342118665010209dc0bf408b90ce00fc2938007060a12ec084805f12122184033808b06560824107867d092617dc3f8872d0f0a1e0c41a83f508e101be013891311be219c01f84ff120e001c3e589210ee60dbc4828305123205d4033868308f22b3c2128a8b0aba379c523832d1176082406685bb052220b412f80b300dd05d648c80271226237c433803f09fe001c4828305121221844868423161a0cac3f2849301da016a045c6630ca6247403c82fd169d016e0be85bc804f001c1948907004e1f2c3ee812f0fb61e7c47d844f0ee624741d080350b3a1ee443d8701032e177a02bcc430f79009e00383290745001e48384a9120e001c3c38292800f24040138913000e131c3ac89070fb600d431987cb156a2482014c4c509921cf43ac831506d6015c19f81071722029a003c901004e244c483808b052624343ac83150ee61d342fa81b5000e12bc0148357014e138c48c84fb0cca0fac02d85631dea23ea02dc31500b62a9c1318450800f1dcc3ac8315000e225c1b6810700b605d45e0833f04e608c40c48452800f06d40a187dd062a1d643b9874d089e23ec00380a70d3a187427d40078eb20c5400780070c0a080453e833909d106d63b981b501121f742a58b98836b1d6401487dd0a95022e480802712261d6430f808b0ebe1d843b18921122a1e1c262854d0051022e48380271226022c480861f036a0a4c4838901004e244c30f87870eb20ce43ed87dd089e098447d8aa1006907b625585da836b244c11088df112e1d6418a839d1176074413481b5067e0e44066810f01ee07d41558915094a07b43b9829283db197c0e887db123a07c41c88905062a24240fd8dbf123217dc2ba8d3f029a275c1d781ec85571d6418a84c50ef215340fd874d0f121e2c3d082871af107ee18a8201167d07d629185470a6a113c1058915098a1de43a686b318d2196c2e0887a836b244c18a822104d20aac0fd81f51a4224641048759067a1f6c48e81b515520fac31982ac836b19e40da84a4855b13d427d854d0e7a29f2155c759165220b4087890f096a1f6c01a86330f5109a63ac84c901f60cfc5298405096a13ec2d487db190a2474301867f066908863ac831506d608845ea8aa50412205c0df8aa907d613e43ee8260837f) (ReplayFast.packedGroup 6 0xd76201800686b7165c18743578ad60bea088c8710e9e251c7b182c8818303040884353873e001a113c227000d0d2e72889dd0e961324263848116490ce6009800900220f9219bc01d115d0cd6455801d13c508be11780068647131c61d8e9c861f0c3c2518ff4861f33a4244836685df168417d42ab8aba098415542eb989e0bea0d8c393000d02b629185470a6a24d42a089330a9224b4175844f1c9624e40d887511af20fac10581430f521aac17780ad16d21b9a177c7510416113c3d486ab126a392c49c81b11af20fac5b48d06815b1d442278d79176a082c262851714ee360c2e0820518be02b4541835a85db1d442278d790ee2156453384350bb50bae49382d58fa624fa0d8c6530362198c49e42d1985a001a164c94b08f50b0e56c8006835719a429f83ef042a06ac26d42bd822a05aa157c769083634ac7bb42ad849a1dac5368a5d0bfe26ea155c933003a2262152c8030f790a4e371835305250a5e35b8dd085271ae46094291872a001a13bcfbb000d09a616987ba82db20843f740c38cfe1d3c4a5855d095623ec3d487190e1e12242ca84a305aa322c6278e770dc60e1c30182fb056a05b417f80930186168c212416d8cfe02143b685d50b0e144c28a851102da059c3a6833701822fb2122cb93198d08d647d87890f1623b43cf42318bee3d7c3e580808453152c53342218ee61dc44a841ff8de618ec5d041f5897a161426d41a78d9e01c47b3418f83be2fe20c5c4ab0489049e0bf81270316001c1ca839b124e300c4af83051d42180c2d688c3089e1d943aa8627187e2e4c06a818f09fe1f644bc886f0c1e2634175868111ce093468681a5900a14a20c7c97d0a8625e4437860f130a1f644c682eb0d020144473418b82fe252c3aa87a883072584003412782fe1014093874709922674348820917fe249a093c40502fe1d54093898d0cfe2c543148ea113fa13ea093c17f0eaa049c202865903063a845898ae711ce08241268bff124e0e6c667827a830713ec00380cd148a0e6c493417f8d9e001a0bacee9096505ae0b48e5502d504de30482670d16217c09b4007800e241a0a0c4c9098a0502093c4050cea2942090c6f9152e1a1438840db8e4e0f6a067c755130e2e32063c4c50a9613da037c2610df9015e30a86550bea250a013c10709e9001e03789050fba1f4c3ed87cb123e2b8c48e8921000e244c227802711f61adc02b40078fa6247c0378905000e240c1cb88bb181a3c82053c85105f501be25487dd00dd01f6002818a80df01bc170807d0afe1654251844f091232143e58921014e1f6c48e80350dc612ac38a40a792260de43e5892110ce1e2434688bb05c2001c48183ad06161d9405386bb0e9e0af41d083491706090c46f837104662b9c38d828a814f243429e800712060c2c3b2890910c224647a586650692136c27082bf0e4612fc07484d706fa07cc14c407d852601bc3ed8787123a064c48c807d006a1adc2ce80a71226015e02b82cd04c22432053c8d30ca61eac00389030eca21844338b11122a10942938081121a2e0c0e788de80fb24740c989190f0e1eac0038903075a0c2c1bc8765121221843d488fb0ea6244c48083a1003a219c503890d1e9614f43328c0901b20cac46f8217041e04a45e587eb103217dc04082c30696201c176807d024d01be0038903075a0c2c1bc8765121221843e9891f0fba1f6c3e5879f123a24840378913003a219c1ec81c9014e064c48c80c7006a1ea43a989010742281c4868f4b0a7a199460480d90656237c10b820f17961fac040834b100e069409340c79242064c48c88670f3e001c481876510c2167405885dd11a62c4425585230ca62454040890c814f244c0038903075a0c2c2bf859509461e9c24487a5190a0af445d85ef0dc6245425d80a71a261cec354829718da063c05740a7894616546428007120616e42d28253164224343428a4111bd01be0038903075a01bc3ee83d9089e1f6c0e481d1004e2aec44b406f800e240c1d688bb0b5a1f7465883d90fb6072448e8aad121a16b4037409d82a2053c18583b716860d3440580db019d015e003890302fe225c0c1817f112e015c214806f1202029c48a800712061d94118809c814f001c4818483120d027626287510a9613dc56985f906321d043bd879f07720cf458b406f8ea2001c481817f112e24bc4908ab5120e29143ed87dd0906033401a89150a9635ba02bc007120605fc44b8755013a01bc482830b014e24841dc80c7122a1f2402b40a7813a1d54003890302fe225c21480a7123e1f443e78057123a2454211812110d5029e0c985b080df02743aa817f112e07d4490806f014e1d1c26484c702ea1a4431682d10c3d05d645d8007034e240a053c755000e240c27d80a7122a07fc3aa8007120605fc44b80fb021e20b40908970814f1d5427d80cd0f261dc41108175062e029a0bac00702ea240a110c60506461d320ffc90106062e32037c18d06ba01ba0fac17f112e001c48187c503ea247a04ec09d1dad069e6d98900830707d4482409d813a24840d38183123d07d67908db31f4d069e04e8be683071f1c4a3891c818f001c5c28902813b131c20783eb0eaa001c481817f112e08843c880c7019a13b404e81830e9a0304416831902e9060e2638007120605fc44b822108521d9421386050112))) (q (q (ReplayFast.packedGroup 6 0x2c17282090fde001c15688211ce2005c011841f0876126c63f862b07523f0c4e9416d8cbe080c126804d0df20b4c13987650e9e07bc01d83dd02fa10a45bd80830bea002c172820918fe005c156403b8cbe09340268765022e0f740be863914ba17fc01d8147083a046c172816c83df113c17482ff080a01bc13089ad1c960d3c3a581ef145227ea0f7c1ef13090bfe04489b918a21f1c4e242e9849a2dec174812683530b4c307820304e60d0417f8755068a10a4041808904120edc227894b19c227dc00584c50a96031c6c18e4713aa17040d4887a876f0b4c17f834513f210a40448c511432197c20989b485ff080c17f89ed003a263a17fc65f049a080c16982ff0e9e0edc1df8947091215fc0be872707be2dcc2eb8db312650f7e00e8c0709ba037c65b88bc877f0b4c10182731382002c041817d041217d44f08626876f0b4c101824d0cbe07344f5801d131907364a5874f0d82251c33f84ab0e1e128c2ca871914c21cec0e642ff8a920bfc1a2c3b7089e252c6708344876f1d544e189f9142a19fc202806f1c962c541cfc55719d10d164fb8e4b13810bfe2a089eb1a0627b4360867f09561d3c4a387190e1e2f1c3508a6085a7080c169824d0cbe1d941a089b514ba195c31c8115023e10644f982ff003a39cc0df89e685ff195c4c442d38a8e093432f8765022e26d452e83dd02fa18e401b811f023617fc0a382c103ae0b4c20e41d7904a20a43f187f30032075a169c65705a60b9c4c442d3849a297432b89b5028a15144c442938b6e164c645414796f633146a84145828e051400c8345058226ea101c20307a109ee33f802484072cdc5c1889e83ff065c6aa41fd940a38e406282dd03fa09b20e9cc1f06421d320c9c89f027f1f7404d40a58d7e001a04dc89f0c86015445b808f8f96227a02ac8570f561e1c04780550946113c0c988a90d6e17bc59181ff11562b3425585a5114a344c292873b0e5e35a432e8081115d01561c0878711f62ad445487531132026c25588a500aa226c003839f181a224a04dc78719c2023c55a875311321cbc47d871904f603242d087bd10a2177a047c7870406338404786b70dc623ec55a87330e5e1d4c3548d130f76226416c85a104f6024c064809a811f080c37c808f0e5e0edc55a408f8f0e080c67080a50f721ef438386eb0dfe1c1447d8ab50bbe22a43a9813f031e023c4498c0d113502963c3820319c216e42ac859d0b4222ac0e986c706f62ad4454875309762264052863b0e0e09ec1208253114909ee4548c3306560c14199889d01d63e8a052c4a70f761c5459e885105a603242ec82ff0ac210fc0528d4e8407064c3c382930ca21224449844f1152064c2f788ab04f6229444f87630a4a1eac42b8c0d11321d4c1cd82030722020444e88af17061a0444a427b913e064c35b878704f60a4e44d87730526001a13dc4ab146e0efc2558a370f0e2c8c38c870f05c21b5c13d8895019216840c98ab50bbe1cbc42887bc84f7195c126865f02fa22bc13d85f50e9e297a1dfc67f0d0a22bc44a8c0917063dd444c43b7870222ca1dac447059311342a88424832716541df408f87822274047824100aa2292047c8af11322e1c44a405788360aaa02ac3b7116a2adc1db88b5113e1f7402a88af03261b04038857f089e224c4548c83178901561db88b5113e1f743c3805507de0e5445440558c1e0edc45a889f0fba1e1c21483b50112197437c87ab0592215c45080070d9223ec454853d192e30cc10b820f0426020445580d900ae298c09487e3012a20e43fa80550866023c25043db8d96001a1ebc6c308e50ed61da83d1876e22d21dac77316da22741c083b4877f128c0e943b58f0e2eec0ff8895001a22bc5c38ab685931d7402f875f0ec21d8c44c88b711560c541da88b30c760edc45a87531e260efc45282c9115213142d981d30d8e0dea1dfc63b1e261e1c33c888503fe1b1c0e942c980be22643af88b70f0e1d843b188ab0772330c269875308520b2438e88ae877b2fbc00343b98ab2234a1dbc7d3113d0ed602f88990f9e2ae211bc237000d0e9e35b86c711d90e8e369800687430e043d4439d8082001a1cccacb000d059626284c9183e108c4668164872f0e6c00342eb85c20baa057c3b518320b1405742ef93e624d4605895085d71c640fbc6c5000d04fe398872f0f721bac46987990ea210ec4998653124e007444c81f7125a04fc2918539052d07de499853d03ed0aae3b08a42852f12ac17541f7926604fe3ee87870ec21eac00e889910ca04fc2bf859509460a5c64685ef0dc624d421284bb09b60fac155892d01023ddc49c85b90c062b9c3dc87bf0d52398415981f71e210aae3718787055612ac222871500c62ef40498c4f05dd04fe3c3813f12660e5647d83818d92001a09fc13f128e24e432987610f0e1eac432801d11320e04255892d010224d42ac8b108703007444c8947127204fc3b087ab0702313c0f286eb072a1cbc55a86c9052e0e842ce83c30f7d0e563c387b90f76167442882970e2904fe3c386f311a621b431d85590b3a24d44ff8297127223ec0ff89330cf212ec293892d07de136c2bf87a90e6604fc6a98393812612c41c6cb3d000d0e06329894110ca177c2ec8559055624d4040892c806700cc491437b8ea216a455a4379871a001a1b5c239000d) (ReplayFast.packedGroup 6 0xac67e88006855b2bd400342a9951a001a153c845000d0a867328006853f2ec4003429d9062001a14dcd27000d0a1659d800684ff2b14003427d9582001a13dc29d000d096614d800684930ac4003423f85e6001a11ec2a1000d08ee35e800680ef01dc0034239853e001a119c2b9000d01d603a8006845b1b44003422b8d72001a112c2b7000d087e10f8006843b089400342038476001a0ffc2b5000d07be159800683af0bdc00341cd85f2001a0e5c7710bd906fe2fb8c14835308cc46341a785be19ca0cbc22b000d05f60be898d12e63f8a0becbdb131905b630583ce80e301c449e414b8c1609641538206828b084c55440c3845a001a055c3e309f1011e4a2803f11cd010611c8107080a046c4cc804117120d2c4ce403b95e20492011cf5d124d006601d8019008e156401185531ae9011e02380ab01861f2c3e28f4e818702ac4bb8379008d02ae1858a4100d30eb45764047808e249c0238023007600642a98069076625042ac8d7480a31b044a3844f0912030c2bf898311863f844be40478606008c00c84ff0286093432f8765068221a41ee816c803300643ed824d0eca011c32f8d7f1309011e00c80070f8e1f6c023803b004625f44c7899116120e6c493865713121b3c0d388fb1305011e3e78019808e051402380190fa6263200cc1a9008e00ec011814b0aba01440d48047084a00ec255867f0156110c1f58b73049a197c3b283410a4e12ec0be84df00321ca4434819709b6160c2c589c680a3014402381ad8fa6249a0d4c0470fa626120c4c52f000d0146023842500a222044cf8023028609343b2816d82fa17fc181832b148a08440ff4147895619fc38c405180a201c40a3814b8eca197c1268d7f1459051e01d80230aba12ac79881458cae1f4c4c4405180e205f42fb805082371d543a38d6d17e9045e35e86d1191d0146028811713cd01463b2865f049a35fc01d8023000e1b1408b89b70aba12ac33f844b00a21c6208bc7650cbe0c0c1268d7f0076008c51587d3015b0e944618a0712f9011e212803b0046093432f8765008e27e450a8d7f138615742558657141619fc225804505d609fa050cc4f132d011e0238071127a26345c18fe480e325cc4c64047808e195c126865f0eca01343e58071130a35fc4be40718076093432f81cc809b1f2c4c44047808e27ec01d824d0cbe1d946bf89c50cae07345064047808e0e0401d879f049a197c3b288fb0cae02b44a38071009a02845e38d7f136e12ac6f640a18076251c2bf824d0cbe1d9460881cd1ba618e2026c03b128e1654251857f0f3e1d3c47d824d0cbe1d9405084bb0a4e05f40e685f50c72136c20d83eb125a18b4220804d047a3e52056c03b11f6008c126865f0eca279c31c841b137a02b449c839113122e0c4b740ad815a281c60688d4815b15fc2448c1111a9011e011803b0f3e011c4f183810cae27cc4a38071094616544688edd009a027e6068934809b180c3cf86e30d521d3c1c8839b08820aa451382cf0f7e169435a404788c223ec16686b70d8e167476e403b809a14b43ee89850fb21f443ee804d0a8614e42918023013e183c01d80a1098a2c3c023893f125a24f466b8630808f041c0238e51138502865b989328077027c3e487d9009a1f443ee85430a72148c011824d0eca0c0c307834d022a260c2628b0f007625f44c68af30c6100ee2628b0f0eaa270c50c8a15080a2fd454d803b1439027e0268539013e195c4f3409f813e0454126865f14b9027e3e4804d0a46093432f87650c72131420c851d0ee2195c50640838a56001a034c65f136901363ee804c80a301140c4404d809a05f42fe85ff0e4e1ca42fa824d0cbe297401b876507ba008c0a18069148a0cac0cb801904121f8c3f888050a5201443e887d913c2263404189c3143a19fc4f6862913b62f3a041cdbf12f901a63e886570876263c026817d0bfe1c9c2fa865f136a093452e81ad006e1d941ee8765024e249c0bf89831e9a32dc2c484dd09b62d0c06b801907d61f8c31687f904120a12026c657009a1f44505404d8cbe26d432b8989075a0a444b74047824e2dca01dc6611cdd008e10180690076151c169824d0cbe1d9408b8a5d07ba05f431c89b5006e045408d85f50bfe10640a382c103ae1074214805301060824011804d13c2011c24f83eb18aa267431685650e6a1d3c28e89f8808f0b0408d8037028a15141244023849a197c52e82030eca0f74034803b0a8e18e408b8037023605f42ff89b5028e0b040eb841d0106014c39082d30c1e011c04f8b9b00460ab2034c24d0cbe2d5a01dc20300761f3c169860f049a197c1398765022e29741ee817d0c7226d401b8115023617d439085ff0832051c16080470a4615240a5841d04fa209441482090fc61fcc00b81cb012a02b400380690eae02840d484051cd605b20d4ca69037e1f14599416d880a01bc13d8041191d02862a085231a0627ac255867f0895011e32f824d006e051c160811b0142107441288290fc61fcc02380191a110286160811b006e093432f8083013e051412483d316a5027e029809f01422d4c21980190fe22f44411880f043a03941fe846f047d00ee10181a902da152401d416d835205b44d5888b009b197c101824d009a1be4169860f04e61d9401d811702fa2974214805316f6020c2fa85fd0236)) (q (ReplayFast.packedGroup 6 0x63c02483951305012600080550f0e234c0ea89890ca617dc3b08979012a0eac29184d301be0dec1e08337029a054c08f809f130a1b5c2a8863512fa0d0c02485ea86f7000402a895f172620ea086c3dd0f0e234c0b3879906f6007404d855d0aa607a430985df016215fc251830f0716004c00480110cba0fe451c83410ee60d2c425874f021a304464643f987822534606837919190dee1ee816706f611840f48bc70bbd0dee0b3838106f60fde148801487bb19bc1ee839500290f76401866f0f0e234c29181670f321be426983f7003a026c2ae85530c2620ac1ee857f0b2a128c187838b12ce004c0048011129a197460883e910aa1d4c118884b13aa2e0c7a48cf687bb1e1c1ee43f78f0e059c1cd83dd8bbe308c42887b507021c521cdc5950946322a0eac1670f0e33841d4839a82cf1e1c37186b703aa1ee439d872f0d522ad40b385c504921c521c9c3dd12f9059e3c381d511a61b8c35b88fb0f7e1ee439d86a9070a005404f8e610ee638d417d84ab0726184c20d8525092e0f2c0e0872f156a15fc32e8c6d019a35dc0b343938dc61e1c35b88fb03aa1efc3dc873b0d520e1400a809f0ee6234c02a8337003a1ff44be4015802a260a0eac6b70dc616841c685a10d6e1e1c2d284b1156a024c399872f1849027e3c381cb072626e40ea809e8727134c25583f70d6e1c541c985a107190e4e3c381cb0f7e21441c982fa87ef1e1c0e5838b07ee0e4c0f643f789561e1c0e5859d1dba0d6c1c9c55d04430cd44c241d58b3a16843c381cb03aa3b74363803883ab1e1c2d086b703aa2ad4399872f0d521eec16c839283ab1adc2d085a50719027e3c381cb11a61ee4397822103aa12240008397013d07563c38ce103aa2ad21c5c59509463b721adc6c709461c544cb8bc904d213ba165c7cb025e2ffc6eb8001140e0b2c1ad8ae9186a256a1adc18d06b50df64938e87131d0d9e09288e6868f106c68a4083880a01bc04142f991ce0e5c70542f58eae3d2419f42ed960204ba165c489140d0b162fa85f713b107960f280008203040400040e38eaa101407180f50992356215dcc0d00010abe1a98001052209120b2cb0d0cee098c213868b13922c9c0b2426d81d60502132c1b100010966245800082d3313c0b7816900c22eba12ac26504b2312a0bbc29102ed05061a9800080db01b40428140849f190400041d7916a334c4fc41878ca6198c31d817c82ef2e1c472412998e201fa03ccc510a960bb4044400191861f4c00088cf11b6230c03c88d907021f2c3cf81098fba23ea062ca05131603141c584c5068e022c540826d0dd62caa07bc2bb0a0d02be0fb888280ff041c07d810f01ee3eb203cc7db1185000600083f711b500e6253838c80030a443cc800115ee22f2000c8c1030e000446a874f1186291c1048953049d00064608305030e231442d88c3003a1f2c44988dd170e0424523849311720824107812900022024409807f117e098c1b7803900f101fe182805f075a0d2412a807f015e0b140bb878506f900e601c81d70515061e46187dd07ee236c17a82af07ee236c4618187049e0e041fa418785961cd4397818711aa194c46187cb11ba0074449876110b62324044853d0102207446842cb9186061c46a8653055e0fdc46d87cb11ba2d243b082cb0f52165425183670fb605f42f781cd11a20904293823111910b2e46183f711b60e04127c7db11b1061e4618187148a03b45ff8493055e09cc1fb88db0c1e231442d87df0522093c46083ad18310abe1fb88db1186061c45c8b831d71061e1fb88db05ea230c3ee88c30f96237445f877307ee236c5a4801d11261d84462885b059622e432f81871192022429e843911a212ec6e98253055e2f740d787290bfe1b6c196418791860fdc46d8b490f96237417c801d112615745fd88d1084a149c25d83f9030e024c5db84ad0faa3c942ec41878ee60f1c0c387bd0b3a0c3c1b3848d0bb10fe63b98c4f0fb60f1c70688d885f31dcc5cf42cb9186134c3e588dd117e1dcc00e88930ec20dbc01f85270596157403382f9189e378c05fc0bf01250be672187f705f10b2e461801d112622fc01f84bb0a4e0fdc46d88dd0ee62d243b088c510b623246e98c9d04a60abc5ee81af0bfe17f436d82ca87ef1f4c46142bb835e0aea17ac3971179048e09187128107089c041412f825e0bd44a0412f825e26421fac1cd04810b4616884f2868b0d1447e42d19d1e105422b84a70b6e358c2ec402d83ee0b443128e63005a11521bdc7ab1c820dec1a743df916a00744f643958f0e0e521eec8a5003a26da1e9c8510e290f3e4c589b304650efe182805f0e5a1a6453d434f80260d3a1dbc60b047a1aa21d9c6811ced0ea63a786cd09462ad21cdc59519150e4625f80d709b90cde4a2894f003a226a11bc33713cd087611b821d183d0d3e008800906990d164ad834511690d3607b887e869717dc157434593f239344e14337866e2622191c29f0c4d010610e8b28800f01040034117822e001a186c323000d0bfe64f80068347068c00342f98a0a001a17bcb47000d0bce78b800685d72e5c00342e990f2001a172c9bf000d000e001800685bf24ec00342a38546001a169c891000d0b3e5598006859b273c00342c19402001a0b6c16d000d0ae64d18006856f0ea400342b58bca001a159c30d000d) (ReplayFast.packedGroup 6 0x1d640f140a181420cb20aac0dd04c9043620482c281731d544d68e4b01061d1c26482f310a5028606680dd04b2031a04cc7d312e902461ef898e80ab09ec35440518f222c02026c59f14dd00560248051009a005409783970f96249c4c1894506a60aea026c015025e1f2c00a812f009216544a38055009a02642918091072e249c4c1898509760e041a980a1000225f40758ba681330d4c0248091072e00542ca800101320e04050c397009216544a38166813304bc4a38295009a1f2c4938983130a371c4be40918092170426587790122026c09a85530a3502461a98143009216542e0878b099615f404885dd03660262048c015025e01242ca894701421d4402683970aa22bec3e58091160a25f2050c0490b2a1e2c1d040998bba17cc0f540918122249a034c4ab0e2d0156024805188ae0e0411a4049802a04bc1d38055021a02640248051011e0d4c0e48001072e07343e5892712fa02e447340518092026411f8c4e8093026400a812f074e015447d878d0e82113c11a8bc9094e012408680510bb2177c230854b0a1e17540478a3f038601a44ec8363072e0dda034c12f014201a432740a1825e1c1c325806984861f2c4af8985128a01a469a4099802a04bc1d38055089e23ec3c68743046a2f2425380490ea2026402887190e2a19ec31f863d0dd20284047839706ee05540cc8a3f06c21f2c4c4892711ce30244a241998dd2063c0cc800106c2091449182ef124e120c4924199836e2e8a050c461014101561cb8054828b129c40a899680ab005409787cb00aa23b42538051028a239c33d827e828b026400a812f0f96249c026821306660cac1a9829112c9015600a812f0132013402887890f9601543d481990ea619ec49388e70546084c5e94055802a04bc04c80510f96013437080550ea6249c15182cf028a257a02ac48900020054097809900a2015457d87cb12fa14f43c4804d072e249c0758ac683330144370850d04921c4204cc051002a04bc4a3874f0d82109c00684a3089e2bbc02a8d6880a300540978099072e1f2c00a812f128e1224000844f0afe260c49380eb00a22fcc0474099872e066435b809902cf0fd40b34199813212ac00a812f11da1b1c446868502cf0a4400a812f009a1f2c4af8927028b2e1c473410d841623ea04cc35301120054097809911da2bbc5e486c7021a2bec3a888fb0e860e5c0aa84a7111a1a240e687150332021c046814482ab152c0638a77132e06740aa8204828b1d4400a82d108c207ac5a5410d802a04bc04c88ed0d8e129c446868904e61f2c026810d12f9026600a812f08b21adc11a804d15f61f2c04c897d0d1209cc086c83b06a60004075853d07de0a44606895f1726026c54e804681330054097804d1f1202243e5897d07de02644738397028a249a04cc09904fd02c6627855314e9026635b8099039a1c4204cc4b1092e0054097853d07de1e2435b86e50856024c20d89850b4602642bf84890b8a000428c8133011e027e06f84e081331ea439787350ea6145c4938553160a023a02ac4ab0cf20e1a024c7370e8a1ea2021c44f08c21d4463240158f0e010c1c088fb013e128c1d484a71792265c55a804906b6072c0dc84ef0ea6156436b863b189e024c38c842500aa08dc0868f4106ee059c00a801d0161005600a81fd0131059e473801d11e104363288237072617dc41587ab021a21bc4c1898514d20202086cc150669027e0868787070223ec02181671916004c0048011069e24ac1f183e5037a16e42ac85a11dba027c6708ab510961cbc0ea89d10cca3ddc0df41d58956072c7aa41bf82ce1e1c1c088fb021a24ac00480130022027c55a8753191a338442583e507d22f2c50788ef1fb2274204fc381037a16842d2809f02ce04340218c8b069e0044009800907c60f940de85a10b4a1e1c1c081bf03963d544e888fb125615646c28edc83971bac1348714837f06f42d283810b421ecc1c641bd82ce04343c3838111f624ac3cc8049061e06f43b98342837b01243c388d302ce04341c088fb12560024009801107ca0fa41f183e719160d3c02187b90a2e1bac1c58297189e274417d865d06961c146e1884a80930e040218787009104361c080430f0e16742ca80498bba17cc6158ab480870e043c38043090e33842e3855911f62ad43a9804900aa158411b80b1003a0fda058c92713060394199821305ee239a024c0430b8e1684024809f8c760e32024c2910086121c55a87530f0e23ec67085c70b9216742d0855902ce005402489f31dba027c4b589350dd60c141958093042601d447981890f8101263c388fb002a010c2ae8487156a1d4c2dc8f7712c624b41a98c390001010e0b3878711a6012425384b10956171467080b10086154c309882b039604343dc86d70e021bac55a80930e6a06f42be8edd037e212a086c72f0219072e3c387bd0f7e1cbc3808ab481631dcc15240438f0e01242e285c300861b5c0e580b080871e1c02485c519c2234c2558089094e059c0ea8989191625f44f485f7182a010c4c241d58f0e234c02484ab011217142538167069e010c02485c50b8602c61ca8b7080931e1c02487bd0ee6059c3cc81d50bbe02c4251830f089e24ac1a1c94d181a0e5c64641d58f0e01243de872f0b9604361c08ab48093059c1ee8087021a0e6c2ef81c903d2)))) (q (q (q (ReplayFast.packedGroup 6 0x26341a387d1074212ac16c43cd8b4a0b621e2c0c91fa90b66115838c80af1f3c4c687d10f8a0b6402b81eb07420f1406485570b4a322c1a3822b0e2907ae02b875513121cc4397812f0dae0d1c1a18c8b0bee16dc130854b03d625f202bc75513121cc4397859301720f4c09782610a961b5c1a1897d00ae261216cc7cf131a1f443e288e707d202e416c83db07990b861a583a685b31f443e287cf131a239c1f482e105b10fa63aa89890eb2249c10987310e5e04bc1d486d7068600644a2832717a50b663aa80b9074206241da82d90aae169464583470e290ed613085c70e2a0ed438c43c58fa21f140f1898507420b843aa89890f9e263406483c504820b644be85c7071a0f7636b805706850f163e887c50f9e263405c83c507930f6c64543c58f9e08ac4c642d9874202e416c8c8b094e265c242871501460d2c04942e18eaa1f3c4c687d10f8a13ac27883c907a602e41d083c505b2322c20682e087a71cc4397812f0be60ea42ee834b17590f163aa83c909e213ac3e7898d0fa21f1405c83a105b20a1c1e28c8a85b31cc43978733068e1aa41d382d9012612c41e985d8879313c427587cf131a1f443e2847d079202e41e6c22b19150f26398872f025e1c042ed43c789562ab434285db037202e40648bbf050d0f1625385b7074206241c68269076b1a241a142e1931226341fa8a9712fa105413484a70b6e19ec38a81e30bee0a0636b81eb85762612022c7cf0f8a01c425581470e1e0b841a18281008a0ed20d0c66d00e219c44be865f033212ac1a1870e831b06340f54113831a044a0c2c18d030900060d0800083bf077c00041e783ce00021e1c50300010f062cb800080ef01dc00040fd81fa0002085c10b0001067e0cf8000877f16b400040f181e2000207cc0f9000103fe07f80008337066c000417b82f600021dcc7ab07990ebe3d585d4825f1ee409743a98f7a04ba1d3c7bb025d0e8e3df812e8743168409743958dda04ba1c5c6ef025d0e1e1e1812e86f70f14097435b878e04ba1acc3c9025d0d4e2e6812e86971bac09743478dc604ba1a1c63b025d0cd63db812e864f0f0409743258de604ba191c791025d0c3e3c7812e860f1dc409742fd8ee604ba17bc793025d0bbe2a68a70817f313c05f42eb9ebe2002171c7dd002908c63b4823081031da404040cb8642032a01bc0370db50b5e00d8c5285a31e0c1df42c38ed20d1a016c755005902ee1a880ba85771da460a42ad89920ab2021c94b008505a61b78168800f156c00342978aba0a5a15cc227064509c63408270854b1c7c46542a38a922d4a0ecc74f03b10a563cb832481071d540414255844e095213fc6811931082e0e682b880e70bf403941b5983e296209cc603027106c633f8fc4831f1d645bc411783ee045a0c3c10f06b100a63a1802882cf1d4450f41538dce179a09dc757122d046e35b850c809315240244109840a260a071c98510de26244be8f890a4e0202070c7a90522128c193402788c2009a067c0151fc50316052839707463232060c73d0e5e35f2050c11b01c5016e01f8b0d09fe108a028c2e3075e0f62027c557069d006e3ee80510fa61f6c4b9810901a2006c4d5888b003a08143aa860f03fa270c0d88975060a291c3f287cb0142082409789f9015e013c070805a809f1f6c4b9801d040a01440fe808902121f4c4e180530182006c245804f13c231444fc841b036210bc4ba83eb060a291c10480ce80371f4c08489ab11161f6c4b9804f003a081402887550c1e050c194800101ba07443e5812f01a22e4c6d987dd06660cb40a989751fe6256c0fe801b06020c1c10580c504e61f7a084c051003a08140a1882f021102e62ce812e809f014400e82050286148c2a485470a6a013c02440b38ef204ec2d1851a80a304fc3ee87d302ce061c05c800115ca1f4c0b381870172000400e8205060a2f6c0c7832b0426085c10788fd01a202cc02882a105d502ce44589ab0fc6204402f89c30bee022462889f9036a02ca0c7c48b04c212ac0f68aad0b4216740c78189054230f205cc0b9027d061e00e820502861e1c084413f8fa61f6c3ee8a0b002a282205cc7dd0fb625cc00a87cb025e1f4c0e880dd003a081402f827f199623f45228245029a256c08a87731c723be436b818700b1013e3aa806f027e02e4245855700020d3c06e804e84ff148c2a4853504fe0122141c593069d09fe3e989f917b615642f781ed0b6e164c674413f845a08ec1a74109827e04240bf82ae84d7081400e813e84d3129c70b42498eaa116414142358d0e08ca105c86b0772108a102c7d307ee27b20fec75500de098420284ab0cfe3cc458a833905061d1c08c41e38ab204ba0eac745175503163c983c10ee60ddc062417582ea1c3a0e5c4c708c2164c27b41bf9bea0f2a031c55d00c607a40b741bd8b32251a09cc23b05e5032e09c84c50af215cc06584ed1ea1048e558812304d5067616b86a883332634081c0151d09030633888f9017b00544e140798b360002021c8fb0d9a1aec0214049945e151c681814314d2148c024844f0ea219241a9894b098a3a3c06380790fae02f443e85c1020623ea03cc94b089e1d4400a89c10286181406080790f8e04ba024c54708ae25f451689c3009210b20b3c7cb025d04663aa8557165903060b384c5018e3a3c060811882cf) (ReplayFast.packedGroup 6 0x11840cd85710b690516192874106460c3c095c3390c8904960e181ba822300440c0812a81cb00544a581110d8200340ec86e102e90376083836f020a36d44938e1304b603741b282fd0f8e1f24072811b931a03ce00a898e81cb36d412d81051c2627f4142895f0f020c1406e835f06ca0eac39d8b6f040d03760988157059903461a188ac807713142a5830703c60bbc43e40258cf225fa010c11b113e00944c48667042600ec010881b0211008643784d3004100ee01289890426199c08d889f12f221bc195805318121bd4394830909b203cc1f982bf04ad009606e82730652046c1bb889f004a00ec30b897d00a603444af8b93047a046c44f827306520ddc06e80250076185c4be805301a2257c3aa8a470412220c5fb40d1884e0bcc0aa8755084e053c1998a45065a04541048945060228cc4ce868b10ee307c3ca82951d2100ee139811b004a183c06e803b06520ddc44f897910de042407281250dea30146148c3118ba0344180894512be20345aa8d170d1615d414881db18c2263a092c6510341037635581a7131207dc0bf81951319034606880e510363014108872b0fe2137c3f68c5a804b227c29180490a8214d433a8109130a1084012403b80761aac06e81a71311037601d87d102fe263a01dc11b113e151c06e8989007604240728d110236227c06e898900760424072812503820cb201dc61712fa2cbc01d40dd84260cac182895f066603741488124823705e408d898f131a09a40a282aa85931f141a142ab8fa21f141928343025e0e9c0e282ed03c60e3425584b1094e108c0498c8b05b6246a136ca4712f5051613481790236263c4c683290e821cc4136814502120df416480ad03ca10a43388fd91312003444182ab0c4a35a410480cd08fe291c000838912bd0b260bc811b065205141be810904da263c4c6858f0f8a3044191830f130a322c2a981e3094e176a155c98d1b1e220a0a2c17904d209b4230814484ef1184080825909ed0516136811b131e26343e2834306460c3c64584a70aae1c5411f814484db046c55742698d5605e44c681a703ee26220d3c6670426311a08dc98d034e04243a8811b128e2624109832f0f1a2f4a08dc1a70212263400a85a90b323a8466f8ac902361b8423282691312084c604832b128a0c14345895f070a1f241d34269801a28740ba41a7931a005429c81a7049715fc1368bc2834f251c4c4821304da0cca0bcc179034e042407582478f9e08f60a0898e842b148c29385dd03c626120e0c3051889069e3ec81a7032906c61db863f02d9069e2308179019a059c3a8844f09ee07ec0d3829117a5069e104821313120ab47d9812710ee2514133823d189505e6196830512be1f3c148898e82e7131c5f5410b8b262a8203ac0b900e903e607c810b10ed04f603c8aa081fb0c9c1d340e38992038a078c10104b213d2071c183061902562328395025e193c0f1842280eb04bc0d383a880e703f4078887680af1cbc39b85ab06b6024a026c1df012501163cc87350e621cbc3e787c50fa2263402b810900ea04bc1d4834b068e0d0c3b08045011201cc25384b11916024c0e0804d0a420df43ab80e280e7015c022897d0f8a1f3c4c6872f0e6201d4097834306961b5c3e88799012a227c62782fb0bbe154c1be89850eae106c03940958f8a1f3c4c6872f0e6201d40978343008a02241a3834b07521f4439a8095130a14840e08093027a079c0db85df0786322a09ec04512fa015c084853d0b1e037c42389270eae2d744c44095828601144be87c50f9e2634397873100ea04bc1a186d700ae1f443cc84ff083615842ed837d0eae01ce1558988808b1f143e7898d0e5e1cc403a812f06860d1c1a586d70752015c08487d10f3210a42558297113e06c40498095008a322c0db817300e60194355813d084a1e8c1f586211312194c5b4413d8d0a12ac39a872f0aa2146c2ed844d06fa18846c08005006205e409e4173913e037c2c785410ec2239c32f8019128a0c9c4af809702e6137439382ea836f079c1e085de808b1f143e880750e5e1cc41d487cf131a04bc1a184ab06960a5c44f81b1008a032447341b187560d641bd81b7128a257c17d830b0aa22e144c240c98d0a12ac04980c907fa019413482c8808b015c08487cf131a1f14397873100ea04bc1a587d1052e227c2a083430ec21b5c1d4865f003225141938359012608543ab867f08021b0c0d882090089085604a895f0f021b5c084879912f221bc4c4875b0bee085418986350496091c525824f0fde163c54a40758f9e26343e887c501720f4c64584a707f201d433c834307b61c3a03ac3f90fa21f3c4c687c501720f4c64584a707421cc43978075074e0f141d588e704ee0e1c1ad895f0d62251213bc3f7191501d636b87d10f9e26343e283a101720f4c64583f903c610941a5809307fa239c00c8945066a015c3cc872f0e6e09dc33f86ff0e0e1d6c03a83cf06760d8213bc7d10f9e26343e280b907a609dc64543fd81921a1413487a287f31f443e280570212078c4c284bb0a4e16e44be85e90fa21f140f1842301720f4c64583a10f9e2634398872f0e660d0c32783a705b60fde1de809287a7015c08487d10f8a078c1d087cf131a1cc43978347074e0f4c4be842307d2246c16d809309620b621f4c1e31b0a26121e9c7c50f9e)) (q (ReplayFast.packedGroup 6 0x249c109817903da365444f41ed924e084c6c681ed0212118449387cf131a0a14109835483db249c3e7898d050a235c7ed898512fa078c2a981ec850b1e64493837d0b26155c2308c8b061e0d1c0a78c09128a0bf41428157074e313c1d085a50312066a142c38b02c1079e2ae8a788043079c4738021112a006c17c88e083cf00840f38141049e1f4c49f801b04db026c45a41e783ce0a1209bc343026e099c0f1814f02da177c19184a7002508f61ad83a283cf04fc109826c83bf096455684ab04c2077c0f385db0126086605c834b05b20f241c64021804208640a088fc843308640108141049e24fa10cc13f004208f419482130fb601c400a807d13da3f6c16589c2812b0c94187809481e3093c03e87cf00e101f623080f1020209640f28aad132e177422e8415074202e4132807d0001007e29e83ef0cca39e430d86151a32007c2fd83e10fc2203c10c40218fa60082055c2f701550a363e7817c80430084142c24f124d09f619182ec804307943e7898d004210a42ae84ab015a176412c8108804304fc0f288e70f9e26344be802102120964080846109ea17744cb8179082a0e8405c80090d1206241a3822b0e2100861098c97004109ee17b838705c109be1fa806702b60f1c40f423f847e0624134c3a1052d04d609a803a84b714f46304037835e00da0ecc2fd063a0c9c0ec8361022a090c161425783c629aa11bc6d700320e52114c5dd03c20612108c78b1c79066e0cd85d8840f1b5c00c8342840b152c0f185b70c9108063b28c5683f3313c218809283b7041c3ac845b06da009c2308b29018207e2031c0630125076617e832706c5075e1ad836083a7131c64641cf89ce103c4fa8e908387180c11382f303a6060a0e0c5530742295a04cc1c1072e02640e08315062e007408487d30fba070c0e3c593073d07161d8897483871d1439f87490f962f6c07983470d520e9c097827b1e1d02660e08317072e02640e0801d0212050c18c831b069a1d2c39b8e8f062a0c0400e81090fa61f742a5895b062227e20e0c1c10fb601c20e0c2e300360b520ddc1d712ea0eb44c741a7864a0e54187819d0c9d0686322814f0845066e07982fb0e2a15ac1d7833482f3008447340f380c21f1403087cb01e5056e3e28060823b00741024061802a04740ad834b02f215ac2c982970336056c0bc8593002a01841be417982b60184381869b0dfe04742558481002a33a43178c8d04c21574495834f0749056e240815b02c7053c3a18323061e05520adc11d0afe00540ad856b0ade164c1e082ed074604bc0ab84250e7e1cbc0bc81090a4e06845b58c6d07d6033406f81a7033612ac2ae82fb088a058c112833e834f0eac4a2889f039e0a5c473838714820c2c4af41a182b6164c1e08179021215fc00a837d18220b520bcc985002a366a0adc22b02b5058617e835b074d056e00a848102b5055619c81e3060e145c2a98158823b07dc08e813f827e262208ec481023a19447c486651db20d0c0a2817911d504761158015023a058424081810342053c4dc8763136e15fc25d86ab02aa27442b583c105da055c46b85f7129224b45be8a5a834304740b089b7002a15fc355815500c224b43e983a483030c8c18789d082c300542bf86ab023a05540b083ef02110586355857f1b6218520aac9c3141627b4332853d07de349208ec593023a0a820a7c1e3060e04ba08ec22b0902164c0a740f78f3a1dec39087230efa1dfc30a80f7068605e207bc7630a62106c1f680f704a503f60f18307045102ae17e80fc8103340c29e88a480c3018434d86d70902005408e836d06e20044040898f01fe1f2c1a140118b26118408387590012004c00883e701550206030811d06e20db434d86d709020b2404083c1129a00644774081823a01841b8836d0e02120435580150b6a15ac3e2834b189e0bec0fb8080823b1a6c240857f002a05642c983c116e602443e9889f01be2dcc44f85410c9a0242030c061023a05540838759044a116a0aac15503ee018408e80150d562dcc3e5834b06861f4c50582a10ad60a5c664415583ee018408e869b0902055208ec0150d361204355857f02b215ac2b785930336263c3e282fd07520c9c70f895e80c307dc381869b0dfe120400a806102c2060412181590b260cdc11b8765023a066e3e983de823b1b5c4c787c5023a0d0a0b0c06103ee1a6c36b8481002a05642c98b73066e08dc0b088e7131e006416441618dae00743e588950cae0d0a030c7030dfe1b5c00a806105ba1ba41a581810f8a03fa030c7030dfe313c03081610303065c146416183ee1c0434d84810d56005404082fb0ad6056e674814f8fa6322a040c0150dae148c23085530aba2dcc60d80b106861ddc5f080810032252432a8954810323dc479808111d503fe47e801912b5018600a806104de0d0c058c7cb1d0901861218c4f03ee1c0437f8481002a09f41588061012603fc05883791836053c24381c318e9053e00a87010dae120417d815b029e0eac1dc83431f1218d42fb8d8712a903fe08380ff02c20d5c2da41798cf60c9409783a70b4a071457f412b828a0bb4192812a82eb19ec131828c82b30d3c645415785fa04ba0aacc8b0ad615bc2b68315002a263c3e2804505fa0bb41d4874d025e0d6c30386010e02313c22d820102b20bea0a7c2fb038e) (ReplayFast.packedGroup 6 0x12c4c2842307ba013c4a282fd04ca0b14046895f07e60e9c1828781148e1f9402287430e5a083c06684fb01b60fac3568d18809f017c1818b850402047c026c3ab04860e8c60088ac8097078c0f58204804303c400fc04b124e0424010858f001204fc3e7898d003e25f425583f50562056c11583db113e322c06f80b918da176c2a88984803f163c13983ef0a7a007c04f889e803f19942c7853d07de2dac4bc886f0286011c3b2801f09b613840fa83910d5a1abc39580e909ae086c3ff81f30349012e08480210b1e002407587cf131a2a5c5e2897d09561a141fa871704560f6c1a58c8b0172211c14b889e80630d0c1674021801204fc3e7824f152e2634084879904e6249c1be8021113e2c144be868509560fd438b822b07b60d2c64580b9036e01342ef4021931a25e443781e5015a085433283ef01b2160c6e6804b003f0fbc2c1801f0b1636b2004c00911ce008447e8027802a1f6c0be402180121f4c4734009827e009c0a88009013a008401883970fb6285406089f9018a0d1c1ee804f02e503160a88009004e00c41cb80d30fb6285417e80c481a70084004802702a20274018826d06f20e5c419895b038a0c2c5c289f901822f6a062c08d004e02740048021074e0e8c06283a101a6155c4cb83bd03190316191830f069d013e13084ab009e16dc14185da811b0d6c1ac8093096204dc05c8130809f02e4027804080f7014c2998f9916f5018e34b86de80631f4c136801b0249009e04e800902a204cc3ac81070fb602340c7879f002a113c0b388fb12b2009c23e836d00f6116c0ed803100c5023604e81330eb2041c0e58329018a002404e815102661f6c50a820706821d6408381cb08c204fc150803913f2058c0c481e1074202342db82fb02e6108c674870d1e160c9458f41638e2a1c4425584a708461a240b18ce8818b1e7c06288fa831f041c3ac846112b60bf405a845b025a068a099c13f0012054404e80210fb601c400a893f042604cc4ad813513f2053c0aac015068e0d2c1ee8c4f1386071c556414f8156291c4724133827e0054604893e8023155c008409d8012042400e809d01af1f4c136409d813a0424004802102a21f6c1cb817d01ae00e42a981e30dae0d2c1a180ff14d60a5c04440398152154c0f18307029e1d0c191851b05420554099803881af04fc4fc80d713861574255808d031e0646030838c831f149c3b182070696256c1b680be80c3018415080b90bb5035e333852709763e144d5888b07de2ea411883dd16d607d406680d701d20c940c88619041208345258839031e0f641738279094210ca0c7c3ab074e1cc417b845b038905ce1cb89c282a31f4c004409d801204fc01087d30139049649f80a38fb6033a04ec1090fb605f400a82ab127d018e1ad80630829026e1a5823c801304fc010809b00123d72020caad095606e40c680b9014604dc1a38159050e0f6c2424009827e002444f8021008204245fb809d0183078c01d84c50a9616dc05481590646164c09285dd0be60632054c30f068e053a04ecbf7027e0084004889f008204244c280c1013a09842558aad0bb606e405c818d015204dc1a38343050e1094222413785b20ef40ac409d804204fc04d8009113e01040848bf7130a0274060897d084604dc06983dd02ae04c4191830f094e0562098c15707460c8c18783590261034e1d080b903120ed411580d2826f25f40298535026e16e42ed85dd092e07245fe850102a104de4be83150eb205cc06689fd01f6043c15188770392265c09b8d470972094a0b9c2fd062a1d6463d84f715ba12e410e8253067e0d0c3278351074d0276060889f0a6a251408f8207109a02744be826109562ab42ed81b901720b64098c38d01a70f6c0ac409d823e14d43b1897910de014c04e8b7e8183227c2ab859302b20c3c1a380bb025e055c1d18325128a0eac06940bb868e0e841e640418b1e037c636898503c60c1c4bc886f035625f42a88040814f1d0c0a740418a821f3c4c68c6d130a25e443781ab12fa12ac17d81c9029a137408a8afc801304fc010809b014e1d640838461017613dc004821d08b5002623080c1020e31ec01387cf131a251410383a7075604bc1d0875914ca2b740fd81cb00820de40df8b7f079606d418582db0bc621240048a41012902ee09f80210136029c05d8759020e11842ab8011061e1f3c4c680f3068e05cc17e80b508b6055c1d3813103fe16942d3819a82e70d1c0b984ab011a0b620b9c945130a25f42118f0b02c711940d340bb820e1d640e58135031e03f44a2855706720c3c11b814e814f0084084858f027e029c05d89850a4e2dac1f7897d0f9e15744c684ab03ce02342ed8219189d02ee0f185530bb617746278bf7094e0d2c0b140a7804204242c7813f014e26142938b6b07d60fbc4be855d0f9e263407984ab011a0e341a58343084a3d52046c08d04d1029e09f80210136078c2a980a7128a0c541b68b391e5e3f3c5358d5f06b2099c05d8088814f154c0f1879900422fdc103814f07460c8c2da8475014e30ba04dc927042607b44c7817305ae026a0b9c1ed131e1e7c4938213050a0aac08484610ea223ec0b98dda855703ac66542858f3e084c2bf844f073604246088985060e078c2a9814f07521b5c1ca838b0032325c627894512fa0bec1ac8c3683db))) (q (q (ReplayFast.packedGroup 6 0x10e0218008827304e400441bb837a00220dcc1fd00110436086800880b7016c00441b7876600220dac2f5001105960b2800881430284004402d805a0022041c083001106b612a80088357080c00441a9835200220d3c22f0011001e00380088307060c004417f82fe00220d2c36b0011068e1cc8008828f051c004419b85e600220c8c2a90011045e08b8008831b0a7c0044189857200220c3c227001106161ce800882ef3944004417585ca00220b9c2a70011022e045800882df09fc00440e781ce00220b1c6170011049e0938008815f02bc0044161929600220aec3d70011056e138800880df01bc004415594fe00220a8c2890011053e23c8008829b0ba4004413b827600220a4c275001104fe33b8008826f109c004413591120022001c003001104ce4318008826319d4004412f8dee0022094c9dd001104961ae8008801b0034004412398960022090c15d0011047e3488008822b0b04004410b8416002207bce91001103c667c800881df0adc00440e9856a002206dc2b3001103667d9800881ab0ab400440d39dae0022068c29d0011032614d8008818b251c00440bf9436002205ec99d001102ce5938008815b08ec00440ab8c560022052c67f0011027e2048008813b08b4004408d881e0022043c625001101fe313800880fb18b400440758c520022034c60500110196301800880c707dc00440618d02002202fc757001101663a7800880af1014004404f8eaa0022026c009064a109c3aa800d03ee0d0c05782490246191a01dc03b127e00244c782d317b5012e0048755064602e42c984c703b900ee0d6800905a60a32019c009064a109c006824906862c7c0954013861e004a004c03300121f1400487cb0075011e067893e807700ec08d4045931e01065c98f38807b02f44e0403b8f8e002201cc07f10ed00ce3e4800880630c9423283950c8d00a618c83e2801300243ee80290066002409f803902fa0e5c1c089270062017c329803b113e151c01e894505fa05041228149063a0c9c05581150dae01641b4403d801200cc0148039007900ee0be8397124e0e043cf8273007a251402382fd09fe05046ff81090ea200ea01ec17d07020e5c4938a970f3e0d040a08de702121d4414882110f5216a4750834702421c54259808514720e9c1d183070ba100e63ec8008806700e401988e6807300cc01c403b8f523a841a383a7025e0d646374039807200a41cb813f02ee249a01cc141005100ce3ee8008804f1f74013892680532d6c00440279bce0d9a00fc3230b26131c0858df1030a15f200ec10708c20c3c0088c7a8013007c013801d003e00241398033003600e401e893f12b63dec12781d10132008401487590286065c01f8bd50076152c0598fa1019a01fc08a82cd00ca01240a6403f8eb20bf40948bd48073007c019803d003a050c00d893f049e2f6c0608379037500ce00f8b1d003e002402280390066007409f8273007a26ac4ad836f007e04d402587db02fa073402081551386108c05582c511ca053c104820f042e05d43f284fd05760354077404b86de1184080825902d207ec0104045803a1184004875906e2041c5528e2d09ee05bc0088c4f0b4e0c3c1c583a3025e214416d8e61044a0a2a01cc01d08c2007c004813f007a24fc02287db02fa010402580fd007202241a1404b9386222c4d587db02fa0c0c3b2834113f2108c1ee8bff041e085c19680cd01aa1fc4427804b12ea07145c0824301a217dc12882bb0dbe018c644404b85ee012c1c3837b012612c40c8404b874e0e8c397873d074213dc2d28190808b007c00e807d17b500f63e9801e803b007c013801f0212007406b813f0012007c01e87d30aa6078c3ed817d008200e4022834b0686024c04481c0808b07a4218403d807a042400e80d6807b04243e989f90fb605f401e8041839a15742558061048100f64e186650a4e0f7411882cf04fa0a82010c2fd0095007e00f898f072e249c3cf8021028223ec1488beb017221ec01e8245113d00f6227846102ce08a2010c01f131e0e5c493810900420abc44f4021803e263c1cb892700be04fc0048273028203ac0108945008e12ec2938c1109be15fc1f7897d0aba019c01e804103c2378a020c36f00ae021c05f403d85fa00543cf87a9044a2fac05280750cf9008600f898f0282007c4c78397181a249a00fc045001200840cb801f027e00f444f87cf131a03040278945009a25f413084ab07ea056c02085da809f061c17882fd18e203ec43b404d8852108c4c283dd0ec614d408f8b7f06162e140268200807b1d64004827308c22a14083803d1ed20cfc55281fb1c5a1f3c008893701522632022c24f0043007c09f8009124e0084022889f0f9e26340608985048a36cc17b894505fa02ac193827b07520d1c1ee8343074202e464580c912f9011600f846100121f3c4c6804504de25f2022c13f10de25e449387cf131a002454b804f008a007c230842900d2261421183dd011a25141b780dd02d2097c1ad81d502c1023602f830317fe083c10b8a45019a0234356879b0c22036c396408d87ba023427b84f515ba1cf41f586150bee19ec322408d8afe03da034c1e301520a4c102404f8ca2194c332834300d225f2025c25f03ad008600f8259124e017c09f886f0012008444f87cf131a077c4be80490cca) (ReplayFast.packedGroup 6 0x10401c83970092270c04480fd13f200fc47e834505fa0f540374051801a006c02681d1009201041cb803f11fa011401c807d011203f403a897500a201643ed89c313f2222c1ec82e7001a014c20d80a917fa11a47e58836807f00340208397008a00e4024807d011203f44fc81a5003600fc1bc806480eb0de4020406f801a02641ec83ab00f501964ba895b038a3f22026c24f0083006c020811d0fba035a020c0450092071c02040498fa6006a022c7dd0035010603a88b48073069402b806f04c2020c0c280391a5e02f200dc01b072e012200dc9270082006c44f87cf008901264c787cf00350106123801a80770d1c1878156803700344c6889f00fa010403c88e7003604242a080df0076046c2c78847012e138426e892704420fac25c830703c6032405283bb1dca0e4a01dc0630fa22ddc29d898f12fa1cac1cb80a50076249a00dc00d11ce018c44f807d009e00244c787d103720304024897d130a106c05483eb010e06140d280f10072006c2ab859302b100260318161024e031410882fd1d42002403280e3009a02fa043c00d113e239c72689450cbe01f44938377172607644af40798082263444f80e907d601e4084854101be2a44270858f023501e6006898d039a069c030806300fa013c06d819101de01fc044897d02b217d403c898f0fa203f4140871080f306ec4c6404182820d9c44f8041021215044c680e9049e0fac3fd8926808305041b3804f131a018c03e8061034e03a406d80ef008201fc04680d301f21d043a381c300f204040bd80b90af901f63e5807d0f8e263203ec7cb02061f2c3e88f5d00f902061c780c480fb023c3e280750f92005203ac18d127d01b600689c301fe23f44fc86d7049a016a00cc00d049a006436b805b00da078c1838553014e145a036c9f9002a27da035c17d002a23f2034c553038207e202ac00d049a006436b83a30172078c1d0811700aa270402d89f680ab0e3425884a7012601a402d8edd00ca0c3c02a406983022744032805480b7003432e8761083614c463982a5069213f41d5872704460e8a02cc00d011229a407e8049010222a2020c069030e01fa01dc0eb00760cc200dc04f09f61cf402784fb132a1d1c3a184c7183e066c09c809d07f500360068397003500c6066833d00d6137a00fc45b016a04b408f401b8036042400f8041001a058402c817f00da00c402d80eb05221ea42bf87e5184e2f0a02dc9270fba028a018c17f0036042402d816100b21a2c09b8131029204cc08681350412061c1f589f507c6039c0a984b9099e0fec01880eb00ea1f2c1ca81ef0d5101d608489850a4e137a018c92711c21f7400a80cf1d021f3433680308083006c006826b0326249c020806d82820032033c8e319e22f7202dc05b00ce053a026c7370642060c03e4025813e06ac03a401f801a0e5c026800d004a068c192816100b205fc00f87a90b2a0382012c04d001a00540d1817d0f9a05e4493400d809a02c4012800d01f600341464025804a03ec012828c803f04dc1ca830f015a007a006c00d00d900961a180630049007e0ce801e810b0fc40768a9e80db01b43988137068605740a2406d864a04dc1a181a0809b2d6c1cb804c80632d94018404d809a2d6a035c3eb00f901363ee8927034605e201dca9104120fac03a403381b2013c27b893700da05aa00dc01b02fe058c0728397034601c401987db02f100ce3ed89268037006c03580b1006600ec5ed817880670c940278137068600340de8063015e21643228145033606fc04383e4803f02540988030803702c4019804d0036032c00f80fa809b00cc058804d1bc900ce01d80b10fa2006c09e401f801a00ca00dc01b08c20c940278137014204fc05981a702e603440c8810f01aa131c19180b90b26007c2be80850366123c2f040d1809e04dc09f80b3034e05d416f810f052a0f8a026c04f02e6049402640cb864a006c09b855b026204bc08a8aeb030e06ac26383e501ea05da035c01b0142016a00dc06b01960f4401d801b02f204ac035813704c604fc0b281a700620c8c05e40cb832605840bf88fb0196006c0b08165026e05fc0b1868b009e239c3d4817f02c2013c2cc85a9077e0024597807d037e2742065c39702c2013c06580d1063e099c0c3816d03a612ba065c13702fe066c1cb868b183e215419080e6810f1a2c027813702c6021c21180cb01a501ae095806b0362071e0b0817f11f506c60bf8163034601341cb87d900e101ae01d806b116a063600d898e8257071c0bf81610f9223ea093c127128902a63388d0480d71e64035406180c205f2019c137037a0d0c019812b0152108a035c06b04121f4401d80b1031a2ffc773418d826e00340de8343022a0514176406b8fa200ec058832906ea01ac09ec7d302f101ae0978325026e04fc059806b021e097419184c70096164c05c8eab08bd04560d58187034e0c9409b804f15d60f9408a808701a60c3c1ca819d0061040660f804f064601e409e845f0ac605ec1a9857c81ab118409b804f020209dc12c81cb0e961d0c60f80d5021e06340d841c78076023c00d8e84821f013c05580ef01a503ee50a87db131d00e60878038817b034c0ac809d017900e607d80388013073c00440e381c60022072c0e50011070e5018008837f070c00441bd8492002208cc1190011)) (q (ReplayFast.packedGroup 6 0x4ec00d401d80361ec4006401798da001a00aca410019004e2c48006802312ec003400f8a72001a005c53d000d00262708006800b022400640038b1e001a000c0030fb60002001c003124e001c0a080eb1e89000e0ca8001800e0004009817c80030034003804100160d0400187dd000202dc002817d0ec21f2c01380090112011c01587d3111626ac47e803d13f214f425d841b04a61bd40148bdc8017003400187dd000200140be87cb004e0224004800b001e01b44ad400f8fa6000a005c01b0aa60c1c24c4003800600041be8927131e00540088017001a001c00d8321001e05f43e2802712fa096c1f481e500e600ec04d800b0bbd005e00a8011003a008200acaaf00020014004817c801712c4253811101250026001800b01d10006003817d0002033400480150fba14e40408926801300340038009002e1f7400080cd02fa1d84012801f0f96009c044802b0fa6222c4d588fd007a27e429e84bb18da106c129856900ce317441f401f802e1f740234009801a006c00b87dd000205f400487cb004e02243e9895b006623f200bc001124e263c5ad8007019a1f944af817d0f8a009c132825b12f90026030801b001a000c03181a7039a03a40af802f0d0e044c0cf82328003001c0be8013001a001c020817d001200941a087610022000400b81f10f96007c013808900561f4c44589ab007a27e429e84bb0836094c5ee84930053021401640278036018c11f8146803f00440234017801a001c020800102fa0024012801106821d840138017003e02243e5802b008e00a43e9888b135600f44fc853d0976106c37a825317ba124c016c1af1c4d00ae00d855304ad009e00087d311450006001801b001a0104003817d0012009400883410ec225e41be89270236239c00088771c2607c40d68c4f0f8a08540f38c61011225f413283e912be01a43f289851eee106c01b8bdc8003006c003886f12f2005c00f897d04b6079403b80010dea124c132817112be0c143c087e506fe0e0c16382990d2613541684025803601840e680e906de05bc17f83e28013001c0be8009002700543ee8539124e092c062400980120044009802100562e3c0be8063040e009c012402b80220084014c7d300d500860be806311ce25140108207004f12ac052870e802700443e58007001a006c1b9892711ce25140098c0d1cce07946104025801a01541d58c1d008d0086006892711ce25144ae8054803f018c0528024803b00440cc4013803600342a9855d124e239c4a2897d130a0c0c3d64011804e001a004c00302fa018c03081cd01d22d6c004800b8316042a004c01b001a069c02e802b046a0a3a003c1090007003400d8003003a004c37c81070012013c00381a5008a002c0778010803b006c083800908c20132009c01b001a00240278003020e072c230801304e6007400a8167089e00d47c8804915ba002c03f401d801a006c00f801300060024027800701120074019818e803b1f4c00e401f8f960076009800902362634006801b001206e44be8089009e000c08381cb08c21f1400e80fd130a00844a2831505fa007c01f4021801a0934103805a8027006c0018107009e00a417c400380421f6c00d8039005a00840048071002a03d408281c3009e134c03187cb0fa6318c4ad818701e227d4001801b0012118408c804f05fa012c009808a8073014c7b2802c8067006401e402d8036002402781cb008600843ed801b001a00b4004804f0396008403881b9011200cc2ab8039007a1f2c674801900a2256a029c0090042011e3e980468067006c0048071037200b4139804f0396118453280d918f613d40fd8add1216034c019801b04560024230804f035a06241db8c4f0e0a1762019c373006500b600d8009009e072c02180210fb600b2022c01b001a002402781cb08c20112016c02d11fa00e63e98020805b006c0048071009e072c030802c8043006c006800908c2013c01082730072041407a8db513fa070c0298015089e048402b800b02fe01fa029c01b001a00e44fe8db5020a0334010865f124e1d84004898f0f9e01c40dc808912fa3d944a28de91c26261420d832d0fca1ca44af86370472090c09140398036003401082730012118402781cb0072005422780458092036427b8add0016062460f4039931e1f3c006801b0012013c4c781cb00e206e4044897d007225146f48985008a155c3e28c8b00a302ec01d404580360034004804f0396118427a84f701a612e412985b90f8a00ea01cc0090372249c010827306820dcc01980f3001a006c139800908c2399c01c82bc8067006c0048461009e299406380328043006c4738021008a0374093404580360024230844f02ce036443b821f0242013c0e581fb01a6052c0b481268043006c4738927008a249c4c788e700421f3c038806100a1008600d800908c2263c47380c318062514709816906de1f1401040518036002402781cb08c206dc0aa80d31a5d00b600d800908c2013c01681a7036e034a004c009072e2d6a026c371035100263ec87dd00e21f444c787c90011012600d855b025100a6006801b02fa05440ad819700c20dc40e181b5005202aa022cf6501ba2512020c143003500fe07b84f880730234697819a8037006c0248091072e010200dc01b008a035c028800d0036011402681d100fa) (q (ReplayFast.packedGroup 3 0x3400081a500be005447e80090f96009c002803d001600644ad801f00520bf4015801d038627e400880068013003400a88fd000605f4031801b0002069402f800f002600241bc802912ea00844ad400980be0334016800907d603c200ac7d3000700047ae800102fa006c0d2805f00061f443e28027000a00544a280290056033400b8984802b05f400688e700020de44af87d10f8a009c185805507560052006c001001a05f43ed8001001a05f419487cf00450036012814d01d200341f1401b849e000200cc0190035001e0188006805b3e7400d402988b6006a006c01b02b60032012c151003500865c1800c803f) (ReplayFast.packedGroup 0 0x839700061f6c0ca800380020e5c001817d00c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480239 : (runProg 6 (evenMask 217) (s2480239,get4 s2480239 0) p2480239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h94 h96 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3390,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z853 65),Z4149,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1750,(R u121 Z2516 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3923,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1939 101),Z2686⟩,⟨⟨Z479,(R Z3999 u22 22),Z479,Z479⟩,Z1235,Z2188,Z2888⟩,⟨⟨Z638,(R Z4069 u96 96),Z638,Z638⟩,(R (R Z1471 u30 30) u157 157),Z2330,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,Z892,Z1799,Z2584⟩,⟨⟨(R u7 Z344 7),Z3946,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,Z2035,(R u101 Z2738 101)⟩,⟨⟨Z509,(R Z4016 u22 22),Z509,Z509⟩,(R u121 Z1277 121),Z2222,(R u57 Z2923 57)⟩,⟨⟨Z700,Z4088,Z700,Z700⟩,(R (R u94 Z1547 94) u96 96),Z2368,(R u94 Z3194 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z915,Z1860,Z2632⟩,⟨⟨(R u65 Z421 65),Z3964,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z2790⟩,⟨⟨Z545,Z4033,Z545,Z545⟩,Z1341,(R u60 Z2239 60),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z748 71),Z4110,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1592,Z2409,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z184,(R Z3901 u22 22),Z184,Z184⟩,Z950,(R u101 Z1899 101),Z2657⟩,⟨⟨Z454,Z3981,Z454,Z454⟩,Z1182,(R (R Z2143 u58 58) u170 170),Z2833⟩,⟨⟨Z587,Z4052,Z587,Z587⟩,Z1389,(R Z2273 u124 124),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z791,Z4131,Z791,Z791⟩,(R u37 (R u1 Z1678 1) 37),Z2468,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4154,Z864,Z864⟩,Z1754,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z327 71),Z3932,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1007,(R u37 (R u7 Z1971 7) 37),(R Z2697 u124 124)⟩,⟨⟨Z483,(R Z4003 u22 22),Z483,Z483⟩,(R u57 Z1245 57),(R Z2195 u171 171),Z2897⟩,⟨⟨(R Z649 u69 69),(R Z4073 u96 96),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u94 Z1483 94),Z2342,(R u121 Z3136 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,Z1818,Z2590⟩,⟨⟨(R u71 Z365 71),Z3951,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1070 u69 69),Z2053,Z2748⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,Z1288,Z2227,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z714 7),Z4096,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u94 Z1552 94) u96 96),Z2372,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,Z922,Z1868,Z2643⟩,⟨⟨(R u65 Z431 65),Z3968,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1146 7),(R u121 Z2100 121),Z2794⟩,⟨⟨Z551,Z4038,Z551,Z551⟩,(R (R Z1363 u28 28) u155 155),(R u60 Z2243 60),(R u121 Z2943 121)⟩,⟨⟨Z758,Z4115,Z758,Z758⟩,Z1598,Z2415,(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,Z961,(R u37 Z1906 37),Z2663⟩,⟨⟨Z458,Z3986,Z458,Z458⟩,Z1200,Z2152,Z2839⟩,⟨⟨Z595,Z4056,Z595,Z595⟩,Z1393,(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨⟨Z802,Z4135,Z802,Z802⟩,(R u101 (R u65 Z1704 65) 101),(R Z2482 u128 128),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,Z4160,Z878,Z878⟩,Z1759,Z2548⟩,⟨⟨(R u71 Z332 71),Z3938,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1020,(R u101 (R u71 Z1997 71) 101),(R u37 Z2708 37)⟩,⟨⟨Z487,(R Z4007 u22 22),Z487,Z487⟩,(R u57 Z1253 57),Z2207,(R Z2907 u128 128)⟩,⟨⟨Z665,(R Z4078 u96 96),Z665,Z665⟩,(R u94 Z1533 94),Z2353,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,(R Z1843 u164 164),Z2594⟩,⟨⟨(R u71 Z369 71),Z3955,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1104 94),Z2057,(R Z2776 u22 22)⟩,⟨⟨Z525,Z4024,Z525,Z525⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u60 Z2231 60),(R u121 Z2931 121)⟩,⟨⟨(R u7 Z725 7),Z4102,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1556,Z2377,Z3253⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,Z935,(R u37 (R Z1888 u5 5) 37),Z2647⟩,⟨⟨Z443,Z3972,Z443,Z443⟩,(R u71 Z1161 71),Z2112,Z2798⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4042,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1372,Z2254,(R u121 Z2978 121)⟩,⟨⟨Z770,Z4119,Z770,Z770⟩,(R Z1603 u96 96),Z2430,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨Z285,(R Z3910 u96 96),Z285,Z285⟩,Z969,(R u37 Z1913 37),(R u60 Z2667 60)⟩,⟨⟨Z467,Z3990,Z467,Z467⟩,Z1209,Z2160,Z2850⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1434,(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨⟨Z811,Z4140,Z811,Z811⟩,Z1727,(R Z2486 u128 128),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u22 22),Z4167,(R Z885 u22 22),(R Z885 u22 22)⟩,Z1765,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z339 7),Z3942,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1046 u5 5) u22 22),Z2022,(R u37 Z2719 37)⟩,⟨⟨Z497,(R Z4011 u22 22),Z497,Z497⟩,(R u121 Z1270 121),Z2218,(R Z2911 u128 128)⟩,⟨⟨(R u94 Z684 94),Z4083,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1543 94),Z2361,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3691,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z908,Z1849,(R Z2619 u179 179)⟩,⟨⟨(R u1 Z389 1),Z3960,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1125,Z2064,Z2783⟩,⟨⟨Z535,Z4028,Z535,Z535⟩,(R u94 Z1326 94),(R u60 Z2235 60),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z740 71),Z4106,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1566,Z2382,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z178,Z3896,Z178,Z178⟩,Z944,(R u101 Z1892 101),(R u60 Z2652 60)⟩,⟨⟨Z450,Z3976,Z450,Z450⟩,(R u71 Z1169 71),Z2135,Z2807⟩,⟨⟨Z576,Z4046,Z576,Z576⟩,Z1381,Z2262,(R u121 Z2982 121)⟩,⟨⟨Z777,Z4125,Z777,Z777⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2462,(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3917,(R Z297 u69 69),(R Z297 u69 69)⟩,Z982,(R u101 Z1935 101),Z2679⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,Z1221,Z2167,Z2859⟩,⟨⟨Z626,(R Z4065 u96 96),Z626,Z626⟩,Z1447,(R u101 Z2320 101),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z845 65),Z4145,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1734,(R u57 Z2493 57),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4151,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1751,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z319 71),Z3924,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1001,(R u101 Z1940 101),Z2689⟩,⟨⟨Z480,(R Z4000 u22 22),Z480,Z480⟩,(R u57 Z1239 57),(R Z2191 u171 171),Z2889⟩,⟨⟨Z644,(R Z4070 u96 96),Z644,Z644⟩,(R (R Z1472 u30 30) u157 157),Z2335,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1813,Z2587⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,Z2048,(R u101 Z2740 101)⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R u121 Z1279 121),Z2223,(R u57 Z2924 57)⟩,⟨⟨Z705,Z4089,Z705,Z705⟩,(R (R u94 Z1548 94) u96 96),Z2369,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z917,Z1865,Z2639⟩,⟨⟨(R u65 Z422 65),(R Z3965 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z2791⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,Z1355,(R u60 Z2240 60),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z749 71),Z4112,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1594,Z2411,Z3263⟩⟩,⟨⟨⟨Z185,(R Z3902 u22 22),Z185,Z185⟩,Z952,(R u101 Z1901 101),(R u60 Z2658 60)⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,Z1187,Z2144,Z2834⟩,⟨⟨Z589,Z4053,Z589,Z589⟩,Z1390,(R Z2274 u124 124),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z795,Z4132,Z795,Z795⟩,(R u101 (R u65 Z1692 65) 101),Z2472,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4156,Z866,Z866⟩,Z1755,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z328 71),Z3935,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R Z2698 u124 124)⟩,⟨⟨Z484,(R Z4004 u22 22),Z484,Z484⟩,(R u57 Z1248 57),Z2197,Z2901⟩,⟨⟨(R Z651 u69 69),(R Z4074 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2346,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R Z1839 u164 164),Z2591⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1072 u69 69),Z2054,Z2753⟩,⟨⟨Z520,Z4021,Z520,Z520⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2228,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z716 7),Z4099,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,Z2373,Z3211⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,Z924,Z1869,Z2644⟩,⟨⟨Z436,Z3969,Z436,Z436⟩,(R u7 Z1148 7),(R u121 Z2102 121),Z2795⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,(R (R Z1364 u28 28) u155 155),Z2250,(R u121 Z2944 121)⟩,⟨⟨Z759,Z4116,Z759,Z759⟩,(R Z1600 u96 96),Z2418,(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨⟨Z189,Z3906,Z189,Z189⟩,Z964,(R u37 Z1908 37),(R u60 Z2664 60)⟩,⟨⟨Z459,Z3987,Z459,Z459⟩,Z1201,Z2157,Z2841⟩,⟨⟨Z596,Z4057,Z596,Z596⟩,Z1422,(R u101 Z2304 101),(R u57 Z3014 57)⟩,⟨⟨(R Z805 u96 96),Z4136,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1712,Z2483,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,Z4161,Z879,Z879⟩,Z1760,Z2560⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3939,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1021,(R u101 (R u71 Z1999 71) 101),(R u37 Z2710 37)⟩,⟨⟨Z491,(R Z4008 u22 22),Z491,Z491⟩,(R u57 Z1254 57),Z2213,Z2908⟩,⟨⟨(R (R Z675 u30 30) u142 142),Z4079,(R (R Z675 u30 30) u142 142),(R (R Z675 u30 30) u142 142)⟩,(R u94 Z1534 94),Z2356,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,Z905,(R Z1844 u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u71 Z370 71),Z3956,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u94 Z1107 94),Z2059,(R Z2777 u22 22)⟩,⟨⟨Z526,Z4025,Z526,Z526⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2232,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z733 71),Z4103,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1560,Z2378,Z3254⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z938,(R u101 Z1889 101),(R u60 Z2649 60)⟩,⟨⟨Z444,Z3973,Z444,Z444⟩,(R u71 Z1163 71),Z2117,Z2799⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4043,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1373,Z2256,(R u121 Z2979 121)⟩,⟨⟨Z771,Z4120,Z771,Z771⟩,Z1614,Z2432,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨Z288,Z3914,Z288,Z288⟩,Z970,(R u101 Z1932 101),Z2674⟩,⟨⟨Z469,Z3991,Z469,Z469⟩,Z1212,Z2164,Z2855⟩,⟨⟨Z602,Z4061,Z602,Z602⟩,(R (R Z1442 u96 96) u124 124),(R u101 Z2313 101),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z814 1),Z4141,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1728,(R Z2487 u128 128),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z887 u22 22),Z1773,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),Z3943,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,Z2023,(R u101 Z2729 101)⟩,⟨⟨Z499,(R Z4012 u22 22),Z499,Z499⟩,(R u121 Z1271 121),Z2219,(R u57 Z2920 57)⟩,⟨⟨(R u94 Z688 94),Z4085,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u94 Z1544 94),Z2362,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z909,Z1852,Z2624⟩,⟨⟨(R u1 Z398 1),(R Z3961 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,(R u57 Z2067 57),Z2784⟩,⟨⟨Z538,Z4029,Z538,Z538⟩,(R u94 Z1327 94),Z2236,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z742 71),Z4107,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1579,Z2383,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z179,Z3897,Z179,Z179⟩,Z945,(R u101 Z1895 101),Z2654⟩,⟨⟨Z451,Z3978,Z451,Z451⟩,(R u71 Z1172 71),(R (R Z2138 u58 58) u170 170),Z2811⟩,⟨⟨Z581,Z4048,Z581,Z581⟩,Z1384,Z2264,(R Z2998 u124 124)⟩,⟨⟨Z782,Z4128,Z782,Z782⟩,(R u37 (R u1 Z1666 1) 37),Z2463,(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3919,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1936 101),Z2680⟩,⟨⟨Z476,Z3995,Z476,Z476⟩,Z1224,Z2168,Z2862⟩,⟨⟨Z632,(R Z4066 u96 96),Z632,Z632⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2322 101),Z3105⟩,⟨⟨(R u65 Z847 65),Z4146,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1735,(R u57 Z2497 57),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4152,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1752,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1004,Z1957,Z2692⟩,⟨⟨Z481,(R Z4001 u22 22),Z481,Z481⟩,(R u57 Z1242 57),(R Z2193 u171 171),Z2891⟩,⟨⟨(R Z646 u69 69),(R Z4071 u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1475 94),Z2336,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,Z895,Z1814,Z2588⟩,⟨⟨(R u71 Z363 71),Z3948,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1060,Z2049,(R u101 Z2742 101)⟩,⟨⟨Z514,Z4018,Z514,Z514⟩,(R u121 Z1280 121),Z2225,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z710 7),Z4090,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R u94 Z1549 94) u96 96),Z2370,(R u94 Z3203 94)⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,Z919,Z1866,Z2641⟩,⟨⟨(R u65 Z424 65),Z3966,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1141 7),(R u121 Z2093 121),Z2792⟩,⟨⟨Z547,(R Z4035 u96 96),Z547,Z547⟩,Z1358,Z2241,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z751 71),Z4113,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1595,Z2412,(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨⟨Z186,Z3903,Z186,Z186⟩,Z954,(R u101 (R Z1904 u69 69) 101),(R u60 Z2661 60)⟩,⟨⟨Z456,Z3983,Z456,Z456⟩,Z1189,Z2147,Z2836⟩,⟨⟨Z593,Z4054,Z593,Z593⟩,Z1391,(R Z2275 u124 124),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z797,Z4133,Z797,Z797⟩,(R u101 (R u65 Z1698 65) 101),Z2474,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4157,Z868,Z868⟩,Z1756,Z2537⟩,⟨⟨(R u71 Z330 71),Z3936,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,(R u37 (R u7 Z1974 7) 37),Z2700⟩,⟨⟨Z485,(R Z4005 u22 22),Z485,Z485⟩,(R u57 Z1250 57),Z2198,Z2904⟩,⟨⟨Z652,(R Z4075 u96 96),Z652,Z652⟩,(R u94 Z1531 94),Z2347,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,Z902,(R Z1840 u164 164),Z2592⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1073 u69 69),Z2055,Z2758⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u60 Z2229 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z722 7),Z4100,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1554,Z2374,Z3231⟩⟩,⟨⟨⟨Z158,Z3824,Z158,Z158⟩,Z926,Z1870,Z2645⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,(R u7 Z1149 7),(R u121 Z2106 121),Z2796⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4040,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R (R Z1365 u28 28) u155 155),Z2251,(R u121 Z2945 121)⟩,⟨⟨Z764,Z4117,Z764,Z764⟩,(R Z1601 u96 96),Z2420,(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z190,Z3908,Z190,Z190⟩,Z966,(R u37 Z1910 37),(R u60 Z2665 60)⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,(R Z1205 u22 22),Z2158,Z2843⟩,⟨⟨Z597,Z4058,Z597,Z597⟩,Z1423,(R u101 Z2307 101),(R u57 Z3015 57)⟩,⟨⟨(R Z807 u96 96),Z4138,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1724,(R Z2484 u128 128),Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3524,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4163,Z880,Z880⟩,Z1761,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z334,Z3940,Z334,Z334⟩,Z1022,(R u101 (R u71 Z2000 71) 101),(R u37 Z2712 37)⟩,⟨⟨Z493,(R Z4009 u22 22),Z493,Z493⟩,(R u121 Z1265 121),Z2214,(R Z2909 u128 128)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4080,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R u94 Z1535 94),Z2358,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z906,Z1845,(R Z2616 u179 179)⟩,⟨⟨Z386,Z3958,Z386,Z386⟩,(R u94 Z1113 94),Z2060,Z2780⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,(R u94 Z1320 94),(R u60 Z2233 60),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z736 71),Z4104,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1564,Z2380,Z3255⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,Z940,(R u101 Z1890 101),Z2650⟩,⟨⟨Z446,Z3974,Z446,Z446⟩,(R u71 Z1165 71),Z2124,Z2802⟩,⟨⟨Z573,Z4044,Z573,Z573⟩,Z1378,Z2258,(R u121 Z2980 121)⟩,⟨⟨Z775,Z4121,Z775,Z775⟩,(R u64 Z1615 64),Z2434,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z289,Z3915,Z289,Z289⟩,Z973,(R u101 Z1933 101),Z2676⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,Z1215,Z2165,Z2857⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,(R (R Z1443 u96 96) u124 124),(R u101 Z2316 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1729,Z2488,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z889 u22 22),Z1787,Z2573⟩,⟨⟨(R u7 Z341 7),Z3944,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1053,Z2028,(R u101 Z2732 101)⟩,⟨⟨Z500,(R Z4013 u22 22),Z500,Z500⟩,(R u121 Z1274 121),Z2220,(R u57 Z2921 57)⟩,⟨⟨(R u94 Z690 94),Z4086,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u94 Z1545 94),Z2366,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z910,Z1854,Z2626⟩,⟨⟨(R u65 Z415 65),Z3962,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1132 7),(R u57 Z2070 57),Z2786⟩,⟨⟨Z540,Z4030,Z540,Z540⟩,(R u94 Z1331 94),(R u60 Z2237 60),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z745 71),Z4108,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1590,Z2389,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z181,Z3898,Z181,Z181⟩,Z947,(R u101 Z1896 101),(R u60 Z2655 60)⟩,⟨⟨Z452,Z3979,Z452,Z452⟩,(R u71 Z1174 71),(R (R Z2140 u58 58) u170 170),Z2813⟩,⟨⟨Z583,Z4049,Z583,Z583⟩,Z1385,Z2267,Z2999⟩,⟨⟨Z785,Z4129,Z785,Z785⟩,(R u37 (R u1 Z1672 1) 37),Z2465,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3920,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1937 101),Z2683⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,Z1227,Z2169,(R Z2882 u184 184)⟩,⟨⟨Z635,(R Z4067 u96 96),Z635,Z635⟩,(R (R Z1469 u30 30) u157 157),Z2325,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z849 65),Z4147,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1737,(R u57 Z2499 57),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4153,Z859,Z859⟩,Z1753,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z321 71),Z3928,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1005,(R u37 (R u7 Z1962 7) 37),(R Z2694 u124 124)⟩,⟨⟨Z482,(R (R Z4002 u22 22) u96 96),Z482,Z482⟩,(R u57 Z1244 57),(R Z2194 u171 171),Z2892⟩,⟨⟨(R Z647 u69 69),(R Z4072 u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u94 Z1476 94),Z2340,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1817,Z2589⟩,⟨⟨(R u71 Z364 71),Z3949,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1062,Z2051,(R u101 Z2745 101)⟩,⟨⟨Z515,(R Z4019 u96 96),Z515,Z515⟩,Z1282,(R u60 Z2226 60),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z713 7),Z4092,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u94 Z1550 94) u96 96),Z2371,(R u94 Z3204 94)⟩⟩,⟨⟨⟨Z155,Z3816,Z155,Z155⟩,Z921,Z1867,Z2642⟩,⟨⟨(R u65 Z430 65),Z3967,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1143 7),(R u121 Z2096 121),Z2793⟩,⟨⟨Z548,Z4037,Z548,Z548⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2242 60),(R u121 Z2942 121)⟩,⟨⟨Z754,Z4114,Z754,Z754⟩,Z1597,Z2414,(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,Z958,Z1905,(R u60 Z2662 60)⟩,⟨⟨Z457,(R Z3984 u96 96),Z457,Z457⟩,Z1199,Z2148,Z2837⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,Z1392,Z2276,(R u57 Z3012 57)⟩,⟨⟨Z799,Z4134,Z799,Z799⟩,(R u101 (R u65 Z1703 65) 101),Z2479,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4158,Z873,Z873⟩,Z1758,Z2541⟩,⟨⟨(R u71 Z331 71),Z3937,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u37 Z2703 37)⟩,⟨⟨Z486,(R Z4006 u22 22),Z486,Z486⟩,(R u57 Z1251 57),Z2201,(R Z2906 u128 128)⟩,⟨⟨Z653,(R Z4077 u96 96),Z653,Z653⟩,(R u94 Z1532 94),Z2348,(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,(R Z1842 u164 164),Z2593⟩,⟨⟨(R u71 Z368 71),Z3954,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1075 u69 69),Z2056,Z2770⟩,⟨⟨Z523,Z4023,Z523,Z523⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2230,(R u121 Z2930 121)⟩,⟨⟨(R u7 Z723 7),Z4101,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,Z2375,Z3251⟩⟩,⟨⟨⟨Z159,Z3825,Z159,Z159⟩,Z932,(R u37 Z1873 37),Z2646⟩,⟨⟨Z441,Z3971,Z441,Z441⟩,(R u71 Z1158 71),(R u121 Z2109 121),Z2797⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4041,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R (R Z1366 u28 28) u155 155),Z2253,(R u121 Z2977 121)⟩,⟨⟨Z769,Z4118,Z769,Z769⟩,(R Z1602 u96 96),Z2427,(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨⟨Z284,(R Z3909 u96 96),Z284,Z284⟩,Z968,(R u37 Z1911 37),Z2666⟩,⟨⟨Z462,Z3989,Z462,Z462⟩,(R Z1206 u22 22),Z2159,Z2847⟩,⟨⟨Z598,Z4059,Z598,Z598⟩,Z1428,(R u101 Z2310 101),(R u121 Z3036 121)⟩,⟨⟨(R Z810 u96 96),Z4139,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1726,(R Z2485 u128 128),Z3325⟩⟩⟩,⟨⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨Z884,Z4164,Z884,Z884⟩,Z1763,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z335 7),(R Z3941 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1023,Z2011,(R u37 Z2716 37)⟩,⟨⟨Z496,(R Z4010 u22 22),Z496,Z496⟩,(R u121 Z1268 121),Z2217,(R Z2910 u128 128)⟩,⟨⟨(R u94 Z681 94),Z4081,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1536 94),Z2359,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z907,Z1848,(R Z2618 u179 179)⟩,⟨⟨Z387,Z3959,Z387,Z387⟩,(R u94 Z1120 94),Z2061,Z2781⟩,⟨⟨Z531,Z4027,Z531,Z531⟩,(R u94 Z1325 94),Z2234,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z739 71),Z4105,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1565,Z2381,Z3257⟩⟩,⟨⟨⟨Z164,Z3895,Z164,Z164⟩,Z943,(R u101 Z1891 101),Z2651⟩,⟨⟨Z447,Z3975,Z447,Z447⟩,(R u71 Z1167 71),Z2126,Z2806⟩,⟨⟨Z574,Z4045,Z574,Z574⟩,Z1379,Z2260,(R u121 Z2981 121)⟩,⟨⟨Z776,Z4124,Z776,Z776⟩,(R u64 Z1626 64),Z2435,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z290,Z3916,Z290,Z290⟩,Z976,(R u101 Z1934 101),Z2677⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,Z1220,Z2166,Z2858⟩,⟨⟨(R Z621 u5 5),Z4064,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1446 u96 96) u124 124),(R u101 Z2317 101),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z843 65),Z4143,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1732,(R u57 Z2490 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,Z891,Z1791,Z2577⟩,⟨⟨(R u7 Z342 7),(R Z3945 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1054,Z2029,(R u101 Z2736 101)⟩,⟨⟨Z503,(R Z4015 u22 22),Z503,Z503⟩,(R u121 Z1276 121),Z2221,(R u57 Z2922 57)⟩,⟨⟨(R u94 Z695 94),Z4087,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u94 Z1546 94),Z2367,(R u94 Z3193 94)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z913,Z1858,Z2627⟩,⟨⟨(R u65 Z418 65),Z3963,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2788⟩,⟨⟨Z541,Z4032,Z541,Z541⟩,Z1338,Z2238,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z746 71),Z4109,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1591,Z2406,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z183,Z3900,Z183,Z183⟩,Z948,(R u101 Z1898 101),(R u60 Z2656 60)⟩,⟨⟨Z453,(R Z3980 u22 22),Z453,Z453⟩,(R u71 Z1175 71),(R (R Z2141 u58 58) u170 170),Z2830⟩,⟨⟨Z586,(R Z4050 u96 96),Z586,Z586⟩,Z1388,(R Z2270 u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z788,Z4130,Z788,Z788⟩,(R u37 (R u1 Z1677 1) 37),Z2466,Z3317⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3922,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1938 101),Z2685⟩,⟨⟨Z478,Z3998,Z478,Z478⟩,(R Z1229 u96 96),Z2170,Z2886⟩,⟨⟨Z637,(R Z4068 u96 96),Z637,Z637⟩,(R (R Z1470 u30 30) u157 157),Z2329,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z851 65),Z4148,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1749,(R u57 Z2503 57),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
