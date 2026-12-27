import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2446918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123157516910646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 9002984002601856041108) (lf 974951)) (node (node (lf 1140957193) (lf 138553498501216) (lf 1140957193) (lf 1140957193)) (lf 12416639157) (lf 68725718605853) (lf 3547567)) (node (lf 10330573011789929414664) (lf 140200551833759) (lf 13134550210374361710628) (lf 3391845)) (node (lf 55528088969251) (lf 1925325) (lf 15906676909) (lf 11544002588))) (node (node (node (lf 11074084997) (lf 13423370312) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 8191327264458147414166) (lf 2056315)) (node (lf 1220629) (lf 9224227824150619963546) (lf 139103053717709) (lf 3522841)) (node (lf 120409073885339) (lf 55531042054213) (lf 131407143526599) (lf 3187075)) (node (lf 125906229502117) (lf 15906611405) (lf 17114718383) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 12550824099) (lf 6510288981) (lf 14020088513050138345532)) (node (lf 117108257235077) (lf 139100906021037) (lf 123710025162911) (lf 3473719)) (node (lf 4228112407) (lf 98530627489893313900199942) (lf 57731139051561) (lf 13422878792)) (node (lf 100617059377319) (lf 15101206729) (lf 974899) (lf 12483657786))) (node (node (node (lf 112711552966797) (lf 16913129596) (lf 112711552966797) (lf 112711552966797)) (lf 9002839869819446395028) (lf 119311307448473) (lf 1148555360443678910)) (node (lf 118207768879251) (lf 11732696719070832476190) (lf 1859683) (lf 3195211)) (node (lf 1286289) (lf 114912455598217) (lf 15906726059) (lf 92369177608216)) (node (lf 1044936279962468516) (lf 8043744303020015894674) (lf 2023603) (lf 12080242740)))) (node (node (node (node (lf 1597573) (lf 139650191573046) (lf 1597573) (lf 1597573)) (lf 846771849111306380) (lf 48934106587159) (lf 8523800631)) (node (node (lf 14026940557) (lf 139653278580836) (lf 14026940557) (lf 14026940557)) (lf 12416639129) (lf 123709890978005) (lf 3227913)) (node (lf 10268893321) (lf 1564857) (lf 130307497435301) (lf 3539301)) (node (lf 99517145063587) (lf 1925315) (lf 139104127590605) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (lf 3691421747) (lf 9076798001593970114710) (lf 16980599019)) (node (lf 46731190542357) (lf 33539064504349) (lf 9298167940976811344076) (lf 3375401)) (node (lf 981871590655615122) (lf 125907840344261) (lf 8781695141208057757862) (lf 3441021)) (node (lf 8412526040113757855906) (lf 647239) (lf 9372022478413690945710) (lf 109962437656616))) (node (node (node (lf 79791760605864921497911300) (lf 126457259802696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11363464594523139899412) (lf 5973385241) (lf 1139548161054703836)) (node (lf 117110136348821) (lf 16980091061) (lf 140202699612319) (lf 3211583)) (node (lf 1826975) (lf 8486466157489704943750) (lf 128108608659625) (lf 14228185172)) (node (lf 127005875364007) (lf 8265082710607389065360) (lf 811091) (lf 1695916))) (node (node (node (lf 647199) (lf 123159530176596) (lf 647199) (lf 647199)) (lf 34638307680279) (lf 1008925627771322520) (lf 1040509)) (node (lf 100615985488019) (lf 12819325087) (lf 15504023779) (lf 3424597)) (node (lf 1843345) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 102264782405656)) (node (lf 1044936279962452104) (lf 48933972254741) (lf 1859795) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 13893058618) (lf 1597587) (lf 1597587)) (lf 1062952877763625100) (lf 103367511405016791359471638) (lf 17114783975)) (node (lf 1543675923) (lf 101716973658265) (lf 121510733455517) (lf 3293455)) (node (lf 14563877001) (lf 581699) (lf 9003056068993060733092) (lf 3539303)) (node (lf 125906229436579) (lf 7315497029) (lf 9298226494919463764140) (lf 116558702215196))) (node (node (node (lf 73735) (lf 15301640259) (lf 73735) (lf 73735)) (lf 3691405331) (lf 5973401685) (lf 17114816731)) (node (lf 99516071190675) (lf 12685107381) (lf 9298154428528259072156) (lf 3375413)) (node (lf 10478164998020038557708) (lf 125908377247941) (lf 1908841) (lf 11275395112)) (node (lf 8412526040113757855876) (lf 1695943) (lf 15973843176) (lf 117659019165736))) (node (node (node (lf 110511187435657) (lf 14228774996) (lf 110511187435657) (lf 110511187435657)) (lf 11363464594523139899412) (lf 123709622509781) (lf 9335178535360133824700)) (node (lf 1237015) (lf 139100905971885) (lf 1843297) (lf 3195205)) (node (lf 12819095703) (lf 57729259970569) (lf 15638241481) (lf 15033491552)) (node (lf 1384489) (lf 5704933395) (lf 2023669) (lf 15302230116))) (node (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (lf 11437512780695877238806) (lf 16846135515) (lf 3195139)) (node (lf 6715326495144419672198) (lf 17114325175) (lf 15504007331) (lf 3359063)) (node (lf 12013838499) (lf 8560262142083443753096) (lf 15906726117) (lf 13892780056)) (node (lf 129204361732267) (lf 12544200349672429617172) (lf 16980549861) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 125356808634426) (lf 1409359877) (lf 1409359877)) (lf 11745452199) (lf 135804250415255) (lf 16577781943)) (node (lf 12013707411) (lf 105016045559979) (lf 123709890928797) (lf 3375385)) (node (lf 10404369013426501148690) (lf 1630403) (lf 108203214782563847118798918) (lf 3359091)) (node (lf 99517145063557) (lf 14027432077) (lf 17114718443) (lf 126454307012636))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 12148170899) (lf 5973401673) (lf 2072701)) (node (lf 117110136283283) (lf 103916399665325) (lf 123710025195735) (lf 3506485)) (node (lf 10537312397) (lf 8412634141899923931268) (lf 7047274537) (lf 12214255623)) (node (lf 56628540153895) (lf 123709085556937) (lf 15839592656) (lf 138549740404776))) (node (node (node (lf 7379382255801213173892) (lf 15034081376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 103915996881045) (lf 123709622509721) (lf 140204578824415)) (node (lf 47832447049751) (lf 1564735) (lf 15101321433) (lf 3375433)) (node (lf 1302681) (lf 114912455614661) (lf 1925227) (lf 16912539772)) (node (lf 101716168319113) (lf 14295916691) (lf 2007219) (lf 100067638165556))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 9076653869361651925142) (lf 14967070875) (lf 3350935)) (node (lf 48929945346069) (lf 140200551866551) (lf 57731139264581) (lf 3318163)) (node (lf 15235080355) (lf 12175328519692063703106) (lf 130307900350637) (lf 125354526933016)) (node (lf 102816082649251) (lf 121510330671253) (lf 16443547829) (lf 12214460470))))) (node (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 1053944579064422562) (lf 9003002017000365523092) (lf 974935)) (node (node (lf 3288473613) (lf 139653010145376) (lf 3288473613) (lf 3288473613)) (lf 101717107974313) (lf 68725987057749) (lf 3383707)) (node (lf 1261056275853262856) (lf 9371806279240076607646) (lf 13134568226422339960868) (lf 3424613)) (node (lf 55528894308389) (lf 1794255) (lf 16980484301) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 1597519) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 9076798002144061571222) (lf 8389615675)) (node (lf 29138736029715) (lf 9224218816401005428890) (lf 121510330736797) (lf 3195163)) (node (lf 102815008776339) (lf 55531042021381) (lf 135805726941383) (lf 3219847)) (node (lf 125905692565637) (lf 14832738445) (lf 140203773485287) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 117661166649416) (lf 22541666164741) (lf 22541666164741)) (lf 12550824083) (lf 53332287332377) (lf 139105067049149)) (node (lf 117110136316053) (lf 139100906021021) (lf 140202833862815) (lf 3522871)) (node (lf 1302683) (lf 127008023060679) (lf 7047028777) (lf 1105999)) (node (lf 127005338443943) (lf 123709085524113) (lf 1007715) (lf 1597612))) (node (node (node (lf 918820095555379332) (lf 17046683727) (lf 918820095555379332) (lf 918820095555379332)) (lf 9002857884217955877012) (lf 123709622395033) (lf 1148555360443547838)) (node (lf 100615985504407) (lf 11732696719070564040734) (lf 6913040483) (lf 3244363)) (node (lf 1843357) (lf 128107668906181) (lf 16040943843) (lf 11543969816)) (node (lf 1044928033423917192) (lf 1744981) (lf 2056419) (lf 13893009460)))) (node (node (node (node (lf 1204359) (lf 13087752250) (lf 1204359) (lf 1204359)) (lf 1062952877763674276) (lf 48934106488855) (lf 7986798679)) (node (node (lf 1187977) (lf 138553901154406) (lf 1187977) (lf 1187977)) (lf 101717107875993) (lf 139103322218715) (lf 3162383)) (node (lf 119309428007063) (lf 1548473) (lf 9003074085041039229124) (lf 3359079)) (node (lf 125905424130211) (lf 1925339) (lf 139104127590573) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (lf 3959857203) (lf 1777753) (lf 16980599003)) (node (lf 46730922074117) (lf 68723570860085) (lf 8265136760400524181660) (lf 3457321)) (node (lf 981886983952621714) (lf 125908377215173) (lf 9076843046387410583718) (lf 3383707)) (node (lf 8412490009117514285188) (lf 778319) (lf 16040960233) (lf 11274936360))) (node (node (node (lf 92919001325701) (lf 138551887888456) (lf 92919001325701) (lf 92919001325701)) (lf 1387141674136125476) (lf 6510288969) (lf 1139548161054703804)) (node (lf 117110136283269) (lf 12684992669) (lf 140202699579551) (lf 3350935)) (node (lf 10671579287) (lf 1646665) (lf 15638257865) (lf 14362001415)) (node (lf 6715398561535624495238) (lf 1728595) (lf 811059) (lf 14228488276))) (node (node (node (lf 647215) (lf 125358553464916) (lf 647215) (lf 647215)) (lf 11437260579116744491030) (lf 6107586587) (lf 8523849825)) (node (lf 118208171532435) (lf 17114325179) (lf 15772459235) (lf 3473749)) (node (lf 1008893188419813520) (lf 8560226109437932765320) (lf 1941613) (lf 13087473688)) (node (lf 1400875) (lf 12544200349672429731908) (lf 1859763) (lf 125356405981236)))) (node (node (node (node (lf 1597603) (lf 116560715481146) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 119311441748119) (lf 17114783959)) (node (lf 1812127763) (lf 12416524441) (lf 139103053766813) (lf 3326223)) (node (lf 7969822186296669536392) (lf 680003) (lf 9003074083391570215076) (lf 3309935)) (node (lf 99517413531813) (lf 14027432133) (lf 1957999) (lf 117658213859356))) (node (node (node (lf 188423) (lf 15302418532) (lf 188423) (lf 188423)) (lf 12282405043) (lf 48934106603545) (lf 17114816699)) (node (lf 117108257235091) (lf 12685107373) (lf 9298167940976408625308) (lf 3391797)) (node (lf 10537361549) (lf 125907840311429) (lf 7047274597) (lf 1409031)) (node (lf 1368103) (lf 1827023) (lf 130857723298000) (lf 123156577386536))) (node (node (node (lf 110512261177481) (lf 14362001487) (lf 110512261177481) (lf 110512261177481)) (lf 1387141674136010772) (lf 119311441764553) (lf 1139544861982818492)) (node (lf 30238247673875) (lf 139100905971869) (lf 12986944728738600517712) (lf 3211591)) (node (lf 14966579351) (lf 99135754527527676485877828) (lf 15638241449) (lf 15301640199)) (node (lf 10920940892388331929636) (lf 102157552558725185994768402) (lf 2056437) (lf 15436447846))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 11437512784544503480342) (lf 14832853147) (lf 3227907)) (node (lf 7895918115861830975622) (lf 17114325167) (lf 15772442787) (lf 3408215)) (node (lf 15235063971) (lf 647245) (lf 16980484331) (lf 116558433779736)) (node (lf 102815948431523) (lf 117112149942421) (lf 16980549845) (lf 102266795671606)))) (node (node (node (node (lf 4630585349) (lf 126456320278586) (lf 4630585349) (lf 4630585349)) (lf 12819226795) (lf 122609976631495) (lf 16577650871)) (node (lf 10403111059) (lf 7010609527555859234970) (lf 139103322218701) (lf 3408153)) (node (lf 102815008792731) (lf 1728707) (lf 108203214782563847118798886) (lf 3391859)) (node (lf 125906229469349) (lf 14832738501) (lf 16040943791) (lf 138548935098396))) (node (node (node (lf 1237127) (lf 17046683715) (lf 1237127) (lf 1237127)) (lf 12550856883) (lf 48934106505241) (lf 8389615725)) (node (lf 99516339658901) (lf 103916399665309) (lf 140202833862875) (lf 3522869)) (node (lf 12684861589) (lf 8412670172895966150788) (lf 57731273269289) (lf 12214919222)) (node (lf 30239724199971) (lf 14027432137) (lf 1007735) (lf 139649252048936))) (node (node (node (lf 1155085) (lf 15301640271) (lf 1155085) (lf 1155085)) (lf 6936804533563976614036) (lf 119311441666201) (lf 140204578693311)) (node (lf 84023517438318590189256710) (lf 34638576148527) (lf 15101321425) (lf 3408201)) (node (lf 1843359) (lf 110514274869385) (lf 7449976939) (lf 17046683655)) (node (lf 128105521160357) (lf 14698602707) (lf 2056439) (lf 102266661453876))) (node (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 9076626847213796245654) (lf 9224371956933029675162) (lf 3449251)) (node (lf 48929945346057) (lf 140200551866543) (lf 59930430971973) (lf 3490145)) (node (lf 12013887651) (lf 1695949) (lf 139104127639725) (lf 126454038577176)) (node (lf 129205167055019) (lf 9003002018649834406084) (lf 16443416757) (lf 13893025846))))) (node (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 130303739125925) (lf 9003002018649834291348) (lf 974903)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 101717107974297) (lf 53332555767837) (lf 3178761)) (node (lf 1261056275853246472) (lf 12819341497) (lf 130307766132901) (lf 3457381)) (node (lf 55528088969221) (lf 1925327) (lf 16980484269) (lf 100066027552796))) (node (node (node (lf 10000375941) (lf 14227767363) (lf 10000375941) (lf 10000375941)) (lf 167129056133136) (lf 9076770979996205891734) (lf 8523833403)) (node (lf 46730922074131) (lf 9224227823600260169882) (lf 139103053717661) (lf 3490077)) (node (lf 120409073868947) (lf 97926090784102505085681668) (lf 9076870068535266394310) (lf 3391869)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 140203773485231) (lf 102265856147496))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 6863008549520194945170) (lf 5973385289) (lf 139104664527069)) (node (lf 99516339626117) (lf 12685058221) (lf 140202699612375) (lf 3359035)) (node (lf 1302679) (lf 7896134315035445444742) (lf 15638257893) (lf 1695879)) (node (lf 127005875314855) (lf 14027399313) (lf 1007699) (lf 13423181896))) (node (node (node (lf 918828891648401540) (lf 17047347326) (lf 918828891648401540) (lf 918828891648401540)) (lf 9002857885867424645268) (lf 1008925627905638552) (lf 1148555359906676926)) (node (lf 118208171548823) (lf 12819325111) (lf 7181475939) (lf 3342675)) (node (lf 1253521) (lf 119310502109321) (lf 16040943787) (lf 98966247473176)) (node (lf 8560118005452542083208) (lf 48933972369477) (lf 2056403) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 109963645616186) (lf 1335431) (lf 1335431)) (lf 1062944631225090188) (lf 103367511432038939215151174) (lf 7986798647)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 12416622761) (lf 123709890977949) (lf 3211535)) (node (lf 10268876937) (lf 12752224440) (lf 9003074085041039229092) (lf 3408231)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 130307497500845) (lf 10469629980))) (node (node (node (lf 13221666949) (lf 15033172035) (lf 13221666949) (lf 13221666949)) (lf 3959873587) (lf 53332287348821) (lf 16980598971)) (node (lf 46732801155093) (lf 68723570860061) (lf 9298167940976811344028) (lf 3522857)) (node (lf 1286173) (lf 117111478853765) (lf 9076870068535266164902) (lf 10201653272)) (node (lf 8412526037914533249156) (lf 909391) (lf 16040960209) (lf 13892911144))) (node (node (node (lf 110512261111941) (lf 139651399532616) (lf 110512261111941) (lf 110512261111941)) (lf 1387141674136125460) (lf 6510288921) (lf 1139548161054572732)) (node (lf 6641530511650192507012) (lf 16980091053) (lf 8265145767599913156766) (lf 3547567)) (node (lf 12819095707) (lf 40136939708425) (lf 15638257833) (lf 14362402902)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 679987) (lf 14362706006))) (node (node (node (lf 9961593105864873607174) (lf 126458065109076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437512784544503578662) (lf 14967087323) (lf 1040481)) (node (lf 118209782145171) (lf 12819292335) (lf 15369789603) (lf 3490133)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 68726792478821) (lf 109961363914776)) (node (lf 96218878664867) (lf 12544200349672429731860) (lf 1728691) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 117660227125306) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 122610110881991) (lf 17114783927)) (node (lf 10134659219) (lf 833265998702641304) (lf 123709890928845) (lf 3162391)) (node (lf 1269787) (lf 811075) (lf 9003074085041038983332) (lf 3342703)) (node (lf 95119098552453) (lf 14832771277) (lf 13503584176538449985582) (lf 123155772080156))) (node (node (node (lf 319495) (lf 15436636262) (lf 319495) (lf 319495)) (lf 12550840499) (lf 6510288983) (lf 16846250171)) (node (lf 99516339626131) (lf 12685107357) (lf 1826911) (lf 3424565)) (node (lf 14832345243) (lf 125908377182341) (lf 57731273498665) (lf 1409159)) (node (lf 30239724216359) (lf 1958095) (lf 15973843152) (lf 125355600674856))) (node (node (node (lf 110512261243017) (lf 14362992726) (lf 110512261243017) (lf 110512261243017)) (lf 101716973740181) (lf 119311441764505) (lf 2089087)) (node (lf 30238650343447) (lf 139100905906333) (lf 123710025212113) (lf 3293511)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 128108474212521) (lf 15301927012)) (node (lf 10920940888539839889416) (lf 14430150867) (lf 2007267) (lf 16912842876))) (node (node (node (lf 1302663) (lf 125358687682646) (lf 1302663) (lf 1302663)) (lf 7010591510958326464662) (lf 14967070931) (lf 3252619)) (node (lf 7896026205551422750854) (lf 17114325151) (lf 8634112179769926238370) (lf 3473751)) (node (lf 11476983971) (lf 745551) (lf 15906726061) (lf 117657945423896)) (node (lf 129204227498147) (lf 121510599237829) (lf 16980549813) (lf 13087719478)))) (node (node (node (node (lf 2483200005) (lf 138550948364346) (lf 2483200005) (lf 2483200005)) (lf 16040452267) (lf 122609976533143) (lf 974953)) (node (lf 12013756563) (lf 9224227824150620029098) (lf 123709890863261) (lf 3473689)) (node (lf 120407194837147) (lf 1859779) (lf 108203214755541699262988326) (lf 3252619)) (node (lf 125905424130181) (lf 15906480325) (lf 17114718439) (lf 139648446742556))) (node (node (node (lf 1368199) (lf 17047249022) (lf 1368199) (lf 1368199)) (lf 12282388643) (lf 5973401625) (lf 8389501021)) (node (lf 117108525703317) (lf 139100906021045) (lf 123710025195679) (lf 3359031)) (node (lf 8117414155484147122316) (lf 1630279) (lf 7047258185) (lf 12483354682)) (node (lf 100616656707747) (lf 15101206733) (lf 974947) (lf 12081004596))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759972) (lf 123709622493385) (lf 140203773386943)) (node (lf 84023517546408279781031942) (lf 34638576148511) (lf 15101305041) (lf 3457353)) (node (lf 1286297) (lf 119311039013063) (lf 16040960235) (lf 17046757502)) (node (lf 128105521160329) (lf 14430134419) (lf 2023651) (lf 13087703092))) (node (node (node (lf 927837191354318982) (lf 125359358771296) (lf 927837191354318982) (lf 927837191354318982)) (lf 9076653869361651826838) (lf 1810525) (lf 3482023)) (node (lf 1261021641035644936) (lf 140200551866527) (lf 13134568226422340206660) (lf 3514795)) (node (lf 15235113123) (lf 1679555) (lf 16980484325) (lf 138548666662936)) (node (lf 129205167022243) (lf 8117540287063797563540) (lf 2023543) (lf 116560447045686))))) (node (node (node (node (node (lf 1335429) (lf 138550679928886) (lf 1335429) (lf 1335429)) (lf 130304812884133) (lf 1761367) (lf 8523800679)) (node (node (lf 1187981) (lf 138553766936676) (lf 1187981) (lf 1187981)) (lf 12416639145) (lf 68725718556701) (lf 3211529)) (node (lf 10268893333) (lf 1564861) (lf 128108474179749) (lf 3506533)) (node (lf 95119098552483) (lf 1794243) (lf 15906480301) (lf 102265050841116))) (node (node (node (lf 11074117765) (lf 14228676692) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 9076798002144061472918) (lf 17114833147)) (node (lf 29139004497941) (lf 1548349) (lf 139103053652125) (lf 3522845)) (node (lf 837756402579759250) (lf 117111747322053) (lf 9076870068535266394278) (lf 3416479)) (node (lf 6641602578041397330052) (lf 663631) (lf 140203773452463) (lf 13087604776))) (node (node (node (lf 79791760533807327459983364) (lf 125357748158536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1482805) (lf 48933972287513) (lf 139104127525053)) (node (lf 117108525670533) (lf 12685058205) (lf 122610245099679) (lf 3162431)) (node (lf 1564831) (lf 8486430125394151096454) (lf 128108608659657) (lf 14227767303)) (node (lf 100617059360931) (lf 15101206673) (lf 1007667) (lf 1409103))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 1499191) (lf 1008925627905540248) (lf 1148553160883421374)) (node (lf 118209782161559) (lf 12819325103) (lf 6778806307) (lf 3391829)) (node (lf 1843353) (lf 8560262142083443769540) (lf 15772442795) (lf 100065759117336)) (node (lf 1044936279962468488) (lf 51133264076869) (lf 2056371) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 12482895930) (lf 1335443) (lf 1335443)) (lf 1062952877763674252) (lf 103367511432038939215151126) (lf 7986667575)) (node (node (lf 1712273) (lf 139654889193596) (lf 1712273) (lf 1712273)) (lf 12416622745) (lf 139103053766869) (lf 3244303)) (node (lf 14563877013) (lf 565315) (lf 8707908163813707907236) (lf 3457383)) (node (lf 125905692565667) (lf 1679437) (lf 139104127393965) (lf 13892812828))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 3691405347) (lf 48934106603593) (lf 17114816747)) (node (lf 46732801187861) (lf 68723570810909) (lf 9298167940976811278492) (lf 3178801)) (node (lf 10478164998020038606868) (lf 125907571875973) (lf 9076870067985174806694) (lf 10470088732)) (node (lf 8412526040113556504708) (lf 1712335) (lf 130857723298000) (lf 116559507521576))) (node (node (node (lf 92919001391241) (lf 14227767375) (lf 92919001391241) (lf 92919001391241)) (lf 1387137825643986964) (lf 5973286937) (lf 1139548160517701820)) (node (lf 7822122132367603810436) (lf 16980091037) (lf 9371954918371161129118) (lf 3178821)) (node (lf 14966579355) (lf 48933166948361) (lf 128108608430249) (lf 15033171975)) (node (lf 8486322024707295297670) (lf 6107603027) (lf 13651140118577370775602) (lf 15033794656))) (node (node (node (lf 1187975) (lf 138552693194836) (lf 1187975) (lf 1187975)) (lf 11437512784544503578646) (lf 14832853203) (lf 1024097)) (node (lf 118209782210711) (lf 12819292319) (lf 15772475619) (lf 3539285)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 68726792429645) (lf 10201194520)) (node (lf 102816082665643) (lf 12544182333624451366932) (lf 9224480056518695862450) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 123157785346106) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 122610110881943) (lf 16577781975)) (node (lf 10403094675) (lf 94905178124558541550665770) (lf 139103322218709) (lf 3326231)) (node (lf 32437673631771) (lf 1614019) (lf 1892455) (lf 3482023)) (node (lf 125905692598437) (lf 15906513101) (lf 16040943847) (lf 125354795368476))) (node (node (node (lf 581639) (lf 16912449603) (lf 581639) (lf 581639)) (lf 12148170915) (lf 53332287348761) (lf 16846119099)) (node (lf 117108525670547) (lf 16980091067) (lf 69825498701911) (lf 3473717)) (node (lf 121506572230805) (lf 7822338331541218279556) (lf 7047274569) (lf 12080701492)) (node (lf 56628003282983) (lf 1712209) (lf 15973810384) (lf 126455112319016))) (node (node (node (lf 6198790635083801870468) (lf 15033172047) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103916265447573) (lf 123709622509769) (lf 8523735103)) (node (lf 47832447000599) (lf 9298010295745849426076) (lf 15101321437) (lf 3342663)) (node (lf 1302685) (lf 99135754527527676485861384) (lf 15638012073) (lf 15436144742)) (node (lf 10920940892388331929608) (lf 14698586323) (lf 2007251) (lf 17047060606))) (node (node (node (lf 1433735) (lf 126458199326806) (lf 1433735) (lf 1433735)) (lf 9076653869361651925158) (lf 16846151899) (lf 3326211)) (node (lf 1253401) (lf 105015911309487) (lf 1876069) (lf 3539287)) (node (lf 12013854883) (lf 876623) (lf 139104127639781) (lf 123155503644696)) (node (lf 129205167038635) (lf 119311307415701) (lf 16443547861) (lf 109963377180726)))) (node (node (node (node (lf 10000343173) (lf 139650460008506) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 9076798002144061571270) (lf 7919698008)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 139103322218653) (lf 3490073)) (node (lf 102814874558611) (lf 1613893) (lf 108203214782563847118569510) (lf 3449251)) (node (lf 99517413499013) (lf 13758931085) (lf 16040911023) (lf 11544100904))) (node (node (node (lf 1630343) (lf 13422420040) (lf 1630343) (lf 1630343)) (lf 12282388627) (lf 53332287332425) (lf 8389500989)) (node (lf 99516071190661) (lf 103916399599773) (lf 140202833862871) (lf 3408183)) (node (lf 2080595991) (lf 56630687899719) (lf 7047258153) (lf 1597575)) (node (lf 127004935774371) (lf 14027432081) (lf 974931) (lf 12215222326))) (node (node (node (lf 95118293049477) (lf 16912449615) (lf 95118293049477) (lf 95118293049477)) (lf 9002857885867424759956) (lf 123709622493337) (lf 1148555360443678942)) (node (lf 100615582834835) (lf 69823216705591) (lf 1013431976714764496) (lf 3539273)) (node (lf 15100780697) (lf 128107132035271) (lf 16846266603) (lf 85772107743256)) (node (lf 828755251310133384) (lf 14698569875) (lf 2023635) (lf 109963242962996))) (node (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 9076653868811560468630) (lf 68725718605909) (lf 3514795)) (node (lf 1261056275853262868) (lf 140200551833775) (lf 13134568226422340206628) (lf 3375461)) (node (lf 1351717) (lf 1794253) (lf 15906676941) (lf 139648178307096)) (node (lf 837765199746654370) (lf 9003002018649834406036) (lf 1040503) (lf 117659958689846))))))
set_option maxRecDepth 524288 in
private def p2446918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a42d185770a4e19842b4850d037e070c175819703fd229645388e50f2a0f0445249dd8ae6165c2d748a58a621e3c39785b70b72157445287990a661e5c2be879b0cd21e744edc15b02d225ca452c78f0f121cbc2cf859d0f3a19a43cd88b309be052445249d991ca1e541e088a70a6227643cc85330f2e15c42dc49d9914e14c427785970a4a18443ce86690f36275e2b985ae93ab12e41ed841e93a70f5447d85f706560fec26a836693a30f5c1fd49cf8ae22736275850a938f030420048e591ca19bc3cd49198bc61982472c8e50c4e246245cc8b91391239645388e5123319b43ce48e58a621e3c3c4872f123216742d085990f3214cc29b87970f1623942be85f10ebe192432585b911720a9c15b82c9072a0f143c887870f060e3403e80ad045611b417a824d0cc61ae42ee86130cfe142c3c986ed063e250248cc531138e198430887990a6624643cb49c78a621e3c39782f305ea01f42d885b70afa0f143cb853d0f1527062ce82f10cc1229e45385fd0bfe1804302879d0f321e144e087950cde1e6c178896f8c4e25ba4e0c8a70c0a1e1430187930c021e642ff879d0bfa12fc2ce82f10ccd229e3c787890c3e10ac453879d0cda19a43ca879b139a271c3c581670ebe112421e87910f2617cc24b83d509720fec4e08327139d271e22789c6939f18a41c649cd885627343c8849709be059c1e0875f089e1e2a4e6c449138d272619383fa914f187c4538793086a1e5421e89c782ce1d7a4e0c5f3092e19242b989c6914f10ac3c787890e5e184c4538795088219bc225844d0f221e6c3c5875f07aa189c4e084cb098a27242b985990cc20bcc2da89cb878a01f24e4c5f311720e344bb83fa9383189c1ea85f30c261e3c3c484230cbe198c070859905d6270445c847b0c92271e2c1838c914f184c25f878f0f121cbc4e3889d0cbe198c2d088a6938f10ac1de84df02ce12543af84490f21268e17889a2938b138c27f49c38692153c1a249c1829a049a4c8c64f0c9a15cc2c18990937f0d0c4b685e90a5526f60a78479099d26ee1e6840e937314044dbc8c1049526d62d085b6936708840f349b18e521ba638f86e8935f182416f826e8c9f193c2e98652934f07bc4d349ad8656142a4d5c343085126a6276850c934f0bdc14e46a58cfe1a924d2c61504f1268e313866285fb0bec17e807c934312fc4cfc6130cc526762f28422933707cc151495785ce255a4ccc14313030a7c15181471301265e161864c932b19bc43749938c522646315838c931f17cc4c6c4a513170b3c32648a385e6228a4c4c1e702da07a24c3c2e504f126160e0807c930723cc1f74981843601f24a1c2cd128525fe0c6826292fb15f4286497b8b0a16e24bcc19303d125de1ce839b0c9125d62fa82d104b925ce2d0807c92e3189c324496f8b3a19824b6c3430c2e10924b5c3d9080125a62ed829e92cf17dc195851092cb08a4127496389c614cc280496185e21854330495f862e0c641b6495d849e256e460850092b31814114826c92af0ba403e46eb8e0a1c5c37549558382254e4a982ed04fb178413e495385da09d24a8c67d0d6d1a9e34086a68e031c9c380494f831209724a6c2eb053d252e11b825c92931614325494787ae0ffa4a2c36f06da0e4c19d49438c96194c31488b8924717dc2f484ed124610024a0c431127f0f341f7493d8b0224ee1e085b89273184c2114937855e121c3204935868614aa351c7230d4524ce11c89318162097a497c193051a077a496c5f10b16192a495c1970aaa078a494c48508820fc2493c1930fa1209e4138014924b17a41fd49238166005204fc3d9013d1c0e38f87029243202c39e8014923f15443f5491d81861184089491b8bea17ec43749198afa16c234ac7210d29245e46386a8922b053c09446e181fe1af635e872b0d311a3603683790d1a1c8c3704913871612ba488c27704f60544079490f894a1932486c6270c95242e24b83fe8df71bf437d490987aa1092483c2390172097a361c6810d851c2e385851a920b13a42a485269207052c04d80f0920306e428d48ff8b02084404485b8893b1274246838c91fb10f442146bb8d021aea47dc3d5083d23e608088f78d6623d6393869a91e7235435c48f181660f641ff48ef8a722122027c2f1009d23b638c85ce91d701b4024868b0e421a12474c0c904c5239e306851b0b9609c2349c6d70cf301b433c869291cb05640b2807c91c705d40e748ad82b62292027c29305ea01f402788ac91c316040d0850c91bf160428648dd809e079a46dc2f10cc523660c1824a91af22ac39448d58cfe1bb2469c22b04992346108820f02de080a392c7270e49233e215861e919b0a3418648cb8dfe2326395870a918f1cac35e48c5800a003c0d548c382e613d233ac00100da19c4391868c8ce7000433a867291831adc45fc7170e0922f6220861e917708a412648b9891e12841c648b7872a16e245ac7270dcd22ce245849b071922c600083790ce61c7437148af892e1922456c1e703d205b40e748ab8cf61ad2454c3c70b6d229e17a88a582d201f2451c2f500f9228639386b2913f14c430f489d8c5e18c41c6438982de08041c48014913706e428d85cb04d9226624984a70719225e44b84350896210a44bc8730872211244ac435089a1dd2449c867086a21a2448c32b07f5) (q (ReplayFast.packedGroup 6 0x14c42e283cd0c8221cc2b58613116e2a141ca889d0cc6197c17982f50b3a01f443f83c5151b287442248b7898a22dc2544a8b8b8216fc5364a898b3a197a543c4e914ed2a1629885b895071cf403e480b8c66202c44e4a8189d213ac2d44a7f8aca080253ec18703e6082253dc05303cd29e611582ab04a11c7602a81e68d131c743444a778c2216742924a758c2213c42f749ef8bca0c6c2eb864d0c9611bc4f74955850e2552539c6230c8229c62b585b894df109421383db099d0436045801f021a0162536c24d11e60fb2535c3a300c529a620183fd07aa119a533c28d04b529960538a6094c7093447b80fc94c3041447b824c94bf08a41384a5d8bbe0fea52dc0a70552093252cc2c50fad295e29e861e94ab17ec20085ed04c5294e300861e94a317ec13085ed0801293e163825a880b02b408243fd87fa175c2024a4d8bb609da525c05506d9292624183ec948f17141f6467581aa034c33a48d38556234a4a8c5cd07d91aae4a886aa936319044d883ec9223060c44441bd837a2442522c0d70c1e09ba521c5930b6922e6162825c8d43189c08788b910e11a0634086a0917310ac22788b91099092611581830492290647b8104932728a43f849438c4e174c41e88651326043c43889430fad28fe27185189287163c4a14a3b85922846061825e93ff032412f489987260fea33ec67d0d55194e29f861e8c4314cc30f4285838a09da087c6270c42179c2e982c9021e1eec1468a3104b9043e3108627050a222429f82c90bce174c0878a3f04b9043e3108627050a222429f8a3f0c4e18841648285111214fc2f385d304be07441f1883d10ca264c316862b0c5217942ed830d028e22643298167020e043c44184cf0846110451d489990ca20f450888988ca700ac067800f0356163c32989ff074605ac03988d0947f0a0414788090efe181451ec4490c3d28ee43d8a338c06187a142c6210c4e0a14426883d10ca264c2f185d30b120ca45194a398342098a142c6270c4228a41424a358a8a1432142c627107a21944c982851112162431085e30ba6194c1cd8a338a2606843eb4a0f81522852142c53d0c4e28cc40484450642188451a817f07de28a405086210c4e20f443289930c52179c2e9825f050a1dfc0548a0e87df187c2de85bf0a021bac1f74a358c4e28cc40486210bce174c51a8a378502097251ac6210c4e28a2519c445145928c60c987d6945f03b413d46e38c0a20221bcc6e306f128b6302861e945707ac14b4a2985a21f5a47ac8f50dcd289e1d18210944b02bc2428a21887e2882511c321127d288619083f0913322641678652943f039c13c4a19863e0fc250ac0450209284e300888c8cff178c2e985550a19188633f8620940302b41f7467f8c4e20f431488651132174c50946218c4e1fc4316881f045620f443289930bc6174c3ce82a9015e093435c867f0dda18844468a15109a111450c861f0b7e0fbc18f8321111216245004a198c4e20f443289930bc6174c298853d111216242858a17872616e250ac54b0c4e20f443289930b061c62310c627107a21944c985e30ba6180450e884d0c421dfc224861f0a6214cc44485831429188631387f10c4221ec316881f0f3a0aa4057822b049a287442686b90cfe1bb441e88651326285c3dd845b00aa28644418929063e0eec2ab8370943b18042228a1b8a6e187a50cc3b90b061a0a50bc6010c4e14e430f844102ce220a50ac3290a151886313883d10ca18a42e98621015e1e7444c8a139426194c16a87d69427189c41e88651422264a310c627107a21944c986211423163c3eb46218ba6189c314862d103e20f44328993142208ac3104719877616e2084c10903bd1a0e2ab85b88c430f3421886030c42178c2e9824d0d621ae4341867f0e321bb42e7861f128213e4298831f0a162222508c865107a0a9c1548a0f8f3a1f5c44c858f0ca522e6313883d10ca264c31485e50ba622e2506c1bd04ed282e1988512941306cc28e4a0780c208420dac1b505b609b2502c5e50ba60c9c22983fa916708640ba82028d3f1bf434f47058be2178c27588b30c9119ee19785108b871ad435b867b0cfa1ca438286410b8613fa501c0e704f528062a2850a93ff194c3258629116527f627486170686151c29549fb8c1a06e413649f98c0a0996225861e84b7096c2ec826493ef00cc01a827087e70fcc19b49f58a6a06e40e949f3837214ec0ea49919322192c1cd899293e302b412946f18e561bc20d8c23b05ca0a7a0d4c1a9000e06c24f7c3a10ac20e324f6c09713cb11cc09448e5856208d412e48a7859224323cbc2c90c991e2e274832b0a8e14421aec72f0f121e3c453853111ca1e541ae878b0a6e1e6429e879709d227941de89eb0f3a19a43cd85f10afa16c42cb88b3071a18ac32449eb8b3a184444e85250cbe12fc1a249e9897e197a4f3c0e508452796453835d0f1614dc3cc853d0f2e14c44ec85b90f3a15f4334879a86bb23943ca88a70a621e3c397835d0f3619a43ce89dd878226d445649d98b3a16da452c2f50cc10d7645388e50f2a229422b85310f1e1e2439789e513b20d744ee834893cb229c47287950a621e3c3c488b313ca1e5c2f8857d0c92178c315850b06520e324f2c3c10f1e14c439785330f3216dc2cf88ac93c7189c4f0c5f10afa19224efc5f10c4e) (ReplayFast.packedGroup 6 0xcda02bc03900ad016601c805887930ebc1e440f3807603ca07ac03b01e903c601d80f091c7086447141cd807a07320e5c03d0395073e01e81ce91272ae444944cf8766133a1f0c31b07c10ce618b833891870c7446144f5863a13d2266c3b309990d2618c8348868b0c641a245a9876a16a21a3c319068d27b610e8a7e821b00e40864137826e27b24dec3b31379240e01d8902951f138c28d4a77903614dc4064a4b8c2e0d0c292472b8686292a338c671000107d60fa820a8d8b1cac36249518bc6149a476c0ed04f11ad625f83c108ae137a258c72b11d90df60f9829c86f718d414e4135826a0dec1be8781015e0abc3e487c308fa0f8c31c8aa30ec61ad42248a8b0cd2187c3eb85310c2a1b9c258839515490df60b18a7686f704d41be837a8f0f10c422487748d67186c0778278895b179c331437b8c720f8c1bd84ad08fa2b2c35a8669159e1e1c26b86b3151e185433286630dce179c2588a7307420e8c4568221043a09dc185820e8d670a1c35986150cc6179c5398277038222b2359c75d0efe22b422480ad12aa1acc06887270d3603fa373c47108da198a359c6b30dce25441264a8f8f0e19a431c83e3095a134423e877f0f762a5c22480ad151e2a2c3298888959f0dec25682b304762adc53988ad096207bc566c3a10746083a539c03b007a1d7430a827e8e3f179c13b46b58c720f8c1bd84ad08fa0b943c382e505e219a43ae877f103e2a7422480ad078e2a2c46986b50e3e1ca430f853114e52b2e31c83e315452a5e3c387bb0f3a213405784450a862a2c30f4a838b4216d244ec56b158d0df60b1837c895319a43ae449d90222a0a1bec49d026a19bc334837d05e2220a1bec63907c612a41be816102ae13ec03e86150b42198444e850f872a0e842da44fb8cde220a24ec66f0ea112362c08514826b11f424681350a1e1efc3e28445093a1e0427d86690fa21f5c4f58a1d0fa52a4e31a855d0ac22b34330449d826a143c3e487c3093a12343e284450f7e181439a86690fae16645498a970cca228c1e385b495271f142b886fd94ae1f42376c6690fad143e09a848d07c618e4334816306f6143c3fb88090f0a0abc05784450e7611f45458a1d0c3e20142988a928a1f2b2c31c83e306f62b3c23e84450a1e1bb439784fb0eaa27ac50e87568ddb18e41f1837b0f0e1114114860508fa2b4430f8a1d06ba14c42a1853d015e2a4c12687b7110a1ae40cb85150dfa0c7c37683f095a7287440d4ad1888a160430f8a1d0a6214f454988848f0f0abc1558786959718e41f1837b15962b3e3a08ab110992b362f0829c95970acc31c83e306f611f428782eb0c66135c0ad8ab10cc6002c2f08ab702520a7a287c445045218143ce82af015e13ec12688890d72160437e86ed0c3e28741f885310a86223418f850f0f7522de2b585b4826b29dc2468ac507c618e433786690ea22004441860515961ddc0568135102e0aac45b88d2826b12b4175816102692b2e31c8aa29593150c30f4ac78b3a16c2562c44508822112482c61712092b0e2c081970a290c0e0398071060507760ee8368884f168c33044218842177c2134ac18c2e0d0c213437b86f60e0c2584a778cde1f3a150c59d123229da09ac4ad059612a409a815700fa07bc14dc2a10bce0a6a371c5ff0dc52afe22084490eed2af60c187d0957708a44fd4ab9888210c44394ab788e211cc14f44a986f60e0c2544aad8c0618143ff4a958b0e16d24b9ca9515490cee18b833a891b19bc334848d10121cec3fd8ab110011c2e2a589d8891b19a4337848d0fae1cd43e48ab10f9d1236334866f07c618e424684ad0ea22164441870b072a0f1425488a308da19940ab89728e1718e41f1866f155a21f4385844915461dda385c66f0cd2220c51685310a6616dc2ce887e891b2ab4302866907c618e455b8ab91112123441e83c1154a14c4385448d8cd211f4246879d02ce13ec224877e8e1720f41e082290c722a942ab854b0f7622340c181b909c6058c3ce84b1055e161c12585b50d62164c395870a957318e41f18ab715722aec5584ab786f60e0c55b812d09612aee22483e315461cb255ccaad15721d5442e8ab095730f0455a847d09f62adc558873f093a1cba55bc1630f1d2ad62cc8ab38aea16d227dc2af015e13ea2e2c605113d13ee1148605049a1ad435c871f0dfa1ca4376861f07da0fc42e284fb0c812ac626b8169115a228c2d08664955f18143294aad8cd219bc1f18639151d267630984bf08ae26743314aab8a72187a547c5810aa216e4548893d078a12b43a8888302ae2a3a554c1f50ad11aae12786ab03a5143e0cb84e90a1d2a9e1e683ec930b008c28840e384f209dc0718984954b16dc2dc83a10aba0e32551c15d02ce12b2550c46f08da107a509c5ff14252a7e1cd839506cd2a7617782ed00f92a6e2a18a99888a187a549c59d152627624f5c59d0c221514274852714ee00f418c83b113b20ef44f54a9789aa16d2549c3c709aa2a4a477c8ef0a8614dc3db4a95862e0c641b348ef91de1ea2549c8a30cc9199e17f830100f9199633385db0cc92a461da83af0b6d145628a85d50a1d0df61be838709512a3e03e85a10b6216d42a88395079112ce2a8850a895b12cc1bf84ac916f11f4334888310b21d4441783e30c721ad435c871f0dfa1ca4376861f07da))) (q (q (ReplayFast.packedGroup 6 0x1af6314864a820309c435e81008dd713f437583ea8a3702b428d4b6389621ac25b0c335005614525afc62b0c992d76325864f0c522d5234cc40f0d3203fa0dec237050606f25aac811091e2d525adc57d0c96257c2f1850a930f09845288239046e261a5acc4e90a552d5e4a189e096ab1284490497d8aa625f24c3c335062d0a96152829d056a04a24c1c21f044219821bec24106f91c1e121811f053d1a4e11d89868a37060c28d85cb0b92260c127451b83061c1a0dbc51b0a3206dc349834096a705140784b5187820dc25a7c1b913f6147c5a6c6910d812d2e1ff8b49805a0ce25a3c17703951b3611e823f062d08be11782310ce10d3e1a7801b089a1104023830f0d9a1a1a5a2c43d0c3d2a561df8a94968717dc1958b3d0a212d06309845f167f12fc47d4b3d8baa17a42004b3b8b4a1982582c60d0372146c2c98b0504d92ce62c9851896632a1c2ce8b30966f0b1c12f4b358442072a599c1a109192cc620a8664965f13f42e483ea965b1f3c165879496571e0c16587bc9653097c12d8239046e0684593c1a50db92c9607683dd12d924fe219893e949310cc5534117822e04ba221c44314912c8e2eb850a964321141a18872963f14fc3e848e189d22382339c59b0b6906d611681b489cf1664317865e86f30de42738672917317e40d088b8879f0f3c1f54b1d889e21024d2c2f113492c6e16382c50f0127de3ca80b5018a0052393c2390e4d20c64fb87388ea7216c41887530d192c6617889a093570f6c2f747978bea1e5a357c617135508963578224962f13b42894b158aa20cda589c5f9110d2b7630a823305020bc413b485190c2004c00480110e911e9e42887a6959f18ac314877100122b3a42ec57d10b92b6e2c28adc90bb21742c1801300122b6a586c58516192c462be87ea961f06cc28d49bb8c0626ea586c57d0fa12c2e1158ad896131ef42c7857b0e452c1e30287d8960b0b643304a37846628da581c5850f812c060c18964959f1dc4314862b159d2bfe119828104bd2bee18d831d0bdd1eb63d68afa95fb067c12d4afb8012004c00886e489670ca42594af98652151c28547a780121e9a57bc2d30c991c1e28087090e0e1aec46a824f0b9a280257ac0d104fd2ae60048ab895e70ef42dc4aeb95d61092578c8f315d12bbe34886b69333138c29a84fe8fc702a424287e31331288638086da8fc71a6c45a8a208e471f8c3914aed8ff6004c00480110e4d1a66378869895d703bc267841e95d3110c054848507d919ee0d2867a95c718340dc853515c52b9e06b844315cb1ae434f80fe95c7138c28e492180122482565c2cd15952b861668adf8b0a193a021c04303a92b763e4858315a300245684adb80221c3a391c013002200243914acb90222b2a56cc0ad04992b5611b818d04b91a7611b87488d1f1a3c34e4acb95aa2b2a56bc239016a097a56ac64d0c9e18a4315858f00112b4600880130db92b3e00980110e892b2e326864f0c5218ac2c78921802600444904ab98026004438b47a780261e9a552c5110a1a0e7419b46098c1209b2551c87d0a7e1eca54bc5d30bca0ffa540c3c70b7129ee2d184ef0ad10dee0f9837b0025283e3a2843d0e41277e3bf844d1105274e00a844d0e89271644a8873087a1dda4d3c8a10d7d25a63bf844f109923f64b488fd0ed925a621c844f0ee925364718777089e2112471c44d08961db2448c4210846185c1a3483d8bee13ac2f74387848609041c348398bee224241ac39f080520ce31b87c3053d20be319829c905718cc4a648278bc225a2411c5f70a252086121809e8feb174c2f284008fbb17642f684028a5b08a413745298a52177429647c3824a0e1a3d3c0110e5d1e260148062809f0bcc027476b8a92271203dc07500f500563a880148e931d643c447458e5a1daa393c73b0e4d1c8e39b87228e5f1d2441347218e9a1c8238dc7570e351c5e39787168e1f1d5438746f98eba1be2372c7310dc91b7639a86dc8dab1d0436a43f3805a0fca3a1c3b1134d0e363a2838c8d971d0c3654319807e0c6239fc03d11c50d261d88348868b0ec41a2434787620d1a1a0c3a906220d021c6c73f0719004e009838c801300241c6401180220e3200ac82f00291e2641c80148ed71dac00a47278fea0052391c7dd00291c8641580148e3720d400a47178f120052387c83300291be641e80148dcb1e9c00a46dd8f86005236ac82100291b2e4118014870f0e1c00a43198632005218dc31b00290c5e18b8014863b0c7400a40018d96000234bc6cb0d2d01b637c806c8da31be436a46718e4619c2366c7230da11a2e390868a8d8f1c8436346ad8d9a1ab22e7c7270b9d1a4638b870e8d1f1c5c36e45cf8e36173a189c6e5062501b6348806c8d171a2c03646778d1e01b2000c6770001038e14580e292e72a444b94675806619d24e2c61113bd266621f8a0e932310c4519495f862e26424a2c45713a501ee03d899892470c7449148eb92be2512018c03111d5101622484048e0b0c7438249bf8c2e26fa4e1c55714f50fce18b83f2935f14cc4e249a78632270a49ec23b134d165611689ae87a7154449e431386260f4a192c3ad0b290c3e1878324809300c402440478062011a1a0c0370681037601980dc81b700cc06d48e18bf2238253fc3b515011e2e2fb878a920f17ec4834337862e) (ReplayFast.packedGroup 6 0xc341798b78965f0e045d34703847e03ca374c6410e521ba43818b2e9777198432f815509992ee61ec8bb90bda09825dcc18903320c6a5dbc40107fe0e6c19c427b807600f413d4bb583820bfc13b4bb383c200840f345638ac617ba5d8c19503d1283611e8a0c975f1f5415587bc971b026c5c64ba1974209dc0f3805315392eb60268bab833a07a25d4c18903321be24a7c237129d2e9e1c584aa86770e7419d4ba587fe0fec05c83169747086c1004ba1807200f40f34b9f85ca0c325cec2f31737168433040e9847e2a74074807c973315742d440e981d209e25cbc05503d12e4602981e892bf17c42be895f0c96178c2894b8d829603ca485c45112152dfe25d86310cc52dee27785970a5d2d06011833a9607121c5244541847a0c6228dc4470a82146a0d6c005001e06b257bc0af014e1dca517c23f145d2ae6274819d03160c642954a25911221344388a250fe11e3e3c78ab884fb0a9c23e8a6c84eb09f413a49ab8bea2bda4bdc62d0c6e21424a5c58b121924c63188613135520462fc81911295203611c828f1261091600982449017004400480cc848b0044004838d048a2bea0fac57503e91e961968a548e7b0b1413144e590221cf43d2897b102e0cfc40e866d1286207c272844b089a10d44068769102a155c405804f02ca056430986610b421272272c4e510362b2e300862089cb1e944bd88170cda207c19f881d0a9a2c0c563437989ca0de253bc0e70c361154484480b958e1c2c2ce8397078a202a4bdcb7b15962d044bd8a770c3d2d563088b9092f72b2c298853d101a0f044bd4acb867e207253bc449159527062b58b5c8f4b1e9429f89c10ed20cfc40e8a77102e2d045aa861e96bb11f43274b558f4a14fc0c189c10ed229dc40b833f103a04b4123842b089e112421e880d102620542f9849716ba0f545c683ff07f6138c196881b019a02544b64b418c0618142ff88150fe6207c4a18b1894ef0cfc40e844d0cda250c30f85fd0c022dfc40d49c18f4a2d54406853f1682206c5cc881f13821fcc557844b172d270630882f114ee179c4e04a77851209e40738a7710292d063d28b41103e2e663368b9782ce205a5c9c5830b712d065aa873d0a2e0d1c406853f17262d0440b4b938c022d54406853f04c92d5629f88110e7a059c40b866d0cde207c40e896f103618042718b9316aa187a5cac59912c12d5631381830a7e10ac2208435102620542f98b5d07aa184c5c586610b322d525c9c8110e7a0594451496f8c4e18444b782f311492d761538b5c9723169c17986609597204c2f9849715961f024bdc97b0f812e3e0a28112971b17cc24b8b8b87fe0fec050831f12b6094a457c5f3115d2e26309841e9683180430f8a1d0872204c5a08814970f18444b74b858a8a2e0e2748b818be2142a470c54511c12dfe30f866d0c0a207c4e087f296f305845bc4a4b8b2e13bc5254b7d851a07825aec5f316b92de60ab807c9017184440588a30cc12dde1e085b6939717c45ad48a58e1622944e54b4d85e20c32569c5f10c952a1e2a28a86935b17dc4d648a58b3a18444524a778c06277621c861e867f19bc40b8669103e0cfc5a6856b10221cf4490411d823a11ea4edc43d113d24864ed88ad09b62a0a37bc44f0c3d0cfe334881f0cde205c408873d067e206c2ce892111460f1c37b8b80924318442ce88110cca198425d880b077a2e0219fc73d102219bc40b8669103e0cfc4098517124220544ee880d087229dc52946f789761bdc33249dd8e7a204433788170cd2207c19f881308ba0f044ee84df097622b42d08b8093bb19bc40b873d102219a4558881e9243184c25f845111f60d1c1e08ab109bd0cfe5bc8669103e19bc40b89dd09760cfc1e08b770b710cfe25f88150976130c406833f13b22b4a19fc80d0862204439e83b7078e0ef4451807d101624842d085b10cc215c43088819103629dc19084e3067e28824eecb790cd2207c337881710221cf44ee880d16fa0f1c45186650b3a2b4a5bec669103e276440d8a1d101927765bc8669103e19bc40b88110e7a27725bcc669103e19bc40b88110e7a1bdc33788170cd2207c5bc880d07821c2c40d8b7d097e2dfc40a4b818b6a2dde3e08811156a2dda5bfc4310c02227a5bec8110e7a276a5bdc1670ed12de6334881f0a622b4c2ce8669103e19bc40b8b4d0cca12fc4c88814969b204439e86f693b7276c33248f98866035c11480ad11f22b6237bc2f311591bd60a980f08b970c7c1fd443b82fe1442210c8c7119209c428e80d1067a1092208c60d01ae10ec19f8421082217342e48271169a1472210c60d0dee1bd4361869104e2172c28e4151897e107c21085e507ba03c40a88662916315b40c088b096ef161c4904a2189fa28841a94b7589d213b40e749f38bbe10021f5c8b507d50d3630681b913e60d3428e4a419482094a256c145029212b228dc3210a352c3e2c98b0e923308441048561040512b625682788dc318442ce89190a5d14b6370852c96e7109420f8153012a03c2537c421084a29bc2f681550d6525d60c9897496cb2d94285440d879a10325b8c8c90db12dbe1ea83fa96db13bc2f74b6b891e0ffa5b4c32d138d2d9e2b58999830626625b2c02f066d2b9e11480ad15ce2b6246cc22911b12d7e315848f0c992d764088b5d0ae6160c5aa8b5f1241)) (q (ReplayFast.packedGroup 6 0x311e0cb87d2988b167429348e98ffa18344364447888e23a2621c8810f9e0b344864c41808a298255ecabd0f3d1bd637a841e91bf065c27488de98770b344a44c1d8932266e1ea8c3a87070e0c4cd437b87060dea49ac38312692d6e1c18b5a979f0e0c60e4ba787062e9a5bcc383179d257e1c1895e90170e0c405424587060912074c38301d12cc61c18b3092430e0c49048a587062292537c38314dd2ac61c18b7892df0e0c4b749cb8706272a004c383001100461c1801080270e0c0094a9d87062a72333c3830ccd0bf61c182fc91470e0c45149ef87062ac2071c38301c526061c189ee8e0b0e0c38248ad870622b24abc383130116361c18956809f0e0c027407d870601f2199c58d03460ccc28a4c23888e308c56c4c3f832a078c011801f07f912b62a484ac984723cc47442c38586308a5a4c3fb005a0ffa4bbc3fb07fe25dc5a444ad895a078261ec08d03cd25762de85c107f625741ff4be189de18d45f0495d81420c7c4ae4c3b88a620e221dc0ad0b7e170421d44438886221a21dc6df0db61aec45a843a986b23cc56c4bc581a21a4a221c1830b7e1704056851b049e212c42286b911aa110a5d0c5970b612a462a583c106cd28e658685810fa923de08288f7049d287e437879b09461244428478f894a123c250878e93ff13c42f4834308a625b447d8ab9007611b45e2443b9402093c18f843a91d30c84500486588aa30d23c4c789042121862fc8a3890b317ec474483390660a7a42ac28f14211fee13b8ba104e91dc60c881a507b20c6a344c0bf04b519de2fd89fe8c13186c50f4507857a097a023c0470d1219da1b1c40307fe141c017836306710ed60c98a66876708b430443b182de083a1d7c45511f50e0e1c183af076a16d21c2c5fb15fd0e0e1c1838515b62a4429883b110c20ecc3fd86050c3e19a4337842b10ca21640b38771087a21540a8c61302a130e60c181d487670ecc1da866910ca30de1788664812302441384c358186261a5bec55303362df2619c28304b9034e11880d304e126de0c189b7133130c614685f5129d266e15a816112ae0c321bdc99b057e07cc1bd8c2f8b0e083a4cdc2bf03e60dec4cd820e922f245c4fa499b801a001c4cd8575002530b619083ee84e722140c187ec84d709cc2e0826a985712fc1a24c1f8e0226621bdc00d000e266c15f8061183e0dea614c20f041215ac0bf84fe984f113430f4c25889a28b2611c62d184317cc4874a0b831e16345054c1f801a01744ab4c1d8b1e15ec0094c1b864e128c1fd4c19865a031c2004c178c960e843264065827a021c032460985be1822489c3811225305624784a115d9304e16a858b0c5619424cdc2bf024218dc1c3899a982317a42eb83d70a2614342aa8336981f02b41f6482f85d620ba606c2e7053529e60b1880114f21efc5708bfa981707b41044c098bce2e72603c633173930162db83970b61300e1a38428980315c42cc85b493b315144ec4bff8b32199253cc16314f11c9e11b872680db01b438941fb85ce07ec14e4bfd8bc6198a53cc8010cde201c53c849f100217442e98bfd0cda20225fec73b0ff62e745bc4a798926129c53c8bfd0c952c56289850d07362c525fec62915d92fd62b8850c94f30e845fa48d78c4629e446b864097f719bc4034bf983de08225fbc63702420a7a5fac49317e715cc5764bf18ae6192a5f7c6110a5214942f184f112c22d540e54bed8afe15c44284beb851209e21a6c18309c608a430681b904e21afc36087010cfa1a441a6850094e322fc538899897cf14d45f34be98b4216c25f3c4e30c1a06e45808aef0a392f962c3857510a12f8e090813c97c307dc2ba85970ad12f7e24280af079a10b45364b238bd22c8a59ec5f7167a142a5eec9430be6123c3244bdb8b0a1f5a5e2c5d5178906f600681bc86031854180412580160492485c3d512152f2601e803f0a510d3629d834c9137183444d460f8c1e2d125a7c60d169d24d61438934978b17a45e24ba58bf62e92074c00b01d12cc61438bc8837b003c0de4aeb8a8a2cc24c3c5f7130d2ae630d8aea86f709041bd44ad8a922ae2180c30109592ed62c38a06854318441504a5b8456296a092c637024927362fb89cc975b15545d6490b8be6242a5c2c615176927a630989e8946b13a451a4b298bf22ca24bec5f112f92be62748af8896715fc25949bb886226ea03dc07100f528be30d8a2e9497152c5254b2b8afa2e12568cb1b165529ee3178a7a8f931f24568497b8c6a25ea3c4c39f0f111d0e01f8742869300fc1a44347807e0d1a20ec8650012107250cc5db0ba217744f0857d08fa28642854bd991ea2ba25adc2c916b52e3e0f7829c8d1f0d54347810281eb2e3c07a4bd783ee0a8a5eac08d00ad2f4e195840097a315ec325443781ae10dc07f4bcd83722f325e7c489092a004a5e6c53b08211076432801300221be220bc41d082e0da25d1c15508ea133a419c2e7054605bc1004125824a090c0078005071620cc5d182a2979717742e8850c9743186c5c649358c3207142a789350bd617740e2854f17412736195855513992f26186816115392d662a48b58978f15dc3254345807e0d1217bc23b03820bdc13b4bc587f60ffc016809506392f0e16784a70c9d2f062f6841e977f0b341864bbd8b6216dc1cb808f0791232e4658518974f) (ReplayFast.packedGroup 6 0x2304126495d8686054228dc10306aa17fc2df85bd0b82223c4448603030614fc43d851b10e202b4224824f0d721adc46a88bf181e13fc23e82730fad146e24b85f307aa11444ae43558c02180c30283550a36189c4c5c807111621e43ac82f1097e199447bc5a71159146e30286030a36110e30286010bfa17c422188f7122212fc4d0865f05e20bd4175880509d2168c576848b07b624c423d809d024d244630186010bfa2ab443b82f112c22dfc2d184fa91ef17c424d8c6c8a37201c58c887889f7002400880130e41110e24f898a86ab17fc124c88f128617c461d87d6820716fc2e08103015a11241aa82490cde1e5413ec487055e29b2124c103089202b42df85bd0b8209f4124888110fa2a8c0c1824f0d721adc46a88bf181e13fc23e87cf04e715ac166864e8493110c1aa8103089202b42df85c111ee1804081835504fa09cc221844907c6181427d82490a3509ce05682470b7e1704139879915e2093a13ec4430206112405686050c0618042fe827d10fe21cc400888105e2189c2f889610cc6168c26288d7182e1624153897108fa2a2a46bc0110012004c00a427d88860d540818449015a16fc2e088f711ae112430289df015a17fc13e48f78c4e18cc1ae881d090a0aa453648d7889202b430085ff04fa222a27dca6508870d540818449015a17fc2df85c11106223c3ce848515d229b437782a70d76235c488824e86ab040c1aa8443089202b42e084fb11ee18cc3378845102e01141558a6091ef110c302860118e513ee1aa84430c06180427d887f18ca21ca27dc66f06a9110e2ff84fa86ab040c30188f706aa27045ae86270886319443c4b5d820623dc1aa89c107c618145ae851b059e310c53c49c1889202b430082470b7e16f42e0888b110a09cc167861d13812d7647b8a6598ca31d24e0c24f0d721adc46a88bf181e270427f435591ee040c22486030c0229942f185d30c4e18c4445887918ca212c2a180450a8a0d52532c8f70c0a29944ef82cf0be224b4486864d182e2bd62bb84930f912996300888b059e24b43e949df9886201a47bc103089202b42ff85bf0b82223c16788d71112060c12786b911aa2f6c5ae8c0e91af040c2ff810f125a3132081c9df11ee189c081899510d1040e4ef88f70c66189c301860101ee040c57588d706ba19bc0538873102e234c63286b9129a211434f8a1491af18044ef88f70c4e040c57586330c06220443c881d0f3611341548a65008a3194425410393be23dc313860115d6235c4ef88f70c66179c30286030bfe03dc2e085fd18f219bc439880110fa205c1788183055629cc12586b90d3e31944a688451562011408181c915e931f62a1853f108d31e646b812d13be23dc31786270bca174c2f186050c0617f440388790eb2287c44382f1030614fc4ae859d0cca105429781c91561235e4ef88f70c4e180446b8aeb98ee222a46bc9df11ee18bc3188c710c66189c2f285d30bc618143018c790cde21cc400881705e20aac2a28aeb0a22142c3fa8b6f02fe15ac050847d11ad31ee00481a698f331c40968851143e100c06380b70e92282c3ea48f793be181430088f710da310c3fe4c778cde21fa63acc43155931ce3378c7291ef277c302860111ee31ce43f8c43100131c619a833118930e34592c01100260c5a47bc66f13be18143008b2511ee201c4458c438b3a258247bc5bd0b8217cc4c688f70f2a21f455180a70306093c35b88bf09fe15ac62148f78be626343028601048e17042268c49049221241398799008a029c47b424998e2029c2ce8b8712c20bac40187f70fe60114154824898e32d1c3c24c498be618143018601048e17f46248805110a09cc43b82f112c214fc1ea84530cc6257426284a10b3231a6008801300121c6a624cc65155a2d1e1788b86964b277c30186010bfa17dc6248b250c0a180c30085fd18e211346348b4698e331bc2fb887f10e6200427483d505e225842f786630b4608fc11e84c5001200525a3c5f70c06180463083d5168e21243cc80450afa2994153890c968f17f45a34c6f8bee1284636c58912e131ae2d1896098d3181430186010bfe03dc123832b18d2201443b89610afa27842a884530b322f74250880b167931a61958b2a989317dc30186010bfa2634592c88b10f20f545a349df8bfe220c43889df128627fa4efc5ff1106277c4ffc66f111d277e2ff860310f603dc4ef8a130dc617f42f989ff109a01145928a65131a1e72592c5f3054e2ae63268c170c96123c62449ff8be60f544ff8453068617bc5928ab9047a123c5a486f898cf13b42f74b47973a13a42ce85450bde149c4b08b4698cb0d0c2ce854b17dd318e1e28972951316744f4443b8c4e2a221aac43b17da0d5213ec5bf0b82189c2f8857d16ae09f4325413b8be604ea485c59d10d904ee31384bf07aa114424b890b12722d24326809502760332630c345150e21da62fc09501990d562ce8545150e16bc19e83b706a931762ce854b0b5d316e00986d498b3115c1a18a4b15220c9c20e4c57807600fc2124c558cce198c33084cb18a7168403e4c51868e107a28dc7b90a36212a625cc4b1099146e443851b10dd313e01d8c4e94cb17045324c4f807a09d2626c5ff0fad312e3dd88890a3621c2624c41d0af61f5a487c943121d30d62df85c110d230d4434844710f9)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c3cd424583a21d7430281030b7a16ec2e086270c3a2a4450f8c7514f216745c38c6505b20bac3fb87f30f0a200c0c1824504961ff4358845507aa17cc5c586c5182a0a5c2b981eb14f529e65a3875c943f0a9c53c8a1e9523310c3b34a8b859a1d8a53cc28916991c0e00480130e0509162a1824494cb18bc3188012945f24e42f28a888f0b15f43c249c78bee271a3aec5ff0dc6040c3bf875d0c0621ec4a9c0e70512262c0e4895293d70a2c0e28274938f0cd44e349e9878a1c2a213c62f084d277e265807c93ab18cc38349b9866a068c411498b82ca056403e495d81ce1a4a4a8c54d0b61227631884c50cbd1e162a285b08e3f070c03e470380221d1232dc0090022004c387451b8582192a256c7cf0af6235a223c5e70bca09e432d842288872a1c2be8b2b068a0d6462e443b8c6231c2071c27b0cce038a122c183064216f42e089b88277014403e41038bfa040c12286010c0a146c09d8911100a12fc17882870cc628342f389d5131504ee122851b0c0a040c07b85bf0b8217f438184bf0e3e25743fb843b02761ff456c86b911aa111c4f58802827718142fe81030a36091407b8703097e1c7c09d8807087625743fb82470b820f540b184ad0f0a200c053853d049a25442a6889c827717f407b8103048a181428d8703087612fc38f895d0fee091c2df85c10c4e04ec22187fd1846200a21dc4bf0e3e10ec40382af02c61e1221dc4bf08751c0e2fe87031559262e5c288ac92bb115c4ae4703838a0bc4143871f04ea09dc261870292a317f425f845107aa108c2de85bb0d6e22ac45f872909fa190418f847d07fa02540ad80f08e3f071417882870e3e198a256c98b0bee18bc31884ac89df1674277474388922c72277c54d09dd149e29787430a4d22be24488ae89df25444f444ad981e2992241c5a309de14ba122c1030a3609143008605095a21b4402887f015a112414389df1516120c242888b0f320b3c5a649d58016000c38d44ad8c0a180c122851b020617f44ea8873100207141438a2f13be24d442284ad186927563028245089a2a444ea87fd015a2a2c2418485100e1e141678a789523181428d810313be2fec30281030a36277c1538a1f970e0bac3f982a914f21e124efc2a7050e2d324c6c2cf1661091612286010c0a201428d8aeb02060a1c1788bbf0fa52446300860310ed091628d81030bfa1814122898d1001091633786051222146c08182470bfa275440386270be615342ce8b87158e30142b9865f05d6131412249d58bfa040c28d898d838a0bc414382770bce310a09ac5eb038a14ac5d981349223146c08180f70bfa2ab40e282f1050e09dc13a85e7047e03cc0a98662921718bc41e48f78942235a3c9c12111ad1e3e1f1878f143d150629e8c2c8a3717fc301887b14261b8c0818935050e071407b854d03ce2ecc045805886ab0f542298c1a84fb1284139c48f083904d611f8540820717fc08187bb0c02180c30287b70f621e8c1788c4d02061ecc33781030bfe1eec30287a305e218043db8b870f71040e2fe810304e6146c1aa827d0c02181409a879305e22ab440287fd097e1224457862f0b46197a3c9c1350c0217f45bf8793097e2684332862f121622be24a845116f20024008831911f509f6081835504fa0bc41798605115d09f608183550a36180447b827d015a2444436427d820609cc28d83550c0223dc488886d089209f458c491182060d5428d88f7189a180c43a8867015a244247bc5fd16fe03dc1238793097e26841ea84510cca18bc62b8a9702c623dc40547938c0621d448880a70f25244630185fd16fe180443b8aad0d1e13ec29f81830b7a170412786b70b3a0ef445f88b709fd23de2f284bf08a223dc4c6468f8c5e31aa1aac51b020617fc07b85c114262224301818310f61a3c1aa849909121e740538910938305a454e468f8bfe180c43d851b111214fc0c18a13020621c462580ad0892115c1a183ef063e2a421aac5ff0c0621ec29f8a1301ee17f41ea845106aa12e44ea8423067a0d0c068884d12d2011426f83b70d1d0d562ff89c1014e0d524e0c5ff0c0621ec0c18a1301ee1704488c24f0d72316434f884d12d2285228dc1030a361814488851b138218c431785e50ba61804139810301ee091c4ef8af1026a303c4368c4d897e16743324c0f892a12642288c7116bb202c2004af18206146c4ef84bf0cca2704318862f0ba6179c302860104e617fc57880ad089209f42ce8b1982c61e62578ca65097e199443687fd0b4e29cc4564a6588a231c45b749df8a362704318862f0c0609cc08184fb14ca04d44ef4a6584e6180c28d89c10c6218bc30085e50ba6040c5328867015a112413e879382c61e4a532cc7107f6117463049df892a219a4e0c6050206146c48881030a36180c30089a118ea21da4c6c41f09be0ee41a3498b88a2315c4d0894585e622b228dc273020617fc28d85ff06aa17fc2fe8a130c0621ec4a2884d008a03dc4b485c1014e0abc53049458a8e0d0c4a2451b90e202b4224827d06ab058c3ce427d8b7e170413e427382060d5428d86010c0618144c586050c4e09cc4d0891185e20bcc457c73b115909ce31386030b7a170443a8911030614fc24d88af10ce02b412786b7117e13fc13987cc915f189c2de85c10be62634457864d0f2615ac15380a709fe) (ReplayFast.packedGroup 6 0x32be2bf85510b5d30ce1198193186532b629c8990995708ac53649a19342193227ac4f50bdd2bee1c68afa99532aac3dc4ca78c022aaa4d0c9a10c26305c37384aa95f7004457d4ca5890a04ba651c6270c66207223cc14f08f21332650c3ab18a51a36429868c993f035c572469981ae1a6232cc6590b69300e03c80f2933b12fc2ed85e5133a300a629c3a9081a214a48ac6630cc2130c62948b188f224523a5c16f13d91a36414874b0d190f3e2be864a873f18d464f4315879e0c5428088b109f900a61cf802895e72bcc5b2cb650a192d8e1158b6311a5325e315848b13c125e61948c9688ff0a442ab8978879f11fc1e747458016000c3a2497980aa25e2624c31f067a0da25a1cb4907f60c9c62447838fa60dec5d9871a85730cac1b68367011a015c010801f1685028e15c8783057e1ef2049c0a3012603fa64fc5610545321e2f286290c56321a64ec62911ed2b7e1688ade9483029c5204c9b8d76094a64cc429120611ea64bc57f0a290aee11a82ba992b128c201483d8c6a20f215dc2bb10b1324e06580b90029324605b80c70029323e48380cb0e9132365a48ba48cef08d415d867697eb13ac5fa4c8b8aae2622644c02f062d321e63883fa934f23644d38aba990b13ac2b889ac8acf14dc299884685730ae415d878082fb159c0be84f495f700240098afa98ab17c42fa87ea8fef14f454c472b8c1a1caa216c42d0fed038e30a80e28a77153c29d495d8c36257260ac627131d304e2f88c12941717dc505494b8be2252a1cbc395072e193a4bbc5fb18291dc62f9897686f317dc3b84315862a0de2547c61518a909162fd82448a5b040c2964a6f8c3629ba3aec1030c3d1cae29a8a8e851717c43ae40e38516038a09ac5e10269111e30a844689df184c277453b88b61caa1a6c53b06992d6e2f88b5a98230dfc6084b6988c22da2553c053154d24462f8891097670afc5d94c318c4e19324aec28912b9237e2a288de921f17cc4874c138926304a505c4ed1415252e166894a81db186c0764c1b89a2306a4d4c5f913512fb60e888ee91ef125c47b489d8c262272213c611084d120e3088482947313dc51c4be5859230c21dac2c507692cd62c28be4944715f45f64a03873e2cd2393c2330e4d03be01d80ef00f923ce30d8a028a37161428d442f885e22ec4798a2295b308a456c4c5b8b121f225e7c0110012316a57ac7c5179e2bd2641c49b0b1e193a5d9cbb30c6a00421b5c36b08ae0d22640c55718fe07040f04c7f8aae2e4403e4c7989361922504c5f10aa615f4382850a92fb15ac4d7446b867a28221f6c57d0e0a25f21e8c3cd08620fb2142c6190509046623583d1023131d663a81930312066436e4c758f3e067c0c686e498e715d446b49a9832226a215ec235057900a6014833693cf068c4f34c6d8b0216e2076c3dd01da108a635c54d0b51318656683a30a1e08744684c5984721b72626c2330506097a625c21d0b5130d62c1864e985b18dc0908387053d265e3168996984701040f147a393c21e8c5954c1b889a2afc3b94c15818624cc12d825f0bda08dc5788b690df1303e148894f12662ea434486f88ee30cac3b8878a97f70cac52a87718ee210025f9c58b0fad245e48b89fa97af17ac13040b1847202c41304b6b8be60f5c5b54bb98bf62ee25a5cb4b16dd2f4e33487d4947f14cc51f4bc1832e2f2a0a6c29d029a0a8a16ac2d515bd05360a6812895fb02fc57e4bb38486047c5eb8010951f06e45474ba383720eca593c8eb005e0db2560c191164d0fa629a8abb09c61afc450870116020fa42804a89958225b44de85ed15112e2e2f08bc091ef123c47b4b79815e22ea5a3c62d0c992cd601483388a0f08d42834b1d8a5614940b68b3495eb15ec00880090da92bc65db802f08012a9e2ab8aa695d7193460b8af50c952a9e1e2836e952319bc3dc4a8997460a7a53cc32b0aa20d9a517c53911790af62fa82bd04b928462fb8bd2839b18b4160823b039927ae2fd8a1093cf1604108451b8c5a146a10cc4a70839073610c81cc827700e409d49118afa1544286421984fe05d414e41cd84fe0a7410c81cc896f12dc4dd47f7890a02bc55347b189ca20623d1c39b0ebb2cac2be8337005e28d2283c5f50a0d1876316864a8a4f23cc1294459804200bc1b542458172032c57d4103848a24443008605100a040c3bd80e7142617f4178828917d6313c2f3845912aa2baa22cc601048a181440281030ef6244407385fd14260bc45f58289047a179c13a89830399091630281030bfa1d74122861d0a4e2ab43b387a30e76116425f859d0a9a2a2427788a90cca179410f89e700f9149e2fe875d0c3a1ec429381c509dd149e3d8861d0eba180c08185fd0eea0a2c0e2859d0a9a149c45485eb01c51ec630e82450eba180c08187610f62039c25f8459145d1876302861d100229e45fd461d94f209143ae81030fee187407382f113d61ee433787b28fef29e430187f694f309143ae86050bfa29e45568a910f452bae0b289df93be198a548c59d0a9a301444e8bf30b61287e1788287177e1d8a4a9c4a10e0509163ae8603020609144a982f102ce31343ba4953848a181408181670ecd0916302824512a62fec40049538c0609143fb81030c3a1d741788289189e254a3fbc8730cde21e230ec7770b8319bc3be45bb8faa)) (q (ReplayFast.packedGroup 6 0x184c61986630b32309c2628531172631a25d5c4150ef619b444681af100a0af43f681030eae2e9c186879905b2228c05388bb0d62231c4ac8c27036614c465b44158cda22343ab8293082a0c340b288a2882b19bc419888a86032b843e941af975606bc02788490ef60af466c87ec835f0af4268804f09ee0a1c5d5866d111a2d3430a82f1060228343ab8c811a22155c1678bbf128605ac0d7866300a60f14017845906e210541a44b99878a01cc2ab85b717321a0a5d5c757057e038e30a81651316302407149e7856e2e7a15fc66d1119013e44282bf009d27560258baa857f0af43f682bf111615f42f88be30c3a1e64335c2a910350afe15382bd0fda0abc155879910360afc335888c8e372ac460681ef0266083a15fc7d306f60bac4ea82bf13ce1c6a027c885009e1e646888be38afa17c45e182cf05d2192a4afc3d508aa0ffa027c885009e21242a8866f1116272c419c2cd0fa5013e33682bd0fda257c3db85530cde222c2be85f10c3a206c11585b10b720d2c2688757111a2d5c2cc839518d22f74236846f10da2d945ef85dd106621dc0278c5092bf0d2c15e87ed02062fb41324783859a257a17ec493094e141c32542bf8fa60afc3ab805f00ba01843c182fd1859009e1bf8be30242009c032439f8aa226b215ec39f10fe0af46884cbb80e601e40b549c1986621da1c4c235105d0af64e0880507120a3c3bd839f10fe0af416485f50c960a343db8605133a15f4442499d8a7e309a15ec2c90bea0ba44ce864f094221b415e87d2933b163c3e9439f933a222c164824719760e7c3e94d0b8936122c1748bc718d12ff661a82e8933b27044028389051a26745fe4c558782117453c4bfd8c0a1edc4f7c61f0a7e23bc44283d30fa526761c4828f0ef610f443b844f10921d5c35a8d06928b184c25f899d0cc50e266898388906717745fe46b593de1ad21c4c389110a251443f866f111620cc4af4945871222141238c55061a1d5c4a2888d1a1215f4325864f09360ba263bc48b18d120ce0d087d28a0f15cc6344389848e0e244458cbb0fa6342c43682bd857a21fc1cfcc8305d21e5c325848b0af631a2174c62b0c5231a215ec66d021e252209bc2350a0e0af41748137073e20ca1c4cc77071221b2685c9070bf6342c56a8d1704b531de63b844913822014302830d0c3e1d5c298853d109219bc43f8b77044622b263bc2470ef6343465d816718ed34363bd87d3101a2b546858d0c9a2b1814687c4490ca530ce3098660871317ec68a89070e36032c687825a8333032c12d409785620a044728aff1866066404b838893830a043ab8d1911160b245a6888d0cda21fc4e0830c9a33344c1408669169a2232359c61b04f203bc359816911da06c44588c7f18a1345e065871a9a2b2b543e94d13858a1f4a688c66f1115343e68587d29a1b096c05f871a9a17067c0c6871a9633222c1578b189a1319a44454d078cd2223259bc5a1115902ee2e985e701760a3c59b4d058ae215fc0044d03892a2d762448b5c9743152c5d04d018c222db237bc5430ded33fe06b80ad0dde1a0407f4625820608ac31284b0826b153409a828499fb0f74070842497af17ec19a81a517ae208a67dc30d02ca16325dbc3950791008e5db8401000a008a06dc27104da050406d41dd83ba0d9a2b1c62f0ac61982036c08500d929762e88a5c964b0cb41938b24967718bc59d4cf98206180c3f344f38bd213cc5a14cf7871a004c0048011062e0c6c1fd4cf58cc2086c2b44cf3814e10da678c415068933be21e8aae97b315444e54b9b97b20a620a7c2fd1736198c0a7829e9197040c27185351196266219dc5b70b720cec003802f03c608840e74ced85b225624adc95b04a123d647a843692ff08dc4bf4023804603d2675c3c50b6d33a64a9864c971f174c2ec82e7171d339e2f8842b088a321c3b9461d856e18724a9c48f12a507de0fb820e981b0afc55881ef1819339615587d4853302a421b41ff8532086c0ff4ce3892e321c4f04ce1889e295a622c6111889337e31a814c99bb11445b74cdb86fe0e2c2c84cd98a7a335e227875c98db154c636443f8206080621f8a56822718cc383811f040103d607a81129217069466b443b8806242c21d85ee99af064418d412b828604aa387c71b0a661c3a66ac78b0322069418c4cd3828a03ca668caa30c3d2db63178b6c89eb133423b838b09e9333e1ec83d70255315e0cd855303d1199e0b488ad0cce179c5c2417182da05c413b48af84660a0413b471f8872294a036c3ad00da0c92277c451097e0f5449c861318ae2cfc27388af0d6a137c0a28347078e1c7c2774ccd8afe16e2665c5990e4533264838c7497c712445f148ed847e23b2663cae51175327e2ab81970656123264dcc9b0e210bee251849111ad0a8e2628c7084030bec10082a2967f114459f44c9993e22ea062c0c5016a1be208ec4c9023933163258adb8ae62b6a661c0d70a5933061ed84c5084532fe0818652997b040c2248a5698a311a46284cbb911617d43f64c55910a17e43f64b1398aa2c4c3f74b9b80fa0bf45cd4b0381522c0a57ac7c50b1e2bd2341c3c50d0532e62c287ce996f022c0f34cb58892188248acb350fa9199e30a8667122931e62c18c788fe708a411587f299330f6c2628c98996715cc42e4b638c462d8a658c4c90cc5) (ReplayFast.packedGroup 6 0xf343a68613085109ee2bd87348203176c2e889488073141c335873b04f6186c3a6838302021cec13d8619009e00f401c86528cd71cec13d803d0a0e1864027861b0bfa00e400680030016283c30f86538a6214e40f387308a0f1cec13d8619009e186c2fe800d0006002c14382890e62283c555436b886a1d72180c4a1071909ee180800d0006002c13d80150e760dac39b81030a0e1be41788c4f050e0a2439887451886013c29c8c268a0f0034005800304f619b400a4301801a000c005827b002a0c04182c66d128509ee180873b007a00ec28385e70c5618a413f827b071a0c1424d8c348a0f0c0439d8507001a000c00586f912c20bc42cc8a7316fe176463c838c8a0f141c0b3872c8a0f1cec180850706d617fc006800b00061cbc01e80390892194c398828703ce154c2ab875514ae1d02329c00d0016000c397844903a219ac3a086e10ca61d52370c00d000617c44f0857d0e0a0f4c0d38b148cd71124564450786021cec00680030016141c00a866d0df2250c1b582f118861cdc627804f02060a1c144873113a62aaa322c2cd0e69141e180849706772b8439a43018e7600fc01e800d0006002c3ac830106d61cdc19d8669141e1be41788c4f0dc20a1c0278731095314e43ae433b807a00ec19d4383886a059c3a8436b8e76000c393828104f50c06180875886770a2413a82f109510c0639d803f007a0034001803b001619bc33487510df20bc4370894485d3080c10541018bfa187a027c04f10fe059c08042bf888a1d7215ec293056e33ea0d7c6330cc2198c0d789ed053a0a6c12188b0835f003c12088b1053d0406080888d035e21b41c18d0882030404184804f10fe0af43f6877b02061d5c45685a10cca12fc26d887713b616da0d7c2e9035e222c334888d057e0404027887f0eae15fc2b88c6909760c2459b866485d306bc445877b057a1fb40818669111a112430f8531009e21fc3ab8a811146248215fc2bd0fda1dec0d7888b110a33644248449009e21fc08187570c3e19a4298888d078226d20d7c77b08920af43f6810305d2212415f8301035e17c452b888486030afc15382e910921dec15e87ed02060dac33542bf85d2212419d877b057a1fb45858cbd1036221415b836b057d0ba6180804f10fe1dec22482bd0fda040c17486450c3e14c449d436b809e21fc2f88d0a86770af43f6877b0892040c30f85310d721a7c027887f07c6040428388850a7e33843db8849050e0f04202804106760dac5a84507809e0fb443f4101857a1fb43bd804f10fe040c08087b70a0e21b422489ee8a0f141c2fb850702020e0c445804f10fe1e6429888ef18aa0cac1a48cdd092a12246428c688f330af43f6877b009e21fc08187570c3e19a421e844f111a21dc35a88488a0f04041c1888b0f6e221429f82bd0fda1dec027887f02061d5c670861f109219a421e888d0d6a21da1c1c5f305d31f4c027887f0a0e0b3464182e882030404027887f057a1fb41c18b190be6125c0d743838202013c43f83831116125c180466b99c222121c1c2bd0fda1dec027887f02c61e6405381010eae19a4446866709de201443b843d099104064368383188e04021f6c5f10afa1c1449d8af282030e0c027887f07da19ac2a9888b03c207a40d980411a0e1dec22482bd0fda02b4027887f02061d5c333880504522b6447c81010d6221dc06888c719da25121c1c77b057a1fb44428cbd10920e0c0bf804f10fe1d5c1e085570b6e078411088ac87071dec15e87ed110a0e0c65e8849009e21fc3ab89f10d720f042ab869f136616da283c04f10fe0b3420a8c8317550e0e5df85db0ba2013c43f82a70706222c0d78c170c96122c2834bbf977e19ae153804f10fe0af43f68757061a058c456879905ce19aa5dfc8850ef6013c43f82bd0fda1d5c65e88490782155c5df85b70d721a7c4d9c8ad080a01044d949b5936a22b25dfc77b009e21fc15e87ed0eae2b64585880510360bdc4564383857a1fb43ab82af05561e641c1881a975731dc32649a38c2a268a549c2eb1525267e172823b053910561668bd085fb015414981e8857f0adc2f88b46835f0a9c5fe864c829f08ac155824a809f0af43f6804f029e1edc08187570cde222c29f875d133a10d43bd866d10ee22344a18613173a262a0a7c4d10eae105415381af1092155c15f881b05fa19bc44587d30c5a267c57085850c962cbc34185b10bb217445c7814f0b510bf63ab82bf103606bc42482fd07050afe0d788490aae105415e87ed05520aac3cc888b0fa60b542c28493094e16c46348599057d06be0d78805009e277e29e89f893830a4c67d499f854e18b42f9864d132f192c419c48f15b50bf61498557082a134415e87ed061220cc65d82fd10360aac44587d305aa161424984a70b62166c63442fd882a0a9c688862d133e176417e8996933f2fdc14e81fb043a301463448338eae105415382bd0fda2ac43cc866f0552222c3e9881b0b0a18b4341864b00fa176403d44158cde222c4198414921f184c45189de882b2eac20a877b089a19bc445866d128622340d78805057a1fb4268875706122efc4cf8799121e2ac443685a115ce27024cfc77b057a1fb409680a702d613240a4899f10ed2efe20a877b089a19bc445866d128622340d78805057a1fb40818161011e1e6405384c910ee))) (q (q (ReplayFast.packedGroup 6 0x189c32a80af088621f42f88b570afa0f3c30e847d054e32ac40b4443932214f4299861910890cee3bb8869020622040e8833b0a9a224c6688873195a110a2a6c6270a97184c1f2cb9d11f10cee3bb815d020607443bb854b1546187c4498869086210ac3c1887d12820d2c441874f10ae1e5405789b30d621adc45f833b102e1534400828901ce29bc308896309c60f94312454d8d62231c1a583b30b2a0c8c0d980d10742153219dc7770f06040c0e8854b1546187c44988690f2a02bc4d986b7117e1ac44638431085621f44a0834b0e9e215c31682b712ba20041148323074218443b589e50a4603442b5827109fe06cc270833a93cb0adc215834b10d2193c30e85d90ba2175c4f28a9f09550c8e35b88bf0cfa1ac446389630646011a4f2c42b08da2adc20f82d907d218424d9c965049e2004115895d102d250608187f71089152e3c181d110d2040c12385f10afa187440b822b1366092c35c88d513b2272c16682cf0f2a02bc4f2866b0c8a0c7c0178941034e21cc0b6854b108a2b1456449e590d21e0c2f8857d0c3a205c4d9822b049627644e582cf0d62231c4418539143a1d74422842b1126276c32485b9077612ac23689e5174620024f2c28901ce186c53783591646108a4edc5f10bc618ac31484b311ad276601d855115191e0e0bf818310fa1e0c3e749d38be215dc4b849c18be22f1a4dfc8a30cc526d616687ce93670a9c15487cf0f2a162c4968bc3182618a446b49b1807a24224c6c1ad00560332023c1b90452040c1388abb028227d461c8215010a011a4c5c5f3051e28ea42ac5fb10a9000e001898c857b000c15e498780062702487c003121d038e00180e28e37000c38d46b580061ad204bc003012d1ace00186b29217000c485496f800630324b6c0031649255e0018c8892a3000c67d46678006199a4a2c00318fd24d60018c8c9247000c640437980060de2490c00317f524160018bb891f3000c4c548ef80062a3a122c00304892196001886491d3000c5d348e180062e9246fc0031661230e00189208e1f000c38748ad80062ac230cc0030c311b3600186cc914f000c4c347c380061f0a1c3c003070d0c5e0018316863b000c18e431b80060c6a448c003112122960018a9c9147000c451488d800622b2445c00312ad1636001858c910b000c491407d800601f243fc0af090e10c41e68a6c90ef10e450d486d8a86335a424c453083d03fe05380fe9037029c15788ba8deb1bd421248058b420bcc3324251890e02bc15785c704a21ae445588d50e52173652386408b8f171c2e689b08a2f145c5cc47ed8a2e312a359c5170d6505f628b817c809f2e8402744f58a2e13d23e9cd01009d04d609a804e8f6f335402747a396da013a3cccc45009d1e2e482804e850b0a14027437986f2013a3c2c7a3009d073628b81cc8ef72c74027476b9512013a145c28b009d1d663c2804e8eaf145c474475593d2013a3a8c951009d1d3646f804e8e8b145c5094427884e013a347c68f009d1d0662e804e8907120c02744438886013a39fcc65009d1cee621804e8a7714ec0274737926a013a39acbef009d1cc65f0804e8d5f1abc027472f93b2013a396cb59009d1c9e5aa804e8e2f2384027470f914a013a150c2a1009d1c2e5c1804e8e0b292c027466b946a013a329cb87009d1916595804e8c3325bc0274617950e013a308cb21009d16a657c804e8b4f2b1c02745a394f6013a2cfc51711dd1676385804e8b2f29d4027454f8f16013a2a6c9bf009d152e4fe804e8a931dac027454792da013a0e4c1c9009d070e0e1804e837f06fc02743438686013a2a2c59f009d14be2d3804e8a57168c02745298b2e013a290c521009d13c6278804e838b071402745258c22013a291c617009d141e2a6804e89d31524027449d8a9e013a238c619009d10a62a3804e8743152c027438d8a2e1cfa0e7c517039d0d26297804e868f14a4027433b8a56013a180c525009d09ee2ce804e82a3148c02740778a2e230a03ac4e9009d01be28b8348807f145c2d4403d8a2e0d1a01dc545009d00e617586331865003611a82b11055000e01e80390c0a000c30f400b85b20c32001c03b0eb2002c0068003007e19a437c853100de2b1c3ab403d80761d64337875102ce00f2037c03b0eb219bc3a885310a6e24ec3a0403f8e6a00ec3ac866f0ea20034001800b0cd21be401c86050b0201bc0b3861f007b00ec3ac866f0ea20034001800b0cd21be401c8267007e10ac0a88a0e807700ec13d803d0c8a193a01ec00d0016000c03a8751092e1cbc01c8605007a059c51e8744807b00ec314803f007a0034001800b0e6a0b34080892d16f61c3a03ac03b0c52141c2688b2f0be6105439a403b801a002c001833b06021cbc1d0838d0916005433684410df200ec2be865300df0034001800b0a6210a201dc00d0016000c19d83010e5e11b424580150cda1be401d844108e201d428389e508fa1c5c01c807700de1b8439b8229015e29b415382a90c9612742ec882a87430034005800306760c0439783950742126c00a8a850cd51b862fa88a68603123c18045078a0e0034001800b02c6005433686f90cde1d6460a872f0cd71104329ca2d0071141e00680030016058c00a866f0eb20b3c33686f90a62272c214c70f0b3a2f221c1c5530b7100ee01f803b0796) (ReplayFast.packedGroup 6 0x1a0c4be875480e31c6c43e820500f6205c0ed8795022201c414682930fd21ddc0818a5b19b21ac442288c90aae014c1e287550b6e078c29984e3161d01c6088807100e61c6c43e807b03b61f3c4a2884502ca1ddc66c87e9058a033c38fc0871231044610287cf022215d42c388d70c621c6c43e807b102e076c3ca88a30fda13d429987e90c820a4c5238159108a01f440284c50e3d19063e785750b0e235c31888a30fda138c29986010ad600bc15686230eee296c35b88ab117e1ca427e8641126e187c18f847d10d210ac4e28a5d0d5f2e7448741118e3621f4102833b022217f430986af05261b32357c7cf040a1abc45184f50fd2044430988730c2a200401781db0f2a01ec40b82ad0f261ddc4e2895e8f27291c0ac88f9100a168426685b506fe0f22357c2050222184c43985250bfa1a0c335c87710890446088866b0aae211438d887d0a0e180467081650eed04463358557108a141c300871b10fa08144518ce10eee056403e85a1167616d40ef811089eb0b1446641df87320f22088c2050cd6141c2ab803d108a180438d887d00f61f3c10688b319c21ddc149815903be01f4025811103da20145ce80150bce174c2f28cfd09e919ae38d887d040a01ec3e785a717d216c42dc86010b321abc03e866b02b2235c3bb83bb19c2211238dc20500f61f3c0cb85810aa612346368be90b622f2c1c9859911ae19ac357c089011a083445981e28cd718c4335407b8f9e0acc03d81f3048220bc102c9c3110501ee3e782b300f61fa4146802f0cd2220c175830c80f701ec3e782b3050e2e7a03dc7cf0566261c400802f03b61e5415781030f9e0acc3bb8cbb014e22ec35b88bf0cd2220c31982eb0fda073c102816b029201ec2f08662840b1f3c045808f010e31b443e853319c2138c4228c290d06155c10281e28b97148c1a18b7283b7076c137c817041f1f3c165871b12de161c2ba879283b7270c44187cf0596237c400820f061a1814456815d0eee201413785a110fa338442285570b6215d40ed85cb138a18820edc7cf0c26131446b895d03b62ed2137c1970b02154c105821d0b61083e3e78a71032a061c00a815d0eee0b2c46f8801045a0b640178a7313ee1fa40bf814f0d62231c522887307ba040c13780d10d6e22fc0cb887d19b22114537820f0ad6161c2ba89af0cd2235c35784c5110529be3e78a6f005d29c60178a730f9e0b2c5384a73843622b24fbc7cf03260ed40968a6b13ed29c61048a6f80ba228c4404a6b859622b409c8c0a8e3f1c7c4394a4b8442073a523c557172d28ee03a839e946b08cc14182608b9b121c2e64a19980e22b40d74a1384660a0413049fd8aa2259a46dc5e507aa0f5c5dd4189846e0624146826087f3184c1ea800f07f20c9c5328b9d0bde243c2798071098a330446d80f0819f0a3411b8007001e299c12e85fb019d079e29885330a7a211402a81e70eaa070c0ac807c93df27b428383070b9527b61868165114527a616c82eb13f608b440b49e58b3215c42d849db913a0d124e1c669005d26d60e282871386229409a49b3805e19a444185990c5e30ca4d8c39b072a0dc24a0c93118e1172e13d87ed084e18c44a043e78d6e22fc01781030cd2187c28185c3110611f41f385cb0fd92346215889711a226c24afc0a70991257659d85a11283301446b48f7973a01f2468c02f112e184c440c66911051c76149871c8b9721a42e985e50b951e6601d80750f311fb6292827b0cc11ede4a6895f112d1e0e03a85ee8ed7255c20046bd95aa324a256c237047200521d1c7b701720de2017c881005e1fa42fa82c90f060e8c253849311ae12b435e43a38f0622043b5802f0fd21f3c59782c90bea1614370864b0c3a18ac25583a3159a143c46887ed0a89224e01d8b5a8f07220401787e9059217d461a864d0c9e18ac256476b8ed6220401787e9059218a431588d711ee30d23b5c02f0fd2220416485f50c9a192c60b848f09591d6613d865e8d9b271430f402f805e1f3a335c8a3196201f22e5c75d0a0610ac2e54645850e279a1afc5b506be16c2308c5f311ee2d0a2cac5070ae614a42d8402f805e22042a6c2cd0be616145708c9d0c95152e11582a9049511be215875c8887029c62042e986f63242028c8bf0eee040c1e2805105d20e8427189af12c615ac18f8369067a290c28c42e994e218441b7421f84f61d62017c8690206220410f80ad08920ba43d9802f10022abc43e85f10f0615f44b286b9147a2b244ec88d50a722864385866b00ea0c7c3bd893f0c2100be174821f1102040c3d98869089228f456485310a722a8c42284710be215f44e585a90e1619ac03a89db0c920b3c255802f0d9a11bc2f742e9843e21a44408cb9020628f429882e910fa26d44e542e9820628f429885b10b72338429988450a52151434183bb11ae1f3c31582cd15c2192c24984730bb2222c4688a6b000e0654174433b8a6214cc2d3421f91021ddc19d87b3043e200414989b505170c3417688f8843f0a4c0ae87950a96110c4418869020608a45bc86b1118e087c15b881705be0ecc14581b30a99087e1498869061a23e416c821f0516153656280550aae079a2a5c2a70552254440b428b8d62231c136861f036614c40f38055108a14dc29e887d0afa0a2c50b8644888705743ca86270a9621a44398893079a)) (q (ReplayFast.packedGroup 6 0xbc31c8339095e2dba03bc7cf0aea161c46b40178f9e00542c0803b1386169c441401580a201c43d987cf002e160403b8873013e06cc0dc88010c3602cc21581070aa2266c195839f167a2d842f584ed002a0254076827f08da0bbc17884ce820f00f453b894c816701c465387b2813f01c43d985390c02233c03887b3002e14e4059833d0c0201443e78581013e039e2a8832b073e0db415c8b3d003e01b2059c01700ee180443987cf0b02014405988450aa20cac1cf84531666123459e84e10fd205fc050807f19361472059c34b013f027c4a6861e813f00f4028807710e60f5400b87cf08aa271c04f8015040a13b40c785810bee2c5c30980b311f6166415140b39416063c2fb8b17113a29945548c70813f11541ea8cfd01c202cc2f08613013e26f44484077802e01c43d984070c1614e433580510f9e16042a8832b073e12340d186cd00db0cac2308884802f005c43e80770fd2180442280710f6614d4028806d0c3e234440080d1069901de3008017108a21f40178ce10cd2077c3bb406d908a01c43d9853500a221dc670861f11a221cc0738776802f01dc43e80510f9e00bc00b880100da1fa42fd82c50186032c64980b905ce12b40c681f516a6114c33488830c260fe46608b6f11ae161c513406d80e21ecc0dc80a10c0214d4017874f030608a403f8b01136e1aac4d386b10d6e19a42b68215118e232433e82710e5607540a0806c802f01dc0288115002e02cc0608205002a1854178823d020e2faa08ac0510f9e17ec14082c50d79005e3bb82670f9e01dc050887d0c020d2c27180710f6614d4017805107c61fa40c1807f022a094c40b86b10d72188c1158b630d8a2324352875d136e256c1e58669085627142b5856f0c7a220c17889b3025e04b408b898d027206dc0668017004a0c3c10686cf03d6080c363829704260b8a0dbc61b012a026413f846b084904e60078007019904be3e780510f2a2cb46488a6b02720ec203fc0510f9e00bc15782ab0f2a0ba440b407790fa01443e7802f00ee02ac3f4807f055e0aac1378794815717ec1408233058a097a03fc0ab0eee045440b86010696138c03887b30a6a00bc02888570e9e060c115814f0eba26dc35886b90d6e10ac21e89c511921a9445f85010cd20c7c31e888307fa1fd4178896111de26cc2c9807f05f606dc3ca80a7022d04563e780710f6600bc172823b05660c34140820f0fd21e540c180a704a61ae435b86a5117e2664334863d110604bc08a882a81570144102861508c20bc447c8b9d167618c44b687f480ef21f440080770156079c3f440ab80a2118407b80710f6606e41a584e30a6a00bc42b874f030619a444180ab063e140437f8709118e1aec35689651872006402340ab80a21fd41f285d113e501de43e807701561fa203bc05110fa2004173845307aa138c03887b30a6a1f3c2fd840107fe0c7c19684ad1386220c309873d02fe063428080770dfe0bec46389e90ac50b9e03887b30c0214d4366407780a21f3c0cf801507b217ec017863908a62384200839b122612bc03b8930821301442fd87cf04b6097c0cf84ac81571ddc40084e300e21ecc29a802f00a2091c0c1822919de0a5443983d508a602ac15780a711b2256c358831f0cd2231c46484010fea220c2e88b04815700bc3ca8b2d11d22202052c2b3115a0b9c1864051814a01440ae8794814b042402888690eee2cb43ca802f157e22b444085450f9e00bc03887b310ae20b43a7852505e61c9c59d863111ae25741c78587140e14c41d0803b0b6a05fc422887d076e0114190835707de1b6c05580a5116a1c0418a410990d21ddc03886410f650146017886900e21ecc02887e902120a9c15688171386220c088863305d61ddc3f686418c020cee29c8a3c821321a402887e902121ddc0f3c02f0cd2077e44187cf058a044614789ec821300bc243812d0f9e112433482c511060424298899110e6044443e81e702fe0cec1d0827b108a00e419088170c461ba42b581df04210cee09681090a62112452941e7822221f401780a9025a0424298899110e61124334888300e20fbc190884514a61cfa0efc531005e19a44418a53074209ec2da81db8112077a088c12d13b2042622487cf058a04240d08581166623fc3c44109805e19a444187cf00e22a8c4c8887314a609ec2d3889d180a31ca028c86900a21ddc3e78103005e01c43d984490cd2187c4418531154614e42c085a680a300bc157805110022de4114887f0cd221cc44186b11192231c07b80710f66215c3a7810910fa2a8c5578183158a1114191873e82131f3c30980710f6616044ec85a713ca16c42dc8a1d0a7206e42c9884511ce116c1dd80d11982235a028c05113b21f3c0288581138616c444180eb8b4223e2028c02f055e02bc07b810300e21ecc43e8aa30306264412988730d621adc07388c90cd2187c441842b158a11140288289088e23ba03dc8f9038204244aa4071840a1f3c38d887d00e2061c0c981950fd20054081807b052627b40f382070c3e10ac07588970c2633f401e89ee81d7038c2ab871d0b4e2fa40e7407b805e01ec40b807102fe1f3c0c987e9029e1adc45f8103030e065400a871b10fa08140ed87950eee336442285570222190419d8be90b6216e430f807d0b320eec21589c501d6235c3098cc08223) (ReplayFast.packedGroup 6 0x117e1bb806700d60dcc1ba80690ea6050441f809f11261f8222ec2d10f8d115e315814f043e30d2228c64d182e0d5c0a74407825e0fe60f3864c87df01f42a285b6804f124401343e983060fa203dc29300f50fb61758a1887cf0a2414543e583be18421e9c60b10ed0f2e2ab871c87930eec657412f83be04ba1e3c55315850f0e268846887831344232416b89a205aa1dec4d1095d0ee626884aa876f134423343b189a20f221c7c4d1099d0d8e26884cc802b137c00a416982d200520adc15b00290d6625c801486af122c00a434d8912005218ac4d900290c3e22880148613115c00a42fb89ba0052174c3c700290b9e26d801485c70f0c00a42b987820052151c4d700290a8626a80148537130400a42978986005213fc4bd002909ce25d801484df12fc00a4265877a005211ec4950029087e24d8014841f0ee400a4205893200520afc15f002907d624f801483d7117c00a41e7892e00520b1c1630029077e22e801483b7058c45688050c662e742f082b502c2222c2d0803908f106de29489d6828305040b3c015074222342a28b76829f004c00880090d95050630c866d10c504be2f286290c56184208bc103147904464ee8852813f045c00a809f0f560d2c01785070222218c13d88a9114609ec1508c2b0cc9044608b8015025e113c088412f813e1eac08b8015005e040c283861f0cd214f442f885b1412325c2ca8c7107d9045e3368863005e02ac29e885b043e0456337885e821314f4055c44b0eb9027e08185430c3e040c37b876f00ef112c038c1670029011646c8aef0e5500be0818077002a00bc41f853704c900be017884f00ee0054220804509521eaa017c02f09c6216c2708071073d01de01784e310b602ac03b8863020600f441f887710a6184c59f8a1d109d01de01784e310b602cc336801500ee0b343e34077992e15f42f889cb0c96193c2a88629092e126c41f8a1d0f4d011601784e300ee216a017c103008a216c299861f005e02cc33680150f8e15344278449022100be022885b0a66040c01787110d76218c084885f0cde00541d683a902c61e3408a87f905e2027c3d588cb0ad6230a08ac2af1176029c088c1670edd0426081804510b614cc30f8863020e213c4a185f318761f1a083c441143a10c400a883f0d6a214a022c04500ee1eaa059c66910bd01de2a980770ede02cc00a866f0cda217c431857d01d616c2059c0770ede040c059883f143a21dc42788530bee117c27788630cd2338c42f40b38aa6118c02a8b511276142417e407781661ae437d8107002a1ac4378810300fe20fc07b8553048e24ec2be857f10be01dc4278449194219a435a8862820f0eac1d3844d0cda19bc431885f13c611f426940b381660054336866f10c6217c2f8857d121a1874167880f14b61e32059c10300fe20fc055c3d30f8d027e143866680ff113c50d40778bee0cac62a845d139e01bc1ea899b183a2d72022c103048e14e401787110d86187c21580450ede309c51e844f087a0054427883f10a617dc2a8832b133630741ea89cf1a05011602280718b021f1a022c5390206187c21581d1008a213c038885300de10e4073883e80e317dc29c83ad0752040c1ea89c700a200f453b87f904522d3c0dc827101a201c4484861310c501c633482df10be187440740518aa201b44d640458882287400a883f0aa224ea017c3a9075a146200bcc170c9a15ec139401580ee01c400b8051008a17ec3f485d315460054017866911061c9c38788970eb901de03887b3002e21f402880450bf61fa40c185d3005e00543e78669110609ec01c87ed0e76227440b87f305b2228c03b86230556053c54a86b111ae1b1451585a2808b027c3f48045005e01c400b8aa30cd2220c03f801500a21f3c16280ab0e7e044455686cc813f005402283a100e2005c551807f005e014408186690c3e220c215827b0a4a236c2ce873506b21002022c071002e2a8c03f80510f9e01143db809f0166041c162875d0fd1041e01789ed1101030615989508167005c43e80710f660a245578800813f21143bb87cf002e01fc43e805119b20452022c09f0f9e01fc00a802f0c72244c02280b30fd20b14084897f051e0c2465d86690406220c56685250dce12ba022c09f0f9e005401786390566030402288f90a8a07bc287829b08e612ba022c09f0f2a1f3c422807f005e005c43e805100e21ecc3bb894d008a041c08ac7e9015620043028ce0820f060c1578a40818300bc1758880816700bc03880171546005431c866911061d7413d88970a1e2274257409f8f9e0b2c00b807f002a0144017815d115a058410781570a8a2ef404f8a69140604f466783ff08ce02cc03b889d110102ce10885b507260d8a04fc0510f9e0bec5db8ab280ff01fc40b802f002a19a4441863305d61fb203fc9c31106014403f87e90f9e324c0c6801509e2032c25685fb04f6149446d85ef14ca161c04f85b503b60b14108409f87761d0203fc0a1005e005c43e801500e21ecc0c1807f11a62a8c3348883013e0e843aa85a7114615ac1f3409f802a08ac01780a111a601c400b8aa30cd2220c292805100fe09ec46d87cf0206187c21586b10d8a188c44b894d113a02f40608077013e174c39387ed121e0b6454a829711ae07ac2d1409f80ee16d4028809f0a1e226204fc01700a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd44a185ff06a614c41648139034206440d285f10dba203451e8762874705a445243778892053a1bac139022a06843e54353859204e40c881510c5618a42f18b8112ae00441cd864e84ab0b2451b414f8bfe187a09cc62b0c52178c2f881390022004c0048317029e144a09cc5e30be2162428685310a260e6c1948115128617fc336861f0e8601c4673876c822b18ac31485e30be213dc638811510ba144a08ac11509420d4c282864f0be218a43158c710bca0454250840304b209544a182cf02710456314862b02290dce2508402822b045439181a10f910d4e314862b18e2178c0a88b8084ab18a43158c710bc609542be8b80857f04b4066425589d2250c0a086270e8a17c4643842b113d04562f886290c5631c42f184f710ba142c2a98247022904e633685f103ce04e40f58c86827318a43158c710bca178c2f881e70806202c09c85891046193c01582cd034d054631586290b12053e2c587c8822b250c08a8107028319b40f341158c5218ac63881150a6217c4321846f190d045631586290bc617c45c085110b12162c088c01318f5041e2be864e816719b410f406b8c5618a4008801300120afc36a4069855a1732033c19b124d00b608a802c805f056c03e402d8282217c0b4802d0f5600bc4518478805b00b43008111109e14e42358863020e187a017c02d005e1f8427a87c6805b00b4088884f06ee0dd41b9806b00d2019c059842b08621104222868d107e0d0c1d082b902a20dbc5a0839d0b7102ce0a0814f0166218a0a7c3a7005a216c1d1883f0a7a0444427832107520d4c36c86f10756148c12a811504ca09ec0a743ab8222213c1d588530c06314a0a7c26f113a139c0a743a384aa050442f866f0571095612a802d10b6044442783a9074e14c41d08507107e1eac1908ac90b7a17fc51088630ad609ec2da433784de005212ac5b702820eb442f415187420444427837706ea0dcc035806900ce10c422081510d1906fe1a1830906cd05461a18309013f0ae41b3402d80ea054441f809f0fc217e40df87f908e208cc01d802d04aa0cdc4e7850b0afe053c1ef85ef0c620e8a19bc151107e027c3f08075037e1fe401d802d034a04440a0885f0a120cdc1c985af075b09ec23c402d907e027c3f085f902221444552802d142506fe0a8883f037e1eac088884f088a095e3028ac884ab069422e41bf82a220fc04f87e10bf2044403a84e903362a94286846b10c609ec30b89db1a0905460a0885f022a19a443182b90b3905260cd80b08223044408ac1410229050e1ea87d300ea2502088c1110fc2027c41f82b9005e11ac2ce88628223044442d81bf0a6214fc29e85330f5620fc15c81430a5216da0a1c2b90b6e095c15c81df0bf6050c0a885450a4205241b8896d08ee11b423a89470bde24d412a8c8a8293050c029814900f9095e15c81df02862a9c1b383270b6e1514294807d04fe053a0f2c2b903be0d641a1870512da0d9a0dfc14303ca214c0a181bf168a118a0f2c46b04de218a088c14303ca044441f41e58bee077c1958551139e05e40a7823d124a12ca0bcc46d08ea0fea088c14302f21eac2a181bf08d6218c1378110837f0ddc1ba837300d601a403385ff0c060fac4314179828607942a981bf02f107961a5830f19e2122442941bf813e0a343f04179813e1f840cd85f7075a0ea41d388a70196030c05c81e10ede1b2c0d98179037e113c28886010a6e147c18f8b7106a5050e1d483a7091a124424585f7092a20fc04f87e10286119c12b814f07ae0d3449a83fb07fe0c7c05080c3021a1dbc0f283530dbe1a0450a8c570f55079604f87e1032214c424b85370f5606fc0f242578916125441f814110be095c23c4467907e027c3f0837706ea0dcc035806900ce10e4227868d0ede0f5444889c710ca038422ec1910d95095e2b884e70b3217f430988530b6210e42a98ac90f55050e24a883f091a122c2fb849108d6218c0a1814f09ce1494309845c828718c41eb834d126a0ffc233847b001e08dc06482570286049c03e81f9105d125e29c854306f220fa245c48b091a05041bb837506e601ac03480670166218c24a883f07a600f434683d5171112560a080b310c6123424882b9002a0d340a78ab50f8d122e246848b07420ae400a834d12e5122e41f885b091a027c3f085fb09220ddc1ba837300d601a4033848b0d1a148c24a83d51695125624684910282217c1a6814f09ce11e2248c265047a0052245c48b08c5123618781eb03be214c3b7883f068a122442d848b8c063382244c3d30282217c30b8478874711ac43143798852077c1d1832b0a9e0de41b68367033606940618bd488f319a4431446b828202ca233c08f0029115e309826f09cd11461f2812f0ae619220a0c467028200bc3f082c908a218a422b4469843e193a228c467028200bc3f082c90bea2fc42284467828200bc3f085f5059219b44a189490f8d11960f38015057215f42d687710bbe197a22fc2b90b7111761e9885287d709bc3464141828220fc04f87e108ba117c4318627028220fc04f87e10bea0ea41d38c170c9619342b5847d08ca213c222846710b614f4190835314421b6c2e483ea88cf050441f809f0fc217d422f88630c4e305c325864d0f0a11962478573029d117e22f8141107e17fc29e866d0c3e113c231c0710edd) (ReplayFast.packedGroup 6 0x10ac337888f0be6026c44480c5019e296c40f87d70af60b0413e8b46819f040c21586b90d3e267430f8ce10f7614cc42689b508a62024679887a818b19bc44789430be6040c324827d133a187c3dd85330b29026e337888f00d617cc081842b0136192413e83f509d6227c5c0409b8cde2fcc44740978aaa259a034c5fb000a003c05c89350806077c19c402380d2008c16388de804701a414180cf0562008c2e985db11ca2bfc34980951751008e034828304660b9414282b1018a008c0d8899f0ff6070404b85d10bae1a4c5c6809b17521aca067c069019e1f5a034c06910e20a3452c80c4820b066c5fa40c58bf6241c4a78ba903321be2034c0230efe11240b580230efe22242fc80c50f3a02a40cd828d11ca207c08288b50e4a154c5ad8b7d111e12ac2b58068820b1a6c011877f051a17e4062879d0152315c020810482d7085c447810f059217d460b87970c96031414680230dc6187c29985950b0a10741868357028f051c09b830302d5085e33780230efe1b8c10b42558cde058a10bc61f19c214cc0a4c16710990316163828d06ea253c5d480c5149d008e01181491099071615c8370829311fc3eb40b18bea0952011c0b10292222429e8023153221c2058c2910c02180c37181c510f608cc4794023946217ec06182910162098411b86f9009607a42fd8c0f042e141c0a48291018617ec1308905016208dc37c8b69146a00f433781eb07fe008c1518b8a82930a442fc819b0292303c19288710186229c13081eb046e1be45eb83350fba191c4ff43258522154c1f18149033617e419286f909da291c55243258522275210bca29111d05262fc8291029106b62758150827317cc0f3864881b315ac05987e510e21ff427b846710de250c09c80450ab6036209cc0b30fca1ff4153864b0ba204e440982a9173a22b43c84139854e192c2e883ed05d606b433040d98a6a02cc3f281830ffa06e411488710eae1d1c02288d9134e164c35886b705b2085c61988c70cfa0c94433827113ea30e438a80d9010a04e2233c87108ce1f2a1c9c50b072616ba255c50d0b62088453f449f8b4e09ec60285b70b220ba4451842689370ac41f6449986ae087c3d3449784de00be0b48805005d12562ab8972891b0ee403840b381661f2a245c345060102ce059848b10dd0f9e0b488a284370844105808704350cde21583368437051c10d40b385a20f9c2fa864b1286193c314862b01661e9a1f3c48b0b0a21ba19bcc1b066d033e0c982c507ce13d406788a505da1c7a245c66910e2119e337816908cd12260ad816900f911e61ac801488ef01ac4f041ad90d614e430085930e56187c38886c30c7207441668ae108ee0d5c23481f50f4e18a42cc8565082a21c410585d912362e8c0d68cdf102511de60d866d01d621c223ac5f9059211be03583ce88d70ac4186446782b601f42d0880504e60b9c55a85b50b0e1e9a10dc21b00f9118e2ab845e88bb184c13786628813014c0f143ef85660c340b4858c87d710f443343e580d617c43c243df89c606e41148183055e26dc125863b0d62231c258840904e10e96337805b00e21dfa02dc66f00b619a41d5816902b601f41ef8103074a1fc21efc3ab0c3e2b24298884d075b0ae414d43a58bfa1b8c45281c9115d0a6e0b4815b07dd016e224805b07bd084e1eb834d1071016e02d85f7087a113407b866912d221ec2a880fd8656266c4e7823d069a107202dc43d089e1124226842b01ee0f7c1d685390e8a19a44b4887b11120ae41ea84e307ca0d6414d82130fe2060c02d847d040a1e7405382af04a61ac435c86b70b86232434f88bf0ad614042da831f0b261cac28c8809067a186c1b484250082034407e405b8fe203dc0b4816300fa1e7405382af04a61ae435b86a5117e13fc280856b0c7a0c7c2da813107fa166c02d83a51015084e43d853907ca0a6c1ac84e307aa0ae42fd82a3126a2dbc11b84f302d20c7c4b6807d0ab2084c2cd85b50ad6157c27e85ef0dfe186c46488090e562b8c19283410da21c4a1f2c2b902d20054248834d02b6107403e859b0b6a15d43eb43df8cd221c21d6c43d089a03dc334896910f607961ea8523068621241d081e4875714e43a2861e875301ac2f8857d0752264c32543a9874e21c41d489430be603dc215844d12d210f415c81e710f6192400a83d50ae60d641f243a982060e9c4388ac90c3e213429885390a7e2224195857d0e150e9e08784490fae0b342c2892d0c9622242fa853f0eba1fc21bac2c715ad0d4e2928758827b019441a813c86470b2453343058c4e1e5a0a8c5f11702143418f817f0a4e0fc2016c02d0645011e0168046827300b433c4115805a1a2a03bc02d0ce900c6016803080d701dc03581390c5218ac0048013002204543d38a1d17b21b5209cc151027101ae0a8806b027301dc182406b822a0d4c0a881390c5618a42f185f10f4e0044009872312ae142c298842900d501de314862b02720d4c1ba81d1059a04443de8115128617fc1d38077022a0ea40a889430eba14c433682650b710ea63a18445088201c43b64077908221b456480770ee50e9e2f185f109650dd61d3837507520b343cf41a7800a003c0d343a9874e05442f18553142e2e021d3c151027218ac31485e30be2004400987ad12ae154c285437582a20c16182846886a7)) (q (ReplayFast.packedGroup 6 0x1bcc1e680b10fae043c30a89a302e212d414b840f081a034419e89a504ea08fc4c186dd00fa0b8c22c402f85da096437980030f9a1ef411982c90faa19a43eb89a501a226ec25a802e85db1f340388763040e02c40bf8259116a228400182a713e2000c3de8ad105922c0c3ea425985da0c32126c75d040f000c0e3c4490882044a0b6c5430f3d02c6176800301621ef418681a50f0202bc0b641a5828a0b3c3ea866f040d05b605887bd02060c3415381450f8208ac126861f0d72235435886f10f020b5c0c887d7128605b20c8c61f0a62128c3cf8ac90a7e14e43e287d100ea24420b6c5310006268c0b6842d12521f3418f87ed098a14cc56d85150fa105b64d184b50006117413987cd07a226ec23e80d1134a176456d8970828b0adc3ea86690cde1f5c30a8c070911037e0a2807c816302c43ea823301be11c413b81c90955037e05887d50c02037c3eb816d15561e7a0b6c2330cde0d9a06fc0b117a5000e00187bd05da05b4457861b034a1e7c56e828104ea1f2c11981c7120e037c16481910ec5071e0e389eb19a5071e16487d50cde01c4601848882db0bb43e580030f7a17ec140838506d610ac0e3816d04b2110c3e6843d086a044a221c3d50c3623b43b541c786d6000c3de87cb0bf6284c06180cb01721d8c36e844d038e12221b5c0030f7a0e14164836b0fa90e163e580030f7a17ec1408385146e05b40ff436b8cde06943cf8489194e07220d2c0030f7a1f2c0d282c90faa0a0411986690cde1f5c1b3cb8509110d1e02d879e85db0bc41b3400386d61f5c00182ed068d0d9e17687d7068f19b4244400386d61f5c12387cb095a1f542f98443095e01ec143800306ce19b40f381df09120d1c4aa44af8f9612b43ea836b0fae110c25e84bb095d12f62f984770aa20cac250848f139e1f2225dc79f0f960dac3eb84ad0faa110c3e8853f0cda17cc0f381df057204bc324801515b61d7425cc359087a1f32221c1030f8a04d43cf8443051212e2221c7c5026a110a25cc6f70ec5110e3cf89e7061a1f0415382cf04561e0422184af86ea1d8a221c44f088504d6081807b050e1d8c03f8134895b0dac37640a387aa114c05144a3850e078433681c1091105be0fe816f18e21f242bf851288ff040c46783fa86d71f2c1b587d5094612b425787c90cde11fc0f5c23d04ca00bc2f286590afe0e740f587d088ff18545ce848883d7040c1fd81eb03be11fc3b144b187a61f32257c62f172912b61b587d50c2a174c5ce84ab8cde1222251c7cb06d61f5430a82f10c62198c337827286d70bc432a86271346194c4b0859905761f4429982d5093613141b587cc893717cc56d87c90942192216ac62705aa04e2241c4310f9911fe67087c488cf0c3c5b742bb8fae15f46378bdd0f91009e01382ba887f2b243cf441b89421f2220ccce10fa10dce2f286290c5625b41b987c887db189c1f0c99718610b0e15c8014850713b404b41a5850617ec4a781ff1899064602d87d482fb0ae40ef837900de29e209ecb1f0c3d044e0388762821717c43c140a38686151c1f088fa804f032409685fb048e19dc11a80a3004e0b0c1f681130322069436e83d9023e208409e810b040a128c1db87c9083220f2089c3ed08360c3c1b883d5048e04b40518235019217ec3198613022617bc0be838888370b0c3e287d10a7a0fb42158a330f99044e31980270a4a1e8c2cb81130f92255c64a43ed858603242fd83ed15e2177c20d849b0fad0fb606485fb0322069436e83d9087d0b0e06485fb07da177c161843f87f20ffa161c1df0cde0b0a20dc66905870b0c3ea43ed87da1f5c1fc841b0cda077a20dc247025a028c0648a970cd230843ea43f9894a08141fac66f0fa90fb6123812d014608d431982eb0cc21d2c14e43e182a60e3a0ffc90701961b720bdc06b059e2baa0bac57718b5003e3258649001e0d5c10f87c882ab088413b400f8c8e18a41c58525084e14ac2d1865f02aa07fc0bd800f0b2e05d4241841b0672079c1f043e3874a223a0cac1df032907a62aa81e886f70bc44b086650c620d8a1b3c5ed0bbe0f641ea8cd304f10d1e5a48c5f07fd085e3fd8826840f0c340b182d6832b155c15c84630b6e0d9c66d855d12d9052e0a5847a830f085c10385b881c726443e6404b80962ec203dc347032a0dd403d80e30df101ee03d818701c61f5a1bac66d00e10656038807b01c606541b8c66d0fad0d1e06f895511f10ce6236836286370f6418d4325961a192a181c5f307f10b561398ada82a3040c44f815085a7338442542c78eca0aac3be42c18cda058a14dc6550755089615b8b470c3a2adc6594115822a0892142c5b100aa08664c48a4a842f0a1c0fbc3a30619048615582af0fae207c090879c838713a40b4829b02b60ae403e854503860d1c3c583448247090c445812300f904ce1d287ba82430acc1bd812107020e2c5d986f900be15d40fb4121856625bc4568133024207bc617841c802f250c00b864a80870614021416b92662bf456a86f8819f040c52f40c58bda08e437a404f9286013c06287f117b6263c16788710c9e192c0fa85f1087e2222062c9430bea26ac1698bf10189013e0b5857312860b3c32585f50fe221340b58573059e2f64444804f0a66033c252887103ea0666220875c82d70314067c2d50fad031624982188137) (ReplayFast.packedGroup 6 0x4f400187bf0cde038c45182e90e5e16dc3e88507028507ae3e2813d00061efc3028a1a83d31f1409e814100061efc302861f038b1f5c29e85430a6e1f443cf85490575050633487d5028207143e2853d0a8614dc3e8879f00d611dc2ca848f0935071629881a9036319b41d641a98a6612f43e840a38a46028a0a0c6690faa05040d486690faa000c3df86050c3e19b4215812f057204e4038801515b612e43b141a980061efc30287c5027a187a04fc5310a6e01bc3e2832b03be027a0d3c5310a6614f41d687c4834b114c15c810b84de115c248810b002906761ea830f07fd0646220801c82ef077c109417589060072083c17506ae041a0b8c2d503be11920b6c29100aa07a20afc7f70f8904ae2fd815f04c5009e01387bd019217ec12a87d5094a2dac1b9865107fa0ffc1ce832d07b204ac0324027804e1ef20afca55046e08e419686dc817b057c05e83f9152e263c12a87d482bf11843e283f901d505563e88143955e1e7a08ec0030f7e1f2c5578441088a0fa40b387c481e317c40bd40d780061efc0758763013b181420c8099813a02642fb80030f7e03ac3b1834b0c0a278c3ea866f08ce0d1403f8616813331c404c809d813a1f5a066c23718b1027633484770fa902661eb83350bee000c3df80eb0ec604f4318809d01420fdc0aa81430bde02641c386dd0f8208dc3de80cd023a03c466087cd01ae30545d78cc68287000c3df80eb0ec618140af409d866a17dc0758763128e050c04e81558a4a000c3df860500fd027600187bf01d61d8c2fb8947061e18c41eb827308f60d2c1a2860502aa1b7404e843b02bf01fc03a41558bee000c3df80eb0ec604f430284ed087605dc564807f0e5a1e7a0a1c63107ae0cd42fb800301d60d2c1db84c50c2611ec64c803d0286027436e81770f31054656d864e829f19b418287d681d703ac09e80030f7e181423b86fc81d704f400187bf0c0a03ac37e402f8faa0abc017878105821f5a0a2c531029d03ae3ea80eb06960d140a286170dd9051625880eb87aa11540a285f7138e2dbc47883310dba11dc3ea866901d629943eb40eb8cde19a407587d705d2228c22e4145827a1f4429e814481d719bc33480eb002905160018a2d0f7d04f6227844b022504d611e810b869a1f22077c445003900be31c8247055e00bc3c040e38cde1fb421385d30c6207ac3e4402f975e00ba058c56b0ad102a60ae8762803b00743de80e3015e1e0405687630cde057a00ec0030f7e02a40584019803200740ea409184620242075c26f0fad02a614680e30cde19a43eb80eb0152044a075c781163623a2071c66f0dda000c3df8605092e1f341e6848900e220143b184b50d3102c6302879f0cde19a43eb861f0a62150c29c87c504f6019e15c85b6805f076c3e0402b8c0a2aaa007c6050a722402001c02b00061f5c33487d5001e28e40358ad2801f003c14087bd02060a1c3cf82070279000e178800f05021ef408182890ec60a1c3cf8207000628f4564853f0a721f143e8868f0fda09ec31883c90f9100ae00782810f7a040c1448763050e1e7c001802b0fae28f401785310a7e14e433787d11472169a017c00f05021ef408182890ec60a1c3cf8207000628f4564853f0a721f143e882b90e5d00ae00782a700060a043de82890ec602b408182870f3e081c32a86690faa06441d581a900ea11dc2be847d02a1003e01583a3001e1f5c01787c5061a19a43ea82c90f7a093409a816c801f0bc418680b10ec6019c3de810300560bc432a802f0f8a000c65e8145034a1f4416b8639021e17c403f8a39001d02c603387bd005e1f1403d879f0a860932033c02b0226091c1788615061a2b44001802f0f8a081c05880a901d61f440338ac10f3e23b42a180e281d700bc3e28207016205fc2a08002805703ac3de8207016219b43eb861505e205c4119802b134903ae33687d705e200bc3e2866f0faa093429b8652805f00bc1b880ef0ec6042c017815901d60dea077c02f01de05543de8233134a0dc20aac0ef02161f3401780030cde1f5433687d7169a269415382cf044e2f7c3c040ef81ee042c0178207016205fc0688b8d01de07440aa87bd18ea025412c4155840e000c056866f0faa2b94127825304560a9c3e0862d036103be06880f702161f3401782070162000c3cf815501de069c0ce80f30d6219bc0a986f10faa268c25b87d682ab081c2388615075503be077802f040e02c40b8802b84b200ac04a86dc821703bc01782070162186c47681710dba255c015802102aa1cdc0e28279021609661fa82c90bea2bfa085c343035210a4337836d0faa104c035810a838b081c05880ef0c3623b40b881550e6e255c01785eb0bb208cc0d484290cde28e428541558c02081c5558154833b03bc10380b102fe000c3de89f1054e0c320aac60101de186c4768207016205c436e879f033a18843e840ef805e0bc41b8402f874600bc184861b038a1f5c137845d0cca05a42f3844702aa03ba0e2cbd3040e02c4017861b02e223b436e802112ae0c2418682c90f7a093429881c4805f01c43b18207016205fc00187cd0c060f3412c82a7060e00bc12380ad13e2187c0a281a50d621ae43e082d711aa32ac500847d04ea189427c82e388ee1f4213ac02f048e0bb412c8307040e05140d282d70f9a180c001861f0a62))) (q (q (ReplayFast.packedGroup 6 0x1f0415e879f157a14fc5578b01088200b40b3409580061efc316894305be1f02032c62b05b200e43c0802701320a9c0328357012a26841b8409581320a9c2ec85f5156e1ef415487c080cb02641538bd90fa20f6c31580f700721e0401387cb0696000c3df87330c9a1e5c2ec85d10f7a0aa405787c1057a0a7c092879f157a22c429f8b01083e00b41a14039823602641538493007219342e880a907b60dfc07b80651982108c3eb866d06b1019604c82a70006240c5a98005012a019208dc15d0ec60264153811b03ea054208dc0030f7e03c43e886050cda1f5c0f48c26807318a431587c915b62f0a013c099054e04ac0138c210be618a4315811a804f0264153812b004e091c5d787c10072174c31b863502370d543e4403981320a9c0958003017a009c1238baf0f820f540a1814717ee05ec14e829f0ba2046c481842302c622b41c7821d0071051e04c82a70256009c1238baf0f8205842c6414381320a9c01382470bce051c4c78baf0f8104ae04c82a70f0206ac09581950f7a0abc15487d50f822d1c419861c82571e040d583d501320a9c00187bf02561f0415682a90faa1ef44c5840702861d8c0d4879f17b2092c3e8412b8f0206ac0b7812a835702642fd85f30f7a0abc3ea416f8c5a18cc5e987d682571e040d587bd025600343eb8bd301320a9c0b741ab81320a9c15787d502df265c5a3412b87aa0264153814302de06b436e890701720a3449081ab025506b604c82a702d2163414e81f9091105be1ea800301320a9c42a876302861efc118828d0f3e092c3e88839124211cc05c814d0dba13b40b7417b87aa051c04c82a717ee30641aa87c90c6a1c1c14e81fd0db9051e2ec82410486306436e40e3901a31d405f4099828e2f4c04c87cb038e051c00187bf0c0a038c0bd81ad0f8a187c29981b0835b000c3df80e30c0a295a0bdc0030b8a1efa071c7d10be2051c00187bf01c61ef404c87cb0c0a187c29884770cda05ec23e821f06ae2c343c087c9015e06b20a3c0030f7e038c3de822901321f2c30287d7028e1f3421883cd003a1f540f587c504021e040578a6d08fa187c0f482e2840302643e581470f9a038c3de80030f7e05743b18ae702c507ae04c87cb028e1f34218801d0faa07ac126878083d702643e58431003a1f541e680030f7e038c3de8229015e10bc53687d108fa11da0a3c7d701321f2c0a387d5021e07ac3e2820104de28741a9424d81c61ef404c87cb01e205743e88cbd0ec5084e00182570f7d080600187bf01321f2c4fc8a1d0a6214f458685a683d7051c3ea861300061efc04c87cb0c0a064422081eb0f3e18645ce861f121e14cc586868283d7000c3df80990f961814220861f0a7218620c8c3e708b9051e04c87cb022700740c884490225038e04c87cb01c61f5400e819108621f340a384970fad051e5e980e381c6051c58640e38132038c08586e106e1051e04c87cb00061efc071810b029e057c07b85f50592181451e853f0a662b6c3cf86190c560a3432681470619057e00187bf0c0a08043e2414f8bea0b240a78493094e1f243148cc4829f053c085c7cb00061efc2fa82c90c0a041c3e8815f059217d408387d100061efc3e586050216343c3cf410b859217d408387d1021612741d6410b80061efc3028cb4820f041c035864a81c717d416480990f961d8c40680bf18ea2b043e880710a7e000c3df86051179035e16485f5101a02fc00187bf18ea181454d87c4817f0a3c2fa82c904b6097405f80cc8133038c3de810b0f8a02643ea82c90bf604d41c5848f01ad04d656d864b0c9e18a420d40998cde042c3e2813501c61ef408587c504261f5404c80eb0ec61bb43e284570f9a0d140f5409981320ba407187bd02161f1410987d5054219a43eb88a317fd04d609a80d6842717ec16481e70c9a18a406b41eb80061efc302866907a633843eb86170fa10276001809d0f7d026600187bf021601c43b187c50c0a106408587c503d6026424485710ce507ae07187bd08ea1f5411e834d0cd21f2460087d68217084c089821301c61ef4085817d0fa21f3400187bf087a18140d3861e8217084c15c81eb01c61ef42fd83d502161f5c126801506b211445e9424d83d6084c15c810b03ce0d3424a83470fa9092e302899c8463065442a876300061efc2fd8605120e09745608c75133a1f42109c0e30f7a19b43eb83f5040f17ec10341eb81c61ef42fd81df0cda1f5c0f587d5040f0b241f641eb8cde077a0d4c2c917ca0a3448386dc81470f542e58b6b014506562f68143019905c611e83fa828717ec19680cb080105062ef8a5d07fe0c7c05084fd118222ea071c1410fae065431380e303d61f4400187bf0c3205c40a18bdd093616640d2879f155e269c21a82d918661f320d2c5570b61050e0a087d701c607ac3e881950c32138c0d485f30c4e0f8400187bf045218142b58adb0c8e26dc1eb879f08fe0c7c27e87090d76092c30f817f028505c63138171027106560a087d701c607ac3ea866f032a0e8424f419581c61f5433781630f0205043eb81a50f9a07ac3e880030f7e01bc10381950f3d081e30283df155d07ae2fb832b097a1f5433781df02ee15444e781a505721f2453c857f00de28ea0f4c5330c31050e2ab82fd0ec6113421e81a50f99038e0a087d703d609ec0f487d50f8a) (ReplayFast.packedGroup 6 0x9ec0ba877d0c4e25820bac5ff0efe180413d8c370bfe1dfc30187750cde09ba0b9c975000505c60cf800282df146c001415f95be000a0a7c2d10005051e47f8002827b0b6c0dd8958827704ec0a387648277228c1e282eb0fb60bc43ec822d0c0a0bd417982d90276053c35f86c10e021a4409e865d0b6a16dc2b58531123e155c30f84e30f4210ac27e8c4915c504f6451816911460f1409e87eb123e16e42be81558cde1fba09ec2d911460bac17887db0fb21d54302822d09c614cc33787ef0c4e053c36086910c3e04f421a87e50fce184c1d7865f067a2ce20a7c60504da27ec0d983cb0f41051e06288a3028e1f7c1e28acb0fd6247c2dc814d8b02000a0a3c0c50c02286a0a1c1b3081104f62208168826f180451f4135827204ae2c28002824b17cc2508970823b154c5e0411b8aaa065c17e4113910e1fac58982350449043e33488868217077c32d896d02e1041e0d0800281eb063c00140f1802600240088318815318c413980a881df13c418e40eb8c1a1082071c22b05522f7a06bc197000502362db8c05076230f4039808d1312073a062c42b089a10f43f384490fca113c3ef80c5019b079c2f983d5057211e422840c5889e1f7c22487e5087a1f9c22680c50fe2064431786310e4608f450240c58cd21fba002c381071600144e982cf077102fe1598002817b0acc5c740a982d226fa04fc29313d9027615c8503135e0c7c1d081be81330ed40014095859a000a029ca5b0f6100e618788fa805f09ec3a8402d82062a6a013c18b05050076336877e800b18a44e04003805e007401380050f8a000c3df8605005900be3b18005003a009c05e87cb0f8a111400187bf0c0a03c437e402d81e2106200ec7d50cde02643ea801d19ca1f0401380050f8a03bc3e580bd0ec6000c3df8605040a19a403f809d0fae14ac31a82eb0a4a198200ec027000a1f1407787cb027a026415380030f7e18143de80c9003a10fa013c0050f8a026415380270f9603bc3ea802d0f7a17d406b87630216057c3e8806b064900b600287c5004e1f2c07787d50f02026415487c1005a1d8c017815f0fa217c431682a7064900be00287c501de1f5422280030f7e00e415e8154805b00143e280ef0faa000c3df8605005a17c420c402d800a1f1407787d501320aa43e0862d054e00b40af8324805b00143e280ef0faa111400187bf0c0a00e437e40278f0206ac01387d5005e00b43b1402f800a1f1401387d50356026415380eb091e04d2016c0050f8a04f404c82a700061efc3028ce10c3e1f440e2866d020d009e0d58099054e0abc3de80270f3e0a344a781ff0039009e00287c5027a084a00ec1d1051a33245334005803a1f5433780530f9600740028099004e069c3e8809f06f200bc3de4027803a1f5404a86ed003a1f5404c802d0f7a0abc013402d80a61f2c0ef8489003a1f5401687c105d6026415385fb0712058c0fc81af0bbe24d204ac01d0faa00b43e080530f9600143e68099054e000c3df8605040a1e0415787bd046a21545a2876280a700743ea800502e9007600187bf0c0a00143e680530f9610c430f801d0cda00e43e880658a6214cc1d6403981320a9c032401d81320a9c3eb801d007207a43e880658be2041a01cc0050f9a014c01c401d8fae014c3e580050f9a10c400187bf0c0a00742f887d103d2187a00ec7d700a61f2c087801d0f7a0264153890d0c9a305c032849315b5019604c82a70f020ee4154847308da1f0417588270cc5014e00e87bd01320a9c2f980530cda1f5c313890d182a193460b8781091e0aa43e48a930f81014e2f98406803b00143e68099054e17d400e828f0ec6014c03287d70cda101a032c0050f9a00741478763040e014e00187bf0f96042c1e6814f17361e0200ec0030f7e0264153801d00a61e7c2fa80050c0a096c594825f118a1f44066853f004201943b188cf01e9019600e8099054e2ca4029879f0fa214fc00187bf000a183c3e640538bea0744146832304be08e463a401d800a1f3404c82a700061efc050805303a22f94146801d03fe1d8c3e5810b0cda1f5c182847d11ea0f42029c5f5000a1f3404c82a700061efc3cf80530ec633bc3e881070cda1f5c58686e080a717d400287cd01320a9c06180bf101a1f2c56087d10a7e264201cc9910f9500762fa8099054e038a002c00506120dc400284530f96116c3b1842b003a1f5400187bf0c0a01940f48a3c805b0264156802782c61e02002c0270f96001408987d4800b009c3e580030f7e1814016876300ca32d404a879f004e00e43c0802d00ca13dc04c82a70006148c1a1849d01521ef415487c10c5a03142a386f512060014121888b00a623aa062c62d0bda0f6c1ee8981029902a61a185230bea0a34062825d04be31d41ee85ca812b009c3e5802d0ec601940018d150f7d019604c82a717b21f42016c0390f02026415380030f7e181401680650f8208b415487bd0bea02fc406817f18ea2b040e887d10a7e025427181b913f6245c35f86c10e0219f44d7850103aa187c0388391010a0d3a04ac0270006148c1a183a10ef62c9c0b980210db90196316802d004e02641538bd9057a1f443cf811d0f7a17d43cb828f0c9604dc235402d81ee00e43c080270f960d2c04c82a700061efc3998065012a2f6456d87d10c9617d43de82a9015e)) (q (ReplayFast.packedGroup 6 0xcf4035884110e221bc48886131296278c2f8800509662a84088406b80d6212c05c888f0c260e7c5508a2280ef08a4361827101a2024403583d5138e17dc425888f065601b449c8077073d01ae2fb806b012a0f3a048c86f008f025401bc5f108dd0066336802b0882099c00c886b01661f9439580d9183e1c3200cc66d005619bc21a844b0856000429c86050032034407280e1008e00dc18883410da6024436086910e562224443861301b5024633781b90a721814138826b11ce033c116822f05b21c4438680910d5a1c040c281d50036258a023c1b90a3e1c4436186ad04e209ac0678047044e08b416c8ca30c26198c262866101f20a9410e88f881f320744c587da8123044c40c401987aa19b4015866f086a112c2158001037214e430280910a3e1c4436186ad008e184c49c84c5084a006444380db928605943574019807a03dc29c860501b600643f7813b12862c2433081251995006613382291062006206dc03d0bf6030c200835b051e2472023c0f711121d6c44780190fe20a3c1648976803306e45f381830032011a048c3d501ee06e419e8341084a1b5c2f086130d2e2224447872b13161c443f886bb0d8608a4580809101b503562fb828f018629444858400817321e4425899b10dd029616280028107189c47c8159100a2e7419c85d1186101de0bc8a22800314e430280a500ee309c00040778a72183a000c001014a14e40e8860500ee016c51e861f037e125c4334077814a0004015844f00ee020c2fb884b10f2154419581771336273c11e88508107079c23b407788921d0c437857d0087154422f4001814a06e429c86050002010c03b86a9147a00ac215844f087a020c39587110d8602e405988250fca06ec06780f917cd02e629c860500ee00040528043147a00ac215844f087a020c37f86b10d5202e447e887901a704bc09a40b98e561c4436185390372138c21e844f0c0a02e441b81bb01a608141a6823d0f36214422b888f076620744bd80d5018a08d415881fb091103560538be681a7113c42582b9085600541ac848901a62dbc1fe85fb01422c0406240d3863e25b427e859b116d02e6271853903ce17cc233819d063e028427e8b010ad6031400182d10c9d020e443886b108e033443a4077814a000402188c90e56221c0dc8539118e239c44d826905b2003c0e8826703620ecc40c82b7022605d41238294808714e4612400d8d421124166830310ce06444384001814a05f40008605001a14e402d8c270359003615380a50a72138c395802b0e1a10ac21e844d08920314380805b000618fc05984fd135e0c7c0bf8a550196032405c835d055a125c507881503e60e22000c5390c0a19a433781b10056003c21e80c50e221c3436186a70d5a016c0d68001092e20a2000c003058a016c33781b90c0a0004138822d067e12240f783888003000c16285390372010c02d8449016617ec21e866f0cd203e407d81d703aa05fc0c08001044e08b442c8263067e032c05c82eb0c6600340ad837d0f8604a2000c0330c0a06e406986710d92000406a89fb042a0b8403b862302c6020c2e7835d0262120418941bb8086034c01b83410da608bc3388271030203ec0ea41b18a72181427181b082fb02940e88267048e0a540be80450a721814334866f036322240d6c61f087a125c43a417d84520a9c15582af0c7e05d437f899900b60d740ed881882eb231c00589fa814b05f43b28175035a1de40528044835b06b40d8817d02ea02943be87650a72074430286690efe06ec35888bb0c3e2bdc0dfc0030856125c2c0806f01ce23f20ddc1750efa19a43bf81ad02fa1d9411481b90a72181446388c904e2147c3ae849708161dd20d8c1630ebd06be1658002814b1df43b2826703a20a5416382af0ed2000c052875e835b17040bac605005e14e430f866d1836250c2f98175000505f629c860502fa187a0d5c861000505f60d3877d0cde06ac3bc81a70efa05f424b86690efd05f63c388fd02fa1dca0d5c1a70efa14e4271872b00561c343808669000619bc3bf81ab0ee6125c3c341ab885617ec0d581ad09122e7440282e70cb106b62b585870aea13f4381831f069a27420d5c42b0c2623f415c8ab5035616d42b5858709fa1c0c18f834d14b906ae2d08488834f17d40d382c90256192a0d4c66d005d069e001862d159e18a40c5c58f059a31845704175859a1054674401d8316069c3bc801d0ec214fc0178c1b02ea187a0d3c5f10afa01ac545864a8317000c2f982cd0b0a2b84325862912a500760178a1f003905ee04a864e805f065c017817b0ae616d42cd8488805f0ae43b681e70ee600bc3bf84450bfe069c2f8818a834f05ec10f8acf03431054001419f8aa62d92017c12b0c4e067c32a81390b4e1804017419f8c4e14c40d3819f0ae6115c09c89710ee617d43c381a8833f069c0cf85d1025625c20cfc627034e14c40d083530cbe18042d58139033e1dca0d0c1a70a6209cc38182650b0604940d089710bea06a63ae8764834f079c0bd857308ae1dd43018655005d06860d08772805f1dcc3bf802f0eda0ae422f85310c3e06863c3833708ae05ea017ca1d088a00bc5648760833f187c50e842b05861db20bdc35702f5065e5708002832b161c001418f807615fc1c9418b94ae1de20bdc21f0e0505d62ff86010efe) (ReplayFast.packedGroup 6 0x31f2051c0af012614c429f853d0f520ae40518b930f5902ce29985390f6902be0dd812b015e1654049853108c616e41f282650cb614f45e740af812614c429b85331966118c2dc884704ca02bc5e740938126025405940bb822e1eba059c5730c9e122417d8672815f15cc1c084eb0be2067a051c2b9074206da049c0a300e2024a051c21f032d026e2d885450911024e0498017005e17fc51e81bb0f4d024e09580a30c4e04e4049826505d20ae4451865301360d5c24c8a1d179d026e17488a30c4e25c404d85d1052e23da051ca830911026e31386630cca17442d689708127166404983e70cc9024e2b98599012616d2007c00f0f5d024e14b85730c4e0a84174897100fa17542e88cf4804317642f580211309013e0818b06809319a400b402387aa114c5084019835e0d7200bc0930032005c44440198092092200bc02310e200643dd8017155e1104038402380460126099801980e219bc4478019111211dc2a9857d070616c41ca80490526237438e83b08093088447c4019813621c422084f70cde223c00b80190fe2040c027835d015e0af440f80e3055221ec5bc86b90c3e23542998a25009224a204dc66f0047223c04a89430be62ae200bc0170f76202403d8092802f202400b83e300321fc40818943012a00c402383030efe22246878870802f19bc00b888f00621dfa00cc0230bea0064049c0170efd0066052828f0031008e01183e30f7502060b1835c803717d40b7801a80db13940c1854a80b708dc6334053865617dc23080c312d60352024c31f0a7500de1ab819680630a2404a828a803700c400d812b029e17d432586290c56057c0c581a701761232018c0310256053c2fa864b006e006c05986290c56250c0c5865b0bfe343a018c12b029e17d432586290c56179c0c58030803704ac0a785f50c9618a431589430bce00dc0af84a10cb6262c0d4801b00631eb414681728037079c2ff899c802f006c3f880230f760e9444785f5029e0e9c00b88708037040c00d82a70242223c02789430f3a0aa4023812b032e207c444864b0be602f44388449074e1eec024803106ae107431081a28063006c1538121111e013c3ce812b032e0aa440f89430c9602f42f98871074e1eec0248031077101261c083970a1e31ac2dc403180360484447804f0f3a0aa440f8943054e04ac32585f310e20e9c3dd8645101211242eb85d9032e029c07b8ab708da0b642c68cc30a5a1a0c43d80d100d9006e02d89ff009e1e7405380cd0f76016c029810310761d6c05186b10d72026c463869f0d4a235443880ff080a329457489290c3e12142168093027e0d4400d81310102012401886870d0a1a8c3388695023204f406e40a3814e296c45d881f0c8a202204dc94302061ae434f861f013622244f0857d04fa27342ca807f1099026e027879d0136029c08180f719c214cc42689b51012028c21b887a819b016c081866f111e0ea44ce888880b7033443881490f760e9c02d888e829303344388053020605244448cbd02ee21320a4c149019a068443841498aa6033443880ad00a6213415c84630b6e15ac2be8571111e052401f816304421e7424382510b8e05fc6118a60834328740e1417d84ca3332066c1a1111205342fb80cd109a014c023888f02c61e74053817d11a6094c40f817f091202fc02880e082fb040c35c869f142a01fc0be87ba8343033466c884c819b014c08180cd111205de032861e81fb040c31040cd83be0ae42fb8551065629e40bb80fd139e1074037857f0b51014e07b844d087a11244b4887b10e2014c2a880fc80a710ac22680f712d210f443d844910e2033444781a101ee25a4226844910e210f443d81e51112138c29982b90856056c0b1879d00a61ac435b88c9117e0e943dd855708c6145c2db856b00fa164c11089af09fa04dc0bf831f067a07740f04053911222ec12980531012060c0e382870f75068622680a702c61e7207ec5f701f903660ca87ac801f003c3fe822901b226da0b8c55317e9032e06581710f49003631481a080070034001418b8316000a08ec11d0005046e08d80028097012c0014187830e000a0e3c3ef000507164dc8002837f086c00140c18182000a0ddc54d000506c627a8002835b2b5400141a38e62000a080c1010005067638b8002817b02f4001419398da000a0c8cbf9000506361e38002830b327c0014181839a000a0bec74d000505d661f800282d70ccc0014159966a000a09dc37d000504d65998002825f22e4001412994fa000a092c93d0005044e4958002822324bc00140fb83e2000a07cc1ed0005039e2bc800280bf017c00140e5841a000a030c06100050386105800281b7084400140b98aea000a048c18d0005020e0d1800280ef164c000406d87862242035c1930005017602e800280a307bc00140458412000a015c0c50ec900660b58002802f005c00140058bee17a45b4806c800300140388000800b00040e8802b0856110422584350cde19b4002806f10ce210c43c887b128600643f38051054e011443a857d01cd01462f983e080330b2404140058cde00ac22584410856000400c84f7000a003c1ea89c700d61fbc3ef8b1100a101ae06184751422212a007c0b30fc9001600c866d005619bc21a844b088210ac00081b90a720744302824700ee1c44007851f09c2)))) (q (q (q (ReplayFast.packedGroup 6 0x53e09c814f03c9042e2248cbe805f00bc3be40d5806e1ee2006c0d5001903ce1d081c900c3301409d400d80c20032066c163050e01ec098815b091207044aa8277019a08fc04780dd01e50036006810b0336019a085c00d0402211c01e8a1d07a60824435400d82161fac3da81f900e21de408b886b03d2077c15c819b001907a608587eb0206082c423400d801a221c2da81e9017206540fd80148417000c564420983ba21d2100c50703fd035600680d483f7038c32d41a382c60a1c186409f812a027a0bdc16d034502ce05680b2801b2c3400640b3824e2922006c17b016617cc00640b3806e21ac22081fb02161fac08180090c3e14c4059856700f60a4c14283ca83f700dc435877902161fac0bd81170cda14c40f8c14f0b6105ee0f8865b03f621ac250817a83f707c432d81fb08820024100810b0eba1faa100c5310e32159a0fdc09508d107c6100810b0fd607ec315810317ba21ac04a864f0c9611b42e881a7088203c430f8531016207c2100c66d03f70d5c0bd410b8216006c443410b8cd2042c3bc8165851e059407880a50619042e33781fb051a042c3da866903f1042e337810a80ef16e42da80770741042e0fd82811006181430f81fb051a1ed414088030856000c224843d057221ac43a85fb04020f540f480b9002a0d64085420785ce16d2102c593000205220fdc0a503f5080615c8167148600020ffc1490b6e3014174813a83f719bc0fd41fd82c201f20fdc30d091219a40c741f19286159c0f8418b831609da0fcc1d10a6231f405982b9029216da0fbc1a101c607dc3ef82b90b6a02e40ca872283ef068406e87e7087233e430f41f582c604c40d1413b827e05240788011027507ce2fc85eb0cf607ca09ac551065604d20f9c2390d3907c60a4801683df03740d3413b8292068a051c471051219b40a481630346179c0b280a2819f058c05280ce81ff01ec143877d14b603fc5e2881c823f08ec0e0821705ed03962fd894f191d017e072805d00be163409d87490486047c44541ed83be17944bd823d139107ae3dc880702a6195c4d34145828a07a40ac414580e205120f4c66903b505161a681db0ad611f401b81450cd205340f44145869a076c01b806903b600dc0a286690ef9051615c81db03d616dc224814483d7076c22485ff0912151430f8533029a0182007c00f10d5076e244818f03b507a6425888710de14f422283210c3e16f42df86ea83cb0374099801683bb0374099803883b70a8c077c0ef0911073633487b883971d0c222876c8337057c24441538f72000440340f18336063c03e40678aae019a077c15f0341030e05280c2811f04c40b181a6802304fc2f1813d027203c41804009839a052409f8943002e00242368196801307340a4813f1286068c0cd818f00fa054c0b1808f001203c4008801301de0c041a485070395023e0e6813f128605240d1819b031e01f42b9808f0b69054e2c183bf0b69052e0a9814a83af17cc5af41cd8cda00da044c089076107261d08cea838702e42da41bb82be068a096c12d077106de09683bc80c704b4031415782ae0d7202ec05d06b9017e02f835c818f031c1ae416182c20d720aec15d06b906be15a835c816f02dc1ae40b5816a0d7208fc11f06b906a632a838e807f195401f40178cbe005a0d3c663002d068e33080168343199400b419f852e005a0cdc2f5002d063e179801683170bfc00b4177898a005a0b9c4cb002d05be297801682db0bac00b416385e2005a0afc5a1002d053e2cc8016829309ec00b414185f2005a09fc525002d04f63188016827318bc00b41338c26005a098c615002d04ae3198016824f10cc67f40a388e2028a090c075031d01fe300807e819301ac064405b8bf2016a08ec381031504660cd816c820b154c082411186362382054c4eb015100d61ab8034821f15444bc4101812a040207dc14d0239039e30d88ec81cb02542dd4003889e000a071c273002d033e140830c806b18ac3cb4033806600d4067873881bf0e3407240dd84de005a06ac66f110d027e04f8016819b179c52640618cda0182064c0a50089030e14081f681630f142dc40af86c216ca054c0e7038901a6334886e80c300dc087405180c20d72024c037109500ae08888b30089000e015884b00060122015c44d006d000e22684970005007e00a820f19ee1e9a001c44d0caa10f400f800310f1007e05480f711fa1134215801f04e60b0a00fc42b087a113402180f711fa014401580a909120bcc00f8815055601a427d820f032a2a0a034c62f015e2cec2d284270ffe17742e885df107221d429984e301f602c40a040518152010c2fd80f711fa007c226842b091201e4061832b064e0144318827307ae251c23d80690192049a028c0c301ee23f4021805112d9030e215844d0912010c2fd8a5d07f617945ce4051889a03dc02888fc815310f422680f711fa010c1a6823d09f6014615c848901722a0a00fc44d087a10ac07b82eb0c66117402188fd003e02fc028401f8c660bac22e85d90bc217b412082430cc602a4390832d1692100411e82a1003e13ec1b4806f084d01464178051091102be30a82ff1675010e22483ea806f00dc02140a384ee09e40e480de812723f430f4043812602bc05185330b3e02cc65980428147011c05780930a62028c65987b508be) (ReplayFast.packedGroup 6 0x10600480a5165100fe0ce8008806b002401d814d013500561cc8088801b0a1c00c82e50085002603080088017014402f400980120034005803700d100360048669001a005429f8071001217fc51e802e802b015401b8015001a00242ff8071005e338401a80a5008100d642587a9006a2bd401f40418f720a3418684890446019a01fc06b014a06fc0d8401580aa0054038802f001a01941bb8008802b01c4017800d033632f4024400b80e200243348041001600fc05280c3010e201c03680150572051403b408783ce075c0a8406d805e00242ff800300162b240244041801219a4040808701a60ae40ef802f001a002c0c1853f014e022c047806d09ca1ac435b822b0552232445f875d087a21e40b3861b013a258c2b5831f0b6a164c09b833d12120da4068804114c5023e05f8489017a07b4092408b810e034c006800b03a2091c14a81c709ca0aa4004800d03d6059a043c02f001a002c29f807980061d7202fc97b00bd011605b80c70e9100fe3f7809503ce075c584864e802b02940ef80cb010204442448169012203e402280e1032a018a005c0090cd200dc3dc8071006e00242ff800d0efa0b4c01b8087100e01e43f78009057202040ef855708c6019c053814502b2065405c8167002a00fc0b483590442087443c806f02ea10f4005836f00c60c2c0ec8044810f00dc00485ff001a0a1c670884b0572077c2ab8463030e05140ac892304fe005203cc0a501320a3407240618cda002202ac6690011013e026836c8087047c0774031826604f40bb81a680570a34548401f91f2021403c81f5019a0682009c15f0b610026009866f00260034004801b003e00ac01880cf100d00c6133824b100d00ae004801b02ca1df200fc00900361ee403580a5036205b407881bf010e022c06485610055003e0b18a0c8013004c0068009001e1fbc081801f006226743be87ef0a7e010c4038289018201b435b875d117e10d422580a3133221e442580850ad60d7c53b40438fde14fc02180ab01b9010e29f89f904ce07440a985930372138c114877d0a7e212c2308cbf086a21e409983d501b203ac358806c806300c40068009001e1fbc0818013184e338429980dc80630024007800d00261df4018817f0f721df403d88070086013c4ef884a809f127417e40438f721df4149817f00f6201c2998a4713f2212a018c009001e1fbc00f800d00261ee403d88070526030440e854b0d6e22fc0718533135e27e42b5884b00aa0f2c0d285570431007e0068009001e1fbc081801302ba1df44ce8009001e0574009800d003e1ee42838060803f1fbc3be81030a66309a005c4c919860a9c005400f8be602540eb894319890026009800d0012003c437401d8d761a0407f400f8fde010c0e480dc8013004c006800f1836002429f8115001a03f400780090a7e07440098943003e04c40b1801d011e042c3f189910fbe1f9c0bb81730162065c049812d00fa022c08e83bb0736105c0c04009812a003400f801d03461e840048095034614cc05d401f80260034004804f01ed003e07e8013001a00c402781090a7e003c45e87e4801f042404f80310012004c006853f03321ff40008593001a003c08082a901b2007a084c09f0062004c00687af0012110429981e481fb004c006810902ba1fbc3be886f088203f466c80dc81fb03f43f740f3829203ca058c1590161031600c80c4822b1d743f241098012004c0ae8c1b1596003207bc5331836187a058c149074202c42d783bb027503be0ab81fc81c7042406ec14901e6212a06cc12b02f501860a4816100c103362f3813d0c120d8a062c30d02c203c2049c943031e06ea042c15f11f1010e2998198802700dc0094033826607ba009c013019a0454006848900e2057c0d082e70b6a068406e80e30066070c0ca84fb0e06183c576401f89ca1f6a009c1d300261ee4006853f010a033c3f781030086023c2e9813d0272214451e886f047a187c215801f0005010e0098085019e1fbc08181d30f72003429f8042810b074c00987b9001a14fc04281150342164c0a9816f091102164038605008703745a28878806714c429981fe8027004c019811501dd00ce071848905ce057c2da81c301b1004e0e980330026023c0b181a1019e003429f8043018a0752021c139027a174c29f81170eba10ac00181db003d00ce0e98013019e003429f84890086057c0194043801a074c00982e70912020406780dd19f214fc07b8183055e029c12986b7117e024c0af816716ce16d2019c16303ed004e006811501de038c24482e70026057c2da81c3032a2bb2009c2e7062a0a8c06e8aad0a7e00cc042861f014a038c06e80030086032c10282070222070c0ca801280670204556853f01ee091c0c1881b052a1d7435886b7038e000c19f88c70cfa059c0da803283ab294c0a441d383f2074c006853f00e21d9c0b1848903d2076c0af81f50342174c2f2813d02720c5417383fb0e060e742da4033837200ca0e9c0710ec20814244818f0342081c07180b9032a1c0a042c20503ed00ce133803312b2074c0ea82dd010907e6038876083d301c4244877302be26440d080dd0ee904560b480f0810b021408a41e5809e187a0c5c1310382062a0e4c1030fed050606e8133025607940d38593029205040a9419b806e1fba0adc03710f1)) (q (ReplayFast.packedGroup 5 0x1134016c4a90f71008e0358096802f114c0118051050e005c04c82be802f010c07380ed05de058c0bc81a8800f001c006c08f002d001e0ae800d000d004e009807c803304f402d400d963600b40758067011e02dc03b8035062d001e0088007001a00fc300804c801b012406b828703c20704077400b809203fc005803102b207c4428400b80920b64078814312b1001e008800b007e110400382950cde1ee414d80c4800f004400c804901ae0114337877d0fde001c48a885101c201dc2b2838d015e024a003c80701ae012400c8007024e21e4336806101e200c2003c0ad088200640068011000e035c05e806701ca0c7c04a80e101b6027449f83f1071a03e402e887908fa024c03e8365007500361c5801101ae012405e806701c20e341018093043a02ba005c011007e1804005800d009b19bc02a877c8017004401f8601035e19bc3be800b009a015619d87b8809b004402480d7008a04a40c8897b039e078c204804d02461d2201fc03f1329011606b8049032a015201fc66f007e01b406980c6807f0144022803f0f1e01a405c80c8807f010c20185df0086100c3ee85e90bca0f5c18d80e30152065457d40358116020c03b4011802200d2016c239016a03d200bc2b900ce16e2008c03f008e004433681550cde1ee4079884b002e00b4437405580aa01da008c66d0022141c09f80750cde03741a5814909150046283813f0cde052460285b1002204240ac409b80be029404d880d0dca31d4344403b898e052c2114017806a041c0338043019a19bc09f8075029200ec06c80110b62005c180815902ee0d12084c177002d041e3368034820b08cc14080d080132dd4004410383e60022080c135001103fe0878008815302a400440218042002207ec171001103ee0be80088047008c004405380a6002202dc05b0011020e041800881af035c00440f782360022002c005001103d60d5800881d7041c0044047808e0022072c0fb0011038e0e2800881b3048400440d381ea0022068c12f0011009e0138008819f046400440cd9476002204bc0970011032e082800881930e7c00440c793fa002203ac075001100ee01d80088187315c00440c18326002205fcb17001102f60c680088177061400440b793520022058c99b001102ae51c8008814705ac004409f96fa002204ecc110011026e408800881332eb400440958cfe0022049c113001102462888008811f1544004408b865e0022044c50d0011021e289800880ef1454004406d89da0022034c4eb0011019e0a6800880cb154c0044061828e002202fc5f900110156194800880a30cac00440498aaa0022021c5f70011) (ReplayFast.packedGroup 4 0x734008806700ca0304040807b0526035c02580fb05d2078403180de801f000c0e58772801b00440038005007a003400188fd0eda1d84222806501ca035c3b980fb008600e407e83590e0500360038669002200dc30080051436212a003c0470cda001c00581630512007a005c0110cda001c002800b0b3e19bc42589f9100d002e008800505260194042808c800f004400288e30c02286c002866f10950016023800d0022001c3378601000a014c14780cf10de28bc04d400580221fbc002886f088203dc0164005800a019c06440078016003c337800700221ee443c85391322040443740078022001c337877d001621e4007805f00de0124035828d02062e441308017014221bc1e0848514921bbc3408299100e19b40c5813101d206f43a4808b009d005e035805f004e008c2ee85e30bd60914130400f801619bc3be88790fde225401a87ef000e02ec4378485016610b440386ef003a19b4098400b802219bc3be8601089a002c654805f009201ac1468b910cda03c401880cb01fe2142005c0110efa1804005801710de015430d82870cda058c00780e701321d2200bc00b000e02c422980170cda058c018808f036e318c05180571361002e003877d0fde029c4038035017621bc336800701ae02f4005831f0d7e22d449440358022))) (q (q (ReplayFast.packedGroup 3 0x17c002803d03ba053c01480bf010e080c2f1818f0065007e003805f000a01ac146806501861224039810d00b20084130400386ea000a00ec01b100d000e3348002802f0014023884a800700443038007000a006c425877d0a6e000c30f400d800e18e40158011000e017c07580a500ce06b4068804101c2036c11c838d004a027c3724007800e01c40088005000e003400786011556005a007c011007a23f40ee800e802f0044003800d0027001400987a900fe1d82009c06700ca030407280d705d203c4009819f034e178c2e98088801b001c038800d0cd2001c0088539008e1fbc0028079005d0036003800d008e) (ReplayFast.packedGroup 2 0x164c003800501d6029405580db002a16d2004c011001a000c003805f000a005c29b801b0efa1ee4015806b00ca027c0d9808d0822057c43c8009039e04cc0448091031205640ca83f30031003600886010006001400685390cde003c30f4013814a0082006c01100060034009402180ce038406d8011000e)) (q (ReplayFast.packedGroup 1 0x11c005400180e2001c006801d000a000c0068001005e00440e88007002e2f3400d815b028203ac0094005801a000400f80d48003003400480110002) (ReplayFast.packedGroup 0 0x381050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446918 : (runProg 6 (evenMask 217) (s2446918,get4 s2446918 0) p2446918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h80 h88 h96 h120 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),Z2167,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z335 7),Z4151,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 Z1421 96),Z2339,Z3339⟩,⟨(R Z570 u28 28),Z1598,(R Z2565 u58 58),Z3776⟩,⟨Z868,(R u101 Z1892 101),(R u120 Z2792 120),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1174 71),Z2218,Z3105⟩,⟨Z440,Z1497,Z2372,Z3439⟩,⟨Z635,Z1726,Z2632,Z3866⟩,⟨Z908,(R u101 Z1939 101),(R u120 Z2841 120),Z3981⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u121 Z1279 121),(R u60 Z2235 60),(R Z3183 u58 58)⟩,⟨Z481,Z1535,Z2415,Z3577⟩,⟨(R u7 Z722 7),Z1787,Z2663,Z3916⟩,⟨Z948,(R u120 Z2054 120),(R u57 Z2922 57),(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z293,Z4129,Z293,Z293⟩,Z1338,Z2264,(R Z3259 u128 128)⟩,⟨Z523,(R Z1577 u32 32),Z2488,Z3663⟩,⟨(R u96 (R u80 Z798 80) 96),Z1857,(R u101 Z2736 101),Z3940⟩,⟨(R Z1018 u88 88),Z2112,(R u121 Z2938 121),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1123 u88 88),Z2174,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z364 71),Z4157,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1426 96),Z2356,Z3353⟩,⟨(R u80 Z577 80),(R u96 (R u80 Z1638 80) 96),Z2586,Z3783⟩,⟨Z892,(R u101 Z1899 101),Z2796,Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1239 57),Z2222,(R u121 Z3136 121)⟩,⟨Z453,Z1506,Z2376,Z3508⟩,⟨(R Z647 u69 69),Z1750,Z2643,Z3876⟩,⟨Z912,(R u37 (R u7 Z1971 7) 37),Z2858,Z3987⟩⟩,⟨⟨⟨Z164,Z4109,Z164,Z164⟩,(R Z1309 u28 28),(R u60 Z2239 60),(R Z3205 u128 128)⟩,⟨Z485,(R u96 Z1539 96),Z2424,Z3608⟩,⟨(R u80 (R u71 Z740 71) 80),Z1817,Z2677,Z3922⟩,⟨Z961,Z2059,(R u57 Z2926 57),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4133,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1353,(R Z2275 u124 124),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z531,(R u96 Z1582 96),(R u121 Z2516 121),Z3710⟩,⟨(R u96 (R u80 Z804 80) 96),Z1866,Z2748,Z3944⟩,⟨(R Z1022 u88 88),Z2132,(R u121 Z2942 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1128 u88 88),Z2194,(R u121 Z3036 121)⟩,⟨(R u1 Z389 1),Z1434,Z2362,Z3388⟩,⟨(R u80 Z590 80),(R u37 (R u1 Z1672 1) 37),Z2591,Z3792⟩,⟨Z899,(R u37 Z1911 37),Z2804,Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1251 57),(R u60 Z2226 60),(R u121 Z3143 121)⟩,⟨Z469,(R u96 Z1527 96),Z2380,Z3563⟩,⟨(R Z678 u16 16),Z1755,Z2647,Z3900⟩,⟨Z916,(R u101 (R u71 Z1997 71) 101),(R (R u120 (R Z2907 u88 88) 120) u128 128),Z3991⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R Z1313 u58 58),Z2250,Z3209⟩,⟨Z493,Z1544,Z2435,Z3633⟩,⟨(R u71 Z748 71),Z1834,(R u120 Z2685 120),Z3926⟩,⟨Z970,(R u57 Z2074 57),(R u121 Z2930 121),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4139,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1365 u28 28),(R u101 Z2310 101),Z3319⟩,⟨Z540,(R u96 Z1586 96),(R u121 Z2529 121),Z3716⟩,⟨(R u65 Z845 65),Z1870,(R u120 Z2780 120),Z3950⟩,⟨Z1053,(R Z2143 u58 58),(R u121 Z2977 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4059,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1167 71),Z2206,(R u121 Z3040 121)⟩,⟨(R u65 Z421 65),Z1475,Z2368,Z3432⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1698 65) 101),Z2615,Z3833⟩,⟨Z904,(R u101 Z1935 101),(R u120 Z2834 120),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4100,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1271 121),(R u60 Z2231 60),Z3158⟩,⟨Z476,Z1531,Z2409,Z3569⟩,⟨(R u80 Z689 80),Z1761,(R u60 Z2656 60),Z3905⟩,⟨Z926,Z2048,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z3997⟩⟩,⟨⟨⟨Z189,Z4119,Z189,Z189⟩,Z1331,Z2256,Z3251⟩,⟨Z512,Z1553,(R u80 Z2468 80),Z3652⟩,⟨(R u96 (R u80 Z790 80) 96),Z1845,Z2700,Z3936⟩,⟨Z1010,(R u121 Z2100 121),(R u121 Z2934 121),Z4017⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4145,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1390,(R u101 Z2317 101),Z3328⟩,⟨Z550,Z1592,Z2544,Z3756⟩,⟨(R u65 Z853 65),(R u37 (R Z1888 u5 5) 37),Z2786,Z3954⟩,⟨Z1060,Z2161,(R u121 Z2981 121),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1075 u69 69),Z2168,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z337 7),Z4152,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1422,Z2341,Z3341⟩,⟨(R (R Z571 u16 16) u28 28),Z1605,(R Z2567 u58 58),Z3778⟩,⟨Z879,(R u101 Z1895 101),(R u120 Z2793 120),Z3962⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1175 71),Z2219,(R u57 Z3112 57)⟩,⟨Z443,Z1498,Z2373,Z3443⟩,⟨Z637,Z1732,Z2637,Z3868⟩,⟨Z909,(R u101 Z1940 101),Z2843,Z3982⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,(R u121 Z1280 121),Z2236,Z3194⟩,⟨Z482,Z1536,Z2418,Z3579⟩,⟨(R u80 (R u71 Z733 71) 80),Z1799,(R u60 Z2667 60),Z3919⟩,⟨Z950,Z2055,(R u57 Z2923 57),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4130,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1339,Z2267,(R Z3260 u128 128)⟩,⟨Z525,(R Z1578 u32 32),(R u57 Z2490 57),Z3665⟩,⟨(R u96 (R u80 Z800 80) 96),Z1858,(R u101 Z2738 101),(R Z3941 u22 22)⟩,⟨(R Z1019 u88 88),Z2117,(R u121 Z2939 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1124 u88 88),Z2179,(R u57 Z3013 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4160,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1428,Z2358,Z3382⟩,⟨Z582,(R u96 (R u80 Z1644 80) 96),Z2588,Z3784⟩,⟨Z894,(R u101 Z1901 101),Z2797,Z3968⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4088,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1242 57),Z2223,(R u121 Z3137 121)⟩,⟨Z455,Z1507,Z2377,Z3512⟩,⟨(R Z651 u69 69),Z1752,Z2644,Z3881⟩,⟨Z913,(R u37 (R u7 Z1973 7) 37),(R u120 Z2886 120),Z3988⟩⟩,⟨⟨⟨Z181,Z4112,Z181,Z181⟩,(R (R Z1310 u28 28) u58 58),(R u60 Z2240 60),(R Z3206 u128 128)⟩,⟨Z486,(R u96 Z1540 96),Z2427,Z3613⟩,⟨(R u71 Z742 71),Z1818,(R u120 Z2679 120),Z3923⟩,⟨Z964,Z2064,(R u57 Z2927 57),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4134,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1362 u28 28),(R u37 Z2294 37),(R u64 Z3267 64)⟩,⟨Z532,(R u96 Z1583 96),(R u121 Z2519 121),Z3712⟩,⟨(R u80 Z806 80),Z1867,Z2753,Z3947⟩,⟨Z1023,(R Z2138 u58 58),(R u121 Z2943 121),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4056,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,Z2200,(R u121 Z3037 121)⟩,⟨(R u1 Z398 1),(R u96 Z1437 96),Z2365,Z3390⟩,⟨Z596,(R u37 (R u1 Z1677 1) 37),Z2592,Z3824⟩,⟨Z901,(R u101 Z1932 101),Z2806,Z3972⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4092,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1265 121),Z2227,(R u121 Z3144 121)⟩,⟨Z470,(R u96 Z1528 96),Z2381,Z3564⟩,⟨(R u80 Z680 80),Z1757,(R u60 Z2649 60),(R Z3901 u22 22)⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),(R u120 (R Z2908 u88 88) 120),Z3992⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,(R (R Z1314 u28 28) u58 58),Z2251,(R Z3210 u128 128)⟩,⟨Z496,Z1545,(R Z2457 u16 16),Z3644⟩,⟨(R u71 Z749 71),Z1839,(R u120 Z2686 120),Z3927⟩,⟨(R Z992 u28 28),Z2086,(R u121 Z2931 121),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1366 u28 28),(R u101 Z2311 101),Z3321⟩,⟨Z541,(R u96 Z1588 96),(R u121 Z2532 121),Z3718⟩,⟨(R u65 Z847 65),(R u37 Z1873 37),(R u120 Z2781 120),Z3951⟩,⟨Z1054,Z2152,(R u121 Z2978 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1169 71),Z2207,(R u121 Z3041 121)⟩,⟨(R u65 Z424 65),Z1494,Z2369,Z3433⟩,⟨Z628,(R u101 (R u65 Z1703 65) 101),Z2616,Z3835⟩,⟨Z905,(R u101 Z1936 101),(R u120 Z2836 120),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4101,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1274 121),Z2232,(R u64 Z3160 64)⟩,⟨Z478,Z1532,Z2411,Z3570⟩,⟨(R u80 Z690 80),Z1763,Z2657,Z3906⟩,⟨Z928,(R u120 Z2049 120),(R u57 Z2919 57),Z3998⟩⟩,⟨⟨⟨Z247,Z4120,Z247,Z247⟩,Z1335,Z2258,Z3253⟩,⟨Z515,Z1564,(R u80 Z2470 80),Z3653⟩,⟨(R u96 (R u80 Z794 80) 96),Z1848,(R u37 Z2703 37),Z3937⟩,⟨Z1011,(R u121 Z2102 121),(R u121 Z2935 121),Z4018⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4146,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1391,Z2325,Z3333⟩,⟨Z555,Z1594,Z2553,Z3762⟩,⟨(R u65 Z854 65),(R u101 Z1889 101),Z2788,Z3955⟩,⟨Z1064,Z2164,(R u121 Z2982 121),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1109,Z2169,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1423,Z2342,Z3351⟩,⟨(R (R Z572 u16 16) u28 28),(R u96 Z1633 96),Z2580,Z3780⟩,⟨Z880,(R u101 Z1896 101),(R u120 Z2794 120),Z3963⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4085,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1206 u22 22) u32 32) u56 56),Z2220,(R u57 Z3118 57)⟩,⟨Z444,Z1499,Z2374,Z3456⟩,⟨Z644,Z1734,Z2641,Z3874⟩,⟨Z910,Z1957,Z2847,Z3983⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,Z1282,(R u60 Z2237 60),Z3201⟩,⟨Z483,(R u96 Z1537 96),Z2420,Z3589⟩,⟨(R u80 (R u71 Z736 71) 80),Z1813,(R u120 Z2674 120),Z3920⟩,⟨Z952,(R u120 Z2056 120),(R u57 Z2924 57),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1340,(R Z2272 u124 124),(R Z3261 u128 128)⟩,⟨Z526,(R u96 Z1580 96),(R u57 Z2493 57),Z3706⟩,⟨(R u96 (R u80 Z801 80) 96),Z1859,(R u101 Z2742 101),Z3942⟩,⟨Z1020,Z2119,(R u121 Z2940 121),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4053,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1125 u88 88),Z2191,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1431 96),Z2359,Z3384⟩,⟨(R u80 Z583 80),(R (R u96 (R Z1654 u88 88) 96) u128 128),Z2589,Z3786⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),Z2798,Z3969⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4089,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1248 57),Z2224,(R u121 Z3138 121)⟩,⟨Z456,Z1510,Z2378,Z3515⟩,⟨Z652,Z1753,Z2645,Z3896⟩,⟨Z914,(R u37 (R u7 Z1974 7) 37),(R u120 Z2888 120),Z3989⟩⟩,⟨⟨⟨Z183,Z4113,Z183,Z183⟩,(R (R Z1311 u28 28) u58 58),(R u60 Z2242 60),(R Z3207 u128 128)⟩,⟨Z487,(R u96 Z1541 96),Z2430,Z3620⟩,⟨(R u71 Z745 71),Z1822,(R u120 Z2680 120),Z3924⟩,⟨Z966,(R u57 Z2067 57),(R u57 Z2928 57),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4135,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1363 u28 28),(R u101 Z2304 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z535,(R u96 Z1584 96),(R u121 Z2523 121),Z3713⟩,⟨(R u65 Z840 65),Z1868,Z2758,Z3948⟩,⟨Z1050,(R Z2140 u58 58),(R u121 Z2944 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4057,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1137 7),Z2201,(R u121 Z3038 121)⟩,⟨(R u65 Z415 65),(R Z1444 u124 124),Z2366,Z3422⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),Z2593,Z3825⟩,⟨Z902,(R u101 Z1933 101),(R Z2830 u56 56),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1268 121),(R u60 Z2229 60),(R u121 Z3149 121)⟩,⟨Z472,(R u96 Z1529 96),Z2382,Z3566⟩,⟨(R u80 Z682 80),Z1758,Z2651,(R Z3902 u22 22)⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z3993⟩⟩,⟨⟨⟨Z187,Z4117,Z187,Z187⟩,Z1317,Z2253,Z3211⟩,⟨Z499,Z1546,Z2463,Z3649⟩,⟨(R u71 Z751 71),Z1843,Z2689,Z3928⟩,⟨(R Z994 u28 28),(R u121 Z2093 121),(R u121 Z2932 121),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4141,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1388,(R u101 Z2313 101),Z3322⟩,⟨Z545,(R u96 Z1589 96),Z2537,Z3721⟩,⟨(R u65 Z849 65),(R u37 Z1879 37),(R u120 Z2783 120),Z3952⟩,⟨Z1056,Z2154,(R u121 Z2979 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1171 71),Z2214,(R u64 (R u60 Z3057 60) 64)⟩,⟨(R u65 Z430 65),Z1495,Z2370,Z3436⟩,⟨Z629,(R u101 (R u65 Z1704 65) 101),Z2618,Z3854⟩,⟨Z906,(R u101 Z1937 101),(R u120 Z2837 120),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4102,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1276 121),(R u60 Z2233 60),(R u64 Z3172 64)⟩,⟨Z479,Z1533,Z2412,Z3572⟩,⟨Z703,Z1765,(R u60 Z2661 60),Z3908⟩,⟨Z945,(R u120 Z2051 120),(R u57 Z2920 57),(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z1336,Z2260,Z3257⟩,⟨Z519,Z1565,(R u80 Z2476 80),Z3656⟩,⟨(R u96 (R u80 Z796 80) 96),Z1849,(R u101 Z2729 101),Z3938⟩,⟨Z1016,(R u121 Z2106 121),(R u121 Z2936 121),Z4021⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4147,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1392,Z2329,Z3335⟩,⟨(R (R Z567 u16 16) u28 28),Z1595,(R Z2562 u58 58),Z3763⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),(R u120 Z2790 120),Z3958⟩,⟨Z1067,Z2165,Z2999,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1120,Z2170,(R u57 Z3010 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4156,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u96 Z1425 96),Z2348,Z3352⟩,⟨(R u80 Z573 80),(R u96 (R u80 Z1635 80) 96),Z2583,Z3782⟩,⟨Z891,(R u101 Z1898 101),(R u120 Z2795 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4086,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2221,(R u121 Z3132 121)⟩,⟨Z452,Z1500,Z2375,Z3458⟩,⟨(R Z646 u69 69),Z1749,Z2642,Z3875⟩,⟨Z911,(R u37 (R u7 Z1962 7) 37),Z2850,Z3986⟩⟩,⟨⟨⟨Z163,Z4108,Z163,Z163⟩,Z1288,Z2238,Z3204⟩,⟨Z484,(R u96 Z1538 96),Z2421,Z3606⟩,⟨(R u80 (R u71 Z739 71) 80),Z1814,Z2676,Z3921⟩,⟨Z954,(R u120 Z2057 120),(R u57 Z2925 57),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4132,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1341,(R Z2274 u124 124),(R Z3262 u128 128)⟩,⟨Z529,(R u96 Z1581 96),(R u57 Z2497 57),Z3708⟩,⟨(R u96 (R u80 Z803 80) 96),Z1865,(R u101 Z2745 101),Z3943⟩,⟨(R Z1021 u88 88),Z2128,(R u121 Z2941 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1126 u88 88),Z2193,(R u57 Z3015 57)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4167,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u96 Z1432 96),Z2361,Z3385⟩,⟨(R u80 Z585 80),(R u37 (R u1 Z1666 1) 37),Z2590,Z3789⟩,⟨Z897,Z1905,Z2799,Z3970⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1250 57),Z2225,(R u121 Z3142 121)⟩,⟨Z459,Z1519,Z2379,Z3545⟩,⟨(R Z675 u16 16),Z1754,Z2646,Z3898⟩,⟨Z915,(R u101 (R u71 Z1988 71) 101),(R (R u120 Z2906 120) u128 128),Z3990⟩⟩,⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R (R Z1312 u28 28) u58 58),(R u60 Z2243 60),(R Z3208 u128 128)⟩,⟨Z488,(R u96 Z1542 96),Z2432,Z3632⟩,⟨(R u71 Z746 71),Z1833,Z2683,Z3925⟩,⟨Z969,(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4138,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1364 u28 28),(R u101 Z2307 101),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z538,(R u96 Z1585 96),(R u121 Z2525 121),Z3715⟩,⟨(R u65 Z843 65),Z1869,Z2770,Z3949⟩,⟨Z1051,(R Z2141 u58 58),(R u121 Z2945 121),Z4032⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,(R u7 Z1149 7),Z2203,(R u121 Z3039 121)⟩,⟨(R u65 Z418 65),Z1469,Z2367,Z3430⟩,⟨Z602,(R u101 (R u65 Z1692 65) 101),Z2594,Z3830⟩,⟨Z903,(R u101 Z1934 101),(R u120 Z2833 120),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4099,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1270 121),Z2230,(R u121 Z3150 121)⟩,⟨Z473,(R u96 Z1530 96),Z2388,Z3568⟩,⟨Z685,Z1760,(R u60 Z2655 60),Z3904⟩,⟨Z924,Z2011,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z3994⟩⟩,⟨⟨⟨Z188,Z4118,Z188,Z188⟩,Z1326,Z2254,(R u64 Z3220 64)⟩,⟨Z503,Z1551,(R u80 Z2465 80),Z3651⟩,⟨(R u96 (R u80 Z787 80) 96),Z1844,(R u120 Z2692 120),Z3930⟩,⟨(R Z995 u28 28),(R u121 Z2096 121),(R u121 Z2933 121),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4142,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1389,(R u101 Z2316 101),Z3327⟩,⟨Z546,Z1590,Z2541,Z3724⟩,⟨(R u65 Z851 65),(R u37 Z1880 37),Z2784,Z3953⟩,⟨Z1058,Z2158,(R u121 Z2980 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4064,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1172 71),Z2217,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨Z436,Z1496,Z2371,Z3437⟩,⟨Z631,Z1712,Z2619,Z3861⟩,⟨Z907,(R u101 Z1938 101),(R u120 Z2839 120),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1277 121),Z2234,(R u64 Z3173 64)⟩,⟨Z480,Z1534,Z2414,Z3574⟩,⟨(R u7 Z716 7),Z1773,(R u60 Z2662 60),Z3914⟩,⟨Z947,(R u120 Z2053 120),(R u57 Z2921 57),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z290,Z4128,Z290,Z290⟩,Z1337,Z2262,(R Z3258 u128 128)⟩,⟨Z522,Z1566,(R Z2482 u128 128),Z3660⟩,⟨(R u80 Z797 80),Z1850,(R u101 Z2734 101),Z3939⟩,⟨(R Z1017 u88 88),(R u121 Z2109 121),(R u121 Z2937 121),Z4022⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,Z1393,Z2335,Z3337⟩,⟨(R (R Z569 u16 16) u28 28),Z1597,(R Z2563 u58 58),Z3775⟩,⟨Z864,(R u101 Z1891 101),(R u120 Z2791 120),Z3959⟩,⟨(R Z1070 u69 69),Z2166,(R u60 (R u57 Z3000 57) 60),Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446918 ok2446918)
