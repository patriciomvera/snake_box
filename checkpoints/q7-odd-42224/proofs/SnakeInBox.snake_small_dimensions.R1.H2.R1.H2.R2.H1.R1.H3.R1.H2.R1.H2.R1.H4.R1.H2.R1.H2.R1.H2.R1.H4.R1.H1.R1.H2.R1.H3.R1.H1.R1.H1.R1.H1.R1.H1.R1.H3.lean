import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1862650 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362001452) (lf 286725) (lf 286725)) (lf 1384489) (lf 14430150867) (lf 3178765)) (node (node (lf 927837191354318982) (lf 1597519) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 6376087579) (lf 3506491)) (node (lf 7895918115861830975622) (lf 11585104751532957843482) (lf 1908841) (lf 3211631)) (node (lf 18144022470681) (lf 1630403) (lf 16712130775) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 15033860148) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 117112082825364) (lf 3490073)) (node (node (lf 10403111059) (lf 1695816) (lf 10403111059) (lf 10403111059)) (lf 169328347856932) (lf 140202833862875) (lf 3342663)) (node (lf 7969714099905612644488) (lf 35738356244535) (lf 8255299691) (lf 3506553)) (node (lf 123708011454617) (lf 1630279) (lf 136905708339416) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 9076798002144061571222) (lf 3326247)) (node (node (lf 46731190509573) (lf 15435874383) (lf 46731190509573) (lf 46731190509573)) (lf 12819292311) (lf 6913040483) (lf 3473749)) (node (lf 51129505521691) (lf 96114251527134608856825886) (lf 1908945) (lf 11275395112)) (node (lf 55528357404707) (lf 99135754527527676485861384) (lf 115457138711701987074490430) (lf 15033663516))) (node (node (node (lf 42334217805837) (lf 12885450816) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622121) (lf 123709622509781) (lf 3309873)) (node (node (lf 117110136283269) (lf 139652339056726) (lf 117110136283269) (lf 117110136283269)) (lf 12148088985) (lf 57731273252903) (lf 3277151)) (node (lf 2080595991) (lf 70922862583857) (lf 1859763) (lf 1105999)) (node (lf 30239724216359) (lf 663631) (lf 3293443) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 16643981356) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 14430134419) (lf 3244303)) (node (node (lf 3288473609) (lf 14362894422) (lf 3288473609) (lf 3288473609)) (lf 3959840803) (lf 14698569883) (lf 3277119)) (node (lf 48929945346069) (lf 12819325083) (lf 66527500755017) (lf 3342703)) (node (lf 35736342732825) (lf 46734412161093) (lf 17114783927) (lf 100065759117336))) (node (node (node (lf 78582687194285503361908741) (lf 139650057355316) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 58827831861283) (lf 48934106488855) (lf 3277083)) (node (node (lf 29138736029715) (lf 819272) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 140202833862815) (lf 3490121)) (node (lf 50031738724379) (lf 35738356211759) (lf 69826438324327) (lf 3416479)) (node (lf 2617548835) (lf 98531217821735768159698950) (lf 8255266875) (lf 10469343260))) (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 1777753) (lf 3457321)) (node (node (lf 117108257235091) (lf 17046683727) (lf 117108257235091) (lf 117108257235091)) (lf 12282405033) (lf 6913024035) (lf 3408215)) (node (lf 51129505521677) (lf 140200686117047) (lf 974931) (lf 12080701492)) (node (lf 55528357437477) (lf 876623) (lf 140204243271870) (lf 139648446742556))) (node (node (node (lf 385055) (lf 13893107776) (lf 385055) (lf 385055)) (lf 35737416572945) (lf 123709622509721) (lf 3473717)) (node (node (lf 30238247673875) (lf 17047486590) (lf 30238247673875) (lf 30238247673875)) (lf 16711688361) (lf 108203214782563847118798886) (lf 3228003)) (node (lf 86441664369572614550798358) (lf 1441222253865320496) (lf 8523817079) (lf 14362001415)) (node (lf 56628540203047) (lf 1712335) (lf 3416479) (lf 136350717116456)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 12544200349672429731908) (lf 3490067)) (node (node (lf 14026940553) (lf 1597540) (lf 14026940553) (lf 14026940553)) (lf 12148170899) (lf 1567303803656044572) (lf 3440961)) (node (lf 48930482233353) (lf 1532085) (lf 66527500738601) (lf 3424627)) (node (lf 10625612834976808796176) (lf 55530236715013) (lf 2039929) (lf 13087473688))) (node (node (node (lf 73735) (lf 13087719478) (lf 73735) (lf 73735)) (lf 26941055131685) (lf 103367511432038939215151174) (lf 3490079)) (node (node (lf 46732801122323) (lf 14227767375) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 9371950412022486253726) (lf 3244363)) (node (lf 120409073885339) (lf 69823350956063) (lf 17114718439) (lf 3441023)) (node (lf 87650737709102135901454371) (lf 48933166964805) (lf 70927023726655) (lf 105563585773596))) (node (node (node (lf 40133852274697) (lf 13893058618) (lf 40133852274697) (lf 40133852274697)) (lf 11745452199) (lf 66526426882121) (lf 3309867)) (node (node (lf 86321931657349) (lf 14227898452) (lf 86321931657349) (lf 86321931657349)) (lf 12953510041) (lf 57731139264581) (lf 3227993)) (node (lf 10805813403) (lf 140200551866551) (lf 1007667) (lf 12483354682)) (node (lf 29140078338053) (lf 1794255) (lf 70927023808577) (lf 102265856147496))) (node (node (node (lf 1187975) (lf 12885721152) (lf 1187975) (lf 1187975)) (lf 12953460905) (lf 136903762026649) (lf 3408183)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 1116998272919437464) (lf 131407277777095) (lf 3457381)) (node (lf 14966595743) (lf 1441222253865205792) (lf 8523800679) (lf 819207)) (node (lf 100616656707747) (lf 1712209) (lf 3482023) (lf 12482723884)))) (node (node (node (node (lf 873787397950718084) (lf 12080242740) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331913224) (lf 12544200349672429617172) (lf 3277079)) (node (node (lf 1812127763) (lf 16644595832) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 12913148743045081579550) (lf 3178821)) (node (lf 10330573015638421438472) (lf 1581213) (lf 15638257833) (lf 3408249)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 1693419988264484952) (lf 116558433779736))) (node (node (node (lf 1122439) (lf 116560447045686) (lf 1122439) (lf 1122439)) (lf 1351106279510458380) (lf 103367511432038389123694614) (lf 3391779)) (node (node (lf 29138736029701) (lf 1835087) (lf 29138736029701) (lf 29138736029701)) (lf 11437512784544503578646) (lf 123709957996704) (lf 3342673)) (node (lf 981886983952621714) (lf 69823216705583) (lf 1958121) (lf 10201653272)) (node (lf 1351717) (lf 99135164195684672269221896) (lf 115457138711704186634747998) (lf 10469629980))) (node (node (node (lf 79791760533807327459983364) (lf 12483067962) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 48933972287513) (lf 3522861)) (node (node (lf 117110136316053) (lf 15034138710) (lf 117110136316053) (lf 117110136316053)) (lf 16711606425) (lf 13134550210374361710628) (lf 3195229)) (node (lf 2214846491) (lf 140200551833759) (lf 13651140118577370775602) (lf 1597575)) (node (lf 98967120789636) (lf 6241787981) (lf 3195139) (lf 11274879016))) (node (node (node (lf 1302663) (lf 589891) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 1794139) (lf 3522871)) (node (lf 84023517546408279781031942) (lf 67624193450027) (lf 8781695141208057757862) (lf 3408231)) (node (lf 12819095703) (lf 581699) (lf 7986798647) (lf 16643981319)) (node (lf 127005875298467) (lf 5839167571) (lf 3383707) (lf 589868))))) (node (node (node (node (node (lf 286739) (lf 1835052) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 14698586323) (lf 3195149)) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3522875)) (node (lf 1253401) (lf 11585104749883086422042) (lf 66527500755045) (lf 3260783)) (node (lf 35736342749213) (lf 1728707) (lf 16712130743) (lf 92369177608216))) (node (node (node (lf 4630618117) (lf 12080414772) (lf 4630618117) (lf 4630618117)) (lf 32438747504683) (lf 118761551593620) (lf 3522841)) (node (node (lf 14161240211) (lf 14227767368) (lf 14161240211) (lf 14161240211)) (lf 169328347856916) (lf 123710025195679) (lf 3375433)) (node (lf 1269787) (lf 35738356244527) (lf 7449960491) (lf 3539321)) (node (lf 123708011454609) (lf 56630687899719) (lf 8523833451) (lf 136349643374616))) (node (node (node (lf 13745036271621) (lf 136351656640566) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 9076770979996205891734) (lf 3375401)) (node (node (lf 46732801187861) (lf 15436734566) (lf 46732801187861) (lf 46732801187861)) (lf 105015642841239) (lf 7181475939) (lf 3490133)) (node (lf 51129237069837) (lf 96114251522628260181950494) (lf 130857454665904) (lf 360455)) (node (lf 55528894275619) (lf 647245) (lf 115457101795695841518534718) (lf 10469802012))) (node (node (node (lf 9887797112474236461060) (lf 13087801408) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605737) (lf 136903762043093) (lf 3375413)) (node (node (lf 6641530511650192507012) (lf 1835108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711590057) (lf 61029808365607) (lf 3318163)) (node (lf 4228112407) (lf 70922862583841) (lf 1728691) (lf 1695879)) (node (lf 56628003282983) (lf 647239) (lf 3326211) (lf 15033761832)))) (node (node (node (node (lf 1335429) (lf 17046683692) (lf 1335429) (lf 1335429)) (lf 57727112241161) (lf 8043744303020015894674) (lf 3260687)) (node (node (lf 5435957257) (lf 1835075) (lf 5435957257) (lf 5435957257)) (lf 12282405043) (lf 122060489244826) (lf 3350935)) (node (lf 48930482233367) (lf 855786745484361882) (lf 66527500754985) (lf 3482023)) (node (lf 35736342732817) (lf 55530505183301) (lf 16577781975) (lf 102264782405656))) (node (node (node (lf 13221601413) (lf 102266795671606) (lf 13221601413) (lf 13221601413)) (lf 10994736874783114616866) (lf 52232641470487) (lf 3391773)) (node (node (lf 46730922074131) (lf 15435874376) (lf 46730922074131) (lf 46730922074131)) (lf 1482931) (lf 140202699612375) (lf 3539273)) (node (lf 10404368998033204142098) (lf 35738356211743) (lf 69826438291503) (lf 3359103)) (node (lf 2885984291) (lf 963883583311200390) (lf 8255135803) (lf 98966515908636))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 7449468971) (lf 48934106603593) (lf 3506473)) (node (node (lf 99516339626131) (lf 17047347326) (lf 99516339626131) (lf 99516339626131)) (lf 12282405017) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 10477894764999764770828) (lf 140200686117039) (lf 974899) (lf 12214255623)) (node (lf 29139809902597) (lf 745539) (lf 140204243140798) (lf 11274649640))) (node (node (node (lf 647199) (lf 116561118134336) (lf 647199) (lf 647199)) (lf 11215841098488869093392) (lf 136903762043033) (lf 3506485)) (node (node (lf 47830433718291) (lf 15435874404) (lf 47830433718291) (lf 47830433718291)) (lf 16711688345) (lf 108203214755541699262988326) (lf 3375461)) (node (lf 10805829787) (lf 1441222253865320480) (lf 8121147495) (lf 14362402902)) (node (lf 88858040197222780681601030) (lf 1695943) (lf 3424517) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 10920940892388331929636) (lf 12544200349672429731860) (lf 3178773)) (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 12550856883) (lf 1826911) (lf 3473729)) (node (lf 10330573015638421454868) (lf 1532061) (lf 57731139051561) (lf 3539315)) (node (lf 123705863954589) (lf 55531042086981) (lf 13872528070710259417176) (lf 10201137176))) (node (node (node (lf 188423) (lf 12214403126) (lf 188423) (lf 188423)) (lf 26941055131661) (lf 103367511432038939215151126) (lf 3178785)) (node (node (lf 15944596496389) (lf 14228774996) (lf 15944596496389) (lf 15944596496389)) (lf 30239992635415) (lf 123709622460577) (lf 3260747)) (node (lf 120409073901723) (lf 34638576148527) (lf 16040911023) (lf 3539327)) (node (lf 11476983971) (lf 40136939708425) (lf 70927023595583) (lf 10469531676))) (node (node (node (lf 40134926016521) (lf 116560715481146) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 48934106505241) (lf 3391789)) (node (node (lf 99516339658901) (lf 126458065109076) (lf 99516339658901) (lf 99516339658901)) (lf 16711688375) (lf 55531981545509) (lf 3359067)) (node (lf 10537361557) (lf 140200551866543) (lf 811091) (lf 12885426183)) (node (lf 55528894341157) (lf 1794243) (lf 211114890608760) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 126456722931776) (lf 1302673) (lf 1302673)) (lf 11879653521) (lf 136904298930329) (lf 3424567)) (node (node (lf 47832446984211) (lf 139653412798566) (lf 47832446984211) (lf 47832446984211)) (lf 1116992775226982552) (lf 131407143526567) (lf 3506533)) (node (lf 10671579287) (lf 1581247) (lf 8523800663) (lf 1106020)) (node (lf 127004935774371) (lf 1513254010252525584) (lf 3514795) (lf 12885426220)))) (node (node (node (node (lf 872488965) (lf 13893009460) (lf 872488965) (lf 872488965)) (lf 11879653543) (lf 118761551708356) (lf 3375385)) (node (node (lf 82814444134824463330082835) (lf 17046683715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6863008549520194945170) (lf 12913288357382577569822) (lf 3342661)) (node (lf 10268893333) (lf 1482909) (lf 136904835915945) (lf 3424633)) (node (lf 123705863938193) (lf 97926681115941660810297348) (lf 1693423836756508760) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 117659958689846) (lf 1237127) (lf 1237127)) (lf 1351106279510409228) (lf 122610110881991) (lf 3211559)) (node (node (lf 46730922074117) (lf 1835215) (lf 46730922074117) (lf 46730922074117)) (lf 11437512780695877238806) (lf 1013431976446263456) (lf 3375445)) (node (lf 1286173) (lf 69823216705567) (lf 1958097) (lf 10469212167)) (node (lf 24741763391523) (lf 99135754491495030974873608) (lf 115457138711704186634747966) (lf 13892812828))) (node (node (node (lf 79791760605864921497911300) (lf 126456320278586) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 66526426865689) (lf 3178801)) (node (node (lf 99516339626117) (lf 14362116182) (lf 99516339626117) (lf 99516339626117)) (lf 12953493673) (lf 1603336999258325028) (lf 3244381)) (node (lf 2214846487) (lf 7084410014100092207262) (lf 2023651) (lf 589831)) (node (lf 1368103) (lf 6241755205) (lf 3227907) (lf 11274936360))) (node (node (node (lf 1433735) (lf 1597512) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 6376104027) (lf 3359035)) (node (lf 118209782161559) (lf 11584834533905444192282) (lf 9076843046387410583718) (lf 3457383)) (node (lf 14966579351) (lf 680003) (lf 7986667575) (lf 16644104312)) (node (lf 127005875364007) (lf 6107603027) (lf 3178761) (lf 647212))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 819244) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 14295916691) (lf 3162383)) (node (node (lf 1140957193) (lf 14228676692) (lf 1140957193) (lf 1140957193)) (lf 3691405347) (lf 14967070931) (lf 3211583)) (node (lf 18143619768341) (lf 94905178124557991190806554) (lf 57731273498697) (lf 3285391)) (node (lf 35736342749209) (lf 1859779) (lf 17114783975) (lf 10200907800))) (node (node (node (lf 2483200005) (lf 126455917625396) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 1761367) (lf 3195163)) (node (node (lf 1220629) (lf 14362001480) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 140202833862871) (lf 3408201)) (node (lf 32437673631771) (lf 35738356244511) (lf 7181459499) (lf 3187075)) (node (lf 7084274890716363292816) (lf 98530627489893313900199942) (lf 8523833435) (lf 139648178307096))) (node (node (node (lf 22541129293829) (lf 139650191573046) (lf 22541129293829) (lf 22541129293829)) (lf 7449485359) (lf 9076798002144061472918) (lf 3408169)) (node (node (lf 83418980732527781374738436) (lf 16643981391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 9076653868811560468630) (lf 6778806307) (lf 3539285)) (node (lf 18143888187405) (lf 106115691405495) (lf 1007735) (lf 1105964)) (node (lf 29140078370853) (lf 630851) (lf 140204310388927) (lf 126454307012636))) (node (node (node (lf 9664831620) (lf 12885491776) (lf 9664831620) (lf 9664831620)) (lf 26941055115281) (lf 119311441764505) (lf 3391797)) (node (node (lf 1237015) (lf 15436873830) (lf 1237015) (lf 1237015)) (lf 16711590041) (lf 61029808136231) (lf 3342687)) (node (lf 6375596055) (lf 70922862469153) (lf 135255098540210) (lf 14227767303)) (node (lf 56628540153895) (lf 778319) (lf 3350935) (lf 11275108392)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1744981) (lf 3293455)) (node (node (lf 3288604689) (lf 1835203) (lf 3288604689) (lf 3288604689)) (lf 12550840499) (lf 51133398294557) (lf 3375425)) (node (lf 18143619751945) (lf 12953542813) (lf 57731273269289) (lf 3359091)) (node (lf 35736342700049) (lf 55531042054213) (lf 16577781943) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (lf 11678343330) (lf 47834326425623) (lf 3490077)) (node (node (lf 29139004465171) (lf 16643981384) (lf 29139004465171) (lf 29139004465171)) (lf 12148170901) (lf 140202699579551) (lf 3162443)) (node (lf 10404369013426501148690) (lf 69823350956087) (lf 13503516619794991923246) (lf 3383707)) (node (lf 2886000675) (lf 1035941177349128326) (lf 2089087) (lf 100066027552796))) (node (node (node (lf 40134925950981) (lf 12482838586) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 66526426882133) (lf 3522857)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 16711606453) (lf 15504007331) (lf 3490135)) (node (lf 10478164980977407000588) (lf 140200686117023) (lf 1007715) (lf 12214919222)) (node (lf 55528894308389) (lf 876635) (lf 140203706269886) (lf 98967321215016))) (node (node (node (lf 647215) (lf 117660629778496) (lf 647215) (lf 647215)) (lf 11215908654132681342992) (lf 136904298930389) (lf 3522869)) (node (node (lf 30238650343447) (lf 16643981412) (lf 30238650343447) (lf 30238650343447)) (lf 16711491737) (lf 108203214782563847118569510) (lf 3391845)) (node (lf 10805829783) (lf 11806492703664705503264) (lf 8121147479) (lf 1835015)) (node (lf 88859811084653856798556166) (lf 1827023) (lf 3449251) (lf 12080021548)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 12544182333624451366932) (lf 3211543)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 69825364451415) (lf 3522881)) (node (lf 10330573011789929414664) (lf 12953493661) (lf 66527500509225) (lf 3252619)) (node (lf 123705863954585) (lf 46734412128261) (lf 1693423836756623464) (lf 10201194520))) (node (node (node (lf 319495) (lf 12214460470) (lf 319495) (lf 319495)) (lf 26941055082509) (lf 103367511405016791359471638) (lf 3277089)) (node (node (lf 29139004497941) (lf 14362001487) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 123709958062288) (lf 3342667)) (node (lf 837756402579759250) (lf 34638576148511) (lf 17114718383) (lf 3244417)) (node (lf 15235080355) (lf 57729259970569) (lf 69827243663423) (lf 13087506460))) (node (node (node (lf 40134926082057) (lf 117660227125306) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 66526426882073) (lf 3440941)) (node (node (lf 117108525703317) (lf 136353669906516) (lf 117108525703317) (lf 117108525703317)) (lf 12282306713) (lf 1603338648727339076) (lf 3490139)) (node (lf 10805813397) (lf 140200551866527) (lf 811059) (lf 12886007872)) (node (lf 55528357404677) (lf 14631420098) (lf 3162371) (lf 11274838056))) (node (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (lf 12953460881) (lf 1008925627905638552) (lf 3473719)) (node (node (lf 47832447049751) (lf 139654620758136) (lf 47832447049751) (lf 47832447049751)) (lf 1116998272785121432) (lf 9076870068535266394310) (lf 3539301)) (node (lf 12819095707) (lf 1581217) (lf 8523800631) (lf 15435874311)) (node (lf 127005338443943) (lf 15101206673) (lf 3522821) (lf 548908)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 15637749927) (lf 118761551708308) (lf 3408153)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 10805780631) (lf 105565599989916) (lf 16712016041) (lf 3449251)) (node (lf 123708011454621) (lf 97926681115943859833552900) (lf 16712130793) (lf 15033630744))) (node (node (node (lf 1368199) (lf 15033876534) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 9076798002144061571270) (lf 3227943)) (node (node (lf 46732801155093) (lf 819279) (lf 46732801155093) (lf 46732801155093)) (lf 11437512784544503480342) (lf 123709555343520) (lf 3391829)) (node (lf 18143888236565) (lf 69823216672815) (lf 1958065) (lf 10470088732)) (node (lf 29139809902627) (lf 99135754527523827993837576) (lf 115457138711704186634616894) (lf 116558702215196))) (node (node (node (lf 24740957921293) (lf 136351925076026) (lf 24740957921293) (lf 24740957921293)) (lf 26941189365801) (lf 66526426767385) (lf 3244337)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 12953493657) (lf 1603338648727093284) (lf 3277149)) (node (lf 4228128799) (lf 9371810785588751483038) (lf 2023635) (lf 1105992)) (node (lf 30239321546787) (lf 5167947789) (lf 3252619) (lf 13892911144))) (node (node (node (lf 1695903) (lf 647235) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 6241869851) (lf 3391803)) (node (lf 118209782145171) (lf 11585104751532957909034) (lf 9076870068535266164902) (lf 3506535)) (node (lf 14966841503) (lf 811075) (lf 17114800375) (lf 17046683655)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 3211529) (lf 1695788))))) (node (node (node (node (node (lf 1106053) (lf 15435874348) (lf 1106053) (lf 1106053)) (lf 57727112241189) (lf 14698602707) (lf 3211535)) (node (node (lf 2214731785) (lf 14362001475) (lf 2214731785) (lf 2214731785)) (lf 3691405331) (lf 14967070875) (lf 3244351)) (node (lf 13745439023113) (lf 12819325099) (lf 57731273498665) (lf 3309935)) (node (lf 18143888220177) (lf 1613893) (lf 17114783959) (lf 98966247473176))) (node (node (node (lf 4630814725) (lf 136351522422836) (lf 4630814725) (lf 4630814725)) (lf 58827831877675) (lf 52232775720983) (lf 3244315)) (node (node (lf 15944596496403) (lf 1835080) (lf 15944596496403) (lf 15944596496403)) (lf 1387137825643986964) (lf 123710025162911) (lf 3457353)) (node (lf 32437539397651) (lf 69823350956091) (lf 1957999) (lf 3219847)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 8523833403) (lf 92369446043676))) (node (node (node (lf 40133315338245) (lf 105565599039546) (lf 40133315338245) (lf 40133315338245)) (lf 3154468903) (lf 9076798001593970114710) (lf 3424553)) (node (node (lf 86321931657363) (lf 16644694136) (lf 86321931657363) (lf 86321931657363)) (lf 12953510069) (lf 7181492323) (lf 3359063)) (node (lf 51129505521685) (lf 140200686117051) (lf 974947) (lf 12080021511)) (node (lf 24741763391493) (lf 745551) (lf 140204243271902) (lf 136349911810076))) (node (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 35737416605713) (lf 136904298930391) (lf 3424565)) (node (node (lf 17044108140563) (lf 16644833400) (lf 17044108140563) (lf 17044108140563)) (lf 12953395353) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 6375858207) (lf 1441187619047604256) (lf 2023543) (lf 14228185172)) (node (lf 56628540137507) (lf 909391) (lf 3391749) (lf 126455112319016)))) (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (lf 57727112224777) (lf 48933972254741) (lf 3326223)) (node (node (lf 5436088337) (lf 819267) (lf 5436088337) (lf 5436088337)) (lf 12148170915) (lf 51132995575837) (lf 3408193)) (node (lf 48930482233365) (lf 1581243) (lf 66527500738633) (lf 3391859)) (node (lf 10625473221738958618640) (lf 46734143692805) (lf 16577650871) (lf 10201096216))) (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 12483674283) (lf 52232641372183) (lf 3522845)) (node (node (lf 46731190509587) (lf 17046683720) (lf 46731190509587) (lf 46731190509587)) (lf 1482901) (lf 8265145767599913156766) (lf 3195211)) (node (lf 120407194837147) (lf 69823350956079) (lf 13503584176538449985582) (lf 3408255)) (node (lf 6644129827) (lf 8486466157489704943750) (lf 70927023792191) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 12482895930) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 48934106603545) (lf 3195179)) (node (node (lf 117110136283283) (lf 15034122324) (lf 117110136283283) (lf 117110136283283)) (lf 12953510057) (lf 126459072495778) (lf 3539287)) (node (lf 10478164982626875768844) (lf 105015911309487) (lf 1007699) (lf 12482723847)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 1148553160883421374) (lf 100066832859176))) (node (node (node (lf 9961593105864873607174) (lf 15033958464) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460911) (lf 123709622493337) (lf 3359031)) (node (node (lf 47830836387863) (lf 17046683748) (lf 47830836387863) (lf 47830836387863)) (lf 864791196094234776) (lf 108203214782563297027211302) (lf 3424613)) (node (lf 12819112095) (lf 11806492703664705503264) (lf 8121147447) (lf 1835143)) (node (lf 88859811120685952352403462) (lf 1958095) (lf 3457285) (lf 12214255660)))) (node (node (node (node (lf 1597603) (lf 12080185396) (lf 1597603) (lf 1597603)) (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 3227927)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 69825364418591) (lf 3547567)) (node (lf 10330573015638421454856) (lf 1581237) (lf 16712016103) (lf 3375481)) (node (lf 123708011454623) (lf 55531042021381) (lf 1693423836756623448) (lf 13892780056))) (node (node (node (lf 581639) (lf 13893025846) (lf 581639) (lf 581639)) (lf 1351106279510458404) (lf 103367511432038939215052822) (lf 3359011)) (node (node (lf 46731190542357) (lf 14362992726) (lf 46731190542357) (lf 46731190542357)) (lf 11437512784544503578662) (lf 123709958062240) (lf 3178833)) (node (lf 981871590655615122) (lf 69823216705591) (lf 140203773452463) (lf 10200743943)) (node (lf 15235113123) (lf 99135754527527676485877828) (lf 69826438225983) (lf 10469572636))) (node (node (node (lf 79790579942186610048679940) (lf 15033909306) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 66526426865737) (lf 3457325)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 16711606441) (lf 1603338648727339044) (lf 3178845)) (node (lf 720662262378037388) (lf 140200551833775) (lf 679987) (lf 1105987)) (node (lf 55528894275589) (lf 5436448837) (lf 3187075) (lf 13087604776))) (node (node (node (lf 1695889) (lf 139650862661696) (lf 1695889) (lf 1695889)) (lf 864788446912512144) (lf 1117012018962530456) (lf 3506487)) (node (lf 84023517438318590189256710) (lf 1531963) (lf 9076870068535266394278) (lf 3359079)) (node (lf 14966579355) (lf 565315) (lf 7986798679) (lf 15436144742)) (node (lf 127005875314855) (lf 1728595) (lf 3547567) (lf 1597484)))) (node (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 972894631594852500) (lf 3424537)) (node (node (lf 10403094675) (lf 647240) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 123710025195735) (lf 3227975)) (node (lf 14563942553) (lf 1564735) (lf 7449960547) (lf 3473785)) (node (lf 123705863905425) (lf 13222035588) (lf 16712016089) (lf 10201366552))) (node (node (node (lf 1630343) (lf 12214632502) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 8191327264458147414166) (lf 3309863)) (node (node (lf 29139004465157) (lf 1695844) (lf 29139004465157) (lf 29139004465157)) (lf 12819292327) (lf 1859683) (lf 3424597)) (node (lf 18143888236557) (lf 69823216672799) (lf 16040927441) (lf 11274616839)) (node (lf 55528088969251) (lf 99135754527527676485877768) (lf 115457138711704186097745982) (lf 117658213859356))) (node (node (node (lf 24740957888517) (lf 139650460008506) (lf 24740957888517) (lf 24740957888517)) (lf 35737416622125) (lf 12691900403601495359512) (lf 3260721)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 16711688373) (lf 1892455) (lf 3342685)) (node (lf 6375612447) (lf 1581121) (lf 1859795) (lf 647175)) (node (lf 56627600613411) (lf 1695823) (lf 3285391) (lf 116559507521576))) (node (node (node (lf 1695919) (lf 1695811) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 6376087635) (lf 3440955)) (node (lf 6715326495144419672198) (lf 11585104751532957909018) (lf 9076870067985174806694) (lf 3539303)) (node (lf 1318945) (lf 1614019) (lf 16712130791) (lf 17046757502)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 3227913) (lf 14227767340))))))
set_option maxRecDepth 524288 in
private def p1862650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x283648082a2941700cc01a82ba9413141c0f28212940f07942868214940b24041504a0388da108a500c0bd05511b1e39686c68d1301bc1a186138c161c1434440c5800a03142ea87250c2527fe201842084eb09d43db850f0f8527f625285c693f715a42e8859693f312842e342758f8209d42b687bf0ad61f142b487c90ace1ab625285310b8d09d62ca859904ea1f242e887b10f821edc35687bb0f6a11443df849f07a91ab622484b703421e0422e87b684eb166435687bf08a21eda137c27504de0202356c7c10b0e129422487bb0e7a171c2e58535096e12d40b783f50101175e2eb86ad079d27de26084d693eb1c9c2ec49f382ea04d24f8c51f09a927be1fc843281170ef404583b68b8302f422c82a30aae10522dfc5c10a8a16fa4f6c5a705f927ae2a585510b7927a626c89e792560a824f2c827039a23b235fc71d0d7d278e2ba83370571278619b82fe93bf1abc1e7462d81120dc22f9c5f30c5927761b889d90d1e15244edc5e90d7a10524ecc9310b2d0d4e1a983550101275e25285870b95275619b887693a7129425b49d181aa273e200841c939b066409049cb81aa04824e4c56d11b1263611d898d0d7d271e1a5834d010127161768792808f249420a4045930a0dc2021c045008e010c3ec49c38802161c22149c192021652378c4d90de217c433482a88c571ca431549bf86e226f64c282a88bdb15f42d04043808e010c2f68792932b12d425e8171034917b602389950bda1fe24ddc585137314c42e449b78de216544dac5f10e3d26ce1908366926324c41b849b18642215a4d7c69506e10ebe2bf8581075d26b64a282a4935709ec15249a98982140c26c49a7869226962c485c893470a944d0c92b09b11b06378870b0d81267e2f886688c5f17dc31746578e16195a481c9030dd9199e39486ec8bdb022400f801d00360aa433385ed0caa08ea4cec4030839266e0d08120933311344cbc3f908292656023897093271294485c58708811a5634a890b0b29264629887a48c4b1c9c31246538e52194a4c7c667131b1c7432a498b930616624c4c7190b31261e1b3829f130b23fc347464f8e4e193a4c1c9130e31260617082e710212216442801892ff0bb4173887492fb1d9c459808092f708ec26d89798caa1bbe38e86ee9097212c3a8801892ef205c18b886492eb0fe420b497385ca0b843f4497185c2205a4b7c8e311de236c4b6c4a50b0e171a4b5c2710a8525a64368317103d24e6190893892cf24d4321496584c61fe24b1c3370b792586089895f8cde1cb430d495d80de0f3c30387270d5d256e45589598afe145c2d0495788da10724aac3371065254e20084428cf317dc33c472b8e5a1caa4a8c0f111491c6e38e871a929f24ec38b494d82e6028407f494b84c606241b846738e3a19ca4a4c4030ac9251e22a88a4928b17dc3364943880210f24a0c53b097124fe08a86658cca249e394861c924b1b0c335470d833e02022fdc70d0ab1016e037805b0c0a1c942fd460f8d42179603785e50c1d248e0e282a0922f074c150490d8cda1664485c5f70e4523f60e682a08d8717cc36146f78892119c20983f9114914f61fa84b8837324d438b40d781ae14c44558535122e248c2ae85670afa161c2c488ad106606e449388168373149c454853d0ff214e4452875d114221ec49e87d905b621940dc808107aa13044528311109a0c84141848b121605ac451890d11f906e626089250e2e1c6439085f90bd217cc37b86ed0c4213a426b81db0372087c17080410f261154078811703120c6c3db4923922e035c29888ab0eba228443d83ad0a6a172c491853b062e0c6c18887f907aa24fc419835901022504452857712860b344564943915222ac49284c10e3217a437684d703920b243ec4941880e122c22380a1026924fe158835b02de12e4453493d8af213040e481e509ae13a4375893b8e5a1bda49cc57904c607941b382b7126f1a3449ac72d0cdd24ce1b589318e3624be38e8690925b001403785d90e4e181a2eec0050bb717742ed492784f6249c45482a10982135c495c66912531c2c37849278ff2074c45449258b32112445383f50969248e40b85cb122e035c29888ab0ff222a40e984c109ae1bc42f88669123e20cc1a8884d124309f4150491f84f60a8248bc0d70a6222ac3ae88a110f60eb448b88ad0afa172c18f87f911520f5428387d905c60bb416b88170f2620cc0e9857904f60a8433185f90cde0ae407280f1114a24762038446923709ec15149198bee1a5248bc0d70a622444455491586920d4418e49138e521af206bc5c70afa161445688ab01ae244628188a8921f01cc03a835a921711e444f88790eb6122c18881231216213206bc5c70b1220cc2be88ad0ff216144558587114a173418f85670aba228443d889f10f21d6c45483d5098211e4245812306122134141890b114624342cc844908aa106c20e879301ae0e7a486c7170e3217e42f4866f0dda0ae426b84d501e2074c1c38793102e0364210490b8506130422685990e2e1c642fc85e90cde19ec37682b705720bfc26b84d503ce03cc2d481d50726242600283cf0bb61c5435849078bda199a482c3f504e6150a481c7290e31240638c88ff8e52199247ec599089212dc47b48fb80de09ac30287250cb523e60cd8193010123de46c8451114d) (q (ReplayFast.packedGroup 6 0x6241318a41119a119c467489583920862448c575056d223614181e104460adc2a282fc9113238c28887e2910b1f6c3ea892c9103222c45c876d125921ee1fa84bc90c7100c250848a90631c4c22a8702902b236422a879c8fef09ec39682a30faf23fc33847b588ba22ba3c8c791128e1e4a3c8c45108ba1e6a3b3c79d08ba229a3b1c29306a20c2a3acc27f0502177239ec4c50bf51cb613d82b88ab709ec15b44f989f2156c27e4729802a1c52393c37f08411c9614189388e3b15ec54c40198ede0062389c7390e251c463bd87108e1f1d34387470b8eaa1c2a382c7490e091c563b388848e071dac38146fb8eee1bea374c73d0dd11b9e3b986e68dc71dfc37146d98e821b6236ac7450da91b4e3ae86d287ab1d8c1ea468b8ec21a2a1c0c03f07010ebe1f583ae87570fac1d543ad87d60eb21d4c3e307510e9e1f183a6874b0f8c1d243a986f20ea21d3c379074d0e961bc83a487ab1d641ea4017802e0f52006c00d07a9005600a83d48033223400c47138f220062388c89900311c3e41880188e17218c00c4705902a0062381c88900311bee44a80188dd31ed400c46e791220062371c89d00311b663eb80188dab1fdc00c46d390f60062345c88100310f4e1e9801887030e0400c4383870600621bfc37f00310e161c280188bc71a2c2f146418d161902037c6e300dd001637180048da31c1438144cb8e2a132a366c7150da118f638a863c8c2f1c5430b469f8e2a1a7a354c72713bd176639385d88d2f1c9c36c46038e4e180a2fac7250be900a634b80288c9b1a5c32646598d2e1962308c71d0c2117ae38e85ea8c1b1ca430646058e5218122f0c7290bc119f6394867c8c131b9c30441698dce05a204dc6e701351a9e37386cc8c731b9c35445e78e16179a31bc70b0df518c638586a689071cb424141b18e5a06c22acc7130ab1184638885588c1b1c3c2ac44cb8dd2132a241c6d30905182636a8482836318dc0d846058c7206c20b4c63102d1026e308809a80df183403745f58c0a01ba2f7c60900dd00a62fa80288bd717ac01445e78bde00a22f0c5e7005100162f080048bc7178c0024a3d806628f21e7c3e7079d28ce2268a32927b141c49e405b8062016a54cc44f1531290e22d8a42953f100c2454a9d8a0627da4f1c28313c507be01a81ee83d700d40f541ed806a07b2265c37d099514be1f3852e87330ddc1cc452d87ce14b224ec3e5093912661f2849889370f9424d439d86ee0e721cdc37707350166018805880af00c402b43a9806e0ea21d3c037074d0e9601b83a487e70f841f940f9806603e207bc03301ed173e1a885ce875f0e041d741018076040207fc03b01fd07fe01e81fe83fb00f40fe440b8706102a1cfc37f073d133e1c284ce89630fb425844af87da12ba1d5c38107550eb61c083ac84a7094c116494d8076253254dc4c109d12a661fc80f10865182e305806e93eb00144fa86148b9f16242e74a97850209fc0e585dc952b03c442a45d98bb20012549c1e504292a461c683b6951f1c7c49484dc8d071a5c341467b8e5a19ea4cfc55509ad1c0625085ca8d5f14542cc45fb8e5a17ea2edc12b000a176c31343cf879e14b435787270e01197e39587168c6b197c38286348d7b113422d879a8cdb1c8c38c86970e5219b435e899f05452a3601d803d0efe16241624a8b81f610fa530c85114c12a263c181cd0f3d2a1e287859895032a040374a8588ae229a541c50f0fb12a0630287250c6511161f683e9097510fe21f855d0889184e0ed82b686830d04309806e8c171c14305442f885e13aa518c569146129fe22d879c94fb07344024a7b84f6284253cc56d0ade20ea53bc27b0ade14440e6817694eb06e42cb498387f211344c1859694e70a94324821294e30fe42094a238ad2288a537c1d3038a1f92536c27b124529ae3a085150eb929a61ab83590101299e363871694cb0fbc1f4854294c70fe421a4a618ea202022eac7250baa001252fc241056d17fe38a85fe9307260c2084a5d8b0a14c427a4a5b91e615e44224a5991c215ec4224a579276190a52ac2a3124a104a35ac6b5079d294e2608507141228b426b4a518afe23ca527c119149b19941514a4b84fa0a8a524c27b0575291e2ae841a926724cc2cb4a4584c624c2521c0bd02311b061fc844b071a105436084d494830c841418367126e28da51fc54f082528f607680e9125928ee0e689aa94730e344574a2b871a28aa4cfc557082519264cf8648946f03c42bd82b88c470e8c275461f8e3a187a2fbc5f70c45181e303806e946b199408c4177940a166209cc177027126d64da86488be317c4324466f837216622fcc66f0a0617e438b8598926324c42cd4a338ada0fe42cc898308251bb637682188c8f1c74323492f85060c840f28a1112ce085a376c92f0c8d17a637685e90e3216642a3854909b21b0420a4a318ade2112358c6b1079d28be0c4836a8ddb1af43768a28924f249c35e4a2d8cce1912515c4c109a928a626c85530829289e1c68996944b116402a8118944715ac4794a21817a105250fc9a1124128762b58457141b14242cc46b3941a165a2efc3cf0bbe1aca50dc1e106660ada310c6e70c4128661b38a17925e187a50ac27d12451c360ca870c942711742cd4a118af2079415b4a0f8a02135426e84c103a60734403851b0f95) (ReplayFast.packedGroup 6 0x192c2f889130cce18e43498415082213641e08371015602ec1ec84c5011e0fcc2f186b895672b3c28088171046015455987ec959f2b4c2d04ab384c607243768ab2956b2b3c1668ab495b70ef426c86a58cce1a9256cc46710dd2b5e49484d8959f24f41668ace95a31bd426c4acf86361fbc3d68263031202dc1b886910c3e28944194ab990362ae2557c7a90f8a2abc3e14acb8392135a55bc09d02012ace1b4831f064e20844eb8828955706243e04a99906e005c00680150e1d2646363861a928f236c0e48800927b1e2c3c48583127a1e7c5448991124219a449489470f4227de28389f6928f09f44a3831f064e26e43d2499185a61e324b4c38d09b124f63c482cd0f0d0cce078857b0506198c33589350d8e188451b82bb086a045419a833303ca015402783a78bde1a7c1d346058af2079428384c109d50a7e289838d14510826302829f108e2174429878b154e1fc413d80bd038a0a94331866b0cd224d431086c30cae1fc418c87af0412215a446c00d1595082610488550bcf16042338ace853f1814158829f10ea0c5c1794481801a2aca14fc605132225a414f831f066e120446b87ff0afa1724293853111a224f44694481866e0ccc19a831f053a0a0c05e88990cc619ac33489350d8e1884361865712ee12040e28aab04122a6455585e7156d08262bd844f01e2223415d8115041208ea2f3c65715ba24d41418ad10af2079415d85e7044a13240d845e78be2179c2d08ad70a02012410a45e788ce221c2f34ad781d22b642d04ad195b6119c47089b911b92ade47485c911c6149c298893d11c92aae18c87c90afa17243e18ad70a4e24f254cc57d0b022382446c44f07f203c4209814902251206405857d0b96124c38e880113ae200a14fc2831556120444688d70ffe15f40e2829f0ce2284455b88d2911b0c6414180bd1132198c3358669126a19ec31086c30cae28dc5088a17153207144468ad715b6112456885450a9e1fdc2ad841503ba0ddc2f38add84ca017411d45e781da03a42f3805f110228f423388b495a3195c17f82fd024a049c1128ad104ca08cc2f3cadd08ce221c45a8769114a17bc02a85dd071e179a56ec8810092179c1c788a695b7285c2d08aa312b2239256ccaa311012b4611d805d00be2b4256bc7c9156e1f12568c13f028604940938a2511021bdc567caa30b412a6651b880b1002200c368c46713a5120614185750b4e12043ff81c5053e19c43978a370b7a233424988cf08ce12da14fc8ff053e0c6405a87bc8903169c2ba82831132198c49a867b0e5628dc50885bd0b762a642ba855b03c2278c0768283142228dc2d389ed05fe089c29686d109021b8424c4ac18ffa00345684abf802a1b9a555c29d12ef0ac4177496995560c5c40e83190f5625dc40b845912d12ae600b8015001a1c12555c86b10220c6c4bb886508b22aaa554c017002a003438546ab8c9a1aaa4c8c78d062e1e144c8831f066e1e942be85c90a4e14c43d0893d0f3d26463c3878505061e644918663126a28443d0857f0e721e744ac851708ce1e6c1d5857b07f2156c0ed8aa9132213e255bc53113bf0dcc2e446058c0a23543d1885d0642277c05e8a4b11fe1a3c566880893bf181442e87a311aa209c404831b1572277c3e34a999002201c3288802928f1e14566868f11fe248a49cc29d05dd226605e82a28ca3119c4ac43058b4e16ec182824b0a4601bc383852c800b0014328822a8c0b2b3c44c87af0fe2214c3c581891572181244cc8990f0a1e643c08abf128d226644c87a90ffe06245608605816e24e4302489995322adc44c87bc95330c841418acd0d1a24d45088a37142e168455188cf0f82277e54c89de95ab207c569c46710412b4600a80170da92b3e1af82b106360bba566c26306d12b2e00b801510952b2600b80150dd12b1e4ac88d28e53005c3944ac58f060a0c1908a2f0d1a24d451b8ac38fc2119c3f14ac18f5211244ef4abf86420a0c13183690d1a24d433d888d0d1e194c3ca87370f1e1e4c3ce84670f3615ec15c82b701ea03cc0ee85e10bba2afc2f745e18182017c1c7804d038e178255fc05d047607243cf4aa98e56169c2dd852709fe12fc2fd4977954e25dc5544abd862e2082550c57d0b9525de05b844912ee2a8255dca370e3a0c7c24985ca95432aec2338aa0957721b416f881e9573112455b89df0f8d2ade131844913be1ebc141832106d21a3449a8a370f7e119c3e04ab5901a0c5c4164ab3802e00543884ab1862e1fca557c1c913ed2aae5558875062e209a556c11512be278a555caa712d22aa63d583170f612a9e4238317101d294633b86a7086925a605b896912ef03c4528861b022a01544bb4a5181e215ec14189350d8e28dc4f182bb0e3a0c7c0f28493154e15f45284aa78b9620a416f887692d325a42d08aa315412a960ee81bb04292a8e2a084bc9543208416f886e92d316044b4460f87c6183c1d4493992721e1422c87f89273098c550878b12721e8a550c459109a2a660c484590e4a256c4564a178afe160446e49df816e0624302c60506421fc4426826300aa0dc450b81188c0b0dac346868f0d2224d433d861f022604640248055009e21e444f87f9109a22341418a3d03ba06ec11282b70a8e18124a3c7850f16098c49cc28306420da43468935142222764ac87a09133))) (q (q (ReplayFast.packedGroup 6 0x8c0a1845b10b214442cd83050e46203c4a281cd14010c1618b831b108e1fc43d78263031224c20a1c45b028615a42cb872312322514182851115ee208c58683170c9621c2182c45b0ad2165c3918919060a02f405b8b0d163a1eaa182c45b0ad2165c391894512320cec57b8b1d0f561fb418288228677116c2b485970e46246418b8b0d0c9615143f9430588b615a42cb87230bee169c38b87191226120c5818ab50e560cec3338659039201145148393072e0c1234cc04f030e0462182c1c90ad2169c39585b90cf62a7426b8add0609151622d85690b2e1c8c48c864b0b4e1c5c38c891309062c0c2fb8ab50e560cec2dc86670cb219ec43881c9008a28a454e84d715ba0e4c1cb83058aaa154c26186a90e7a181c0938339060906ee45f8017001a2afa0a1c143017a02dc0dd851110460c6c3e141bb817602ac05b80bd08b6166c39187191232193433385450e8e204c40c87ab063220443f68aff159a098c19281ba8a8b2abc1ec41438a8a142c288814308b6208c13e86b30ada23bc475853112dd15160a185448baf15b44f7454588b6166c391894515ee1c64107c6671226208c3f681c9008a205a0a1c31706362c8c28887c310e21444402851508b60624592837113b22774346868f0d22152c2a285490ada0ddc33d86531226187c2418b0508260464024820f07321a6411d82370286089c17f85d7063e22e446489d711692c96131880496470c5c22d859b0e461c6448c89130cce2c8c3f98871039201144324b23955e06245178371063e0c8413187ef1643202c4018589163f172c2508ac0955f0c6c3e48b09159a0c7c4dd8aae963b0c644088b0b0fd906ee498818d021a181c10c81bb0bb12c6e50081c50fe12c660df84d6962f09fc14081cb0bba1a4a58ac04f031a0462589c27d05fd2c4658286dc961f084c00f8216961b2c241ec8b0b864e2b3220cc0330062045a1ecc31706361ec21ebc3d907ae1062584c31b0f512c1e1c183850ac91cf635a85d70bc61a64144873d07312c1620983db08291b762ef86dd09211b5e57c85f50c161b5c370849907f2266420983db0921120e1fd8129091a2be42414b0386f60ddc20a4b01830a0c941b54aff84c20c8c1b4433b8b4e2bc419d811295fb06140b2811295f30fec23d841295ef02f45254af587f20ff44fac9f501f10cee2d3816506752bc60ae815f0b79064654081908b730f9c1f285b8958b0dec1be85fa8047008c3e887830fd22bc43e7828315ea0c8457b87eb15f20c6c3d38ac5145e1a3449a8a370fc2274c3f14af78f9e0c843c185750b4e2be457d8ac5145e1a3439585bd09262bda57dc31b0f4d2bbe3ee8aee95f30d7c1774af58fa21f7c57887cf05061e0c3e983170f9a2bd405e87eb0afa0a8c33189350d8e2aec3f086d10fc52bd62d383370aea1f7c14187830f9a02f415187f70cc61cac2de849315ea2bde25b87e295eb1f8c07884670fc12bc63e88af1059a1f32561c449082a0fe45614af18b061f7c3c180bd149619a449487d915e225642d087e70a0228ac3f24af3864e16f2578c7df0f0602f43ec8459149619ac36187e308ce1f841fc8415071a1f92577c00d002e005436c4aed84061362574c0bd039a0112554c63d03dd008e011885d15522ba2575c26310112ba641387a311aa02f413e82a3101207144768669125219ac36180bd008a22b219dc33b0b792aa63d188d5062e0c6c43a88090f8e098c0c483710d22187c05b8a25115924f62b988de8413048c249848a8047082401188390b060b3449e82d310d524f6429881d04fa234449e81cd130a0a8249ec8b30ffe2b3418f832711ae233c2e584a10e530034394464b864e28ba011c209127a192c0118aa895cf136437a86f3128a1b0c152855714412aa605e8ad3038a280433586690d8624a457382d3155220fa04dc1c5140219a432b866b15ba08ec11b806100be026a573c1c5140219a4494866b0d8602f44388aa9808a2aa2572c23b046e018c11385d70c01039e0ed80e50589026e05e827d044a088c11386b10d6a17742f283fd024e039c04d4ad38fe60b4c3f74aa990ca0b4c41945e790d22aa2088c86f08ce21b2011c0bd0bce29f4500866b0cd21b0c494802304c620143fc804588b20a7a011c0bd14fa280447f868f0cd217c428080450432084c1b48185031a062402a8111063e093401183271099008e53e8a010cd217c4280821900aa29f450086690cae17c433586c3115e2b4c4eb802295c728043328a248bcf02f42f382630fe229f43f788051496160c33586690b421b0c4948449053e1fe2564c00d1591179e05e8045030a06340c485e710b20734500884d0cd201542898adf8be208622f3c0bd149619ac33488ff0d8617c432b868f06d20c7c193832315c22b4c2f38ade95c315f42c1884495bf29f42d084490046015456f821894fb071453e4adf8a1a144c47589b911dd2b4e40188e3114e071402a851304312b3e33586c314412ad60198031022901160228859039a26fa301c6490431008e3ad88a5113e1fe430383f9038a08ec3018a2100460f740314045808a292a34fc69f0eb20e9415284e7156718dc33446b9838a26fa349c32f066217ba325c209127a2ad4407880d0c960b4c408464b8b062acc41187ed04c6072440f83f9089e204c3a3881700aa144c1c682190c8a) (ReplayFast.packedGroup 6 0x21541d5845114ba05dc28c81cd0fa12eb62a385550a22073450285949757143c4264b3d909a0fc42a385550de621742878bab0892114422b885510a6215c20084b5083a12940528b3d10bd2eae379885d0a1e151c2aa8b7902ed2ea60e181d70eb217645d3c0ad05452e96150855509b12e7e379885d0b3215ac2b6885b173e21525d1c1c30bb92e860e684dc973f162c379885d13f6217c356885682fb14c42c285c702fa17225cec56b0a1616525cdca1103ca15542744b99953a2e5e4818598972b06a41504b938802118c20e4b9183c207744964b8f840a04525c6c38708352e2e2bc80f108a60e8c5c584350aae154c15d8b3709d52e2e2bc86cf0d9619e431b82bb0aaa13aa4dcc57d0a2e095227ec4a5087a10fc20480ff02f2172a12ac5311372297427e84cd04aa07f25c4c55708692e1e20084630b022e16300841c970715e407883a314c52e0605580bb0bb12dfe05385dc96fb1294233843e96f703542114b7983a61fc2352c4d50d4a0eda5bbc57903ca281c1d984ea842f124c10b4b75816a062451aca3505512dce30385ef0bb21d6405482a2933f267c1504ae7871a2b9a023c04705512dc628d84fc96df23fc1544b6d8dfa10da5b5c57f0b412da62008b348de71bcc42b4b6792c21cb2300c443087a05ec04e80fe80c717d4300806296bf168c5af4b6587f210c25b1c3b709ce24ec3514b618802106a5afc5a512b92d6e2a984e6963724ec2734ae3817a2b8a4fbc1cd13ed2b3e28284c1159d0e661cc8ae98bc61a6a47ec27b11f92b3e36486cb0cce18c431b84d9077a08142754aa78862244c36446f3954e214c37982eb05d20b7c3c587d1101e2c6c33586690d8624a44268ae910b12a9e2368aa70b421bcc1ba8aa2954f1bcc3f8835f154e0ba43e881c505a620ac175878b04f615742b3857f0b02255c42d8855014a07940788a0f85521f5c15d46f3908e283c59288550de6214c23685a10aba159c2be85830afe255c42f882b10b60294157832d101e1fdc13d80f105461e2c33182ed126a28443e846f3941e1bcc42d857f0b422134239878b164a21544238acf10b11bce5078b2510aa213442c85050de52d6605e87f68de7112c1d1857707f213041c686c109aa1bac37986c70c7210d421883b7077a124c1f88107096a11cc3c54a0f96c2214c42c88470fe2283c37a894516b2203c17182cd0fa220ac0e4826314a62d6a5acc1d3054228045af4a0f96b21fc428084dd141e072440782e30fa12d864288b63055e2d825b1c59f063a2a8c428815516c3255c201888c95cf02f45734b5f8f1609ec16c882a82e305c42584927924e044a5aec5fb0cc52b3e225838d07f22b3c3d780b70312265c36285f7144a044c3e880f105ae20aa567c31b101e1fc40e98ace96b7145c42d4b59871a21325abc0f1017a2d12567cacf14012d5606780e110952d4e219899102252d462be85648dfb1a9c37e4b4f8d220d9a10bc2170b8d1bb63768370969b2494151425184aa095c2e441b384a206ca5a0c0b90042046430e88ff12260a940138a208043007c0108b40963b28dc58e871c969715d40618b44836706cc1164b498b42145c1d64b47809624b25a2c32d0fed2d0e13d832d0571170647f89130b812b9e0e68ae70aaa154c5a0c04705492cfe249817f096d2b9e0e68ae6967b17444e0c9c105452cee06a841c9673079450884ed166f18dc33a4b3588362cce20e802d073d2cc625084b6809301240598118965f02d41514b2d8aa216ea595c0ef01d624b2594c285050e1762593c1c914a52a962528942842f149c27341c780aa14342bc81e5140e2a9415d8217038e099451e4b258b02119c2d04b23882a249c08a4a25816e06245124b1d8d4e19da4cbc44f132d29c62278a70963315a44574b0d863e173257dc3fd0829197e2618aca82b3197c2de40db864a05641b540cb81b6032c38a4abf849e0914109415982b20bfa557c4c309a9286e1418a1a860b0a0c076830494671ac426285dc9417098419783688c9f193c30346618b1a13340fc84f684db198413649dd84d206341b849d388ba228a18ac3150f510a46148870e92df0dec1bb84109297282c3a54729898a2c6235ecab516062572241c8bd111e1dc44ae40238046050c3e887290fbe1e0c35e87cd04fa02f422d87dd0e821acc2b4856d0ade15ac3f587e10f9e1f9c29884830fc524c61a489d68d7b116c18b87d312621af44fd49318fd61f94281873d95de1f9c29885850b8e12843f147298fbe1e0c22d859b0d7b1c8c48c89450d7a1f4c18b8af70f991af657b87cd0d7a192c57d46bd8fd60c6c3d38aef145e0c7c19087e30f9e12842c485ca8a8b06342f740e781ce045a241c4a50a7a29a42e6433b8092073c10c43358a9e16a42d58b050d69039e0738216860b0cd415c41438046050c42983050a222342182c799060a1c8c48c89450676207450a87fe86770c5c18d886b0ffe252c3de43059426228a0a4c8b30e51050e011814306761e2c0a485690b2a1c8c48c8945060a1e1c50a8784860b0c5c3c68b0b0f0905263d2830502920cee288879e8293166c39189450f3e05243c3827d15120a82182c44914fe274c35e4149862e0c6c3c687850f0207240a486f50e460c120a4c2630f3a246432c8acd06e208ec18f81450292275c519879a860b135c2a385948287)) (q (ReplayFast.packedGroup 6 0x44a602c573103d300e33389f6980315542a382b68d3f15c426082190676013c34f869297ff02f43d14aa995521a4a502cb2f04f628125fec90313512fee13d8a3697c703c45f149bf816a06244df4bf988d60eaa5fbc33711212fd605f875897e721241524bf192522a720e8c1d10eb12fbe1c68457146526b64d6872285230a3c1484bed80de1c1a07cc60b0c3203e25f5c8ef065a20fa5f1c055022d06f60e581bd0bb91d462c284f909ea13344d3875103f92f862608b9715952f7e2528469096d2a06540818e97b7257c15c4b4f8c8e2d3a5ecc31f0b952f5e4f58a10912b144c44a4b8588022e125dbc1cd098209ec2bc81e5057619c433a86670be218dc5bbcb7709b12ace2838ab2968715d45a14ab3898215e40f28a3b156613aa098c13109152bd600e85a095c30dec57a49838ada260a1d7c3af15c12e6e2008bb6972300f401f84f897070fac1f784f88daf0f9436b4b778a1a2dda5b6c45316d92dc601a8b9096b715e45cd4b2b80662caa59cc57916712d162ba8b44969315dc5ad42558b0a095257ac03315e9050e1008142910b1cfc4424b2f8ade165257ec44b17052b8601f8b48945709f45974a0f8a0a28aa446c57f16e1217628b85ec8baf11342eb460f806e183a2acc46f17ad03f62c780fc862b0c543f640cb81be032a290c85111190ebe01f83ae875b00fc1d644298de62172010c8cb001a2f6200ec57d17be235c00e8021017a2f8a010c57d004221dc29087eb08522f7c46b858111c20074570857f11e6156416d88288ab3113c13d82a50cc61b1c5c188ae8a4315f45708bdb003900862be8ae10afe23cc2c088e1003a2f8401044c984f602f4507402195c20074214857d17be235c2c088e1089e03c41fc857f11e623242b387eb05c620a413d80bd054a198c33589350d8e188415d871d1706044c08a8afd03d2021c010805a898f28dc33c8558885315f42148829098e0b8c3f544c78afa23bc2be81c9101510a600e857d17be235c570858111c215fc47988c90ace10a42638a3911dd131e05e827b089e03c41fc8b231442007c35d86c5126a1b1c2fb8a3705761c745c1811303d2059c043805a885315f4214401d8afa2fac4148bed0fd60074214c1cd11dd00762be857f11e62fb43f5801d0a1a22ba00ec57d0afe23cc5708bed0fd607945ef88d717d620a413d858111c20fe4464877d1136159c5f782a10cc619a449a893b0be2284415d8215048603d407980890bde179438485210992131c2ee852f003a13b421480208a4324ec2fd84e90a4214ba5f7c57d0afe23cc5708bed0fd60794109864511fe2b842be8beb123e20a2355c6ab077d2fb62be82ed0f492fae2be82e50f492fa6334892917a52f7e2be8bdf11d12f9e190836a8c9319245044bdf8afa2f7c5f1cbe310512f965f087ea97c715f42c088e10afe23cc57082e305ca1fac3d28be1915e2e2e0f28b8a97bf11b42be857f11e623bc457850509822f7c0e9880a97bf15743164bdd8722075c26c4bdb8afe23cc0f2858111c222bc5c5c50d171529362298a4d02252f664658017002a1b8a5ebc55d16752f5646a840111bd2f4e260850509ad2d6e363893b16b610d25e8c0dd0e210eae01f83aa979f12fc0ed84fa979b13340f984f688130e7c21040fd881203f422346238a0a13043114bcb8f3211b43ce4bc986a217225e3c40b0ac92db62bc83a301e22db42734bc58876171a0b9c0a102e52f0e2b8832f0a5616ea5e0c4d10bf52efe1cb805a977b107420d80cf06fd2eee188831710ba0c9c43a417382e604025dcc0b9009604625dbc46108392b9e22c851315cd2b2606180b50f311eee3dd8ac882b315a44fd832d02b12ed62008461166912064638480923b0f4c38183810076161c48e40ff87aa005400b838307021c0c2528587088e10f423480fe971f005c5c74bb1802a00340714baf838a1e1440387f9100207945c54bab84f615bc0bb4b8f802a00341ea829b160d2de65c782ba946710542a984d49093152c2aa88490b310ea61d4885693fb130c519493181f6163c232895287530ea442389fd16f224c4379885d175616623a8c5850ea12eae379885d10a222345d581a1175d2eae22486f310ba12dc24f884d08a221525bcc6f3175621724fec9fd16f21e2a4fec3a9108e0b9c4fe4b79816a2de45d949fd8752211c379885d0fa214440e689fd0f1602d442b8931176216645d9c723128a0aa25d8c6f310ba27f45d7c78b08ba2132498c6f310ba15b42b7856910aa20ac498885e93fb27f43e84b9f84262cf64da859893fb1bcc42e884d13fa214c1d4884710ae11bc5b4885508a229dc168882a93fb073428880c3071a115c2f448499206135a3a8c53706961722378c68f0d2223fc38d82a30a96165a2fec0890d110ea61d486f310ba21342878b790bfa1124228845710aa214c34ec4010c5b107420d80a5070e1bc22fecb790de62174426850f07522e7c3918719128a199c15484d9014a030c05a838710a61e2c42b846f0845134e31e85ee8783052c0a7847d02590eee122824109d10ea6379885d0e9e212425f85550a8e1304262885b167a21342878751175a165439187211232251431c82a3054202b405a80bf09a6176434e85fd0752015c0c5862c87530f041dd845107511d46379885d109a143c3a885d110ae217c298858513fa) (ReplayFast.packedGroup 6 0x299451687ea94cb0b5c42285790af623cc470851b164928b641b88e91016152c49186691252299446b88ef106e28b2532c54708da2bd42808a53959623ba516cae7115d01de03b8bb081ff01dc07f49c780ee2e3a006c0770019005603b8014802f01dc00b49a380ee29a21a9c07706a525e603b89c684df01dc137470d80ee1c32040c077010123e603b88f892b72894457490d905a15e443948cb880e122a41bc569106e232c45684590a92152c44c866b0d861ff447648cb8ad220dc2b988df11aa232c2308bd51669232e2b4883711cd00b620d802d083920de41b8575119615cc41d8467107920de46588370ae6243423382d70fc1243616b890c925b1b0c3fe490d906e1f8a465c8370ae615d42b888cb108220ec3e7851b164a15d441e88cb906e15c44ac88c385ae1f9a45bc459114d20de41b856911da0a744f28573116e10345ea88df115a144c448846111cd22462a3854b083610740528387134520de45b88910ae615d42b88567121a20dc28b88c2906f20dc43648c39196230a486c84105a621ca465c4630b41231e2038130916f22dc44885730ae2231c439886d15b22562463c5710aea15cc45b88c711860b4c28b8b251079231e169884091870b4c41d48b78ad223542b4886911d922462b88891116e23ac2b88573116e230c47288dd164a140423385470a9607341528669125213641c38b6111a62b9c4ad48c3814a02f442848b792b222dc45fc46708c6233c45dc8a715ce238a45bc57311b211b4459c8cd114a2b9c46d48a1945a1362448c35f0402040c43fc29d05e921a657388ac90a323745c988d2906f118c4ac481b864e0daa3fec38d14411f7605480b90bc51e5e0788b588ccb0e8c21844fd835224b2269c1cd17e511165fa82a887df134c0f741b1898a06c21f6c1150cca28ea1f5c17f00450fa6072843687bf2a5c50043d19702181a132c71b0b29086e0e282a883fb098c50441b783ca0ad2050c28317ed01de0508077043622fc0db88690ffa072446388bf11760994131850107d20fb40fe87971142096c459846f096907f6132850103fa22cc12d88a084cb159c2b48c1683fb0fa41f684b50892118445088b700aa15b459e8894836f22fc050850100ee231c10d887f07be0f441f483ed158207240fe81b7119615a4450825b116622ec60c8bb50f7622dc25a84b908a211bc0bf85990f2e1c8c38c80550bee19343338895022e0124394825d04ca2caa0fec8bf039214044638837117622842b788bf04b622cc5da81fd116e188422887210b31096e22b838d151e166210ec58709f907f61f483ed096a12e4230846f089205fc45b8be30f2d06de1f683ef0439028603b88c70436028445f851107d20fbc2a1825b0ffa07240fe88c30ad62a7433387190b3206dc45d41fd917e144410083eb07de1d445c188cb03b615a445d8b9f036f0fa41f684490969028610d8201185901f638d859680ef0f440dd821b036e1ff403b85010a2e22840fe82cd00f901fe3338a0e80fb160c46181c90b22080440d89f70dea24644a2864d142a10a403e831f068a21a4131821906ce01540bf88bb0f2e11cc222407d85260f4403f807d06160c4c09b80a1002607fc16241fd8a2e20dc46187fd0fba07f416f826310d11f7640d827784f6306a0fec837164e1ff203bc7fd0392080403f807707d20fbc2a1825b04ee0b4c41b81fd14a6230a0fec3eb00fe0fbc2bf84f5170613340fe45cf839a0852110c90d145508761a485cc84371f74110821d04362992117c27b065a2242110c7fd184a230c1e881bb044221442e78bf1106e25e446382e3045d2fc64288c2511860b24117c22f1035279e5f88668936f140c61349798a062144434807f00fa0fb41f782b105060c841ad85cd1196169c2e88b2f0e2e1c8c38c867b1232199c17e896b86d208c454e465583122902117c4c103a608bc60e84d68b9f309446183e907de25ac28088510b9e0b6c40d45cf898209f40e9830793ce135a117c50511410886187831110d2206c0e98221106e247c334892917a62282110c3ed07de173c16b88cb118e15c42818a9d0ba226da0dbc3d100fe0fa41f78221158206ec117822d036606dc61189790fba30ac4b58a6510d2096c11083ed07de0c44183881b0b9a074c46582370ba21954463890705ae30a2615c3ed07de1474463830f060e21a42e685d1119530a648f883692f30fac1f7897911862e0c27f85170b0a231c46585d1061e21a2611cc230fba07246148b83118630ac37a86670c9a1c646168a6504b62e7446382d3141220da616c07f00ee0fa41f782770a8530ae3ee807f00ee2a744fb88c71036299416f827698531f7461488c312f30c3c1888869103627dc4bc8c20985314041f583ef09fe145c2b388c70b2a1c643338acb06222eb440d4c239846230c612c5191705308e61285010a3a231c611856b03a6309e4db8a9c984b30944638a6505ae096c41b82e31036074c48f898f046d30962b585030b2a1c643338a9d03a6308e188881a9843098c0e28236983f07344fb8c1d9256248260dc1cd13ce27da60cc19d0971305e1f783ed0b8e232a60ac46d15e9304e23383aa9823208c3e68511104d303e0b18112981b234405e879e9817261448d496792ce282215ec8eb039a209215ac2bd0a960ad2604c7df11a2144446a4c078cca)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac2b385ed0a0230bc0e689e9070e0e3461a840112a6046c20f4a6994d220ca07fc00d01fd30b62a48357127220dc2358958906f2ec41d589b886af0d5c6168091106d311e2528469075a10fa616c357053a1fa44f28c2d11d907e60fc84fa86af15241ab8c4708ce0ebc1604c478122313416c8c46989b1524625c51707562e3a624c31f0a4e124c2e64c478f3615dc3d04c3d839a30ae1c689e98a8e152c4f445498a9230ac47a8575108530ae52d8c2b14b3194452c4a5b94b615c42ba8840985723a42ba883c94b329642ba857310752b5e3d285750f111526048854905ae20de16a87a28d5b02443ce45498a921fa4356829d0a9623b44f282a10cd224a441b88d5115a19862a38660906f23d42b988df18522242356c54911cd198628989688a930d5c04885470a960b643d285730f362c943c985010f3e2a2444882a10f3219a41c68ad6895f12bc2b8857311b90d5e04882d90f3902462a4854b0d5a30ac2b588eb0122234c44c866b0d861ff445540918d5a024441b83570cc209cc252856708c20eb44a14c2b86ae23b43568091106e19841398103053a15242a5815511aa226433586c30ffa22b260bc7010901274e22d89d297ef0eac27f48698a3230aa356c0910ace2fdc60b86ad187a21a260bcc1717ed30fe1c688ac982f0d5c04885670a62171c250848097a303345e84bf7906e15242a58bf711ae226433586c3115e1ff44774bf7906e0d5c47a856d11c22ed40484661944623d2256ca3111e909ce139856b0ada2372139c8df0aee23c2048cc170ad623942b7883d10d22fdc61e85190a622e4414e856703ee198425685c704e612ac2a18091001a076410f4c3d8a3214c453c81f7075613e243fc35105260b12434c357106e21fc43487e90fd615b42b787e10f9e0d244eb8c3c90d330f443f8c4710d215bc081829d187e05544eb8349107e20e45738832987f15b42b58c3f11b921a61ab8103053a23b462488df02aa21a2624c3570aee15ec4788c3b1085311e61e8357106e23d4477856d039a14444708a2d112310042308890988b003400a80170e05310e00a800d002e0062620c5150a2222a261fcc3b14f130f65fb8c170ade15ac43f88e5107a30ee1a489ba9873005400b800d0df525b648184d8921714c44b64155894a10042308b9b121600b425b809d02aa038a619c09d01c521a643488d4985b151c2a582a10cd224a426b8c298a2622b2612c0170da530761498564982f0d5c473487f82060d5c43f4bf7906e23a25c9cc330fcd2cf601d803f088512b64d185cb0b9212b4572c535010128b645787eb11de2b9c46b492d924a1ff245dc92d119d12be479857711c10d5e2a58357113219ac36184af05ae28b408185491176167c28d8c2f075a1ff459e8a698af222aa45dc4af05ae152c1ab88990cd61b0c2a488bb164a229c496c7fd11c522ee2a48c170ffa2e4a1abc4af05ae0d5c41c8c350af6146c49644af82060a74534859f095e0bbc1af88bb1876309245dcae502060a7425782ef06be29a42cf8bf7164a22ea5fbcc1715ce30a25f8c8e50af220f2572c4af14d2167c1ab88390af624b661c88cc895f29a422483570a92152c25787df0fca2264335892d0fb112be2578a6917ee2b942338bf095cb22ec5fb48bf95ce229a257c3570a92152c60e82d3187a30b4534859f145a12bc6098b8e895f15242a58c3d017a29a422488990cd219ac3108b150d8628845828b030cae28b42c8829d0ace238c45c81cd072e22fc4dd853102fa171c1a88803122a12bc2148263027611e45724c3d86ae29a42cf8a2d171e304c4674c3b964a1f8a61ccb25119d30de29884f6986b20e42bc88d2985b21c4611cae710c929a61ab85490a9629a460ec7df113219ac36187e50fb21ff622c87fc97e330745738bf094d320dc57a8517145a152c5fb88990cd224a428085470ace29a429c85c714ca12ac26b81ba97ef0d5c2a588d11836234a534c54717e2073426b42c1894a275c160843e86af20dc081856706ae2fdc16b82e9105a15e42bd886d08c629a25fbc357145a152c5fb859f08c60eac6118c25185a01546148513039a0a8433485f1042a076c615c53109f12fde1ab8c2b17ee1f4c3f382d3186715e43e74bf798560d5c6168401106e2bd42808a2d0206151c2a5856717ee30bc0e682a10cd224a426c8387083e30c61d6860097ef159c5fb8c2c985f23ac2bc883e985b30b41698bb1952e2ec2616c86d0aee21ca615c8370a2e2bd2614c87105a62e4a613c86f05a620f2612c7d30fc20b4c2bd87ce984721941698c16983b22ac2bb88a4951f22ac22988dc86af28b441b810306ae0b5c5474c19876a135a60bc8330af622925c9c83f0af6236a547c567151d0d5e1af8a2d02060a741778b9306ad2fd65c187d90a0a1f9a5c1c5130a0e22aa1abca2d106e0d7c081829d05de159c57a895917060eb42e485c705820d5c4a98bf50942150425e83d511f224525fbc3ad1706254c16085c897eb23942bb88d897e3236c2bb88ea97c7100c5774a978af22a5a5d8c8410af623725c9c59f08c611b41d588d90aee23945c7c9bb0a620afc27c4b838a722bd2547ca8f15ea146c1d68b3d0af215ec5344b3d907a210410e8a978aee20ea547c46308da23642bd883c94d32bd428d83ad170a2372532ca6f14fa1f2a516c83711d2) (ReplayFast.packedGroup 6 0x7c5b943db8eb20a821bdc37b06ee220c510878e81b70f6c26e4095804a1cb404a80da817f02fc47449a181622d3457d49679342247a27ec05316e108be4b38a1081b70da41b5855b011a090427e40bf83c2317c0f082ed11ce036c41e886f150a229c11788570b4e2e8c05f886f11ce174454280db107a0cb43b688b9020604ec4e888d911ee200c2cb81590e46125c48c8bde845f229c473886f01b620f418980bf8f8202fc28788e2817f174413d832d165e281438b8723126a24644a2872d045e0da41b582a3012a06a41208183011a02fc4404ba38ba209ec196844908ca165c46c87170e4624d448c89450e5a08bc07980f50d660da41b5891f004a09040468ba2950b078417681e118be2a144734c5d86d6056c5ef4a8581b620f413d88cf10de1744196876d1172040c54285970e2e24d43968c5d045d183649a860c98bf0b844104c5d8b2e1c8c48c836906d61acc120808d02b6030c5404b3396662d825d4c6070bde2ea42224c53835207b2600c0b118a52bee0588afa885f0f9c1f285be83c310bc43787e301b620f419681e112b22394600827b14f619c447f8923100510be06d87e310de239c2e888890b2a1c8c48c8803107a0cb456642858ba20cb42858b9d0e2e1c8c217864d0509316e101884898b30fe41fe80f698af25644124c5586361fb2629c3fd14a92a6e0f28a9a98a309041228b2d056d30f60618bd798160daa146c1cf1879078606d81e108e220f43f188e7114e145443788e70ba21124146859a8c33079431141e183c2112446787c10c3211ac46c83f917ae3006172882097af229c3f188cf0186011c471436f84d2062c1b7428d8e460cb41464bcf8186246a5adc033006a0ad2587cacd161100ae015839e83c304ec06d810311721db441e87e310de0cb430c846b05ca236445388211006098c0e2891f0cc619a448389350be21a44396855b06ce03d40f08a8100a62254471461981b6186441e460d8506169c0508bcf0c1910be49d893503ca142c5eb81b7180210ba30cc86f08920cb43f1886f11ce17442cb8723051b24645668802850f0a342b24285927624d419681e514222f5c0db8b5b050a0a1c0b2852b01ee185430c8b0f0bb1313e00a8c4d801a1b4a623c2b7057203cc5b84c3d872e136261dc805071a1fe25ebc9350e562f5a5fec32d064e20aa5eeca1d071a2ff24d4c38d13512c3e3058269161d03161548bdd04fe0a0406240db81b623a261ac1d305511c7e318871e985f27bc61740db85aa036a617c4370746228a58cc27d1631036e16c80da985b0fdc21840db8596239c410886f0ba21f8c06d85950a2a229a06dc86f11ce17443f1876d111622e408187170e4619ec48c8945174e036c42b83130f811226244840a985724644a28ba7906e06f60de8281174d20de505876906d620dc1b84c058c2219fa068c0d11035276e37c838d13b52f7e1b58369011a097c5404ba3835222025c9c5d90c7607aa5c2c3a307791c9e1c187268baf175c5aeca670b2d2bce2d38af296332d744904acf871a2b3a57fc36906d609a454049e9810e2a0206dc5a704fa206c57f80db15020c9c046836893931f144c2c3a30f6d24f60198037086d224613183708c9f0ea442c422b8c9e08aa41bc2690d251da60c1818b0bdd06f60de8444815b0a0405686b28d73023454046ad801e001c00c43a787c60e9a330c033006e298c3b44445888a0a822b9cbad09ad031e06a80c68a970e042234047839a0e3402340d1930a2482063c0c701a21c522a4c2630d710d3e2c681fb069e0b120fcc4cd03f1151e06f89ce8a6f22bc2b988a489e3033c0708b0686af24f447a430781223014414409181220d5c2c8856b0ade0c1c1398a230f42210407d8c4711c90c1e1ab84f10a6e0c1c4858a78860f13c429b890b060e0d5c2b6809105aa1e6a183c537060e13c41ab856d12161f8202bc3bd0116015a29bc3570ade20f435682d5060e1f8a27ac00d002e2e8a183c4f10a6e242c29b830701221e744718465119e13d44534537860e0d5c2b680910f36152423788cd114a236c27ac3570a2a30f2183c66109ea13c42b38307094a171c29b854700762f7a2a3c4a5087e00fc5ef430786ae15b42a3854b11b614440e683068cc319841ab82011112238c0e689e9071a229a330c54906ae08042a3888911c6233c0e6869c87df00d41f7454993920d5a27ac09106ae15b43cd84f112161ab2278c3570ad202443d28a3105aa1fac1ab856911de073428884f10ada238444888d718562c62278c3570ad223a21abc09106ae13c43d1854911e215e427a45498cc213c42b380910f461524421857b185e237a330c3571876152227ac2d1108513c61ab82eb012213c41698c2c89e30bac04882d30f120ba45448783106e1e7c27a8793172613c43cc86610dea251451d8ac913bf0c643c044f18b3e0b4c2b38b8509e2277a5c9c091172520de04882d3106d13d604882eb05a62b5a20fc5c7087613d21abc41f06ae210c2bd88df0af223c404887a30a92159c617c8e7094a1dec2e3853717bf1c345ef49398956171a20fc3570122107c49c82ed185b1e242bc87a09273107c1ab82ed1272024428d8b92974700543894b93964a1e72534c75b10f2227c4548ba30bdd24e604882ed106f1e242bd879a883f0d5c2a48939106e30b453483ad1726)) (q (ReplayFast.packedGroup 6 0x136c0e988008c2702f422c883b144e1b144a28a0103a61fba306ca7f008a147459282d70ca20eac176840d0c521e84306832d04f615fc1fc86bd01861e0418986f30f0a169c0e98c011632198c25f89350c2613ea35ec44b12362494513421194fe011428e8b2505ae0bb419d8211098214141c686bd08b202f42e086710d921984360832d04f62bf45ac8967056e268445a888703ae070c0f485dd147a15140288a4e8d83141426086c110751af61c6850509821e244b3869f83a61e12328c04505da084610887928c530bb43c4460d91ba285c3cd851b08e61682219c3130f7d0cee53f804508660bb428e82d7164a0b8c3c388130e8e203440f8459065a03c41fc85b10f560c4c37985a70506278c19d8b1d0ce2131424a84970cfa244c17f8a27012e02ec2ed45b188b2062405b8927144d10ce171881686770a0c263422985da0b8c3c3421190662d5c45241ef830a31b2095c27b113101262258a26808b011453f87e5009204ac3e680bd03de19ac33486c312521f6422c838d144e1f845928501146507be5328a008257012402287e506221f64379831b0f4e04ac16689590f9e1f9c5fa87cb098202dc0c48327071a00a403f868f0ce20d9c18280a113c6099c12f81e701d22212095c04514fe0c6c3d380490fb21f9423387e1071a11640c480b715861b142fb811301e20b343e74049808a29fc3c182d90f9e11cc3f289590fce13043ec8bf5071a0b943e68a6512cd01160f780450c1a084437980490ff229fc45481cd1402198c33d85a7064e09f417e82ff128a1d6c44f80bd081a0ff41118185031a179430586e50dbe18a40958b19098222ac1d3895918f6119c459404994fe011430681ef1152073450086630cf6084437985a7064e09f417e82ff0cd61b0c310875b10f2227c05e8189024e04a4092898704c209a4303833b12b2112437b8049091e176411486bc8677307c455421183de183418987b703121fe40f78a7f0c1a011445481cd140219a42f8866b0c42198c363875b017a103413183fd0a920cbc19885b30b62084426f89590892119c58a88b3074e2d92108c32f039a1d6c43c889f017a22ac5fa833b0432084c34f804f03be0fe42278b2b086507be3068a7f008a02f402a845915ce103432886f304fa293c0bf81030312008c1b285a7064e2bdc331867b05fa0bfc33485f1031a061445e877114ca201456f82110446089411385010a1a15143058b250c7a132c31488b303de04ac263465186261f0c5328b74808b183453f8045102e0c443798327062219443794a19802a0034612465186361edc3fc818904c60d9c3468935059a20cc14186551422229432888aa808b29fc02288230fda0e34289805504c6072444a86450cce1372101c38d0a26116418987ab016e289430e89130cce28ca022c3110de60c9c1018a1905060c9c1c680450a26015418d8b0904c6323444a87c50c86256449a8467146e1efa101c20314330c6c3e18805031228941318a1884070c6c10182cd0f59080e1c6851308b202dc512861d1226199c51481c9059a1fba022c32d031202dc512861b0c3a187c49a89130cce1a44050804504060d9a306ca7f0c1a322c23982d912b2320441988a911560cb43ebca7b0fae23f2640cc9111d62104289838d190223f2648cc91065a29ec33888ff14ca247a648c50d107e07341c684c109b21bd44a282a91242030c3798c8f86261eb2645c60d0f2610343cf8a890a260e346008c818cd224a45d04c01855224845648c8b0de518363068a7f08e6256460082e5104930066008c8111521fe4593c263164d320664082e510453206286838d191a0b943f64c0185b20b94406460d94fe1e1c188878b06361e043c2826318021e4c3ca878f0f3e144c1c68c810f12072464687a10afe256428b8c1308ce1e6c1fc82830c1a0d9c0c5818309ba1bac37a89350cb2311c02f823a8c1b1a34306868e991b130413181c911422822645c3130f01322618987aa95bf01545008ae30cd20d9456f4c879716207a642cb8b107d320e0af8a8099030b3416c87868a8b06142a24c7b8d9e1b141fc844f08622c1424a8c7a962f246458b4c7f85fa06b40f64c7d86ee0df426a4c7b892229c424c43df87be226263cc0270eb12c5e4a289dd11322c5c5004ad182b60252014c05f03aa012c0148ad098ef23c428288ec86db062c1b64c758b4e31ce188842886db099c1b64a8b88d22a2a638c4570b2531ae1fc844b0cc90c2e04f830a98d313042838aca88270fe4226841294ff16b4206835f1176208463587e314fe174417188e694ff16b41af840d1176208405f879d063631ac3f18c6918e21a4438d82e311ce29fc2cb4c7195560daa635c35f0b5a02fc3ce840d11762084635880304c60c6c3e08aab06ce1a4430f8c6f944a229a636c18d0c0d31ae1af85ad081a22ec4108c69864e319e188885681f300cc07c4b1180aa145410c4a3f859a20f2031cb11147d006e00d806298cb0df41bb84db111d318e131889498c30cb462fc2cd0f11300619383110f152e8e18987b09177233c05f88bb100526f61c684da87fb098c0e289bd06cd04ae1fd83fd025522ee3ce80bd11c6074c1548669125219ac36188ba917f22fc3f148bb91c6074c45388bb071a2d362a984da950b18ac02e814a83a322640e88a00940b0a0460049d18112) (ReplayFast.packedGroup 6 0x1342d6835f05b220fc5f581bd14f619c447f8a7d03760aa4052899c809b051417681e1028a049c14685ad06be06f41ab82d9009a25643f3404d86be16b40de81cd0122017c2148bfd0b4e09f44908663126a19ec4a582ff05fa2564420855b0e5a02640b08b8303ba07344908663126a024450d8959118219a42f8827d158a0e54261811b04320134455411b84c609a4115404d809a13f202fc1cd012216b41af80bf0dee2564460889310820c4c08d832d04f623f43e288dd0cc619a449a8657100e1cb456e826301ea08ec02f844486af07840a28127051a16b41af81bd09820b641ab83930f9d0e564f483f70c590e4e532891f0cd22bbc4948403171a136a1abc35f098216b40de81cd0a0e0e4c28381cd09821f5c1ab4393865a0d5e3168403153100ae0158156851b208c17685ad06be06f462b82d90f9a203459387ec823716045cd811b12a5049e0f08145024e0244022835f0b5a06f416c883911a20d5c1968091008a23f4331893514f62b1a093c1e1024e20720dec46b08e60c1c05f414583c21e1c0a28783051a1e7c44e879d09820244022879905ae1e2428e85a10aba255c20d80a5070e246c33489290d3e136a0a2c787051a22743cf820115121e543c7873713ee307c37a878b1232251432c831305521e043c281bd04c62b7411d8693028a0d9a146c787012201145e541e186be0a74093839311aa1e8c06c82e103c20a321c9c2e50f321e7417282e30f060b343c4846d055e255c3c2855d0b421e7c59385170f410d5e17687de83c316b4232846f06ae0782146c99d0901088e07080cf0e2505362c186c882831424488413f806e00d42754059973a1c64333850b09820a34391864d123207241318891135208640c58058824f049c2ba8ac3024e15d409f878705b2203209fc2e518bd049e3048045104e1e8c63a831b06221f1c214872512e60b2c0a0884280870a0c4f682ff04460894093812500860d9c3b4813f0c7a17741fd81d50476195c33a4043850627b411282230d1a1a4449a83fb0c7618fc2ec806f0182017c0ea8397008617aa0a0c283008a202413188c5112e1de447681410cfe1a0433d867d0ce61afc2f9868d0e5e278c0508a1b06ce060c0c587690c1601bc30b86e10e0e316430884c30a5a170c1ca8127015e03cc0a68393091a12621cacc5916e203dc0608397084e10520a0c045101223b40e4828304c6231444b877913da0bfc1118225044e049c0928129079a154c2f0818b0ed204f40a0813f12ba17741ca898d082d17864048263118a225c1b3868d0d1e1a4449a8647014222b444a85e109f90f3614182ff024a049c4f68225008a23b40e48263118a225c3bc861506ce062c1e646158506225c3bc868d0d1e24d42fd89e318b2185434185d88e4b01143d1897305961c94421497b98b217ea392c31108520a0c404831b0f8e31d446288970ef2284439286710cfa27b417f8223044a049c3b485dd0d071784456451f987e13621e6c9ed05fe088c1128227024e04a409f86070bb225741ca897a86db1904346836d06d60da40c1825f0bca01bc37287090c7e0f3439986790d060fea1e6c5bb0b7a14b41e685230a3e12644f683f91809190614189350cf61cac05089ed0b76093c29183fb0a5a1904384460995a20cb42d6860915ae203417288428c1318243c382d9104d1826165860895a30cb40228ac3904e1e8c16588428c4f16340fb82c481f3058404c80f88b7315442dc414f866202c405b818903a2189c349805d0296053c096c48d02592a6e1648bfc92eb2f6c2d144898aea24d43958b2d146d050e0bf81428147028c24446cd801a005c58346098f4631843c3445f82b62bc42a882b887f70a0c2d38c7f01410e4e0c187690d9a0e4c5af895d07f618221c9c45f0bca1b941c9895c88bf0fec24a8af9082e0e3422f439389320e4c4ba4a2985c22032513c3130f51096e1b58369011a320a014c0b300510216287825a806315ac042401b8062006a4c3c579130d11162bd8c4686ef0ddc22244c78af6131a014c391005127f6048860c93d3024458c441f8b16107a042c50717c1006e042801a815b024405649b78aee30ba1bec37d13f905662e88158934302445b347f781221fda0bbc09102ed1ace04886b2930f141c54d46198af618623cbc57b0f2d24e62b589b6926714345db44c981221322493c57718d50e9e01b83a68c4715dc31148858b123072396c0910e59156e048855a869f0a4c1a7487f8b0e24e243cc57d0b911cc62c4887e83f316340fc46f798260eba148c28b05211b7e18887ec8d93163447840b181620a0614082a28d830cb43a5882f106a0cc419785ad17522faa328c0c3128a0aa4198832f0ca21f545d487e48ca330ac0e287f4829b123c030814c8c53062c1b84445888a31e4151460d831224ca2d2cb290571168e0c480b70225153e38b8723126a24644a28b4306d6246c568891e8677168c2d280638a9e018a132c03113d108461328730808b011453f85ad04220cec47582ed0a3a0b5c3cf8b25107e2fac46d80f111522bf436786790e5a278c41183110de50cee1088a7f008a16b428d82e3164a208c17682d711b61e7c41f8beb0f2d084653f80450676147416b8b25042219441c683ab0c1a02f42e086710c260cb413d891b0d7a0adc33488dd142e076c49484fb097e))) (q (q (ReplayFast.packedGroup 6 0x15c462b420380aa0c4c1018091008a23443de8189080a1ffa101c8230406207208dc8171146024402240dd80ee2c94280846712b201342d6811b176a0b3402288a30622234c41c87ff00aa10a4131892e80ef039c02685ad00ee10a42d38433060e011406e87d9102e22a445181cd114e11b41c988ab17ea130a06ec5ad08660c1c02280dd04d3109c3ef40dd8866015406e882111c6180c1318802828716b445d881c81bb01542d68433060e01142d38077028609a423683930b66114c1ca817f03120d9425e84b707e2124c257860311d617d43e1850d074603741df839f0d46106c3638c2c8c07073428986030bd512be4118c570bc2144c1d186ab11290e562d385ad060e0114134846d072616cc2298055095e09f41ca85f5014a293a2fac46d133a06ea1cac055039a144c20283950982201a257c35f1046101462a831c84d3015440e88d1119a22c4441827d039a144c2f584530cc619ac334867b0c4217c417e8219042a08fc1348365035a2ee45958116828701542d68433060e01142d38077028611b41c985b308a612bc0bf8189096e124c2de87331232251458585e1100a17ae0e689208bc331543d544af895e0daa2d9c8db103e23740e685130985050e081881d11a207340a180d0886710cc3ec88a512ca0b3418d88330caa1eda219c4330fc6015418d8aab11c61014401443388660b3418d8393084e015429b81890b6617845c58a4104c6201a2f0c83f080a1fba2d9c8db080a200229bc7bf0f5a2e2c3e244af88da1a4430f8119014a280c4ce800d073d10ce0818537086611d42d68959095e011446745378b5a14dc02288a2886716b408d80450fbe234402a87ff080a062418d87bc880b098c5a7889480ef10cc1888077114e10cc188807706262aac0f087e31042238c3e08055039a02d451a4077820611b41898b35080a100c1ea8077001a005c39344338b5a0c4418380450fbe207421988a281cf013419380e708510fa61d68b8681cf0cb407382e307d20d5c2d7c5af012201140e545af85ae20321f4c32d01ce0fa425882d7107912c6236846b966a157420bc51d0b410fa62d682e3060e011419681cb85ae20e2073c0e70622072c40b8091008a0d5c45141cb81ce0c440e585af06c20d5c022881d11a21f7c0e6851300aa0c4c10c846b0f79072e073831106ae16b41af81cb012222ec0228313164a23443ef87bd0a0201540c484170ffd072e2f587ec81cf0cb408185ad06be072c2d7804501ce228c41988a70626160c23685a1166a15042018995096a01cc25840e783960c442d7836307d2039c3e5831300aa20043d48453016a29f451a443391a2073421940e7839616bc18883e9008a0d841b185b3065a29bc2198313084e01542f08453146a02d43d6829301cd109e3f1846d17c62cd2073c58300aa17842298427146a02d43e187b90f82039c1c987c48bc3015446d87bf112a11ae05a8b6f0c8910ce3ef88cd00aa114c1898b750f790fa6022832d101a1f3441188190e8e207c40e88210b060a4c07383931049072e18883e90ff21fb4189880108a61f2c3d4805516ea07343b8888f117a072a1f4c311065a0fa441f87cf106620ec40681d300aa114c5ba8c8e87d30c441f487d9102e098c53e8313137e1eda1f4c311062617ac1f488e30fc6144c02a8aab082d0fa618885ad060e10cc22985e10526160c23683130b4214041f487c30f4e015420b817f15450fa653784530b06062405a854905521f9433183e908d517ae3e688230a26015420b831303121eaa2f0c0450fbe20743b288b1110601540e5851f86261ef2219c7e1103e251c13189bf08651116223894d0915105e0e4841681cf0cbc198831f0746114c02a851307d2186c32186a3077a0efc1c583f304d2063407343f38bea1adc1f943e9863e0e8c26086c71276188c27381db0b6e0fa416241e183c2229a1fdc0f1126a1b1c1fd41cb831202d45ba8a4f0232072c22244fd816a1fda27bc189016a2f5a261c4c1072911ae1c988c2888b187c3ac8691106d109e20c89911279105e13186ec87f72e2451b43cd805a2ef2066c41d083600b4066837e872711b44ac435788c62da20f0c45311b1046e1668a5914b501360f0804d104e046c04885ad06be1e8c05f846f051b2cd42018480824f09a4314411b809a078441388ed028a01343d181e1104e02442d6835f017e2354093828d0fd20b54421832d11e214643bd811b0cc624d4395855b03b60e4c1e684bf0a9a0d5c2c584f70a4e14cc2e1870d092612da1abc3ab09f214ec1ab43cd83c2013441388d5023619a449488ed137a22b21c9c1e1009a209c04888d50f4616b41af80bf024e0a343f482d510860cb408d8663126a156c0ed872b11da22b41c688f10a321dec23483ab09f2149c299870d072615342e1849312810e4e02681e1104e235408d86691252136c476428d809a0a3445643578ef614cc38684bc851b01340f0882711aa23b40e6811b0cd224a4289838d09b908ae1978aa8824f01344768127108601340f0882711aa137c26088ad18ee0e344b3814583a62022093c04d11da01343d182d5009a078441388d50fd2073428384c1023619a4494851e8237248415484290186017e18987c6809b0514026805f05da1f9202fc04d03c205142d6835f037a017c4ac88ea80bf07840a28127051a) (ReplayFast.packedGroup 6 0xac2e885690a22165438b893516b609843918919159a1fe2142c02b0ad20a141bc860486df2d6c01585d1085e15a4505836b08be2bfa130c02b0ba215a428885950e4624641b787190cce1c5c49a8457071a063c13083d70aa2153457682b687af15a428885950e2e1cac21787190cce24d42dd85bd13e214b438485e502ca0ae462d82b483f300ac2e887370f2a1e240fc83d70f021e1418d878703a6247c3318907126a1a4462e872c87af0f5c1fe878687af00ac2e88569095e1c64333872312321c5c33d83110f161e142d382830c8225ac4f641f9805615a42e885110b2a12c4391412780b2103c0fc83d7024d146e22b88a887af00ac2b485d1075e1c8c48c8acd10090ebe620859483f3103c015856900b217440fc87170e461c643958919128a244c33383d70a3602c403487f9005617441b4842f03a6097c15089eb0eb6096a034c02b0ba2143c22b838d15f62e940e987430fea01a2058c02b0ad2174406184c305460da41b580b1075e075c2a8818b030616ec1228a688a3700ac2b485d1159a1fe40e680848987030c15443d789860b2c16a87cc80af060c0c5838d08ae143c507825f0ed2183c2ff83b700ae0fcc06083d689871c64333802b0a220b2c40b87ed071a072426e4147871a01240a38982831f1c8c48c836880d30da41b58ba5011a070c0eb81d30baa18cc32d818f00d209aa0fcc1f90b29103e015856900b2174439b87950f3e103c3c384af0e2e1c8c3958919128a0ff43c281d317be0dac150855115e10ff656483fc8963246401585d1159a1e12257c5950867143c3c9440f805615a42e883110f161e1421985950e462464585840e88671444207c2c90f0510161358635031d031600780070e25016602c832d10721e64165881d11a200ac441876511621e640fc88a3018a08ae16a87de80b30cb42d6805917d62ff4115880d191e0fa601585690ba2030c1d7883284570c445fe4059805615a419385d107d20b2c02c8859101e1fc442681d30a1e115c1c681770b2a15544b6405987d20b2c02c882306261f0c454802b0ba215a422b85970e4622f444787711856049e16a87e480b30fa41658059191200ac2e8856903f2165438c86670e46251409381d3144d049e15482a1174a103c4244059805617442b481f90b2a1c8c4a2805901860ebc15481d30ff1016601581f910321d1c40b838d05aa1f343f6802b0ba215a42ca87231232049c41b85ff005617442b485950e32199c391864d065a0724131805909b2084c262822a87d300ac2b483270ba21e7c3c583110f0e0c4c3c08ac907d10ff601585d10ad20fa63c983af8a1e115c1c685950e32244c146c4150aae1aca0fec02b0ad216b41af80bf14fe1e62062c02b0ba215a42ca87190cce1c8c4a28919039a2e9c5d680c5054107e6288850f05aa1f620f4cb1b0e2d078615b82b903d2079c51e414d839207f208dca3502260d9c077808907fa097c02d4077816a246a026cb271005010e2af84cd079900ae03b80430056239c230828c808701dc021882711aa22b4026880911da02f40e9838d055219ac33486c312522d343fe404380ee239c0158bb500ee01344568bbb062210a4404831b0f8e062447680dd0fd200ac4628779112e235422c80b7023602dc1c68459031203742d383670d1a1a3c348867b1226187c20a85a30232155c02582ff00fe0bf40928043044a2b8208dc8ed11aa0e3418884290b4e0c6c3e3880917761204203849f0916048c164884305060bfc33f86810d7e1bbc2f984150296154c11a84da81bb0154202405f80a22caa015c07711ce01dc02680dd023610a42d3832700be22b446f88ed104e10a40a288d504fa0eac3bd835f10120c740e989210cc624d433d8a3705fe210c09181e111e2053428c81f703f213e427d8bd10a66157c21088f9005507860e98be9124105161fc892d15ed046e03b88ed01ba209c46f811b11aa013403b88ad08a60c4c40487c703a6062405a8b75055219ac33486211252044c0788843052612045e98403029a159425f8c1909b5046e0268077115a0fe43fe86c5128a051450040dd80be01dc456804d11be114c4628779112e0c4421483270b4e0c6c40487c703120b24421828301e2290451b825f04ce19cc33b867f0c4227b417f8117022608940928097168d017e03b88ad009a1fa402a88ed00be10a419380dd104e2bac30140dd80aa0c6c40487c70312101202fc077115a1fa4026805511be114c188882713ca2dd402f4077809a040c03b811b01ba118c16b80e7875e2e1a06ec0dd00ee039c02683e903c210a416b882104fa0d9646c88e3107a28dc401867103a623fc48f41e183c20b5c189882111b220f407883650f810fa608d84b100ed050e2bf851b0b41046e03b835f01ba046c2d78575008a050c1cac51d1649046e06e807701ce046a1b2c189016a268208dc5ad060e011440e804d119a234408d87bd062610a413e81cb146e19c447f82039242074c3ff411b816a072c0788b4481bb0b8c03bc0dd00ee1f8c233811b0f9a02440228b690fbd046e5da82cd0fbe1f3c2ba804481bb01dc1ab820301ba013408d88e3119e2b9c410420380ee0134081820308c6256416683e88407037446780450aea28fa06ec07708ce256406e8365008a2da402680e70236080c21488d1103a307c46943658122)) (q (ReplayFast.packedGroup 6 0x10944dd82cd0636172c13987c70926129a209c28b0b120b1416489bb0b960946128840b83fe06d600981b50aca1214205440f881e10bc2be8413108510be18f842508be113c1fc85cb0636124c21784a7831202dc5a9445f93762ec2217c7ad08270c84639440f811a0c7c0788843003a101641e870115310f5e0da8013178d0f461e88321063e0f5c1fec83b0b120fae14488d887af0f4418f89d707ae20821f4c31b15550f5e18f832107ae0a2c0468a8d0b0e172c25583df802a1b321ebc9d710790f4618f83d110ae0c4441043d193ae0f2e40f831110a90f1604683af881a0b5c516437982ba1a221bbc1c51842263c500436f87ca07e21b6c09106f22a9c1bd433b889e109433089911569059e0b3816281471d8c051888482bb057460742898e0231120b1c15d02c62d4a142c0bd0256113c135c0f1180d098640f824591661f82120c3f9045703c45a9421d88ce08720fec2e30f9d07e61f18b651169063e2e585c909522b920c2c56d16ba2d920a7c5370f6d04b646f82e30fc104162b685d681631f243e087c512161efa04ccc791401023601585d10ad2116c2cb871912261c8c4a289190e2e1cac33d8099020a02c409383270b4e2bdc580842f06d20dac2dd874710261fb40468245031e07f41e84127901e28043f881d310b102c60828099024e080401585d10ad2116c2cb87231232192c058814f101d041604c8127005617442b4845b0b2e1c5c49a8a9b020a2d6c164874a820b00ac2e8856908b6165c39189190132049c0968a9b06d21c5c395836b011a0614584825f085e1c64489867b126a07bc34b81f9020a08ac1e283cb092225ba115c0bb170216940fe82c9105507f6144822513d907e62178b03031d04b604c8127005617442b4845b0b2e1c8c48c818901f32a6c1b5409981320c4401585d10ad2116c2cb8723128a289c6448a0103a60c4c3e1409986220bdc0938201005617442b4845b0b2e1c6448987230c5e17dc4a28919031202dc2d180b106d60dc420c811901ca0c7c1968331065e02240fc82930c4e07f404c814f1032181c07c8625025a104a106c089141e2efa0a7c02b0ba215a422d85970e32244c05b8b030e4617dc0c4841912320dac31789450e2e1cac44c85b9029d07f605b814b046a28044118939104907e619686c1101902c601585d10ad2116c2cb871912261c8c2fb89451232062405b836b06e2106408c8331065e022413588fb0cba02c440c418f8ad20cec36b85bc824f00ac2e8856908b6165c3918919081a049c01585d10206063c0fc87d0831f00ac2e8818f03f30c9c1f5836a831f1fc41f58890824f00ac2e8856908b6165c39189450622049c3e687cb028f29bc5004127862200ac2e8856908b6165c391894512321c5c39589dd1416049c217836906d6098c0c287ed0e861fd41ef85ee824f00ac2b485d108b6165c3918311024e0c4c3dc87b30e762c5c3d54127862200ac2e8856908b6165c39185f71232062405b836b06e2106408c8089024e1f343ed8650824f00ac2e8856908b6165c39185f7016e062408c891906e22514131820d14021fb207bc8050a22134a058c0c306ee0a3202cc44d08ae229202bc0030f32016402b87df005623444418765116215a42e882e1103a02c42ca822b0a9e20e2058c50f114501a628784510b25015e015800311a201642b485d10a2216543918919159a1ffa001c059005615a42e88127000620fc03488a9100a115c02b859680d3000c4028003024e20fc01585d100d2208c13d80c30a361aca034c00300b200ac093883f00d222f43b8831110b2063c0588a1d115102c614185a7005615a42e887170e4624d4395891906d20dac12f81830ed2185c4f180a10b76138c4bd4069805615a402c85d1159a1a4438d83ae8007000c0348059024e098401585690ba203dc058802b0ad2174438b8723126a1cac48c8b5b085e0da41b5808d06de117c2a88a5f150103de001806900b2049c13081f9005615a40fe85d101ee015c2ca859704ea1404281850f089211340cc88ab096e12f4452875d093e129c1fa858b010214cc5e68c4e80af00ac2e88717126a1cac5ad842f00ad03de01585690ba21f6c39f80571506165202bc02b0ad2174438b8723126a1cac48c836b08be2f7a001c06900b2049c130802b0ad2174400180570163165428787f880af1c5c39189350e562464142400380d20164093826103f2051c02b80b1005615a42e8889f0eb60b8440b827b018630f45a5891b0d66060c3318907089a24d434882b706d209043b486170c7a03dc00181ec831f00ac2b485d10b4e0a0c1b640b1805615a42e885030b2a1c5c391872b12322514058897080af00ac2b485d10a1e16540c787170e461c6439089350e56246448986670c722d6c2178056828f1f6439f87db005615a42e8850f0b2a063c39187190e42246448986670c72015e1b5814700ad0dbe04685bb15e209142024285805617442178b5b0ad20da41b5818b0306314447d406980b2049c13081f9005615a42e887cf050a0dbc3918719123225144898667106601a4514436f8b2a143c419428587d228a2130c02b0ad2174428885950e2e1c8c49a872b123209841b7802b0ba215a428885950e46246456687ee84c300ac2e885690a22165438b872b085e1c8c48c893b126a2b343f78b5b050a) (ReplayFast.packedGroup 6 0x59c0c2880b00be0d84129816303120a14227808d0132226c464877d06ee026c124848d140a017202fc1890a92094a011c185011a0264128401b813202343e4818502c6113c1fc8425113623243be825110520c1c05e81670626217c405832315ee09f433586690c421b0c32b8a21160a008c1b18361149e2d04089801b01d608e40d8822500bd008e046809910be2bdc4838691064221142068103051a05fc011428d811a2244129c2d70fd50946188885f06420b3442241ef84fa29520c2c163089e023404c831f06be23d4128882904a604ec0c48185050a0d84422880b063a23bc010829303a611e4500809b0cd619a43f586211252168c54e81ee84a7026404688f502c60fe4227856d04a220a405e8167113623243be87c90626217c405832315ee09f4335866911fe1acc31086c30cae1c641b18a43022628845828599168203ac1da81b084a3058c04c808d11ea15b4227831f04a60c4442f880b0642211414588ef04a20d8416487eb0a2200c40e4859911e62e7c391858d03b617dc16280e50b4509460b1844f0312023404c825105921faa129c099011a07fe18d87c883df23cc072862682c7023404c816303fe20a41e281ee813702f40468099113623243be81c501360ddc5008b75049219ac027862106f107be04c808d11ea07fc41480bd012207ba128c8ef1016144452241ff82c6026404682cd11ea0264046831b0f9202dc0b1845b10160b243f588ef0a22072451c85e883df116c046809903a323bc0dac8af035f143c4c5817b8a1e16644818bee82c7023404c88e111d2023404c88450642217c1af8103062220a413d88990cd224a40b1846705de050c47988af141e23ba0b1c099011a2114190885f062220a413d889911fe1c6447a84ad08b6166447781058a1e22ba04cc105084a023404c801d063e1034081816302fe0d8c0d780a300470b5c01140a38b9621e4051817302f61d8c080801304a506be04681ff013204140b1840b0312007418f829d107a1eb43808313138d058e081840d03fe0414227808d0132007418f85cb09260fe41b680bd0122058c19d84250b222d4c07280eb035e028c214832315ee09f4331866b0cd22d0452786c70d86195c21881f9132e2c141d981b103672c7c40141b1853a0d7c18e813b003606c411c823b044a074c1cc41b18112098c02d40a38b9621e4149873105ae06d4128825309e6028a0d7c10503fe02f41fc8091089e023404c801d063e172c2498b5301e2101202ec0bd06861a24343868500ba0744312866b0be60f02082c08d0132007418f83eb011a00742e589d707ad02660ff80bd01220a7418f840d02060ff41fc844f067606c40c48363052e06bc359859704fa1c8c38c866d128a244c1bd828d160a026436d849108f6041407281b3024d06be14b8589036206340c481ff017a0ff4227809107f2059c19d831f118a225c3e385cb09260c4c214832315ee09f40f785e50cc619ac52a86970cf61b1c36189ef132e2c1419a84910bf611f418181af16560e3c456429783620d8c0ff80bd07fa113c14b86b304f610ba14bc1b103121f1c421832103e30c4c21441b187fa07fc18f8285036210bc05e83f90122113c2c485cb09262d4c07289bb036607c4250885711ca2bdc47188ff0a0626220f8c10306be02f41fc8091089e16242e5849316a603940d981f1089e02f40488279052a0a5c44c8a4f0cc619ac36386c316ca265c1d98c4c83e326ec2c4829d058a0bd40f88ac10376003400a852103a61bec13e850302ed06ce2c485cb0e6212bc24381b30ec512be149858907bd10be22781ff063e26ec420883f0a061fbc1b8c1d305f321240bb4185850a024405e833b089e0dc41f183e5030906c60ff83fd050a02f4227809107f20cec18f88430b12172c2498b5301ca03ac217842915ee09f4331866b0cd22d0436386c312522d94582827d112e2314048831f137623c447684c10bf616a42d582f91212070c0d884e109ad10be39881b30ec6121c24043fd8826237c0ff831f07fa04ac47f87191376237450e88a488270c7c207c9d70b0e172c1ebc4ab18850dc605e8091011a165c35986f107ae0dc2205c12b0cc61b1c49a827b003a2aea1ebc72304fa090c2fb815d0bfa290a1e8c2c918de1f8a12bc4ab119507fe1e881ff10420f440ff8257101a162418f8701157109462c485cb04a20b1212bc3d103fe0c842bd80f1101e095c2be8585104e2094194c44f06261eac2d186210e421664281882284af0f440ff8321101e0c7c078844f0b96124c38e86cf0bee168c64441ff881e0ca418d85890ada113c1fc8425063e10340ff8aab0b96172424989bb0a6a095c0728b53016e1f0212bc28b058a0b2420541ff863e16242b6844f07f210342e5849303fe04144f783630d8e2d4c38b80b704e907fe2c4828b063e1c042e4842501ca0b14164825707ae26ec0ff432986520c44195c9b110790ca6217855d011a0c6c207844f063e12bc1908329065603c426984790942122c091831108261ebc427874f0fe2126c0c480b70b461b8430e8a850c15134e19084b186221482257c4250b2210340818a9909421734253c53b08bf11dc25a442f86360c7c2e5870109260c4454c8413889e0c84078871d0f5e1b3c2fb85a287bf0f541ef440f884a0c7c206840f082603942c4844f07f2))))) (q (q (q (ReplayFast.packedGroup 6 0x26402f805d081a0b5c37b828d04c1026602e82cd00bf0174031835f04a203fc02f818900360264058880d1066184c41f40b1803603c43cb88170b62208a04ccbb1016e20ec45a8887103e229446e81b1179d017e1af825101fe2ec42c880b7062210a402f809903fa20cc512861d1226012441f409980360a0c078897480bf040c04c801b107623744528283144a257c508405d80c6017c058805d029e1a3c34888ff0c3e05e40b089bb06a2215c57b83d1104105e602f805d00c6053c348861f0b46061441e853101e2236443f8c42829f018c02f805d016202dc0c4801b06ce222c45c876f029e16240b089bb0a62268c2e380830926229c4718c43071a143c401887f0bd2097c46c81d503820fe42b68b2b16a5053e05880630312017c02e80b7029e20f42c285310ade171c2498c4310fe090446c416182c21a4438d88e50ad605e20b0c063016e062400d8367117223942b5880311c600c412f85030b321c8c38c85f70c5e244c33385a302322a745198235041a05840a5418580be02c402e814f0d221c6c5f888e502f3166428188e2829f018c02f80b100ba062400d836717e2239441e88b9016e062440188e30062097c28185990e461c642fb89130cce168c08c8a3301da0832058c8e700bf018c09d80b1029e10341af810300be0fd40bc84a108bd05e62c483df05160a4c18e405f829e0d7c0b18079034a017c25083d4829f162425289d7029e0f7c00a8017001a158c161854a829f275c1a88359029d058e2c4818e829f101c48584a509160eb408dc0fd026902c60a7817914f2046c058883b030a21042c2853102c6171a0c2c83508b6018c05b8189003620fc28187ef0b3200c43918719123217dc489866706ce168c08c899704be03bc10640b180c6062453c845b016e061422d8063003602c4141885b10aa03c42d1861b0c4224d419a8721056a13842cc411b80c6062453c845b016e006c115883510760fe441f83110fde20340e98a01010a19ac48386210d861a4420a8397023508ae22d8063016e062411581858b0a14c42e384a1030a0fe4622422b816209ec188881f104a03c41944185892612841158c448163116c03180b70312006c4ba80f1116a221c46e80b1114905e61af80ff93ae12942c385c704b2242c07f835b02f20eb42238563080e0f7a07fc4a513ae10941aa80ff080e0c2424540b18ade116c50e87170e4624d42fb80b0829f018c00d81031086053c12488df0622113c078857b08520a0c4ba414f8b0e242c24083ad06c5049e0f285790aae154c5088b3709dd02c60c2811880c7049c3e080b1024e053c03182d702f722fc4714063824e01740a780bd01221034081831310ae2bdc13e86630cd623fc36386c30e320dec0bd836f11ce166403188d907f226645e088e282f7040c206812700ba053c189885715ee19ac361837b0cc619ec13e80bd003622e403182ff1886048c12b40a38b120d440514127824e02c40a7817b0f8e0b5c3d387b715ce1f0a0bdc14f04ea1c8c4a28a0115ee1ebc513812f83a61f0a093c3130162053c00d81270cc619ac33486c3125204bc0bd83130de609f4363867b017a024416b828914ca0fe42278a7118ca2c141b7834282f70a344eb86d1007e0a12097c0bd012204bc0bd434380c617ec17e82ff0a4a11f436e40638b5216ac031417b8b1210340818289089e05ec25084a70b8d05ee24081bb002e003400a817b0da50a262c4876b188a0a244d184a1033614f2097c589084a12942e38343001e001c008891d07a9049e14e8af7024d02c60a7801b011a04bc3d6812b0f2e19a449480b0825f0d7c00d808d029e0de400e839906260ddc1b2814f06be0a740974399853a0d821bcc14f00360d7c1cc8379053a006c1af812f11b21e5c41e412f8b0e0c4c4e3887f080e12ac24585350b9604bc1ad43998f5a1f1c095890104e90de614e840d02060c4c1b683610aba0de4250848b02a2017a1bcca990f2e31121b0c31306c2271c0c984a106f21c021b6c58713ae12941b6816f06f3171c12c835a86ef09ec13e882a8493092446f43618626271c250836086db161c25283619282171a0a7c14f06c220821b1c407095611121b0c14f0f560d842c48749157212841a185c686c3053c3d5801b101a0c4c40782830e92208c55c84a10686171c43f85670afa161440f8827104a113c2fc8a36868714d429d88f90971053e0a7831b0f810cd62bd83fa858305bc1ad414f86360b043e3831b059a0b8c3d386f7020608740a742c185820c6c3db831b04ea1c8c32682c90f4e01543e18c6316110b06046831b0f5a09d438c8667058202c605883038f86283c3db42c1863609d438b8935003628dc18882830f5d059e331866b0d8e18e40b342978a2e2e3a146c46705810a160cd89a2831f268c0c7425392b2145c2988bc509f1094637b89b90a3a14c45c889bb111a24140fa835302fa0d6a124c8270f2e210a11cc12b036309ec3318a4f126a0616028804b03c1059e0bf83a3124e0efc24983f10971053e10086f71372053a0b1c4a1153104b65088b370c09026e50788da81331644171812d0fc61bdc10e402380462b3203ec2c90e81017e23b84b680bb116c473402380fa1a4200dc01b02760d7c011805d05ee0c7202ec08d0132058c00d8189004620a41428845016e0fe42278425060e) (q (ReplayFast.packedGroup 6 0x19a449488650a260e5c26b886b097e2522124c5311791044614e82850fa620b41778329049204440de43298a02145c438887310ca073447e84c10cc619a449d85f112522dda088c2850fa6167c5fc811106f50a16432859112fe0b5c41683b50a3a0ca41718811050a21b43c680bd0d7a21c21dac59112fe147456c8328850b0a1443543af8a1a188c52b821487330e1c5014397871a021426e88750a260b5c3e9439588760eaa1bdc25510e5059e2888598822309240b3881105ca0b343c6882d10ca2e2c088416782ce0de60e6887082cf0924432811110de11cc236878d10d602f40b3436f85420aa413e80b51746211a124c871065209242f6887705b220b4172881104f6024417687d311fa198c49a893b164a2564436887303ca28442608605130e0aec21685b50bf5092619485ed04910ca643788650f1a03bc59289590b4221b4439855d0b0620b419482e31022255c43580bd15fa1b3c4a2891a81df03bc4324365866e1fda077c0ef10dd0d5e49f82a886ab03c436383351692312421b40ef814a21c407782e505da11cc40887d305b220b41a1895910e50d0e51d8669125217c428981cd09822acc50383b309b103be15780ef10d61e34438881115ce1f4c052839510da1af416b882c81df1e3443880a50ea6219c236839310e613042828343059a0b5c40887d3039a03bc34e886c81df0e8c2298055039a024428284c1146a0aa4331866b0cd224ec31086390be2139c08a83bd077e03bc1c5808f157e0fca1a1c46d0dee20b45c3886d08d60ca20b3c50d00aa112c154816715c50ce6172878d105a11641c683f901e22c8c02a82e30fa50a5e0e2829684930b9412443298fa61e344ac8865171621ca185c5ad003a27e2161c58b0802159414783cc857f100c27a429984fa245a14bc05514690a3601588d700361e92144c45d150d0a16236886e84970ce417e824b0b7509ae28c8585186d09a623183aa84c3118c5b0425788c22d82128c4510b31092605f809110210906250853c8473143c22e8176846729740b042258a3229720e5c5850395087643887f303921f4a0e5c53109fd06c602a8b84830b0b3438841618df6140c3734157902a239a087c1cd0431017e228856b00be188a085c3e717da14ba084c1090216043c3fb410982c20dac0848c0a829f0a0c1908a368273055c09c84b681670a64185405d80ba053c213805d05ae02ca0a7c01b00ba02cc3ef82b103950176059805d0fd20b244738589122a305a0a5c1f710d102ce05987e9003609a2073c46301cd02ce059805d02960b8c2d6801b0362006c0c2851d0439052e2d6801d00361ef43d487ad05c605e43d5844908c602443df80f10f8608d433189350d8e2fec18f8bd91376124c4e484368167017440487c70312006c46a8843112e1de42d6835f11ce053c07f848111be100c250848b024602cc2148311104e09ec05a8a4d115902ce2bd81890caa0c8414182b90ce224d4315867d0d1a0bec1b582250466174c0a5873501662dfa10ec0b5123619ac31081890036040c11c835f043a09440da8178847303c4089844902f108ae07287f6843b0eb410e88cf170e236210ec5ad182a087446641b5919e118c46c41438b9206d42e540998af21b3c36586790c6e0aec2aa84ee80bb050c04c8313063610a416b87cd04fa1f9453282a10cd224a42c487d917a61f9c02e8c4a8133050c473877b02c6120403a84a10131050e00d822b0b5a050c0d887ce828708ac18d8239062610a40a1828306420d5c2d6801d06be0d841b2414386360a0c19087cd1042040c236815502862cd440b881f176220941fb80f1146e114c1d18a50847308ac18d801b0b5a00741af8361119d08ae404822b11cd08d60e9891e8457210c1af831306360db4214882711be0c845fd867111fe247c0e988ec841b007420b41ff83a62f4a0fec4611549074621a843708fe126a0dac4930a4e2db20d8c839107a147460a418f84d6246a0c2c81d104211b40bcc51d0bd905861b589370e59053e46a80e501e2237c5ea8461132505162cc81b9146d02c629f84b4811b0244026c45b0a1e0e342cc85c10e31006e026808d0162006c4148091017a116c0e8401b811a013400d81450fd60c6c3e481891016098c1b386910c3e256a0a2c2c9009a0234058831b0f9202dc477845b0b2212b40da40b1809a023447a804d011a02c416683af105102c6046804d11d20134046801b108a02c4414879711c21034592851d145902c6046804d11d202340268845115e0b8c3f580b111c203c447785b103fd02c604688af08ce2c944ac850111de23cc1c68c8d1015028e43d816281331dec47c853c80bf253c2cc405d852e2564129853108760afc2e6404d809a017c02e82d7013205ec410409980ba0b34026c05f0132013402e840d020611d44ac4099809a023402e801d00c7145c4ac853110fe107c2b083de809b018c02f88e5107a238c02687e280c7017c45b80630132229c47280b70312006c048888b117208e441e409980ba0b8c410805f80ba017c227845901321bdc14688a48133017402f844f08b2040c37b821d1149017e02e805f01321bdc14b40998162109404c805f00ba1644031840d02060b5c0518429028a22ac3ec88a9183e205a0a2c0b7028a289430e88ff12262bdc0248822828b1f340a287e48163) (ReplayFast.packedGroup 6 0x285447f87190ee60a243ae436d95ce1dca1b0c2c70e990af616a87408527129454540a38e9a01ec03c807114c2028c1b6803b007a1cc43bf8011001e001c14982c5068a1c2c01585d1063e01ec03c8071007e0af4062801b12fa254c224836086db00ec01e87310efe0044007800705260b141a2870b0056174418f82bd018a20c41b0c3130dd227f41888748857b00ec01e87310efe0044007800705260b141a2870b005615a42e880390eae1d8401780bf05960b5415e87490e8211bc1ab872318561ba40cc89ca86af15a45358594861711443ae42bd8022001c00781b18e2a037e00d805681471d3403c807100f62984009830f0b1e1dac2c1877b014611542c680030aba00ec01e87310efe01ec03c80710022001c007870b003617444be80df05921d04285859b0e4218e415e80cb08421d741c381b0857b1744285859b0e4624640088007001e1ba40c4822b91221b5206fc011001e001c385877b08aa1d5c3b0802f0e920c4c19786e88147160c3bd858d0006159c01d803d0e621dfc3ab8761005e0044003800f0e720b4416582d50e161d243a085d10a1616543918c2b0dd2156402b401380221ab2001c80700062094009822b11a6030c3e280a3063221ca009c013014621cc06f82eb11e1037e06f88dd0456234c0518873002622ac17382bc81bf037c4698bb511c9037e4758013014621cc001882505a20b9c42087e701be29da15ec44b0006209404887e7038a2ecc357429f81222702058c30b094202c2051c807014608ae472801308de30e4068c4031669028e00188250146004c08188e511a6015c479835711e211cc16c831310820bb43e287e7075a22ac0618bcf038a19ac33486c3125208ac22588dd13ae1294068843e8457004c17687e7053e23aa068c31f0455028e1af801311ca000c40380a301a20af41abc8d30006209404888eb1156074c04242bd8ab20c72068c003104a028c42d88070026040c47280910eee30e4475829903a6198c39582bd11e6174402b85a7064e03442de846f167d0af625089f90a6a14ec38684b881470d7c00988e5000623c41cc802b05b223cc1b0831c80271e84001882501461c8c4a2801310b60c4c3e280b5100e30d447540138006209400989208147000c41280a311e21e8404888ab051223aa051c5910f422394001835710e6006c1cb802b11a60804479846d05de05544558a8f057a028c052899d1871028e3d0805511ca000c4128777146a05fc05142bd80060af21abc8e50f42000c412836d11a60b4c420830f10b60d5c2ae8a17003a255c0788337014a1fda1abc8e506da234c169884108da1e8400188250b420ba428087e7074e109407888ab151e015418c87c5016a2ebc1ab43a791ca234c23688dd10a21004618436d9156000c41287a105d21f9c57388ea86b3021c1df4331866e1902120c50f109208e20e8c27d01ff074c11c40c18802119420e4013900e074c475400386220c5c4398003005623cc478885b0026210440382e50f420cc413188e506360db43e2865511b9000e18b88730026210442d856f06420a0c46088930eea23940e888d3003623ac00188f306361f1407f88dd089a0fe461c84790482166438b8719126a244c33382b9056e03cc45581af010a0e3406081a908222abc24789088483143c45541d191d60c5c439801310820c8414181d101b21e841208717126a28dc5da88dc8483004c420856f0481074618b8873002621042b7832105062e6c46e81d10f4228dc49a871704830a2445541d19736237400988410ade11bc211838705c21f9c28881d10e32199c26e81c9100d07462cc84511155058e2d3896281a7182c1d386e103a1004e16388730026234c00d87a101a623943bb8163033e090461c401381a60c6c472828b062230e42c484a10e02100c00940d390e6034c469801b0769034e1648873059a23c41ac80d90f42034c3e287e7031223cc2e88a23100e23ac44885110d290d661ac83b585961e821acc2cd11e221cc47988e51736237422a83b50e4624641ac831b0f890ed616688f113f621ca1acc2cd11e21744325831110b5004e2b28359153e133c009813481bf115c45540d381be034c469801b0f410e66478802b00390e5e015805d11e50cc62c8805d0f410cbe2e88189016a02444fd89fd0d6627643918331065e09fc4a285f70552274408c4355865a153a140c56b0a120e8c1aa424d81520a02088c50f01de21d200fc0f1017a09ec04886bb0d8a24d436389450bee2fec15d8a63054a0454089815d049a2de400f808700b601bc1d1863f02210dee048827d0b4e17ea096c5170a621d4204bc3a302590016125802513da0bfc2dd85230356025c002437981e213f21b7c3d5002e003400a837f0706106a19cc99d083a15741ef428584760f7426e420580aa180a088c20518a503be14287d301de204417282cd0f1a20b4432811110d6039c4368b8b10e60e4c437411190de21c40778811059a0a143e982e50f1a219402a882d022221cc10e832989820e3428988a1140d04460778811059a0b943c6886510e2145c592886d067202dc1ec40ef90e20a143e9811105b21e340778c2310d503be14287d306f20ca4423827d054219a449488650a2621bc077839310e613041cc84d88653024414287d306f221c42f3811105b2160c149878d06de))) (q (q (ReplayFast.packedGroup 6 0xd6c25087010aba122a03ec007001e00443b986d5000a15bc03d807900e200fc01d823511fe1c643ae850f0b32112422884570ed6270c4be40658ee60044002856f062e1d243a2827b122e23fc38c80650e820b9c3ae82890189019600283170e9209ec3b98745122e19a449481d30a22001413d803f007a306c26b8777097e072a017c011000e003c00c8313000a0044003800f10960a0c032802f014a004c2b782b100f601e418c831b0e160d6c3a485d10642292c371866311fe275c4dd89350e321dac0b08a370b321ce422680c680cb00140088007001e0664062874506260c6c425875d0ee61d2414180fe805f004c00282b100f601e401c8011000e00ec007874506260c64385835b0ba21b8c4eb89bb06361dcc0b0874903a62eac22481211061004e0328313002600140ac874900fa09ec0958007001e004437486b3014a15bc2cb8761005e1d5c1aa86e300e201ec03c8723128a2f3c4be80b50e7211bc051886307a904ae3aa8065000a01f40ac874904f6004c0088007001e1acc04a830d0dd10256052807b00f201c401c803b018602d44be873908de266a032c09500ca1d5204ac011000e003c42580050ade01f40ac87490b2e1c8c4a289190e2e24d43ab8761005e0c844908a4b012a1cb40ad836a80cb0044007800700ca1c54002856f00fa05643a485970e462514095873905ce1d0453b877280cb0044003800f109600142b7807d02b21d242cb8723128a04e403280a5149504e6003800f002206c437480050ade01f42cb8717126a004c2378461018a1dac0a783190ea901960098007001e004442581b10dd200142b7807d0b2e1c5c49a8071139e1dac10f80c501e2053c4f187550dc6067459880650271087e01c803b139906c6002856f00fa05643a485970e46251448c827b002600e400880070076003c51587390d6611bc052812102fe06845f3870a82b301c403d8079036225f400981590e7211bc06c8039007604840078011000e0b843a080050ade01f410f85970e4624640bf822a814701e400780a282b300142b7807d043e165c38b893502b21dac038807b00f2053c1104159843e004c038807b00f206c44be846108022cf42c3877f007e00ec21f849300fa00140ac85a704430c4453041b18362087e18b87548363006c39c80050ade01f42cb872312320044003800f06221d144258321159a0b843a0418580aa2a4a0a9c58706c504de138821e8147267409b407d8022001c00780a300fa1c52051c0a30e46251400280130eba114422e876b0e722e6c06c80a512361d22051c0050ade16543ae850f0ee501f622b875c800b1d3403e858902a61dfc2c1877b0022003c003870b0ba21634001858f000a27ec5ce82bd106100163a680a300fa16240a9877f0022003c003870b064e160c3bd85d10b1e159c002874905960b24418874100461b52002c74d00fa16243bf858f0ed6028c008800f000e054c38583270b061dec2e885670b4e1c5c39585bd092e16340018bc30e46251448c867b0ec200bc13e80051496206c17f836908aa04f435c41538632001c00780110dd21d3403e85830ef61634001858f0ace028c0088007001e0b1c16782d10e921d040628831044101f6051807d06c21d2413e81530e9a0044003800f030a06c43bd82d1018a09e418c86e884f300fc00880070076003c08180b50d6611244a98830836301f4169874c830b028c03e83610e9209f40a9874d0022001c007871500220b4416980c50ef602f422d86b280fb054c05182f70e9a01ec03c803d0022001c01d800f0e1601f42d6835d058a09e42b1828b0e9200140d884490022003c003870b005600fc3ab8761005e00ec4a9883105aa2cec1ab87410dd230ac3914005805615a419385a70eae00bc35985970e2e1c8c33d872b123225144f68369124208c400240b186161daa03ec0b10022001c00786e30e16054c051874d007e1dbc03e871500361ce416582d50e921d040c2844d05261daa0c2c09105ae165a03ec011000e003c371876f0162054c051874d007e07f43ae876b08a201f428a859b0e46251414882cb030a1d22148c153016200fc0088007001e1b8c3b781fd0ed61d74228870b00fa14542cd8723123208042c8874d007a00ec06282f505220c6c16286e9063e28ba03ec011000e003c371803f03fa1dac2b6875d08a2054c051874d00fa1d242cb8723128a24843a281d30ee50b5e3918945030b17ac3b940b18022001c007870b0e9a1dec16c80c5003201c403d8079003625f40088007001e1b8c0588c1482a70044003800f00320044007800702a61c543a6818505ae1c2c00d873905961d24008800f000e054c38a874d030a0b5c385801b0e721b8c05182d50e820f544fc85310ee6307c00142d78022001c00786e306921c041ea418582a61d340c2877b0ba21d5416b82d10e710b5e3a68153030a1dec2e8875506c20b5c167874085af004400780070e2a1d241b6875c830b004400780070e2a164416c82d7030a03143ae83978e820db43a441538e9a0044003800f02a61dec3b7846d05a61684385802b0dc602c623680b107a9054e0088007001e054c00c42218a1608820a9c0a305ee0044003800f072e1c2c2e886e3073e0f544ff84a10e02100c245815313e50e5e1b087490122028c3a68011059e0b443a080c50e8a) (ReplayFast.packedGroup 6 0x1d9c4718565097e0d4c1b3826704be06d438b8719126a199c18282b700de18fc0bd80e90002075419881ec81d30ae407488810382135a1a9c56f0d221c6c0da434f821e0aac410434b821e0c6c41043498ade1e742c888d902ae19bc0a743318ade140c5cc430d8e32199c54e42ad8ade17442d3864b0d1a1a44198871b0a062cba0a6c10f05b62082087c10f029a0ab4621880310de239c201830f11c6215c0e982990cd224a40bd830b85f213742248b8c830f046408a818714790a560b080c7052a1592156c14d021e0ab43f188e71886200c471888914ca100c17c8449083618b41c38555174224ac49142c38b122f22156c10f11ce0534156880311c613040e9850318860be420184490c590ab60a6810f11ce0d7c048876d111622e462188e3055a1f0416188e9017e1e743b3832e8587200c0e980a310fe229c47b850f05f10ab640188e303a6310c201831310ae248447f8719055a0334224817b05f10ab61af8091033a058413588e9017e1d9c4fd414d821e239c4718803119e02440e9814c836b0a24453417b8a1e229a0a6c085114d043e401810f119e05ec00d879d11c6053417687e2829b074c2c881b500361e74048804511d219a416c85f10402006c3ce883d029a07c60f98bf903f506d6261892103e21f020bdc10f10de233c175879d10de0ba40bd410f821e238c0da87e30b2200ac174886e836b1644015886f061e1bcc13e8c1b0b2200ac4378803061e1bcc20682eb0f3a164401582990cc624d40f981b5184e081607889e2821f23a415685910f3a043c3798803058621bc02e8263114e081447142c386e609f447189170cc624ec169883d05860ba43f142c390f2149c4c3821e821f0c3c43788e9055a1e742c8805d06261f0405a8803114e238c131821b00aa144c33485f1021d0ab6175847105da0b6443787e3107a09ec4018263038a07cc4718649122d03ae07581148183036406040ed928a0a62027c1e5098209ec04880bd099226ac5598a7301e203b43318669074a24ec2f886a10776173c02785e48537100409b8564850f074c49c4005800a0b0a066c0050199010e002804284df00141e64233800a13c209dc0051779038e0028384819700141c14081800a268a03dc00506a501e6002897880e300141374065800a020201fc451141900f622d8598807700cc4fa4019800a0f4c00987130076006201cc00506be004c38982490b5a02fc1e9803b00ad004e00283d30206004c240800f007a00e44fd4013800a0e0c1c2859100561b8c01f870f110a004a01fc03f0b2200ac371805d0402040c1af8976807f00142c8802b0dc60e141c1801d050e004a01ec03f02061b8c01e82f7002500fe002801b0e4e1c5201cc00506be006c38a80390ba21c8c39380051232006c1e980cb0dd2192c258403d800a0f4c290803d0622038a01ec00507a60c4c290403b88de0dba009c00510960e0c1e98013062e1c2c00d8715177a1c9c22480a501961ba40c4803b055a1b3201dc5890b0e1c3c381814f01e22582009c00507060e141e980130e222d4414d82d30e16006c38a836f08da0062009c005020600e418c80e30e4e004c38a4039800a1c140488103001e0e141c0870b00361c5401c803b1096292c13e88ff0d661c642e885990dc61404119403b800a1c2c00d8715020600ec09d80e30e4d00ee18986e880730014052872680271c1401c80130e3100e638280910dce0a243694013817a116c36a80050cce23fc1c283d3070206ec0e989ab153a2fcc38785110db2004607f80c702b202c2007c0050e260dfc1c1844908b6106c38a40078a6a0d2c2e64005801e001c008801906160044003800f000a11b423986d300ca1c4a002c03d000a0ac4185807b00f201c401f8011000e003c36c801305d61c4c36986e700721c0c5c3897d05be2b9c38240398022001c007801306161b4c17587130db200145c582c500c9004e0038011001e1b643698011001e001c009870b00561b8c01c8703061607dc01d86e68617004c3bd42498ad200aa001c24900050896112800285870b0c001426b84d6000a096c12d0005094e12980028297052c001406380c6000a16bc4df0a6d010e0218002858b0e4c00142bd8c4e000a149c4df099d0a461a7800284e7137c139427989be2fd2138c4df121909565c7800284572fdc001422184aa000a10fc9bb000505f60be800283f726e400141f790ba000a0facb6b000507ce4ac800283b3297400141cb83f6000a0d8c1f5000506760f98002833314cc0014161899a000a0acc1f7000504e62c28002826f162c001412b8afe000a07fc5190005031e2c68002818b13e400140b189f6000a051c5310005025626f83ac80fb145c00140658022003c003871500361d54009877b05d20b7c1cb403d80260044003800f007a0194385802b0efd0196009877b0022001c0078201007a1c2c02e82ed0e7100f600982e90ef500ee009877b000a2e2c30c87390dfe0b944a288fd0e9100e6009877b007e00ec5be402f84f6245c0e989e68027001c0078011005e1ba400980050ade01943bf85d10eaa1dbc18b8749012a246c47f8719007a00e42cc403d8ede1124058803f007610fc24f83d480731dcc280803d00720044003851103b204dc3a04065805e0014158807b00f2003c032876f00fa1d2418883d5026a)) (q (ReplayFast.packedGroup 6 0x6c3f9406d88060abc20e406b856a01e2033c34b01260d22022c14d0316219c04c806704ae23240d3818b10ce02640338257119217440aa8107008a20645b080c1070e1e5444f850907c60f84509845d03b9019e0aa818b0132041c022881906960d240498095087e05b403384010a8e107406c81a480cf227c083856b07920f1c1e1806d00d6019c458845703f2120a0aac18b10ce026417b830502a9062e0838045062e20620a6c8c50132041c022881905be0b9416688670f2a006c07388b0824f0d2429d8b350aba171a04cc14d01320db44644099820e22d42bb804510320f941f383e3029a231416682df05ca20d4433879501e201740f28099062210e44278321024d053644f81070a1222d4228814d0e2e00fa0a6c57707ca1b1c49d814d06a5041e08388c90272028c0c585c680c70b8c09c806300fa0b341d58220820f227c083881906da0d8c1b0889f06da143c2b4810710320f941f383170622219c4278327042216fa1b6c89f020e2064462802b05be219a1b1c5d1062e219a1b0c3c9078e0f0c036806b00ce120a0c5c26903150d5e12b85c686ab019403881990a85013e283804e83c315e40f0428188a60a02125c5a70495060e2bb8182830b14340c24035806a2e4a1a9c5770cc900fe2bb803e80bf141402f41638aea058a000c4bb00010d3e25c8000869712dc0004349896a0002198c4bd0001067e0cf80008347068c0004193832600020cac1950001065e0cb80008657127c00041a183420002182c46100010bde2348000858b12cc00042b587ea0002142c4a9000109ae251800084d312840004257894a00020cdc19b000109562378000845f11cc00041fd88ce00020f8c46d000106d604885110b2a1c6433381cd0ae5069e06f88b08317005c00a800d0d1505560c58794820f00040aa88c5020e114422b81a6820f02440aa88c5000207c438b87210c721c8c4a286c707ca0f8c1f088bd0a1e0efc1db8387071a22c40da82570f2a22d43fd8431086e074c2ab8107054907c62cc850f1179077638f83b6836b024400083e507c611bc12b88b5185a106a0d3c8b1176a22d20bdc51508ba01541df871f0b310556022817b0f2a0554433801b11620676162800082ab05543ed817b0f2a227c0ce88b115ce22f20cec2d3033a22d4022846303e506760bd879502aa1f6c44f8055106a09ec43e83c30ebe0f941f183e10122114c07884370d9e1b2c2fb86790c62045415d83b9077e02f405480b903ba144c574839c82f7164417588670056232416c8155008a07c20aac2ed0f2a08042c882e910ce00ac02e88c8808b05ec462829d008a112404a889f033a1e5422c8453000222c445a8581080205545cd88c90c0200ac1698866833b0114224817b118a069c57a82eb0339069e0bd88c5034e14041f1809107ce05ec46282d9106a079427686ff128a23f445e419d8056219a022c19d116201143ed817b118a06d43ca801b05d2219a0fcc3e707c60f842608505071a2d8a0dac17b118a06744588045034f0bb43ed404587ca0f8c048804503f2227c56788bc808b05ec46283e707c60f84048889f0a1a0114175879500aa0efc351893b09da07941698834808b227c286817b118a0f9c1f1809110ce011400d88c90f2a0b6441a827b08262ce20cec19d000105362a9814c833b05ec46283e507ce02440d3802b10ce0c3c169884f106a169c19b85c30e6619e453d819c834f11b41f283e31192007460a80950a0222f459a81fd09820fdc45a814d0dfa10c20cec2e90fb5062e00d88b08307055c533803e82f705ec26088bc82f71fec45e85030122053437c866703a62a720b4c45d1419055e2288664829b0f8c1f384e6825309a42d0412588c6100c599412184aa0882087c4c1039a14341c68966817f05840ce826a808310f42e680950145000600088e7021e208440188e306220b3400088e7008221bc015810f10420b943ce831b155623a406e87e3065602fa06ec20100b90006000886f0083043c55e40019006238c0878821008220f400082cb0f390006020883d01ba0d2c2c480010fc6098c0818aab02420d9c18f821f0b9600c462184ab1029048600087e303921a443238b11114d037600087e30a22043c41088e90ba215a42ca872312322c2c63340d38146171a020c10f1042319c087882100821e741f480410f3a00043f18321017f0374453404180021f8c131828303920c8411782f70ade0ac4288835f021e20843b6888b117202fc10f817d121e0d6c11e831b0f82049415c80e50252166422480d30082086432186450c8e19ec32986670d220482094c1c904c61c5c39187190cf6246432c8667024104960e482630ce224d4329867d0cce1a34090c2850cbe0d9c0c1818b12ba16ac09482fe81a70c6c0d382af02410006087882105c2238c3ce810f10420b2441e800111b203c42c881570ade0534437876d117205ec47483110636215c19588030f822aac0a78655069219dc133825f0a06143c35380a30272034c2e38125092605a20bdc0f10ade174419689fb0e2e24d41fd8489056a0e8429381db09ca03a607f80c48003043c41082c9107a0c4442b814d10de0d2c3e0879d0402000415688e28003043c41082c9107a0c4442b828310060534437832b0f3a0d2c1a78aab0036233c200856f04021db445c88e90b0e) (ReplayFast.packedGroup 6 0xe66167887486ff0b543f4437d84d20d3a115c0a304550cfe46b80d904aa0ce219ec69506d508fe11f82fb85f61544180425b903a037c414424b84fa0c9c2d3802b0ba2092438b87230cf61cac48c85bd0496096a09ec723128a246438b867b0ba2206c17e813d14950ce64ce836e85fb169c1938b1285c702042e542c181be228a153c27d054d0966260850512d107b618284010b0e0e9a0cac19f032a01920d4c01b081a015a08bc58705ee103c2e38067022e0d2a0c3c5c70b96045e040807b04b20b02086c1c50a2a05da043c1bb046a2b0202dc27b0ade115453a8a3680a311dc1a5402784ea1c8c4a282fd0f5609ec15082fd0f560b8c3c08455004e29dc3e1402785c61e0407882750e2e24d417e87ab03f206a439d872d067e1c8c4a287b3067a11542fb8b43030e02e41b18027022e01443db40278ade0b8c3c080f108aa0bf43d582750e2e24d439681f90d8e1c8c4a285f70e32244c19f833d004e1cec5a1818701721ecc0d487dd0d3602a42ec863b03da016c1b187210c720434047898507721eda02dc2750e2e1b1c4c28437086a16dc2a98b4903d2140c1cd402784f61154078856f07f2288405e8a6313560454089802716f20ecc043805a85fb0b8c3c080f104ea1c5c49a89e306221eba171c2e30f560bf417087a685fb0bf43d882750e46246419685d105c62c3c3d542fd85c60b743d542e385c61e9c08182e704ea1c8c48c8717126a1ec42e8832d168603d439d837d0f510b8e13a8723128a23f43e1420386220c5c42341878226061c08a417183e205c42a08af482e307c459a83310692100c200817083f3024452441b9863620a445788ef10160c64189887710be09f40e982a10cd224a40ff810511ea07cc11781f1051902be16480ae821700240678408815f0b6c17184ad015e2114170887702160c4442f410b8f4a23d446b82af055623bc19c8305115e238414481b9029d02be17087a500360b6c43b408b874613041c687170e321c84363893b0cce18e44938a630c46139c0458165049e27c4085402588ae143c1c684d517de13745578553098a009405784110bc6123424781f8820b23bc101880b03a6041417c4203889222bc22b845111ae2da4470406380be018a076c0ed0e4506ae13e87170e4619ec48c894505fa0da41b589211496093411f81ab06fe00942ee406380c60e6446b405f874a2074429827d01221ffc02f852711a2140c260829903a6198c0bb8a1f1276139c1d888a280bf0eec10185d111ae017c2e343bb8ffe080c2e888d7074a20742c48839005e23421dac1d3175507a6284803f074607a2101c853074a207446880910a06165439189450405066e0cd8064874b00a403188d7062e0e6443540638086017e13481488053228c014831710d500a6166883900c6235446887ff00be00a43cc405f80be2334081805711ae025417b8257087e04741a540298ad60a2439189190e2e24d428184c111060c6c18887bd10a606240148283064226cc13381e0859b018c46a856b11a21ffc16382c9059621ac3ef879900aa0a244da8c6280bf017c16682c710d50b3602f88d100c623543ff82c9059600fc3ef87990e4601543268c6280bf018c46a88d11072017c3ef83a511ae0b3419ac3a308a2140c2b580f105121c5c3638335169216dc4db43a591a2018c46a883900be1f7c01f871705020b320eac1d507221362166c2e10f31017e0f2805e80c70b9403142138426295c311406380c60b3441c4063838e21ac3ff82e30fbe1e6403188d1114601542838263125e0e92031c591038e21ac015806311ad0eb603e81f306aa04821aec19901460d721d3c2570879031e26b8a9d097e031a0cbc197034601921cec26900850e661ce87bd06360e6440e439d8056015c4e989fb0e4624642e8839d0c9620741d2c31110a50e7601587651106274c19743998056015c468831310a61ffc0e888a2821300ac2e8832d02110e5e0e388d50ad6228c46883970d5e1c643338c690ffd0e5e0e388d50892274c3cc8397065605221cbc1a10695071e1cb88d707320bac16982e90f3220e43ef827b073a0e943318669126a17c453d833d0ffe220c0e343a585d21f7c1698839073223f4468439d87320e741cb88d705d61e64169883904f601f41d286630ffe0a6446843a5866e04ac49a8a37119a0e7e0fe85a0873b214c1cc82d305d20bac3cc81f310721f7c22481fd1146233402a88d101e20fb405a851e838f071c451439985be20721cbc14904d20dcc55043938b12171a1aac1fd075506460d1819706a900f6405801b10ee00f418b8828807b034c0e2809108b6166401e87190aaa199c52940d38a2223ba063c28b018e1592021c13901a500160218004830f021c0c84045808a061a027c045009d0cbe022832e870b01141f7401f808a007a1c1c0451211078602281e086ff01142a2425b808a096a132c04504c90df60228bde86db01141be4363808a2dca1a0c04506810d860228b2a838f01140e34191808a0642199c0450d250aee022895c844301142ef4211808a1aa20fcc0450d69077602285e4834f0114303406f808a01ba0c5c045066505b602286b082ab01142f7405b808a016a01ec0bd135a00f20a6cbff11a9041e15082a904fa214c06187ae8133028415d8a950f1500e62f38015002e003401c40938f0a)))) (q (q (q (ReplayFast.packedGroup 6 0x291c2e4405f874615ac273852708a2203401a89a501060202014c3a30a1e15ac26084e70a4e057422880b311ae00a402f881d0586074c5d588388167220c3118057066a02cc014881c8117130438b893b027e103406f808a808315ac287804118e201fc38c4041898215ac28781930e2e1c8c38c893b12322514333813f112205744d7833d04ce010422e80b9110e04c4470832710aa0c4c18887bf065e207a098c31f07d604c411a8321079502e618f840f04ce02e40da8163019a235a0b1c4c102ba0ccc066883911060b340d9881c817303343ef4041863e02540cd80410fc21f3c207832d0fd5010604a819b00820c7c05c840f107608d4170881e817306d40b18845066606cc05c41b5846a0cb4057882880830c7c3c487990f36065c19684010f4a161c12b804083370ac40b1819b05aa1e643cd81970b1e250c12b82c90f4a1e1c19981b383a60f6a0cdc7e10f0624c43ef41978f320c143cd41938ad616520b2c56b0a1e097c4d741638faa20bc16a878e82bb143c0ea41558982143c2b5813f02aa18f40ee86e505762a740e081eb0c4613a4294849c82af0b5449887e081731f3c5148788806b15ac1d184e7049e04fc05c80350c7e0ffc037843502ca055a098c5890b0e20ea07bc2d30f9d03761bf884281ab064c0cd4087810e0c64432409381260c640774093863221d2043c087063221aa043c319010e1e3406a8255133a179a043c02d063203bc18c831b10220c4c423887503a221c203bc1d309b900b63fc802d0f96037404987ed00ee1ffc04387f305ce20140468784805b037403b87ff08ae00b43f780930fda29dc40240ad85060cdc2d382ff0412058a049c0871561022620083050839021e04980dd010e1fc401687ef0fea1d0c18987a90dbe2f3c33586690d8624a440280250ff1021e044880b010e037c3ff4087810e1fe2044c805158209a404480938ffe01de03b87f88113037402185030b5a00b43f7835f0ade1d0c04981171002113404487f880ef021c06e802d0fde02b43c2856f100a0a24391894500ee1fc2043c0ad0f0a00b43f780dd0ade20141448717126a021c3f680f7019a200207bc02d0fde053c55840cd88020c1459a4087805a1fbc06e80ad0f0a15bc40282890e46251438b893514561ea418c87f31236053c052808710020c144ce40c985021c5a03bc6df00ee289a056c255076502a62498182813b0fdc24983528113022c01f403b81e207e2016c03b0fda0b1c016403b805a037404887f900761f2c168878508ba1abc391894506321ea405a80f680770b3c0164007800e065c1a7402d81ba1fcc04e802d0076174408281310fe220145608c1f073900ee402809d005a06d406e402d813a02a401682b10fe61e1440280c901ba04c4066831301ba02442cb87230bee25143fa87a9016a062405689fd0d660aa4089811902ba276413f81d7007602241b041318ba204142c483510365033604880cd01ba090c4fe8a26819b03744ec8189144d032605480930ffe1e1401680dd013a0a742248455100210042c78ac1065604c41d884408173139c275824f03d502ce126803504fe2e52054c2d50f9500b601687ff0f960b54049402d8f9600b416a8784805b027414e87f301ba00b42e881050b120c7456082690b8e2a7c29d8151069d00b604e87f10fe6037404887f50e86201401685970e46251449081c301520c7c1938b20815302442cb872312322c044a287170cf609f435980a9017227f40d585ab06d60da40c683630bb608fa016c09d0fe209f406e844908aa2004200841d005a0294281829e813b02743ff80b308062b02059c7ed019a1fb404e87ff0fe608b440587f901ba1744064880505121c8c48c831101661fc2116c7f901920a2c06e85890aca12fc005829504662014210850f070e0b2c3c2828903171c6433384d4819b0b2c3c2400b851616242b2829300160abc20440c981ba15ac2b6880108020c1401640b38c962c2204fc5d1064e183204ec7ed0596024a016c295019a1ea406e87f50e861074137802d0fda1b54064809d013e20143c2818b052208b43b180b310160d143f9832f08ba1fe20c5c0dd0fda02443d487f1145623fc38c82890ff1048603e81290241037606e826102060c5c0c587ec803f007c3fe412583e2168206ec8090fe6098408180930ffe07c406e87cb024a1fb4157899d15810986404878507761e14404822f03e60ee43ff82610f96201417287ed021e1fe21ddc2d90fdd0ee63c2880908e20ece0688ac084c30bb4404418b824a1f2c404878501ba0ba43f940dd805603744054125900a202453e83b907760ecc33485f1125204941af830f0fe20bac3c280b5077e01f41c38669125204ac40287430b422b4c22483bd09ae154c61d818b0ffe098440043bf8cd224a45d083bd8a261fe2092c80914fa20143f9802b101604943fc8513174230ec3ff847103e50eee1dc8a7d100a202451387a90fe20c643f9802b0bd6202c33485f1125204943fc851317420e1c61d87ff08e22dea092c12b100a1e1404987ff0ff2144c02a84d71582085425f812503b608aa1dcc80513ee1bd44a283b3144e307c3f843b3900a23f43f78a7d10120aa405a82d90f090ec60168c3308390e9e135834e87370c1400243998cd619a4361892914650dfe3f4837f0f460e64015805d11e9) (ReplayFast.packedGroup 6 0x30343cf80e711b604845c588a8836b005c0da41458ade05120dec82d1072006c3c440e581ca23420dac015001a06d20dbc7b705ae1e020dac0130e2503960728870836703c455641ad8b0e0d5a0aec663126a07e2059c67b126a169c19b80a113c602cc1bd8247035a03d4268852502b90326064803e815702ac3c3419b832a0d2a0cbc32113a9064e1d2881c80df01bc136418b861e21620a5c32b069504c626081308047000c3d280230f1a0c5c3c38319061e1e043c5814b05a60ba43c48783066e062c0f987d70f3d062e3c4879303fa07c43cd879915921af43cf414b80061e94011878d062e1e1c016879f03a61e8c187878b04fa1e4c287817708ae05943cc40038f3e13d413480430982062c2d681970692000c3d1801d032607c43c9879b0f321414098ca0f02621baa001c4f504d2065c003878d02961e240018792832f13d413485ad056a14ec2e385cd003a162403c87a30f12052c3c6418b832e1e8c0c585890f1213d42a0814b04d2001c3c641978b5a00740c5c53909ea09a42e3414b80461e940c5879f005a13d401187a50e6e1e3c1348043005e052c3c387190636244c3338781004a1e4a0c5c4f50f32100c3cf802d0ade09a40218127153e130401781970f0e1e4c0f4831b0622042c29389f30b99052e50e879281fb010c13484f48007000c0a587870f3e03f41c68799057e002a07ec58902961e1c3cf8003012a13d4020826906361e6c2e5831101fa101c4f9848a82971e7c00180950a12052c1c6879903da1e4417c81d30059052e001802d012a074c0208bdd0f3607b43cc40038b12000c3c5818b008605e43c883ab0f3e052c28787830b321c8c38c89450cce17ac3c3802d09ea072424280c6831715a43d2856b0ada1e6c0bcc257008504f6015813d0495008e3cf805702f200ac2e8824906be062c01680390806066c3c383110f16169c19380230f0603fc3c980d10a1e0c142c983ab0e2e19ec39580ad0b761e2429381590189066e015817903a610cc17c418b82f2092401585d10a06164c38c86670982015c1af84d5005a00e41c3828713fe0abc3c341798056015c0b2c44916d21e4208bc257022d04a6620812882c700f446b412982c604a40b282df008905960bc812902ca058c103819b031626aa0cdc0bd038d062e335862102c605e40b2820b0a02062c468819b0326236a0cdc0f1089e04520c5c66b0c4205940b1820b0a26062c22481fd12a204520c5c16303ca04ac28085a082f307940b1812b0a020492094c163025203bc015816d0a2622ba0b6c8ef005621c20b2c1e502c604a40b280ef00561e9417281bd03e505960b182eb0f26144c3cf4163985223b20aec72b02da0f3c11084cb0b861b841bd842b093104a60948513115a080415881db03ca04fe09c813f03f504a628081e503b60ac410088ed02ba04a4077415d82720804096813f84a60eaa094c13903f604a40fa88d117f2039600d879e81b71e6c00d88cc811f023c1ac40bb9046143c40b40b385060cdc4f640ab808a209c22e8816808b01140f98ad5102e208c09f838d0b220204414802b1022011417487cd05d61e1c02a851305a620340f984490e8e03c41fc8b23017602ac05b80b30e3a12540bc80db03920c5206dc3f901e2169c141833713c6131c338836d1226199c06d841081671644040882900562044169880d05d61e1c0788162808b205c2c88081105200ac408815d0a3a1f340598787008a2074169880d01ce321a022c15d0a3a1f3441180e503920112072c817104602cc3c3815d0a3a1f3402a8591010220a4015881105a60ca4406404582ba14743e68823037e073c2f080b30f0e02dc411881708b2057428e87cd00aa02542c88081105200ac408881305a6167c2ce880d1716207c0b28115008a03942958443130e0fdc4ed416581661e1c0ae851d02ca1f320aec15d0b220204414802b10220b4c40688170326207c5c5818a832716041cf418b85d21f320b1c6cf02c619e44f1880e82f316440b1842882cb083c30e41638b220204414802b061e2042098c57707461b1c49d8217124d02e61a385c8810302e4040878702f204c43e640b9817205760598786817302e440885910262017205cc2e905d60b4c3e6878701722032098c131027f20740f880d1157104c6411801b10220b4c016880d039202e440b81f300aa0ca205cc20103fa0d5440b881f171604b2059c22f0101022e0e487cc81030b64045808110522bd429c88788117208c040801d15ea040c11487cd101a022c0e4802c8117205c18f850105d6204408182290f9a07cc045881f01662824131802c816702543218645126a199c0db825901ca254c40e408b83ca00b413181c9042502062c8802b05d62042034c3d90f560a64016405f9456193a020c50f0ad611442cc84c10a1e062a01ac4c10ad6010403487190cce0574391891911221c5c49d86230d8e114428789af04ce017c0e08c7d0069017e2b58041061a01a2014c0410ad601a438b893b0e461c6433389191122143c22884c102ba188c3638813005226bc133803503822a72014c56b008201a4391891911221f344a2850f067a06d40b280410ad601a438b893b0e46251438c8667123222442878451011600a41d184c109ce149c0ae86230d8e07fc54e84d518fa07041c3805f05020cf43c3831f04aa)) (q (ReplayFast.packedGroup 6 0x1eb43e4802705361efa01ec03d0059004e01687b100261e9c01ec7b1007a0c7c188821f0f5e0c9c3e4401380761ef400982e105921e043d680010f8e09d438b893500761ef418887af029e02243df403d84c600043e382750e4624641b485d10f9200f4021401381b2033c0708013044500ee0238053008e013c3d6803b03521f241a8821e80a70c3c3d8404f805a013c00087c704ea1c8c4a2804714da0c443d5404f8f86013c00d87a70f020b843d580010f8e09d43918945046a00b2027c7b1061e011e206804f0f560f6406f87c900361e0458483170f5e00ec00087c704ea1c5c39189351232193402387ad0ade0c8414182b70572087c0be835b0f8608f417087a704c604a40e489b30432056c1324047809e1eac02383d8809f1f0c3d780010f8e00b40768274808f006c1658780807b09a43dd403b80021f1c13a87190cce0c0a01bc0a701d50086198834f065611da00fc8ef000223d400f88d7007a1fac057803b1051007e00f81b90f92062443b800111ea040c0168165062e23bc45780371051007e01681b90f92007c4148047000223d405787eb11361df418880d310be0c5c47788770392008413184790806013c37a8c69018e0e6c422865511c1013e13189190cb20d9c56e823b046e0c9419181a700c2089c1084047800223d400f8829015e058c3f5403b811a22ba00fc8ef115e007c00088f5005a00de28783708067000408288f4803f00043da88f4803b02d4078805507d90006016803b0002164400e80ef005605c4146401d803e0b7c02282d3009e00ec04a8033008e00744548833114a00dc5c381c6803b011c01982df008a0b4c027803b003a20fc41d80e715ce071a00ec0470066007c00e82df008a29bc048804f0076000413d81e5030a190c322893511fe014c470830f0131014e16f804504f60254169804f00762e1c1cb80bd0549011e019801f003a0b7c0228a6f05a6013c01d87e50f9e1f643f080e7038e02f40e04033803e007416f804505a60d7c02780010b22011c01987cf01e2024c3d3830f016a0d94214403385a6007c21282df008a013c019842505be0114169804f0076014c5c58ae7038e07c40688a98808f2f94422401f85be011404882d3003a013c000819d038e02f40f981fd048a011c19d801e808f0b7c022819d009e00741d58245033a071c16f8045009e00745378a010cc624d405e812b00fa0b4c2c8844f07f20c3c214837b097e02c40ed80a101ee20fc0238832803f211447788af003e238200ec03b0002164428e82e901de00ac146801d0249013e011803b85da013c0008591045e0bac077816d00561fac172804503e603bc0008591005622bc1588171021e00ea027c0010b220bac077802b05b2211201dc19304ee20e2019c8331152229407881e502ba23f2000c03301de164401d80810002080402782ef00ba0d44214806f0a0201b43cf88a900aa00b40e282630432191447f8a1480db00cc01d80810002013c036805d04020bbc2c88351183e10a2037c5ed007600cc0008201009e0bbc036805d0b220d44214808103e2307c072406d800208041d6405d8afa013c01980ef0b9609a40da404f8afa08bc02785c90b9614d4142819500ca0ad4198404f845e15f402782690b8e14d40cd404f863e08bc0fb82d9000200ec0408a990fae06ea000c03301de164402e8001138a1f62000c06d006603bc2c8805d0afa16b4027806f05da08bc57a807900e2171c0008535032901e629f85c700e309a4577406f8b5a1e643c181f1041901b601980ef0b2201740fb822f01f9013e01980ef0b2201742be85ad012a013c03682ed045e1f8412b85c7087e2bd429f811d000101b62be879b0f0607f420b404f806603bc036859100ba16b4037804f15e901be28e87e480db15f42828130809f08bc011403b8afa0b9401980ef0046006c1d281f100da0aac1ef4033806600ec17487d8807701bc051803305a620cc0f282010a4e04840278987114a1bfc33c82eb05be1e4c01d808080df15f401985910172269c2e48429063e0d3403c807110660a0c15a85430a3a01f409087d905be28440408c030ce1014e46d8c850f3d00ce0df812102860eac09f8201025a144c0e6835f0b5a0bac047827b03ca24cc01981150f36186404b8213075e03d437f824300a625141a0829900dd04560a1813f07560804096808f06860bac16980b5063206da047c2eb05a6050c1d5813f040204b441d8789011e02d418c87ac811f0e8c0e684c10a26114c02a8adb07220ebc0f181df105e0aa451a866b0c4218e408a808f06c1050e17482d305d6039c0e381430f9e2b9c3c4414385d2013a09fc2e901ee0eac09687e1027e0bac3c1413f84f213041d180910afa03c4229813f063e2fec33a86770c6e1a9c27384370a4e124c2e3413f84f213042be8142803f114c1fc801e809f0bac0278793009e0b7c04081210562039c0e3813f014621fc27a413f8f060d0c06189de809f0b7c04081210562039c0e380bd009e2b9c09f802d03a6070209fc0a310fe2bba027c2b101ce071c05e87d9147600dc331812d014604fc49a81db03ee156c1ca8b0c806f02f45598037039a013a0e0c259125626aa090c121037f0b7c040412185d21f941b982eb043e00b453782d3115220fc090827b0f3e061432288ff0549048610082b10afa) (ReplayFast.packedGroup 6 0xd241a58067005e235445683f10a76006c03d8187035a011454b844b007d0066005856b00e6011c281802d0006012c0e985990e32199c03b8017001a005450c8019141e1c5203bc26901a2064c50780d680e701cc12b8269188a114450c40738006049c4e9802301ae114422b81171199012e005856b008e140c0204047800606ec134812706920d2c033802f11a222a41f88043803601ec01f8186808315ac5cc400b805a000409c804302f209a42f384810376005c0068015188a15b4071838103b208ac112850103b6286457784510015000e00084490006095c134802d0bce12040dd8017001a005462281b50ada038c1c08255143205242878041027208941158aef03b6002e13181c9173d000e22480010086000c1f882b50036002c12a82f701ae09cc017807b008e00fc29d85c6807f0c7c02180010aba1714022802d0746012c476883f0ee2223c42c82830a120e8c02084790916048c01f87170e4224d433d863905720adc17d83b701e6079c113838f07120e0a025c4c10a0a0e343524041890201040dd402f8a76173200dc58905c5002e00182c50002006c29381ad0b8e1734028855d0016122c0da85e68037010c04a8001003621d443885e710ca09c426081e902a621b200dc043012a06d40a98003036a0b140008051153e100c29d85cd001705d4178831b00e9000e005840f0b9617342ae8535005e000c032834f032a05ac24581b480070d3c03984490016103c2e585cd005e14d42c4855d000205fc06a81950026000c0da801b0916012c17880758622042c09a404b874a207446681bd1592063a017c52700860004139887510e221b426081e910c9002e021800100ee01d4017834f02fe067c06a804b10d6179c03e800a8097004c001800110ea010c4388503098215ac4308083063e112420680b701020d440de85990e2e1c8c49a893b0bee044c08c80f1008a149c27488650566012c0f04081881a010c039890f0bce020420380950236122a040c00108ed00be03b802f00360204011402f80ee00bc040c19f069d00be03b80750086000401681b506fa0354005835100fa0e9446a881d107200bc072407d86122a7a005c90f008e100c005831c80ef000403d8077008e09541a7816f034a05440438a9f036901de03b801b0046047c1a740778086000443a88610ea621c4281834f030e15742c3886d0bce122c0a88013011a2192020c38d0081011e46a806310d501160d688a5008a09a40d68c44808b00040d688df0086287438c8667013500d60228826805700ac43a40058102001418887d0800b023c03e87df0122024c3e78099000a1f9454185990e46246401a809705961e0c03b860c806b01f43ef80930f9e02643f287d9012a00d406c815708460e1c020403580fa1f7c04987cf01321f9401687d9011e1e0c0c480350ba2007c023800b024e1f841fb80a88133023c03e87df04aa1e0c0c483050fc215b43ec80930f9e00b404887e51506166438b87230d8e246404c8035098207a42e8801f0a4e002c2c4809d0b8d026612a878303120c143f0856d012e0cf403bc64b063e01da04bc5d10e7a007a049c07d0fbe15bc049830504aa1f843c187d9029e24d438b82890fc9024e03e87df01220ce406c878306420a0c04787e515060ab40a2801f0fc2011c1cd409181221f8422887d8812301f43ef80c10f0611743ec40058ad615b400287e0811f0c6c009407d881a020406f801f00fa1f8400d878306be045a03ec07d0e7e1f5418d80130fb201e43f2808d889a15b4012c5990e32199c489802481030c5c3e9407d80021fa203cc7d90a1e1f9203bc21f003d01c62a984d1082901be0e98091010a1f62036c2e70fb200cc16887ce80bb007c20680df00ba115c43240698122059a02ec01f081a037c04888650a1e01742cc4061897e1304008405d871a143c38c866700ed014e0618c348067143c1da40278626004a00fc01f006620a200fc027003d013e0c48012804f0c4402788ef015e1fac45782cb14620cfc22b86af0e32199c489889b0efa217c0dc8025004d007e00f87a4809f000447a403b87521f4416d880e8027009c3d7830f0025009e3e180010f8e09d4391894500260d7c03440138f621f0c02987c9005a00043e385d1009e004c0308723128a1c5c395856b004e16f44f585a70f5e0c4448b87aa804f004c02987c900da14ac02e817f0f621f0c01680010f8e013c38c803b0f7a1edc3338717127615ac3d9849302be0d2c1a7830504aa0fc43df8781004e01041d18495031a0e2c0bd815480db01740bf87b10f86014c3e480010f8e1744027801300761ef43db80610e2e1cac260856b0b7e07a424987bf060a0d2a030c7b10f86014c3e4802d00021f1c2e8801300c20a1c3d540618f621f0c02987c9005a013c38c832d0f5a199c00982c918d21e9a02ec7b10f86014c3e4802d00021f1c2e8804f0e32199c39189450026140c2b5833d064e1ebc18887ab03a6267a029c0010f8e1f0c00984c10ad600ec3de80470f761efc134812704aa1e043db80c903d21eb42938392809f000413a87c6808f02540f6401380261eac016812f0f5600043e382750e32199c391894505420aa42aa80a50f8600ec3de84db0f760e1c4ff403d8ba204f42d383270355004e01d87bd00021f1c0098161051e00f43d382c9017e))) (q (q (ReplayFast.packedGroup 6 0x246c41c4011816e02d440e400f86320012005c0050632004417b8005062e0004004802d0026002c0098005062e000c00882f7060e0024007801108920014016801503a60c3c1d4827d02ee31040364015800e001401683170006004417b83070892002423c801f11a222a446d818b07f2030c447827d03de0a8c086848f0cc619ac47f87e50d861c6416a8999143a1664059883e802300040038005005a0c5c00481a102960d2c1358331056a0c64009800b00ca124c1d58003060e0c3c007801111a222a442c88db08ae09f41fc810d03061f940cc81b101d100460e9810711fe1c6400888a3119a143c128401180b201a4036400f90261d1c4118193103e205c226850f0049002e476803511be22b446a80c300a624940244009800e00bc0668005061e0c640098317005a0004001801f0046002447680350852237c45680b503a60a9c33489290be219ac310800108a607fc00587e900aa0a5c34c801d0a26225410a81810e5209741c2400b8002080406e833706f100260038005062e000c00f856900460c3c18c8013005a11e400484490756002c3a38823101e205c40f82890a1e1c5c3918719126a17dc3338205101a003c1c5839100220b3c3e640119596015401b836c801f135426e80610115002e0028003003e15a418783190026017c33188ff126a1c642cc800b059e003c1d4850f1066229419b8bfa801f216446d8205107d00260688006800b00040038003003e00ac0028009001e100c00885d1002a20341968017004602ac4fd87170e4619ec3958919015a0dac014880e802f001c017800e802b001c0078015005e008a00ac003003e00040158011000e003c0168009002a20bc3a5883f00320ddc18980130066005c197401983a608e4419401788aa20ea00ac5d1080609ec196810909ee016c4fd86b300261c5c05283130cf61cac04480ad10a90046003800f005a100c00480010006007c015800510e2204441681d304f60a843348929002a0c2a007c0090002001c001801f0056001400780170ba2015c06f80630206207441c832d09ee016c00980db0656231a004c0010006007c018801b0012004402b810308ed0046016800910d600144088003003e0004007805d0055002600d80310002000c00f802b000a09540168023001221c4408886d10ca044400c40098006007c00d82550046001c01684030892000401580050ad217444fd87170e4619ec39589190012050401383270b4e2bcc1b484930916048c18082fd05fe08c442488228013001c00080310036002412a8005002200f401c400984aa100c0b9800904d62a7a01ec01b0892000c00f8255004600040158007000a27ec39189190ba200c41d5802d063e0dac1b4817f0312098c0098313007a03fc0ac80c50a760e9c1ae403d8fa21cfc3ea803d0f990046018801b0756095400280010ac2004417a40298626013a004c255156e04040048408804f1744013818900260c4c407828710b1009e4fd87230bee174420c8029050e223c42c832f004d00a640b8029104500e615e82f48037001c068802d003600c40028003003e0004015800f0072207446688a30a1e006201cc00f0ad2037c408804d10c9006e0028003003e0004015800701a2006a018c0070656101c2c78031004603ec17b8440806300140018001006600b401880070656101c2458151069500c600f8031005500ce08180070656101c24580050006007c000802b005a0c7409980310696019c0d24031803e1124182800f0062074c12082c110c900c612d8810800b000c00f80010056001c01880050656101c245831b002615a401c814b08920c1400783a501be00ca01cc0130ad205ac03a800f074a037c22d8033816e00ca002c00100620014001801f074a037c015831b002602dc22d800f0ad200ce0d78864802b044443240058062001c18d8013062200b40018103003e000401585690f220014438809f10b10016081801f000200ac3c88569002a17444fd818913b21c8c131891901f2001200ac01f000200ac0818791080615a4101886d10ca044400a882d00662e5c063403385920872018c007004600bc011829d0006007c0078057074a2604001801f000200ac2b4821d010a2192017c40304aa2cd200dc00f00ae005e408886b00ba00b2003c003003e001c01c4015832e0a0c0a2400f90e2037c46840078002001c240400b988201e2003c00b0002001c240400d8ad2008c02f88ff0e3216640b4844913a61e4445484010982074c3164007805a06ec00b800d002a001c007802f00622a6400d8aef05b60ed455c401b8006007c2b480070046003400b8015001e00bc0188a99037600b40e483b5157200cc00d81488067005400b800d019604ec18284090622286462280a516aa01540d94031801a005c00a838101c606ec016801115de0724163884902ee2ae2017c00d002e0054003800f037600b4020803103a62bbc16d8ab8800f001c16e8ab8800f001c0a481bb005a000c00f856903a6006e0428a18800f09541b740038002000c0168317000e095c1348c45090206ec55c800b0032008c1688a1915321144019401983a6115417c40078006001c035802e801706ec2878a188007000c005801b0ad601cc00c85e704d2049c1a4834b00ce21ac43283f1008600ba00dc00b000600042408269024e) (ReplayFast.packedGroup 3 0x8040068137088e0e84008400d8046274c2b481410b32003438c8823032601fc40b4015800a0024001801f0016008c00780130ad20c5c0168001059e00646088c41181201bc3f24011802202ec02f83770cc619ec00a8859107e169c4f040158076143c2d3895505fd00464e980110b321c8c39089450c72017c00a88231522205a00bc01b000a0024005800f0026000c00f856900460c5c016801913a60c5c00885990e461c644a289130cce0b3c00a8017061e017a00dc001000e00240058021000a14040a081908033274c00885990e461c644a289130cce006440e821b0fbd00660a3801790462fbc40b4015903a)) (q (ReplayFast.packedGroup 2 0x14187800300120004005801108ee001415a81a30661000e002837500220eac0048001001611dc0078013000e001418b802d0006007c19880510a8214ec1358065001a03140d881cb05e5004600780130006007c2b4800b0046001c002831700020024016832b080e122c091801707e200544a6830f05e6) (ReplayFast.packedGroup 1 0xa0c5c0058023000600d40008009029a00b447681d311aa22b41c68459186a0e6433586690d8624a403884da8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862650 : (runProg 6 (evenMask 217) (s1862650,get4 s1862650 0) p1862650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h92 h100 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u30 := (R u94 Z1500 94)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have good : Claims4 f s1862650 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4009 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,(R u121 Z2093 121),Z3372⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3595⟩,⟨Z541,(R Z1471 u30 30),Z2647,Z3820⟩,⟨Z759,(R u101 (R u65 Z1698 65) 101),(R u121 Z3028 121),Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4027 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,(R (R Z2168 u110 110) u122 122),Z3437⟩,⟨⟨(R u65 Z424 65),(R Z4104 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2411,Z3651⟩,⟨Z594,Z1554,(R u37 Z2714 37),Z3863⟩,⟨Z803,Z1765,(R (R Z3099 u122 122) u128 128),Z3955⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R u7 Z1135 7),Z2219,Z3506⟩,⟨⟨Z458,Z4122,Z458,Z458⟩,(R u92 Z1373 92),(R u57 Z2490 57),Z3712⟩,⟨Z656,Z1577,(R u120 (R u118 Z2897 118) 120),Z3900⟩,⟨Z871,Z1844,Z3236,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z267,Z4065,Z267,Z267⟩,Z1187,Z2250,Z3550⟩,⟨⟨Z486,Z4146,Z486,Z486⟩,(R u92 Z1434 92),Z2604,Z3754⟩,⟨(R u7 Z716 7),Z1615,(R u121 Z2943 121),Z3919⟩,⟨Z922,(R u37 (R u7 Z1962 7) 37),Z3325,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4014 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,Z976,(R u121 Z2106 121),Z3385⟩,⟨⟨(R u7 Z340 7),Z4088,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1253 57),(R u101 Z2320 101),Z3610⟩,⟨Z550,(R u94 Z1476 94),Z2655,Z3825⟩,⟨Z770,Z1723,(R u121 Z3038 121),Z3943⟩⟩,⟨⟨⟨Z61,Z4033,Z61,Z61⟩,Z1041,Z2179,Z3446⟩,⟨⟨Z443,(R (R Z4108 u100 100) u114 114),Z443,Z443⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2418,Z3658⟩,⟨Z609,Z1558,Z2817,Z3875⟩,⟨(R u1 Z814 1),Z1791,(R u57 Z3123 57),(R Z3961 u86 86)⟩⟩,⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R u7 Z1143 7),Z2223,Z3512⟩,⟨⟨Z470,Z4130,Z470,Z470⟩,(R u92 Z1422 92),(R u57 Z2503 57),Z3718⟩,⟨Z667,Z1586,(R u57 Z2921 57),Z3904⟩,⟨Z877,(R u37 Z1880 37),(R (R Z3259 u125 125) u128 128),Z3979⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4069,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1199,Z2256,Z3568⟩,⟨⟨Z496,(R Z4152 u48 48),Z496,Z496⟩,(R u92 Z1438 92),Z2616,Z3769⟩,⟨Z728,(R (R Z1628 u28 28) u30 30),(R u57 Z3000 57),Z3923⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),Z3331,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4019,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z991 u28 28),(R Z2138 u58 58),Z3408⟩,⟨⟨(R u71 Z367 71),(R Z4092 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1271 121),(R (R Z2353 u48 48) u62 62),Z3616⟩,⟨Z564,(R u126 (R u94 Z1533 94) 126),Z2662,Z3837⟩,⟨(R Z782 u48 48),Z1728,Z3052,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1077,Z2191,Z3465⟩,⟨⟨Z450,Z4114,Z450,Z450⟩,Z1341,Z2434,Z3665⟩,⟨Z635,Z1563,(R u120 Z2837 120),Z3883⟩,⟨Z833,Z1820,Z3220,Z3965⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,(R u71 Z1167 71),Z2231,Z3524⟩,⟨⟨Z477,(R Z4134 u114 114),Z477,Z477⟩,(R u92 Z1426 92),Z2544,Z3727⟩,⟨(R u94 Z681 94),Z1592,(R u57 Z2925 57),Z3908⟩,⟨Z881,(R u101 Z1895 101),Z3271,Z3983⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4073 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 Z1226 120),Z2265,Z3574⟩,⟨⟨Z503,Z4159,Z503,Z503⟩,(R u92 Z1443 92),Z2626,Z3780⟩,⟨(R u71 Z740 71),(R (R Z1632 u28 28) u30 30),(R u57 Z3010 57),(R Z3927 u114 114)⟩,⟨Z945,Z2011,Z3335,(R Z4001 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z996 u28 28),(R Z2143 u58 58),Z3427⟩,⟨⟨(R u1 Z398 1),Z4098,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),(R Z2404 u48 48),Z3632⟩,⟨(R Z572 u28 28),(R u126 (R u94 Z1542 94) 126),(R u120 Z2680 120),Z3859⟩,⟨Z797,Z1735,(R (R Z3076 u28 28) u58 58),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4041,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1100 u30 30) u54 54),Z2196,Z3479⟩,⟨⟨Z454,(R Z4118 u48 48),Z454,Z454⟩,(R Z1364 u28 28),(R (R Z2485 u110 110) u128 128),Z3696⟩,⟨(R Z651 u69 69),Z1568,(R u120 (R u118 Z2886 118) 120),Z3896⟩,⟨Z864,Z1840,Z3232,Z3969⟩⟩,⟨⟨⟨Z163,(R Z4059 u114 114),Z163,Z163⟩,(R u71 Z1175 71),Z2238,Z3534⟩,⟨⟨Z482,(R Z4140 u48 48),Z482,Z482⟩,(R u92 Z1430 92),(R Z2565 u58 58),Z3743⟩,⟨(R u7 Z707 7),Z1598,(R (R u57 Z2929 57) u58 58),Z3914⟩,⟨(R (R Z915 u86 86) u114 114),(R u37 Z1907 37),Z3319,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4079 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,Z2276,Z3579⟩,⟨Z519,Z1462,Z2643,Z3786⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z3014 57),Z3933⟩,⟨Z958,(R u57 Z2067 57),Z3341,(R (R Z4005 u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4010 u48 48) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,(R u121 Z2096 121),Z3373⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,(R u57 Z1248 57),Z2299,Z3596⟩,⟨Z546,(R Z1472 u30 30),Z2649,Z3822⟩,⟨Z761,(R u101 (R u65 Z1703 65) 101),(R u121 Z3029 121),Z3940⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4028 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1025,(R (R Z2169 u110 110) u122 122),Z3439⟩,⟨⟨(R u65 Z431 65),(R Z4105 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2412,Z3652⟩,⟨Z599,Z1555,(R u37 Z2716 37),Z3864⟩,⟨Z804,Z1773,(R u57 Z3116 57),Z3957⟩⟩,⟨⟨⟨Z152,Z4047,Z152,Z152⟩,(R u7 Z1137 7),Z2220,Z3508⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1379,(R u57 Z2493 57),Z3713⟩,⟨Z661,Z1579,(R (R u120 Z2910 120) u128 128),(R Z3901 u86 86)⟩,⟨Z873,(R u37 Z1873 37),Z3237,(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4066,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1193,Z2252,Z3563⟩,⟨⟨Z487,(R (R Z4147 u48 48) u114 114),Z487,Z487⟩,(R u92 Z1435 92),Z2607,Z3756⟩,⟨(R u7 Z722 7),Z1616,(R u121 Z2944 121),Z3920⟩,⟨Z924,(R u37 (R u7 Z1971 7) 37),Z3327,(R Z3992 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4016 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z2112,Z3386⟩,⟨⟨(R u7 Z341 7),(R Z4089 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1265 121),(R (R Z2325 u110 110) u125 125),Z3613⟩,⟨Z553,(R Z1499 u125 125),Z2656,Z3830⟩,⟨Z772,Z1724,(R u121 Z3039 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1046 u5 5),Z2183,Z3452⟩,⟨⟨Z444,(R Z4109 u100 100),Z444,Z444⟩,(R u94 (R u92 Z1315 92) 94),Z2420,Z3660⟩,⟨(R Z621 u5 5),Z1559,Z2824,Z3880⟩,⟨(R u1 Z817 1),(R Z1813 u100 100),(R u57 Z3124 57),Z3962⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,(R u7 Z1145 7),Z2225,Z3514⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R u92 Z1423 92),Z2511,Z3721⟩,⟨(R Z673 u30 30),Z1588,(R u57 Z2922 57),Z3905⟩,⟨Z878,(R u37 Z1882 37),(R (R Z3260 u125 125) u128 128),(R Z3980 u86 86)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4070,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1205 u56 56),Z2259,Z3569⟩,⟨⟨Z497,(R Z4153 u114 114),Z497,Z497⟩,(R u92 Z1439 92),Z2618,Z3775⟩,⟨(R u71 Z733 71),(R (R Z1629 u28 28) u30 30),(R u57 Z3001 57),Z3924⟩,⟨Z938,(R u101 (R u71 Z1997 71) 101),Z3332,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z992 u28 28),(R Z2140 u58 58),Z3412⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1274 121),Z2382,Z3617⟩,⟨(R Z569 u28 28),(R u126 (R u94 Z1536 94) 126),Z2663,Z3841⟩,⟨Z788,Z1729,(R Z3073 u58 58),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4038 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1079,Z2193,Z3469⟩,⟨⟨Z451,Z4115,Z451,Z451⟩,Z1355,Z2479,Z3666⟩,⟨Z641,Z1564,(R u120 Z2839 120),Z3886⟩,⟨(R u65 Z849 65),Z1822,Z3221,Z3966⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,(R u71 Z1171 71),Z2232,Z3528⟩,⟨⟨Z478,Z4135,Z478,Z478⟩,(R u92 Z1427 92),Z2551,Z3733⟩,⟨(R u94 Z684 94),Z1594,(R u57 Z2926 57),Z3909⟩,⟨Z882,(R u101 Z1898 101),(R (R (R Z3285 u48 48) u56 56) u62 62),Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4074,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1227 120),Z2268,Z3575⟩,⟨⟨Z509,Z4161,Z509,Z509⟩,(R u92 Z1444 92),Z2633,Z3782⟩,⟨(R u71 Z742 71),(R u94 (R u92 Z1633 92) 94),(R u57 Z3011 57),(R Z3928 u114 114)⟩,⟨Z947,(R (R Z2035 u48 48) u56 56),Z3337,(R Z4002 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4024,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1001 92),(R (R Z2164 u110 110) u122 122),Z3432⟩,⟨⟨Z410,Z4101,Z410,Z410⟩,Z1282,(R Z2406 u48 48),Z3641⟩,⟨(R u92 Z575 92),(R u126 (R u94 Z1545 94) 126),Z2682,Z3860⟩,⟨Z799,Z1736,(R (R Z3078 u28 28) u58 58),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4042,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1102 u30 30) u54 54),Z2201,Z3500⟩,⟨⟨Z455,(R Z4119 u48 48),Z455,Z455⟩,(R Z1365 u28 28),(R Z2486 u128 128),Z3707⟩,⟨Z652,Z1569,(R u120 (R u118 Z2888 118) 120),Z3897⟩,⟨Z865,Z1841,Z3233,Z3970⟩⟩,⟨⟨⟨Z164,Z4060,Z164,Z164⟩,Z1182,Z2239,Z3545⟩,⟨⟨Z483,(R Z4141 u114 114),Z483,Z483⟩,(R u92 Z1431 92),(R (R Z2566 u54 54) u58 58),Z3745⟩,⟨(R u7 Z710 7),Z1600,(R u121 Z2936 121),(R Z3915 u100 100)⟩,⟨Z917,(R u37 Z1910 37),Z3321,Z3988⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4080 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3589⟩,⟨Z529,(R Z1468 u30 30),Z2644,Z3789⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z3015 57),Z3934⟩,⟨Z961,(R u57 Z2070 57),Z3351,(R Z4006 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4011 u86 86) u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,(R u121 Z2100 121),Z3382⟩,⟨⟨(R u7 Z335 7),Z4086,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1250 57),(R u101 Z2313 101),Z3608⟩,⟨Z547,Z1473,Z2650,Z3823⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),(R u121 Z3036 121),(R Z3941 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4029,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,Z2170,Z3443⟩,⟨⟨Z440,(R Z4106 u100 100),Z440,Z440⟩,(R (R Z1312 u28 28) u58 58),Z2414,Z3653⟩,⟨Z602,Z1556,(R u37 Z2719 37),Z3866⟩,⟨Z805,Z1787,(R u57 Z3117 57),Z3959⟩⟩,⟨⟨⟨Z153,Z4049,Z153,Z153⟩,(R u7 Z1139 7),Z2221,Z3509⟩,⟨⟨Z462,Z4126,Z462,Z462⟩,Z1393,(R u57 Z2497 57),Z3715⟩,⟨Z663,Z1580,(R u57 Z2919 57),(R Z3902 u86 86)⟩,⟨Z875,(R u37 Z1874 37),Z3255,Z3975⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z4067 u100 100),(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z1194,Z2253,Z3564⟩,⟨⟨Z493,(R Z4148 u48 48),Z493,Z493⟩,(R u92 Z1436 92),Z2613,Z3757⟩,⟨(R u7 Z723 7),Z1626,(R (R (R u121 Z2945 121) u122 122) u125 125),Z3921⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),Z3328,(R Z3993 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z2117,Z3388⟩,⟨⟨(R u7 Z342 7),(R Z4090 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1268 121),Z2336,Z3614⟩,⟨Z557,(R u94 Z1529 94),Z2657,Z3833⟩,⟨Z775,Z1726,(R u121 Z3040 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2185,Z3456⟩,⟨⟨Z446,(R Z4111 u100 100),Z446,Z446⟩,(R u94 Z1320 94),Z2427,Z3661⟩,⟨(R Z625 u5 5),Z1560,(R Z2829 u56 56),Z3881⟩,⟨(R u1 Z823 1),(R Z1814 u100 100),Z3211,Z3963⟩⟩,⟨⟨⟨Z157,(R Z4053 u100 100),Z157,Z157⟩,(R u7 Z1146 7),Z2226,Z3515⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,(R u92 Z1424 92),(R u121 Z2529 121),Z3722⟩,⟨(R Z677 u30 30),Z1589,(R u57 Z2923 57),Z3906⟩,⟨Z879,(R u37 Z1885 37),(R (R Z3261 u125 125) u128 128),Z3981⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4071,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1206 u56 56),Z2261,Z3570⟩,⟨⟨Z499,(R Z4155 u114 114),Z499,Z499⟩,(R u92 Z1440 92),Z2619,Z3776⟩,⟨(R u71 Z736 71),(R Z1630 u30 30),(R u57 Z3002 57),(R Z3925 u48 48)⟩,⟨Z940,(R u101 (R u71 Z1999 71) 101),Z3333,(R Z3999 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z994 u28 28),(R Z2141 u58 58),Z3424⟩,⟨⟨(R u1 Z389 1),Z4094,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1276 121),Z2394,Z3619⟩,⟨(R Z570 u28 28),(R u94 Z1538 94),Z2667,Z3854⟩,⟨Z791,Z1730,(R (R Z3074 u28 28) u58 58),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1088,Z2194,Z3472⟩,⟨⟨Z452,Z4116,Z452,Z452⟩,(R Z1362 u28 28),(R (R Z2482 u110 110) u128 128),Z3670⟩,⟨(R Z646 u69 69),Z1565,(R u120 Z2841 120),Z3889⟩,⟨(R u65 Z853 65),Z1834,Z3226,Z3967⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R u71 Z1172 71),Z2233,Z3530⟩,⟨⟨Z479,Z4137,Z479,Z479⟩,(R u92 Z1428 92),(R (R Z2562 u54 54) u58 58),Z3739⟩,⟨(R u94 Z690 94),Z1595,(R u57 Z2927 57),Z3910⟩,⟨Z883,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3317,Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4076,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u120 Z1228 120),(R Z2271 u100 100),Z3577⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,(R u92 Z1446 92),Z2641,Z3783⟩,⟨(R u71 Z745 71),(R u94 (R u92 Z1644 92) 94),(R u57 Z3012 57),Z3929⟩,⟨Z950,(R u120 Z2057 120),Z3338,(R Z4003 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1005 92),(R (R Z2166 u110 110) u122 122),Z3433⟩,⟨⟨(R u65 Z415 65),Z4102,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1288,Z2408,Z3644⟩,⟨(R u92 Z578 92),(R u94 (R Z1547 u86 86) 94),(R u120 Z2691 120),Z3861⟩,⟨Z800,Z1737,(R u92 Z3087 92),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4043 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,Z2217,Z3501⟩,⟨⟨Z456,(R Z4120 u114 114),Z456,Z456⟩,(R Z1366 u28 28),(R (R Z2487 u110 110) u128 128),Z3708⟩,⟨Z653,Z1571,(R u120 (R u118 Z2889 118) 120),Z3898⟩,⟨Z866,Z1842,Z3234,Z3971⟩⟩,⟨⟨⟨Z261,Z4062,Z261,Z261⟩,Z1183,Z2243,Z3547⟩,⟨⟨Z484,Z4142,Z484,Z484⟩,(R u92 Z1432 92),(R (R Z2567 u54 54) u58 58),Z3746⟩,⟨(R u7 Z713 7),Z1603,(R u121 Z2937 121),(R Z3916 u100 100)⟩,⟨Z919,(R u37 Z1912 37),Z3322,Z3989⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4081,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1242 57),(R u37 Z2285 37),Z3591⟩,⟨Z535,(R Z1469 u30 30),Z2645,Z3791⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1678 1) 37),(R u121 Z3026 121),Z3937⟩,⟨Z964,(R u57 Z2074 57),Z3352,(R Z4007 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4012 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,Z974,(R u121 Z2102 121),Z3384⟩,⟨⟨(R u7 Z339 7),Z4087,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1251 57),(R u101 Z2317 101),Z3609⟩,⟨Z548,(R u94 Z1475 94),Z2651,Z3824⟩,⟨Z769,Z1712,(R u121 Z3037 121),Z3942⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4031,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1032,Z2177,Z3445⟩,⟨⟨Z441,(R (R Z4107 u48 48) u100 100),Z441,Z441⟩,(R (R Z1313 u30 30) u58 58),Z2415,Z3656⟩,⟨Z605,Z1557,Z2806,Z3868⟩,⟨Z808,Z1788,(R u57 Z3118 57),Z3960⟩⟩,⟨⟨⟨Z154,Z4050,Z154,Z154⟩,(R u7 Z1141 7),Z2222,Z3510⟩,⟨⟨Z467,Z4127,Z467,Z467⟩,(R u92 Z1421 92),(R u57 Z2499 57),Z3716⟩,⟨Z665,Z1583,(R u57 Z2920 57),Z3903⟩,⟨Z876,(R u37 Z1879 37),(R (R Z3258 u125 125) u128 128),Z3977⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1196,Z2255,Z3566⟩,⟨⟨Z494,(R Z4150 u48 48),Z494,Z494⟩,(R u92 Z1437 92),Z2615,Z3763⟩,⟨(R u7 Z725 7),(R (R Z1627 u28 28) u30 30),Z2999,Z3922⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),Z3330,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z2132,Z3390⟩,⟨⟨(R u7 Z343 7),(R Z4091 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1270 121),Z2347,Z3615⟩,⟨Z559,(R u126 (R u94 Z1530 94) 126),Z2661,Z3835⟩,⟨(R Z780 u48 48),Z1727,(R u121 Z3041 121),Z3946⟩⟩,⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),Z2188,Z3458⟩,⟨⟨Z447,(R Z4113 u100 100),Z447,Z447⟩,(R u94 (R u92 Z1326 92) 94),Z2430,Z3663⟩,⟨Z629,Z1562,(R Z2830 u56 56),Z3882⟩,⟨(R u1 Z830 1),Z1817,Z3218,Z3964⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,(R u7 Z1148 7),Z2227,Z3519⟩,⟨⟨Z476,(R Z4133 u48 48),Z476,Z476⟩,(R u92 Z1425 92),(R (R Z2537 u114 114) u117 117),Z3724⟩,⟨(R Z678 u30 30),Z1590,(R u57 Z2924 57),Z3907⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),(R Z3263 u125 125),Z3982⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4072 u48 48),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1217 120),Z2262,Z3572⟩,⟨⟨Z500,(R Z4157 u114 114),Z500,Z500⟩,(R u92 Z1441 92),Z2620,Z3778⟩,⟨(R u71 Z739 71),(R Z1631 u28 28),(R u57 Z3003 57),(R Z3926 u48 48)⟩,⟨Z943,(R u101 (R u71 Z2000 71) 101),Z3334,(R Z4000 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4022 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z995 u28 28),(R Z2142 u58 58),Z3425⟩,⟨⟨(R u1 Z392 1),Z4097,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1277 121),Z2401,Z3620⟩,⟨(R Z571 u28 28),(R u126 (R u94 Z1539 94) 126),(R u120 Z2678 120),Z3858⟩,⟨Z794,Z1732,(R (R Z3075 u28 28) u58 58),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4040,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1098 u30 30) u54 54),Z2195,Z3477⟩,⟨⟨Z453,Z4117,Z453,Z453⟩,(R Z1363 u28 28),(R (R Z2484 u110 110) u128 128),Z3689⟩,⟨(R Z647 u69 69),Z1566,Z2850,Z3895⟩,⟨(R u65 Z856 65),Z1839,Z3231,(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z162,(R Z4058 u48 48),Z162,Z162⟩,(R u71 Z1174 71),Z2237,Z3531⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,(R u92 Z1429 92),(R (R Z2563 u54 54) u58 58),Z3742⟩,⟨(R Z700 u110 110),Z1597,(R u57 Z2928 57),Z3913⟩,⟨Z884,(R u37 Z1906 37),Z3318,Z3986⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4078,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1229 u86 86),(R Z2273 u100 100),Z3578⟩,⟨Z515,Z1447,Z2642,Z3784⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1666 1) 37),(R u57 Z3013 57),Z3930⟩,⟨Z952,Z2064,Z3339,(R Z4004 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1019,(R Z2167 u122 122),Z3434⟩,⟨⟨(R u65 Z418 65),(R Z4103 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1309 u28 28) u30 30),Z2409,Z3645⟩,⟨(R u92 Z591 92),Z1553,(R u37 Z2712 37),Z3862⟩,⟨Z802,(R (R (R Z1761 u100 100) u102 102) u114 114),(R u92 Z3098 92),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),Z2218,Z3505⟩,⟨⟨Z457,(R Z4121 u114 114),Z457,Z457⟩,(R u92 Z1372 92),Z2488,Z3710⟩,⟨Z654,Z1572,(R u120 Z2891 120),Z3899⟩,⟨Z868,Z1843,Z3235,Z3972⟩⟩,⟨⟨⟨Z264,Z4064,Z264,Z264⟩,Z1184,(R Z2248 u48 48),Z3548⟩,⟨⟨Z485,Z4144,Z485,Z485⟩,(R u92 Z1433 92),Z2594,Z3749⟩,⟨(R u7 Z714 7),Z1606,(R u121 Z2942 121),Z3917⟩,⟨Z921,Z1958,Z3324,Z3990⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4082,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1244 57),(R u37 Z2287 37),Z3593⟩,⟨Z540,(R Z1470 u30 30),Z2646,Z3792⟩,⟨Z758,(R u101 (R u65 Z1692 65) 101),(R u121 Z3027 121),Z3938⟩,⟨Z966,(R u57 Z2080 57),Z3353,(R Z4008 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862650 ok1862650)
